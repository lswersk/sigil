//! PROTOTYPE, throwaway. The host side: load typed rows, drive the strata, read
//! typed rows back, walk provenance. It knows no law.
use egglog::{
    EGraph, RawValues, Value,
    ast::{Command, GenericSchedule, Schedule},
    prelude::*,
};
use sigilc::{
    claims::{
        identity::{Body, Fact},
        prepare::Request,
    },
    engine::Limits,
};
use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    time::Instant,
};

pub const PRELUDE: &str = include_str!("prelude.egg");
pub const DESIGN: &str = include_str!("design.egg");
pub const LATTICE: &str = include_str!("absence-lattice.egg");
pub const SET: &str = include_str!("absence-set.egg");
pub const PHASE1: &str = include_str!("phase1.egg");
pub const PHASE2: &str = include_str!("phase2.egg");
pub const SCHEDULE: &str = include_str!("schedule.egg");

/// One decoded column.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Cell {
    Text(String),
    Constant(String),
    Fact(Id),
}
impl Cell {
    pub fn text(&self) -> &str {
        match self {
            Cell::Text(t) | Cell::Constant(t) => t,
            Cell::Fact(_) => "",
        }
    }
}
type Id = Value;

pub struct World {
    pub eg: EGraph,
    /// Predicate to column sorts, read from the program's own declarations.
    predicates: BTreeMap<String, Vec<String>>,
    /// Constant of a closed set to its value, and back.
    constants: BTreeMap<String, Value>,
    spelling: HashMap<Value, String>,
    /// The strata, in order, read from the program's own schedule.
    pub strata: Vec<String>,
}

pub fn parse(text: &str) -> Result<Vec<Command>, String> {
    EGraph::default()
        .parser
        .get_program_from_string(None, text)
        .map_err(|e| e.to_string())
}

/// The rulesets a schedule saturates, in order. Any other shape is refused
/// rather than approximated.
pub fn strata(schedule: &Schedule) -> Result<Vec<String>, String> {
    match schedule {
        GenericSchedule::Sequence(_, parts) => {
            let nested: Result<Vec<_>, _> = parts.iter().map(strata).collect();
            Ok(nested?.concat())
        }
        GenericSchedule::Saturate(_, inner) => match inner.as_ref() {
            GenericSchedule::Run(_, run) if run.until.is_none() => Ok(vec![run.ruleset.clone()]),
            GenericSchedule::Sequence(_, parts) if parts.len() == 1 => strata(
                &GenericSchedule::Saturate(span!(), Box::new(parts[0].clone())),
            ),
            _ => Err("a stratum saturates exactly one ruleset".into()),
        },
        _ => Err("a schedule is a sequence of saturated strata".into()),
    }
}

impl World {
    pub fn new(modules: &[&str]) -> Result<Self, String> {
        let text = modules.join("\n");
        let mut eg = EGraph::default();
        eg.parse_and_run_program(None, &text)
            .map_err(|e| e.to_string())?;
        let mut predicates = BTreeMap::new();
        let mut closed = Vec::new();
        for command in parse(&text)? {
            match command {
                Command::Constructor { name, schema, .. } => {
                    predicates.insert(name, schema.input);
                }
                Command::Datatype { variants, .. } => {
                    closed.extend(variants.into_iter().map(|v| v.name));
                }
                _ => {}
            }
        }
        // Every constant exists before any rule runs: a body that compares with
        // a constant nobody made would otherwise never match, silently.
        let constants = eg
            .update(|mut fs| {
                closed
                    .iter()
                    .map(|name| Ok((name.clone(), fs.add(name, RawValues(vec![]))?)))
                    .collect::<Result<BTreeMap<_, _>, egglog::Error>>()
            })
            .map_err(|e| e.to_string())?;
        let spelling = constants.iter().map(|(k, v)| (*v, k.clone())).collect();
        let schedule = parse(SCHEDULE)?;
        let [Command::RunSchedule(schedule)] = schedule.as_slice() else {
            return Err("schedule.egg holds one run-schedule".into());
        };
        Ok(Self {
            eg,
            predicates,
            constants,
            spelling,
            strata: strata(schedule)?,
        })
    }

    fn constant(&self, name: &str) -> Result<Value, String> {
        self.constants
            .get(name)
            .copied()
            .ok_or(format!("{name} is in no closed set"))
    }

    /// Insert the design's structure and the admitted facts. Every value is
    /// passed as a value: nothing is quoted, printed or re-parsed.
    pub fn load(&mut self, request: &Request, facts: &[Fact]) -> Result<(), String> {
        let mut rows: Vec<(&str, Vec<In>)> = Vec::new();
        use In::{C, T};
        let t = |s: &str| T(s.to_owned());
        for f in &request.rows {
            rows.push((
                "Facet",
                vec![t(&f.facet), t(&f.component), C(self.constant(&f.section)?)],
            ));
        }
        for e in &request.entities {
            let owner = e.owner.as_deref().unwrap_or_default();
            match e.kind.as_str() {
                "Component" => rows.push(("Component", vec![t(&e.id)])),
                "Tag" => rows.push(("Tag", vec![t(&e.id), t(owner)])),
                other => return Err(format!("no predicate for a {other}")),
            }
        }
        // As program.rs mints them: one graph per component with a Logic step
        // or a defective Logic row.
        let graphs: BTreeSet<&str> = facts
            .iter()
            .filter(|f| match f.defects.is_empty() {
                true => matches!(f.body, Body::Step { .. }),
                false => f.section == "logic",
            })
            .map(|f| f.component.as_str())
            .collect();
        for component in graphs {
            let id = sigilc::sources::hash(
                &serde_json::to_vec(&("sigil-flow-graph-v1", component, "logic")).unwrap(),
            );
            rows.push(("Graph", vec![T(id), t(component)]));
        }
        for f in facts.iter().filter(|f| f.defects.is_empty()) {
            let role = C(self.constant(&f.section)?);
            match &f.body {
                Body::Claim {
                    subject,
                    relation,
                    object,
                    modality,
                    expected,
                } => rows.push((
                    "Claim",
                    vec![
                        t(&f.id),
                        t(&f.facet),
                        role,
                        t(subject),
                        C(self.constant(relation)?),
                        t(object),
                        C(self.constant(modality)?),
                        C(self.constant(if expected == "true" {
                            "must"
                        } else {
                            "must-not"
                        })?),
                    ],
                )),
                Body::Property {
                    subject,
                    property,
                    value,
                } => rows.push((
                    "Property",
                    vec![
                        t(&f.id),
                        t(&f.facet),
                        role,
                        t(subject),
                        C(self.constant(&format!("trait-{property}"))?),
                        C(self.constant(if value == "true" { "yes" } else { "no" })?),
                    ],
                )),
                Body::Step { .. } => rows.push(("Step", vec![t(&f.id), t(&f.component)])),
                _ => {} // measures, guards and readings: no law in this slice
            }
        }
        self.eg
            .update(|mut fs| {
                for (predicate, row) in rows {
                    let values = row
                        .into_iter()
                        .map(|cell| match cell {
                            T(text) => fs.base_to_value(egglog::sort::S::from(text)),
                            C(value) => value,
                        })
                        .collect();
                    fs.add(predicate, RawValues(values))?;
                }
                Ok(())
            })
            .map_err(|e| e.to_string())
    }

    /// Saturate each stratum in order, under the host's limits.
    pub fn saturate(&mut self, limits: Limits) -> Result<usize, String> {
        let started = Instant::now();
        let mut iterations = 0;
        for stratum in self.strata.clone() {
            loop {
                if self.eg.num_tuples() > limits.max_rows {
                    return Err(format!("{stratum}: row limit exceeded"));
                }
                if started.elapsed().as_millis() >= u128::from(limits.max_elapsed_ms) {
                    return Err(format!("{stratum}: elapsed limit exceeded"));
                }
                if iterations >= limits.max_iterations {
                    return Err(format!("{stratum}: iteration limit exceeded"));
                }
                iterations += 1;
                if !self
                    .eg
                    .step_rules(&stratum)
                    .map_err(|e| e.to_string())?
                    .updated
                {
                    break;
                }
            }
        }
        Ok(iterations)
    }

    /// Every row of a predicate, with the fact it is.
    pub fn facts(&self, predicate: &str) -> Vec<(Id, Vec<Cell>)> {
        let sorts = &self.predicates[predicate];
        let mut rows = Vec::new();
        self.eg
            .constructor_enodes(predicate, |row| {
                let cells = row
                    .children
                    .iter()
                    .zip(sorts)
                    .map(|(v, sort)| match sort.as_str() {
                        "String" => Cell::Text(self.eg.value_to_base::<egglog::sort::S>(*v).0),
                        "Fact" => Cell::Fact(*v),
                        _ => Cell::Constant(self.spelling[v].clone()),
                    })
                    .collect();
                rows.push((row.eclass, cells));
            })
            .expect("a declared predicate");
        rows
    }

    pub fn rows(&self, predicate: &str) -> BTreeSet<Vec<String>> {
        self.facts(predicate)
            .into_iter()
            .map(|(_, cells)| cells.iter().map(|c| c.text().to_owned()).collect())
            .collect()
    }

    /// Every fact and every reason, decoded and unordered.
    pub fn decode(&self) -> Provenance {
        let mut facts = HashMap::new();
        for predicate in self.predicates.keys() {
            for (id, cells) in self.facts(predicate) {
                facts.insert(id, (predicate.clone(), cells));
            }
        }
        let mut why: HashMap<Id, Vec<Reason>> = HashMap::new();
        self.eg
            .constructor_enodes("because", |row| {
                let text = |v: Value| self.eg.value_to_base::<egglog::sort::S>(v).0;
                let premises = match &row.children[3..] {
                    [vector] => self
                        .eg
                        .value_to_container::<egglog::sort::VecContainer>(*vector)
                        .expect("a premise vector")
                        .data
                        .clone(),
                    // The fixed-column variant cost.rs measures.
                    columns => columns
                        .iter()
                        .copied()
                        .filter(|id| facts[id].0 != "none")
                        .collect(),
                };
                why.entry(row.children[0]).or_default().push(Reason {
                    law: text(row.children[1]),
                    variant: text(row.children[2]),
                    premises,
                });
            })
            .expect("because is declared");
        Provenance { facts, why }
    }

    /// The same, with each fact's reasons ordered shortest derivation first.
    pub fn provenance(&self) -> Provenance {
        let Provenance { facts, mut why } = self.decode();
        // The length of each fact's shortest derivation, so an explanation never
        // goes round a dependency cycle.
        let mut rank: HashMap<Id, usize> = facts
            .keys()
            .filter(|id| !why.contains_key(id))
            .map(|id| (*id, 0))
            .collect();
        loop {
            let mut changed = false;
            for (id, reasons) in &mut why {
                let cost = |r: &Reason| {
                    r.premises
                        .iter()
                        .try_fold(0, |n, p| rank.get(p).map(|m| n.max(*m)))
                        .map(|n| n + 1)
                };
                reasons.sort_by_cached_key(|r| (cost(r).unwrap_or(usize::MAX), r.clone()));
                if let Some(best) = cost(&reasons[0])
                    && rank.get(id).is_none_or(|old| best < *old)
                {
                    rank.insert(*id, best);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        Provenance { facts, why }
    }
}

enum In {
    T(String),
    C(Value),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Reason {
    pub law: String,
    pub variant: String,
    pub premises: Vec<Id>,
}

/// Every fact, and the one-hop reasons for it. Walking it explains a finding
/// and decides nothing, and needs no knowledge of any law.
pub struct Provenance {
    pub facts: HashMap<Id, (String, Vec<Cell>)>,
    pub why: HashMap<Id, Vec<Reason>>,
}
impl Provenance {
    /// Every given fact behind this one, through any derivation.
    pub fn lineage(&self, of: Id) -> BTreeSet<Id> {
        let (mut seen, mut given, mut todo) = (BTreeSet::new(), BTreeSet::new(), vec![of]);
        while let Some(id) = todo.pop() {
            if !seen.insert(id) {
                continue;
            }
            match self.why.get(&id) {
                Some(reasons) => todo.extend(reasons.iter().flat_map(|r| &r.premises)),
                None => drop(given.insert(id)),
            }
        }
        given
    }

    pub fn say(&self, id: Id, name: &dyn Fn(&str) -> String) -> String {
        let (predicate, cells) = &self.facts[&id];
        let columns: Vec<String> = cells
            .iter()
            .map(|c| match c {
                Cell::Text(t) => name(t),
                Cell::Constant(c) => c.clone(),
                Cell::Fact(f) => self.say(*f, name),
            })
            .collect();
        format!("{predicate}({})", columns.join(", "))
    }

    /// One derivation, shortest first; other reasons are only counted.
    pub fn explain(&self, id: Id, name: &dyn Fn(&str) -> String, depth: usize, out: &mut String) {
        let reasons = self.why.get(&id);
        let law = reasons.map_or("given".into(), |r| {
            let more = if r.len() > 1 {
                format!(", and {} more", r.len() - 1)
            } else {
                String::new()
            };
            let variant = if r[0].variant.is_empty() {
                String::new()
            } else {
                format!("/{}", r[0].variant)
            };
            format!("{}{variant}{more}", r[0].law)
        });
        out.push_str(&format!(
            "{}{}   [{law}]\n",
            "  ".repeat(depth),
            self.say(id, name)
        ));
        if depth < 8 {
            for p in reasons.into_iter().flat_map(|r| &r[0].premises) {
                self.explain(*p, name, depth + 1, out);
            }
        }
    }
}
