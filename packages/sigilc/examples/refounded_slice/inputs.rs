//! PROTOTYPE, throwaway. Designs to run both law programs over.
use sigilc::claims::{
    identity::{Body, Fact},
    link,
    prepare::{AdmissibleEntity, Binding, FacetRow, Request},
    vocabulary::{MODALITIES, SECTIONS, boolean_properties, relations},
};
use std::{collections::HashMap, fs, path::Path};

pub struct Case {
    pub name: String,
    pub request: Request,
    pub facts: Vec<Fact>,
}
impl Case {
    /// Ids as a person would say them.
    pub fn names(&self) -> impl Fn(&str) -> String + use<> {
        let mut names: HashMap<String, String> = self
            .request
            .entities
            .iter()
            .map(|e| (e.id.clone(), e.label.clone()))
            .collect();
        for row in &self.request.rows {
            let n = row.handle.clone();
            names.insert(
                row.facet.clone(),
                format!("{} {}{n}", row.component_label, row.section),
            );
        }
        for f in &self.facts {
            let component = names.get(&f.component).cloned().unwrap_or_default();
            let said = match &f.body {
                Body::Step { ordinal } => format!("{component} step {ordinal}"),
                _ => format!("#{}", &f.id.rsplit(':').next().unwrap_or(&f.id)[..6]),
            };
            names.insert(f.id.clone(), said);
        }
        move |id| {
            names.get(id).cloned().unwrap_or_else(|| {
                if id.len() > 40 {
                    format!("{}..", &id[..8])
                } else {
                    id.to_owned()
                }
            })
        }
    }
}

/// Build a design from `component/role: subject word object [modality] [!]`
/// lines. `Tag@Owner` names a Tag; `step:N` a step of the line's component.
pub fn design(name: &str, lines: &[&str]) -> Case {
    let mut b = Builder::default();
    for line in lines {
        let (facet, said) = line.split_once(": ").expect("component/role: claim");
        let (component, role) = facet.split_once('/').expect("component/role");
        let words: Vec<&str> = said.split(' ').collect();
        let modality = words
            .iter()
            .find(|w| MODALITIES.contains(w))
            .copied()
            .unwrap_or("required");
        match words[1] {
            "is" => b.property(component, role, words[0], words[2], "true"),
            _ => b.claim(
                component,
                role,
                words[0],
                words[1],
                words[2],
                modality,
                !words.contains(&"!"),
            ),
        }
    }
    b.case(name)
}

#[derive(Default)]
struct Builder {
    entities: Vec<AdmissibleEntity>,
    rows: Vec<FacetRow>,
    facts: Vec<Fact>,
}
impl Builder {
    fn entity(&mut self, component: &str, role: &str, name: &str) -> String {
        if let Some(n) = name.strip_prefix("step:") {
            return self.fact(
                component,
                role,
                Body::Step {
                    ordinal: n.parse().unwrap(),
                },
            );
        }
        let (label, owner) = name
            .split_once('@')
            .map_or((name, None), |(t, o)| (t, Some(o)));
        let id = format!("urn:e:{label}");
        if !self.entities.iter().any(|e| e.id == id) {
            let owner = owner.map(|o| self.entity(component, role, o));
            self.entities.push(AdmissibleEntity {
                id: id.clone(),
                kind: if owner.is_some() { "Tag" } else { "Component" }.into(),
                label: label.into(),
                owner,
                source: "d.sigil".into(),
            });
        }
        id
    }
    fn facet(&mut self, component: &str, role: &str) -> (String, String) {
        let id = self.entity(component, role, component);
        let facet = format!("{component}/{role}");
        if !self.rows.iter().any(|r| r.facet == facet) {
            self.rows.push(FacetRow {
                facet: facet.clone(),
                component: id.clone(),
                component_label: component.into(),
                section: role.into(),
                source: "d.sigil".into(),
                prose: String::new(),
                handle: String::new(),
                names: Vec::new(),
                context: false,
            });
        }
        (facet, id)
    }
    fn fact(&mut self, component: &str, role: &str, body: Body) -> String {
        let (facet, component) = self.facet(component, role);
        let id = sigilc::sources::hash(&serde_json::to_vec(&(&facet, role, &body)).unwrap());
        if !self.facts.iter().any(|f| f.id == id) {
            self.facts.push(Fact {
                id: id.clone(),
                facet,
                component,
                section: role.into(),
                body,
                defects: Vec::new(),
            });
        }
        id
    }
    #[allow(clippy::too_many_arguments)]
    fn claim(
        &mut self,
        component: &str,
        role: &str,
        s: &str,
        w: &str,
        o: &str,
        modality: &str,
        holds: bool,
    ) {
        let (subject, object) = (
            self.entity(component, role, s),
            self.entity(component, role, o),
        );
        self.fact(
            component,
            role,
            Body::Claim {
                subject,
                relation: w.into(),
                object,
                modality: modality.into(),
                expected: holds.to_string(),
            },
        );
    }
    fn property(&mut self, component: &str, role: &str, s: &str, property: &str, value: &str) {
        let subject = self.entity(component, role, s);
        self.fact(
            component,
            role,
            Body::Property {
                subject,
                property: property.into(),
                value: value.into(),
            },
        );
    }
    fn case(self, name: &str) -> Case {
        let mut declared: Vec<_> = self
            .rows
            .iter()
            .map(|r| (r.component.clone(), r.section.clone()))
            .collect();
        declared.sort();
        declared.dedup();
        Case {
            name: name.into(),
            request: Request {
                binding: Binding {
                    format: 1,
                    source: "d.sigil".into(),
                    source_content: String::new(),
                    interfaces: Vec::new(),
                    guidance_fingerprint: String::new(),
                    vocabulary_generation: 1,
                    facets: self.rows.iter().map(|r| r.facet.clone()).collect(),
                },
                rows: self.rows,
                flows: Vec::new(),
                imports: Vec::new(),
                entities: self.entities,
                declared,
            },
            facts: self.facts,
        }
    }
}

/// The slice's existing tests in tests/claims_laws.rs, plus one per way an
/// obligation is kept.
pub fn named() -> Vec<Case> {
    vec![
        design(
            "a required need nothing provides",
            &["A/interface: A requires cap@A"],
        ),
        design(
            "a permitted need obliges nobody",
            &["A/interface: A requires cap@A permitted"],
        ),
        design(
            "an assumption, alone",
            &["A/interface: A dependsOn B assumed"],
        ),
        design(
            "an assumption something commits to",
            &[
                "A/interface: A dependsOn B assumed",
                "A/interface: A dependsOn B",
            ],
        ),
        design(
            "kept through a dependency",
            &[
                "A/interface: A requires cap@A",
                "A/interface: A dependsOn B",
                "B/interface: B provides cap@A",
            ],
        ),
        design(
            "kept through a delegated capability",
            &[
                "A/interface: A requires cap@C",
                "A/interface: A delegates B",
                "B/interface: B provides cap@C",
            ],
        ),
        design(
            "two hops away is not enough",
            &[
                "A/interface: A requires cap@C",
                "A/interface: A dependsOn B",
                "B/interface: B dependsOn C",
                "C/interface: C provides cap@C",
            ],
        ),
        design(
            "required state, with an owner",
            &["A/state: t@A is required", "A/state: A owns t@A"],
        ),
        design("required state, with none", &["A/state: t@A is required"]),
        design(
            "the same need from constraints and decisions",
            &[
                "A/constraints: A requires cap@A",
                "B/decisions: B requires cap@A",
            ],
        ),
        design(
            "constraints reach a dependency's flow",
            &[
                "A/constraints: A excludes t@B",
                "A/interface: A dependsOn B",
                "B/logic: step:1 writes t@B",
            ],
        ),
        design(
            "a dependency cycle",
            &[
                "A/interface: A dependsOn B",
                "B/interface: B dependsOn C",
                "C/interface: C dependsOn A",
                "A/constraints: A requires t@C",
                "C/logic: step:1 reads t@C",
            ],
        ),
    ]
}

/// Designs whose answer the phase-2 decisions change.
pub fn phase2() -> Vec<Case> {
    vec![
        design(
            "P2: a permission keeps nothing",
            &[
                "A/interface: A requires cap@B",
                "A/cases: A provides cap@B permitted",
            ],
        ),
        design("P2: a Goal nothing delivers", &["A/goal: A provides cap@A"]),
        design(
            "P2: a Goal another role delivers",
            &["A/goal: A provides cap@A", "A/interface: A provides cap@A"],
        ),
        design(
            "P2: a Goal kept only by a step",
            &["A/goal: A reads room@B", "A/logic: step:1 reads room@B"],
        ),
        design("P2: a Goal `requires`", &["A/goal: A requires cap@A"]),
        design("P2: a Goal `excludes`", &["A/goal: A excludes cap@B"]),
        design(
            "P2: a Goal `dependsOn` nothing else states",
            &["A/goal: A dependsOn B"],
        ),
        design(
            "P2: an assumption in decisions",
            &["A/decisions: A dependsOn B assumed"],
        ),
    ]
}

/// The shipped example, with the reference readings a real reader produced.
pub fn slotted() -> Case {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let root = std::env::temp_dir().join(format!("sigil-prototype-slotted-{}", std::process::id()));
    fs::create_dir_all(root.join(".sigil")).unwrap();
    fs::write(
        root.join(".sigil/config.json"),
        r#"{"sigilVersion":"0.9.0","workspace":{"name":"slotted"},"files":{"include":["**/*.sigil"]}}"#,
    )
    .unwrap();
    for file in fs::read_dir(repo.join("examples/slotted"))
        .unwrap()
        .flatten()
    {
        if file.path().extension().is_none_or(|e| e != "sigil") {
            continue;
        }
        fs::copy(file.path(), root.join(file.file_name())).unwrap();
    }
    let loaded = sigilc::tree::design_input::load_design(&root, &root.join(".sigil"));
    fs::remove_dir_all(&root).unwrap();
    let (input, basis) = loaded.unwrap();
    let store = repo.join("scripts/design-benchmark/reference/slotted/store");
    let linked = link::link(&input, &basis, &store).unwrap();
    assert!(linked.unread.is_empty(), "every unit has a reading");
    Case {
        name: "Slotted, reference readings".into(),
        request: linked.request,
        facts: linked.facts,
    }
}

/// A small design drawn from the whole vocabulary: every role, word, modality,
/// polarity and property can appear. The same seed gives the same design.
pub fn random(seed: u64) -> Case {
    let mut state = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
    let mut pick = |n: usize| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state >> 20) as usize % n
    };
    let components = ["A", "B", "C", "D", "E"];
    let tags = ["t0@A", "t1@B", "t2@C", "t3@D"];
    let words: Vec<&str> = relations().iter().copied().collect();
    let usual = [
        "dependsOn",
        "provides",
        "requires",
        "delegates",
        "owns",
        "dependsOn",
        "provides",
        "requires",
    ];
    let traits: Vec<&str> = boolean_properties().iter().copied().collect();
    let mut b = Builder::default();
    for _ in 0..6 + pick(30) {
        let component = components[pick(5)];
        let role = SECTIONS[pick(SECTIONS.len())];
        if pick(8) == 0 {
            let subject = if pick(5) == 0 {
                components[pick(5)]
            } else {
                tags[pick(4)]
            };
            let (property, value) = (traits[pick(traits.len())], ["true", "false"][pick(2)]);
            b.property(component, role, subject, property, value);
            continue;
        }
        let step = format!("step:{}", 1 + pick(3));
        let subject = if role == "logic" && pick(2) == 0 {
            step.as_str()
        } else {
            components[pick(5)]
        };
        let word = if pick(4) == 0 {
            words[pick(words.len())]
        } else {
            usual[pick(usual.len())]
        };
        let object = match word {
            "dependsOn" | "delegates" => components[pick(5)],
            _ => tags[pick(4)],
        };
        let modality = if pick(3) == 0 {
            MODALITIES[pick(3)]
        } else {
            "required"
        };
        let holds = pick(6) != 0;
        if subject != object {
            b.claim(component, role, subject, word, object, modality, holds);
        }
    }
    b.case("random")
}

/// `n` components in a dependency chain, or a layered dense graph, each needing
/// one capability its direct dependency provides.
pub fn graph(n: usize, fan: usize) -> Case {
    let mut b = Builder::default();
    for i in 0..n {
        let me = format!("C{i}");
        b.claim(
            &me,
            "interface",
            &me,
            "provides",
            &format!("cap{i}@{me}"),
            "required",
            true,
        );
        for d in 1..=fan {
            if i + d < n {
                let dep = format!("C{}", i + d);
                b.claim(&me, "interface", &me, "dependsOn", &dep, "required", true);
            }
        }
        b.claim(
            &me,
            "logic",
            "step:1",
            "reads",
            &format!("cap{i}@{me}"),
            "required",
            true,
        );
        if i + 1 < n {
            b.claim(
                &me,
                "constraints",
                &me,
                "requires",
                &format!("cap{}@C{}", i + 1, i + 1),
                "required",
                true,
            );
        }
    }
    b.case(&format!("{n} components, {fan} dependencies each"))
}
