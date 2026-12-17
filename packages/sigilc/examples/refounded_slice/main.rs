//! PROTOTYPE, throwaway. Never merged.
//!
//! Question: what does `claims.egg` look like re-founded? Does it read better,
//! does it behave identically, and what friction appears?
//!
//! One vertical slice of the design laws (holds, reach, governance, obligations
//! and the unmet-obligation verdict) is rewritten over typed predicates, with an
//! in-program schedule, typed row loading and one provenance row per derivation.
//! The shipped laws are untouched; this runs both over the same admitted facts.
//!
//!     cargo run --release --example refounded_slice            # everything
//!     cargo run --release --example refounded_slice -- diff    # or: phase2 explain lint cost
//!
//! Read the laws first: design.egg, then prelude.egg.
mod cost;
mod inputs;
mod lint;
mod world;

use inputs::Case;
use sigilc::{claims::program, engine::Limits};
use std::collections::{BTreeMap, BTreeSet};
use world::{DESIGN, LATTICE, PHASE1, PHASE2, PRELUDE, Provenance, SET, World};

type Rows = BTreeSet<Vec<String>>;

/// The slice's tables: today's name, and the re-founded predicate.
const TABLES: &[(&str, &str)] = &[
    ("holds", "Holds"),
    ("reachable", "Reaches"),
    ("constraint-governs", "Governs"),
    ("obligation", "Obligation"),
    ("unmet-obligation", "UnmetObligation"),
];

fn refounded(case: &Case, phase: &str, absence: &str) -> World {
    let mut world = World::new(&[PRELUDE, phase, DESIGN, absence]).expect("the laws load");
    world
        .load(&case.request, &case.facts)
        .expect("the facts load");
    world
        .saturate(Limits::default())
        .expect("the laws saturate");
    world
}

/// The form accepted on 2026-12-17: premises in fixed columns, absence by flag.
/// design.egg keeps the Vec form the decision was made on.
fn accepted(case: &Case, phase: &str) -> World {
    let [prelude, design, flag] = [PRELUDE, DESIGN, LATTICE].map(cost::fixed_columns);
    let mut world = World::new(&[&prelude, phase, &design, &flag]).expect("the laws load");
    world
        .load(&case.request, &case.facts)
        .expect("the facts load");
    world
        .saturate(Limits::default())
        .expect("the laws saturate");
    world
}

fn today(case: &Case) -> BTreeMap<String, Rows> {
    let out =
        program::saturate(&case.request, &case.facts, Limits::default()).expect("today saturates");
    out.tables
        .iter()
        .map(|(name, rows)| {
            let rows = rows
                .iter()
                .map(|r| {
                    r.iter()
                        .map(|c| c.as_str().unwrap_or_default().to_owned())
                        .collect()
                })
                .collect();
            (name.clone(), rows)
        })
        .collect()
}

/// Today's `because` rows, rebuilt from the new provenance: the old witness is
/// one column of one premise, so nothing is lost in the change of shape.
fn old_because(p: &Provenance) -> Rows {
    let mut out = Rows::new();
    let cell = |id, n: usize| p.facts[&id].1[n].text().to_owned();
    for (conclusion, reasons) in &p.why {
        let (predicate, cells) = &p.facts[conclusion];
        let c: Vec<String> = cells.iter().map(|c| c.text().to_owned()).collect();
        for r in reasons {
            let first = r.premises[0];
            match (predicate.as_str(), r.variant.as_str()) {
                ("Asserted", _) => {
                    out.insert(vec![
                        c[0].clone(),
                        c[1].clone(),
                        c[2].clone(),
                        "asserted".into(),
                        cell(first, 0),
                    ]);
                }
                ("Holds", "delegated") => {
                    out.insert(vec![
                        c[0].clone(),
                        c[1].clone(),
                        c[2].clone(),
                        "delegated-capability".into(),
                        cell(first, 2),
                    ]);
                }
                ("Reaches", "direct") => {
                    out.insert(vec![
                        c[0].clone(),
                        "reachable".into(),
                        c[1].clone(),
                        "dependency-direct".into(),
                        c[1].clone(),
                    ]);
                }
                ("Reaches", _) => {
                    out.insert(vec![
                        c[0].clone(),
                        "reachable".into(),
                        c[1].clone(),
                        "dependency-transitive".into(),
                        cell(first, 1),
                    ]);
                }
                _ => {}
            }
        }
    }
    out
}

/// Whether the named designs tell these design laws from today's.
fn fixtures_notice(laws: &str) -> bool {
    inputs::named().iter().any(|case| {
        let mut world = World::new(&[PRELUDE, PHASE1, laws]).expect("the laws load");
        world
            .load(&case.request, &case.facts)
            .expect("the facts load");
        world
            .saturate(Limits::default())
            .expect("the laws saturate");
        TABLES
            .iter()
            .any(|(was, is)| today(case)[*was] != world.rows(is))
    })
}

/// Differences between today's slice and the re-founded one, as readable lines.
fn differences(old: &BTreeMap<String, Rows>, new: &World) -> Vec<String> {
    let mut out = Vec::new();
    let mut compare = |name: &str, a: &Rows, b: &Rows| {
        out.extend(
            a.difference(b)
                .map(|r| format!("{name}: only today      {}", r.join(" "))),
        );
        out.extend(
            b.difference(a)
                .map(|r| format!("{name}: only re-founded {}", r.join(" "))),
        );
    };
    for (was, is) in TABLES {
        compare(was, &old[*was], &new.rows(is));
    }
    let slice: Rows = old["because"]
        .iter()
        .filter(|r| r[1] != "flow-end")
        .cloned()
        .collect();
    compare("because", &slice, &old_because(&new.provenance()));
    out
}

fn diff() {
    println!("\n== 1. Same behaviour? (phase-1 values, every table row for row) ==\n");
    println!(
        "{:<52}{:>7}{:>8}{:>9}{:>7}  verdict",
        "case", "claims", "holds", "reaches", "unmet"
    );
    let (mut same, mut total, mut rows) = (0, 0, 0);
    let mut cases = inputs::named();
    cases.push(inputs::slotted());
    for case in &cases {
        let old = today(case);
        let new = refounded(case, PHASE1, LATTICE);
        let set = refounded(case, PHASE1, SET);
        let mut lines = differences(&old, &new);
        lines.extend(
            differences(&old, &set)
                .into_iter()
                .map(|l| format!("set absence: {l}")),
        );
        lines.extend(
            differences(&old, &accepted(case, PHASE1))
                .into_iter()
                .map(|l| format!("accepted form: {l}")),
        );
        println!(
            "{:<52}{:>7}{:>8}{:>9}{:>7}  {}",
            case.name,
            case.facts.len(),
            old["holds"].len(),
            old["reachable"].len(),
            old["unmet-obligation"].len(),
            if lines.is_empty() {
                "identical"
            } else {
                "DIFFERENT"
            }
        );
        lines.iter().take(6).for_each(|l| println!("    {l}"));
    }
    let mut busy = 0;
    for seed in 0..2000 {
        let case = inputs::random(seed);
        let old = today(&case);
        let mut lines = differences(&old, &refounded(&case, PHASE1, LATTICE));
        lines.extend(
            differences(&old, &accepted(&case, PHASE1))
                .into_iter()
                .map(|l| format!("accepted form: {l}")),
        );
        total += 1;
        rows += TABLES.iter().map(|(t, _)| old[*t].len()).sum::<usize>();
        busy += usize::from(
            !old["unmet-obligation"].is_empty() && !old["constraint-governs"].is_empty(),
        );
        if lines.is_empty() {
            same += 1;
        } else if total - same <= 3 {
            println!("random design {seed}: DIFFERENT");
            lines.iter().take(6).for_each(|l| println!("    {l}"));
        }
    }
    println!(
        "\nrandom designs: {same}/{total} identical ({rows} rows compared; {busy} had both an unmet obligation and a governed flow)"
    );

    // The strata run by plain egglog, with no host loop, reach the same world.
    let case = inputs::slotted();
    let mut plain = World::new(&[PRELUDE, PHASE1, DESIGN, LATTICE]).unwrap();
    plain.load(&case.request, &case.facts).unwrap();
    plain
        .eg
        .parse_and_run_program(None, world::SCHEDULE)
        .unwrap();
    println!(
        "schedule.egg run by egglog itself, no host loop: {}",
        if differences(&today(&case), &plain).is_empty() {
            "identical"
        } else {
            "DIFFERENT"
        }
    );
}

fn phase2() {
    println!("\n== 2. Same laws, phase-2 values: what changes ==\n");
    let mut cases = inputs::named();
    cases.push(inputs::slotted());
    cases.extend(inputs::phase2());
    for case in &cases {
        let (one, two) = (
            refounded(case, PHASE1, LATTICE),
            refounded(case, PHASE2, LATTICE),
        );
        let name = case.names();
        let mut lines = Vec::new();
        let chosen = accepted(case, PHASE2);
        assert!(
            TABLES.iter().all(|(_, p)| chosen.rows(p) == two.rows(p)),
            "the accepted form agrees in phase 2"
        );
        for (_, predicate) in TABLES {
            let (a, b) = (one.rows(predicate), two.rows(predicate));
            let (gone, new): (Vec<_>, Vec<_>) =
                (a.difference(&b).collect(), b.difference(&a).collect());
            if gone.len() + new.len() > 6 {
                lines.push(format!(
                    "{predicate}: {} rows go, {} appear",
                    gone.len(),
                    new.len()
                ));
                continue;
            }
            let show = |r: &Vec<String>| r.iter().map(|c| name(c)).collect::<Vec<_>>().join(" ");
            lines.extend(gone.iter().map(|r| format!("- {predicate}({})", show(r))));
            lines.extend(new.iter().map(|r| format!("+ {predicate}({})", show(r))));
        }
        let kept: BTreeMap<String, usize> = two
            .provenance()
            .why
            .values()
            .flatten()
            .filter(|r| r.law == "design/obligation-kept")
            .fold(BTreeMap::new(), |mut m, r| {
                *m.entry(r.variant.clone()).or_default() += 1;
                m
            });
        println!(
            "{} (unmet {} -> {}; kept by {kept:?})",
            case.name,
            one.rows("UnmetObligation").len(),
            two.rows("UnmetObligation").len()
        );
        lines.iter().for_each(|l| println!("    {l}"));
    }
}

fn explain() {
    println!("\n== 3. Explaining, from provenance rows alone ==\n");
    let case = inputs::slotted();
    let world = refounded(&case, PHASE2, LATTICE);
    let (p, name) = (world.provenance(), case.names());
    let show = |predicate: &str, want: &dyn Fn(&[String]) -> bool, limit: usize| {
        let mut facts: Vec<_> = world
            .facts(predicate)
            .into_iter()
            .map(|(id, c)| (c.iter().map(|c| name(c.text())).collect::<Vec<_>>(), id))
            .filter(|(c, _)| want(c))
            .collect();
        facts.sort_by(|a, b| a.0.cmp(&b.0));
        for (_, id) in facts.into_iter().take(limit) {
            let mut out = String::new();
            p.explain(id, &name, 0, &mut out);
            println!("{out}  lineage: {} given fact(s)\n", p.lineage(id).len());
        }
    };
    show("UnmetObligation", &|_| true, 1);
    show("Reaches", &|c| c[0] == "Booking" && c[1] == "Identity", 1);
    let kept: Vec<_> = p
        .why
        .iter()
        .filter(|(_, r)| r[0].variant == "step")
        .map(|(id, _)| *id)
        .collect();
    for id in kept.into_iter().take(1) {
        let mut out = String::new();
        p.explain(id, &name, 0, &mut out);
        println!("{out}");
    }
}

fn main() {
    let ask = std::env::args().nth(1);
    let on = |section: &str| ask.as_deref().is_none_or(|a| a == section);
    if on("diff") {
        diff();
    }
    if on("phase2") {
        phase2();
    }
    if on("explain") {
        explain();
    }
    if on("lint") {
        lint::run();
    }
    if on("cost") {
        cost::run();
    }
}
