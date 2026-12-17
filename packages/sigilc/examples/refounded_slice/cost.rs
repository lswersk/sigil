//! PROTOTYPE, throwaway. What provenance, typing and the two absence mechanisms
//! cost. Medians of five runs on one machine: read the ratios, not the figures.
use crate::{
    inputs::{self, Case},
    world::{DESIGN, LATTICE, PHASE1, PRELUDE, SET, World},
};
use egglog::{
    EGraph,
    ast::{Action, Command, GenericExpr},
    prelude::*,
};
use sigilc::{
    claims::{identity::Body, program},
    engine::Limits,
};
use std::time::{Duration, Instant};

const RUNS: usize = 5;
const CAP: usize = 3_000_000;

fn median(mut t: Vec<Duration>) -> f64 {
    t.sort();
    t[t.len() / 2].as_secs_f64() * 1e3
}

/// Transitive dependency alone, under each way of recording why.
const ENCODINGS: &[(&str, &str)] = &[
    ("today: text columns, `because` of 5 strings",
     "(relation R (String String)) (relation because (String String String String String))
      (rule ((E a b)) ((R a b) (because a \"reachable\" b \"dependency-direct\" b)) :ruleset c)
      (rule ((R a b) (E b z)) ((R a z) (because a \"reachable\" z \"dependency-transitive\" b)) :ruleset c)"),
    ("terms, no provenance",
     "(constructor R (String String) Fact)
      (rule ((E a b)) ((R a b)) :ruleset c)
      (rule ((R a b) (E b z)) ((R a z)) :ruleset c)"),
    ("terms, premises as a Vec (the prototype)",
     "(constructor R (String String) Fact) (sort Premises (Vec Fact)) (relation because (Fact String String Premises))
      (rule ((= e (E a b))) ((because (R a b) \"design/reachable\" \"direct\" (vec-of e))) :ruleset c)
      (rule ((= r (R a b)) (= e (E b z))) ((because (R a z) \"design/reachable\" \"transitive\" (vec-of r e))) :ruleset c)"),
    ("terms, premises as fixed columns",
     "(constructor R (String String) Fact) (constructor none () Fact) (relation because (Fact String String Fact Fact))
      (rule ((= e (E a b))) ((because (R a b) \"design/reachable\" \"direct\" e (none))) :ruleset c)
      (rule ((= r (R a b)) (= e (E b z))) ((because (R a z) \"design/reachable\" \"transitive\" r e)) :ruleset c)"),
    ("terms, first reason only",
     "(constructor R (String String) Fact) (sort Premises (Vec Fact)) (function why (Fact) Premises :merge old)
      (rule ((= e (E a b))) ((set (why (R a b)) (vec-of e))) :ruleset c)
      (rule ((= r (R a b)) (= e (E b z))) ((set (why (R a z)) (vec-of r e))) :ruleset c)"),
    ("a Proof column (the fallback)",
     "(datatype Proof (Direct String String) (Then Proof String)) (relation R (String String Proof))
      (rule ((E a b)) ((R a b (Direct a b))) :ruleset c)
      (rule ((R a b p) (E b z)) ((R a z (Then p z))) :ruleset c)
      (rule ((R a b p) (R a b q)) ((union p q)) :ruleset c)"),
];

fn encodings(shape: &str, edges: &[(String, String)]) {
    println!("\ntransitive dependency, {shape}");
    println!(
        "  {:<46}{:>10}{:>12}",
        "how a reason is recorded", "rows", "saturate"
    );
    for (name, laws) in ENCODINGS {
        let (mut times, mut rows, mut stopped) = (Vec::new(), 0, false);
        for _ in 0..RUNS {
            let mut eg = EGraph::default();
            eg.parse_and_run_program(
                None,
                &format!("(sort Fact) (constructor E (String String) Fact) (ruleset c) {laws}"),
            )
            .unwrap();
            eg.update(|mut fs| {
                for (a, b) in edges {
                    fs.add("E", (a.as_str(), b.as_str()))?;
                }
                Ok(())
            })
            .unwrap();
            let t = Instant::now();
            while eg.step_rules("c").unwrap().updated {
                if eg.num_tuples() > CAP || t.elapsed().as_secs() > 10 {
                    stopped = true;
                    break;
                }
            }
            times.push(t.elapsed());
            rows = eg.num_tuples();
            if stopped {
                break;
            }
        }
        let note = if stopped { "  stopped at the cap" } else { "" };
        println!("  {name:<46}{rows:>10}{:>9.1} ms{note}", median(times));
    }
}

/// Today's program with only the slice's laws, so both sides do the same work.
fn todays_slice(case: &Case) -> (Vec<Command>, f64) {
    const SLICE: &[&str] = &[
        "holds",
        "because",
        "reachable",
        "obligation",
        "filled",
        "unmet-obligation",
        "constraint-governs",
    ];
    let t = Instant::now();
    let text = program::program(&case.request, &case.facts);
    let commands = crate::world::parse(&text).unwrap();
    let spent = t.elapsed().as_secs_f64() * 1e3;
    let keep = commands
        .into_iter()
        .filter(|c| match c {
            Command::Rule { rule } => rule.head.0.iter().all(|a| match a {
                Action::Expr(_, GenericExpr::Call(_, h, _)) | Action::Set(_, h, ..) => {
                    SLICE.contains(&h.as_str())
                }
                _ => false,
            }),
            _ => true,
        })
        .collect();
    (keep, spent)
}

/// The same laws with three premise columns, padded with `(none)`, for a Vec.
pub fn fixed_columns(text: &str) -> String {
    let vector = regex::Regex::new(r"\(vec-of ([^()]*)\)").unwrap();
    vector
        .replace_all(text, |c: &regex::Captures| {
            let mut premises: Vec<&str> = c[1].split(' ').collect();
            assert!(premises.len() <= 3);
            premises.resize(3, "(none)");
            premises.join(" ")
        })
        .replace("(sort Premises (Vec Fact))", "(constructor none () Fact)")
        .replace(
            "(Fact String String Premises)",
            "(Fact String String Fact Fact Fact)",
        )
}

fn end_to_end(case: &Case) {
    let mut parts: [[Vec<Duration>; 3]; 5] = Default::default();
    let mut rows = [0; 5];
    for _ in 0..RUNS {
        let (commands, parse) = todays_slice(case);
        let t = Instant::now();
        let mut eg = EGraph::default();
        eg.run_program(commands).unwrap();
        parts[0][0].push(t.elapsed() + Duration::from_secs_f64(parse / 1e3));
        let t = Instant::now();
        for r in ["closure", "diagnostics"] {
            while eg.step_rules(r).unwrap().updated {}
        }
        parts[0][1].push(t.elapsed());
        let t = Instant::now();
        for n in [
            "holds",
            "because",
            "reachable",
            "obligation",
            "unmet-obligation",
            "constraint-governs",
        ] {
            let (terms, _, dag) = eg.function_to_dag(n, CAP, false).unwrap();
            let text: Vec<String> = terms.iter().map(|t| format!("{:?}", dag.get(*t))).collect();
            std::hint::black_box(text);
        }
        parts[0][2].push(t.elapsed());
        rows[0] = eg.num_tuples();
        let (prelude, design, lattice, set) = (
            fixed_columns(PRELUDE),
            fixed_columns(DESIGN),
            fixed_columns(LATTICE),
            fixed_columns(SET),
        );
        for (at, modules) in [
            (1, [PRELUDE, PHASE1, DESIGN, LATTICE]),
            (2, [PRELUDE, PHASE1, DESIGN, SET]),
            (3, [&prelude, PHASE1, &design, &lattice]),
            (4, [&prelude, PHASE1, &design, &set]),
        ] {
            let t = Instant::now();
            let mut w = World::new(&modules).unwrap();
            w.load(&case.request, &case.facts).unwrap();
            parts[at][0].push(t.elapsed());
            let t = Instant::now();
            w.saturate(Limits {
                max_rows: CAP,
                ..Limits::default()
            })
            .unwrap();
            parts[at][1].push(t.elapsed());
            let t = Instant::now();
            // Every fact and every because row, decoded, as on today's side.
            std::hint::black_box(w.decode());
            parts[at][2].push(t.elapsed());
            rows[at] = w.eg.num_tuples();
        }
    }
    println!("\n{} ({} facts)", case.name, case.facts.len());
    println!(
        "  {:<40}{:>10}{:>11}{:>11}{:>10}{:>10}",
        "", "rows", "load", "saturate", "read", "total"
    );
    for (n, name) in [
        "today, this slice only",
        "re-founded, as written (Vec, lattice)",
        "re-founded, set absence",
        "accepted: fixed columns, flag absence",
        "re-founded, fixed columns, set absence",
    ]
    .iter()
    .enumerate()
    {
        let p: Vec<f64> = parts[n].iter().map(|t| median(t.clone())).collect();
        println!(
            "  {name:<40}{:>10}{:>8.1} ms{:>8.1} ms{:>7.1} ms{:>7.1} ms",
            rows[n],
            p[0],
            p[1],
            p[2],
            p.iter().sum::<f64>()
        );
    }
}

/// The absence mechanisms alone, as obligations grow: nine in ten are kept.
fn absence() {
    const BASE: &str =
        "(sort Fact) (constructor Obligation (String) Fact) (constructor Given (String) Fact)
        (constructor Kept (String) Fact) (constructor Unmet (String) Fact) (ruleset c) (ruleset d)
        (rule ((Obligation i) (Given i)) ((Kept i)) :ruleset c)";
    const FLAG: &str = "(function kept? (String) bool :merge (or old new))
        (rule ((Obligation i)) ((set (kept? i) false)) :ruleset c)
        (rule ((Kept i)) ((set (kept? i) true)) :ruleset c)
        (rule ((Obligation i) (= false (kept? i))) ((Unmet i)) :ruleset d)";
    const ONE_SET: &str =
        "(sort Ids (Set String)) (function all-kept () Ids :merge (set-union old new))
        (set (all-kept) (set-empty))
        (rule ((Kept i)) ((set (all-kept) (set-of i))) :ruleset c)
        (rule ((Obligation i) (= k (all-kept)) (set-not-contains k i)) ((Unmet i)) :ruleset d)";
    println!("\nreading absence, as obligations grow");
    println!("  {:>12}{:>14}{:>14}", "obligations", "flag", "set");
    for n in [200, 1000, 3000] {
        let time = |laws: &str| {
            let mut eg = EGraph::default();
            eg.parse_and_run_program(None, &format!("{BASE}\n{laws}"))
                .unwrap();
            eg.update(|mut fs| {
                for i in 0..n {
                    fs.add("Obligation", format!("k{i}"))?;
                    if i % 10 != 0 {
                        fs.add("Given", format!("k{i}"))?;
                    }
                }
                Ok(())
            })
            .unwrap();
            let t = Instant::now();
            for r in ["c", "d"] {
                while eg.step_rules(r).unwrap().updated {}
            }
            t.elapsed()
        };
        let of = |laws: &str| median((0..RUNS).map(|_| time(laws)).collect());
        println!("  {n:>12}{:>11.1} ms{:>11.1} ms", of(FLAG), of(ONE_SET));
    }
}

pub fn run() {
    println!("\n== 5. What it costs ==");
    let edges = |case: &Case| -> Vec<(String, String)> {
        case.facts
            .iter()
            .filter_map(|f| match &f.body {
                Body::Claim {
                    subject,
                    relation,
                    object,
                    ..
                } if relation == "dependsOn" => Some((subject.clone(), object.clone())),
                _ => None,
            })
            .collect()
    };
    let cyclic = {
        let mut e = edges(&inputs::graph(60, 4));
        e.push(("urn:e:C59".into(), "urn:e:C0".into()));
        e
    };
    encodings("a chain of 300", &edges(&inputs::graph(300, 1)));
    encodings(
        "200 components, 8 dependencies each",
        &edges(&inputs::graph(200, 8)),
    );
    encodings(
        "one cycle through 60 components, 4 dependencies each",
        &cyclic,
    );
    absence();
    end_to_end(&inputs::slotted());
    end_to_end(&inputs::graph(200, 1));
    end_to_end(&inputs::graph(200, 8));
}
