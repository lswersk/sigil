//! PROTOTYPE, throwaway. Which invariants can a lint hold, reading only the
//! parsed program and the `@law` headers? And what does each planted mistake
//! meet first: egglog, the lint, or nothing?
use crate::world::{DESIGN, LATTICE, PHASE1, PRELUDE, SCHEDULE, World, parse, strata};
use egglog::{
    EGraph,
    ast::{Action, Command, Expr, Fact, GenericExpr, Literal},
};
use std::collections::{BTreeMap, BTreeSet};

const REST: &str = include_str!("signature-rest.egg");
const TODAY: &str = include_str!("../../src/claims/claims.egg");

struct Entry {
    fields: BTreeMap<String, String>,
}

/// The `; @law` headers: `key: value`, continued on deeper-indented lines.
fn headers(text: &str) -> BTreeMap<String, Entry> {
    let mut out: BTreeMap<String, Entry> = BTreeMap::new();
    let (mut law, mut key) = (None::<String>, String::new());
    for line in text.lines() {
        let Some(comment) = line.strip_prefix("; ") else {
            law = None;
            continue;
        };
        if let Some(id) = comment.strip_prefix("@law ") {
            law = Some(id.trim().into());
            out.insert(
                id.trim().into(),
                Entry {
                    fields: BTreeMap::new(),
                },
            );
        } else if let Some(id) = &law {
            let fields = &mut out.get_mut(id).unwrap().fields;
            match comment.split_once(':') {
                Some((k, v)) if !comment.starts_with(' ') => {
                    key = k.into();
                    fields.insert(key.clone(), v.trim().into());
                }
                _ => fields
                    .entry(key.clone())
                    .or_default()
                    .push_str(&format!(" {}", comment.trim())),
            }
        }
    }
    out
}

fn walk(e: &Expr, calls: &mut BTreeSet<String>, literals: &mut Vec<String>) {
    match e {
        GenericExpr::Call(_, head, args) => {
            calls.insert(head.clone());
            args.iter().for_each(|a| walk(a, calls, literals));
        }
        GenericExpr::Lit(_, Literal::Bool(_)) | GenericExpr::Var(..) => {}
        GenericExpr::Lit(_, l) => literals.push(l.to_string()),
    }
}

pub fn lint(modules: &[&str]) -> Vec<String> {
    let text = modules.join("\n");
    let program = match parse(&text) {
        Ok(p) => p,
        Err(e) => return vec![e],
    };
    let Ok([Command::RunSchedule(schedule)]) =
        parse(SCHEDULE).map(|s| <[Command; 1]>::try_from(s).unwrap())
    else {
        return vec!["schedule.egg holds one run-schedule".into()];
    };
    let order = strata(&schedule).unwrap_or_default();
    let laws = headers(&text);
    let (mut out, mut rulesets, mut functions, mut signature, mut words) = (
        Vec::new(),
        Vec::new(),
        BTreeSet::new(),
        BTreeSet::new(),
        BTreeSet::new(),
    );
    for c in &program {
        match c {
            Command::AddRuleset(_, n) => rulesets.push(n.clone()),
            Command::Function { name, .. } => drop(functions.insert(name.clone())),
            Command::Constructor { name, .. } | Command::Relation { name, .. } => {
                drop(signature.insert(name.clone()))
            }
            Command::Datatype { name, variants, .. } if name == "Word" => {
                words.extend(variants.iter().map(|v| v.name.clone()));
            }
            Command::Action(Action::Union(..)) => out.push("a union outside any ADR".into()),
            _ => {}
        }
    }
    if rulesets != order {
        out.push(format!(
            "declared strata {rulesets:?} are not the scheduled ones {order:?}"
        ));
    }
    let mut variants: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let (mut written, mut read): (BTreeMap<String, usize>, Vec<(String, String, usize)>) =
        Default::default();
    let stratum = |r: &str| order.iter().position(|s| s == r).unwrap_or(usize::MAX);
    for rule in program.iter().filter_map(|c| match c {
        Command::Rule { rule } => Some(rule),
        _ => None,
    }) {
        let name = &rule.name;
        let Some((law, entry)) = laws
            .iter()
            .filter(|(id, _)| name == *id || name.starts_with(&format!("{id}/")))
            .max_by_key(|(id, _)| id.len())
        else {
            out.push(format!("{name}: no catalog entry"));
            continue;
        };
        let variant = name
            .strip_prefix(law.as_str())
            .unwrap()
            .trim_start_matches('/');
        let bookkeeping = variant.starts_with("absence-");
        if !bookkeeping {
            variants
                .entry(law.clone())
                .or_default()
                .insert(variant.into());
        }
        if entry.fields.get("stratum") != Some(&rule.ruleset) {
            out.push(format!(
                "{name}: runs in {}, its entry says {}",
                rule.ruleset, entry.fields["stratum"]
            ));
        }
        let (mut calls, mut literals) = (BTreeSet::new(), Vec::new());
        for fact in &rule.body {
            match fact {
                Fact::Eq(_, a, b) => {
                    walk(a, &mut calls, &mut literals);
                    walk(b, &mut calls, &mut literals)
                }
                Fact::Fact(e) => walk(e, &mut calls, &mut literals),
            }
        }
        for l in literals {
            out.push(format!("{name}: literal {l} in a rule body"));
        }
        read.extend(
            calls
                .intersection(&functions)
                .map(|f| (name.clone(), f.clone(), stratum(&rule.ruleset))),
        );
        match rule.head.0.as_slice() {
            [Action::Set(_, f, ..)] if bookkeeping => {
                let at = written.entry(f.clone()).or_default();
                *at = (*at).max(stratum(&rule.ruleset));
            }
            [Action::Expr(_, GenericExpr::Call(_, because, args))]
                if because == "because" && !bookkeeping =>
            {
                let said = |e: &Expr| match e {
                    GenericExpr::Lit(_, Literal::String(s)) => s.clone(),
                    _ => String::new(),
                };
                if (said(&args[1]).as_str(), said(&args[2]).as_str()) != (law.as_str(), variant) {
                    out.push(format!(
                        "{name}: its provenance says {}/{}",
                        said(&args[1]),
                        said(&args[2])
                    ));
                }
            }
            _ => out.push(format!("{name}: states a conclusion without a because row")),
        }
    }
    for (rule, function, at) in read {
        if written.get(&function).is_some_and(|w| *w >= at) {
            out.push(format!(
                "{rule}: reads {function} in the stratum that still writes it"
            ));
        }
    }
    for (law, entry) in &laws {
        let listed: BTreeSet<String> = match entry.fields.get("variants").map(String::as_str) {
            Some(v) if v.starts_with('(') => [String::new()].into(),
            Some(v) => v.split(", ").map(Into::into).collect(),
            None => BTreeSet::new(),
        };
        let have = variants.remove(law).unwrap_or_default();
        if listed != have {
            out.push(format!(
                "{law}: entry lists variants {listed:?}, rules are {have:?}"
            ));
        }
        let axiom = entry.fields.get("axiom").cloned().unwrap_or_default();
        for word in axiom
            .split(|c: char| !c.is_alphanumeric())
            .filter(|w| w.starts_with(|c: char| c.is_uppercase()))
        {
            if !signature.contains(word) {
                out.push(format!(
                    "{law}: axiom uses {word}, which is not in the signature"
                ));
            }
        }
    }
    // The shared-meaning table says something about every word.
    if text.contains("AnsweredBy") {
        let said: BTreeSet<String> = program
            .iter()
            .filter_map(|c| match c {
                Command::Action(Action::Expr(_, GenericExpr::Call(_, t, args)))
                    if ["AnsweredBy", "AnsweredByLaw", "Shorthand", "NotCompared"]
                        .contains(&t.as_str()) =>
                {
                    match &args[0] {
                        GenericExpr::Call(_, w, _) => Some(w.clone()),
                        _ => None,
                    }
                }
                _ => None,
            })
            .collect();
        for w in words.difference(&said) {
            out.push(format!("shared-meaning table: nothing about {w}"));
        }
    }
    out
}

pub fn run() {
    println!("\n== 4. Can a lint hold the invariants, and who catches a mistake? ==\n");
    let found = lint(&[PRELUDE, PHASE1, DESIGN, LATTICE, REST]);
    println!(
        "lint over the prototype's own laws and the draft signature: {}",
        if found.is_empty() {
            "clean".into()
        } else {
            found.join("\n  ")
        }
    );
    let rest = World::new(&[PRELUDE, REST]);
    println!(
        "draft signature for the other laws and worlds loads: {}\n",
        rest.map_or_else(|e| e, |_| "yes".into())
    );

    // what, (from, to) in the new laws, (from, to) in today's
    type Edit = (&'static str, &'static str);
    let planted: &[(&str, Edit, Edit)] = &[
        (
            "a misspelt word",
            ("f r a (requires) c", "f r a (require) c"),
            ("sec a \"requires\" c", "sec a \"require\" c"),
        ),
        (
            "word and object swapped",
            ("(Holds b (provides) c)", "(Holds b c (provides))"),
            ("(holds b \"provides\" c)", "(holds b c \"provides\")"),
        ),
        (
            "a word left bare",
            ("(Holds a (dependsOn) b)", "(Holds a dependsOn b)"),
            ("(holds a \"dependsOn\" b)", "(holds a dependsOn b)"),
        ),
        (
            "a ruleset nothing runs",
            (
                "(vec-of so-far depends)))\n      :ruleset closure",
                "(vec-of so-far depends)))\n      :ruleset late",
            ),
            (
                "\"dependency-transitive\" b)) :ruleset closure",
                "\"dependency-transitive\" b)) :ruleset late",
            ),
        ),
        (
            "absence read too early",
            (":ruleset diagnostics :name", ":ruleset closure :name"),
            (
                "((unmet-obligation id s p o)) :ruleset diagnostics",
                "((unmet-obligation id s p o)) :ruleset closure",
            ),
        ),
        (
            "a conclusion with no reason",
            (
                "((because (Kept id) \"design/obligation-kept\" \"owner\" (vec-of owed met)))",
                "((Kept id))",
            ),
            (
                "((reachable a b) (because a \"reachable\" b \"dependency-direct\" b))",
                "((reachable a b))",
            ),
        ),
        (
            "the wrong law named as the reason",
            (
                "\"design/reachable\" \"transitive\"",
                "\"design/reachable\" \"direct\"",
            ),
            ("\"dependency-transitive\"", "\"dependency-direct\""),
        ),
        (
            "a claim id where an entity goes",
            (
                "(Obligation id a (provides) c) \"design",
                "(Obligation a id (provides) c) \"design",
            ),
            (
                "((obligation id a \"provides\" c)\n",
                "((obligation a id \"provides\" c)\n",
            ),
        ),
        (
            "a legal but wrong constant",
            ("(dependsOn) b)) (= met", "(uses) b)) (= met"),
            (
                "(holds a \"dependsOn\" b) (holds b \"provides\" c))\n      ((set",
                "(holds a \"uses\" b) (holds b \"provides\" c))\n      ((set",
            ),
        ),
    ];
    println!("{:<36}{:<14}today", "planted mistake", "re-founded");
    for (what, (from, to), (was, now)) in planted {
        let late = "\n(ruleset late)\n";
        let extra = if what.contains("ruleset") { late } else { "" };
        let laws = format!("{DESIGN}{LATTICE}");
        assert!(
            laws.contains(from) && TODAY.contains(was),
            "{what}: nothing to edit"
        );
        let laws = laws.replacen(from, to, 1);
        let new = match World::new(&[PRELUDE, extra, PHASE1, &laws]) {
            Err(_) => "egglog",
            Ok(_) if !lint(&[PRELUDE, extra, PHASE1, &laws]).is_empty() => "lint",
            Ok(_) if crate::fixtures_notice(&laws) => "fixtures",
            Ok(_) => "NOTHING",
        };
        let text = format!(
            "{}{}",
            TODAY.replace(
                "(ruleset diagnostics)",
                &format!("(ruleset diagnostics){extra}")
            ),
            ""
        )
        .replacen(was, now, 1);
        let old = match EGraph::default().parse_and_run_program(None, &text) {
            Err(_) => "egglog",
            Ok(_) => "nothing static",
        };
        println!("{what:<36}{new:<14}{old}");
    }
}
