//! `rule-eval`'s lowering and `check_auth` against every trace in
//! `conformance/vectors/documents`, or in the `documents` directory under the
//! one the `CONFORMANCE_VECTORS` environment variable names.

use std::collections::BTreeSet;
use std::path::PathBuf;

use rule_eval::{Scope, is_admin_rule, manages_account};
use rule_eval_conformance::documents::{
    JsonPred, JsonPrincipals, JsonScope, JsonScopeError, Lowered, Trace, Verdict, check,
    decode_doc, load_dir,
};
use rule_eval_conformance::{decode_hex, decode_rules};

fn dir() -> PathBuf {
    rule_eval_conformance::vectors_dir().join("documents")
}

fn traces() -> Vec<(PathBuf, Trace)> {
    load_dir(&dir()).unwrap_or_else(|e| panic!("{e}"))
}

#[test]
fn rule_eval_agrees_with_every_document_trace() {
    let traces = traces();
    assert!(!traces.is_empty(), "no document traces found");
    let failures: Vec<String> = traces
        .iter()
        .filter_map(|(path, t)| check(t).err().map(|e| format!("{}: {e}", path.display())))
        .collect();
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// Every admin document is one Perch's validation accepts, as `rule-eval`'s
/// admin checks read it: it keeps an admin rule of either shape, it has no
/// any-contract rule that is not one, and among the rules the Lean model
/// lowers it to is one that manages the account.
#[test]
fn every_admin_document_keeps_an_admin_rule_that_manages_the_account() {
    for (path, t) in traces() {
        if t.scoped.is_some() {
            continue;
        }
        let at = path.display();
        let d = decode_doc(&t.document).unwrap_or_else(|e| panic!("{at}: {e}"));
        assert!(d.rules.iter().any(is_admin_rule), "{at}: no admin rule");
        assert!(
            d.rules
                .iter()
                .filter(|r| matches!(r.scope, Scope::AnyContract))
                .all(is_admin_rule),
            "{at}: an any-contract rule is not an admin rule"
        );
        let Lowered::Ok(lowered) = &t.lowered else {
            panic!("{at}: an admin document's lowering is refused");
        };
        let rules = decode_rules(lowered).unwrap_or_else(|e| panic!("{at}: {e}"));
        let account = decode_hex(&t.account).unwrap_or_else(|e| panic!("{at}: {e}"));
        assert!(
            rules.iter().any(|r| manages_account(r, &account)),
            "{at}: no lowered rule manages the account"
        );
    }
}

/// The traces keep exercising each construct and outcome: removing the last
/// trace that covers one fails this test.
#[test]
fn document_traces_cover_every_construct_and_outcome() {
    let mut seen = BTreeSet::new();
    for (_, t) in traces() {
        seen.insert(if t.scoped.is_some() {
            "scoped document"
        } else {
            "admin document"
        });
        if t.document.recovery.is_some() {
            seen.insert("recovery configured");
        }
        if t.scoped.is_none()
            && !t
                .document
                .rules
                .iter()
                .any(|r| matches!(r.scope, JsonScope::SelfAdmin))
        {
            seen.insert("admin document without a self-admin rule");
        }
        for r in &t.document.rules {
            seen.insert(match r.scope {
                JsonScope::SelfAdmin => "self-admin scope",
                JsonScope::Contract(_) => "contract scope",
                JsonScope::AnyContract => "any-contract scope",
            });
            seen.insert(match r.principals {
                JsonPrincipals::All(_) => "all principals",
                JsonPrincipals::Threshold { .. } => "threshold principals",
            });
            if r.functions.is_none() {
                seen.insert("no function list");
            }
            if r.cap.is_some() {
                seen.insert("cap");
            }
            if r.not_after_ledger.is_some() {
                seen.insert("not-after ledger");
            }
            for c in r.args.iter().flatten() {
                seen.insert(match c.pred {
                    JsonPred::IsSelf => "is-self",
                    JsonPred::AddressEq(_) => "address-eq",
                    JsonPred::StringIn(_) => "string-in",
                    JsonPred::StringPrefix(_) => "string-prefix",
                    JsonPred::U32Eq(_) => "u32-eq",
                });
            }
        }
        match t.lowered {
            Lowered::Ok(_) => {}
            Lowered::Error(JsonScopeError::RecoveryConfigured) => {
                seen.insert("recovery_configured");
            }
            Lowered::Error(JsonScopeError::ExcludedScope) => {
                seen.insert("excluded_scope");
            }
        }
        for a in &t.authorizations {
            seen.insert(match a.expected {
                Verdict::Ok(_) => "accepted",
                Verdict::Refused => "refused",
            });
        }
    }
    let want = [
        "admin document",
        "admin document without a self-admin rule",
        "scoped document",
        "recovery configured",
        "self-admin scope",
        "contract scope",
        "any-contract scope",
        "all principals",
        "threshold principals",
        "no function list",
        "cap",
        "not-after ledger",
        "is-self",
        "address-eq",
        "string-in",
        "string-prefix",
        "u32-eq",
        "recovery_configured",
        "excluded_scope",
        "accepted",
        "refused",
    ];
    let missing: Vec<&str> = want.into_iter().filter(|k| !seen.contains(k)).collect();
    assert!(missing.is_empty(), "no document trace covers: {missing:?}");
}

/// The runner reports a trace whose results `rule-eval` does not reproduce, so
/// a passing run is not vacuous.
#[test]
fn a_wrong_document_expectation_is_reported() {
    let text = std::fs::read_to_string(dir().join("document-capped-approve.json")).unwrap();

    let mut t: Trace = serde_json::from_str(&text).unwrap();
    t.authorizations[1].expected = Verdict::Ok(Vec::new());
    assert!(
        check(&t).is_err(),
        "a refused authorization recorded as accepted passed"
    );

    let mut t: Trace = serde_json::from_str(&text).unwrap();
    t.authorizations[0].expected = Verdict::Refused;
    assert!(
        check(&t).is_err(),
        "an accepted authorization recorded as refused passed"
    );

    let mut t: Trace = serde_json::from_str(&text).unwrap();
    if let Lowered::Ok(rules) = &mut t.lowered {
        rules[1].threshold += 1;
    }
    assert!(check(&t).is_err(), "a changed lowered rule passed");

    let text = std::fs::read_to_string(dir().join("document-scoped-pool.json")).unwrap();
    let mut t: Trace = serde_json::from_str(&text).unwrap();
    t.lowered = Lowered::Error(JsonScopeError::RecoveryConfigured);
    assert!(check(&t).is_err(), "a changed refusal passed");
}
