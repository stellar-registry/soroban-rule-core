//! The lowering of documents: what `lower`, `lower_scoped`, `excluded` and
//! `recovery_contracts` build, what `is_admin_rule` and `manages_account` say
//! of the admin rule, and, through `allows` and `check_auth`, the verdicts
//! Perch's installed rules give on the same calls (the probes of Perch's own
//! harness, run on OpenZeppelin's smart account in `soroban-env-host`).

mod common;

use common::*;
use rule_eval::{
    AMOUNT_ARG, ArgConstraint, AuthRoot, Cond, Context, Doc, DocCap, DocRule, Functions,
    MAX_STRING_LEN, Pred, Principals, Recovery, Refusal, Rule, Scope, ScopeError, Signer,
    SignerDecl, Target, Val, ZkFactor, allows, any_contract_excluded_functions, check_auth,
    empty_record, excluded, is_admin_rule, lower, lower_scoped, manages_account,
    recovery_contracts, recovery_rule, u32_xdr,
};

const ACCOUNT: &str = "account";
const TOKEN: &str = "token";

fn ci() -> Signer {
    external("verifier", "ci-key")
}

fn ops() -> Signer {
    delegated("ops")
}

fn decls() -> Vec<SignerDecl> {
    vec![
        SignerDecl {
            id: b("ci"),
            signer: ci(),
        },
        SignerDecl {
            id: b("ops"),
            signer: ops(),
        },
    ]
}

/// A document rule on `TOKEN` that `ci` must sign.
fn doc_rule(functions: Option<&[&str]>) -> DocRule {
    DocRule {
        scope: Scope::Contract(b(TOKEN)),
        auth_root: None,
        principals: Principals::All(vec![b("ci")]),
        functions: functions.map(|fs| fs.iter().map(|f| b(f)).collect()),
        args: None,
        not_after_ledger: None,
        cap: None,
    }
}

fn doc(rules: Vec<DocRule>) -> Doc {
    Doc {
        signers: decls(),
        rules,
        recovery: None,
    }
}

fn with_args(r: DocRule, args: Vec<ArgConstraint>) -> DocRule {
    DocRule {
        args: Some(args),
        ..r
    }
}

fn capped_rule(r: DocRule) -> DocRule {
    DocRule {
        cap: Some(DocCap {
            limit: 10,
            period_ledgers: 1000,
        }),
        ..r
    }
}

fn arg(index: u32, pred: Pred) -> ArgConstraint {
    ArgConstraint { index, pred }
}

fn token_call(function: &str, args: Vec<Val>) -> Context {
    call(TOKEN, function, args)
}

fn transfer(amount: i128) -> Context {
    token_call(
        "transfer",
        vec![
            Val::Address(b("a")),
            Val::Address(b("b")),
            Val::I128(amount),
        ],
    )
}

/// Whether the rules accept `ctx`, chosen for rule 0, signed by `signers`,
/// at ledger `now`, from empty records.
fn accepted(rules: &[Rule], ctx: Context, signers: &[Signer], now: u32) -> bool {
    let records: Vec<_> = rules.iter().map(|_| empty_record()).collect();
    check_auth(rules, &records, &[ctx], &[0], signers, now, 0).is_ok()
}

fn refusal(rules: &[Rule], ctx: Context, signers: &[Signer], now: u32) -> Option<Refusal> {
    let records: Vec<_> = rules.iter().map(|_| empty_record()).collect();
    check_auth(rules, &records, &[ctx], &[0], signers, now, 0).err()
}

// ---------------------------------------------------------------------------
// What the lowering builds.

#[test]
fn a_rule_without_a_function_list_lowers_to_the_wildcard() {
    let rules = lower(&doc(vec![doc_rule(None)]), &b(ACCOUNT));
    assert_eq!(rules.len(), 1);
    assert!(functions_eq(&rules[0].functions, &any_except(&[])));
    assert!(target_eq(&rules[0].target, &Target::Contract(b(TOKEN))));
    assert!(rules[0].conds.is_empty());
    assert!(rules[0].cap.is_none() && rules[0].valid_until.is_none());
    assert!(rules[0].generation.is_none());
}

#[test]
fn a_function_list_lowers_to_the_same_list() {
    let rules = lower(
        &doc(vec![doc_rule(Some(&["publish", "yank"]))]),
        &b(ACCOUNT),
    );
    assert!(functions_eq(
        &rules[0].functions,
        &only(&["publish", "yank"])
    ));
}

#[test]
fn a_self_admin_rule_lowers_to_the_account() {
    let r = DocRule {
        scope: Scope::SelfAdmin,
        ..doc_rule(None)
    };
    let rules = lower(&doc(vec![r]), &b(ACCOUNT));
    assert!(target_eq(&rules[0].target, &Target::Contract(b(ACCOUNT))));
}

#[test]
fn principals_lower_to_their_signers_and_threshold() {
    let all = DocRule {
        principals: Principals::All(vec![b("ci"), b("ops")]),
        ..doc_rule(None)
    };
    let two_of = DocRule {
        principals: Principals::Threshold(vec![b("ops"), b("ci"), b("missing")], 1),
        ..doc_rule(None)
    };
    let rules = lower(&doc(vec![all, two_of]), &b(ACCOUNT));
    assert_eq!(rules[0].signers.len(), 2);
    assert!(ref_signer_eq(&rules[0].signers[0], &ci()));
    assert!(ref_signer_eq(&rules[0].signers[1], &ops()));
    assert_eq!(rules[0].threshold, 2);
    // An id no signer is declared under names none.
    assert_eq!(rules[1].signers.len(), 2);
    assert!(ref_signer_eq(&rules[1].signers[0], &ops()));
    assert_eq!(rules[1].threshold, 1);
}

#[test]
fn the_first_declaration_of_an_id_is_the_one_used() {
    let mut d = doc(vec![doc_rule(None)]);
    d.signers.push(SignerDecl {
        id: b("ci"),
        signer: delegated("other"),
    });
    let rules = lower(&d, &b(ACCOUNT));
    assert!(ref_signer_eq(&rules[0].signers[0], &ci()));
}

#[test]
fn not_after_ledger_lowers_to_the_ledger_before() {
    let r = DocRule {
        not_after_ledger: Some(600),
        ..doc_rule(Some(&["publish"]))
    };
    let rules = lower(&doc(vec![r]), &b(ACCOUNT));
    assert_eq!(rules[0].valid_until, Some(599));
}

#[test]
fn argument_predicates_lower_in_order() {
    let r = with_args(
        doc_rule(Some(&["f"])),
        vec![
            arg(0, Pred::IsSelf),
            arg(1, Pred::AddressEq(b("dest"))),
            arg(2, Pred::U32Eq(1000)),
            arg(3, Pred::StringPrefix(b("pkg_"))),
        ],
    );
    let rules = lower(&doc(vec![r]), &b(ACCOUNT));
    let want = [
        Cond::ArgEq(0, Val::Address(b(ACCOUNT))),
        Cond::ArgEq(1, Val::Address(b("dest"))),
        Cond::ArgEq(2, Val::Other(vec![0, 0, 0, 3, 0, 0, 3, 232])),
        Cond::ArgStrPrefix(3, b("pkg_")),
    ];
    assert_eq!(rules[0].conds.len(), want.len());
    for (c, w) in rules[0].conds.iter().zip(&want) {
        assert!(cond_eq(c, w));
    }
}

#[test]
fn u32_xdr_is_the_discriminant_then_the_value_big_endian() {
    assert_eq!(u32_xdr(0), vec![0, 0, 0, 3, 0, 0, 0, 0]);
    assert_eq!(u32_xdr(1000), vec![0, 0, 0, 3, 0, 0, 3, 232]);
    assert_eq!(
        u32_xdr(0x0102_0304),
        vec![0, 0, 0, 3, 0x01, 0x02, 0x03, 0x04]
    );
    assert_eq!(u32_xdr(u32::MAX), vec![0, 0, 0, 3, 255, 255, 255, 255]);
}

#[test]
fn string_in_drops_values_longer_than_256_bytes() {
    let long = vec![b'a'; MAX_STRING_LEN + 1];
    let edge = vec![b'e'; MAX_STRING_LEN];
    let r = with_args(
        doc_rule(Some(&["f"])),
        vec![arg(
            0,
            Pred::StringIn(vec![long.clone(), b("ok"), edge.clone()]),
        )],
    );
    let rules = lower(&doc(vec![r]), &b(ACCOUNT));
    assert!(cond_eq(
        &rules[0].conds[0],
        &Cond::ArgIn(0, vec![Val::String(b("ok")), Val::String(edge)])
    ));
}

#[test]
fn a_capped_rule_lowers_to_transfer_its_amount_and_its_cap() {
    let rules = lower(
        &doc(vec![
            capped_rule(doc_rule(Some(&["approve", "transfer"]))),
            capped_rule(doc_rule(None)),
            capped_rule(doc_rule(Some(&["approve"]))),
        ]),
        &b(ACCOUNT),
    );
    assert!(functions_eq(&rules[0].functions, &only(&["transfer"])));
    assert!(functions_eq(&rules[1].functions, &only(&["transfer"])));
    assert!(functions_eq(&rules[2].functions, &only(&[])));
    for r in &rules {
        assert_eq!(r.conds.len(), 1);
        assert!(cond_eq(
            &r.conds[0],
            &Cond::ArgI128AtMost(AMOUNT_ARG, i128::MAX)
        ));
        assert!(cap_eq(&r.cap, &Some(cap(10, 1000, AMOUNT_ARG))));
    }
}

#[test]
fn recovery_adds_the_recovery_rule_last() {
    let mut d = doc(vec![doc_rule(None)]);
    d.recovery = Some(Recovery {
        controller: b("controller"),
        zk: None,
    });
    let rules = lower(&d, &b(ACCOUNT));
    assert_eq!(rules.len(), 2);
    assert!(rule_eq(&rules[1], &recovery_rule(&b(ACCOUNT))));
    assert!(target_eq(&rules[1].target, &Target::Contract(b(ACCOUNT))));
    assert!(functions_eq(&rules[1].functions, &only(&["apply_doc"])));
    assert!(rules[1].signers.is_empty() && rules[1].threshold == 0);
}

// ---------------------------------------------------------------------------
// The lowered rules on chain's calls: Perch's probes.

#[test]
fn a_capped_rule_listing_approve_authorizes_only_transfer() {
    let rules = lower(
        &doc(vec![capped_rule(doc_rule(Some(&["transfer", "approve"])))]),
        &b(ACCOUNT),
    );
    assert!(accepted(&rules, transfer(5), &[ci()], 500));
    let approve = token_call(
        "approve",
        vec![
            Val::Address(b("a")),
            Val::Address(b("s")),
            Val::I128(5),
            Val::Other(u32_xdr(1000)),
        ],
    );
    assert!(matches!(
        refusal(&rules, approve, &[ci()], 500),
        Some(Refusal::NotAllowed)
    ));
}

#[test]
fn a_capped_rule_without_functions_authorizes_only_transfer() {
    let rules = lower(&doc(vec![capped_rule(doc_rule(None))]), &b(ACCOUNT));
    assert!(accepted(&rules, transfer(5), &[ci()], 500));
    let burn = token_call("burn", vec![Val::Address(b("a")), Val::I128(5)]);
    assert!(!accepted(&rules, burn, &[ci()], 500));
}

#[test]
fn a_capped_transfer_needs_an_i128_amount() {
    let rules = lower(&doc(vec![capped_rule(doc_rule(None))]), &b(ACCOUNT));
    let no_amount = token_call(
        "transfer",
        vec![Val::Address(b("a")), Val::Address(b("b")), Val::U64(5)],
    );
    assert!(!allows(&rules, &no_amount, &[ci()]));
    assert!(matches!(
        refusal(&rules, no_amount, &[ci()], 500),
        Some(Refusal::NotAllowed)
    ));
}

#[test]
fn a_capped_rule_charges_up_to_its_limit() {
    let rules = lower(&doc(vec![capped_rule(doc_rule(None))]), &b(ACCOUNT));
    let records = vec![empty_record()];
    let after = check_auth(&rules, &records, &[transfer(10)], &[0], &[ci()], 500, 0)
        .ok()
        .unwrap();
    assert!(check_auth(&rules, &after, &[transfer(1)], &[0], &[ci()], 501, 0).is_err());
}

#[test]
fn an_extra_authenticated_signer_is_refused() {
    let rules = lower(&doc(vec![doc_rule(Some(&["transfer"]))]), &b(ACCOUNT));
    assert!(accepted(&rules, transfer(5), &[ci()], 500));
    assert!(matches!(
        refusal(
            &rules,
            transfer(5),
            &[ci(), external("verifier", "stranger")],
            500
        ),
        Some(Refusal::UnauthorizedSigner)
    ));
}

#[test]
fn not_after_ledger_600_authorizes_at_599_and_not_at_600() {
    let r = DocRule {
        not_after_ledger: Some(600),
        ..doc_rule(Some(&["publish"]))
    };
    let rules = lower(&doc(vec![r]), &b(ACCOUNT));
    let publish = || token_call("publish", vec![]);
    assert!(accepted(&rules, publish(), &[ci()], 599));
    assert!(matches!(
        refusal(&rules, publish(), &[ci()], 600),
        Some(Refusal::Expired)
    ));
}

#[test]
fn an_over_long_string_in_value_never_matches() {
    let long = vec![b'a'; 300];
    let r = with_args(
        doc_rule(Some(&["f"])),
        vec![arg(0, Pred::StringIn(vec![long.clone(), b("ok")]))],
    );
    let rules = lower(&doc(vec![r]), &b(ACCOUNT));
    assert!(accepted(
        &rules,
        token_call("f", vec![Val::String(b("ok"))]),
        &[ci()],
        500
    ));
    assert!(!accepted(
        &rules,
        token_call("f", vec![Val::String(long)]),
        &[ci()],
        500
    ));
}

#[test]
fn a_constraint_free_rule_allows_every_function() {
    let rules = lower(&doc(vec![doc_rule(None)]), &b(ACCOUNT));
    let anything = token_call("anything_at_all", vec![Val::Other(u32_xdr(42))]);
    assert!(accepted(&rules, anything, &[ci()], 500));
    assert!(!accepted(&rules, token_call("f", vec![]), &[], 500));
}

#[test]
fn string_prefix_reads_strings_not_symbols() {
    let r = with_args(
        doc_rule(Some(&["f"])),
        vec![arg(0, Pred::StringPrefix(b("pkg_")))],
    );
    let rules = lower(&doc(vec![r]), &b(ACCOUNT));
    let f = |v: Val| token_call("f", vec![v]);
    assert!(accepted(&rules, f(Val::String(b("pkg_a"))), &[ci()], 500));
    assert!(!accepted(&rules, f(Val::String(b("pk"))), &[ci()], 500));
    assert!(!accepted(&rules, f(Val::Symbol(b("pkg_a"))), &[ci()], 500));
}

#[test]
fn u32_eq_matches_the_u32_argument_and_nothing_else() {
    let r = with_args(doc_rule(Some(&["f"])), vec![arg(0, Pred::U32Eq(7))]);
    let rules = lower(&doc(vec![r]), &b(ACCOUNT));
    let f = |v: Val| token_call("f", vec![v]);
    assert!(allows(&rules, &f(Val::Other(u32_xdr(7))), &[ci()]));
    assert!(!allows(&rules, &f(Val::Other(u32_xdr(8))), &[ci()]));
    assert!(!allows(&rules, &f(Val::U64(7)), &[ci()]));
}

#[test]
fn the_recovery_rule_allows_any_apply_doc_on_the_account() {
    let mut d = doc(vec![]);
    d.recovery = Some(Recovery {
        controller: b("controller"),
        zk: None,
    });
    let rules = lower(&d, &b(ACCOUNT));
    let apply = call(ACCOUNT, "apply_doc", vec![Val::Bytes(b("target"))]);
    assert!(accepted(&rules, apply, &[], 500));
    assert!(!accepted(
        &rules,
        call(ACCOUNT, "execute", vec![]),
        &[],
        500
    ));
    assert!(!accepted(
        &rules,
        call(TOKEN, "apply_doc", vec![]),
        &[],
        500
    ));
}

// ---------------------------------------------------------------------------
// Scoped documents.

fn admin() -> Doc {
    let mut d = doc(vec![DocRule {
        scope: Scope::SelfAdmin,
        ..doc_rule(None)
    }]);
    d.recovery = Some(Recovery {
        controller: b("controller"),
        zk: Some(ZkFactor {
            adapter: b("adapter"),
            pool: b("pool"),
        }),
    });
    d
}

#[test]
fn the_excluded_set_is_the_account_and_the_recovery_contracts() {
    assert_eq!(
        excluded(&admin(), &b(ACCOUNT)),
        vec![b(ACCOUNT), b("controller"), b("adapter"), b("pool")]
    );
    let guardians_only = Doc {
        recovery: Some(Recovery {
            controller: b("controller"),
            zk: None,
        }),
        ..doc(vec![])
    };
    assert_eq!(
        excluded(&guardians_only, &b(ACCOUNT)),
        vec![b(ACCOUNT), b("controller")]
    );
    assert_eq!(excluded(&doc(vec![]), &b(ACCOUNT)), vec![b(ACCOUNT)]);
}

#[test]
fn a_scoped_document_is_stamped_with_the_generation() {
    let ex = excluded(&admin(), &b(ACCOUNT));
    let rules = lower_scoped(&doc(vec![doc_rule(None)]), &b(ACCOUNT), &ex, 7)
        .ok()
        .unwrap();
    assert_eq!(rules.len(), 1);
    assert_eq!(rules[0].generation, Some(7));
    let records = vec![empty_record()];
    let ok = check_auth(&rules, &records, &[transfer(1)], &[0], &[ci()], 500, 7);
    assert!(ok.is_ok());
    let stale = check_auth(&rules, &records, &[transfer(1)], &[0], &[ci()], 500, 8);
    assert!(matches!(stale, Err(Refusal::StaleGeneration)));
}

#[test]
fn a_scoped_document_naming_an_excluded_contract_is_refused() {
    let ex = excluded(&admin(), &b(ACCOUNT));
    for scope in [
        Scope::SelfAdmin,
        Scope::AnyContract,
        Scope::Contract(b(ACCOUNT)),
        Scope::Contract(b("controller")),
        Scope::Contract(b("adapter")),
        Scope::Contract(b("pool")),
    ] {
        let sd = doc(vec![
            doc_rule(None),
            DocRule {
                scope,
                ..doc_rule(None)
            },
        ]);
        assert!(matches!(
            lower_scoped(&sd, &b(ACCOUNT), &ex, 0),
            Err(ScopeError::ExcludedScope)
        ));
    }
}

#[test]
fn a_scoped_document_never_reaches_the_account_whatever_set_it_is_given() {
    let sd = doc(vec![DocRule {
        scope: Scope::Contract(b(ACCOUNT)),
        ..doc_rule(None)
    }]);
    assert!(matches!(
        lower_scoped(&sd, &b(ACCOUNT), &[], 0),
        Err(ScopeError::ExcludedScope)
    ));
}

#[test]
fn a_scoped_document_with_an_any_contract_rule_is_refused_whatever_set_it_is_given() {
    let sd = doc(vec![DocRule {
        scope: Scope::AnyContract,
        ..doc_rule(None)
    }]);
    assert!(matches!(
        lower_scoped(&sd, &b(ACCOUNT), &[], 0),
        Err(ScopeError::ExcludedScope)
    ));
}

#[test]
fn a_scoped_document_with_recovery_is_refused() {
    let mut sd = doc(vec![doc_rule(None)]);
    sd.recovery = Some(Recovery {
        controller: b("controller"),
        zk: None,
    });
    assert!(matches!(
        lower_scoped(&sd, &b(ACCOUNT), &[], 0),
        Err(ScopeError::RecoveryConfigured)
    ));
}

#[test]
fn scoped_rules_allow_nothing_on_the_excluded_set() {
    let ex = excluded(&admin(), &b(ACCOUNT));
    let rules = lower_scoped(&doc(vec![doc_rule(None)]), &b(ACCOUNT), &ex, 0)
        .ok()
        .unwrap();
    for contract in [ACCOUNT, "controller", "adapter", "pool"] {
        assert!(!allows(&rules, &call(contract, "f", vec![]), &[ci()]));
    }
    assert!(allows(&rules, &token_call("f", vec![]), &[ci()]));
}

#[test]
fn admin_rules_carry_no_generation_and_authorize_in_every_generation() {
    let rules = lower(&admin(), &b(ACCOUNT));
    assert!(rules.iter().all(|r| r.generation.is_none()));
    let records: Vec<_> = rules.iter().map(|_| empty_record()).collect();
    for generation in [0, 1, u64::MAX] {
        let admin_call = [call(ACCOUNT, "f", vec![])];
        assert!(check_auth(&rules, &records, &admin_call, &[0], &[ci()], 1, generation).is_ok());
        let apply = [call(ACCOUNT, "apply_doc", vec![])];
        assert!(check_auth(&rules, &records, &apply, &[1], &[], 1, generation).is_ok());
    }
}

#[test]
fn self_admin_wildcard_matches_any_function() {
    let rules = lower(&admin(), &b(ACCOUNT));
    assert!(functions_eq(
        &rules[0].functions,
        &Functions::AnyExcept(vec![])
    ));
}

// ---------------------------------------------------------------------------
// Any-contract rules.

/// An admin document whose `ci` signs a self-admin rule and an any-contract
/// rule, with recovery through a controller and a zero-knowledge factor.
fn admin_any() -> Doc {
    let mut d = admin();
    d.rules.push(any_rule());
    d
}

/// An any-contract admin rule that `ci` must sign.
fn any_rule() -> DocRule {
    DocRule {
        scope: Scope::AnyContract,
        ..doc_rule(None)
    }
}

const GUARDIAN_AND_TOKEN_ADMIN: [&str; 6] = [
    "submit_guardian",
    "approve_change",
    "mint",
    "clawback",
    "set_admin",
    "set_authorized",
];

/// Functions of the account an admin rule must reach.
const ACCOUNT_FUNCTIONS: [&str; 5] = ["apply_doc", "execute", "upgrade", "add_signer", "f"];

#[test]
fn the_any_contract_excluded_functions_are_the_guardian_approvals_and_token_admin_functions() {
    let want: Vec<Vec<u8>> = GUARDIAN_AND_TOKEN_ADMIN.iter().map(|f| b(f)).collect();
    assert_eq!(any_contract_excluded_functions(), want);
}

#[test]
fn the_recovery_contracts_are_the_controller_adapter_and_pool() {
    assert_eq!(
        recovery_contracts(&admin()),
        vec![b("controller"), b("adapter"), b("pool")]
    );
    let guardians_only = Doc {
        recovery: Some(Recovery {
            controller: b("controller"),
            zk: None,
        }),
        ..doc(vec![])
    };
    assert_eq!(recovery_contracts(&guardians_only), vec![b("controller")]);
    assert!(recovery_contracts(&doc(vec![])).is_empty());
    let mut ex = vec![b(ACCOUNT)];
    ex.extend(recovery_contracts(&admin()));
    assert_eq!(excluded(&admin(), &b(ACCOUNT)), ex);
}

#[test]
fn an_any_contract_rule_lowers_to_every_contract_but_the_recovery_contracts() {
    let d = admin_any();
    let rules = lower(&d, &b(ACCOUNT));
    assert_eq!(rules.len(), 3);
    let r = &rules[1];
    assert!(target_eq(
        &r.target,
        &Target::AnyExcept(recovery_contracts(&d))
    ));
    let want: Vec<Vec<u8>> = ["controller", "adapter", "pool"]
        .iter()
        .map(|c| b(c))
        .collect();
    assert!(target_eq(&r.target, &Target::AnyExcept(want)));
    assert!(functions_eq(
        &r.functions,
        &any_except(&GUARDIAN_AND_TOKEN_ADMIN)
    ));
    assert!(r.conds.is_empty() && r.cap.is_none() && r.valid_until.is_none());
    assert!(r.generation.is_none() && r.auth_root.is_none());
    assert_eq!(r.threshold, 1);
}

#[test]
fn without_recovery_an_any_contract_rule_excludes_no_contract() {
    let rules = lower(&doc(vec![any_rule()]), &b(ACCOUNT));
    assert!(target_eq(&rules[0].target, &Target::AnyExcept(vec![])));
    assert!(allows(&rules, &call("controller", "f", vec![]), &[ci()]));
    assert!(allows(&rules, &call(ACCOUNT, "f", vec![]), &[ci()]));
}

#[test]
fn an_any_contract_rule_allows_other_contracts_and_functions() {
    let rules = lower(&admin_any(), &b(ACCOUNT));
    for ctx in [
        transfer(5),
        call("dapp", "play", vec![Val::Address(b(ACCOUNT))]),
        call("dapp", "", vec![]),
        call("controllerx", "f", vec![]),
        call("", "f", vec![]),
    ] {
        let records: Vec<_> = rules.iter().map(|_| empty_record()).collect();
        assert!(check_auth(&rules, &records, &[ctx], &[1], &[ci()], 500, 0).is_ok());
    }
}

#[test]
fn an_any_contract_rule_manages_the_account() {
    let rules = lower(&admin_any(), &b(ACCOUNT));
    for function in ACCOUNT_FUNCTIONS {
        let records: Vec<_> = rules.iter().map(|_| empty_record()).collect();
        let ctx = call(ACCOUNT, function, vec![Val::Address(b(ACCOUNT))]);
        assert!(check_auth(&rules, &records, &[ctx], &[1], &[ci()], 500, 0).is_ok());
    }
}

#[test]
fn an_any_contract_rule_allows_nothing_on_the_recovery_contracts() {
    let rules = lower(&admin_any(), &b(ACCOUNT));
    for contract in ["controller", "adapter", "pool"] {
        for function in ["apply_doc", "execute", "upgrade", "f"] {
            let records: Vec<_> = rules.iter().map(|_| empty_record()).collect();
            let ctx = call(contract, function, vec![]);
            assert!(check_auth(&rules, &records, &[ctx], &[1], &[ci()], 500, 0).is_err());
        }
    }
}

#[test]
fn an_any_contract_rule_allows_no_guardian_approval_or_token_admin_function() {
    let rules = lower(&admin_any(), &b(ACCOUNT));
    for contract in [ACCOUNT, TOKEN, "dapp", "other-controller"] {
        for function in GUARDIAN_AND_TOKEN_ADMIN {
            let records: Vec<_> = rules.iter().map(|_| empty_record()).collect();
            let ctx = call(contract, function, vec![Val::Address(b(ACCOUNT))]);
            assert!(check_auth(&rules, &records, &[ctx], &[1], &[ci()], 500, 0).is_err());
        }
    }
}

#[test]
fn an_account_that_is_its_own_controller_is_outside_its_any_contract_rule() {
    let mut d = doc(vec![any_rule()]);
    d.recovery = Some(Recovery {
        controller: b(ACCOUNT),
        zk: None,
    });
    let rules = lower(&d, &b(ACCOUNT));
    let records: Vec<_> = rules.iter().map(|_| empty_record()).collect();
    let ctx = call(ACCOUNT, "execute", vec![]);
    assert!(check_auth(&rules, &records, &[ctx], &[0], &[ci()], 500, 0).is_err());
    assert!(!manages_account(&rules[0], &b(ACCOUNT)));
}

#[test]
fn an_any_contract_rule_allows_no_creation() {
    let rules = lower(&admin_any(), &b(ACCOUNT));
    let records: Vec<_> = rules.iter().map(|_| empty_record()).collect();
    assert!(check_auth(&rules, &records, &[create("wasm")], &[1], &[ci()], 500, 0).is_err());
    assert!(!allows(&rules[1..2], &create(""), &[ci()]));
}

#[test]
fn an_any_contract_rule_needs_its_signers() {
    let mut d = admin_any();
    d.rules[1].principals = Principals::All(vec![b("ci"), b("ops")]);
    let rules = lower(&d, &b(ACCOUNT));
    for contract in ["dapp", ACCOUNT] {
        let ctx = || call(contract, "play", vec![]);
        let records: Vec<_> = rules.iter().map(|_| empty_record()).collect();
        assert!(check_auth(&rules, &records, &[ctx()], &[1], &[ci()], 500, 0).is_err());
        assert!(check_auth(&rules, &records, &[ctx()], &[1], &[ci(), ops()], 500, 0).is_ok());
    }
}

#[test]
fn an_any_contract_rule_listing_functions_keeps_only_the_allowed_ones() {
    let mut d = admin_any();
    d.rules[1].functions = Some(vec![b("play"), b("mint"), b("approve_change")]);
    let rules = lower(&d, &b(ACCOUNT));
    assert!(functions_eq(&rules[1].functions, &only(&["play"])));
}

#[test]
fn a_capped_any_contract_rule_authorizes_only_transfer() {
    let mut d = admin_any();
    d.rules[1] = capped_rule(any_rule());
    let rules = lower(&d, &b(ACCOUNT));
    assert!(functions_eq(&rules[1].functions, &only(&["transfer"])));
    let records: Vec<_> = rules.iter().map(|_| empty_record()).collect();
    assert!(check_auth(&rules, &records, &[transfer(5)], &[1], &[ci()], 500, 0).is_ok());
    let other = call(
        "dapp",
        "transfer",
        vec![Val::Address(b("a")), Val::Address(b("b")), Val::I128(5)],
    );
    assert!(check_auth(&rules, &records, &[other], &[1], &[ci()], 500, 0).is_ok());
    let mint = token_call("mint", vec![Val::Address(b("a")), Val::I128(5)]);
    assert!(check_auth(&rules, &records, &[mint], &[1], &[ci()], 500, 0).is_err());
}

#[test]
fn existing_scopes_lower_as_before() {
    let mut d = admin_any();
    d.rules.push(doc_rule(Some(&["publish"])));
    let rules = lower(&d, &b(ACCOUNT));
    assert!(target_eq(&rules[0].target, &Target::Contract(b(ACCOUNT))));
    assert!(functions_eq(&rules[0].functions, &any_except(&[])));
    assert!(target_eq(&rules[2].target, &Target::Contract(b(TOKEN))));
    assert!(functions_eq(&rules[2].functions, &only(&["publish"])));
}

// ---------------------------------------------------------------------------
// The admin rule: either shape, as `is_admin_rule` and `manages_account` read
// it.

/// A self-admin admin rule that `ci` must sign.
fn self_admin_rule() -> DocRule {
    DocRule {
        scope: Scope::SelfAdmin,
        ..doc_rule(None)
    }
}

#[test]
fn both_shapes_are_admin_rules() {
    assert!(is_admin_rule(&self_admin_rule()));
    assert!(is_admin_rule(&any_rule()));
    assert!(!is_admin_rule(&doc_rule(None)));
    let on_account = DocRule {
        scope: Scope::Contract(b(ACCOUNT)),
        ..doc_rule(None)
    };
    assert!(!is_admin_rule(&on_account));
}

#[test]
fn a_constrained_rule_is_no_admin_rule() {
    for base in [self_admin_rule, any_rule] {
        let listed = DocRule {
            functions: Some(vec![b("execute")]),
            ..base()
        };
        let argued = with_args(base(), vec![arg(0, Pred::IsSelf)]);
        let lapsing = DocRule {
            not_after_ledger: Some(600),
            ..base()
        };
        let capped = capped_rule(base());
        let rooted = DocRule {
            auth_root: Some(AuthRoot {
                contract: b("dapp"),
                function: b("play"),
            }),
            ..base()
        };
        let threshold = DocRule {
            principals: Principals::Threshold(vec![b("ci"), b("ops")], 2),
            ..base()
        };
        let nobody = DocRule {
            principals: Principals::All(vec![]),
            ..base()
        };
        for r in [listed, argued, lapsing, capped, rooted, threshold, nobody] {
            assert!(!is_admin_rule(&r));
        }
    }
}

#[test]
fn both_shapes_lower_to_rules_that_manage_the_account() {
    let rules = lower(&admin_any(), &b(ACCOUNT));
    assert!(manages_account(&rules[0], &b(ACCOUNT)));
    assert!(manages_account(&rules[1], &b(ACCOUNT)));
    // The recovery rule asks for no signer.
    assert!(!manages_account(&rules[2], &b(ACCOUNT)));
    let on_token = lower(&doc(vec![doc_rule(None)]), &b(ACCOUNT));
    assert!(!manages_account(&on_token[0], &b(ACCOUNT)));
}

#[test]
fn a_rule_asking_for_more_than_its_signers_does_not_manage_the_account() {
    let rules = lower(&admin_any(), &b(ACCOUNT));
    let base = || copy_rule(&rules[1]);
    let not_managing = [
        Rule {
            target: Target::AnyExcept(vec![b(ACCOUNT)]),
            ..base()
        },
        Rule {
            target: Target::Contract(b(TOKEN)),
            ..base()
        },
        Rule {
            functions: only(&["execute"]),
            ..base()
        },
        Rule {
            functions: any_except(&["execute"]),
            ..base()
        },
        Rule {
            conds: vec![Cond::ArgEq(0, Val::Bool(true))],
            ..base()
        },
        capped(base(), cap(10, 1000, AMOUNT_ARG)),
        valid_until(base(), 599),
        issued(base(), 0),
        Rule {
            auth_root: Some(AuthRoot {
                contract: b("dapp"),
                function: b("play"),
            }),
            ..base()
        },
        Rule {
            signers: vec![],
            threshold: 0,
            ..base()
        },
        Rule {
            signers: vec![ci(), ops()],
            threshold: 1,
            ..base()
        },
        Rule {
            threshold: 2,
            ..base()
        },
    ];
    for r in &not_managing {
        assert!(!manages_account(r, &b(ACCOUNT)));
    }
    let managing = [
        Rule {
            functions: any_except(&[]),
            ..base()
        },
        Rule {
            functions: any_except(&["mint", "submit_guardian"]),
            ..base()
        },
        Rule {
            target: Target::Contract(b(ACCOUNT)),
            ..base()
        },
        Rule {
            signers: vec![ci(), ops()],
            threshold: 2,
            ..base()
        },
    ];
    for r in &managing {
        assert!(manages_account(r, &b(ACCOUNT)));
    }
}

#[test]
fn admin_survives_with_only_the_merged_rule() {
    let mut d = doc(vec![any_rule()]);
    d.recovery = admin().recovery;
    assert!(d.rules.iter().all(|r| !matches!(r.scope, Scope::SelfAdmin)));
    assert!(d.rules.iter().any(is_admin_rule));
    let rules = lower(&d, &b(ACCOUNT));
    assert_eq!(rules.len(), 2);
    assert!(rules.iter().any(|r| manages_account(r, &b(ACCOUNT))));
    for function in ACCOUNT_FUNCTIONS {
        let records: Vec<_> = rules.iter().map(|_| empty_record()).collect();
        let ctx = call(ACCOUNT, function, vec![]);
        assert!(check_auth(&rules, &records, &[ctx], &[0], &[ci()], 500, 0).is_ok());
        let ctx = call(ACCOUNT, function, vec![]);
        assert!(check_auth(&rules, &records, &[ctx], &[0], &[ops()], 500, 0).is_err());
    }
    let records: Vec<_> = rules.iter().map(|_| empty_record()).collect();
    assert!(check_auth(&rules, &records, &[transfer(5)], &[0], &[ci()], 500, 0).is_ok());
    for contract in ["controller", "adapter", "pool"] {
        let ctx = call(contract, "f", vec![]);
        assert!(check_auth(&rules, &records, &[ctx], &[0], &[ci()], 500, 0).is_err());
    }
}
