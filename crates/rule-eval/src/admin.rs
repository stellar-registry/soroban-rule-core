//! The account's admin rule.
//!
//! An admin rule lets its signers manage the account with nothing else asked
//! of them, and never lapses. It has two shapes, both accepted:
//!
//! - a self-admin rule, which lowers to every function of the account;
//! - an any-contract rule, which lowers to every contract except those the
//!   recovery configuration names, the account included, and every function
//!   except [`any_contract_excluded_functions`]. The account exposes none of
//!   those functions, so on the account it is the self-admin rule.
//!
//! [`is_admin_rule`] reads a document rule and [`manages_account`] a lowered
//! one. A shell keeps an admin rule installed by requiring both: a document
//! rule that is an admin rule, and a lowered rule that manages the account.
//! Since an any-contract rule reaches the account, a shell also refuses any
//! any-contract rule that is not an admin rule.

use alloc::vec::Vec;

use crate::bytes::bytes_any_not_in;
use crate::document::{DocRule, Principals, Scope};
use crate::lowering::any_contract_excluded_functions;
use crate::rule::{Cond, Functions, Rule, target_match};

/// Whether `ids` names at least one id.
fn names_some(ids: &[Vec<u8>]) -> bool {
    !ids.is_empty()
}

/// Whether `r` asks every signer of at least one id and nothing else: `All`
/// principals naming an id, no function list, no argument predicates, no
/// not-after ledger, no cap and no root constraint.
fn unconditional(r: &DocRule) -> bool {
    match &r.functions {
        Some(_) => false,
        None => match &r.args {
            Some(_) => false,
            None => match r.not_after_ledger {
                Some(_) => false,
                None => match &r.cap {
                    Some(_) => false,
                    None => match &r.auth_root {
                        Some(_) => false,
                        None => match &r.principals {
                            Principals::All(ids) => names_some(ids),
                            Principals::Threshold(..) => false,
                        },
                    },
                },
            },
        },
    }
}

/// Whether the document rule `r` is an admin rule: scoped to the account
/// itself ([`Scope::SelfAdmin`]) or to every contract
/// ([`Scope::AnyContract`]), with `All` principals naming at least one id and
/// no function list, argument predicates, not-after ledger, cap or root
/// constraint.
///
/// A `Threshold` rule asking all of its signers lowers to the same rule and
/// is not an admin rule, as in Perch.
#[must_use]
pub fn is_admin_rule(r: &DocRule) -> bool {
    match &r.scope {
        Scope::Contract(_) => false,
        Scope::SelfAdmin => unconditional(r),
        Scope::AnyContract => unconditional(r),
    }
}

/// Whether `conds` is empty.
fn no_conds(conds: &[Cond]) -> bool {
    conds.is_empty()
}

/// Whether the functions `f` match every function of the account: the
/// wildcard, excluding at most functions of
/// [`any_contract_excluded_functions`], none of which the account exposes.
fn every_account_function(f: &Functions) -> bool {
    match f {
        Functions::AnyExcept(removed) => {
            !bytes_any_not_in(removed, &any_contract_excluded_functions())
        }
        Functions::Only(_) => false,
    }
}

/// Whether `r` asks for nothing but its signers: no condition, cap, last
/// ledger, generation or root constraint.
fn unconstrained(r: &Rule) -> bool {
    match &r.auth_root {
        Some(_) => false,
        None => match &r.cap {
            Some(_) => false,
            None => match r.valid_until {
                Some(_) => false,
                None => match r.generation {
                    Some(_) => false,
                    None => no_conds(&r.conds),
                },
            },
        },
    }
}

/// Whether the lowered rule `r` lets its signers manage the account
/// `account` (its `ScAddress` XDR) with nothing else asked of them, for good:
/// its target matches the account, its functions match every function of the
/// account (the wildcard, excluding at most functions of
/// [`any_contract_excluded_functions`]), it has no condition, cap, last
/// ledger, generation or root constraint, and it asks for every one of its
/// signers, of which it has at least one.
///
/// A lowered self-admin rule and a lowered any-contract admin rule both
/// manage the account, unless the recovery configuration names the account
/// itself, which leaves it out of an any-contract rule's target.
#[must_use]
pub fn manages_account(r: &Rule, account: &[u8]) -> bool {
    target_match(&r.target, account)
        && every_account_function(&r.functions)
        && unconstrained(r)
        && r.threshold >= 1
        && r.threshold as usize == r.signers.len()
}
