import RuleCore.Equiv.Lowering

/-!
# Equivalence of the admin checks

The translated admin checks (`rule_eval.admin` in
`RuleCore/Extracted/RuleEval.lean`) compute the model's (`Rule.isAdmin`,
`managesAccount`) on the denotations of their inputs, and never panic:

* `is_admin_rule_eq`: the translated `is_admin_rule` returns `ok` of
  `Rule.isAdmin` of the document rule's denotation;
* `manages_account_eq`: the translated `manages_account` returns `ok` of
  `managesAccount` of the rule's denotation.

The steps: `bytes_any_not_in_eq` (whether some byte string of a list is not in
a set), `every_account_function_eq` (the functions part) and
`unconstrained_eq` (no condition, cap, last ledger, generation or root
constraint).
-/

namespace RuleCore.Equiv

open Aeneas Aeneas.Std Result ControlFlow

/-! ## Byte-string lists -/

theorem bytes_any_not_in_eq (list set : Slice (alloc.vec.Vec Std.U8)) :
    rule_eval.bytes.bytes_any_not_in list set =
      ok (list.val.any fun x => !(set.val.any fun y => decide (x.val = y.val))) := by
  unfold rule_eval.bytes.bytes_any_not_in rule_eval.bytes.bytes_any_not_in_loop
  rw [loop_any list.val (fun x => !(set.val.any fun y => decide (x.val = y.val)))]
  · simp
  · intro i hi
    obtain ⟨j, hj, hj'⟩ := incr_eq list i hi
    refine ⟨j, hj', ?_⟩
    simp only [rule_eval.bytes.bytes_any_not_in_loop.body, slice_len_lt, hi, ↓reduceIte,
      index_usize_eq _ _ hi, bytes_in_eq, vec_deref_val, bind_ok, hj]
    cases set.val.any (fun y => decide (list.val[i.val].val = y.val)) <;> simp
  · intro i hi
    have : ¬ i.val < list.length := by simp only [Slice.length]; omega
    simp [rule_eval.bytes.bytes_any_not_in_loop.body, this]

/-- No byte string of `list` lies outside `set`: every denotation of `list` is
one of `set`. -/
theorem not_any_not_in_eq_all (list set : List (alloc.vec.Vec Std.U8)) :
    (!(list.any fun x => !(set.any fun y => decide (x.val = y.val)))) =
      (list.map denoteBytes).all fun f => decide (f ∈ set.map denoteBytes) := by
  have hmem : ∀ x : alloc.vec.Vec Std.U8, (set.any fun y => decide (x.val = y.val)) =
      decide (denoteBytes x ∈ set.map denoteBytes) := fun x => any_bytes_eq_mem x.val set
  simp only [hmem]
  induction list with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons, List.map_cons, List.all_cons, Bool.not_or, Bool.not_not, ih]

theorem decide_eq_nil {α : Type} (l : List α) : decide (l = []) = l.isEmpty := by
  cases l <;> rfl

/-- `ok (¬ b)` in the translation is `!b`. -/
theorem decide_not_eq_true (b : Bool) : decide (¬(b = true)) = !b := by
  cases b <;> rfl

/-- The cast of a `u32` to `usize` is a vector's length exactly when the `u32`
is that length. -/
theorem cast_eq_len_iff {α : Type} (t : Std.U32) (v : alloc.vec.Vec α) :
    UScalar.cast .Usize t = alloc.vec.Vec.len v ↔ t.val = v.val.length := by
  rw [← usize_val_eq_iff, cast_usize_val]
  simp [alloc.vec.Vec.len]

/-! ## The document rule -/

theorem is_admin_rule_eq (r : rule_eval.document.DocRule) :
    rule_eval.admin.is_admin_rule r = ok (denoteDocRule r).isAdmin := by
  rcases r with ⟨scope, principals, functions, args, notAfter, cap, authRoot⟩
  have hu : rule_eval.admin.unconditional
      ⟨scope, principals, functions, args, notAfter, cap, authRoot⟩ =
      ok ((match principals with
          | .All ids => !(ids.val.map denoteBytes).isEmpty
          | .Threshold _ _ => false) &&
        functions.isNone && args.isNone && notAfter.isNone && cap.isNone &&
        authRoot.isNone) := by
    cases functions <;> cases args <;> cases notAfter <;> cases cap <;> cases authRoot <;>
      cases principals <;>
      simp [rule_eval.admin.unconditional, rule_eval.admin.names_some,
        core.slice.Slice.is_empty, Slice.length, decide_eq_nil]
  cases scope <;>
    simp only [rule_eval.admin.is_admin_rule, hu, Document.Rule.isAdmin, denoteDocRule,
      denoteScope, Bool.true_and, Bool.false_and] <;>
    cases principals <;> simp [denotePrincipals, Option.isNone_map, Bool.and_assoc]

/-! ## The lowered rule -/

theorem every_account_function_eq (f : rule_eval.rule.Functions) :
    rule_eval.admin.every_account_function f =
      ok (Document.coversAccount (denoteFunctions f)) := by
  cases f with
  | AnyExcept removed =>
    obtain ⟨v, hv, hvd⟩ := any_contract_excluded_functions_eq
    simp only [rule_eval.admin.every_account_function, hv, bind_ok, bytes_any_not_in_eq,
      vec_deref_val, denoteFunctions, Document.coversAccount]
    rw [decide_not_eq_true, not_any_not_in_eq_all, hvd]
  | Only _ => simp [rule_eval.admin.every_account_function, denoteFunctions,
      Document.coversAccount]

theorem unconstrained_eq (r : rule_eval.rule.Rule) :
    rule_eval.admin.unconstrained r =
      ok ((denoteRule r).authRoot.isNone && (denoteRule r).cap.isNone &&
        (denoteRule r).validUntil.isNone && (denoteRule r).generation.isNone &&
        (denoteRule r).conds.isEmpty) := by
  rcases r with ⟨target, functions, conds, signers, threshold, cap, validUntil, generation,
    authRoot⟩
  cases authRoot <;> cases cap <;> cases validUntil <;> cases generation <;>
    simp [rule_eval.admin.unconstrained, rule_eval.admin.no_conds, core.slice.Slice.is_empty,
      Slice.length, denoteRule, decide_eq_nil]

theorem manages_account_eq (r : rule_eval.rule.Rule) (account : Slice Std.U8) :
    rule_eval.admin.manages_account r account =
      ok (Document.managesAccount (denoteRule r) (bytesOf account.val)) := by
  have hm : Document.managesAccount (denoteRule r) (bytesOf account.val) =
      (decide (bytesOf account.val ∈ denoteTarget r.target) &&
        (Document.coversAccount (denoteFunctions r.functions) &&
        (((denoteRule r).authRoot.isNone && (denoteRule r).cap.isNone &&
          (denoteRule r).validUntil.isNone && (denoteRule r).generation.isNone &&
          (denoteRule r).conds.isEmpty) &&
        (decide (1 ≤ r.threshold.val) && decide (r.threshold.val = r.signers.val.length))))) := by
    have hthr : (denoteRule r).threshold.toNat = r.threshold.val := denoteU32_toNat _
    have hsig : (denoteRule r).signers.length = r.signers.val.length := by
      simp [denoteRule, denoteSigners]
    simp only [Document.managesAccount, hthr, hsig, Bool.and_assoc]
    rfl
  unfold rule_eval.admin.manages_account
  rw [target_match_eq, every_account_function_eq, unconstrained_eq, hm]
  simp only [bind_ok]
  split <;> rename_i h1 <;> simp only [h1, Bool.true_and, Bool.false_and]
  split <;> rename_i h2 <;> simp only [h2, Bool.true_and, Bool.false_and]
  split <;> rename_i h3 <;> simp only [h3, Bool.true_and, Bool.false_and]
  split <;> rename_i h4
  · have h4' : 1 ≤ r.threshold.val := by scalar_tac
    simp [lift, cast_eq_len_iff, h4']
  · have h4' : ¬ 1 ≤ r.threshold.val := by scalar_tac
    simp [h4']

end RuleCore.Equiv
