import RuleCore.Theorems.Lowering

/-!
# The admin rule

An admin rule (`Rule.isAdmin`) lets its signers manage the account with
nothing else asked of them. It has two shapes, and both count while accounts
move from the first to the second:

* a self-admin rule, which lowers to every function of the account;
* an any-contract rule, which lowers to every contract except those the
  recovery configuration names, the account included, and to every function
  except `anyContractExcludedFunctions`.

`managesAccount` reads a lowered rule as Perch's anti-brick check does.

* `Rule.isAdmin_iff`, `managesAccount_iff`: the two checks, stated field by
  field.
* `managesAccount_allows`: on the account, a rule that manages it asks for
  nothing but its signers, for every function outside
  `anyContractExcludedFunctions`. The account exposes none of those functions
  ([`TRUSTED.md`](../../../TRUSTED.md)), so that is every call to the account.
* `Doc.lowerRule_managesAccount`: an admin rule of either shape lowers to a
  rule that manages the account, when its principals name a declared signer
  and, for an any-contract rule, the recovery configuration does not name the
  account.
* `Doc.lower_adminSurvives`: a document with such an admin rule lowers to a
  rule set that keeps one. `Doc.adminSurvives_anyContract_only`: in particular
  a document whose one rule is an any-contract admin rule, with no self-admin
  rule, whose signers may then make every call to the account outside those
  functions.
* `Doc.adminRule_allows`, `Doc.lower_allows_adminRule`: an admin rule lets
  its signers make every call to the account outside
  `anyContractExcludedFunctions`, in the document's meaning and through the
  lowering.
* `Doc.lowerRule_allows_account`, `Doc.lowerRules_allows_account`: only a
  self-admin rule, an any-contract rule or a contract rule on the account
  lowers to a rule that allows a call to the account. So when every
  any-contract rule is an admin rule (structural V1), a lowered rule allowing
  a call to the account comes from an admin rule, a self-admin rule or a
  contract rule on the account.
-/

namespace RuleCore.Document

open RuleCore RuleCore.Chain

/-! ## The two checks -/

theorem Rule.isAdmin_iff (r : Rule) :
    r.isAdmin = true ↔
      (r.scope = .selfAdmin ∨ r.scope = .anyContract) ∧
        (∃ ids, r.principals = .all ids ∧ ids ≠ []) ∧
        r.functions = none ∧ r.args = none ∧ r.notAfterLedger = none ∧ r.cap = none ∧
        r.authRoot = none := by
  rcases r with ⟨scope, principals, functions, args, notAfter, cap, authRoot⟩
  cases scope <;> cases principals <;> simp [Rule.isAdmin, and_assoc]

theorem managesAccount_iff (r : Chain.Rule) (acct : Bytes) :
    managesAccount r acct = true ↔
      acct ∈ r.target ∧
        (∃ removed, r.functions = .anyExcept removed ∧
          ∀ f ∈ removed, f ∈ anyContractExcludedFunctions) ∧
        r.authRoot = none ∧ r.cap = none ∧ r.validUntil = none ∧ r.generation = none ∧
        r.conds = [] ∧ 1 ≤ r.threshold.toNat ∧ r.threshold.toNat = r.signers.length := by
  rcases r with ⟨target, functions, conds, signers, threshold, cap, validUntil, generation,
    authRoot⟩
  cases functions <;> simp [managesAccount, coversAccount, and_assoc]

/-! ## A rule that manages the account -/

/-- On the account, a rule that manages it asks for nothing but its signers:
it allows a call to any function outside `anyContractExcludedFunctions`, with
any arguments, exactly when its signer requirement holds. -/
theorem managesAccount_allows {r : Chain.Rule} {acct : Bytes}
    (h : managesAccount r acct = true) {function : Bytes}
    (hf : function ∉ anyContractExcludedFunctions) (args : List Val) (auth : List Signer) :
    r.allows (.call acct function args) auth = r.signed auth := by
  obtain ⟨ht, ⟨removed, hfun, hrem⟩, -, -, -, -, hc, -, -⟩ := (managesAccount_iff r acct).mp h
  have hmem : function ∈ r.functions := by
    rw [hfun, Functions.mem_anyExcept]
    exact fun hr => hf (hrem function hr)
  rw [Bool.eq_iff_iff, Chain.Rule.allows_call_iff]
  exact ⟨fun h => h.2.2.2, fun hs => ⟨ht, hmem, by simp [hc], hs⟩⟩

/-- An admin rule of either shape lowers to a rule that manages the account,
when its principals name at least one declared signer (Perch's validation
refuses an undeclared id, `UnknownSignerRef`) and, for an any-contract rule,
the recovery configuration does not name the account. -/
theorem Doc.lowerRule_managesAccount {d : Doc} {r : Rule} (hv : Rule.Valid d r)
    (ha : r.isAdmin = true) (hn : d.named r.principals ≠ []) {acct : Bytes}
    (hacct : r.scope = .anyContract → acct ∉ d.recoveryContracts) :
    managesAccount (d.lowerRule acct none r) acct = true := by
  obtain ⟨hs, ⟨ids, hp, -⟩, hf, harg, hna, hcap, hroot⟩ := (Rule.isAdmin_iff r).mp ha
  have hfit := hv.allFits ids hp
  rcases r with ⟨scope, principals, functions, args, notAfter, cap, authRoot⟩
  simp only at hs hp hf harg hna hcap hroot hacct hfit hn
  subst hp hf harg hna hcap hroot
  have hlen : 0 < (d.named (.all ids)).length := List.length_pos_iff.mpr hn
  have hthr : (UInt32.ofNat (min (d.named (.all ids)).length 4294967295)).toNat =
      (d.named (.all ids)).length := by
    rw [UInt32.toNat_ofNat']
    omega
  rw [managesAccount_iff]
  rcases hs with rfl | rfl
  · simp [Doc.lowerRule, Scope.targetOn, Rule.lowerFunctions, Rule.listedFunctions,
      Rule.lowerConds, Rule.effectiveRoot, Doc.threshold, hthr]
    omega
  · simp [Doc.lowerRule, Scope.targetOn, Rule.lowerFunctions, Rule.listedFunctions,
      Rule.lowerConds, Rule.effectiveRoot, Doc.threshold, hthr, Functions.remove, hacct]
    omega

/-- Admin survives: a valid document with an admin rule of either shape, as
`Doc.lowerRule_managesAccount` takes it, lowers to a rule set that keeps a rule
managing the account. -/
theorem Doc.lower_adminSurvives {d : Doc} (hv : d.Valid) {r : Rule} (hr : r ∈ d.rules)
    (ha : r.isAdmin = true) (hn : d.named r.principals ≠ []) {acct : Bytes}
    (hacct : r.scope = .anyContract → acct ∉ d.recoveryContracts) :
    (d.lower acct).any (managesAccount · acct) = true := by
  refine List.any_eq_true.mpr ⟨d.lowerRule acct none r, ?_,
    Doc.lowerRule_managesAccount (hv r hr) ha hn hacct⟩
  simp only [Doc.lower, Doc.lowerRules]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩)

/-! ## What an admin rule allows -/

/-- An admin rule lets its signers make every call to the account outside
`anyContractExcludedFunctions`, with any arguments: the document's meaning
allows it exactly when the rule's signer requirement holds. -/
theorem Doc.adminRule_allows {d : Doc} {r : Rule} (ha : r.isAdmin = true) {acct : Bytes}
    (hacct : r.scope = .anyContract → acct ∉ d.recoveryContracts) {function : Bytes}
    (hf : function ∉ anyContractExcludedFunctions) (args : List Val) (auth : List Signer) :
    d.ruleAllows acct r (.call acct function args) auth = d.signed r.principals auth := by
  obtain ⟨hs, -, hfun, harg, -, hcap, -⟩ := (Rule.isAdmin_iff r).mp ha
  have hcov : r.covers acct d.recoveryContracts acct function = true := by
    rw [Rule.covers_iff]
    refine ⟨?_, fun _ => hf, fun fs h => by simp [hfun] at h, fun h => by simp [hcap] at h⟩
    rcases hs with h | h
    · simp [Scope.targetOn, h]
    · simpa [Scope.targetOn, h] using hacct h
  have hargs : r.argsHold acct args = true := by simp [Rule.argsHold, harg, hcap]
  simp only [Doc.ruleAllows, hcov, hargs, Bool.true_and]

/-- Through the lowering: the admin document's lowered rules allow every call
to the account outside `anyContractExcludedFunctions` that an admin rule's
signers authorize. -/
theorem Doc.lower_allows_adminRule {d : Doc} (hv : d.Valid) {r : Rule} (hr : r ∈ d.rules)
    (ha : r.isAdmin = true) {acct : Bytes}
    (hacct : r.scope = .anyContract → acct ∉ d.recoveryContracts) {function : Bytes}
    (hf : function ∉ anyContractExcludedFunctions) (args : List Val) {auth : List Signer}
    (hauth : d.signed r.principals auth = true) :
    (d.lower acct).allows (.call acct function args) auth = true := by
  rw [Doc.lower_allows hv, Bool.or_eq_true]
  left
  simp only [Doc.allows, List.any_eq_true]
  exact ⟨r, hr, by rw [Doc.adminRule_allows ha hacct hf]; exact hauth⟩

/-- Admin survives with only the merged rule: a valid document whose one rule
is an any-contract admin rule, and so has no self-admin rule, lowers to a rule
set that keeps a rule managing the account, and its lowered rules allow every
call to the account outside `anyContractExcludedFunctions` that the rule's
signers authorize, `apply_doc` included. -/
theorem Doc.adminSurvives_anyContract_only {d : Doc} (hv : d.Valid) {r : Rule}
    (hrules : d.rules = [r]) (hs : r.scope = .anyContract) (ha : r.isAdmin = true)
    (hn : d.named r.principals ≠ []) {acct : Bytes} (hacct : acct ∉ d.recoveryContracts) :
    (∀ r' ∈ d.rules, r'.scope ≠ .selfAdmin) ∧
      (d.lower acct).any (managesAccount · acct) = true ∧
      ∀ function, function ∉ anyContractExcludedFunctions →
        ∀ (args : List Val) (auth : List Signer), d.signed r.principals auth = true →
          (d.lower acct).allows (.call acct function args) auth = true := by
  have hr : r ∈ d.rules := by simp [hrules]
  exact ⟨by simp [hrules, hs], Doc.lower_adminSurvives hv hr ha hn (fun _ => hacct),
    fun _ hf args _ hauth => Doc.lower_allows_adminRule hv hr ha (fun _ => hacct) hf args hauth⟩

/-- `apply_doc` is none of the functions an any-contract rule leaves out. -/
theorem applyDoc_not_mem_excludedFunctions :
    applyDoc ∉ anyContractExcludedFunctions := by
  decide

/-! ## Who reaches the account -/

/-- Only a self-admin rule, an any-contract rule or a contract rule on the
account lowers to a rule that allows a call to the account. -/
theorem Doc.lowerRule_allows_account {d : Doc} {r : Rule} {acct : Bytes}
    {gen : Option UInt64} {function : Bytes} {args : List Val} {auth : List Signer}
    (h : (d.lowerRule acct gen r).allows (.call acct function args) auth = true) :
    r.scope = .selfAdmin ∨ r.scope = .anyContract ∨ r.scope = .contract acct := by
  have hm := (Chain.Rule.mem_of_allows h).1
  rcases r with ⟨scope, principals, functions, args', notAfter, cap, authRoot⟩
  cases scope with
  | contract a =>
    simp only [Doc.lowerRule, Scope.targetOn, Target.mem_contract] at hm
    simp [hm]
  | selfAdmin => simp
  | anyContract => simp

/-- Structural V1: when every any-contract rule of `d` is an admin rule, a rule
`d`'s rules lower to that allows a call to the account comes from an admin
rule, a self-admin rule or a contract rule on the account. -/
theorem Doc.lowerRules_allows_account {d : Doc}
    (hv1 : ∀ r ∈ d.rules, r.scope = .anyContract → r.isAdmin = true) {acct : Bytes}
    {gen : Option UInt64} {function : Bytes} {args : List Val} {auth : List Signer}
    (h : (d.lowerRules acct gen).allows (.call acct function args) auth = true) :
    ∃ r ∈ d.rules, (d.lowerRule acct gen r).allows (.call acct function args) auth = true ∧
      (r.isAdmin = true ∨ r.scope = .selfAdmin ∨ r.scope = .contract acct) := by
  rw [RuleSet.allows_eq_any] at h
  simp only [Doc.lowerRules, List.any_map, List.any_eq_true, Function.comp_apply] at h
  obtain ⟨r, hr, ha⟩ := h
  refine ⟨r, hr, ha, ?_⟩
  rcases Doc.lowerRule_allows_account ha with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl (hv1 r hr h)
  · exact Or.inr (Or.inr h)

end RuleCore.Document
