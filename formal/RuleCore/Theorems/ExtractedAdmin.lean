import RuleCore.Equiv.Admin
import RuleCore.Theorems.Admin
import RuleCore.Theorems.ExtractedLowering

/-!
# Theorems of the extracted admin checks

The theorems of `RuleCore.Theorems.Admin`, stated on the translated Rust
functions (`rule_eval.admin.is_admin_rule`, `rule_eval.admin.manages_account`,
`rule_eval.lowering.lower`), with documents read through the denotations. Each
rests on the equivalence theorems of `RuleCore.Equiv.Admin` and
`RuleCore.Equiv.Lowering`.

* `lower_manages_account`: admin survives. When the translated
  `is_admin_rule` accepts a rule of a valid document whose principals name a
  declared signer, and, for an any-contract rule, the translated
  `recovery_contracts` does not name the account, the rule the translated
  `lower` returns at its index passes the translated `manages_account`. That
  holds for a self-admin rule and for an any-contract rule alike, so it holds
  for a document whose only admin rule is an any-contract rule.
* `lower_allows_account`: the rule the translated `lower` returns at a
  document rule's index allows a call to the account only when the document
  rule is a self-admin rule, an any-contract rule or a contract rule on the
  account. A shell that refuses any any-contract rule the translated
  `is_admin_rule` does not accept so leaves only admin rules, self-admin rules
  and contract rules on the account able to reach it.
-/

namespace RuleCore.Extracted

open Aeneas Aeneas.Std Result RuleCore.Equiv

/-- Admin survives: the rule the translated `lower` returns for a document
rule the translated `is_admin_rule` accepts passes the translated
`manages_account`, when the document is valid, the rule's principals name a
declared signer, and, for an any-contract rule, no contract the translated
`recovery_contracts` returns is the account. -/
theorem lower_manages_account {doc : rule_eval.document.Doc} {account : Slice Std.U8}
    (hv : (denoteDoc doc).Valid) (hroom : LowerRoom doc)
    {out : alloc.vec.Vec rule_eval.rule.Rule} (h : rule_eval.lowering.lower doc account = ok out)
    {i : Nat} {r : rule_eval.document.DocRule} (hr : doc.rules.val[i]? = some r)
    (ha : rule_eval.admin.is_admin_rule r = ok true)
    (hn : (denoteDoc doc).named (denoteDocRule r).principals ≠ [])
    {ex : alloc.vec.Vec (alloc.vec.Vec Std.U8)}
    (hex : rule_eval.scoped.recovery_contracts doc = ok ex)
    (hacct : r.scope = .AnyContract → ∀ c ∈ ex.val, c.val ≠ account.val) :
    ∃ rule, out.val[i]? = some rule ∧ rule_eval.admin.manages_account rule account = ok true := by
  obtain ⟨rule, hget, hden⟩ := lower_get hroom h hr
  refine ⟨rule, hget, ?_⟩
  have hmem : denoteDocRule r ∈ (denoteDoc doc).rules := by
    simp only [denoteDoc]
    exact List.mem_map_of_mem (List.mem_of_getElem? hr)
  have ha' : (denoteDocRule r).isAdmin = true := by
    rw [is_admin_rule_eq] at ha
    exact Result.ok_injective ha
  have hacct' : (denoteDocRule r).scope = .anyContract →
      bytesOf account.val ∉ (denoteDoc doc).recoveryContracts := by
    intro hs hin
    have hs' : r.scope = .AnyContract := by
      cases hsc : r.scope <;> simp_all [denoteDocRule, denoteScope]
    obtain ⟨ex', hex', hexd⟩ := recovery_contracts_eq doc
    obtain rfl := Result.ok_injective (hex.symm.trans hex')
    rw [← hexd, List.mem_map] at hin
    obtain ⟨c, hc, he⟩ := hin
    exact hacct hs' c hc (bytesOf_inj.mp he)
  rw [manages_account_eq, hden]
  exact congrArg ok (Document.Doc.lowerRule_managesAccount (hv _ hmem) ha' hn hacct')

/-- The rule the translated `lower` returns at a document rule's index allows
a call to the account only when the document rule is a self-admin rule, an
any-contract rule or a contract rule on the account. -/
theorem lower_allows_account {doc : rule_eval.document.Doc} {account : Slice Std.U8}
    (hroom : LowerRoom doc) {out : alloc.vec.Vec rule_eval.rule.Rule}
    (h : rule_eval.lowering.lower doc account = ok out) {i : Nat}
    {r : rule_eval.document.DocRule} (hr : doc.rules.val[i]? = some r)
    {rule : rule_eval.rule.Rule} (hget : out.val[i]? = some rule)
    {contract function : alloc.vec.Vec Std.U8} (hc : contract.val = account.val)
    {args : alloc.vec.Vec rule_eval.val.Val} {authenticated : Slice rule_eval.signer.Signer}
    (ha : rule_eval.rule.rule_allows rule (.Call contract function args) authenticated = ok true) :
    r.scope = .SelfAdmin ∨ r.scope = .AnyContract ∨
      ∃ c, r.scope = .Contract c ∧ c.val = account.val := by
  obtain ⟨rule', hget', hden⟩ := lower_get hroom h hr
  obtain rfl : rule = rule' := Option.some.inj (hget.symm.trans hget')
  rw [rule_allows_eq, hden] at ha
  have ha' := Result.ok_injective ha
  simp only [denoteContext, denoteBytes, hc] at ha'
  rcases Document.Doc.lowerRule_allows_account ha' with hs | hs | hs <;>
    cases hsc : r.scope <;> simp_all [denoteDocRule, denoteScope, denoteBytes, bytesOf_inj]

end RuleCore.Extracted
