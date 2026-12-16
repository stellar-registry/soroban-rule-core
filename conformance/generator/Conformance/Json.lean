import Lean.Data.Json
import RuleCore.Vocab.Chain

/-!
# JSON encoding

A small JSON tree that keeps object fields in the order they are written, a
printer for it, and the encoding of the chain vocabulary described in
`conformance/README.md`.

The printer writes a value on one line when it fits within `width` columns and
otherwise puts each element or field on its own line, indented by two spaces,
so the committed vectors are stable and readable in a diff.
-/

namespace Conformance

open RuleCore RuleCore.Chain

inductive Json where
  | null
  | str (s : String)
  | num (n : Int)
  | bool (b : Bool)
  | arr (items : List Json)
  | obj (fields : List (String × Json))

/-- A JSON string literal, with Lean's JSON escaping. -/
def quote (s : String) : String :=
  Lean.Json.compress (.str s)

mutual

def Json.compact : Json → String
  | .null => "null"
  | .str s => quote s
  | .num n => toString n
  | .bool b => toString b
  | .arr items => "[" ++ Json.compactItems items ++ "]"
  | .obj fields => "{" ++ Json.compactFields fields ++ "}"

def Json.compactItems : List Json → String
  | [] => ""
  | [x] => x.compact
  | x :: xs => x.compact ++ ", " ++ Json.compactItems xs

def Json.compactFields : List (String × Json) → String
  | [] => ""
  | [(k, v)] => quote k ++ ": " ++ v.compact
  | (k, v) :: kvs => quote k ++ ": " ++ v.compact ++ ", " ++ Json.compactFields kvs

end

/-- The line width the printer keeps one-line values within. -/
def width : Nat := 100

def spaces (n : Nat) : String :=
  String.ofList (List.replicate n ' ')

mutual

/-- `j` printed with its enclosing block indented by `ind` spaces and its first
character at column `col`. -/
def Json.pretty (ind col : Nat) : Json → String
  | .arr items =>
    let c := (Json.arr items).compact
    if items.isEmpty || col + c.length ≤ width then c
    else "[\n" ++ Json.prettyItems (ind + 2) items ++ "\n" ++ spaces ind ++ "]"
  | .obj fields =>
    let c := (Json.obj fields).compact
    if fields.isEmpty || col + c.length ≤ width then c
    else "{\n" ++ Json.prettyFields (ind + 2) fields ++ "\n" ++ spaces ind ++ "}"
  | j => j.compact

def Json.prettyItems (ind : Nat) : List Json → String
  | [] => ""
  | [x] => spaces ind ++ x.pretty ind ind
  | x :: xs => spaces ind ++ x.pretty ind ind ++ ",\n" ++ Json.prettyItems ind xs

def Json.prettyFields (ind : Nat) : List (String × Json) → String
  | [] => ""
  | [(k, v)] => spaces ind ++ quote k ++ ": " ++ v.pretty ind (ind + (quote k).length + 2)
  | (k, v) :: kvs =>
    spaces ind ++ quote k ++ ": " ++ v.pretty ind (ind + (quote k).length + 2) ++ ",\n" ++
      Json.prettyFields ind kvs

end

/-- The document printed from column zero, ending with a newline. -/
def Json.render (j : Json) : String :=
  j.pretty 0 0 ++ "\n"

/-! ## The chain vocabulary -/

def hexDigit (n : Nat) : Char :=
  "0123456789abcdef".toList.getD n '0'

/-- A byte string as lowercase hexadecimal, two digits per byte. -/
def hex (b : Bytes) : String :=
  String.ofList (b.flatMap fun x => [hexDigit (x.toNat / 16), hexDigit (x.toNat % 16)])

def tagged (tag : String) (j : Json) : Json :=
  .obj [(tag, j)]

def encodeBytesList (bs : List Bytes) : Json :=
  .arr (bs.map (.str ∘ hex))

/-- `i128` and `u64` are decimal strings, since many JSON readers hold numbers
as doubles. -/
def encodeVal : Val → Json
  | .i128 v => tagged "i128" (.str (toString v.toInt))
  | .u64 v => tagged "u64" (.str (toString v.toNat))
  | .bool v => tagged "bool" (.bool v)
  | .bytes v => tagged "bytes" (.str (hex v))
  | .address v => tagged "address" (.str (hex v))
  | .symbol v => tagged "symbol" (.str (hex v))
  | .string v => tagged "string" (.str (hex v))
  | .other v => tagged "other" (.str (hex v))

def encodeContext : Context → Json
  | .call contract function args =>
    tagged "call" (.obj [
      ("contract", .str (hex contract)),
      ("function", .str (hex function)),
      ("args", .arr (args.map encodeVal))])
  | .create wasmHash => tagged "create" (.obj [("wasm_hash", .str (hex wasmHash))])

def encodeIndex (i : UInt32) : Json :=
  .num i.toNat

def encodeCond : Cond → Json
  | .argEq i val => tagged "arg_eq" (.obj [("index", encodeIndex i), ("value", encodeVal val)])
  | .argI128AtMost i n =>
    tagged "arg_i128_at_most" (.obj [("index", encodeIndex i), ("bound", .str (toString n.toInt))])
  | .argIn i vals =>
    tagged "arg_in" (.obj [("index", encodeIndex i), ("values", .arr (vals.map encodeVal))])
  | .argStrPrefix i pre =>
    tagged "arg_str_prefix" (.obj [("index", encodeIndex i), ("prefix", .str (hex pre))])

def encodeSigner : Signer → Json
  | .delegated address => tagged "delegated" (.obj [("address", .str (hex address))])
  | .external verifier key =>
    tagged "external" (.obj [("verifier", .str (hex verifier)), ("key", .str (hex key))])

def encodeSigners (ss : List Signer) : Json :=
  .arr (ss.map encodeSigner)

/-- A threshold is a `u32`, written like an index. -/
def encodeThreshold (k : UInt32) : Json :=
  .num k.toNat

/-- An `i128` limit, written like an `i128` value. -/
def encodeLimit (n : I128) : Json :=
  .str (toString n.toInt)

def encodeCap (k : Cap) : Json :=
  .obj [("limit", encodeLimit k.limit), ("period", .num k.period.toNat),
    ("amount_arg", encodeIndex k.amountArg)]

def encodeFunctions : Functions → Json
  | .only listed => tagged "only" (encodeBytesList listed)
  | .anyExcept removed => tagged "any_except" (encodeBytesList removed)

/-- A rule's target: one contract as its hex string, as every rule was
written before targets on every contract but a list, or that list under
`any_except`. -/
def encodeTarget : Target → Json
  | .contract c => .str (hex c)
  | .anyExcept excluded => .obj [("any_except", encodeBytesList excluded)]

def encodeAuthRoot (r : AuthRoot) : Json :=
  .obj [("contract", .str (hex r.contract)), ("function", .str (hex r.function))]

/-- Omit unrestricted roots to preserve the existing vector bytes. -/
def encodeRootField : Option AuthRoot → List (String × Json)
  | none => []
  | some r => [("auth_root", encodeAuthRoot r)]

def encodeRule (r : Rule) : Json :=
  .obj ([
    ("contract", encodeTarget r.target),
    ("functions", encodeFunctions r.functions),
    ("conds", .arr (r.conds.map encodeCond)),
    ("signers", encodeSigners r.signers),
    ("threshold", encodeThreshold r.threshold),
    ("cap", match r.cap with
      | some k => encodeCap k
      | none => .null),
    ("valid_until", match r.validUntil with
      | some v => .num v.toNat
      | none => .null),
    ("generation", match r.generation with
      | some g => .str (toString g.toNat)
      | none => .null)] ++ encodeRootField r.authRoot)

def encodeRuleSet (rs : RuleSet) : Json :=
  .arr (rs.map encodeRule)

def encodeStep : Attenuation → Json
  | .dropRule i => tagged "drop_rule" (.obj [("index", encodeIndex i)])
  | .addCond i cond => tagged "add_cond" (.obj [("index", encodeIndex i), ("cond", encodeCond cond)])
  | .removeFunctions i fs =>
    tagged "remove_functions" (.obj [("index", encodeIndex i), ("functions", encodeBytesList fs)])
  | .restrictFunctions i fs =>
    tagged "restrict_functions" (.obj [("index", encodeIndex i), ("functions", encodeBytesList fs)])
  | .removeSigners i ss =>
    tagged "remove_signers" (.obj [("index", encodeIndex i), ("signers", encodeSigners ss)])
  | .raiseThreshold i k =>
    tagged "raise_threshold" (.obj [("index", encodeIndex i), ("threshold", encodeThreshold k)])
  | .addCap i k => tagged "add_cap" (.obj [("index", encodeIndex i), ("cap", encodeCap k)])
  | .lowerCapLimit i limit =>
    tagged "lower_cap_limit" (.obj [("index", encodeIndex i), ("limit", encodeLimit limit)])
  | .lengthenCapPeriod i period =>
    tagged "lengthen_cap_period" (.obj [("index", encodeIndex i), ("period", .num period.toNat)])
  | .lowerValidUntil i v =>
    tagged "lower_valid_until" (.obj [("index", encodeIndex i), ("valid_until", .num v.toNat)])

def encodeError : AttenuationError → Json
  | .noSuchRule => .str "no_such_rule"
  | .thresholdLowered => .str "threshold_lowered"
  | .capPresent => .str "cap_present"
  | .noCap => .str "no_cap"
  | .invalidCap => .str "invalid_cap"
  | .limitRaised => .str "limit_raised"
  | .periodShortened => .str "period_shortened"
  | .validUntilRaised => .str "valid_until_raised"

end Conformance
