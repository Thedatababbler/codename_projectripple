module
public meta import Lean
public import Std
namespace Study
public abbrev Matrix := List Nat
@[expose] public def mass (m : Matrix) : Nat := (m.map (fun c => (List.range 24).countP (fun r => c.testBit r))).sum
@[expose] public def Legal (m : Matrix) : Prop := m.length = 25 ∧ (∀ c ∈ m, c < 2^24) ∧
  ∀ i j k : Fin m.length, i < j → j < k → (List.range 24).countP (fun r => (m[i].testBit r && m[j].testBit r && m[k].testBit r)) ≤ 2
@[expose] public def seed : List Nat := [403759, 807518, 1615036, 3230072, 6460144, 12920288, 9063361, 1349507, 2699014, 5398028, 10796056, 4814897, 9629794, 2482373, 4964746, 9929492, 3081769, 6163538, 12327076, 7876937, 15753874, 14730533, 12683851, 8590487]
@[expose] public def retained (m : Matrix) : Nat := (seed.filter (fun c => m.contains c)).length
@[expose] public def Family (m : Matrix) : Prop := Legal m ∧ 22 ≤ retained m
end Study
open Study
open Lean Elab Command

public meta def readTerm (s : String) : CommandElabM (TSyntax `term) := do
  match Parser.runParserCategory (← getEnv) `term s with
  | .ok stx => pure ⟨stx⟩
  | .error msg => throwError "{msg}"

elab "checked_prop " id:ident ty:str body:str : command => do
  let t ← readTerm ty.getString
  let b ← readTerm body.getString
  elabCommand (← `(public theorem $id : $t := $b))

elab "checked_def " id:ident ty:str body:str : command => do
  let t ← readTerm ty.getString
  let b ← readTerm body.getString
  elabCommand (← `(public noncomputable def $id : $t := $b))

/-- Trace constants in the elaborated value, including saved local proofs and definitions. -/
elab "trace_use " decl:ident fact:ident : command => do
  let env ← getEnv
  let target ← resolveGlobalConstNoOverload fact
  let root ← resolveGlobalConstNoOverload decl
  let mut pending := [root]
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if name == target then
      logInfo m!"dependency {decl.getId} true"
      return
    if !seen.contains name && (env.getModuleIdxFor? name).isNone then
      seen := seen.insert name
      if let some info := env.find? name then
        if let some value := info.value? (allowOpaque := true) then
          pending := value.getUsedConstants.toList ++ pending
  logInfo m!"dependency {decl.getId} false"

checked_prop cyclic_pair_24 "∀ a b : Fin 24, a ≠ b → ∃ t d : Fin 24, 1 ≤ d.val ∧ d.val ≤ 12 ∧ (((a.val + t.val) % 24 = 0 ∧ (b.val + t.val) % 24 = d.val) ∨ ((b.val + t.val) % 24 = 0 ∧ (a.val + t.val) % 24 = d.val))" "by native_decide"
#print axioms cyclic_pair_24
