module
public meta import Lean
public import Frontier
public import Seed
open Frontier Baseline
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

checked_prop frontierMaskIntersectionCover "∀ t c d : Nat, ((c &&& d) &&& t = t) ↔ (c &&& t = t ∧ d &&& t = t)" "by\n  intro t c d\n  constructor\n  · intro h\n    constructor <;> apply Nat.eq_of_testBit_eq <;> intro i <;>\n      have hi := congrArg (fun x : Nat => Nat.testBit x i) h <;>\n      simp only [Nat.testBit_land] at hi ⊢ <;>\n      cases Nat.testBit c i <;> cases Nat.testBit d i <;> cases Nat.testBit t i <;> simp_all\n  · rintro ⟨hc, hd⟩\n    apply Nat.eq_of_testBit_eq\n    intro i\n    have hci := congrArg (fun x : Nat => Nat.testBit x i) hc\n    have hdi := congrArg (fun x : Nat => Nat.testBit x i) hd\n    simp only [Nat.testBit_land] at hci hdi ⊢\n    cases Nat.testBit c i <;> cases Nat.testBit d i <;> cases Nat.testBit t i <;> simp_all"
#print axioms frontierMaskIntersectionCover
