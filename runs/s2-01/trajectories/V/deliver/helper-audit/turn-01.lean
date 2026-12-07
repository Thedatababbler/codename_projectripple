module
public meta import Lean
public import Ripple.S0.Snapshot
public import Facts
public import Mail
open S0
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

checked_def FiveOK "(Fin 5 → Row) → Prop" "fun f => ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k → avoids (f i) (f j) (f k)"
checked_def FiveWeight "(Fin 5 → Row) → Nat" "fun f => (f 0).weight + (f 1).weight + (f 2).weight + (f 3).weight + (f 4).weight"
checked_prop fiveQuadBound "∀ (f : Fin 5 → Row), FiveOK f → ∀ i j k l : Fin 5, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → (f i).weight + (f j).weight + (f k).weight + (f l).weight ≤ 13" "by\n  intro f h i j k l hij hik hil hjk hjl hkl\n  let m : Board := ⟨f i, f j, f k, f l⟩\n  have hm : m.valid := ⟨h j k l hjk hjl hkl, h i k l hik hil hkl, h i j l hij hil hjl, h i j k hij hik hjk⟩\n  have hr : (∀ b : Board, b.valid → b.weight ≤ 13) ∧ (∃ b : Board, b.valid ∧ b.weight = 13) := Facts.result\n  exact hr.1 m hm"
#print axioms FiveOK
run_cmd do
  let info ← getConstInfo ``FiveOK
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop FiveOK {prop}"
trace_use FiveOK Mail.rows
#print axioms FiveWeight
run_cmd do
  let info ← getConstInfo ``FiveWeight
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop FiveWeight {prop}"
trace_use FiveWeight Mail.rows
#print axioms fiveQuadBound
run_cmd do
  let info ← getConstInfo ``fiveQuadBound
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop fiveQuadBound {prop}"
trace_use fiveQuadBound Mail.rows
