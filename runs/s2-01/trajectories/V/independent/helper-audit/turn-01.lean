module
public meta import Lean
public import Ripple.S0.Snapshot
public import Facts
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

checked_def hitFive "Nat → Nat" "fun n => if n = 0 then 0 else 1"
checked_def validFive "(Fin 5 → Row) → Prop" "fun m => ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c → avoids (m a) (m b) (m c)"
#print axioms hitFive
run_cmd do
  let info ← getConstInfo ``hitFive
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop hitFive {prop}"
#print axioms validFive
run_cmd do
  let info ← getConstInfo ``validFive
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop validFive {prop}"
