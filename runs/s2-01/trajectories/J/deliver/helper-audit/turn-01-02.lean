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

checked_def conditionalTranspose "Board → Board" "fun m => ⟨⟨m.a.x, m.b.x, m.c.x, m.d.x⟩, ⟨m.a.y, m.b.y, m.c.y, m.d.y⟩, ⟨m.a.z, m.b.z, m.c.z, m.d.z⟩, ⟨m.a.w, m.b.w, m.c.w, m.d.w⟩⟩"
checked_def conditionalLightRow "Board → Prop" "fun m => m.a.weight ≤ 2 ∨ m.b.weight ≤ 2 ∨ m.c.weight ≤ 2 ∨ m.d.weight ≤ 2"
checked_prop conditionalTransposeValid "∀ m : Board, m.valid → (conditionalTranspose m).valid" "by\n  intro m h\n  have or_false : ∀ p q : Bool, ((p || q) = false) ↔ (p = false ∧ q = false) := by\n    intro p q\n    cases p <;> cases q <;> decide\n  have ba : ∀ p q r : Bool, ((p && q) && r) = (p && (q && r)) := by\n    intro p q r\n    cases p <;> cases q <;> cases r <;> rfl\n  have bc : ∀ p q : Bool, (p && q) = (q && p) := by\n    intro p q\n    cases p <;> cases q <;> rfl\n  have bl : ∀ p q r : Bool, (p && (q && r)) = (q && (p && r)) := by\n    intro p q r\n    cases p <;> cases q <;> cases r <;> rfl\n  simp only [Board.valid, avoids, hasTriple, common, conditionalTranspose, or_false, ba, bc, bl, and_assoc, and_comm, and_left_comm] at h ⊢\n  exact h"
#print axioms conditionalTransposeValid
run_cmd do
  let info ← getConstInfo ``conditionalTransposeValid
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop conditionalTransposeValid {prop}"
trace_use conditionalTransposeValid Mail.rows
