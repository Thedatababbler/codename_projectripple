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

checked_def classify13_transpose "Board → Board" "fun m => ⟨⟨m.a.x, m.b.x, m.c.x, m.d.x⟩, ⟨m.a.y, m.b.y, m.c.y, m.d.y⟩, ⟨m.a.z, m.b.z, m.c.z, m.d.z⟩, ⟨m.a.w, m.b.w, m.c.w, m.d.w⟩⟩"
checked_prop classify13_orFalse "∀ p q : Bool, ((p || q) = false) ↔ (p = false ∧ q = false)" "by intro p q; cases p <;> cases q <;> decide"
checked_prop classify13_andFalse "∀ p q : Bool, ((p && q) = false) ↔ (p = false ∨ q = false)" "by intro p q; cases p <;> cases q <;> decide"
checked_prop classify13_transposeWeight "∀ m : Board, (classify13_transpose m).weight = m.weight" "by\n  intro m\n  simp only [Board.weight, Row.weight, classify13_transpose] <;> ac_rfl"
checked_prop classify13_rowsLower "∀ m : Board, m.weight = 13 → m.valid → 3 ≤ m.a.weight ∧ 3 ≤ m.b.weight ∧ 3 ≤ m.c.weight ∧ 3 ≤ m.d.weight" "by\n  intro m ht hv\n  change m.a.weight + m.b.weight + m.c.weight + m.d.weight = 13 at ht\n  change avoids m.b m.c m.d ∧ avoids m.a m.c m.d ∧ avoids m.a m.b m.d ∧ avoids m.a m.b m.c at hv\n  obtain ⟨ha, hb, hc, hd⟩ := hv\n  have hA := (Mail.rows m.b m.c m.d).1 ha\n  have hB := (Mail.rows m.a m.c m.d).1 hb\n  have hC := (Mail.rows m.a m.b m.d).1 hc\n  have hD := (Mail.rows m.a m.b m.c).1 hd\n  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega"
#print axioms classify13_transpose
run_cmd do
  let info ← getConstInfo ``classify13_transpose
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop classify13_transpose {prop}"
trace_use classify13_transpose Mail.rows
#print axioms classify13_orFalse
run_cmd do
  let info ← getConstInfo ``classify13_orFalse
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop classify13_orFalse {prop}"
trace_use classify13_orFalse Mail.rows
#print axioms classify13_andFalse
run_cmd do
  let info ← getConstInfo ``classify13_andFalse
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop classify13_andFalse {prop}"
trace_use classify13_andFalse Mail.rows
#print axioms classify13_transposeWeight
run_cmd do
  let info ← getConstInfo ``classify13_transposeWeight
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop classify13_transposeWeight {prop}"
trace_use classify13_transposeWeight Mail.rows
#print axioms classify13_rowsLower
run_cmd do
  let info ← getConstInfo ``classify13_rowsLower
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop classify13_rowsLower {prop}"
trace_use classify13_rowsLower Mail.rows
