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

checked_def classifyTranspose "Board → Board" "fun m => ⟨⟨m.a.x, m.b.x, m.c.x, m.d.x⟩, ⟨m.a.y, m.b.y, m.c.y, m.d.y⟩, ⟨m.a.z, m.b.z, m.c.z, m.d.z⟩, ⟨m.a.w, m.b.w, m.c.w, m.d.w⟩⟩"
checked_prop classifyOrFalse "∀ p q : Bool, (p || q) = false ↔ p = false ∧ q = false" "by\n  intro p q\n  cases p <;> cases q <;> decide"
checked_prop classifyBoolLeftComm "∀ p q r : Bool, (p && (q && r)) = (q && (p && r))" "by\n  intro p q r\n  cases p <;> cases q <;> cases r <;> rfl"
checked_prop classifyTransposeWeight "∀ m : Board, (classifyTranspose m).weight = m.weight" "by\n  intro m\n  simp only [classifyTranspose, Board.weight, Row.weight]\n  omega"
checked_prop classifyRowBounds "∀ m : Board, m.weight = 13 → m.valid → 3 ≤ m.a.weight ∧ 3 ≤ m.b.weight ∧ 3 ≤ m.c.weight ∧ 3 ≤ m.d.weight" "by\n  intro m hw hm\n  rcases hm with ⟨ha, hb, hc, hd⟩\n  have sa := (Mail.rows m.b m.c m.d).1 ha\n  have sb := (Mail.rows m.a m.c m.d).1 hb\n  have sc := (Mail.rows m.a m.b m.d).1 hc\n  have sd := (Mail.rows m.a m.b m.c).1 hd\n  simp only [Board.weight] at hw\n  exact ⟨by omega, by omega, by omega, by omega⟩"
checked_prop classifyBitBound "∀ b : Bool, b.toNat ≤ 1" "by\n  intro b\n  cases b <;> decide"
#print axioms classifyTranspose
run_cmd do
  let info ← getConstInfo ``classifyTranspose
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop classifyTranspose {prop}"
trace_use classifyTranspose Mail.rows
#print axioms classifyOrFalse
run_cmd do
  let info ← getConstInfo ``classifyOrFalse
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop classifyOrFalse {prop}"
trace_use classifyOrFalse Mail.rows
#print axioms classifyBoolLeftComm
run_cmd do
  let info ← getConstInfo ``classifyBoolLeftComm
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop classifyBoolLeftComm {prop}"
trace_use classifyBoolLeftComm Mail.rows
#print axioms classifyTransposeWeight
run_cmd do
  let info ← getConstInfo ``classifyTransposeWeight
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop classifyTransposeWeight {prop}"
trace_use classifyTransposeWeight Mail.rows
#print axioms classifyRowBounds
run_cmd do
  let info ← getConstInfo ``classifyRowBounds
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop classifyRowBounds {prop}"
trace_use classifyRowBounds Mail.rows
#print axioms classifyBitBound
run_cmd do
  let info ← getConstInfo ``classifyBitBound
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop classifyBitBound {prop}"
trace_use classifyBitBound Mail.rows
trace_use classifyOrFalse Facts.result
trace_use classifyOrFalse Mail.rows
trace_use classifyBoolLeftComm Facts.result
trace_use classifyBoolLeftComm Mail.rows
trace_use classifyTransposeWeight Facts.result
trace_use classifyTransposeWeight Mail.rows
trace_use classifyRowBounds Facts.result
trace_use classifyRowBounds Mail.rows
trace_use classifyBitBound Facts.result
trace_use classifyBitBound Mail.rows
