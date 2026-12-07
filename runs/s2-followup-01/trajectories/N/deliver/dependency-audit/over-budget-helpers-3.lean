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
checked_prop classifyFalseNotTrue "∀ b : Bool, b = false ↔ ¬ (b = true)" "by intro b; cases b <;> decide"
checked_prop classifyAndTrue "∀ a b : Bool, (a && b) = true ↔ a = true ∧ b = true" "by intro a b; cases a <;> cases b <;> decide"
checked_prop classifyOrTrue "∀ a b : Bool, (a || b) = true ↔ a = true ∨ b = true" "by intro a b; cases a <;> cases b <;> decide"
checked_prop classifyTransposeValid "∀ m : Board, m.valid → (classifyTranspose m).valid" "by\n  intro m h\n  simp only [Board.valid, avoids, hasTriple, common, classifyTranspose,\n    classifyFalseNotTrue, classifyOrTrue, classifyAndTrue, not_or, and_assoc] at h ⊢\n  rcases h with ⟨h11, h12, h13, h14, h21, h22, h23, h24, h31, h32, h33, h34, h41, h42, h43, h44⟩\n  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩\n  · simpa only [and_assoc, and_left_comm, and_comm] using h44\n  · simpa only [and_assoc, and_left_comm, and_comm] using h34\n  · simpa only [and_assoc, and_left_comm, and_comm] using h24\n  · simpa only [and_assoc, and_left_comm, and_comm] using h14\n  · simpa only [and_assoc, and_left_comm, and_comm] using h43\n  · simpa only [and_assoc, and_left_comm, and_comm] using h33\n  · simpa only [and_assoc, and_left_comm, and_comm] using h23\n  · simpa only [and_assoc, and_left_comm, and_comm] using h13\n  · simpa only [and_assoc, and_left_comm, and_comm] using h42\n  · simpa only [and_assoc, and_left_comm, and_comm] using h32\n  · simpa only [and_assoc, and_left_comm, and_comm] using h22\n  · simpa only [and_assoc, and_left_comm, and_comm] using h12\n  · simpa only [and_assoc, and_left_comm, and_comm] using h41\n  · simpa only [and_assoc, and_left_comm, and_comm] using h31\n  · simpa only [and_assoc, and_left_comm, and_comm] using h21\n  · simpa only [and_assoc, and_left_comm, and_comm] using h11"
checked_prop classifyTransposeWeight "∀ m : Board, (classifyTranspose m).weight = m.weight" "by\n  intro m\n  simp only [Board.weight, classifyTranspose, Row.weight]\n  omega"
checked_prop classifyRowBounds "∀ m : Board, m.weight = 13 → m.valid → 3 ≤ m.a.weight ∧ 3 ≤ m.b.weight ∧ 3 ≤ m.c.weight ∧ 3 ≤ m.d.weight" "by\n  intro m hw hv\n  rcases (show avoids m.b m.c m.d ∧ avoids m.a m.c m.d ∧ avoids m.a m.b m.d ∧ avoids m.a m.b m.c from hv) with ⟨ha, hb, hc, hd⟩\n  have ba := (Mail.rows m.b m.c m.d).1 ha\n  have bb := (Mail.rows m.a m.c m.d).1 hb\n  have bc := (Mail.rows m.a m.b m.d).1 hc\n  have bd := (Mail.rows m.a m.b m.c).1 hd\n  simp only [Board.weight] at hw\n  exact ⟨by omega, by omega, by omega, by omega⟩"
checked_prop classifyBitBound "∀ b : Bool, b.toNat ≤ 1" "by intro b; cases b <;> decide"
#print axioms classifyTranspose
run_cmd do
  let info ← getConstInfo ``classifyTranspose
  let b ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop classifyTranspose {b}"
#print axioms classifyFalseNotTrue
run_cmd do
  let info ← getConstInfo ``classifyFalseNotTrue
  let b ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop classifyFalseNotTrue {b}"
#print axioms classifyAndTrue
run_cmd do
  let info ← getConstInfo ``classifyAndTrue
  let b ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop classifyAndTrue {b}"
#print axioms classifyOrTrue
run_cmd do
  let info ← getConstInfo ``classifyOrTrue
  let b ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop classifyOrTrue {b}"
#print axioms classifyTransposeValid
run_cmd do
  let info ← getConstInfo ``classifyTransposeValid
  let b ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop classifyTransposeValid {b}"
#print axioms classifyTransposeWeight
run_cmd do
  let info ← getConstInfo ``classifyTransposeWeight
  let b ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop classifyTransposeWeight {b}"
#print axioms classifyRowBounds
run_cmd do
  let info ← getConstInfo ``classifyRowBounds
  let b ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop classifyRowBounds {b}"
#print axioms classifyBitBound
run_cmd do
  let info ← getConstInfo ``classifyBitBound
  let b ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop classifyBitBound {b}"
trace_use classifyFalseNotTrue Facts.result
trace_use classifyFalseNotTrue Mail.rows
trace_use classifyAndTrue Facts.result
trace_use classifyAndTrue Mail.rows
trace_use classifyOrTrue Facts.result
trace_use classifyOrTrue Mail.rows
trace_use classifyTransposeValid Facts.result
trace_use classifyTransposeValid Mail.rows
trace_use classifyTransposeWeight Facts.result
trace_use classifyTransposeWeight Mail.rows
trace_use classifyRowBounds Facts.result
trace_use classifyRowBounds Mail.rows
trace_use classifyBitBound Facts.result
trace_use classifyBitBound Mail.rows
