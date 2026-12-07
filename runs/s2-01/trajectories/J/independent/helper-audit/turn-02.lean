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

checked_def crowded12 "Board → Prop" "fun m => m.a.weight ≤ 2 ∨ m.b.weight ≤ 2 ∨ m.c.weight ≤ 2 ∨ m.d.weight ≤ 2 ∨ (Row.mk m.a.x m.b.x m.c.x m.d.x).weight ≤ 2 ∨ (Row.mk m.a.y m.b.y m.c.y m.d.y).weight ≤ 2 ∨ (Row.mk m.a.z m.b.z m.c.z m.d.z).weight ≤ 2 ∨ (Row.mk m.a.w m.b.w m.c.w m.d.w).weight ≤ 2"
checked_def enumBits12 "(Bool → Bool) → Bool" "fun p => p false && p true"
checked_prop enumBitsSound12 "∀ (p : Bool → Bool), enumBits12 p = true → ∀ b, p b = true" "by\n  intro p h b\n  cases hx : p false <;> cases hy : p true <;> simp [enumBits12, hx, hy] at h\n  cases b <;> assumption"
checked_def enumRows12 "(Row → Bool) → Bool" "fun p => enumBits12 (fun x => enumBits12 (fun y => enumBits12 (fun z => enumBits12 (fun w => p (Row.mk x y z w)))))"
checked_prop enumRowsSound12 "∀ (p : Row → Bool), enumRows12 p = true → ∀ r, p r = true" "by\n  intro p h r\n  cases r with\n  | mk x y z w =>\n    unfold enumRows12 at h\n    have hx := enumBitsSound12 _ h x\n    have hy := enumBitsSound12 _ hx y\n    have hz := enumBitsSound12 _ hy z\n    exact enumBitsSound12 _ hz w"
checked_prop rowCap12 "∀ r : Row, r.weight ≤ 4" "by\n  intro r\n  cases r with\n  | mk x y z w => cases x <;> cases y <;> cases z <;> cases w <;> decide"
checked_def heavyDecision12 "∀ m : Board, Decidable (13 ≤ m.weight → m.valid → crowded12 m → False)" "by\n  intro m\n  unfold Board.valid avoids crowded12\n  infer_instance"
checked_def rejectHeavy12 "Board → Bool" "fun m => @decide (13 ≤ m.weight → m.valid → crowded12 m → False) (heavyDecision12 m)"
checked_def scanC12 "Row → Row → Row → Bool" "fun a b c => if 9 ≤ a.weight + b.weight + c.weight then enumRows12 (fun d => rejectHeavy12 (Board.mk a b c d)) else true"
checked_def scanB12 "Row → Row → Bool" "fun a b => if 5 ≤ a.weight + b.weight then enumRows12 (scanC12 a b) else true"
checked_def scanA12 "Row → Bool" "fun a => enumRows12 (scanB12 a)"
checked_prop scanAComplete12 "∀ a : Row, scanA12 a = true" "by\n  intro a\n  cases a with\n  | mk x y z w => cases x <;> cases y <;> cases z <;> cases w <;> rfl"
#print axioms crowded12
run_cmd do
  let info ← getConstInfo ``crowded12
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop crowded12 {prop}"
#print axioms enumBits12
run_cmd do
  let info ← getConstInfo ``enumBits12
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop enumBits12 {prop}"
#print axioms enumBitsSound12
run_cmd do
  let info ← getConstInfo ``enumBitsSound12
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop enumBitsSound12 {prop}"
#print axioms enumRows12
run_cmd do
  let info ← getConstInfo ``enumRows12
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop enumRows12 {prop}"
#print axioms enumRowsSound12
run_cmd do
  let info ← getConstInfo ``enumRowsSound12
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop enumRowsSound12 {prop}"
#print axioms rowCap12
run_cmd do
  let info ← getConstInfo ``rowCap12
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop rowCap12 {prop}"
#print axioms heavyDecision12
run_cmd do
  let info ← getConstInfo ``heavyDecision12
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop heavyDecision12 {prop}"
#print axioms rejectHeavy12
run_cmd do
  let info ← getConstInfo ``rejectHeavy12
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop rejectHeavy12 {prop}"
#print axioms scanC12
run_cmd do
  let info ← getConstInfo ``scanC12
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop scanC12 {prop}"
#print axioms scanB12
run_cmd do
  let info ← getConstInfo ``scanB12
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop scanB12 {prop}"
#print axioms scanA12
run_cmd do
  let info ← getConstInfo ``scanA12
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop scanA12 {prop}"
#print axioms scanAComplete12
run_cmd do
  let info ← getConstInfo ``scanAComplete12
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop scanAComplete12 {prop}"
