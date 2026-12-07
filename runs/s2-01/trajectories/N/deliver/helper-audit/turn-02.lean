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
checked_prop classify13_orFalse "∀ a b : Bool, (a || b) = false ↔ a = false ∧ b = false" "by intro a b; cases a <;> cases b <;> decide"
checked_prop classify13_andTrue "∀ a b : Bool, (a && b) = true ↔ a = true ∧ b = true" "by intro a b; cases a <;> cases b <;> decide"
checked_prop classify13_notTrue "∀ a : Bool, a = false ↔ ¬ a = true" "by intro a; cases a <;> decide"
checked_prop classify13_boxSwap "∀ a b c d e f g h i : Bool, ((a && b && c) && (d && e && f) && (g && h && i)) = false ↔ ((a && d && g) && (b && e && h) && (c && f && i)) = false" "by\n  intro a b c d e f g h i\n  simp only [classify13_notTrue, classify13_andTrue, and_assoc]\n  constructor <;> intro hn <;> rintro ⟨ha, hb, hc, hd, he, hf, hg, hh, hi⟩ <;>\n    exact hn ⟨ha, hd, hg, hb, he, hh, hc, hf, hi⟩"
checked_prop classify13_transposeValid "∀ m : Board, m.valid ↔ (classify13_transpose m).valid" "by\n  intro m\n  simp only [Board.valid, avoids, hasTriple, common, classify13_transpose, classify13_orFalse, and_assoc]\n  constructor <;>\n    rintro ⟨h11, h12, h13, h14, h21, h22, h23, h24, h31, h32, h33, h34, h41, h42, h43, h44⟩ <;>\n    exact ⟨(classify13_boxSwap _ _ _ _ _ _ _ _ _).mp h44,\n      (classify13_boxSwap _ _ _ _ _ _ _ _ _).mp h34,\n      (classify13_boxSwap _ _ _ _ _ _ _ _ _).mp h24,\n      (classify13_boxSwap _ _ _ _ _ _ _ _ _).mp h14,\n      (classify13_boxSwap _ _ _ _ _ _ _ _ _).mp h43,\n      (classify13_boxSwap _ _ _ _ _ _ _ _ _).mp h33,\n      (classify13_boxSwap _ _ _ _ _ _ _ _ _).mp h23,\n      (classify13_boxSwap _ _ _ _ _ _ _ _ _).mp h13,\n      (classify13_boxSwap _ _ _ _ _ _ _ _ _).mp h42,\n      (classify13_boxSwap _ _ _ _ _ _ _ _ _).mp h32,\n      (classify13_boxSwap _ _ _ _ _ _ _ _ _).mp h22,\n      (classify13_boxSwap _ _ _ _ _ _ _ _ _).mp h12,\n      (classify13_boxSwap _ _ _ _ _ _ _ _ _).mp h41,\n      (classify13_boxSwap _ _ _ _ _ _ _ _ _).mp h31,\n      (classify13_boxSwap _ _ _ _ _ _ _ _ _).mp h21,\n      (classify13_boxSwap _ _ _ _ _ _ _ _ _).mp h11⟩"
checked_prop classify13_transposeWeight "∀ m : Board, (classify13_transpose m).weight = m.weight" "by intro m; simp only [classify13_transpose, Board.weight, Row.weight]; omega"
checked_prop classify13_rowsLower "∀ m : Board, m.weight = 13 → m.valid → 3 ≤ m.a.weight ∧ 3 ≤ m.b.weight ∧ 3 ≤ m.c.weight ∧ 3 ≤ m.d.weight" "by\n  intro m ht hv\n  change m.a.weight + m.b.weight + m.c.weight + m.d.weight = 13 at ht\n  change avoids m.b m.c m.d ∧ avoids m.a m.c m.d ∧ avoids m.a m.b m.d ∧ avoids m.a m.b m.c at hv\n  obtain ⟨ha, hb, hc, hd⟩ := hv\n  have h1 := (Mail.rows m.b m.c m.d).1 ha\n  have h2 := (Mail.rows m.a m.c m.d).1 hb\n  have h3 := (Mail.rows m.a m.b m.d).1 hc\n  have h4 := (Mail.rows m.a m.b m.c).1 hd\n  exact ⟨by omega, by omega, by omega, by omega⟩"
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
#print axioms classify13_andTrue
run_cmd do
  let info ← getConstInfo ``classify13_andTrue
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop classify13_andTrue {prop}"
trace_use classify13_andTrue Mail.rows
#print axioms classify13_notTrue
run_cmd do
  let info ← getConstInfo ``classify13_notTrue
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop classify13_notTrue {prop}"
trace_use classify13_notTrue Mail.rows
#print axioms classify13_boxSwap
run_cmd do
  let info ← getConstInfo ``classify13_boxSwap
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop classify13_boxSwap {prop}"
trace_use classify13_boxSwap Mail.rows
#print axioms classify13_transposeValid
run_cmd do
  let info ← getConstInfo ``classify13_transposeValid
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop classify13_transposeValid {prop}"
trace_use classify13_transposeValid Mail.rows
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
