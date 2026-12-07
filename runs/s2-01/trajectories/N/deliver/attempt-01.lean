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
checked_prop classify13_transposeValid "∀ m : Board, m.valid ↔ (classify13_transpose m).valid" "by\n  intro m\n  simp only [Board.valid, avoids, hasTriple, common, classify13_transpose, classify13_orFalse, classify13_andFalse] <;>\n    first | ac_rfl | simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm, or_comm]"
checked_prop classify13_transposeWeight "∀ m : Board, (classify13_transpose m).weight = m.weight" "by\n  intro m\n  simp only [Board.weight, Row.weight, classify13_transpose] <;> ac_rfl"
checked_prop classify13_rowsLower "∀ m : Board, m.weight = 13 → m.valid → 3 ≤ m.a.weight ∧ 3 ≤ m.b.weight ∧ 3 ≤ m.c.weight ∧ 3 ≤ m.d.weight" "by\n  intro m ht hv\n  change m.a.weight + m.b.weight + m.c.weight + m.d.weight = 13 at ht\n  change avoids m.b m.c m.d ∧ avoids m.a m.c m.d ∧ avoids m.a m.b m.d ∧ avoids m.a m.b m.c at hv\n  obtain ⟨ha, hb, hc, hd⟩ := hv\n  have hA := (Mail.rows m.b m.c m.d).1 ha\n  have hB := (Mail.rows m.a m.c m.d).1 hb\n  have hC := (Mail.rows m.a m.b m.d).1 hc\n  have hD := (Mail.rows m.a m.b m.c).1 hd\n  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega"
checked_prop classification_weight_thirteen "∀ m : Board, m.weight = 13 → (m.valid ↔ 3 ≤ m.a.weight ∧ 3 ≤ m.b.weight ∧ 3 ≤ m.c.weight ∧ 3 ≤ m.d.weight ∧ 3 ≤ m.a.x.toNat + m.b.x.toNat + m.c.x.toNat + m.d.x.toNat ∧ 3 ≤ m.a.y.toNat + m.b.y.toNat + m.c.y.toNat + m.d.y.toNat ∧ 3 ≤ m.a.z.toNat + m.b.z.toNat + m.c.z.toNat + m.d.z.toNat ∧ 3 ≤ m.a.w.toNat + m.b.w.toNat + m.c.w.toNat + m.d.w.toNat)" "by\n  intro m ht\n  constructor\n  · intro hv\n    obtain ⟨ha, hb, hc, hd⟩ := classify13_rowsLower m ht hv\n    obtain ⟨hx, hy, hz, hw⟩ := classify13_rowsLower (classify13_transpose m)\n      ((classify13_transposeWeight m).trans ht) ((classify13_transposeValid m).mp hv)\n    exact ⟨ha, hb, hc, hd, hx, hy, hz, hw⟩\n  · rintro ⟨ha, hb, hc, hd, hx, hy, hz, hw⟩\n    change m.a.weight + m.b.weight + m.c.weight + m.d.weight = 13 at ht\n    have bit (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide\n    have hax := bit m.a.x\n    have hay := bit m.a.y\n    have haz := bit m.a.z\n    have haw := bit m.a.w\n    have hbx := bit m.b.x\n    have hby := bit m.b.y\n    have hbz := bit m.b.z\n    have hbw := bit m.b.w\n    have hcx := bit m.c.x\n    have hcy := bit m.c.y\n    have hcz := bit m.c.z\n    have hcw := bit m.c.w\n    have hdx := bit m.d.x\n    have hdy := bit m.d.y\n    have hdz := bit m.d.z\n    have hdw := bit m.d.w\n    change avoids m.b m.c m.d ∧ avoids m.a m.c m.d ∧ avoids m.a m.b m.d ∧ avoids m.a m.b m.c\n    refine ⟨(Mail.rows m.b m.c m.d).2 ?_ ?_ ?_ ?_ ?_,\n      (Mail.rows m.a m.c m.d).2 ?_ ?_ ?_ ?_ ?_,\n      (Mail.rows m.a m.b m.d).2 ?_ ?_ ?_ ?_ ?_,\n      (Mail.rows m.a m.b m.c).2 ?_ ?_ ?_ ?_ ?_⟩ <;> omega"
#print axioms classify13_transpose
#print axioms classify13_orFalse
#print axioms classify13_andFalse
#print axioms classify13_transposeValid
#print axioms classify13_transposeWeight
#print axioms classify13_rowsLower
#print axioms classification_weight_thirteen
trace_use classification_weight_thirteen Mail.rows
