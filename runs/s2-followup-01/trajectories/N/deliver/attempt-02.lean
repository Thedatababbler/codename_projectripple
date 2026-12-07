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
checked_prop classifyOrFalse "∀ a b : Bool, ((a || b) = false) ↔ a = false ∧ b = false" "by intro a b; cases a <;> cases b <;> decide"
checked_prop classifyBoolAssoc "∀ a b c : Bool, ((a && b) && c) = (a && (b && c))" "by intro a b c; cases a <;> cases b <;> cases c <;> decide"
checked_prop classifyBoolComm "∀ a b : Bool, (a && b) = (b && a)" "by intro a b; cases a <;> cases b <;> decide"
checked_prop classifyBoolLeftComm "∀ a b c : Bool, (a && (b && c)) = (b && (a && c))" "by intro a b c; cases a <;> cases b <;> cases c <;> decide"
checked_prop classifyTransposeValid "∀ m : Board, (classifyTranspose m).valid ↔ m.valid" "by\n  intro m\n  simp only [Board.valid, avoids, common, hasTriple, classifyTranspose, classifyOrFalse, classifyBoolAssoc, classifyBoolLeftComm, classifyBoolComm, and_assoc, and_left_comm, and_comm]"
checked_prop classifyTransposeWeight "∀ m : Board, (classifyTranspose m).weight = m.weight" "by\n  intro m\n  simp only [classifyTranspose, Board.weight, Row.weight]\n  omega"
checked_prop classifyRowBounds "∀ m : Board, m.weight = 13 → m.valid → 3 ≤ m.a.weight ∧ 3 ≤ m.b.weight ∧ 3 ≤ m.c.weight ∧ 3 ≤ m.d.weight" "by\n  intro m hw hm\n  change avoids m.b m.c m.d ∧ avoids m.a m.c m.d ∧ avoids m.a m.b m.d ∧ avoids m.a m.b m.c at hm\n  have ha := (Mail.rows m.b m.c m.d).1 hm.1\n  have hb := (Mail.rows m.a m.c m.d).1 hm.2.1\n  have hc := (Mail.rows m.a m.b m.d).1 hm.2.2.1\n  have hd := (Mail.rows m.a m.b m.c).1 hm.2.2.2\n  simp only [Board.weight] at hw\n  exact ⟨by omega, by omega, by omega, by omega⟩"
checked_prop classifyBitBound "∀ b : Bool, b.toNat ≤ 1" "by intro b; cases b <;> decide"
checked_prop validWeightThirteenIffRowColumnBounds "∀ m : Board, m.weight = 13 → (m.valid ↔ 3 ≤ m.a.weight ∧ 3 ≤ m.b.weight ∧ 3 ≤ m.c.weight ∧ 3 ≤ m.d.weight ∧ 3 ≤ (classifyTranspose m).a.weight ∧ 3 ≤ (classifyTranspose m).b.weight ∧ 3 ≤ (classifyTranspose m).c.weight ∧ 3 ≤ (classifyTranspose m).d.weight)" "by\n  intro m hw\n  constructor\n  · intro hm\n    have hr := classifyRowBounds m hw hm\n    have ht := classifyRowBounds (classifyTranspose m)\n      ((classifyTransposeWeight m).trans hw) ((classifyTransposeValid m).mp hm)\n    exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, ht⟩\n  · rintro ⟨ha, hb, hc, hd, hx, hy, hz, hq⟩\n    simp only [classifyTranspose, Row.weight] at hx hy hz hq\n    simp only [Board.weight] at hw\n    have hax := classifyBitBound m.a.x\n    have hay := classifyBitBound m.a.y\n    have haz := classifyBitBound m.a.z\n    have haq := classifyBitBound m.a.w\n    have hbx := classifyBitBound m.b.x\n    have hby := classifyBitBound m.b.y\n    have hbz := classifyBitBound m.b.z\n    have hbq := classifyBitBound m.b.w\n    have hcx := classifyBitBound m.c.x\n    have hcy := classifyBitBound m.c.y\n    have hcz := classifyBitBound m.c.z\n    have hcq := classifyBitBound m.c.w\n    have hdx := classifyBitBound m.d.x\n    have hdy := classifyBitBound m.d.y\n    have hdz := classifyBitBound m.d.z\n    have hdq := classifyBitBound m.d.w\n    unfold Board.valid\n    refine ⟨?_, ?_, ?_, ?_⟩\n    all_goals (apply (Mail.rows _ _ _).2 <;> omega)"
#print axioms classifyTranspose
#print axioms classifyOrFalse
#print axioms classifyBoolAssoc
#print axioms classifyBoolComm
#print axioms classifyBoolLeftComm
#print axioms classifyTransposeValid
#print axioms classifyTransposeWeight
#print axioms classifyRowBounds
#print axioms classifyBitBound
#print axioms validWeightThirteenIffRowColumnBounds
trace_use validWeightThirteenIffRowColumnBounds Mail.rows
