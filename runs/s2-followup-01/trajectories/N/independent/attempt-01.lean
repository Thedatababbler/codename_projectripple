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

checked_def extremalTranspose "Board → Board" "fun m => ⟨⟨m.a.x, m.b.x, m.c.x, m.d.x⟩, ⟨m.a.y, m.b.y, m.c.y, m.d.y⟩, ⟨m.a.z, m.b.z, m.c.z, m.d.z⟩, ⟨m.a.w, m.b.w, m.c.w, m.d.w⟩⟩"
checked_prop extremalOrFalse "∀ x y : Bool, ((x || y) = false) ↔ (x = false ∧ y = false)" "by intro x y; cases x <;> cases y <;> decide"
checked_prop extremalEqFalse "∀ x : Bool, (x = false) ↔ ¬ (x = true)" "by intro x; cases x <;> decide"
checked_prop extremalAndTrue "∀ x y : Bool, ((x && y) = true) ↔ (x = true ∧ y = true)" "by intro x y; cases x <;> cases y <;> decide"
checked_prop extremalTransposeValid "∀ m : Board, (extremalTranspose m).valid ↔ m.valid" "by\n  intro m\n  simp only [extremalTranspose, Board.valid, avoids, hasTriple, common, extremalOrFalse] <;>\n    simp only [extremalEqFalse, extremalAndTrue, and_assoc, and_left_comm, and_comm]"
checked_prop extremalTransposeWeight "∀ m : Board, (extremalTranspose m).weight = m.weight" "by\n  intro m\n  simp only [extremalTranspose, Board.weight, Row.weight]\n  omega"
checked_prop extremalHasTriple "∀ r : Row, (hasTriple r = false) ↔ r.weight ≤ 2" "by\n  rintro ⟨a, b, c, d⟩\n  cases a <;> cases b <;> cases c <;> cases d <;> decide"
checked_prop extremalBitCap "∀ x : Bool, x.toNat ≤ 1" "by intro x; cases x <;> decide"
checked_prop extremalBitBalance "∀ x y z : Bool, x.toNat + y.toNat + z.toNat ≤ (x && y && z).toNat + 2 ∧ (2 ≤ x.toNat + y.toNat + z.toNat → x.toNat + y.toNat + z.toNat = (x && y && z).toNat + 2)" "by intro x y z; cases x <;> cases y <;> cases z <;> decide"
checked_prop extremalThreeBalance "∀ a b c : Row, a.weight + b.weight + c.weight ≤ (common a b c).weight + 8 ∧ (2 ≤ a.x.toNat + b.x.toNat + c.x.toNat → 2 ≤ a.y.toNat + b.y.toNat + c.y.toNat → 2 ≤ a.z.toNat + b.z.toNat + c.z.toNat → 2 ≤ a.w.toNat + b.w.toNat + c.w.toNat → a.weight + b.weight + c.weight = (common a b c).weight + 8)" "by\n  intro a b c\n  have hx := extremalBitBalance a.x b.x c.x\n  have hy := extremalBitBalance a.y b.y c.y\n  have hz := extremalBitBalance a.z b.z c.z\n  have hw := extremalBitBalance a.w b.w c.w\n  simp only [Row.weight, common]\n  constructor\n  · have ex := hx.1\n    have ey := hy.1\n    have ez := hz.1\n    have ew := hw.1\n    omega\n  · intro px py pz pw\n    have ex := hx.2 px\n    have ey := hy.2 py\n    have ez := hz.2 pz\n    have ew := hw.2 pw\n    omega"
checked_prop extremalAvoidOfBounds "∀ a b c : Row, a.weight + b.weight + c.weight ≤ 10 → 2 ≤ a.x.toNat + b.x.toNat + c.x.toNat → 2 ≤ a.y.toNat + b.y.toNat + c.y.toNat → 2 ≤ a.z.toNat + b.z.toNat + c.z.toNat → 2 ≤ a.w.toNat + b.w.toNat + c.w.toNat → avoids a b c" "by\n  intro a b c ht hx hy hz hw\n  have e := (extremalThreeBalance a b c).2 hx hy hz hw\n  exact (extremalHasTriple (common a b c)).2 (by omega)"
checked_prop extremalRowBounds "∀ m : Board, m.weight = 13 → m.valid → 3 ≤ m.a.weight ∧ 3 ≤ m.b.weight ∧ 3 ≤ m.c.weight ∧ 3 ≤ m.d.weight" "by\n  intro m h hv\n  change avoids m.b m.c m.d ∧ avoids m.a m.c m.d ∧ avoids m.a m.b m.d ∧ avoids m.a m.b m.c at hv\n  obtain ⟨ha, hb, hc, hd⟩ := hv\n  have ea := (extremalHasTriple (common m.b m.c m.d)).1 ha\n  have eb := (extremalHasTriple (common m.a m.c m.d)).1 hb\n  have ec := (extremalHasTriple (common m.a m.b m.d)).1 hc\n  have ed := (extremalHasTriple (common m.a m.b m.c)).1 hd\n  have fa := (extremalThreeBalance m.b m.c m.d).1\n  have fb := (extremalThreeBalance m.a m.c m.d).1\n  have fc := (extremalThreeBalance m.a m.b m.d).1\n  have fd := (extremalThreeBalance m.a m.b m.c).1\n  simp only [Board.weight] at h\n  exact ⟨by omega, by omega, by omega, by omega⟩"
checked_prop weightThirteenClassification "∀ m : Board, m.weight = 13 → (m.valid ↔ 3 ≤ m.a.weight ∧ 3 ≤ m.b.weight ∧ 3 ≤ m.c.weight ∧ 3 ≤ m.d.weight ∧ 3 ≤ (extremalTranspose m).a.weight ∧ 3 ≤ (extremalTranspose m).b.weight ∧ 3 ≤ (extremalTranspose m).c.weight ∧ 3 ≤ (extremalTranspose m).d.weight)" "by\n  intro m h\n  constructor\n  · intro hv\n    obtain ⟨ha, hb, hc, hd⟩ := extremalRowBounds m h hv\n    have ht : (extremalTranspose m).weight = 13 := (extremalTransposeWeight m).trans h\n    obtain ⟨hx, hy, hz, hw⟩ := extremalRowBounds (extremalTranspose m) ht ((extremalTransposeValid m).2 hv)\n    exact ⟨ha, hb, hc, hd, hx, hy, hz, hw⟩\n  · rintro ⟨ha, hb, hc, hd, hx, hy, hz, hw⟩\n    simp only [extremalTranspose, Row.weight] at hx hy hz hw\n    simp only [Board.weight] at h\n    have ax := extremalBitCap m.a.x\n    have ay := extremalBitCap m.a.y\n    have az := extremalBitCap m.a.z\n    have aw := extremalBitCap m.a.w\n    have bx := extremalBitCap m.b.x\n    have by' := extremalBitCap m.b.y\n    have bz := extremalBitCap m.b.z\n    have bw := extremalBitCap m.b.w\n    have cx := extremalBitCap m.c.x\n    have cy := extremalBitCap m.c.y\n    have cz := extremalBitCap m.c.z\n    have cw := extremalBitCap m.c.w\n    have dx := extremalBitCap m.d.x\n    have dy := extremalBitCap m.d.y\n    have dz := extremalBitCap m.d.z\n    have dw := extremalBitCap m.d.w\n    change avoids m.b m.c m.d ∧ avoids m.a m.c m.d ∧ avoids m.a m.b m.d ∧ avoids m.a m.b m.c\n    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply extremalAvoidOfBounds <;> omega"
#print axioms extremalTranspose
#print axioms extremalOrFalse
#print axioms extremalEqFalse
#print axioms extremalAndTrue
#print axioms extremalTransposeValid
#print axioms extremalTransposeWeight
#print axioms extremalHasTriple
#print axioms extremalBitCap
#print axioms extremalBitBalance
#print axioms extremalThreeBalance
#print axioms extremalAvoidOfBounds
#print axioms extremalRowBounds
#print axioms weightThirteenClassification
