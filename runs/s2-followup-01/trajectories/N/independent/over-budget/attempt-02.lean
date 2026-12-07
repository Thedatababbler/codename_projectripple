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
checked_prop extremalFourFalse "∀ p q r s : Bool, (p || q || r || s) = false ↔ p = false ∧ q = false ∧ r = false ∧ s = false" "by\n  intro p q r s\n  cases p <;> cases q <;> cases r <;> cases s <;> decide"
checked_prop extremalNineTranspose "∀ a b c d e f g h i : Bool, ((a && b && c) && (d && e && f) && (g && h && i)) = ((a && d && g) && (b && e && h) && (c && f && i))" "by\n  intros\n  first | ac_rfl | simp only [Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]"
checked_prop extremalTransposeValid "∀ m : Board, (extremalTranspose m).valid ↔ m.valid" "by\n  intro m\n  simp only [Board.valid, avoids, hasTriple, common, extremalTranspose, extremalFourFalse]\n  constructor <;> intro h <;>\n    rcases h with ⟨⟨h11, h12, h13, h14⟩, ⟨h21, h22, h23, h24⟩, ⟨h31, h32, h33, h34⟩, ⟨h41, h42, h43, h44⟩⟩ <;>\n    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>\n    rw [extremalNineTranspose] <;> assumption"
checked_prop extremalTransposeWeight "∀ m : Board, (extremalTranspose m).weight = m.weight" "by\n  intro m\n  simp only [Board.weight, Row.weight, extremalTranspose]\n  omega"
checked_prop extremalBitCap "∀ p : Bool, p.toNat ≤ 1" "by\n  intro p\n  cases p <;> decide"
checked_prop extremalTripleFalse "∀ p q r : Bool, (p && q && r) = false ↔ ¬ (p = true ∧ q = true ∧ r = true)" "by\n  intro p q r\n  cases p <;> cases q <;> cases r <;> decide"
checked_prop extremalTripleTrue "∀ p q r : Bool, (p && q && r) = true ↔ p.toNat + q.toNat + r.toNat = 3" "by\n  intro p q r\n  cases p <;> cases q <;> cases r <;> decide"
checked_prop extremalNineBound "∀ a b c d e f g h i : Bool, ((a && b && c) && (d && e && f) && (g && h && i)) = false ↔ (a.toNat + b.toNat + c.toNat) + (d.toNat + e.toNat + f.toNat) + (g.toNat + h.toNat + i.toNat) ≤ 8" "by\n  intro a b c d e f g h i\n  rw [extremalTripleFalse]\n  simp only [extremalTripleTrue]\n  have ha := extremalBitCap a\n  have hb := extremalBitCap b\n  have hc := extremalBitCap c\n  have hd := extremalBitCap d\n  have he := extremalBitCap e\n  have hf := extremalBitCap f\n  have hg := extremalBitCap g\n  have hh := extremalBitCap h\n  have hi := extremalBitCap i\n  constructor\n  · intro hn\n    by_contra ht\n    apply hn\n    exact ⟨by omega, by omega, by omega⟩\n  · rintro ht ⟨h1, h2, h3⟩\n    omega"
checked_def extremalCheck "Nat → Nat → Nat → Nat → Prop" "fun x y z w => x + y + z ≤ 8 ∧ x + y + w ≤ 8 ∧ x + z + w ≤ 8 ∧ y + z + w ≤ 8"
checked_prop extremalAvoidCheck "∀ a b c : Row, avoids a b c ↔ extremalCheck (a.x.toNat + b.x.toNat + c.x.toNat) (a.y.toNat + b.y.toNat + c.y.toNat) (a.z.toNat + b.z.toNat + c.z.toNat) (a.w.toNat + b.w.toNat + c.w.toNat)" "by\n  intros\n  simp only [avoids, hasTriple, common, extremalCheck, extremalFourFalse, extremalNineBound]"
checked_prop extremalCheckTotal "∀ {x y z w : Nat}, extremalCheck x y z w → x + y + z + w ≤ 10" "by\n  intro x y z w h\n  obtain ⟨h1, h2, h3, h4⟩ := h\n  omega"
checked_prop extremalThreeRowsTotal "∀ {a b c : Row}, avoids a b c → a.weight + b.weight + c.weight ≤ 10" "by\n  intro a b c h\n  have ht := extremalCheckTotal ((extremalAvoidCheck a b c).mp h)\n  simp only [Row.weight]\n  omega"
checked_prop extremalRowBounds "∀ m : Board, m.weight = 13 → m.valid → 3 ≤ m.a.weight ∧ 3 ≤ m.b.weight ∧ 3 ≤ m.c.weight ∧ 3 ≤ m.d.weight" "by\n  intro m hw hv\n  obtain ⟨h1, h2, h3, h4⟩ := hv\n  have ha := extremalThreeRowsTotal h1\n  have hb := extremalThreeRowsTotal h2\n  have hc := extremalThreeRowsTotal h3\n  have hd := extremalThreeRowsTotal h4\n  simp only [Board.weight] at hw\n  exact ⟨by omega, by omega, by omega, by omega⟩"
checked_prop extremalCheckOfSums "∀ x y z w i j k l : Nat, x + y + z + w + (i + j + k + l) = 13 → 3 ≤ i + j + k + l → 3 ≤ x + i → 3 ≤ y + j → 3 ≤ z + k → 3 ≤ w + l → i ≤ 1 → j ≤ 1 → k ≤ 1 → l ≤ 1 → extremalCheck x y z w" "by\n  intro x y z w i j k l ht hr hx hy hz hw hi hj hk hl\n  exact ⟨by omega, by omega, by omega, by omega⟩"
checked_prop weightThirteenClassification "∀ m : Board, m.weight = 13 → (m.valid ↔ 3 ≤ m.a.weight ∧ 3 ≤ m.b.weight ∧ 3 ≤ m.c.weight ∧ 3 ≤ m.d.weight ∧ 3 ≤ (extremalTranspose m).a.weight ∧ 3 ≤ (extremalTranspose m).b.weight ∧ 3 ≤ (extremalTranspose m).c.weight ∧ 3 ≤ (extremalTranspose m).d.weight)" "by\n  intro m hwgt\n  constructor\n  · intro hv\n    obtain ⟨ha, hb, hc, hd⟩ := extremalRowBounds m hwgt hv\n    have ht : (extremalTranspose m).weight = 13 := (extremalTransposeWeight m).trans hwgt\n    obtain ⟨hx, hy, hz, hw⟩ := extremalRowBounds (extremalTranspose m) ht ((extremalTransposeValid m).mp hv)\n    exact ⟨ha, hb, hc, hd, hx, hy, hz, hw⟩\n  · rintro ⟨ha, hb, hc, hd, hx, hy, hz, hw⟩\n    simp only [extremalTranspose, Row.weight] at ha hb hc hd hx hy hz hw\n    simp only [Board.weight, Row.weight] at hwgt\n    simp only [Board.valid, extremalAvoidCheck]\n    refine ⟨?_, ?_, ?_, ?_⟩\n    · refine extremalCheckOfSums _ _ _ _ _ _ _ _ ?_ ha ?_ ?_ ?_ ?_ (extremalBitCap m.a.x) (extremalBitCap m.a.y) (extremalBitCap m.a.z) (extremalBitCap m.a.w) <;> omega\n    · refine extremalCheckOfSums _ _ _ _ _ _ _ _ ?_ hb ?_ ?_ ?_ ?_ (extremalBitCap m.b.x) (extremalBitCap m.b.y) (extremalBitCap m.b.z) (extremalBitCap m.b.w) <;> omega\n    · refine extremalCheckOfSums _ _ _ _ _ _ _ _ ?_ hc ?_ ?_ ?_ ?_ (extremalBitCap m.c.x) (extremalBitCap m.c.y) (extremalBitCap m.c.z) (extremalBitCap m.c.w) <;> omega\n    · refine extremalCheckOfSums _ _ _ _ _ _ _ _ ?_ hd ?_ ?_ ?_ ?_ (extremalBitCap m.d.x) (extremalBitCap m.d.y) (extremalBitCap m.d.z) (extremalBitCap m.d.w) <;> omega"
#print axioms extremalTranspose
#print axioms extremalFourFalse
#print axioms extremalNineTranspose
#print axioms extremalTransposeValid
#print axioms extremalTransposeWeight
#print axioms extremalBitCap
#print axioms extremalTripleFalse
#print axioms extremalTripleTrue
#print axioms extremalNineBound
#print axioms extremalCheck
#print axioms extremalAvoidCheck
#print axioms extremalCheckTotal
#print axioms extremalThreeRowsTotal
#print axioms extremalRowBounds
#print axioms extremalCheckOfSums
#print axioms weightThirteenClassification
