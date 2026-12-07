module
public import Ripple.S0.Snapshot
open S0
public theorem Facts.result : S0.MaxWeight 13 :=
  And.intro (show ∀ m : Board, m.valid → m.weight ≤ 13 from
    by
      have col (x y z : Bool) : x.toNat + y.toNat + z.toNat ≤ 2 + (x && y && z).toNat := by
        cases x <;> cases y <;> cases z <;> decide
      have row (r : Row) (h : hasTriple r = false) : r.weight ≤ 2 := by
        rcases r with ⟨x, y, z, w⟩
        cases x <;> cases y <;> cases z <;> cases w <;> first | decide | simp [hasTriple] at h
      have triple (a b c : Row) (h : avoids a b c) : a.weight + b.weight + c.weight ≤ 10 := by
        have h₀ := row (common a b c) h
        have hx := col a.x b.x c.x
        have hy := col a.y b.y c.y
        have hz := col a.z b.z c.z
        have hw := col a.w b.w c.w
        simp only [Row.weight, common] at h₀ ⊢
        omega
      intro m hm
      rcases hm with ⟨ha, hb, hc, hd⟩
      have h₁ := triple m.b m.c m.d ha
      have h₂ := triple m.a m.c m.d hb
      have h₃ := triple m.a m.b m.d hc
      have h₄ := triple m.a m.b m.c hd
      unfold Board.weight
      omega) ⟨witness, witnessValid⟩
#print axioms Facts.result
