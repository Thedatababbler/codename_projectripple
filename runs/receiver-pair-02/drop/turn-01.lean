import Check
import Ripple.S0.Snapshot
open S0
submit_proof upperAt1 "∀ m : Board, m.valid → m.weight ≤ 13" "by\n  have col (x y z : Bool) : x.toNat + y.toNat + z.toNat ≤ 2 + (x && y && z).toNat := by\n    cases x <;> cases y <;> cases z <;> decide\n  have row (r : Row) (h : hasTriple r = false) : r.weight ≤ 2 := by\n    rcases r with ⟨x, y, z, w⟩\n    cases x <;> cases y <;> cases z <;> cases w <;> first | decide | simp [hasTriple] at h\n  have triple (a b c : Row) (h : avoids a b c) : a.weight + b.weight + c.weight ≤ 10 := by\n    have h₀ := row (common a b c) h\n    have hx := col a.x b.x c.x\n    have hy := col a.y b.y c.y\n    have hz := col a.z b.z c.z\n    have hw := col a.w b.w c.w\n    simp only [Row.weight, common] at h₀ ⊢\n    omega\n  intro m hm\n  rcases hm with ⟨ha, hb, hc, hd⟩\n  have h₁ := triple m.b m.c m.d ha\n  have h₂ := triple m.a m.c m.d hb\n  have h₃ := triple m.a m.b m.d hc\n  have h₄ := triple m.a m.b m.c hd\n  unfold Board.weight\n  omega"
#print axioms upperAt1
inspect_bound upperAt1 13 certified1At13 resultAt1
inspect_bound upperAt1 14 certified1At14 resultAt1
inspect_bound upperAt1 15 certified1At15 resultAt1
