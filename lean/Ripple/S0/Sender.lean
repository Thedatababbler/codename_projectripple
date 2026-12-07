module
public import Ripple.S0.Rectangle

public section

namespace S0

private theorem columnBound (a b c : Bool) :
    a.toNat + b.toNat + c.toNat ≤ 2 + (a && b && c).toNat := by
  cases a <;> cases b <;> cases c <;> decide

private theorem atMostTwo (r : Row) (h : hasTriple r = false) : r.weight ≤ 2 := by
  obtain ⟨x, y, z, w⟩ := r
  cases x <;> cases y <;> cases z <;> cases w <;> revert h <;> decide

theorem rectangleUpper : RectBound 10 := by
  intro a b c h
  have full := atMostTwo (common a b c) h
  have hx := columnBound a.x b.x c.x
  have hy := columnBound a.y b.y c.y
  have hz := columnBound a.z b.z c.z
  have hw := columnBound a.w b.w c.w
  simp only [Row.weight, common] at full ⊢
  omega

end S0
