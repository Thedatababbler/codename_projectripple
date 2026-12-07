module
public import Ripple.S0.Basic
open S0
public theorem Mail.rows : ∀ a b c : Row, (avoids a b c → a.weight + b.weight + c.weight ≤ 10) ∧ (a.weight + b.weight + c.weight ≤ 10 → 2 ≤ a.x.toNat + b.x.toNat + c.x.toNat → 2 ≤ a.y.toNat + b.y.toNat + c.y.toNat → 2 ≤ a.z.toNat + b.z.toNat + c.z.toNat → 2 ≤ a.w.toNat + b.w.toNat + c.w.toNat → avoids a b c) := by
  intro a b c
  have ht (r : Row) : hasTriple r = false ↔ r.weight ≤ 2 := by
    rcases r with ⟨x, y, z, w⟩
    cases x <;> cases y <;> cases z <;> cases w <;> decide
  have hb (p q r : Bool) :
      p.toNat + q.toNat + r.toNat ≤ 2 + (p && q && r).toNat ∧
      (2 ≤ p.toNat + q.toNat + r.toNat → p.toNat + q.toNat + r.toNat = 2 + (p && q && r).toNat) := by
    cases p <;> cases q <;> cases r <;> decide
  have hx := hb a.x b.x c.x
  have hy := hb a.y b.y c.y
  have hz := hb a.z b.z c.z
  have hw := hb a.w b.w c.w
  simp only [avoids, ht, Row.weight, common]
  constructor
  · intro h
    have hx' := hx.1
    have hy' := hy.1
    have hz' := hz.1
    have hw' := hw.1
    omega
  · intro h hxc hyc hzc hwc
    have hx' := hx.2 hxc
    have hy' := hy.2 hyc
    have hz' := hz.2 hzc
    have hw' := hw.2 hwc
    omega
#print axioms Mail.rows
