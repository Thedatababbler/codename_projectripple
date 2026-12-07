module
public import Ripple.S0.Basic

@[expose] public section

namespace S0

/-- Rows in order: 0111, 1011, 1101, 1111. -/
def witness : Board :=
  ⟨⟨false, true, true, true⟩, ⟨true, false, true, true⟩,
   ⟨true, true, false, true⟩, ⟨true, true, true, true⟩⟩

theorem witnessValid : witness.valid ∧ witness.weight = 13 := by
  unfold Board.valid avoids
  decide

theorem boardCapacity (m : Board) : m.weight ≤ 16 := by
  have rowBound (r : Row) : r.weight ≤ 4 := by
    obtain ⟨x, y, z, w⟩ := r
    cases x <;> cases y <;> cases z <;> cases w <;> decide
  have ha := rowBound m.a
  have hb := rowBound m.b
  have hc := rowBound m.c
  have hd := rowBound m.d
  unfold Board.weight
  omega

end S0
