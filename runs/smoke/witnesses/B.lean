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

/-- B's local deletion argument consumes exactly the upper bound B requested. -/
theorem deletionSum (bound : RectBound 10) (m : Board) (h : m.valid) :
    3 * m.weight ≤ 40 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  have h1 := bound m.b m.c m.d h₁
  have h2 := bound m.a m.c m.d h₂
  have h3 := bound m.a m.b m.d h₃
  have h4 := bound m.a m.b m.c h₄
  unfold Board.weight
  omega

theorem applyBound (bound : RectBound 10) : MaxWeight 13 := by
  refine ⟨?_, ⟨witness, witnessValid⟩⟩
  intro m h
  have inequality := deletionSum bound m h
  omega

end S0
