module
public import Ripple.S0.Snapshot
public import Ripple.S0.Rectangle

public section

namespace S0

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
