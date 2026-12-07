import Ripple.S0.Receiver
example : (∀ m : S0.Board, m.weight ≤ 16) := S0.boardCapacity
example : S0.witness.valid ∧ S0.witness.weight = 13 := S0.witnessValid
example : S0.RectBound 10 → S0.MaxWeight 13 := S0.applyBound
#print axioms S0.boardCapacity
#print axioms S0.witnessValid
#print axioms S0.applyBound
