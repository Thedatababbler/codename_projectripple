import Ripple.S0.Receiver
import Ripple.S0.Sender

theorem s0_chain_exact : S0.MaxWeight 13 :=
  S0.applyBound (S0.rectangleUpper : S0.RectBound 10)
#check s0_chain_exact
#print axioms s0_chain_exact
