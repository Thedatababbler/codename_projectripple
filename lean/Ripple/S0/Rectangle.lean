module
public import Ripple.S0.Basic

@[expose] public section

namespace S0

def RectBound (k : Nat) : Prop :=
  ∀ a b c : Row, avoids a b c → a.weight + b.weight + c.weight ≤ k

end S0
