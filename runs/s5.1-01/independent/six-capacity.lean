module
public import Std
public theorem supportLine (x : Nat) (hx : x ≤ 7) :
    3*x ≤ [0,0,0,1,4,10,20,35].getD x 0 + 8 := by
  match x with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | n+8 => omega
public theorem aggregateSix (inside outside tri : Nat)
    (hi : inside ≤ 2*6+21*2) (ht : tri ≤ 2*35) (ho : 3*outside ≤ tri+23*8) :
    inside+outside ≤ 138 := by omega
#print axioms supportLine
#print axioms aggregateSix
