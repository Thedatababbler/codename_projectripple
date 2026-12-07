import Std
namespace MarkedCheck
def csmall (n k : Nat) : Nat := match k with
  | 0 => 1
  | 1 => n
  | 2 => n*(n-1)/2
  | 3 => n*(n-1)*(n-2)/6
  | _ => 0

def demand (a b c d x y : Nat) : Nat :=
  a*csmall x 3 + b*csmall x 2*y + c*x*csmall y 2 + d*csmall y 3
def capacity (a b c d h : Nat) : Nat :=
  a*csmall h 3 + 2*b*csmall h 2*(13-h) + 2*c*h*csmall (13-h) 2 + 2*d*csmall (13-h) 3

theorem profile_1 :
  (∀ x : Fin 14, x.val ≤ 11 → x.val ≤ 6 → 6 - x.val ≤ 13 - 11 → 20 ≤ demand 1 1 1 0 x.val (6-x.val)) ∧
  capacity 1 1 1 0 11 < 22*20 := by decide +kernel

theorem profile_2 :
  (∀ x : Fin 14, x.val ≤ 10 → x.val ≤ 7 → 7 - x.val ≤ 13 - 10 → 15 ≤ demand 1 0 1 0 x.val (7-x.val)) ∧
  (∀ x : Fin 14, x.val ≤ 10 → x.val ≤ 6 → 6 - x.val ≤ 13 - 10 → 8 ≤ demand 1 0 1 0 x.val (6-x.val)) ∧
  capacity 1 0 1 0 10 < 1*15 + 21*8 := by decide +kernel

theorem profile_3 :
  (∀ x : Fin 14, x.val ≤ 9 → x.val ≤ 8 → 8 - x.val ≤ 13 - 9 → 25 ≤ demand 1 0 1 0 x.val (8-x.val)) ∧
  (∀ x : Fin 14, x.val ≤ 9 → x.val ≤ 6 → 6 - x.val ≤ 13 - 9 → 8 ≤ demand 1 0 1 0 x.val (6-x.val)) ∧
  capacity 1 0 1 0 9 < 1*25 + 21*8 := by decide +kernel

theorem profile_4 :
  (∀ x : Fin 14, x.val ≤ 9 → x.val ≤ 7 → 7 - x.val ≤ 13 - 9 → 36 ≤ demand 3 0 2 0 x.val (7-x.val)) ∧
  (∀ x : Fin 14, x.val ≤ 9 → x.val ≤ 6 → 6 - x.val ≤ 13 - 9 → 20 ≤ demand 3 0 2 0 x.val (6-x.val)) ∧
  capacity 3 0 2 0 9 < 2*36 + 20*20 := by decide +kernel

theorem profile_5 :
  (∀ x : Fin 14, x.val ≤ 8 → x.val ≤ 8 → 8 - x.val ≤ 13 - 8 → 36 ≤ demand 2 0 1 1 x.val (8-x.val)) ∧
  (∀ x : Fin 14, x.val ≤ 8 → x.val ≤ 7 → 7 - x.val ≤ 13 - 8 → 21 ≤ demand 2 0 1 1 x.val (7-x.val)) ∧
  (∀ x : Fin 14, x.val ≤ 8 → x.val ≤ 6 → 6 - x.val ≤ 13 - 8 → 12 ≤ demand 2 0 1 1 x.val (6-x.val)) ∧
  capacity 2 0 1 1 8 < 1*36 + 1*21 + 20*12 := by decide +kernel

theorem profile_6 :
  (∀ x : Fin 14, x.val ≤ 8 → x.val ≤ 7 → 7 - x.val ≤ 13 - 8 → 77 ≤ demand 7 0 4 1 x.val (7-x.val)) ∧
  (∀ x : Fin 14, x.val ≤ 8 → x.val ≤ 6 → 6 - x.val ≤ 13 - 8 → 44 ≤ demand 7 0 4 1 x.val (6-x.val)) ∧
  capacity 7 0 4 1 8 < 3*77 + 19*44 := by decide +kernel
end MarkedCheck
#print axioms MarkedCheck.profile_1
#print axioms MarkedCheck.profile_2
#print axioms MarkedCheck.profile_3
#print axioms MarkedCheck.profile_4
#print axioms MarkedCheck.profile_5
#print axioms MarkedCheck.profile_6
