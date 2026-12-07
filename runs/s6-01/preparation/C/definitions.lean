namespace Study
abbrev Ruler := List Nat
def diffs : List Nat → List Nat
  | [] => []
  | x :: xs => (xs.map (fun y => y-x)) ++ diffs xs
def span (a : Ruler) : Nat := a.getLastD 0
def Golomb (a : Ruler) : Prop := a.head? = some 0 ∧ a.Pairwise (· < ·) ∧ (diffs a).Nodup
def Family (a : Ruler) : Prop := a.length = 29 ∧ Golomb a
end Study
open Study
