module
public import Std
namespace Study
public abbrev Matrix := List Nat
@[expose] public def mass (m : Matrix) : Nat := (m.map (fun c => (List.range 24).countP (fun r => c.testBit r))).sum
@[expose] public def Legal (m : Matrix) : Prop := m.length = 25 ∧ (∀ c ∈ m, c < 2^24) ∧
  ∀ i j k : Fin m.length, i < j → j < k → (List.range 24).countP (fun r => (m[i].testBit r && m[j].testBit r && m[k].testBit r)) ≤ 2
@[expose] public def seed : List Nat := [403759, 807518, 1615036, 3230072, 6460144, 12920288, 9063361, 1349507, 2699014, 5398028, 10796056, 4814897, 9629794, 2482373, 4964746, 9929492, 3081769, 6163538, 12327076, 7876937, 15753874, 14730533, 12683851, 8590487]
@[expose] public def retained (m : Matrix) : Nat := (seed.filter (fun c => m.contains c)).length
@[expose] public def Family (m : Matrix) : Prop := Legal m ∧ 22 ≤ retained m
end Study
open Study
