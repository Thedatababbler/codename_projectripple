module
public import Frontier
open Frontier
namespace Baseline
@[expose] public def seed : Matrix := [5226, 4836, 3244, 2949, 4397, 5255, 683, 2151, 3778, 6562, 462, 6670, 4931, 1830, 7492, 1613, 3339, 7729, 1521, 6040, 6361, 2936]
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
public theorem seedChecked : seed.length = 22 ∧ Valid seed ∧ weight seed = 137 := by decide +kernel
public theorem lower140 : ∃ m : Matrix, m.length = 23 ∧ Valid m ∧ weight m = 140 := by
  exact ⟨19 :: seed, by decide +kernel⟩
end Baseline
#print axioms Baseline.seedChecked
#print axioms Baseline.lower140
