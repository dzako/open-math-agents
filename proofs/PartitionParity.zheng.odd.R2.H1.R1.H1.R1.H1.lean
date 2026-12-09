import OMAReductions.R_PartitionParity_zheng_odd_R2_H1_R1_H1_R1
import Mathlib

namespace Q27ZhengSeed

/-- The index `n = 1` already works: the only term is `1 · (1/23) · p(1) = 1`. -/
theorem sol : OMA.R_PartitionParity_zheng_odd_R2_H1_R1_H1_R1.H1 := by
  refine ⟨1, le_refl _, ?_⟩
  rw [Nat.divisors_one, Finset.sum_singleton, if_pos (by norm_num)]
  norm_num [jacobiSym.one_left, Nat.partitionNumber_one]

end Q27ZhengSeed

theorem OMA.solution : OMA.R_PartitionParity_zheng_odd_R2_H1_R1_H1_R1.H1 := Q27ZhengSeed.sol
