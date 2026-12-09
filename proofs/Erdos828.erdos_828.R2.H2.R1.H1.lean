import OMAReductions.R_Erdos828_erdos_828_R2_H2_R1
import Mathlib

namespace Erdos828R2H2R1H1

private theorem solve_H1 : OMA.R_Erdos828_erdos_828_R2_H2_R1.H1 := by
  intro hnat a ha_odd ha_neg
  let k : ℕ := (-a).toNat
  have hk_eq : (k : ℤ) = -a := Int.toNat_of_nonneg (by omega)
  have hk_odd : Odd k := by
    obtain ⟨m, hm⟩ := ha_odd
    have hneg_odd : Odd (-a) := ⟨-m - 1, by omega⟩
    obtain ⟨r, hr⟩ := hneg_odd
    have hr_nonneg : 0 ≤ r := by omega
    refine ⟨r.toNat, ?_⟩
    have : (k : ℤ) = ((2 * r.toNat + 1 : ℕ) : ℤ) := by
      rw [hk_eq, hr]
      push_cast
      rw [Int.toNat_of_nonneg hr_nonneg]
    exact_mod_cast this
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨n, hnN, hkn, hn_odd, hdvd⟩ := hnat k hk_odd (N + 1)
  refine ⟨n, ⟨hn_odd, ?_⟩, by omega⟩
  have hcast : ((n.totient : ℕ) : ℤ) ∣ ((n - k : ℕ) : ℤ) := Int.ofNat_dvd.mpr hdvd
  have hsub : ((n - k : ℕ) : ℤ) = (n : ℤ) + a := by
    rw [Int.ofNat_sub hkn, hk_eq]
    ring
  rwa [hsub] at hcast

end Erdos828R2H2R1H1

theorem OMA.solution : OMA.R_Erdos828_erdos_828_R2_H2_R1.H1 :=
  Erdos828R2H2R1H1.solve_H1
