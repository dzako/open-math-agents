import OMAStatements.S_mo_476743
import Mathlib

namespace OMA.P_mo_476743

open OMA.S_mo_476743

private lemma kernel_iff (e o : Entries 4) :
    AllOrthogonal (assemble e o) ↔ o ∈ (sliceMap e).ker := by
  let T := assemble e o
  have hk : sliceMap e o 0 = star (∑ i, ∑ j, T i j 0 * star (T i j 1)) := by
    simp [T, assemble, sliceMap, Fin.sum_univ_two]
    ring
  have hj : sliceMap e o 1 = star (∑ i, ∑ k, T i 0 k * star (T i 1 k)) := by
    simp [T, assemble, sliceMap, Fin.sum_univ_two]
    ring
  have hi : sliceMap e o 2 = star (∑ j, ∑ k, T 0 j k * star (T 1 j k)) := by
    simp [T, assemble, sliceMap, Fin.sum_univ_two]
    ring
  rw [LinearMap.mem_ker]
  change AllOrthogonal T ↔ _
  constructor
  · rintro ⟨h0, h1, h2⟩
    funext k
    fin_cases k
    · change sliceMap e o 0 = 0
      rw [hk, h0, star_zero]
    · change sliceMap e o 1 = 0
      rw [hj, h1, star_zero]
    · change sliceMap e o 2 = 0
      rw [hi, h2, star_zero]
  · intro h
    refine ⟨star_injective ?_, star_injective ?_, star_injective ?_⟩
    · rw [← hk, star_zero]
      exact congrFun h 0
    · rw [← hj, star_zero]
      exact congrFun h 1
    · rw [← hi, star_zero]
      exact congrFun h 2

private noncomputable def adjacent (e : Entries 4) : Entries 3 →ₗ[ℝ] Entries 3 where
  toFun u := sliceMap e (completeOdd u 0)
  map_add' := by
    intro u v
    rw [← map_add]
    congr 1
    funext i
    fin_cases i <;> simp [completeOdd]
  map_smul' := by
    intro c u
    rw [← map_smul]
    congr 1
    funext i
    fin_cases i <;> simp [completeOdd]

private lemma row_bound {a b c x y z : ℂ} {r : ℝ}
    (h : star a * x + b * star y + c * star z = 0) (hy : ‖y‖ ≤ r) (hz : ‖z‖ ≤ r) :
    ‖a‖ * ‖x‖ ≤ (‖b‖ + ‖c‖) * r := by
  have hneg : star a * x = -(b * star y + c * star z) :=
    eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using h)
  calc
    _ = ‖star a * x‖ := by simp
    _ = ‖b * star y + c * star z‖ := by rw [hneg, norm_neg]
    _ ≤ ‖b * star y‖ + ‖c * star z‖ := norm_add_le _ _
    _ ≤ _ := by
      simp only [norm_mul, norm_star, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hy (norm_nonneg b))
        (mul_le_mul_of_nonneg_left hz (norm_nonneg c))

private lemma adjacent_injective (e : Entries 4)
    (he : ‖e 1‖ + ‖e 2‖ + ‖e 3‖ < ‖e 0‖) : Function.Injective (adjacent e) := by
  let s := ‖e 1‖ + ‖e 2‖ + ‖e 3‖
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have ha : 0 < ‖e 0‖ := hs.trans_lt he
  have zero_of_map_zero (u : Entries 3) (hu : adjacent e u = 0) : u = 0 := by
    have hrow0 : star (e 0) * u 0 + e 1 * star (u 1) + e 2 * star (u 2) = 0 := by
      simpa [adjacent, sliceMap, completeOdd] using congrFun hu 0
    have hrow1 : star (e 0) * u 1 + e 1 * star (u 0) + e 3 * star (u 2) = 0 := by
      simpa [adjacent, sliceMap, completeOdd] using congrFun hu 1
    have hrow2 : star (e 0) * u 2 + e 2 * star (u 0) + e 3 * star (u 1) = 0 := by
      simpa [adjacent, sliceMap, completeOdd] using congrFun hu 2
    have hb (i : Fin 3) : ‖u i‖ ≤ ‖u‖ := norm_le_pi_norm u i
    have hrows (i : Fin 3) : ‖e 0‖ * ‖u i‖ ≤ s * ‖u‖ := by
      fin_cases i
      · exact (row_bound hrow0 (hb 1) (hb 2)).trans
          (mul_le_mul_of_nonneg_right (by dsimp [s]; linarith [norm_nonneg (e 3)]) (norm_nonneg u))
      · exact (row_bound hrow1 (hb 0) (hb 2)).trans
          (mul_le_mul_of_nonneg_right (by dsimp [s]; linarith [norm_nonneg (e 2)]) (norm_nonneg u))
      · exact (row_bound hrow2 (hb 0) (hb 1)).trans
          (mul_le_mul_of_nonneg_right (by dsimp [s]; linarith [norm_nonneg (e 1)]) (norm_nonneg u))
    have hnorm : ‖u‖ ≤ (s * ‖u‖) / ‖e 0‖ :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
        (le_div_iff₀ ha).2 (by simpa only [mul_comm ‖u i‖] using hrows i)
    by_contra hne
    have hlt := mul_lt_mul_of_pos_right he (norm_pos_iff.mpr hne)
    have hle := (le_div_iff₀ ha).1 hnorm
    exact (not_lt_of_ge (by simpa only [mul_comm ‖u‖] using hle)) hlt
  intro u v huv
  apply sub_eq_zero.mp
  exact zero_of_map_zero (u - v) (by rw [map_sub, huv, sub_self])

private lemma complete_dominant (e : Entries 4)
    (he : ‖e 1‖ + ‖e 2‖ + ‖e 3‖ < ‖e 0‖) (w : ℂ) :
    ∃! u : Entries 3, AllOrthogonal (assemble e (completeOdd u w)) := by
  have hinj := adjacent_injective e he
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  let b := sliceMap e (completeOdd 0 w)
  have iff_eq (u : Entries 3) :
      AllOrthogonal (assemble e (completeOdd u w)) ↔ adjacent e u = -b := by
    have split : completeOdd u w = completeOdd u 0 + completeOdd 0 w := by
      funext i
      fin_cases i <;> simp [completeOdd]
    rw [kernel_iff, LinearMap.mem_ker, split, map_add]
    change adjacent e u + b = 0 ↔ adjacent e u = -b
    exact add_eq_zero_iff_eq_neg
  obtain ⟨u, hu⟩ := hsurj (-b)
  exact ⟨u, (iff_eq u).2 hu, fun v hv => hinj ((iff_eq v).1 hv |>.trans hu.symm)⟩

end OMA.P_mo_476743

open OMA.S_mo_476743 OMA.P_mo_476743

theorem OMA.solution : type_of% @OMA.S_mo_476743.main := by
  classical
  refine ⟨?_, kernel_iff, ?_, complete_dominant⟩
  · intro T
    funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [assemble, evenPart, oddPart]
  · intro e
    have hdim := (sliceMap e).finrank_range_add_finrank_ker
    have hrange := (sliceMap e).range.finrank_le
    norm_num [Entries, Module.finrank_pi_fintype] at hdim hrange
    omega
