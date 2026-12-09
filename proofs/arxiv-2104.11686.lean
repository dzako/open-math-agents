import OMAStatements.S_arxiv_2104_11686
import Mathlib

namespace OMA.P_arxiv_2104_11686

open MeasureTheory intervalIntegral Set

lemma kernel_eq (z s p : ℝ) :
    (fun t : ℝ => (z - t) ^ (p - 1) * (if s < t then (1 : ℝ) else 0)) =
      (Ioi s).indicator (fun t : ℝ => (z - t) ^ (p - 1)) := by
  funext t
  by_cases h : s < t <;> simp [Set.indicator, h]

lemma kernel_integrable (z s p : ℝ) (hp : 0 < p) :
    IntervalIntegrable (fun t : ℝ => (z - t) ^ (p - 1) * (if s < t then (1 : ℝ) else 0))
      volume 0 z := by
  have h1 : IntervalIntegrable (fun x : ℝ => x ^ (p - 1)) volume z 0 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h2 := h1.comp_sub_left z
  simp only [sub_self, sub_zero] at h2
  rw [kernel_eq]
  exact ⟨h2.1.indicator measurableSet_Ioi, h2.2.indicator measurableSet_Ioi⟩

lemma kernel_integral (z s p : ℝ) (hp : 0 < p) (hs : 0 ≤ s) (hsz : s < z) :
    ∫ t in (0 : ℝ)..z, (z - t) ^ (p - 1) * (if s < t then (1 : ℝ) else 0) =
      (z - s) ^ p / p := by
  rw [intervalIntegral.integral_of_le (by linarith), kernel_eq,
    setIntegral_indicator measurableSet_Ioi]
  have hset : Ioc (0 : ℝ) z ∩ Ioi s = Ioc s z := by
    ext t
    simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩
      exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by linarith, h2⟩, h1⟩
  rw [hset, ← intervalIntegral.integral_of_le hsz.le,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (p - 1)) z, sub_self,
    integral_rpow (Or.inl (by linarith))]
  have hp' : p - 1 + 1 = p := by ring
  rw [hp', Real.zero_rpow hp.ne', sub_zero]

theorem solution_main : type_of% @OMA.S_arxiv_2104_11686.main := by
  intro σ h0 hfin p z hp hz
  set F := (hfin z).toFinset with hF
  have hmem : ∀ j, j ∈ F ↔ σ j < z := by
    intro j
    simp [F]
  rw [tsum_eq_sum (s := F) (fun j hj => by
    have : ¬ σ j < z := fun h => hj ((hmem j).2 h)
    rw [max_eq_right (by linarith), Real.zero_rpow hp.ne'])]
  have hcount : ∀ t ∈ uIcc (0 : ℝ) z,
      (z - t) ^ (p - 1) * OMA.S_arxiv_2104_11686.spectralCount σ t =
        ∑ j ∈ F, (z - t) ^ (p - 1) * (if σ j < t then (1 : ℝ) else 0) := by
    intro t ht
    rw [uIcc_of_le hz.le] at ht
    rw [← Finset.mul_sum]
    congr 1
    unfold OMA.S_arxiv_2104_11686.spectralCount
    apply tsum_eq_sum
    intro j hj
    have : ¬ σ j < z := fun h => hj ((hmem j).2 h)
    have : ¬ σ j < t := fun h => this (lt_of_lt_of_le h ht.2)
    simp [this]
  rw [intervalIntegral.integral_congr hcount,
    intervalIntegral.integral_finsetSum (fun j _ => kernel_integrable z (σ j) p hp),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [kernel_integral z (σ j) p hp (h0 j) ((hmem j).1 hj),
    max_eq_left (by linarith [(hmem j).1 hj])]
  field_simp

end OMA.P_arxiv_2104_11686

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_11686.main :=
  OMA.P_arxiv_2104_11686.solution_main
