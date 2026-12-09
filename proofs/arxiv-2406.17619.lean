import OMAStatements.S_arxiv_2406_17619
import Mathlib

namespace OMA.P_arxiv_2406_17619

open Set MeasureTheory ProbabilityTheory
open OMA.S_arxiv_2406_17619

lemma tm_succ (ψ : ℕ → ℝ) (T v : ℕ) (h : v + 1 ≤ T) :
    tailMass ψ T v = (1 - ψ (v + 1)) * tailMass ψ T (v + 1) := by
  unfold tailMass
  have hs : Finset.Ioc v T = insert (v + 1) (Finset.Ioc (v + 1) T) := by
    ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [hs, Finset.prod_insert (by simp)]

lemma tm_ge (ψ : ℕ → ℝ) (T v : ℕ) (h : T ≤ v) : tailMass ψ T v = 1 := by
  unfold tailMass
  rw [Finset.Ioc_eq_empty (by omega), Finset.prod_empty]

lemma factor_nonneg (ψ : ℕ → ℝ) (T : ℕ) (h1 : ψ 1 = 1)
    (hψ : ∀ i, 1 < i → i ≤ T → 0 < ψ i ∧ ψ i < 1) (i : ℕ) (hi1 : 1 ≤ i) (hiT : i ≤ T) :
    0 ≤ 1 - ψ i ∧ 1 - ψ i ≤ 1 := by
  rcases Nat.eq_or_lt_of_le hi1 with h | h
  · subst h; rw [h1]; norm_num
  · have := hψ i h hiT; constructor <;> linarith

lemma tm_nonneg (ψ : ℕ → ℝ) (T : ℕ) (h1 : ψ 1 = 1)
    (hψ : ∀ i, 1 < i → i ≤ T → 0 < ψ i ∧ ψ i < 1) (v : ℕ) : 0 ≤ tailMass ψ T v := by
  unfold tailMass
  apply Finset.prod_nonneg
  intro i hi
  rw [Finset.mem_Ioc] at hi
  exact (factor_nonneg ψ T h1 hψ i (by omega) hi.2).1

lemma tm_pos (ψ : ℕ → ℝ) (T : ℕ)
    (hψ : ∀ i, 1 < i → i ≤ T → 0 < ψ i ∧ ψ i < 1) (v : ℕ) (hv : 1 ≤ v) :
    0 < tailMass ψ T v := by
  unfold tailMass
  apply Finset.prod_pos
  intro i hi
  rw [Finset.mem_Ioc] at hi
  have := hψ i (by omega) hi.2
  linarith

lemma tm_mono (ψ : ℕ → ℝ) (T : ℕ) (h1 : ψ 1 = 1)
    (hψ : ∀ i, 1 < i → i ≤ T → 0 < ψ i ∧ ψ i < 1) : Monotone (tailMass ψ T) := by
  apply monotone_nat_of_le_succ
  intro v
  by_cases h : v + 1 ≤ T
  · rw [tm_succ ψ T v h]
    have hf := factor_nonneg ψ T h1 hψ (v + 1) (by omega) h
    exact mul_le_of_le_one_left (tm_nonneg ψ T h1 hψ _) hf.2
  · rw [tm_ge ψ T v (by omega), tm_ge ψ T (v + 1) (by omega)]

lemma endpoint_meas (S : ℕ → ℝ) : Measurable (endpoint S) := by
  apply measurable_to_countable'
  intro k
  cases k with
  | zero =>
    have hs : endpoint S ⁻¹' {0} = (⋃ i : ℕ, Ico (S i) (S (i + 1)))ᶜ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, endpoint, mem_compl_iff, mem_iUnion]
      split_ifs with h
      · simp only [false_iff, not_not]; exact h
      · simp only [true_iff]; exact h
    rw [hs]
    exact (MeasurableSet.iUnion fun i => measurableSet_Ico).compl
  | succ n =>
    have hs : endpoint S ⁻¹' {n + 1} =
        Ico (S n) (S (n + 1)) ∩ ⋂ (j : ℕ) (_ : j < n), (Ico (S j) (S (j + 1)))ᶜ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, endpoint, mem_inter_iff, mem_iInter,
        mem_compl_iff]
      split_ifs with h
      · rw [Nat.add_right_cancel_iff, Nat.find_eq_iff]
      · simp only [false_iff, not_and]
        intro hx
        exact absurd ⟨n, hx⟩ h
    rw [hs]
    exact measurableSet_Ico.inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_Ico.compl)

lemma endpoint_pre (S : ℕ → ℝ) (hS : Monotone S) (w : ℕ) :
    endpoint S ⁻¹' {w + 1} = Ico (S w) (S (w + 1)) := by
  ext x
  simp only [mem_preimage, mem_singleton_iff, endpoint]
  split_ifs with h
  · rw [Nat.add_right_cancel_iff, Nat.find_eq_iff]
    constructor
    · intro hh; exact hh.1
    · intro hx
      refine ⟨hx, fun n hn hn' => ?_⟩
      have h1 : S (n + 1) ≤ S w := hS (by omega)
      exact absurd hn'.2 (not_lt.mpr (le_trans h1 hx.1))
  · constructor
    · intro hh; exact absurd hh (by simp)
    · intro hx; exact absurd ⟨w, hx⟩ h

theorem solution_main : type_of% @OMA.S_arxiv_2406_17619.main := by
  intro Ω _ P _ T m hT hm ψ hψ1 hψ U hUm hind hlaw
  refine ⟨hind.comp (fun _ => endpoint (tailMass ψ T)) (fun _ => endpoint_meas _), ?_⟩
  intro e v hv hve
  have he := e.1.2
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  have hmono := tm_mono ψ T hψ1 hψ
  have hpos : 0 < tailMass ψ T (e.1.val - 1) := tm_pos ψ T hψ _ (by omega)
  rw [Set.preimage_comp, endpoint_pre _ hmono w,
    ← Measure.map_apply (hUm e) measurableSet_Ico, hlaw e, cond_apply measurableSet_Ico,
    Set.inter_eq_right.mpr (Ico_subset_Ico (tm_nonneg ψ T hψ1 hψ w) (hmono (by omega))),
    Real.volume_Ico, Real.volume_Ico]
  have hsub : tailMass ψ T (w + 1) - tailMass ψ T w = ψ (w + 1) * tailMass ψ T (w + 1) := by
    rw [tm_succ ψ T w (by omega)]; ring
  rw [hsub, sub_zero, ENNReal.ofReal_div_of_pos hpos, div_eq_mul_inv, mul_comm]

end OMA.P_arxiv_2406_17619

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_17619.main :=
  OMA.P_arxiv_2406_17619.solution_main
