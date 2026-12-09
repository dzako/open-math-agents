import OMAStatements.S_arxiv_2506_20239
import Mathlib

namespace P2506

open MeasureTheory Set OMA.S_arxiv_2506_20239
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) (tests : Set (Set α))

theorem bdd (f : α → ℝ) (hf : Integrable f μ) (h : ℝ) (hh : 0 < h) :
    BddAbove (scores μ tests f h) := by
  refine ⟨(∫ x, ‖f x‖ ∂μ) / h, ?_⟩
  have hB : 0 ≤ ∫ x, ‖f x‖ ∂μ := integral_nonneg (fun x => norm_nonneg _)
  rintro r (rfl | ⟨C, hC, hfin, rfl⟩)
  · positivity
  · have h1 : ‖∫ x in C, f x ∂μ‖ ≤ ∫ x, ‖f x‖ ∂μ :=
      (norm_integral_le_integral_norm _).trans
        (setIntegral_le_integral hf.norm (Filter.Eventually.of_forall (fun x => norm_nonneg _)))
    have h2 : 0 ≤ μ.real C := measureReal_nonneg
    calc ‖∫ x in C, f x ∂μ‖ / (μ.real C + h) ≤ (∫ x, ‖f x‖ ∂μ) / (μ.real C + h) :=
          div_le_div_of_nonneg_right h1 (by linarith)
      _ ≤ (∫ x, ‖f x‖ ∂μ) / h := div_le_div_of_nonneg_left hB hh (by linarith)

theorem sSup_nonneg (f : α → ℝ) (hf : Integrable f μ) (h : ℝ) (hh : 0 < h) :
    0 ≤ sSup (scores μ tests f h) :=
  le_csSup (bdd μ tests f hf h hh) (mem_insert 0 _)

theorem sSup_anti (f : α → ℝ) (hf : Integrable f μ) (h1 h2 : ℝ) (hh1 : 0 < h1)
    (h12 : h1 ≤ h2) : sSup (scores μ tests f h2) ≤ sSup (scores μ tests f h1) := by
  refine csSup_le (insert_nonempty _ _) ?_
  rintro r (rfl | ⟨C, hC, hfin, rfl⟩)
  · exact sSup_nonneg μ tests f hf h1 hh1
  · have h0 : 0 ≤ μ.real C := measureReal_nonneg
    calc ‖∫ x in C, f x ∂μ‖ / (μ.real C + h2) ≤ ‖∫ x in C, f x ∂μ‖ / (μ.real C + h1) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) (by linarith)
      _ ≤ sSup (scores μ tests f h1) :=
          le_csSup (bdd μ tests f hf h1 hh1) (mem_insert_of_mem _ ⟨C, hC, hfin, rfl⟩)

theorem sSup_ratio (f : α → ℝ) (hf : Integrable f μ) (h1 h2 : ℝ) (hh1 : 0 < h1)
    (h12 : h1 ≤ h2) : h1 / h2 * sSup (scores μ tests f h1) ≤ sSup (scores μ tests f h2) := by
  have hh2 : 0 < h2 := lt_of_lt_of_le hh1 h12
  have key : sSup (scores μ tests f h1) ≤ h2 / h1 * sSup (scores μ tests f h2) := by
    refine csSup_le (insert_nonempty _ _) ?_
    rintro r (rfl | ⟨C, hC, hfin, rfl⟩)
    · have := sSup_nonneg μ tests f hf h2 hh2
      positivity
    · have h0 : 0 ≤ μ.real C := measureReal_nonneg
      have hle : ‖∫ x in C, f x ∂μ‖ / (μ.real C + h2) ≤ sSup (scores μ tests f h2) :=
        le_csSup (bdd μ tests f hf h2 hh2) (mem_insert_of_mem _ ⟨C, hC, hfin, rfl⟩)
      have hN := norm_nonneg (∫ x in C, f x ∂μ)
      calc ‖∫ x in C, f x ∂μ‖ / (μ.real C + h1)
          ≤ h2 / h1 * (‖∫ x in C, f x ∂μ‖ / (μ.real C + h2)) := by
            have e : h2 / h1 * (‖∫ x in C, f x ∂μ‖ / (μ.real C + h2)) =
                (h2 * ‖∫ x in C, f x ∂μ‖) / (h1 * (μ.real C + h2)) := by rw [div_mul_div_comm]
            rw [e, div_le_div_iff₀ (by linarith) (by positivity)]
            have : h1 * (μ.real C + h2) ≤ h2 * (μ.real C + h1) := by nlinarith
            nlinarith
        _ ≤ h2 / h1 * sSup (scores μ tests f h2) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
  have : h1 / h2 * (h2 / h1) = 1 := by field_simp
  calc h1 / h2 * sSup (scores μ tests f h1) ≤ h1 / h2 * (h2 / h1 * sSup (scores μ tests f h2)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = sSup (scores μ tests f h2) := by rw [← mul_assoc, this, one_mul]

variable (m : Set (ModelFunction μ))

theorem ratios_nonneg (h : ℝ) (hh : 0 < h) : ∀ r ∈ ratios μ tests m h, 0 ≤ r := by
  rintro r (rfl | ⟨p, hp, q, hq, hN, rfl⟩)
  · norm_num
  · have := sSup_nonneg μ tests _ (p.2.1.sub q.2.1) h hh
    positivity

theorem kappa_bdd (h : ℝ) (hh : 0 < h) : BddBelow (ratios μ tests m h) :=
  ⟨0, ratios_nonneg μ tests m h hh⟩

theorem kappa_le_one (h : ℝ) (hh : 0 < h) : kappa μ tests m h ≤ 1 :=
  csInf_le (kappa_bdd μ tests m h hh) (mem_insert 1 _)

theorem kappa_nonneg (h : ℝ) (hh : 0 < h) : 0 ≤ kappa μ tests m h :=
  le_csInf (insert_nonempty _ _) (ratios_nonneg μ tests m h hh)

theorem kappa_anti (h1 h2 : ℝ) (hh1 : 0 < h1) (h12 : h1 ≤ h2) :
    kappa μ tests m h2 ≤ kappa μ tests m h1 := by
  have hh2 : 0 < h2 := lt_of_lt_of_le hh1 h12
  refine le_csInf (insert_nonempty _ _) ?_
  rintro r (rfl | ⟨p, hp, q, hq, hN, rfl⟩)
  · exact kappa_le_one μ tests m h2 hh2
  · calc kappa μ tests m h2 ≤ sSup (scores μ tests (p.val - q.val) h2) /
          lpNorm (p.val - q.val) ∞ μ :=
          csInf_le (kappa_bdd μ tests m h2 hh2) (mem_insert_of_mem _ ⟨p, hp, q, hq, hN, rfl⟩)
      _ ≤ _ := div_le_div_of_nonneg_right
          (sSup_anti μ tests _ (p.2.1.sub q.2.1) h1 h2 hh1 h12) hN.le

theorem kappa_ratio (h1 h2 : ℝ) (hh1 : 0 < h1) (h12 : h1 ≤ h2) :
    h1 / h2 * kappa μ tests m h1 ≤ kappa μ tests m h2 := by
  have hh2 : 0 < h2 := lt_of_lt_of_le hh1 h12
  have hc : 0 ≤ h1 / h2 := by positivity
  have hc1 : h1 / h2 ≤ 1 := (div_le_one hh2).2 h12
  refine le_csInf (insert_nonempty _ _) ?_
  rintro r (rfl | ⟨p, hp, q, hq, hN, rfl⟩)
  · have := kappa_le_one μ tests m h1 hh1
    have := kappa_nonneg μ tests m h1 hh1
    nlinarith
  · have hk : kappa μ tests m h1 ≤ sSup (scores μ tests (p.val - q.val) h1) /
        lpNorm (p.val - q.val) ∞ μ :=
      csInf_le (kappa_bdd μ tests m h1 hh1) (mem_insert_of_mem _ ⟨p, hp, q, hq, hN, rfl⟩)
    have hs := sSup_ratio μ tests _ (p.2.1.sub q.2.1) h1 h2 hh1 h12
    calc h1 / h2 * kappa μ tests m h1 ≤ h1 / h2 * (sSup (scores μ tests (p.val - q.val) h1) /
          lpNorm (p.val - q.val) ∞ μ) := mul_le_mul_of_nonneg_left hk hc
      _ = (h1 / h2 * sSup (scores μ tests (p.val - q.val) h1)) /
          lpNorm (p.val - q.val) ∞ μ := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hs hN.le

theorem kappa_lip (x h : ℝ) (hx : 0 < x) (hh : 0 < h) :
    |kappa μ tests m x - kappa μ tests m h| ≤ |x - h| / h := by
  rcases le_total x h with hxh | hxh
  · have a1 := kappa_anti μ tests m x h hx hxh
    have a2 := kappa_ratio μ tests m x h hx hxh
    have a3 := kappa_le_one μ tests m x hx
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    have e : (1 - x / h) * kappa μ tests m x ≤ 1 - x / h := by
      have : 0 ≤ 1 - x / h := by rw [sub_nonneg]; exact (div_le_one hh).2 hxh
      nlinarith
    have e2 : 1 - x / h = -(x - h) / h := by field_simp; ring
    nlinarith
  · have a1 := kappa_anti μ tests m h x hh hxh
    have a2 := kappa_ratio μ tests m h x hh hxh
    have a3 := kappa_le_one μ tests m h hh
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    have e : (1 - h / x) * kappa μ tests m h ≤ 1 - h / x := by
      have : 0 ≤ 1 - h / x := by rw [sub_nonneg]; exact (div_le_one hx).2 hxh
      nlinarith
    have e2 : 1 - h / x = (x - h) / x := by field_simp
    have e3 : (x - h) / x ≤ (x - h) / h := div_le_div_of_nonneg_left (by linarith) hh hxh
    nlinarith

end P2506

open MeasureTheory Set P2506 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_20239.main := by
  intro α _ μ _ tests m _ κ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h1 hh1 h2 hh2 h12
    exact kappa_anti μ tests m h1 h2 (mem_Ioi.1 hh1) h12
  · intro h0 hh0 hk h hh
    rcases le_total h h0 with hle | hle
    · exact lt_of_lt_of_le hk (kappa_anti μ tests m h h0 hh hle)
    · have := kappa_ratio μ tests m h0 h hh0 hle
      have hc : 0 < h0 / h := by positivity
      exact lt_of_lt_of_le (mul_pos hc hk) this
  · intro h hh
    replace hh : 0 < h := hh
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε * h, by positivity, fun x hx hxd => ?_⟩
    rw [Real.dist_eq] at hxd ⊢
    have := kappa_lip μ tests m x h (mem_Ioi.1 hx) hh
    calc |κ x - κ h| ≤ |x - h| / h := this
      _ < ε := by rw [div_lt_iff₀ hh]; exact hxd
  · intro h1 hh1 h2 hh2
    rcases le_total h1 h2 with h12 | h12
    · rw [min_eq_left h12, max_eq_right h12]
      have a1 := kappa_anti μ tests m h1 h2 hh1 h12
      have a2 := kappa_ratio μ tests m h1 h2 hh1 h12
      have hc : 0 ≤ 1 - h1 / h2 := by
        rw [sub_nonneg]; exact (div_le_one (lt_of_lt_of_le hh1 h12)).2 h12
      rw [abs_of_nonneg (by linarith), abs_of_nonneg hc]
      show κ h1 - κ h2 ≤ (1 - h1 / h2) * κ h1
      linarith
    · rw [min_eq_right h12, max_eq_left h12]
      have a1 := kappa_anti μ tests m h2 h1 hh2 h12
      have a2 := kappa_ratio μ tests m h2 h1 hh2 h12
      have hc : 0 ≤ 1 - h2 / h1 := by
        rw [sub_nonneg]; exact (div_le_one (lt_of_lt_of_le hh2 h12)).2 h12
      rw [abs_of_nonpos (by linarith), abs_of_nonneg hc]
      show -(κ h1 - κ h2) ≤ (1 - h2 / h1) * κ h2
      linarith
