import OMAStatements.S_mo_188333
import Mathlib

open MeasureTheory

noncomputable def OMA.tent_188333 (x : ℝ) : ℝ := max 0 (1 - |x|)

lemma OMA.tent_cont_188333 : Continuous OMA.tent_188333 := by
  unfold OMA.tent_188333; fun_prop

lemma OMA.tent_zero_188333 (x : ℝ) (hx : x ∉ Set.Icc (-1 : ℝ) 1) : OMA.tent_188333 x = 0 := by
  unfold OMA.tent_188333
  have : 1 < |x| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; exact hx
  exact max_eq_left (by linarith)

theorem OMA.solution : type_of% @OMA.S_mo_188333.main := by
  refine ⟨?_, ?_⟩
  · intro n μ hμ hconc p q hp hpc hq hqc hint
    funext x
    by_contra hne
    set h : EuclideanSpace ℝ (Fin n) → ℝ := fun y => p y - q y with hhdef
    have hhx : h x ≠ 0 := sub_ne_zero.mpr hne
    have hcont : Continuous h := hp.sub hq
    have hcs : HasCompactSupport h := hpc.sub hqc
    have hI : ∀ t, Integrable (fun y => h x * h y) (μ t) := fun t =>
      (hcont.integrable_of_hasCompactSupport hcs).const_mul (h x)
    have hzero : ∀ t, ∫ y, h x * h y ∂μ t = 0 := by
      intro t
      rw [integral_const_mul]
      have : ∫ y, h y ∂μ t = 0 := by
        simp only [hhdef]
        rw [integral_sub (hp.integrable_of_hasCompactSupport hpc)
          (hq.integrable_of_hasCompactSupport hqc), hint t, sub_self]
      rw [this, mul_zero]
    have hpos : 0 < |h x| := abs_pos.mpr hhx
    obtain ⟨δ, hδ, hδh⟩ := Metric.continuous_iff.mp hcont x (|h x| / 2) (by linarith)
    obtain ⟨t, ht⟩ := hconc x δ hδ
    have hae : ∀ᵐ y ∂μ t, (fun _ => h x ^ 2 / 2) y ≤ h x * h y := by
      filter_upwards [ht] with y hy
      have h1 := hδh y hy
      rw [Real.dist_eq] at h1
      have h2 := neg_abs_le (h x * (h y - h x))
      rw [abs_mul] at h2
      have h3 : |h x| * |h y - h x| ≤ |h x| * (|h x| / 2) :=
        mul_le_mul_of_nonneg_left h1.le (abs_nonneg _)
      have h4 : |h x| ^ 2 = h x ^ 2 := sq_abs _
      show h x ^ 2 / 2 ≤ h x * h y
      nlinarith
    haveI := hμ t
    have hmono := integral_mono_ae (integrable_const (h x ^ 2 / 2)) (hI t) hae
    rw [hzero t, integral_const, probReal_univ, one_smul] at hmono
    have : 0 < h x ^ 2 := by positivity
    linarith
  · set ψ : ℝ → ℝ := fun s => s * OMA.tent_188333 s with hψ
    have hψc : Continuous ψ := continuous_id.mul OMA.tent_cont_188333
    have hψs : HasCompactSupport ψ := by
      apply HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      intro s hs
      simp only [hψ, OMA.tent_zero_188333 s hs, mul_zero]
    have hψi : Integrable ψ := hψc.integrable_of_hasCompactSupport hψs
    have hodd : ∀ s, ψ (-s) = -ψ s := by
      intro s; simp [hψ, OMA.tent_188333, abs_neg]
    have hψ0 : ∫ s, ψ s = 0 := by
      have h1 : ∫ s, ψ (-s) = ∫ s, ψ s := integral_neg_eq_self (fun s => ψ s) volume
      simp only [hodd, integral_neg] at h1
      linarith
    refine ⟨fun z => OMA.tent_188333 z.1 * ψ z.2, ?_, ?_, ?_, ?_⟩
    · exact (OMA.tent_cont_188333.comp continuous_fst).mul (hψc.comp continuous_snd)
    · apply HasCompactSupport.intro ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
        (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))
      intro z hz
      rw [Set.mem_prod, not_and_or] at hz
      rcases hz with hz | hz
      · simp only [OMA.tent_zero_188333 _ hz, zero_mul]
      · simp only [hψ, OMA.tent_zero_188333 _ hz, mul_zero]
    · intro h0
      have := congrFun h0 (0, 1 / 2)
      simp [hψ, OMA.tent_188333] at this
      norm_num [abs_of_pos] at this
    · intro t
      refine ⟨hψi.const_mul (OMA.tent_188333 t), ?_⟩
      show ∫ s, OMA.tent_188333 t * ψ s = 0
      rw [integral_const_mul, hψ0, mul_zero]
