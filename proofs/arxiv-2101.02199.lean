import OMAStatements.S_arxiv_2101_02199
import Mathlib
open MeasureTheory ProbabilityTheory
theorem jens {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (h : α → ℝ) (hh : Integrable (fun a => h a ^ 2) μ) (hm : AEStronglyMeasurable h μ) :
    (∫ a, h a ∂μ) ^ 2 ≤ ∫ a, h a ^ 2 ∂μ := by
  have h2 : MemLp h 2 μ := (memLp_two_iff_integrable_sq hm).2 hh
  have := variance_nonneg h μ
  rw [variance_eq_sub h2] at this
  simpa using this

open MeasureTheory ProbabilityTheory

theorem step {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure B) [IsProbabilityMeasure ρ]
    (F : A × B → ℝ) (hF : Measurable F)
    (hint : Integrable (fun p => F p ^ 2) (μ.prod ρ)) :
    (∀ᵐ p ∂(μ.prod ρ), Integrable (fun a' => (F p - F (a', p.2)) ^ 2) μ) ∧
    Integrable (fun p => ∫ a', (F p - F (a', p.2)) ^ 2 ∂μ) (μ.prod ρ) ∧
    ∫ p, (F p - ∫ q, F q ∂(μ.prod ρ)) ^ 2 ∂(μ.prod ρ) =
      (1/2) * ∫ p, ∫ a', (F p - F (a', p.2)) ^ 2 ∂μ ∂(μ.prod ρ) +
      ∫ b, ((∫ a, F (a, b) ∂μ) - ∫ q, F q ∂(μ.prod ρ)) ^ 2 ∂ρ := by
  set g : B → ℝ := fun b => ∫ a, F (a, b) ∂μ with hg
  set s : B → ℝ := fun b => ∫ a, F (a, b) ^ 2 ∂μ with hs
  have hFm : AEStronglyMeasurable F (μ.prod ρ) := hF.aestronglyMeasurable
  have hF2 : MemLp F 2 (μ.prod ρ) := (memLp_two_iff_integrable_sq hFm).2 hint
  have hF1 : Integrable F (μ.prod ρ) := hF2.integrable (by norm_num)
  -- fiberwise integrability
  have hfib2 : ∀ᵐ b ∂ρ, Integrable (fun a => F (a, b) ^ 2) μ := hint.prod_left_ae
  have hfib1 : ∀ᵐ b ∂ρ, Integrable (fun a => F (a, b)) μ := hF1.prod_left_ae
  have hs_int : Integrable s ρ := hint.integral_prod_right
  have hg_int : Integrable g ρ := hF1.integral_prod_right
  have hgm : Measurable g := (StronglyMeasurable.integral_prod_right (f := fun b a => F (a, b)) (ν := μ) (hF.comp measurable_swap).stronglyMeasurable).measurable
  have hgsq : ∀ᵐ b ∂ρ, g b ^ 2 ≤ s b := by
    filter_upwards [hfib2, hfib1] with b h2 h1
    exact jens μ (fun a => F (a, b)) h2 (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hg2_int : Integrable (fun b => g b ^ 2) ρ := by
    refine Integrable.mono' hs_int (hgm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hgsq] with b hb
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hb
  have hFg_int : Integrable (fun p : A × B => F p * g p.2) (μ.prod ρ) := by
    have h1 : Integrable (fun p : A × B => g p.2 ^ 2) (μ.prod ρ) :=
      ((measurePreserving_snd (μ := μ) (ν := ρ)).integrable_comp hg2_int.1).2 hg2_int
    refine Integrable.mono' (hint.add h1) ?_ ?_
    · exact hFm.mul (hgm.comp measurable_snd).aestronglyMeasurable
    · filter_upwards with p
      rw [Real.norm_eq_abs, abs_mul]
      simp only [Pi.add_apply]
      nlinarith [sq_abs (F p), sq_abs (g p.2), sq_nonneg (|F p| - |g p.2|), abs_nonneg (F p), abs_nonneg (g p.2)]
  have hs_p : Integrable (fun p : A × B => s p.2) (μ.prod ρ) :=
    ((measurePreserving_snd (μ := μ) (ν := ρ)).integrable_comp hs_int.1).2 hs_int
  have hg2_p : Integrable (fun p : A × B => g p.2 ^ 2) (μ.prod ρ) :=
    ((measurePreserving_snd (μ := μ) (ν := ρ)).integrable_comp hg2_int.1).2 hg2_int
  have hm : ∫ q, F q ∂(μ.prod ρ) = ∫ b, g b ∂ρ := integral_prod_symm _ hF1
  have hF2m : ∫ q, F q ^ 2 ∂(μ.prod ρ) = ∫ b, s b ∂ρ := integral_prod_symm _ hint
  have hFg : ∫ p, F p * g p.2 ∂(μ.prod ρ) = ∫ b, g b ^ 2 ∂ρ := by
    rw [integral_prod_symm _ hFg_int]
    refine integral_congr_ae ?_
    filter_upwards with b
    rw [integral_mul_const]; ring
  have hsp : ∫ p, s p.2 ∂(μ.prod ρ) = ∫ b, s b ∂ρ := by
    rw [integral_prod_symm _ hs_p]; simp
  have hae : ∀ᵐ p ∂(μ.prod ρ), Integrable (fun a => F (a, p.2) ^ 2) μ ∧ Integrable (fun a => F (a, p.2)) μ :=
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ρ)).ae (hfib2.and hfib1)
  have hinner : (fun p : A × B => ∫ a', (F p - F (a', p.2)) ^ 2 ∂μ) =ᵐ[μ.prod ρ]
      fun p => F p ^ 2 - 2 * (F p * g p.2) + s p.2 := by
    filter_upwards [hae] with p hp
    have h2 : Integrable (fun a => F (a, p.2) ^ 2) μ := hp.1
    have h1 : Integrable (fun a => F (a, p.2)) μ := hp.2
    have : ∀ a', (F p - F (a', p.2)) ^ 2 = (F p ^ 2 + F (a', p.2) ^ 2) - (2 * F p) * F (a', p.2) := fun a' => by ring
    simp_rw [this]
    have hA : Integrable (fun a' => F p ^ 2 + F (a', p.2) ^ 2) μ := (integrable_const _).add h2
    have hB : Integrable (fun a' => 2 * F p * F (a', p.2)) μ := h1.const_mul _
    rw [integral_sub hA hB, integral_add (integrable_const _) h2, integral_const_mul]
    simp only [hs, hg]
    simp
    ring
  have hT1 : ∫ p, ∫ a', (F p - F (a', p.2)) ^ 2 ∂μ ∂(μ.prod ρ) =
      2 * (∫ b, s b ∂ρ - ∫ b, g b ^ 2 ∂ρ) := by
    rw [integral_congr_ae hinner, integral_add, integral_sub, integral_const_mul, hFg, hF2m, hsp]
    · ring
    · exact hint
    · exact hFg_int.const_mul 2
    · exact hint.sub (hFg_int.const_mul 2)
    · exact hs_p
  have hv1 : ∫ p, (F p - ∫ q, F q ∂(μ.prod ρ)) ^ 2 ∂(μ.prod ρ) = ∫ b, s b ∂ρ - (∫ b, g b ∂ρ) ^ 2 := by
    rw [← variance_eq_integral hFm.aemeasurable, variance_eq_sub hF2]
    simp only [Pi.pow_apply]
    rw [hF2m, hm]
  have hg2 : MemLp g 2 ρ := (memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).2 hg2_int
  have hv2 : ∫ b, (g b - ∫ q, F q ∂(μ.prod ρ)) ^ 2 ∂ρ = ∫ b, g b ^ 2 ∂ρ - (∫ b, g b ∂ρ) ^ 2 := by
    rw [hm, ← variance_eq_integral hgm.aemeasurable, variance_eq_sub hg2]
    simp only [Pi.pow_apply]
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hae] with p hp
    have h2 : Integrable (fun a => F (a, p.2) ^ 2) μ := hp.1
    have h1 : Integrable (fun a => F (a, p.2)) μ := hp.2
    have hA : Integrable (fun a' => F p ^ 2 + F (a', p.2) ^ 2) μ := (integrable_const _).add h2
    have hB : Integrable (fun a' => 2 * F p * F (a', p.2)) μ := h1.const_mul _
    refine (hA.sub hB).congr (Filter.Eventually.of_forall fun a' => ?_)
    simp only [Pi.sub_apply]; ring
  · exact ((hint.sub (hFg_int.const_mul 2)).add hs_p).congr hinner.symm
  · rw [hv1, hv2, hT1]
    ring

theorem lemJ {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (h1 h2 : A → ℝ) (m1 : Measurable h1) (m2 : Measurable h2) :
    ENNReal.ofReal ((∫ a, h1 a ∂μ - ∫ a, h2 a ∂μ) ^ 2) ≤
      ∫⁻ a, ENNReal.ofReal ((h1 a - h2 a) ^ 2) ∂μ := by
  by_cases hfin : ∫⁻ a, ENNReal.ofReal ((h1 a - h2 a) ^ 2) ∂μ = ⊤
  · rw [hfin]; exact le_top
  have hd : Integrable (fun a => (h1 a - h2 a) ^ 2) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (((m1.sub m2).pow_const 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun a => sq_nonneg _)).1 hfin
  have hd1 : Integrable (fun a => h1 a - h2 a) μ :=
    (((memLp_two_iff_integrable_sq (m1.sub m2).aestronglyMeasurable).2 hd)).integrable (by norm_num)
  have hjen := jens μ (fun a => h1 a - h2 a) hd (m1.sub m2).aestronglyMeasurable
  by_cases hi1 : Integrable h1 μ
  · have hi2 : Integrable h2 μ := by
      have := hi1.sub hd1
      refine this.congr (Filter.Eventually.of_forall fun a => ?_)
      simp
    have : (∫ a, (h1 a - h2 a) ∂μ) = ∫ a, h1 a ∂μ - ∫ a, h2 a ∂μ := integral_sub hi1 hi2
    rw [← this, ← ofReal_integral_eq_lintegral_ofReal hd (Filter.Eventually.of_forall fun a => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hjen
  · have hi2 : ¬ Integrable h2 μ := by
      intro hi2
      apply hi1
      have := hi2.add hd1
      refine this.congr (Filter.Eventually.of_forall fun a => ?_)
      simp
    rw [integral_undef hi1, integral_undef hi2]
    simp

theorem gfacts {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure B) [IsProbabilityMeasure ρ]
    (F : A × B → ℝ) (hF : Measurable F)
    (hint : Integrable (fun p => F p ^ 2) (μ.prod ρ)) :
    Measurable (fun b => ∫ a, F (a, b) ∂μ) ∧
    Integrable (fun b => (∫ a, F (a, b) ∂μ) ^ 2) ρ := by
  have hFm : AEStronglyMeasurable F (μ.prod ρ) := hF.aestronglyMeasurable
  have hF2 : MemLp F 2 (μ.prod ρ) := (memLp_two_iff_integrable_sq hFm).2 hint
  have hF1 : Integrable F (μ.prod ρ) := hF2.integrable (by norm_num)
  have hfib2 : ∀ᵐ b ∂ρ, Integrable (fun a => F (a, b) ^ 2) μ := hint.prod_left_ae
  have hfib1 : ∀ᵐ b ∂ρ, Integrable (fun a => F (a, b)) μ := hF1.prod_left_ae
  have hs_int : Integrable (fun b => ∫ a, F (a, b) ^ 2 ∂μ) ρ := hint.integral_prod_right
  have hgm : Measurable (fun b => ∫ a, F (a, b) ∂μ) :=
    (StronglyMeasurable.integral_prod_right (f := fun b a => F (a, b)) (ν := μ) (hF.comp measurable_swap).stronglyMeasurable).measurable
  refine ⟨hgm, ?_⟩
  refine Integrable.mono' hs_int (hgm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hfib2, hfib1] with b h2 h1
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact jens μ (fun a => F (a, b)) h2 (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable

theorem ce_apply {n : ℕ} (p : ℝ × (Fin n → ℝ)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm p = (Fin.cons p.1 p.2 : Fin (n+1) → ℝ) := by
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
  rfl

theorem int_tr {n : ℕ} (ν : Fin (n+1) → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (φ : (Fin (n+1) → ℝ) → ℝ) :
    ∫ a, φ a ∂(Measure.pi ν) =
      ∫ p, φ (Fin.cons p.1 p.2) ∂((ν 0).prod (Measure.pi fun j : Fin n => ν j.succ)) := by
  have he := measurePreserving_piFinSuccAbove ν 0
  have h2 := (he.symm).integral_comp' φ
  simp only [ce_apply] at h2
  rw [← h2]
  simp [Fin.succAbove_zero]

theorem lint_tr {n : ℕ} (ν : Fin (n+1) → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (φ : (Fin (n+1) → ℝ) → ENNReal) :
    ∫⁻ a, φ a ∂(Measure.pi ν) =
      ∫⁻ p, φ (Fin.cons p.1 p.2) ∂((ν 0).prod (Measure.pi fun j : Fin n => ν j.succ)) := by
  have he := measurePreserving_piFinSuccAbove ν 0
  have h2 := (he.symm).lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm.measurableEmbedding φ
  simp only [ce_apply] at h2
  rw [← h2]
  simp [Fin.succAbove_zero]

theorem mp_cons {n : ℕ} (ν : Fin (n+1) → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
      ((ν 0).prod (Measure.pi fun j : Fin n => ν j.succ)) (Measure.pi ν) := by
  have he := measurePreserving_piFinSuccAbove ν 0
  have := he.symm
  simpa [Fin.succAbove_zero] using this

noncomputable def RR {n : ℕ} (ν : Fin n → Measure ℝ) (x : Fin n) (f : (Fin n → ℝ) → ℝ) : ENNReal :=
  ∫⁻ a, ∫⁻ b, ENNReal.ofReal ((f a - f (Function.update a x b)) ^ 2) ∂(ν x) ∂(Measure.pi ν)

theorem core : ∀ (n : ℕ) (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (f : (Fin n → ℝ) → ℝ), Measurable f → Integrable (fun a => f a ^ 2) (Measure.pi ν) →
    ENNReal.ofReal (∫ a, (f a - ∫ b, f b ∂Measure.pi ν) ^ 2 ∂Measure.pi ν) ≤
      2⁻¹ * ∑ x, RR ν x f := by
  intro n
  induction n with
  | zero =>
    intro ν _ f hf hi
    have h : ∀ a : Fin 0 → ℝ, f a = f default := fun a => by rw [Subsingleton.elim a default]
    have hm : ∫ b, f b ∂Measure.pi ν = f default := by
      have : f = fun _ => f default := funext h
      rw [this]; simp
    have hz : ∀ a, f a - ∫ b, f b ∂Measure.pi ν = 0 := fun a => by rw [hm, h a]; simp
    simp [hz]
  | succ n ih =>
    intro ν _ f hf hi
    set μ0 := ν 0 with hμ0
    set ρ : Measure (Fin n → ℝ) := Measure.pi fun j : Fin n => ν j.succ with hρ
    set F : ℝ × (Fin n → ℝ) → ℝ := fun p => f (Fin.cons p.1 p.2) with hFdef
    have hcm : Measurable (fun p : ℝ × (Fin n → ℝ) => (Fin.cons p.1 p.2 : Fin (n+1) → ℝ)) := by
      have := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm.measurable
      have e : (fun p : ℝ × (Fin n → ℝ) => (Fin.cons p.1 p.2 : Fin (n+1) → ℝ)) =
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm := by
        funext p; exact (ce_apply p).symm
      rw [e]; exact this
    have hF : Measurable F := hf.comp hcm
    have hFint : Integrable (fun p => F p ^ 2) (μ0.prod ρ) := by
      have := ((mp_cons ν).integrable_comp_emb
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm.measurableEmbedding
        (g := fun a => f a ^ 2)).2 hi
      simp only [Function.comp_def, ce_apply] at this
      exact this
    have hFm : AEStronglyMeasurable F (μ0.prod ρ) := hF.aestronglyMeasurable
    have hF1 : Integrable F (μ0.prod ρ) :=
      ((memLp_two_iff_integrable_sq hFm).2 hFint).integrable (by norm_num)
    obtain ⟨hae, hφint, heq⟩ := step μ0 ρ F hF hFint
    obtain ⟨hgm, hg2⟩ := gfacts μ0 ρ F hF hFint
    have hm : ∫ b, f b ∂Measure.pi ν = ∫ q, F q ∂(μ0.prod ρ) := int_tr ν f
    have hL : ∫ a, (f a - ∫ b, f b ∂Measure.pi ν) ^ 2 ∂Measure.pi ν =
        ∫ p, (F p - ∫ q, F q ∂(μ0.prod ρ)) ^ 2 ∂(μ0.prod ρ) := by
      rw [hm]; exact int_tr ν (fun a => (f a - ∫ q, F q ∂(μ0.prod ρ)) ^ 2)
    have hIF : ∫ q, F q ∂(μ0.prod ρ) = ∫ b, (∫ a, F (a, b) ∂μ0) ∂ρ := integral_prod_symm _ hF1
    have hR0 : RR ν 0 f = ∫⁻ p, ∫⁻ a', ENNReal.ofReal ((F p - F (a', p.2)) ^ 2) ∂μ0 ∂(μ0.prod ρ) := by
      unfold RR
      rw [lint_tr ν (fun a => ∫⁻ b, ENNReal.ofReal ((f a - f (Function.update a 0 b)) ^ 2) ∂(ν 0))]
      refine lintegral_congr fun p => lintegral_congr fun b => ?_
      simp only [Fin.update_cons_zero, F]
    have hRs : ∀ y : Fin n, RR ν y.succ f = ∫⁻ p, ∫⁻ c, ENNReal.ofReal
        ((F p - F (p.1, Function.update p.2 y c)) ^ 2) ∂(ν y.succ) ∂(μ0.prod ρ) := by
      intro y
      unfold RR
      rw [lint_tr ν (fun a => ∫⁻ b, ENNReal.ofReal ((f a - f (Function.update a y.succ b)) ^ 2) ∂(ν y.succ))]
      refine lintegral_congr fun p => lintegral_congr fun b => ?_
      simp only [← Fin.cons_update, F]
    have hih := ih (fun j => ν j.succ) (fun b => ∫ a, F (a, b) ∂μ0) hgm hg2
    have hbound : ∀ y : Fin n, RR (fun j => ν j.succ) y (fun b => ∫ a, F (a, b) ∂μ0) ≤ RR ν y.succ f := by
      intro y
      rw [hRs y]
      unfold RR
      have hK : Measurable (fun t : (ℝ × (Fin n → ℝ)) × ℝ =>
          ENNReal.ofReal ((F t.1 - F (t.1.1, Function.update t.1.2 y t.2)) ^ 2)) := by
        refine ENNReal.measurable_ofReal.comp ?_
        refine ((hF.comp measurable_fst).sub (hF.comp ?_)).pow_const 2
        exact (measurable_fst.comp measurable_fst).prodMk
          (measurable_update'.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      have hkey : ∫⁻ p, ∫⁻ c, ENNReal.ofReal ((F p - F (p.1, Function.update p.2 y c)) ^ 2) ∂(ν y.succ) ∂(μ0.prod ρ)
          = ∫⁻ a', ∫⁻ c, ∫⁻ a, ENNReal.ofReal ((F (a, a') - F (a, Function.update a' y c)) ^ 2) ∂μ0 ∂(ν y.succ) ∂ρ := by
        rw [lintegral_prod_symm _ (hK.lintegral_prod_right'.aemeasurable)]
        refine lintegral_congr fun a' => ?_
        exact lintegral_lintegral_swap
          ((hK.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable)
      rw [hkey]
      refine lintegral_mono fun a' => lintegral_mono fun c => ?_
      exact lemJ μ0 (fun a => F (a, a')) (fun a => F (a, Function.update a' y c))
        (hF.comp (measurable_id.prodMk measurable_const))
        (hF.comp (measurable_id.prodMk measurable_const))
    have h12 : ENNReal.ofReal (1/2) = 2⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
    rw [hL, heq, hIF]
    have hφ0 : 0 ≤ ∫ p, ∫ a', (F p - F (a', p.2)) ^ 2 ∂μ0 ∂(μ0.prod ρ) :=
      integral_nonneg fun p => integral_nonneg fun a' => sq_nonneg _
    have hV0 : 0 ≤ ∫ b, ((∫ a, F (a, b) ∂μ0) - ∫ b, (∫ a, F (a, b) ∂μ0) ∂ρ) ^ 2 ∂ρ :=
      integral_nonneg fun _ => sq_nonneg _
    rw [ENNReal.ofReal_add (by positivity) hV0, ENNReal.ofReal_mul (by norm_num), h12]
    have hT : ENNReal.ofReal (∫ p, ∫ a', (F p - F (a', p.2)) ^ 2 ∂μ0 ∂(μ0.prod ρ)) = RR ν 0 f := by
      rw [hR0, ofReal_integral_eq_lintegral_ofReal hφint
        (Filter.Eventually.of_forall fun p => integral_nonneg fun _ => sq_nonneg _)]
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with p hp
      exact ofReal_integral_eq_lintegral_ofReal hp (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    rw [hT, Fin.sum_univ_succ, mul_add]
    refine add_le_add le_rfl (hih.trans ?_)
    exact mul_le_mul_right (Finset.sum_le_sum fun y _ => hbound y) _

theorem law_pi {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (Z : Fin n ⊕ Fin n → Ω → ℝ) (hZm : ∀ k, Measurable (Z k)) (hind : iIndepFun Z P)
    (g : Fin n → Fin n ⊕ Fin n) (hg : Function.Injective g) :
    P.map (fun ω k => Z (g k) ω) = Measure.pi (fun k => P.map (Z (g k))) := by
  have h := hind.precomp hg
  exact (iIndepFun_iff_map_fun_eq_pi_map (fun k => (hZm (g k)).aemeasurable)).1 h

theorem indep_vec {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (Z : Fin n ⊕ Fin n → Ω → ℝ) (hZm : ∀ k, Measurable (Z k)) (hind : iIndepFun Z P) (x : Fin n) :
    IndepFun (fun ω k => Z (Sum.inl k) ω) (Z (Sum.inr x)) P := by
  have h := hind.indepFun_finset (Finset.univ.image (Sum.inl : Fin n → Fin n ⊕ Fin n)) {Sum.inr x}
    (by simp) hZm
  have hφ : Measurable (fun (t : (Finset.univ.image (Sum.inl : Fin n → Fin n ⊕ Fin n)) → ℝ) (i : Fin n) =>
      t ⟨Sum.inl i, by simp⟩) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply _
  have hψ : Measurable (fun (t : ({Sum.inr x} : Finset (Fin n ⊕ Fin n)) → ℝ) => t ⟨Sum.inr x, by simp⟩) :=
    measurable_pi_apply _
  exact h.comp hφ hψ

theorem omega_fin {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (η η' : Ω → Fin n → ℝ) (f : (Fin n → ℝ) → ℝ)
    (hη : Measurable η) (hη' : Measurable η') (hf : Measurable f)
    (hind : iIndepFun (fun k : Fin n ⊕ Fin n => Sum.elim (fun x ω => η ω x) (fun x ω => η' ω x) k) P)
    (hid : ∀ x, IdentDistrib (fun ω => η ω x) (fun ω => η' ω x) P P)
    (hL2 : MemLp (fun ω => f (η ω)) 2 P) :
    variance (fun ω => f (η ω)) P ≤
      (1 / 2) * ∑ x, ∫ ω, (f (η ω) - f (Function.update (η ω) x (η' ω x))) ^ 2 ∂P := by
  set Z : Fin n ⊕ Fin n → Ω → ℝ := fun k => Sum.elim (fun x ω => η ω x) (fun x ω => η' ω x) k with hZ
  have hZm : ∀ k, Measurable (Z k) := by
    intro k; cases k with
    | inl i => exact (measurable_pi_apply i).comp hη
    | inr i => exact (measurable_pi_apply i).comp hη'
  set ν : Fin n → Measure ℝ := fun k => P.map (fun ω => η ω k) with hν
  have hνp : ∀ k, IsProbabilityMeasure (ν k) := fun k =>
    Measure.isProbabilityMeasure_map ((measurable_pi_apply k).comp hη).aemeasurable
  haveI := hνp
  have H1 : P.map η = Measure.pi ν := by
    have := law_pi P Z hZm hind Sum.inl Sum.inl_injective
    simpa [Z, ν] using this
  have Hupd : ∀ x, P.map (fun ω => Function.update (η ω) x (η' ω x)) = Measure.pi ν := by
    intro x
    have hg : Function.Injective (fun k : Fin n => if k = x then (Sum.inr x : Fin n ⊕ Fin n) else Sum.inl k) := by
      intro a b hab
      by_cases ha : a = x <;> by_cases hb : b = x <;> simp [ha, hb] at hab <;> simp_all
    have := law_pi P Z hZm hind _ hg
    have e1 : (fun ω k => Z ((fun k : Fin n => if k = x then (Sum.inr x : Fin n ⊕ Fin n) else Sum.inl k) k) ω)
        = fun ω => Function.update (η ω) x (η' ω x) := by
      funext ω k
      by_cases hk : k = x
      · subst hk; simp [Z]
      · simp [Z, hk]
    rw [e1] at this
    rw [this]
    congr 1
    funext k
    by_cases hk : k = x
    · subst hk; simp only [if_true, Z, ν, Sum.elim_inr]; exact (hid k).map_eq.symm
    · simp [hk, Z, ν]
  have Hq : ∀ x, P.map (fun ω => (η ω, η' ω x)) = (Measure.pi ν).prod (ν x) := by
    intro x
    have := (indepFun_iff_map_prod_eq_prod_map_map hη.aemeasurable
      ((measurable_pi_apply x).comp hη').aemeasurable).1 (indep_vec P Z hZm hind x)
    rw [H1] at this
    rw [show ν x = P.map (fun ω => η' ω x) from (hid x).map_eq]
    exact this
  have hfη : Measurable (fun ω => f (η ω)) := hf.comp hη
  have hi2 : Integrable (fun ω => f (η ω) ^ 2) P :=
    (memLp_two_iff_integrable_sq hfη.aestronglyMeasurable).1 hL2
  have hi : Integrable (fun a => f a ^ 2) (Measure.pi ν) := by
    rw [← H1]
    exact (integrable_map_measure (hf.pow_const 2).aestronglyMeasurable hη.aemeasurable).2 hi2
  have hm : ∫ ω, f (η ω) ∂P = ∫ a, f a ∂(Measure.pi ν) := by
    rw [← H1]; exact (integral_map hη.aemeasurable hf.aestronglyMeasurable).symm
  have hV : variance (fun ω => f (η ω)) P = ∫ a, (f a - ∫ b, f b ∂Measure.pi ν) ^ 2 ∂Measure.pi ν := by
    rw [variance_eq_integral hfη.aemeasurable, hm, ← H1]
    exact (integral_map hη.aemeasurable (((hf.sub_const _).pow_const 2).aestronglyMeasurable)).symm
  have hcore := core n ν f hf hi
  rw [← hV] at hcore
  have hRR : ∀ x, RR ν x f = ENNReal.ofReal (∫ ω, (f (η ω) - f (Function.update (η ω) x (η' ω x))) ^ 2 ∂P) := by
    intro x
    have hvm : Measurable (fun ω => f (Function.update (η ω) x (η' ω x))) :=
      hf.comp (measurable_update'.comp (hη.prodMk ((measurable_pi_apply x).comp hη')))
    have hv2 : Integrable (fun ω => f (Function.update (η ω) x (η' ω x)) ^ 2) P := by
      have h := (integrable_map_measure (μ := P) (f := fun ω => Function.update (η ω) x (η' ω x))
        (g := fun a => f a ^ 2) (hf.pow_const 2).aestronglyMeasurable
        (measurable_update'.comp (hη.prodMk ((measurable_pi_apply x).comp hη'))).aemeasurable).1
      rw [Hupd x] at h
      exact h hi
    have hvL : MemLp (fun ω => f (Function.update (η ω) x (η' ω x))) 2 P :=
      (memLp_two_iff_integrable_sq hvm.aestronglyMeasurable).2 hv2
    have hD : Integrable (fun ω => (f (η ω) - f (Function.update (η ω) x (η' ω x))) ^ 2) P := by
      have := (hL2.sub hvL).integrable_sq
      exact this
    rw [ofReal_integral_eq_lintegral_ofReal hD (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    have hmeas : Measurable (fun q : (Fin n → ℝ) × ℝ =>
        ENNReal.ofReal ((f q.1 - f (Function.update q.1 x q.2)) ^ 2)) :=
      ENNReal.measurable_ofReal.comp
        (((hf.comp measurable_fst).sub (hf.comp measurable_update')).pow_const 2)
    have hq : Measurable (fun ω => (η ω, η' ω x)) := hη.prodMk ((measurable_pi_apply x).comp hη')
    unfold RR
    rw [← lintegral_prod _ hmeas.aemeasurable, ← Hq x, lintegral_map hmeas hq]
  have hsum : 2⁻¹ * ∑ x, RR ν x f = ENNReal.ofReal ((1 / 2) * ∑ x, ∫ ω, (f (η ω) - f (Function.update (η ω) x (η' ω x))) ^ 2 ∂P) := by
    simp_rw [hRR]
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_sum_of_nonneg
      (fun x _ => integral_nonneg fun _ => sq_nonneg _), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp
  rw [hsum] at hcore
  exact (ENNReal.ofReal_le_ofReal_iff (by
    apply mul_nonneg (by norm_num)
    exact Finset.sum_nonneg fun x _ => integral_nonneg fun _ => sq_nonneg _)).1 hcore

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_02199.main := by
  intro Ω ι _ _ _ P _ η η' f hη hη' hf hind hid hL2
  set n := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  have key := omega_fin P (fun ω j => η ω (e.symm j)) (fun ω j => η' ω (e.symm j))
    (fun a => f (fun i => a (e i)))
    (measurable_pi_lambda _ fun j => (measurable_pi_apply _).comp hη)
    (measurable_pi_lambda _ fun j => (measurable_pi_apply _).comp hη')
    (hf.comp (measurable_pi_lambda _ fun i => measurable_pi_apply _))
    (by
      have h := hind.precomp (g := Sum.map e.symm e.symm) (Function.Injective.sumMap e.symm.injective e.symm.injective)
      convert h using 1
      funext k ω
      cases k <;> simp)
    (fun x => hid (e.symm x))
    (by
      convert hL2 using 2
      simp)
  have e1 : (fun ω => f (fun i => (fun j => η ω (e.symm j)) (e i))) = fun ω => f (η ω) := by
    funext ω; simp
  simp only [e1] at key
  refine key.trans (le_of_eq ?_)
  congr 1
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only
  have : (fun i => (Function.update (fun j => η ω (e.symm j)) (e x) (η' ω (e.symm (e x)))) (e i))
      = Function.update (η ω) x (η' ω x) := by
    funext i
    by_cases h : i = x
    · subst h; simp
    · simp [Function.update_apply, h, e.injective.eq_iff]
  rw [this]
  simp
