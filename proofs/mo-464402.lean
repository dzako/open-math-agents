import OMAStatements.S_mo_464402

open OMA.S_mo_464402 MeasureTheory Set Filter Metric
open scoped ContDiff ENNReal Topology Convolution

namespace OMA.P_mo_464402

lemma space_eq_sum_coord {n : ℕ} (v : Space n) :
    v = ∑ i : Fin n, v i • coord n i := by
  ext j
  simp [coord, Finset.sum_apply, Pi.single_apply]

lemma along_eq_sum_fderiv_coord {n : ℕ} (V : Space n → Space n) (f : Space n → ℝ) (x : Space n) :
    along V f x = ∑ i : Fin n, V x i * fderiv ℝ f x (coord n i) := by
  unfold along
  conv_lhs => rw [space_eq_sum_coord (V x)]
  simp [map_sum, map_smul, smul_eq_mul]

lemma contDiff_fderiv_coord {n : ℕ} {f : Space n → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin n) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ f x (coord n i)) := by
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

lemma contDiff_negativeAdjoint {n : ℕ} {V : Space n → Space n} {g : Space n → ℝ}
    (hV : ContDiff ℝ ∞ V) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (negativeAdjoint V g) := by
  unfold negativeAdjoint
  refine ContDiff.sum fun i _ => ?_
  have hVi : ContDiff ℝ ∞ (fun y => V y i) := (contDiff_apply ℝ ℝ i).comp hV
  exact contDiff_fderiv_coord (hg.mul hVi) i

lemma hasCompactSupport_fderiv_coord {n : ℕ} {f : Space n → ℝ}
    (hf : HasCompactSupport f) (i : Fin n) :
    HasCompactSupport (fun x => fderiv ℝ f x (coord n i)) := by
  have h1 : HasCompactSupport (fderiv ℝ f) := hf.fderiv ℝ
  exact h1.comp_left (g := fun L : Space n →L[ℝ] ℝ => L (coord n i))
    (ContinuousLinearMap.zero_apply (coord n i))

lemma hasCompactSupport_negativeAdjoint {n : ℕ} {V : Space n → Space n} {g : Space n → ℝ}
    (hg : HasCompactSupport g) :
    HasCompactSupport (negativeAdjoint V g) := by
  have hsum : HasCompactSupport
      (∑ i : Fin n, fun x => fderiv ℝ (fun y => g y * V y i) x (coord n i)) :=
    HasCompactSupport.finset_sum fun i _ => hasCompactSupport_fderiv_coord (hg.mul_right) i
  have hEq : (∑ i : Fin n, fun x => fderiv ℝ (fun y => g y * V y i) x (coord n i)) =
      negativeAdjoint V g := by
    ext x
    simp [negativeAdjoint, Finset.sum_apply]
  rwa [hEq] at hsum

lemma contDiff_along {n : ℕ} {V : Space n → Space n} {f : Space n → ℝ}
    (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (along V f) := by
  unfold along
  exact (hf.fderiv_right (by simp)).clm_apply hV

lemma tsupport_along_subset {n : ℕ} (V : Space n → Space n) (f : Space n → ℝ) :
    tsupport (along V f) ⊆ tsupport f := by
  refine (closure_mono ?_).trans (tsupport_fderiv_subset ℝ (f := f))
  intro x hx
  simp only [Function.mem_support, ne_eq] at hx ⊢
  intro h0
  exact hx (by simp [along, h0])

lemma hasCompactSupport_along {n : ℕ} {V : Space n → Space n} {f : Space n → ℝ}
    (hf : HasCompactSupport f) :
    HasCompactSupport (along V f) :=
  HasCompactSupport.of_support_subset_isCompact hf.isCompact
    ((subset_tsupport _).trans (tsupport_along_subset V f))

lemma piFinSuccAbove_symm_eq_add {n : ℕ} (i : Fin (n + 1)) (t : ℝ) (y : Space n) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm (t, y) =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm (0, y) +
        t • coord (n + 1) i := by
  ext j
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, coord, Pi.single_apply]
  by_cases hji : j = i
  · subst hji
    simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    simp [Fin.succAbove_ne]

lemma hasDerivAt_comp_piFinSuccAbove {n : ℕ} {h : Space (n + 1) → ℝ}
    (hh : ContDiff ℝ ∞ h) (i : Fin (n + 1)) (y : Space n) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ => h ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm (s, y)))
      (fderiv ℝ h ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm (t, y))
        (coord (n + 1) i))
      t := by
  have hline : HasDerivAt
      (fun s : ℝ => (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm (s, y))
      (coord (n + 1) i) t := by
    have hEq : (fun s : ℝ =>
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm (s, y)) =
        (fun s : ℝ =>
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm (0, y) +
            s • coord (n + 1) i) := by
      funext s
      exact piFinSuccAbove_symm_eq_add i s y
    rw [hEq]
    simpa using ((hasDerivAt_id t).smul_const (coord (n + 1) i)).const_add
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm (0, y))
  have hdiff : HasFDerivAt h
      (fderiv ℝ h ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm (t, y)))
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm (t, y)) :=
    (hh.differentiable (by simp)).differentiableAt.hasFDerivAt
  exact hdiff.comp_hasDerivAt t hline

lemma hasCompactSupport_slice_piFinSuccAbove {n : ℕ} {h : Space (n + 1) → ℝ}
    (hh : HasCompactSupport h) (i : Fin (n + 1)) (y : Space n) :
    HasCompactSupport (fun t : ℝ =>
      h ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm (t, y))) := by
  obtain ⟨R, hR⟩ := hh.isBounded.subset_closedBall (0 : Space (n + 1))
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R) ?_
  intro t ht
  simp only [Function.mem_support, ne_eq] at ht
  have hmem : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm (t, y) ∈
      closedBall (0 : Space (n + 1)) R :=
    hR (subset_tsupport h ht)
  simp only [mem_closedBall, dist_zero_right] at hmem ⊢
  have hle : ‖t‖ ≤ ‖(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm (t, y)‖ := by
    have := norm_le_pi_norm
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm (t, y)) i
    simpa [MeasurableEquiv.piFinSuccAbove_symm_apply] using this
  exact hle.trans hmem

lemma integral_fderiv_coord_eq_zero {n : ℕ} {h : Space (n + 1) → ℝ}
    (hh : ContDiff ℝ ∞ h) (hsupp : HasCompactSupport h) (i : Fin (n + 1)) :
    ∫ x : Space (n + 1), fderiv ℝ h x (coord (n + 1) i) = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  rw [← hmp.integral_comp']
  have hcont : Continuous (fun x : Space (n + 1) => fderiv ℝ h x (coord (n + 1) i)) :=
    (contDiff_fderiv_coord hh i).continuous
  have hint : Integrable (fun x : Space (n + 1) => fderiv ℝ h x (coord (n + 1) i)) volume :=
    hcont.integrable_of_hasCompactSupport (hasCompactSupport_fderiv_coord hsupp i)
  have hint_prod : Integrable (fun p : ℝ × Space n => fderiv ℝ h (e.symm p) (coord (n + 1) i))
      (volume.prod volume) :=
    (hmp.integrable_comp_emb e.symm.measurableEmbedding).2 hint
  rw [integral_prod_symm _ hint_prod]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  have hcont_line : Continuous (fun t : ℝ => e.symm (t, y)) := by
    have hEq : (fun t : ℝ => e.symm (t, y)) =
        (fun t : ℝ => e.symm (0, y) + t • coord (n + 1) i) := by
      funext t
      exact piFinSuccAbove_symm_eq_add i t y
    rw [hEq]
    fun_prop
  have hf_int : Integrable (fun t : ℝ => h (e.symm (t, y))) volume :=
    (hh.continuous.comp hcont_line).integrable_of_hasCompactSupport
      (hasCompactSupport_slice_piFinSuccAbove hsupp i y)
  have hf'_int : Integrable (fun t : ℝ => fderiv ℝ h (e.symm (t, y)) (coord (n + 1) i)) volume :=
    (hcont.comp hcont_line).integrable_of_hasCompactSupport
      (hasCompactSupport_slice_piFinSuccAbove (hasCompactSupport_fderiv_coord hsupp i) i y)
  exact integral_eq_zero_of_hasDerivAt_of_integrable
    (hasDerivAt_comp_piFinSuccAbove hh i y) hf'_int hf_int

lemma integral_along_mul_eq_neg_integral_mul_negativeAdjoint {n : ℕ}
    {V : Space (n + 1) → Space (n + 1)} {f g : Space (n + 1) → ℝ}
    (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfs : HasCompactSupport f) (hgs : HasCompactSupport g) :
    ∫ x, along V f x * g x = -(∫ x, f x * negativeAdjoint V g x) := by
  have hpt : ∀ x, along V f x * g x + f x * negativeAdjoint V g x =
      ∑ i : Fin (n + 1), fderiv ℝ (fun y => f y * (g y * V y i)) x (coord (n + 1) i) := by
    intro x
    rw [along_eq_sum_fderiv_coord, Finset.sum_mul]
    unfold negativeAdjoint
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hf' : DifferentiableAt ℝ f x := (hf.differentiable (by simp)).differentiableAt
    have hgV : DifferentiableAt ℝ (fun y => g y * V y i) x :=
      ((hg.differentiable (by simp)).differentiableAt).mul
        ((((contDiff_apply ℝ ℝ i).comp hV).differentiable (by simp)).differentiableAt)
    rw [fderiv_fun_mul hf' hgV]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hsum_zero : ∫ x, (along V f x * g x + f x * negativeAdjoint V g x) = 0 := by
    simp_rw [hpt]
    rw [integral_finset_sum]
    · refine Finset.sum_eq_zero fun i _ => ?_
      have hVi : ContDiff ℝ ∞ (fun y => V y i) := (contDiff_apply ℝ ℝ i).comp hV
      exact integral_fderiv_coord_eq_zero (hf.mul (hg.mul hVi)) (hfs.mul_right) i
    · intro i _
      have hVi : ContDiff ℝ ∞ (fun y => V y i) := (contDiff_apply ℝ ℝ i).comp hV
      exact (contDiff_fderiv_coord (hf.mul (hg.mul hVi)) i).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_fderiv_coord (hfs.mul_right) i)
  have hint1 : Integrable (fun x => along V f x * g x) volume :=
    ((contDiff_along hV hf).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      (hgs.mul_left)
  have hint2 : Integrable (fun x => f x * negativeAdjoint V g x) volume :=
    (hf.continuous.mul (contDiff_negativeAdjoint hV hg).continuous).integrable_of_hasCompactSupport
      (hfs.mul_right)
  rw [integral_add hint1 hint2] at hsum_zero
  linarith

lemma eq_zero_of_integral_mul_eq_zero {n : ℕ} {h : Space n → ℝ}
    (hh : Continuous h)
    (h0 : ∀ f : Space n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∫ x, f x * h x = 0) :
    ∀ x, h x = 0 := by
  intro x₀
  by_contra hne
  wlog hpos : 0 < h x₀ generalizing h
  · have hneg : 0 < (-h) x₀ := by
      simp only [Pi.neg_apply]
      exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hne)
    have h0' : ∀ f : Space n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∫ x, f x * (-h) x = 0 := by
      intro f hf hfs
      simpa [mul_neg, integral_neg] using h0 f hf hfs
    have := this hh.neg h0' (by simp [hne]) hneg
    simp at this
  have hmem : {x | 0 < h x} ∈ 𝓝 x₀ := (isOpen_lt continuous_const hh).mem_nhds hpos
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hmem
  let b : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hb_cd : ContDiff ℝ ∞ (b : Space n → ℝ) := b.contDiff
  have hb_cs : HasCompactSupport (b : Space n → ℝ) := b.hasCompactSupport
  have hnonneg : ∀ x, 0 ≤ b x * h x := by
    intro x
    by_cases hx : x ∈ ball x₀ r
    · exact mul_nonneg b.nonneg (le_of_lt (hball hx))
    · have hb0 : b x = 0 := b.zero_of_le_dist (by simpa [mem_ball, not_lt] using hx)
      simp [hb0]
  have hpos_at : b x₀ * h x₀ ≠ 0 := by
    rw [b.one_of_mem_closedBall (mem_closedBall_self (le_of_lt (half_pos hr)))]
    simpa using ne_of_gt hpos
  have hint : Integrable (fun x => b x * h x) volume :=
    (hb_cd.continuous.mul hh).integrable_of_hasCompactSupport (hb_cs.mul_right)
  have hpos_int : 0 < ∫ x, b x * h x :=
    integral_pos_of_integrable_nonneg_nonzero (hb_cd.continuous.mul hh) hint hnonneg hpos_at
  linarith [h0 b hb_cd hb_cs]

lemma negativeAdjoint_lieBracket {n : ℕ}
    {U V : Space (n + 1) → Space (n + 1)} {g : Space (n + 1) → ℝ}
    (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V)
    (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g) :
    negativeAdjoint (VectorField.lieBracket ℝ U V) g =
      fun x => negativeAdjoint U (negativeAdjoint V g) x -
        negativeAdjoint V (negativeAdjoint U g) x := by
  have hUV : ContDiff ℝ ∞ (VectorField.lieBracket ℝ U V) :=
    hU.lieBracket_vectorField hV (by simp)
  have hcont : Continuous (fun x =>
      negativeAdjoint (VectorField.lieBracket ℝ U V) g x -
        (negativeAdjoint U (negativeAdjoint V g) x -
          negativeAdjoint V (negativeAdjoint U g) x)) :=
    (contDiff_negativeAdjoint hUV hg).continuous.sub
      ((contDiff_negativeAdjoint hU (contDiff_negativeAdjoint hV hg)).continuous.sub
        (contDiff_negativeAdjoint hV (contDiff_negativeAdjoint hU hg)).continuous)
  have hzero := eq_zero_of_integral_mul_eq_zero hcont fun f hf hfs => by
    have hcomm : ∀ x, along (VectorField.lieBracket ℝ U V) f x =
        along U (along V f) x - along V (along U f) x := by
      intro x
      exact VectorField.fderiv_apply_lieBracket hf.contDiffAt
        (by simp [minSmoothness]; exact WithTop.coe_le_coe.mpr le_top)
        (hV.differentiable (by simp)).differentiableAt
        (hU.differentiable (by simp)).differentiableAt
    have h1 : ∫ x, f x * negativeAdjoint (VectorField.lieBracket ℝ U V) g x =
        -(∫ x, along (VectorField.lieBracket ℝ U V) f x * g x) := by
      linarith [integral_along_mul_eq_neg_integral_mul_negativeAdjoint hUV hf hg hfs hgs]
    have h2 : ∫ x, along (VectorField.lieBracket ℝ U V) f x * g x =
        (∫ x, along U (along V f) x * g x) - (∫ x, along V (along U f) x * g x) := by
      simp_rw [hcomm, sub_mul]
      exact integral_sub
        (((contDiff_along hU (contDiff_along hV hf)).continuous.mul hg.continuous).integrable_of_hasCompactSupport
          (hgs.mul_left))
        (((contDiff_along hV (contDiff_along hU hf)).continuous.mul hg.continuous).integrable_of_hasCompactSupport
          (hgs.mul_left))
    have h3 : ∫ x, along U (along V f) x * g x =
        ∫ x, f x * negativeAdjoint V (negativeAdjoint U g) x := by
      rw [integral_along_mul_eq_neg_integral_mul_negativeAdjoint hU (contDiff_along hV hf) hg
        (hasCompactSupport_along hfs) hgs]
      rw [integral_along_mul_eq_neg_integral_mul_negativeAdjoint hV hf
        (contDiff_negativeAdjoint hU hg) hfs (hasCompactSupport_negativeAdjoint hgs)]
      ring
    have h4 : ∫ x, along V (along U f) x * g x =
        ∫ x, f x * negativeAdjoint U (negativeAdjoint V g) x := by
      rw [integral_along_mul_eq_neg_integral_mul_negativeAdjoint hV (contDiff_along hU hf) hg
        (hasCompactSupport_along hfs) hgs]
      rw [integral_along_mul_eq_neg_integral_mul_negativeAdjoint hU hf
        (contDiff_negativeAdjoint hV hg) hfs (hasCompactSupport_negativeAdjoint hgs)]
      ring
    have hintA : Integrable (fun x => f x * negativeAdjoint (VectorField.lieBracket ℝ U V) g x) volume :=
      (hf.continuous.mul (contDiff_negativeAdjoint hUV hg).continuous).integrable_of_hasCompactSupport
        (hfs.mul_right)
    have hintB : Integrable (fun x => f x * negativeAdjoint U (negativeAdjoint V g) x) volume :=
      (hf.continuous.mul (contDiff_negativeAdjoint hU (contDiff_negativeAdjoint hV hg)).continuous).integrable_of_hasCompactSupport
        (hfs.mul_right)
    have hintC : Integrable (fun x => f x * negativeAdjoint V (negativeAdjoint U g) x) volume :=
      (hf.continuous.mul (contDiff_negativeAdjoint hV (contDiff_negativeAdjoint hU hg)).continuous).integrable_of_hasCompactSupport
        (hfs.mul_right)
    have hEq : (fun x => f x * (negativeAdjoint (VectorField.lieBracket ℝ U V) g x -
        (negativeAdjoint U (negativeAdjoint V g) x -
          negativeAdjoint V (negativeAdjoint U g) x))) =
        (fun x => f x * negativeAdjoint (VectorField.lieBracket ℝ U V) g x -
          (f x * negativeAdjoint U (negativeAdjoint V g) x -
            f x * negativeAdjoint V (negativeAdjoint U g) x)) := by
      ext x; ring
    have hintBC : Integrable (fun x =>
        f x * negativeAdjoint U (negativeAdjoint V g) x -
          f x * negativeAdjoint V (negativeAdjoint U g) x) volume := hintB.sub hintC
    rw [hEq, integral_sub hintA hintBC, integral_sub hintB hintC]
    linarith
  ext x
  exact sub_eq_zero.mp (hzero x)

lemma contDiff_bracketWord_eval {n m : ℕ} {X : Fin m → Space n → Space n}
    (hX : ∀ j, ContDiff ℝ ∞ (X j)) :
    ∀ A : BracketWord m, ContDiff ℝ ∞ (A.eval X)
  | .field j => hX j
  | .bracket A B =>
      (contDiff_bracketWord_eval hX A).lieBracket_vectorField
        (contDiff_bracketWord_eval hX B) (by simp)

lemma contDiff_finset_prod {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Space n → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma contDiff_matrix_det {n : ℕ} {M : Space n → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, ContDiff ℝ ∞ (fun x => M x i j)) :
    ContDiff ℝ ∞ (fun x => (M x).det) := by
  have hEq : (fun x => (M x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, M x (σ i) i := by
    ext x
    simp [Matrix.det_apply', zsmul_eq_mul]
  rw [hEq]
  refine ContDiff.sum fun σ _ => contDiff_const.mul
    (contDiff_finset_prod Finset.univ (fun i x => M x (σ i) i) fun i _ => hM (σ i) i)

lemma contDiff_matrix_adjugate {n : ℕ} {M : Space n → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, ContDiff ℝ ∞ (fun x => M x i j)) (k i : Fin n) :
    ContDiff ℝ ∞ (fun x => (M x).adjugate k i) := by
  have hEq : (fun x => (M x).adjugate k i) =
      fun x => ((M x).updateRow i (Pi.single k 1)).det := by
    ext x
    exact Matrix.adjugate_apply (M x) k i
  rw [hEq]
  refine contDiff_matrix_det fun r c => ?_
  by_cases hri : r = i
  · subst hri
    simp only [Matrix.updateRow_self]
    exact contDiff_const
  · simp only [Matrix.updateRow_ne hri]
    exact hM r c

lemma exists_basis_bracketWords {n m : ℕ} {X : Fin m → Space n → Space n}
    (hspan : ∀ x, Submodule.span ℝ (Set.range (fun A : BracketWord m => A.eval X x)) = ⊤)
    (x₀ : Space n) :
    ∃ A : Fin n → BracketWord m,
      (Matrix.of (fun i j : Fin n => (A j).eval X x₀ i)).det ≠ 0 := by
  let S : Set (Space n) := Set.range (fun A : BracketWord m => A.eval X x₀)
  obtain ⟨I, hI_sub, hI_span, hI_indep⟩ := exists_linearIndependent ℝ S
  have hI_top : Submodule.span ℝ I = ⊤ := hI_span.trans (hspan x₀)
  let b : Module.Basis I ℝ (Space n) := Module.Basis.mk hI_indep (by rw [Subtype.range_coe, hI_top])
  have hcard : Nat.card I = n := by
    have h1 := Module.finrank_eq_nat_card_basis b
    have h2 : Module.finrank ℝ (Space n) = n := Module.finrank_fin_fun ℝ
    omega
  have hfin : Finite I := by
    exact Module.Finite.finite_basis b
  have e : Fin n ≃ I := by
    have := Fintype.ofFinite I
    have hcard' : Fintype.card I = n := by
      rw [← Nat.card_eq_fintype_card, hcard]
    exact (Fintype.equivFinOfCardEq hcard').symm
  have hchoose : ∀ j : Fin n, ∃ A : BracketWord m, A.eval X x₀ = (e j : Space n) := fun j =>
    hI_sub (e j).2
  choose A hA using hchoose
  refine ⟨A, ?_⟩
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => (A j).eval X x₀ i)
  have hlin : LinearIndependent ℝ (fun j : Fin n => (A j).eval X x₀) := by
    have hEq : (fun j : Fin n => (A j).eval X x₀) = (fun j : Fin n => (e j : Space n)) := by
      funext j
      exact hA j
    rw [hEq]
    exact hI_indep.comp e e.injective
  intro hdet
  have hker : ¬ Function.Injective M.mulVec := by
    intro hinj
    have hbij : Function.Bijective M.mulVecLin :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let eL := LinearEquiv.ofBijective M.mulVecLin hbij
    let hinv := (Matrix.toLin' (n := Fin n) (R := ℝ)).symm eL.symm.toLinearMap
    have hmul : M * hinv = 1 := by
      apply Matrix.toLin'.injective
      refine LinearMap.ext fun v => ?_
      rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_one, LinearMap.id_apply]
      change M.mulVec ((Matrix.toLin' hinv) v) = v
      rw [show Matrix.toLin' hinv = eL.symm.toLinearMap from Matrix.toLin'.apply_symm_apply _]
      exact eL.apply_symm_apply v
    have hdet_mul : M.det * hinv.det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    rw [hdet, zero_mul] at hdet_mul
    exact zero_ne_one hdet_mul
  apply hker
  intro u v huv
  have hsum : ∑ j, u j • (A j).eval X x₀ = ∑ j, v j • (A j).eval X x₀ := by
    ext i
    have hi := congr_fun huv i
    simpa [M, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hi
  have hsub : ∑ j, (u j - v j) • (A j).eval X x₀ = 0 := by
    simp [sub_smul, Finset.sum_sub_distrib, hsum]
  have h0 := (Fintype.linearIndependent_iff.mp hlin) (fun j => u j - v j) hsub
  ext j
  exact sub_eq_zero.mp (h0 j)

set_option maxHeartbeats 800000 in
lemma is_const_convolution_of_weak_grad_zero {n : ℕ} {v ψ : Space (n + 1) → ℝ}
    (hv : LocallyIntegrable v volume)
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    {x₀ : Space (n + 1)} {r ρ : ℝ} (hr : 0 < r) (hρ : ρ < r / 2)
    (hψ_supp : tsupport ψ ⊆ closedBall (0 : Space (n + 1)) ρ)
    (hgrad : ∀ (i : Fin (n + 1)) (g : Space (n + 1) → ℝ),
      ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ ball x₀ r →
      ∫ x, v x * fderiv ℝ g x (coord (n + 1) i) = 0) :
    ∀ x ∈ ball x₀ (r / 2),
      (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) x =
        (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) x₀ := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let L' := L.precompL (Space (n + 1))
  have hderiv_zero : ∀ x ∈ ball x₀ (r / 2),
      fderiv ℝ (ψ ⋆[L, volume] v) x = 0 := by
    intro x hx
    have hfd := hψ_cs.hasFDerivAt_convolution_left (L := L)
      (hψ_cd.of_le (by simp)) hv x
    rw [hfd.fderiv]
    ext u
    rw [space_eq_sum_coord u, map_sum, ContinuousLinearMap.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul]
    suffices hcoord : ((fderiv ℝ ψ ⋆[L', volume] v) x) (coord (n + 1) i) = 0 by
      simpa [L'] using congr_arg (fun a => u i • a) hcoord
    have hconv_apply : ((fderiv ℝ ψ ⋆[L', volume] v) x) (coord (n + 1) i) =
        ∫ t, fderiv ℝ ψ t (coord (n + 1) i) * v (x - t) := by
      unfold convolution
      have hint : Integrable (fun t => L' (fderiv ℝ ψ t) (v (x - t))) volume :=
        (hψ_cs.fderiv ℝ).convolutionExists_left L' (hψ_cd.continuous_fderiv (by simp)) hv x
      rw [ContinuousLinearMap.integral_apply hint (coord (n + 1) i)]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp [L', L, ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [hconv_apply]
    have hchg : ∫ t, fderiv ℝ ψ t (coord (n + 1) i) * v (x - t) =
        ∫ y, fderiv ℝ ψ (x - y) (coord (n + 1) i) * v y := by
      simpa [sub_sub_cancel] using
        (integral_sub_left_eq_self
          (fun y => fderiv ℝ ψ (x - y) (coord (n + 1) i) * v y) volume x)
    rw [hchg]
    let g : Space (n + 1) → ℝ := fun y => ψ (x - y)
    have hg_cd : ContDiff ℝ ∞ g := hψ_cd.comp (contDiff_const.sub contDiff_id)
    have hg_sub_closed : tsupport g ⊆ closedBall x ρ := by
      refine closure_minimal ?_ isClosed_closedBall
      intro y hy
      simp only [Function.mem_support, ne_eq, g] at hy
      have hmem : x - y ∈ closedBall (0 : Space (n + 1)) ρ := hψ_supp (subset_tsupport ψ hy)
      simp only [mem_closedBall, dist_zero_right] at hmem
      simp only [mem_closedBall, dist_eq_norm]
      rwa [norm_sub_rev]
    have hg_cs : HasCompactSupport g :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x ρ)
        ((subset_tsupport g).trans hg_sub_closed)
    have hg_sub : tsupport g ⊆ ball x₀ r := by
      refine hg_sub_closed.trans ?_
      intro y hy
      simp only [mem_closedBall] at hy
      simp only [mem_ball] at hx ⊢
      calc dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle y x x₀
        _ < ρ + r / 2 := add_lt_add_of_le_of_lt hy hx
        _ < r / 2 + r / 2 := by linarith
        _ = r := by ring
    have hg_fd : ∀ y, fderiv ℝ g y (coord (n + 1) i) =
        -(fderiv ℝ ψ (x - y) (coord (n + 1) i)) := by
      intro y
      have h1 : HasFDerivAt (fun z => x - z) (-ContinuousLinearMap.id ℝ (Space (n + 1))) y := by
        rw [← zero_sub (ContinuousLinearMap.id ℝ (Space (n + 1)))]
        exact (hasFDerivAt_const x y).sub (hasFDerivAt_id y)
      have h2 : HasFDerivAt ψ (fderiv ℝ ψ (x - y)) (x - y) :=
        (hψ_cd.differentiable (by simp)).differentiableAt.hasFDerivAt
      have h3 := (h2.comp y h1).fderiv
      change fderiv ℝ (ψ ∘ fun z => x - z) y (coord (n + 1) i) = _
      rw [h3]
      simp
    have hEq : (fun y => fderiv ℝ ψ (x - y) (coord (n + 1) i) * v y) =
        fun y => -(v y * fderiv ℝ g y (coord (n + 1) i)) := by
      ext y
      rw [hg_fd y]
      ring
    rw [hEq, integral_neg, hgrad i g hg_cd hg_cs hg_sub, neg_zero]
  have hdiff_on : DifferentiableOn ℝ (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) (ball x₀ (r / 2)) := by
    intro x _
    exact ((hψ_cs.hasFDerivAt_convolution_left (L := ContinuousLinearMap.lsmul ℝ ℝ)
      (hψ_cd.of_le (by simp)) hv x).differentiableAt).differentiableWithinAt
  intro x hx
  refine (convex_ball x₀ (r / 2)).is_const_of_fderivWithin_eq_zero hdiff_on ?_ hx
    (mem_ball_self (half_pos hr))
  intro z hz
  rw [fderivWithin_of_isOpen isOpen_ball hz, hderiv_zero z hz]

lemma local_ae_const_of_weak_grad_zero {n : ℕ} {v : Space (n + 1) → ℝ}
    (hv : LocallyIntegrable v volume)
    {x₀ : Space (n + 1)} {r : ℝ} (hr : 0 < r)
    (hgrad : ∀ (i : Fin (n + 1)) (g : Space (n + 1) → ℝ),
      ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ ball x₀ r →
      ∫ x, v x * fderiv ℝ g x (coord (n + 1) i) = 0) :
    ∃ c : ℝ, v =ᵐ[volume.restrict (ball x₀ (r / 2))] fun _ => c := by
  let φ : ℕ → ContDiffBump (0 : Space (n + 1)) := fun k =>
    ⟨1 / (2 * ((k : ℝ) + 1)), 1 / ((k : ℝ) + 1),
      by positivity,
      by
        have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        rw [div_lt_div_iff₀ (by positivity) hk]
        linarith⟩
  let F : ℕ → Space (n + 1) → ℝ := fun k =>
    (φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v
  have hconst_large : ∀ k : ℕ, 1 / ((k : ℝ) + 1) < r / 2 →
      ∀ x ∈ ball x₀ (r / 2), F k x = F k x₀ := by
    intro k hk
    refine is_const_convolution_of_weak_grad_zero hv (φ k).contDiff_normed
      (φ k).hasCompactSupport_normed hr hk ?_ hgrad
    refine closure_minimal ?_ isClosed_closedBall
    rw [(φ k).support_normed_eq]
    exact ball_subset_closedBall
  have hae : ∀ᵐ x ∂volume, Tendsto (fun k => F k x) atTop (𝓝 (v x)) := by
    refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) ?_ ?_ hv
    · have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact h1
    · refine Eventually.of_forall fun k => ?_
      change 1 / ((k : ℝ) + 1) ≤ 2 * (1 / (2 * ((k : ℝ) + 1)))
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      field_simp
      exact le_rfl
  have hpos_ball : 0 < volume (ball x₀ (r / 2)) :=
    measure_ball_pos volume x₀ (half_pos hr)
  have hne_ae : ∃ y₀ ∈ ball x₀ (r / 2), Tendsto (fun k => F k y₀) atTop (𝓝 (v y₀)) := by
    have h1 : ∀ᵐ x ∂volume.restrict (ball x₀ (r / 2)),
        x ∈ ball x₀ (r / 2) ∧ Tendsto (fun k => F k x) atTop (𝓝 (v x)) := by
      refine (ae_restrict_mem measurableSet_ball).and ?_
      exact ae_restrict_of_ae hae
    have hne : (volume.restrict (ball x₀ (r / 2))) ≠ 0 := by
      intro h0
      have : volume (ball x₀ (r / 2)) = 0 := by
        simpa [Measure.restrict_apply_univ] using congr_arg (fun μ => μ univ) h0
      exact hpos_ball.ne' this
    haveI : NeZero (volume.restrict (ball x₀ (r / 2))) := ⟨hne⟩
    exact h1.exists
  obtain ⟨y₀, hy₀_mem, hy₀_lim⟩ := hne_ae
  refine ⟨v y₀, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hae] with x hx hxlim
  have hev : ∀ᶠ k : ℕ in atTop, F k x = F k y₀ := by
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : ∀ᶠ k : ℕ in atTop, (1 : ℝ) / ((k : ℝ) + 1) < r / 2 :=
      h1.eventually (gt_mem_nhds (half_pos hr))
    filter_upwards [h2] with k hk
    rw [hconst_large k hk x hx, hconst_large k hk y₀ hy₀_mem]
  have hxlim' : Tendsto (fun k => F k x) atTop (𝓝 (v y₀)) := hy₀_lim.congr' (hev.mono fun _ h => h.symm)
  exact tendsto_nhds_unique hxlim hxlim'

lemma ae_const_of_local_ae_const {n : ℕ} {v : Space n → ℝ}
    (hloc : ∀ x : Space n, ∃ r > 0, ∃ c : ℝ, v =ᵐ[volume.restrict (ball x r)] fun _ => c) :
    ∃ c : ℝ, v =ᵐ[volume] fun _ => c := by
  choose r hr c hc using hloc
  have hlc : IsLocallyConstant c := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [ball_mem_nhds x (hr x)] with y hy
    have hne : (ball x (r x) ∩ ball y (r y)).Nonempty :=
      ⟨y, hy, mem_ball_self (hr y)⟩
    have hpos : 0 < volume (ball x (r x) ∩ ball y (r y)) :=
      (isOpen_ball.inter isOpen_ball).measure_pos volume hne
    have hae1 : ∀ᵐ z ∂volume.restrict (ball x (r x) ∩ ball y (r y)), v z = c x :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hc x)
    have hae2 : ∀ᵐ z ∂volume.restrict (ball x (r x) ∩ ball y (r y)), v z = c y :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hc y)
    have hne_m : (volume.restrict (ball x (r x) ∩ ball y (r y))) ≠ 0 := by
      intro h0
      have : volume (ball x (r x) ∩ ball y (r y)) = 0 := by
        simpa [Measure.restrict_apply_univ] using congr_arg (fun μ => μ univ) h0
      exact hpos.ne' this
    haveI : NeZero (volume.restrict (ball x (r x) ∩ ball y (r y))) := ⟨hne_m⟩
    obtain ⟨z, hz1, hz2⟩ := (hae1.and hae2).exists
    exact hz2.symm.trans hz1
  have hceq : ∀ x, c x = c 0 := fun x => hlc.apply_eq_of_isPreconnected isPreconnected_univ
    (mem_univ x) (mem_univ 0)
  refine ⟨c 0, ?_⟩
  obtain ⟨T, hT_count, hT_un⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : Space n => ball x (r x)) (fun _ => isOpen_ball)
  have huniv : (⋃ x ∈ T, ball x (r x)) = univ := by
    rw [hT_un]
    ext z
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨z, mem_ball_self (hr z)⟩
  rw [← Measure.restrict_univ (μ := volume), ← huniv]
  change ∀ᵐ z ∂volume.restrict (⋃ x ∈ T, ball x (r x)), v z = c 0
  rw [ae_restrict_biUnion_iff _ hT_count]
  intro x _
  exact (hc x).mono fun _ hz => hz.trans (hceq x)

end OMA.P_mo_464402

theorem OMA.solution : type_of% @OMA.S_mo_464402.main := by
  intro n m hn hm p hp X hHorm Ω hΩ_open hΩ_conn hΩ_bdd v w hSob hw_sum
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  obtain ⟨hX_cd, hX_span⟩ := hHorm
  obtain ⟨hv_lp, hw_all, s, hs_prop, hs_lim, hds_lim⟩ := hSob
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  have hΩ_fin : volume Ω < ⊤ := hΩ_bdd.measure_lt_top
  haveI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa [Measure.restrict_apply_univ] using hΩ_fin⟩
  have hv_intOn : IntegrableOn v Ω volume :=
    (hv_lp.mono_exponent hp).integrable (le_refl 1)
  let vtilde : Space (n + 1) → ℝ := Ω.indicator v
  have hvtilde_int : Integrable vtilde volume :=
    (integrable_indicator_iff hΩ_meas).mpr hv_intOn
  have hw_zero : ∀ j : Fin m, w j =ᵐ[volume.restrict Ω] 0 := by
    intro j
    have hjeq : eLpNorm (w j) p (volume.restrict Ω) = 0 := by
      have hle : eLpNorm (w j) p (volume.restrict Ω) ≤
          ∑ k : Fin m, eLpNorm (w k) p (volume.restrict Ω) :=
        Finset.single_le_sum (f := fun k => eLpNorm (w k) p (volume.restrict Ω))
          (fun _ _ => bot_le) (Finset.mem_univ j)
      exact le_antisymm (hle.trans hw_sum.le) bot_le
    have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
    exact (eLpNorm_eq_zero_iff (hw_all j).1.aestronglyMeasurable hp0).mp hjeq
  have hweak_field : ∀ (j : Fin m) (g : Space (n + 1) → ℝ),
      ContDiff ℝ ∞ g → HasCompactSupport g →
      ∫ x, vtilde x * negativeAdjoint (X j) g x = 0 := by
    intro j g hg hgs
    have hconst_fin : (volume.restrict Ω univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) ≠ ⊤ := by
      refine ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top _ _)
      simp only [ENNReal.toReal_one, div_one, sub_nonneg]
      by_cases hpinf : p = ⊤
      · simp [hpinf]
      · have hp_real : 1 ≤ p.toReal := by
          rw [← ENNReal.toReal_one]
          exact ENNReal.toReal_mono hpinf hp
        exact div_le_one_of_le₀ hp_real (by linarith)
    have hs_L1 : Tendsto (fun k => eLpNorm (s k - v) 1 (volume.restrict Ω)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using ENNReal.Tendsto.mul_const hs_lim (Or.inr hconst_fin))
        (fun _ => bot_le) (fun k => ?_)
      simpa [Measure.restrict_apply_univ] using eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp
        (((hs_prop k).1.continuous.aestronglyMeasurable.sub hv_lp.aestronglyMeasurable))
    have hds_L1 : Tendsto (fun k => eLpNorm (along (X j) (s k)) 1 (volume.restrict Ω)) atTop (𝓝 0) := by
      have hcongr : ∀ k, eLpNorm (along (X j) (s k)) 1 (volume.restrict Ω) =
          eLpNorm (along (X j) (s k) - w j) 1 (volume.restrict Ω) := by
        intro k
        refine eLpNorm_congr_ae ?_
        filter_upwards [hw_zero j] with x hx
        simp [hx]
      simp_rw [hcongr]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using ENNReal.Tendsto.mul_const (hds_lim j) (Or.inr hconst_fin))
        (fun _ => bot_le) (fun k => ?_)
      simpa [Measure.restrict_apply_univ] using eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp
        (((OMA.P_mo_464402.contDiff_along (hX_cd j) (hs_prop k).1).continuous.aestronglyMeasurable).sub
          (hw_all j).1.aestronglyMeasurable)
    have hIBP : ∀ k, ∫ x in Ω, along (X j) (s k) x * g x =
        -(∫ x in Ω, s k x * negativeAdjoint (X j) g x) := by
      intro k
      have h1 : ∫ x in Ω, along (X j) (s k) x * g x = ∫ x, along (X j) (s k) x * g x := by
        rw [← integral_indicator hΩ_meas]
        congr 1
        ext x
        by_cases hx : x ∈ Ω
        · simp [hx]
        · have hnt : x ∉ tsupport (along (X j) (s k)) :=
            fun h => hx ((OMA.P_mo_464402.tsupport_along_subset (X j) (s k)).trans (hs_prop k).2.2 h)
          have h0 : along (X j) (s k) x = 0 := image_eq_zero_of_notMem_tsupport hnt
          simp [hx, h0]
      have h2 : ∫ x in Ω, s k x * negativeAdjoint (X j) g x =
          ∫ x, s k x * negativeAdjoint (X j) g x := by
        rw [← integral_indicator hΩ_meas]
        congr 1
        ext x
        by_cases hx : x ∈ Ω
        · simp [hx]
        · have hnt : x ∉ tsupport (s k) := fun h => hx ((hs_prop k).2.2 h)
          have h0 : s k x = 0 := image_eq_zero_of_notMem_tsupport hnt
          simp [hx, h0]
      rw [h1, h2]
      exact OMA.P_mo_464402.integral_along_mul_eq_neg_integral_mul_negativeAdjoint
        (hX_cd j) (hs_prop k).1 hg (hs_prop k).2.1 hgs
    obtain ⟨Cg, hCg⟩ := hg.continuous.bounded_above_of_compact_support hgs
    have hCg_nonneg : 0 ≤ Cg := le_trans (norm_nonneg (g 0)) (hCg 0)
    have hLHS_lim : Tendsto (fun k => ∫ x in Ω, along (X j) (s k) x * g x) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun k => Cg * (eLpNorm (along (X j) (s k)) 1 (volume.restrict Ω)).toReal)
        (fun _ => norm_nonneg _) (fun k => ?_) ?_
      · calc ‖∫ x in Ω, along (X j) (s k) x * g x‖
            ≤ ∫ x in Ω, ‖along (X j) (s k) x * g x‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ x in Ω, Cg * ‖along (X j) (s k) x‖ := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
              · exact (((OMA.P_mo_464402.contDiff_along (hX_cd j) (hs_prop k).1).continuous.integrable_of_hasCompactSupport
                  (OMA.P_mo_464402.hasCompactSupport_along (hs_prop k).2.1)).integrableOn.norm).const_mul Cg
              · refine Eventually.of_forall fun x => ?_
                dsimp only
                rw [norm_mul, mul_comm]
                exact mul_le_mul_of_nonneg_right (hCg x) (norm_nonneg _)
          _ = Cg * (eLpNorm (along (X j) (s k)) 1 (volume.restrict Ω)).toReal := by
              rw [integral_const_mul, eLpNorm_one_eq_lintegral_enorm]
              rw [integral_norm_eq_lintegral_enorm
                ((OMA.P_mo_464402.contDiff_along (hX_cd j) (hs_prop k).1).continuous.aestronglyMeasurable)]
      · have htoReal : Tendsto (fun k => (eLpNorm (along (X j) (s k)) 1 (volume.restrict Ω)).toReal)
            atTop (𝓝 0) := by
          simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hds_L1
        simpa using htoReal.const_mul Cg
    obtain ⟨Cng, hCng⟩ := (OMA.P_mo_464402.contDiff_negativeAdjoint (hX_cd j) hg).continuous.bounded_above_of_compact_support
      (OMA.P_mo_464402.hasCompactSupport_negativeAdjoint hgs)
    have hRHS_lim : Tendsto (fun k => ∫ x in Ω, s k x * negativeAdjoint (X j) g x)
        atTop (𝓝 (∫ x in Ω, v x * negativeAdjoint (X j) g x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (g := fun k => Cng * (eLpNorm (s k - v) 1 (volume.restrict Ω)).toReal)
        (fun _ => norm_nonneg _) (fun k => ?_) ?_
      · have hint_sk : IntegrableOn (fun x => s k x * negativeAdjoint (X j) g x) Ω volume :=
          ((hs_prop k).1.continuous.mul
            (OMA.P_mo_464402.contDiff_negativeAdjoint (hX_cd j) hg).continuous).integrable_of_hasCompactSupport
              ((hs_prop k).2.1.mul_right) |>.integrableOn
        have hint_v : IntegrableOn (fun x => v x * negativeAdjoint (X j) g x) Ω volume := by
          refine hv_intOn.norm.const_mul Cng |>.mono'
            (hv_intOn.aestronglyMeasurable.mul
              (OMA.P_mo_464402.contDiff_negativeAdjoint (hX_cd j) hg).continuous.aestronglyMeasurable)
            (Eventually.of_forall fun x => ?_)
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hCng x) (norm_nonneg _)
        rw [← integral_sub hint_sk hint_v]
        calc ‖∫ x in Ω, (s k x * negativeAdjoint (X j) g x - v x * negativeAdjoint (X j) g x)‖
            ≤ ∫ x in Ω, ‖(s k x - v x) * negativeAdjoint (X j) g x‖ := by
              simpa [sub_mul] using norm_integral_le_integral_norm
                (fun x => s k x * negativeAdjoint (X j) g x - v x * negativeAdjoint (X j) g x)
          _ ≤ ∫ x in Ω, Cng * ‖s k x - v x‖ := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
              · exact (((hs_prop k).1.continuous.integrable_of_hasCompactSupport (hs_prop k).2.1).integrableOn.sub
                  hv_intOn).norm.const_mul Cng
              · refine Eventually.of_forall fun x => ?_
                dsimp only
                rw [norm_mul, mul_comm]
                exact mul_le_mul_of_nonneg_right (hCng x) (norm_nonneg _)
          _ = Cng * (eLpNorm (s k - v) 1 (volume.restrict Ω)).toReal := by
              rw [integral_const_mul, eLpNorm_one_eq_lintegral_enorm]
              change Cng * ∫ a in Ω, ‖(s k - v) a‖ = _
              rw [integral_norm_eq_lintegral_enorm
                (((hs_prop k).1.continuous.aestronglyMeasurable).sub hv_lp.aestronglyMeasurable)]
      · have htoReal : Tendsto (fun k => (eLpNorm (s k - v) 1 (volume.restrict Ω)).toReal)
            atTop (𝓝 0) := by
          simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hs_L1
        simpa using htoReal.const_mul Cng
    have hlim_neg : Tendsto (fun k => ∫ x in Ω, s k x * negativeAdjoint (X j) g x) atTop (𝓝 0) := by
      have : (fun k => ∫ x in Ω, s k x * negativeAdjoint (X j) g x) =
          fun k => -(∫ x in Ω, along (X j) (s k) x * g x) := by
        ext k
        linarith [hIBP k]
      rw [this]
      simpa using hLHS_lim.neg
    have hzero_Ω : ∫ x in Ω, v x * negativeAdjoint (X j) g x = 0 :=
      tendsto_nhds_unique hRHS_lim hlim_neg
    rw [← hzero_Ω, ← integral_indicator hΩ_meas]
    congr 1
    ext x
    by_cases hx : x ∈ Ω <;> simp [vtilde, hx]
  have hweak_word : ∀ (A : BracketWord m) (g : Space (n + 1) → ℝ),
      ContDiff ℝ ∞ g → HasCompactSupport g →
      ∫ x, vtilde x * negativeAdjoint (A.eval X) g x = 0 := by
    intro A
    induction A with
    | field j => exact hweak_field j
    | bracket A B ihA ihB =>
      intro g hg hgs
      have hA_cd := OMA.P_mo_464402.contDiff_bracketWord_eval hX_cd A
      have hB_cd := OMA.P_mo_464402.contDiff_bracketWord_eval hX_cd B
      change ∫ x, vtilde x * negativeAdjoint (VectorField.lieBracket ℝ (A.eval X) (B.eval X)) g x = 0
      rw [OMA.P_mo_464402.negativeAdjoint_lieBracket hA_cd hB_cd hg hgs]
      have hEq : (fun x => vtilde x * (negativeAdjoint (A.eval X) (negativeAdjoint (B.eval X) g) x -
          negativeAdjoint (B.eval X) (negativeAdjoint (A.eval X) g) x)) =
          (fun x => vtilde x * negativeAdjoint (A.eval X) (negativeAdjoint (B.eval X) g) x -
            vtilde x * negativeAdjoint (B.eval X) (negativeAdjoint (A.eval X) g) x) := by
        ext x; ring
      rw [hEq]
      have hint1 : Integrable (fun x => vtilde x *
          negativeAdjoint (A.eval X) (negativeAdjoint (B.eval X) g) x) volume := by
        have hcd := OMA.P_mo_464402.contDiff_negativeAdjoint hA_cd
          (OMA.P_mo_464402.contDiff_negativeAdjoint hB_cd hg)
        have hcs := OMA.P_mo_464402.hasCompactSupport_negativeAdjoint
          (V := A.eval X) (OMA.P_mo_464402.hasCompactSupport_negativeAdjoint (V := B.eval X) hgs)
        obtain ⟨C, hC⟩ := hcd.continuous.bounded_above_of_compact_support hcs
        refine hvtilde_int.norm.const_mul C |>.mono'
          (hvtilde_int.aestronglyMeasurable.mul hcd.continuous.aestronglyMeasurable)
          (Eventually.of_forall fun x => ?_)
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
      have hint2 : Integrable (fun x => vtilde x *
          negativeAdjoint (B.eval X) (negativeAdjoint (A.eval X) g) x) volume := by
        have hcd := OMA.P_mo_464402.contDiff_negativeAdjoint hB_cd
          (OMA.P_mo_464402.contDiff_negativeAdjoint hA_cd hg)
        have hcs := OMA.P_mo_464402.hasCompactSupport_negativeAdjoint
          (V := B.eval X) (OMA.P_mo_464402.hasCompactSupport_negativeAdjoint (V := A.eval X) hgs)
        obtain ⟨C, hC⟩ := hcd.continuous.bounded_above_of_compact_support hcs
        refine hvtilde_int.norm.const_mul C |>.mono'
          (hvtilde_int.aestronglyMeasurable.mul hcd.continuous.aestronglyMeasurable)
          (Eventually.of_forall fun x => ?_)
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
      rw [integral_sub hint1 hint2,
        ihA _ (OMA.P_mo_464402.contDiff_negativeAdjoint hB_cd hg)
          (OMA.P_mo_464402.hasCompactSupport_negativeAdjoint hgs),
        ihB _ (OMA.P_mo_464402.contDiff_negativeAdjoint hA_cd hg)
          (OMA.P_mo_464402.hasCompactSupport_negativeAdjoint hgs),
        sub_self]
  have hloc : ∀ x₀ : Space (n + 1), ∃ r > 0, ∃ c : ℝ,
      vtilde =ᵐ[volume.restrict (ball x₀ r)] fun _ => c := by
    intro x₀
    obtain ⟨A, hdet⟩ := OMA.P_mo_464402.exists_basis_bracketWords hX_span x₀
    let M : Space (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      fun x => Matrix.of (fun j k => (A k).eval X x j)
    have hM_cd : ∀ j k, ContDiff ℝ ∞ (fun x => M x j k) := fun j k =>
      (contDiff_apply ℝ ℝ j).comp (OMA.P_mo_464402.contDiff_bracketWord_eval hX_cd (A k))
    have hdet_cd : ContDiff ℝ ∞ (fun x => (M x).det) :=
      OMA.P_mo_464402.contDiff_matrix_det hM_cd
    have hmem : {x | (M x).det ≠ 0} ∈ 𝓝 x₀ :=
      (isOpen_ne.preimage hdet_cd.continuous).mem_nhds hdet
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hmem
    have hgrad : ∀ (i : Fin (n + 1)) (g : Space (n + 1) → ℝ),
        ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ ball x₀ r →
        ∫ x, vtilde x * fderiv ℝ g x (coord (n + 1) i) = 0 := by
      intro i g hg hgs hgsub
      let c : Fin (n + 1) → Space (n + 1) → ℝ :=
        fun k x => (M x).adjugate k i / (M x).det
      have hcg_cd : ∀ k, ContDiff ℝ ∞ (fun x => c k x * g x) := by
        intro k
        rw [contDiff_iff_contDiffAt]
        intro x
        by_cases hx : x ∈ tsupport g
        · have hx_ball : x ∈ ball x₀ r := hgsub hx
          have hc_at : ContDiffAt ℝ ∞ (c k) x :=
            (OMA.P_mo_464402.contDiff_matrix_adjugate hM_cd k i).contDiffAt.div
              hdet_cd.contDiffAt (hball hx_ball)
          exact hc_at.mul hg.contDiffAt
        · have hzero_nhds : (fun y => c k y * g y) =ᶠ[𝓝 x] 0 := by
            have hg0 : g =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
            filter_upwards [hg0] with y hy
            simp [hy]
          exact contDiffAt_const.congr_of_eventuallyEq hzero_nhds
      have hcg_cs : ∀ k, HasCompactSupport (fun x => c k x * g x) :=
        fun k => hgs.mul_left
      have hpt : ∀ x, fderiv ℝ g x (coord (n + 1) i) =
          ∑ k : Fin (n + 1), negativeAdjoint ((A k).eval X) (fun y => c k y * g y) x := by
        intro x
        unfold negativeAdjoint
        rw [Finset.sum_comm]
        have hinner : ∀ j : Fin (n + 1),
            ∑ k : Fin (n + 1), fderiv ℝ (fun y => (c k y * g y) * (A k).eval X y j) x
              (coord (n + 1) j) =
            fderiv ℝ (fun y => g y * coord (n + 1) i j) x (coord (n + 1) j) := by
          intro j
          have hdiff : ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))),
              DifferentiableAt ℝ (fun y => (c k y * g y) * (A k).eval X y j) x := fun k _ =>
            (((hcg_cd k).mul (hM_cd j k)).differentiable (by simp)).differentiableAt
          rw [← ContinuousLinearMap.sum_apply, ← fderiv_sum hdiff]
          have hfun_eq : (fun y => ∑ k : Fin (n + 1), (c k y * g y) * (A k).eval X y j) =
              fun y => g y * coord (n + 1) i j := by
            ext y
            by_cases hy : y ∈ ball x₀ r
            · have hdet_ne : (M y).det ≠ 0 := hball hy
              have hmul_adj := congr_fun (congr_fun (Matrix.mul_adjugate (M y)) j) i
              simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
                mul_ite, mul_one, mul_zero] at hmul_adj
              have hsum_eq : ∑ k : Fin (n + 1), c k y * (A k).eval X y j = coord (n + 1) i j := by
                have h1 : ∑ k : Fin (n + 1), c k y * (A k).eval X y j =
                    (∑ k : Fin (n + 1), M y j k * (M y).adjugate k i) / (M y).det := by
                  rw [Finset.sum_div]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  simp only [c, M, Matrix.of_apply]
                  ring
                rw [h1, hmul_adj]
                by_cases hji : j = i
                · subst hji
                  simp [coord, hdet_ne]
                · simp [coord, Pi.single_apply, hji]
              calc ∑ k : Fin (n + 1), (c k y * g y) * (A k).eval X y j
                  = g y * ∑ k : Fin (n + 1), c k y * (A k).eval X y j := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun k _ => by ring
                _ = g y * coord (n + 1) i j := by rw [hsum_eq]
            · have hnt : y ∉ tsupport g := fun h => hy (hgsub h)
              have hg0 : g y = 0 := image_eq_zero_of_notMem_tsupport hnt
              simp [hg0]
          have hfun_eq' : (∑ k : Fin (n + 1), fun y => (c k y * g y) * (A k).eval X y j) =
              fun y => g y * coord (n + 1) i j := by
            ext y
            simpa [Finset.sum_apply] using congr_fun hfun_eq y
          rw [hfun_eq']
        simp_rw [hinner]
        rw [Finset.sum_eq_single i]
        · simp [coord]
        · intro j _ hji
          have h0 : coord (n + 1) i j = 0 := by simp [coord, Pi.single_apply, hji]
          simp [h0]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      simp_rw [hpt, Finset.mul_sum]
      rw [integral_finset_sum]
      · exact Finset.sum_eq_zero fun k _ =>
          hweak_word (A k) (fun y => c k y * g y) (hcg_cd k) (hcg_cs k)
      · intro k _
        have hcd := OMA.P_mo_464402.contDiff_negativeAdjoint
          (OMA.P_mo_464402.contDiff_bracketWord_eval hX_cd (A k)) (hcg_cd k)
        have hcs := OMA.P_mo_464402.hasCompactSupport_negativeAdjoint
          (V := (A k).eval X) (hcg_cs k)
        obtain ⟨C, hC⟩ := hcd.continuous.bounded_above_of_compact_support hcs
        refine hvtilde_int.norm.const_mul C |>.mono'
          (hvtilde_int.aestronglyMeasurable.mul hcd.continuous.aestronglyMeasurable)
          (Eventually.of_forall fun x => ?_)
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
    obtain ⟨c, hc⟩ := OMA.P_mo_464402.local_ae_const_of_weak_grad_zero
      hvtilde_int.locallyIntegrable hr hgrad
    exact ⟨r / 2, half_pos hr, c, hc⟩
  obtain ⟨c, hc⟩ := OMA.P_mo_464402.ae_const_of_local_ae_const hloc
  obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall (0 : Space (n + 1))
  let z : Space (n + 1) := (max R 0 + 2) • coord (n + 1) 0
  have hdisj : Disjoint (ball z 1) Ω := by
    rw [Set.disjoint_left]
    intro x hx hmem
    have hxΩ : ‖x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hmem
    have hz : ‖z‖ = max R 0 + 2 := by
      have hcoord_norm : ‖coord (n + 1) 0‖ = 1 := by
        simp [coord, Pi.norm_single]
      rw [norm_smul, hcoord_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    have hxz : ‖x - z‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hx
    have htri : ‖z‖ - ‖x‖ ≤ ‖x - z‖ := by
      have := norm_sub_norm_le z x
      rwa [norm_sub_rev] at this
    linarith [le_max_left R 0]
  have hc0 : c = 0 := by
    have hpos : 0 < volume (ball z 1) := measure_ball_pos volume z zero_lt_one
    have hne_m : (volume.restrict (ball z 1)) ≠ 0 := by
      intro h0
      have : volume (ball z 1) = 0 := by
        simpa [Measure.restrict_apply_univ] using congr_arg (fun μ => μ univ) h0
      exact hpos.ne' this
    haveI : NeZero (volume.restrict (ball z 1)) := ⟨hne_m⟩
    have hae_ball : ∀ᵐ x ∂volume.restrict (ball z 1), vtilde x = c :=
      ae_restrict_of_ae hc
    obtain ⟨x, hx_mem, hx_eq⟩ := ((ae_restrict_mem measurableSet_ball).and hae_ball).exists
    have hx_not : x ∉ Ω := Set.disjoint_left.mp hdisj hx_mem
    have hv0 : vtilde x = 0 := indicator_of_notMem hx_not v
    linarith
  have hvtilde_zero : vtilde =ᵐ[volume] 0 :=
    hc.trans (Eventually.of_forall fun _ => hc0)
  filter_upwards [ae_restrict_mem hΩ_meas, ae_restrict_of_ae hvtilde_zero] with x hx h0
  simpa [vtilde, hx] using h0
