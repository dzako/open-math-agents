import OMAStatements.S_mo_321989
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_321989.main := by
  intro T hT ⟨f, hf, hzero, _, hpde⟩
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ f) := hf1.differentiable (by norm_num)
  have hc1 : Continuous (fderiv ℝ f) := hf1.continuous
  have hc2 : Continuous (fderiv ℝ (fderiv ℝ f)) := hf1.continuous_fderiv (by norm_num)
  -- first partial in t
  have hA : ∀ t x : ℝ, deriv (fun s => f (s, x)) t = fderiv ℝ f (t, x) (1, 0) := by
    intro t x
    have h1 : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact ((hd (t, x)).hasFDerivAt.comp_hasDerivAt t h1).deriv
  have hB1 : ∀ t y : ℝ, deriv (fun z => f (t, z)) y = fderiv ℝ f (t, y) (0, 1) := by
    intro t y
    have h1 : HasDerivAt (fun z : ℝ => (t, z)) ((0 : ℝ), (1 : ℝ)) y :=
      (hasDerivAt_const y t).prodMk (hasDerivAt_id y)
    exact ((hd (t, y)).hasFDerivAt.comp_hasDerivAt y h1).deriv
  have hB : ∀ t x : ℝ, deriv (fun y => deriv (fun z => f (t, z)) y) x =
      fderiv ℝ (fderiv ℝ f) (t, x) (0, 1) (0, 1) := by
    intro t x
    have e : (fun y => deriv (fun z => f (t, z)) y) = fun y => fderiv ℝ f (t, y) (0, 1) := by
      funext y; exact hB1 t y
    rw [e]
    have h1 : HasDerivAt (fun z : ℝ => (t, z)) ((0 : ℝ), (1 : ℝ)) x :=
      (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
    have h2 := (hd2 (t, x)).hasFDerivAt.comp_hasDerivAt x h1
    have h3 : HasDerivAt (fun y => fderiv ℝ f (t, y) (0, 1))
        (fderiv ℝ (fderiv ℝ f) (t, x) (0, 1) (0, 1)) x := by
      have := h2.clm_apply (hasDerivAt_const x ((0 : ℝ), (1 : ℝ)))
      simpa using this
    exact h3.deriv
  -- at t = T the second partial vanishes
  have hBT : deriv (fun y => deriv (fun z => f (T, z)) y) 0 = 0 := by
    have hev : (fun y => deriv (fun z => f (T, z)) y) =ᶠ[nhds 0] fun _ => 0 := by
      have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
      filter_upwards [hmem] with y hy
      have h0 : (fun z => f (T, z)) =ᶠ[nhds y] fun _ => 0 := by
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
        exact hzero z hz
      rw [h0.deriv_eq]; simp
    rw [hev.deriv_eq]; simp
  set P : ℝ → ℝ := fun t => 4 * fderiv ℝ f (t, 0) (1, 0) * fderiv ℝ (fderiv ℝ f) (t, 0) (0, 1) (0, 1)
    with hP
  have hPc : Continuous P := by
    have c1 : Continuous fun t : ℝ => fderiv ℝ f (t, 0) (1, 0) :=
      (hc1.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const
    have c2 : Continuous fun t : ℝ => fderiv ℝ (fderiv ℝ f) (t, 0) (0, 1) (0, 1) :=
      ((hc2.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const).clm_apply
        continuous_const
    exact (continuous_const.mul c1).mul c2
  have hPT : P T = 0 := by
    simp only [hP]
    rw [← hB T 0, hBT]; ring
  have hP1 : ∀ t ∈ Set.Ico (0 : ℝ) T, P t = 1 := by
    intro t ht
    have := hpde t ht 0 (by norm_num)
    simp only [hP]
    rw [← hA t 0, ← hB t 0]; exact this
  have hlim : Filter.Tendsto P (nhdsWithin T (Set.Iio T)) (nhds (P T)) :=
    hPc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim1 : Filter.Tendsto P (nhdsWithin T (Set.Iio T)) (nhds 1) := by
    apply tendsto_const_nhds.congr'
    have : Set.Ioo 0 T ∈ nhdsWithin T (Set.Iio T) := Ioo_mem_nhdsLT hT
    filter_upwards [this] with t ht
    exact (hP1 t ⟨ht.1.le, ht.2⟩).symm
  have := tendsto_nhds_unique hlim hlim1
  rw [hPT] at this
  norm_num at this
