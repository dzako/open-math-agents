import OMAStatements.S_mo_354045
import Mathlib
open scoped ContDiff

namespace T354

noncomputable def g : ℝ → ℝ := expNegInvGlue

lemma g_smooth : ContDiff ℝ ∞ g := expNegInvGlue.contDiff

noncomputable def eta (x : ℝ) : ℝ := Real.smoothTransition (4 - x ^ 2)

lemma eta_smooth : ContDiff ℝ ∞ eta := by
  unfold eta
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

lemma cdAt {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : ℝ) : ContDiffAt ℝ n f x :=
  (hf.of_le (by exact_mod_cast le_top)).contDiffAt

lemma bound_on {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ) (a b : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Set.Icc a b, |iteratedDeriv m f x| ≤ K := by
  have hc : Continuous (iteratedDeriv m f) := hf.continuous_iteratedDeriv m (by exact_mod_cast le_top)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  exact (by simpa using hC x hx : |iteratedDeriv m f x| ≤ C).trans (le_max_left _ _)

lemma shift_bound {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ) (K : ℝ)
    (hK : ∀ x ∈ Set.Icc (-3 : ℝ) 3, |iteratedDeriv (m + 1) f x| ≤ K)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1) (x : ℝ) (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
    |iteratedDeriv m f (x - δ) - iteratedDeriv m f x| ≤ δ * K := by
  have hd : Differentiable ℝ (iteratedDeriv m f) :=
    hf.differentiable_iteratedDeriv m (by exact_mod_cast WithTop.coe_lt_coe.2 (WithTop.coe_lt_top _))
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := iteratedDeriv m f) (s := Set.Icc (-3 : ℝ) 3)
    (C := K) (fun y _ => hd y) (fun y hy => by
      rw [← iteratedDeriv_succ]; simpa using hK y hy) (convex_Icc _ _)
    (x := x) (y := x - δ) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  simp only [Real.norm_eq_abs] at this
  have h2 : |x - δ - x| = δ := by rw [show x - δ - x = -δ by ring, abs_neg, abs_of_nonneg hδ0]
  rw [h2] at this
  linarith

noncomputable def bb (δ : ℝ) (x : ℝ) : ℝ := g x + eta x * (g (x - δ) - g x)

lemma bb_smooth (δ : ℝ) : ContDiff ℝ ∞ (bb δ) := by
  unfold bb
  have := g_smooth
  have h2 : ContDiff ℝ ∞ (fun x => g (x - δ)) := this.comp (by fun_prop)
  exact this.add (eta_smooth.mul (h2.sub this))

lemma diff_formula (δ : ℝ) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (bb δ) x - iteratedDeriv j g x =
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * iteratedDeriv i eta x *
        (iteratedDeriv (j - i) g (x - δ) - iteratedDeriv (j - i) g x) := by
  have hg := g_smooth
  have hH : ∀ m : ℕ, iteratedDeriv m (fun y => g (y - δ) - g y) x
      = iteratedDeriv m g (x - δ) - iteratedDeriv m g x := by
    intro m
    have h1 : ContDiffAt ℝ m (fun y => g (y - δ)) x := cdAt (hg.comp (by fun_prop)) m x
    rw [iteratedDeriv_fun_sub h1 (cdAt hg m x), iteratedDeriv_comp_sub_const]
  have e : bb δ = fun y => g y + eta y * (g (y - δ) - g y) := rfl
  have hcd : ContDiffAt ℝ j (fun y => eta y * (g (y - δ) - g y)) x := by
    have h2 : ContDiff ℝ ∞ (fun y => g (y - δ)) := hg.comp (by fun_prop)
    exact cdAt (eta_smooth.mul (h2.sub hg)) j x
  rw [e, iteratedDeriv_fun_add (cdAt hg j x) hcd, add_sub_cancel_left,
    iteratedDeriv_fun_mul (cdAt eta_smooth j x) (by
      have h2 : ContDiff ℝ ∞ (fun y => g (y - δ)) := hg.comp (by fun_prop)
      exact cdAt (h2.sub hg) j x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hH]


lemma close (p : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ j ≤ p, ∀ x ∈ Set.Icc (-2 : ℝ) 2,
      |iteratedDeriv j (bb δ) x - iteratedDeriv j g x| < ε := by
  have hg := g_smooth
  choose Kg hKg0 hKg using fun m : ℕ => bound_on hg m (-3) 3
  choose Me hMe0 hMe using fun m : ℕ => bound_on eta_smooth m (-2) 2
  set C : ℝ := ∑ j ∈ Finset.range (p + 1), ∑ i ∈ Finset.range (j + 1),
    (j.choose i : ℝ) * Me i * Kg (j - i + 1) with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hMe0 _)) (hKg0 _)
  refine ⟨min (1 / 2) (ε / (C + 1)), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
  intro j hj x hx
  set δ := min (1 / 2 : ℝ) (ε / (C + 1)) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  rw [diff_formula]
  have hterm : ∀ i ∈ Finset.range (j + 1),
      |(j.choose i : ℝ) * iteratedDeriv i eta x *
        (iteratedDeriv (j - i) g (x - δ) - iteratedDeriv (j - i) g x)|
      ≤ δ * ((j.choose i : ℝ) * Me i * Kg (j - i + 1)) := by
    intro i _
    rw [abs_mul, abs_mul, Nat.abs_cast]
    have h1 := hMe i x hx
    have h2 := shift_bound hg (j - i) (Kg (j - i + 1)) (hKg (j - i + 1)) δ hδ0.le hδ1 x hx
    have h3 : 0 ≤ |iteratedDeriv i eta x| := abs_nonneg _
    have h4 : (0:ℝ) ≤ j.choose i := Nat.cast_nonneg _
    calc (j.choose i : ℝ) * |iteratedDeriv i eta x| * |iteratedDeriv (j - i) g (x - δ) - iteratedDeriv (j - i) g x|
        ≤ (j.choose i : ℝ) * Me i * (δ * Kg (j - i + 1)) := by
          apply mul_le_mul _ h2 (abs_nonneg _) (mul_nonneg h4 (hMe0 _))
          exact mul_le_mul_of_nonneg_left h1 h4
      _ = _ := by ring
  have hsum : |∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * iteratedDeriv i eta x *
        (iteratedDeriv (j - i) g (x - δ) - iteratedDeriv (j - i) g x)|
      ≤ δ * C := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hδ0.le
    rw [hC]
    exact Finset.single_le_sum (f := fun j => ∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * Me i * Kg (j - i + 1))
      (fun j _ => Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hMe0 _)) (hKg0 _))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  refine hsum.trans_lt ?_
  have : δ * C ≤ ε / (C + 1) * C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC0
  have h5 : ε / (C + 1) * C < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  linarith

lemma bb_eq_outside (δ : ℝ) (x : ℝ) (hx : x ∈ (Set.Icc (-2 : ℝ) 2)ᶜ) : bb δ x = g x := by
  have : eta x = 0 := by
    unfold eta
    apply Real.smoothTransition.zero_of_nonpos
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
    rcases hx with h | h <;> nlinarith
  simp [bb, this]

lemma g_pos {x : ℝ} (hx : 0 < x) : 0 < g x := expNegInvGlue.pos_of_pos hx
lemma g_zero {x : ℝ} (hx : x ≤ 0) : g x = 0 := expNegInvGlue.zero_of_nonpos hx

lemma eta_one {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : eta x = 1 := by
  unfold eta
  apply Real.smoothTransition.one_of_one_le
  nlinarith [hx.1, hx.2]

lemma ker_sub (δ : ℝ) (hδ : 0 < δ) (u : ℝ → ℝ) (hu : ∀ x, g x * u x = 0) :
    ∀ x, bb δ x * u x = 0 := by
  intro x
  by_cases h : x ≤ δ
  · have h0 : g (x - δ) = 0 := g_zero (by linarith)
    by_cases h1 : x ≤ 0
    · have : g x = 0 := g_zero h1
      simp [bb, h0, this]
    · have := hu x
      have hgx : g x ≠ 0 := (g_pos (not_le.1 h1)).ne'
      have hux : u x = 0 := by simpa [hgx] using this
      simp [hux]
  · have hgx : g x ≠ 0 := (g_pos (by linarith [not_le.1 h])).ne'
    have hux : u x = 0 := by simpa [hgx] using hu x
    simp [hux]

lemma witness (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ (∀ x, bb δ x * u x = 0) ∧ ¬ ∀ x, g x * u x = 0 := by
  refine ⟨fun x => g x * g (δ - x), g_smooth.mul (g_smooth.comp (by fun_prop)), ?_, ?_⟩
  · intro x
    by_cases h : 0 < x ∧ x < δ
    · have h0 : g (x - δ) = 0 := g_zero (by linarith [h.2])
      have he : eta x = 1 := eta_one ⟨by linarith [h.1], by linarith [h.2]⟩
      simp [bb, he, h0]
    · have : g x * g (δ - x) = 0 := by
        rw [not_and_or, not_lt, not_lt] at h
        rcases h with h | h
        · simp [g_zero h]
        · simp [g_zero (by linarith : δ - x ≤ 0)]
      simp [this]
  · intro h
    have h1 := h (δ / 2)
    have : 0 < g (δ / 2) * (g (δ / 2) * g (δ - δ / 2)) :=
      mul_pos (g_pos (by linarith)) (mul_pos (g_pos (by linarith)) (g_pos (by linarith)))
    simp only at h1
    linarith

end T354

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_354045.main) := by
  intro h
  obtain ⟨p, ε, hε, H⟩ := h T354.g T354.g_smooth
  obtain ⟨δ, hδ0, hδ1, hcl⟩ := T354.close p ε hε
  obtain ⟨u, hu, hub, hua⟩ := T354.witness δ hδ0 hδ1
  have key := H (T354.bb δ) (T354.bb_smooth δ)
    (fun x hx => T354.bb_eq_outside δ x hx) hcl
    (fun v hv => ⟨hv.1, T354.ker_sub δ hδ0 v hv.2⟩)
  have hmem : u ∈ OMA.S_mo_354045.sectionKernel (T354.bb δ) := ⟨hu, hub⟩
  rw [← key] at hmem
  exact hua hmem.2
