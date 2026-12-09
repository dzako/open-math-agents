import OMAStatements.S_oeis_a117231

namespace A117231

open Finset

theorem fd_zero (N : ℕ) :
    ∑ p ∈ antidiagonal (N + 2), ((N + 2).choose p.2 : ℝ) * (-1) ^ p.1 * (p.2 : ℝ) ^ (N + 1) = 0 := by
  have h := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℝ) (j := N + 1) (n := N + 2) (by omega)) 0
  rw [fwdDiff_iter_eq_sum_shift] at h
  rw [← Nat.sum_antidiagonal_swap, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Pi.zero_apply] at h
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro k hk
  simp only [Prod.swap_prod_mk, zsmul_eq_mul, nsmul_eq_mul, zero_add, mul_one]
  push_cast
  ring

theorem abel (N : ℕ) : ∀ y : ℝ, ∑ p ∈ antidiagonal (N + 1),
    ((N + 1).choose p.2 : ℝ) * ((p.2 : ℝ) ^ p.2 / p.2) * (y - p.2) ^ p.1 = (N + 1) * y ^ N := by
  induction N with
  | zero => intro y; simp [Nat.sum_antidiagonal_succ]
  | succ N ih =>
    set f : ℝ → ℝ := fun y => ∑ p ∈ antidiagonal (N + 2),
      ((N + 2).choose p.2 : ℝ) * ((p.2 : ℝ) ^ p.2 / p.2) * (y - p.2) ^ p.1
        - ((N : ℝ) + 2) * y ^ (N + 1) with hf
    have hderiv : ∀ y, HasDerivAt f 0 y := by
      intro y
      have h1 : HasDerivAt (fun y => ∑ p ∈ antidiagonal (N + 2),
          ((N + 2).choose p.2 : ℝ) * ((p.2 : ℝ) ^ p.2 / p.2) * (y - p.2) ^ p.1)
          (∑ p ∈ antidiagonal (N + 2), ((N + 2).choose p.2 : ℝ) * ((p.2 : ℝ) ^ p.2 / p.2) *
            ((p.1 : ℝ) * (y - p.2) ^ (p.1 - 1))) y := by
        apply HasDerivAt.fun_sum
        intro p _
        have := ((hasDerivAt_id y).sub_const (p.2 : ℝ)).pow p.1
        simpa using this.const_mul (((N + 2).choose p.2 : ℝ) * ((p.2 : ℝ) ^ p.2 / p.2))
      have h2 : HasDerivAt (fun y : ℝ => ((N : ℝ) + 2) * y ^ (N + 1))
          (((N : ℝ) + 2) * (((N + 1 : ℕ) : ℝ) * y ^ N)) y := by
        simpa using (hasDerivAt_pow (N + 1) y).const_mul ((N : ℝ) + 2)
      have h3 := h1.sub h2
      refine HasDerivAt.congr_deriv h3 ?_
      rw [Nat.sum_antidiagonal_succ]
      have key : ∑ p ∈ antidiagonal (N + 1), ((N + 1 + 1).choose (p.1 + 1, p.2).2 : ℝ) *
          (((p.1 + 1, p.2).2 : ℝ) ^ (p.1 + 1, p.2).2 / ((p.1 + 1, p.2).2 : ℕ)) *
          ((((p.1 + 1, p.2).1 : ℕ) : ℝ) * (y - ((p.1 + 1, p.2).2 : ℕ)) ^ ((p.1 + 1, p.2).1 - 1))
          = ((N : ℝ) + 2) * ∑ p ∈ antidiagonal (N + 1),
            ((N + 1).choose p.2 : ℝ) * ((p.2 : ℝ) ^ p.2 / p.2) * (y - p.2) ^ p.1 := by
        rw [mul_sum]
        apply sum_congr rfl
        intro p hp
        have hp' := mem_antidiagonal.mp hp
        have hc : (N + 2).choose p.2 * (p.1 + 1) = (N + 1).choose p.2 * (N + 2) := by
          rw [Nat.choose_mul_succ_eq]
          congr 1
          omega
        have hc' : ((N + 2).choose p.2 : ℝ) * ((p.1 : ℝ) + 1) =
            ((N + 1).choose p.2 : ℝ) * ((N : ℝ) + 2) := by exact_mod_cast hc
        simp only [Nat.add_sub_cancel]
        push_cast
        linear_combination ((p.2 : ℝ) ^ p.2 / p.2) * (y - p.2) ^ p.1 * hc'
      rw [key, ih y]
      simp
    have hconst : ∀ y, f y = f 0 := by
      intro y
      exact is_const_of_deriv_eq_zero (fun z => (hderiv z).differentiableAt)
        (fun z => (hderiv z).deriv) y 0
    have h0 : f 0 = 0 := by
      simp only [hf]
      have : ∑ p ∈ antidiagonal (N + 2),
          ((N + 2).choose p.2 : ℝ) * ((p.2 : ℝ) ^ p.2 / p.2) * (0 - p.2) ^ p.1 =
          ∑ p ∈ antidiagonal (N + 2), ((N + 2).choose p.2 : ℝ) * (-1) ^ p.1 * (p.2 : ℝ) ^ (N + 1) := by
        apply sum_congr rfl
        intro p hp
        have hp' := mem_antidiagonal.mp hp
        rcases Nat.eq_zero_or_pos p.2 with h | h
        · simp [h]
        · have e : p.2 + p.1 = N + 2 := by omega
          have hne : (p.2 : ℝ) ≠ 0 := by positivity
          rw [zero_sub, neg_pow]
          obtain ⟨j, hj⟩ : ∃ j, p.2 = j + 1 := ⟨p.2 - 1, by omega⟩
          rw [show (N + 1) = j + p.1 by omega, hj]
          push_cast
          rw [pow_succ, pow_add]
          field_simp
      rw [this, fd_zero]
      simp
    intro y
    have := hconst y
    rw [h0] at this
    simp only [hf] at this
    push_cast
    linarith

noncomputable def ca (n : ℕ) : ℝ := (n : ℝ) ^ n / (n * n.factorial)

theorem coef (N : ℕ) :
    ∑ p ∈ antidiagonal N, ((p.1 : ℝ) * ca p.1) * ca p.2 = ((N : ℝ) - 1) * ca N := by
  rcases N with _ | M
  · simp [ca]
  rw [Nat.sum_antidiagonal_succ]
  have hab := abel M ((M : ℝ) + 1)
  rw [Nat.sum_antidiagonal_succ] at hab
  have hM : ((M : ℝ) + 1) ≠ 0 := by positivity
  have hF : ((M + 1).factorial : ℝ) ≠ 0 := by positivity
  have key : ∑ p ∈ antidiagonal M, (((p.1 + 1, p.2).1 : ℕ) * ca (p.1 + 1, p.2).1) * ca (p.1 + 1, p.2).2
      = (∑ p ∈ antidiagonal M, ((M + 1).choose (p.1 + 1, p.2).2 : ℝ) *
        ((((p.1 + 1, p.2).2 : ℕ) : ℝ) ^ (p.1 + 1, p.2).2 / ((p.1 + 1, p.2).2 : ℕ)) *
        ((M : ℝ) + 1 - ((p.1 + 1, p.2).2 : ℕ)) ^ (p.1 + 1, p.2).1) / ((M + 1).factorial : ℝ) := by
    rw [sum_div]
    apply sum_congr rfl
    intro p hp
    have hp' := mem_antidiagonal.mp hp
    have hC : ((M + 1).choose p.2 : ℝ) * (p.2.factorial : ℝ) * ((p.1 + 1).factorial : ℝ)
        = ((M + 1).factorial : ℝ) := by
      have := Nat.choose_mul_factorial_mul_factorial (n := M + 1) (k := p.2) (by omega)
      rw [show M + 1 - p.2 = p.1 + 1 by omega] at this
      exact_mod_cast this
    have hsub : (M : ℝ) + 1 - (p.2 : ℝ) = (p.1 : ℝ) + 1 := by
      have : (p.1 : ℝ) + p.2 = M := by exact_mod_cast hp'
      linarith
    simp only
    rw [hsub]
    unfold ca
    have h1 : ((p.1 + 1).factorial : ℝ) ≠ 0 := by positivity
    have h2 : (p.2.factorial : ℝ) ≠ 0 := by positivity
    have h3 : ((M + 1).choose p.2 : ℝ) ≠ 0 := by
      have := Nat.choose_pos (n := M + 1) (k := p.2) (by omega)
      positivity
    rw [← hC]
    push_cast
    field_simp
  rw [key]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, sub_self, pow_zero, mul_one,
    Nat.cast_zero, zero_mul, zero_add] at hab ⊢
  have hS := hab
  unfold ca
  push_cast at hS ⊢
  rw [show ∑ x ∈ antidiagonal M, ((M + 1).choose x.2 : ℝ) * ((x.2 : ℝ) ^ x.2 / (x.2 : ℝ)) *
      ((M : ℝ) + 1 - (x.2 : ℝ)) ^ (x.1 + 1) = ((M : ℝ) + 1) * ((M : ℝ) + 1) ^ M
        - ((M : ℝ) + 1) ^ (M + 1) / ((M : ℝ) + 1) by linarith]
  field_simp
  ring

/-! The tree function series. -/

lemma ca_nonneg (n : ℕ) : 0 ≤ ca n := by unfold ca; positivity

lemma nca_le (n : ℕ) : (n : ℝ) * ca n ≤ Real.exp 1 ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ca]
  · have hn' : (n : ℝ) ≠ 0 := by positivity
    have : (n : ℝ) * ca n = (n : ℝ) ^ n / n.factorial := by unfold ca; field_simp
    rw [this, ← Real.exp_nat_mul, mul_one]
    exact Real.pow_div_factorial_le_exp (n : ℝ) (by positivity) n

lemma ca_le (n : ℕ) : ca n ≤ Real.exp 1 ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ca]
  · calc ca n ≤ (n : ℝ) * ca n := by
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith [ca_nonneg n]
      _ ≤ _ := nca_le n

noncomputable def ρ : ℝ := Real.exp 1 / 4

lemma ρ_nonneg : 0 ≤ ρ := by unfold ρ; positivity

lemma ρ_lt_one : ρ < 1 := by
  unfold ρ
  have := Real.exp_one_lt_d9
  rw [div_lt_one (by norm_num)]
  linarith

lemma summable_ρ : Summable (fun n : ℕ => ρ ^ n) :=
  summable_geometric_of_lt_one ρ_nonneg ρ_lt_one

lemma bound1 (n : ℕ) (u : ℂ) (hu : ‖u‖ ≤ 1 / 4) : ‖(ca n : ℂ) * u ^ n‖ ≤ ρ ^ n := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (ca_nonneg n)]
  calc ca n * ‖u‖ ^ n ≤ Real.exp 1 ^ n * (1 / 4) ^ n := by
        apply mul_le_mul (ca_le n) (pow_le_pow_left₀ (norm_nonneg _) hu n) (by positivity)
          (by positivity)
    _ = ρ ^ n := by unfold ρ; rw [← mul_pow]; ring

lemma bound2 (n : ℕ) (u : ℂ) (hu : ‖u‖ ≤ 1 / 4) : ‖((n : ℂ) * ca n) * u ^ n‖ ≤ ρ ^ n := by
  rw [norm_mul, norm_pow, show ((n : ℂ) * ca n) = (((n : ℝ) * ca n : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg (by have := ca_nonneg n; positivity)]
  calc (n : ℝ) * ca n * ‖u‖ ^ n ≤ Real.exp 1 ^ n * (1 / 4) ^ n := by
        apply mul_le_mul (nca_le n) (pow_le_pow_left₀ (norm_nonneg _) hu n) (by positivity)
          (by positivity)
    _ = ρ ^ n := by unfold ρ; rw [← mul_pow]; ring

lemma bound3 (n : ℕ) (u : ℂ) (hu : ‖u‖ ≤ 1 / 4) :
    ‖(ca n : ℂ) * ((n : ℂ) * u ^ (n - 1))‖ ≤ 4 * ρ ^ n := by
  rcases n with _ | k
  · simp
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (ca_nonneg _),
    Complex.norm_natCast, Nat.add_sub_cancel]
  calc ca (k + 1) * ((((k + 1 : ℕ)) : ℝ) * ‖u‖ ^ k)
      = (((k + 1 : ℕ) : ℝ) * ca (k + 1)) * ‖u‖ ^ k := by ring
    _ ≤ Real.exp 1 ^ (k + 1) * (1 / 4) ^ k := by
        apply mul_le_mul (nca_le _) (pow_le_pow_left₀ (norm_nonneg _) hu k) (by positivity)
          (by positivity)
    _ = 4 * ρ ^ (k + 1) := by unfold ρ; field_simp; ring

noncomputable def T (u : ℂ) : ℂ := ∑' n, (ca n : ℂ) * u ^ n
noncomputable def T' (u : ℂ) : ℂ := ∑' n, (ca n : ℂ) * ((n : ℂ) * u ^ (n - 1))

lemma hasDerivAt_T (u : ℂ) (hu : u ∈ Metric.ball (0 : ℂ) (1 / 4)) : HasDerivAt T (T' u) u := by
  have hb : ∀ y ∈ Metric.ball (0 : ℂ) (1 / 4), ‖y‖ ≤ 1 / 4 := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    exact hy.le
  exact hasDerivAt_tsum_of_isPreconnected (summable_ρ.mul_left 4) Metric.isOpen_ball
    (convex_ball _ _).isPreconnected
    (fun n y _ => (hasDerivAt_pow n y).const_mul _)
    (fun n y hy => bound3 n y (hb y hy)) (Metric.mem_ball_self (by norm_num))
    (Summable.of_norm_bounded summable_ρ (fun n => bound1 n 0 (by simp))) hu

lemma T_zero : T 0 = 0 := by
  unfold T
  rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
  simp [ca]

lemma T'_zero : T' 0 = 1 := by
  unfold T'
  rw [tsum_eq_single 1 (fun n hn => by
    rcases n with _ | k
    · simp
    · have : k ≠ 0 := by omega
      simp [this])]
  simp [ca]

lemma ode (u : ℂ) (hu : ‖u‖ ≤ 1 / 4) : u * T' u * (1 - T u) = T u := by
  have hU : u * T' u = ∑' n : ℕ, ((n : ℂ) * ca n) * u ^ n := by
    unfold T'
    rw [← tsum_mul_left]
    congr 1
    ext n
    rcases n with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]
      push_cast
      ring
  have s1 : Summable (fun n => ‖(ca n : ℂ) * u ^ n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => bound1 n u hu) summable_ρ
  have s2 : Summable (fun n : ℕ => ‖((n : ℂ) * ca n) * u ^ n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => bound2 n u hu) summable_ρ
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm s2 s1
  have hcoef : ∀ N : ℕ, ∑ kl ∈ antidiagonal N, ((kl.1 : ℂ) * ca kl.1 * u ^ kl.1) * (ca kl.2 * u ^ kl.2)
      = ((N : ℂ) * ca N) * u ^ N - (ca N : ℂ) * u ^ N := by
    intro N
    have : ∑ kl ∈ antidiagonal N, ((kl.1 : ℂ) * ca kl.1 * u ^ kl.1) * (ca kl.2 * u ^ kl.2)
        = (((∑ kl ∈ antidiagonal N, ((kl.1 : ℝ) * ca kl.1) * ca kl.2 : ℝ)) : ℂ) * u ^ N := by
      push_cast
      rw [sum_mul]
      apply sum_congr rfl
      intro kl hkl
      rw [← mem_antidiagonal.mp hkl, pow_add]
      ring
    rw [this, coef]
    push_cast
    ring
  have hsub : ∑' N : ℕ, (((N : ℂ) * ca N) * u ^ N - (ca N : ℂ) * u ^ N)
      = (∑' N : ℕ, ((N : ℂ) * ca N) * u ^ N) - ∑' N : ℕ, (ca N : ℂ) * u ^ N :=
    (s2.of_norm).tsum_sub (s1.of_norm)
  have : (u * T' u) * T u = u * T' u - T u := by
    rw [hU]
    unfold T
    rw [hprod]
    simp_rw [hcoef]
    exact hsub
  linear_combination -this


open Filter Topology

lemma mem_ball_quarter {u : ℂ} (hu : ‖u‖ < 1 / 4) : u ∈ Metric.ball (0 : ℂ) (1 / 4) := by
  rwa [Metric.mem_ball, dist_zero_right]

theorem tree_eq (u₀ : ℂ) (hu₀ : ‖u₀‖ < 1 / 4) : T u₀ * Complex.exp (-T u₀) = u₀ := by
  set H : ℂ → ℂ := fun u => T u * Complex.exp (-T u) with hHdef
  have hH : ∀ u : ℂ, ‖u‖ < 1 / 4 →
      HasDerivAt H (T' u * (1 - T u) * Complex.exp (-T u)) u := by
    intro u hu
    have h1 := hasDerivAt_T u (mem_ball_quarter hu)
    have h2 := (h1.neg).cexp
    exact (h1.mul h2).congr_deriv (by simp only [Pi.neg_apply]; ring)
  have hHu : ∀ u : ℂ, ‖u‖ < 1 / 4 → u * (T' u * (1 - T u) * Complex.exp (-T u)) = H u := by
    intro u hu
    have := ode u hu.le
    simp only [hHdef]
    linear_combination (Complex.exp (-T u)) * this
  have hmem : ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 → ‖(s : ℂ) * u₀‖ < 1 / 4 := by
    intro s hs
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    calc s * ‖u₀‖ ≤ 1 * ‖u₀‖ := by gcongr; exact hs.2
      _ < 1 / 4 := by linarith
  have hin : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (s : ℂ) * u₀) u₀ s := by
    intro s
    simpa using ((hasDerivAt_id s).ofReal_comp).mul_const u₀
  have hg : ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 → HasDerivAt (fun s : ℝ => H ((s : ℂ) * u₀))
      ((T' ((s : ℂ) * u₀) * (1 - T ((s : ℂ) * u₀)) * Complex.exp (-T ((s : ℂ) * u₀))) * u₀) s := by
    intro s hs
    exact (hH _ (hmem s hs)).comp s (hin s)
  set φ : ℝ → ℂ := fun s => H ((s : ℂ) * u₀) / (s : ℂ) with hφ
  have hφd : ∀ s ∈ Set.Ioc (0 : ℝ) 1, HasDerivWithinAt φ ((fun _ => (0 : ℂ)) s) (Set.Ioc 0 1) s := by
    intro s hs
    have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.1.ne'
    have hden : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := by
      simpa using (hasDerivAt_id s).ofReal_comp
    have := (hg s ⟨hs.1.le, hs.2⟩).div hden hs0
    apply HasDerivAt.hasDerivWithinAt
    have e := hHu _ (hmem s ⟨hs.1.le, hs.2⟩)
    refine this.congr_deriv ?_
    rw [div_eq_zero_iff]
    left
    linear_combination e
  have hconst : ∀ s ∈ Set.Ioc (0 : ℝ) 1, φ s = φ 1 := by
    intro s hs
    have := (convex_Ioc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hφd
      (fun _ _ => by simp) hs (Set.right_mem_Ioc.mpr one_pos)
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
    exact this.symm
  have hφ1 : φ 1 = H u₀ := by simp [hφ]
  have hlim : Tendsto φ (𝓝[>] 0) (𝓝 u₀) := by
    have hd0 := hg 0 ⟨le_refl _, zero_le_one⟩
    simp only [Complex.ofReal_zero, zero_mul, T_zero, T'_zero, sub_zero, neg_zero,
      Complex.exp_zero, mul_one, one_mul] at hd0
    have := hd0.tendsto_slope_zero_right
    apply this.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [zero_add, Complex.ofReal_zero, zero_mul, hφ, hHdef, T_zero, neg_zero,
      Complex.exp_zero, mul_one, sub_zero]
    rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  have hlim2 : Tendsto φ (𝓝[>] 0) (𝓝 (H u₀)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
    rw [hconst s ⟨hs.1, hs.2.le⟩, hφ1]
  exact tendsto_nhds_unique hlim2 hlim


/-! The curve parametrization. -/

noncomputable def aa (b : ℝ) : ℝ := b * Real.sin b / Real.cos b
noncomputable def τ (b : ℝ) : ℝ := b * Real.exp (aa b) / Real.cos b

def II : Set ℝ := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)

lemma II_open : IsOpen II := isOpen_Ioo

lemma cos_pos_II {b : ℝ} (hb : b ∈ II) : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo hb

lemma bsin_nonneg {b : ℝ} (hb : b ∈ II) : 0 ≤ b * Real.sin b := by
  rcases le_or_gt 0 b with h | h
  · exact mul_nonneg h (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [hb.2, Real.pi_pos]))
  · exact mul_nonneg_of_nonpos_of_nonpos h.le
      (Real.sin_nonpos_of_nonpos_of_neg_pi_le h.le (by linarith [hb.1, Real.pi_pos]))

lemma aa_nonneg {b : ℝ} (hb : b ∈ II) : 0 ≤ aa b := by
  unfold aa
  exact div_nonneg (bsin_nonneg hb) (cos_pos_II hb).le

lemma hasDerivAt_aa {b : ℝ} (hb : b ∈ II) :
    HasDerivAt aa ((Real.sin b * Real.cos b + b) / Real.cos b ^ 2) b := by
  have hc := (cos_pos_II hb).ne'
  have := ((hasDerivAt_id' b).mul (Real.hasDerivAt_sin b)).div (Real.hasDerivAt_cos b) hc
  refine this.congr_deriv ?_
  simp only [Pi.mul_apply]
  field_simp
  linear_combination b * Real.sin_sq_add_cos_sq b

noncomputable def Dτ (b : ℝ) : ℝ :=
  Real.exp (aa b) * ((1 + b * ((Real.sin b * Real.cos b + b) / Real.cos b ^ 2)) * Real.cos b
    + b * Real.sin b) / Real.cos b ^ 2

lemma hasDerivAt_τ {b : ℝ} (hb : b ∈ II) : HasDerivAt τ (Dτ b) b := by
  have hc := (cos_pos_II hb).ne'
  have := ((hasDerivAt_id' b).mul (hasDerivAt_aa hb).exp).div (Real.hasDerivAt_cos b) hc
  refine this.congr_deriv ?_
  simp only [Pi.mul_apply]
  unfold Dτ
  ring

lemma Dτ_pos {b : ℝ} (hb : b ∈ II) : 0 < Dτ b := by
  have hc := cos_pos_II hb
  have h1 := bsin_nonneg hb
  have h2 : 0 ≤ b * ((Real.sin b * Real.cos b + b) / Real.cos b ^ 2) := by
    rw [mul_div_assoc', mul_add, ← mul_assoc]
    apply div_nonneg _ (by positivity)
    have := mul_nonneg h1 hc.le
    nlinarith [sq_nonneg b]
  unfold Dτ
  apply div_pos _ (by positivity)
  apply mul_pos (Real.exp_pos _)
  nlinarith

lemma τ_strictMonoOn : StrictMonoOn τ II := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro x hx
    exact (hasDerivAt_τ hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hasDerivAt_τ hx).deriv]
    exact Dτ_pos hx

lemma τ_neg (b : ℝ) : τ (-b) = -τ b := by
  unfold τ aa
  simp only [Real.sin_neg, Real.cos_neg]
  ring_nf

lemma τ_zero : τ 0 = 0 := by simp [τ]

lemma aa_le_τ {b : ℝ} (hb : b ∈ II) (h0 : 0 ≤ b) : aa b ≤ τ b := by
  have hc := cos_pos_II hb
  unfold τ aa
  apply div_le_div_of_nonneg_right _ hc.le
  have h1 : Real.sin b ≤ 1 := Real.sin_le_one b
  have h2 : 1 ≤ Real.exp (b * Real.sin b / Real.cos b) := by
    apply Real.one_le_exp
    exact div_nonneg (bsin_nonneg hb) hc.le
  nlinarith

lemma zero_mem_II : (0 : ℝ) ∈ II := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

lemma exists_aa_ge (L : ℝ) : ∃ b ∈ II, 0 ≤ b ∧ L ≤ aa b := by
  have h1 := Real.tendsto_tan_pi_div_two
  have hev : ∀ᶠ b in 𝓝[<] (Real.pi / 2), max L 0 ≤ Real.tan b ∧ b ∈ Set.Ioo 1 (Real.pi / 2) := by
    refine (h1.eventually_ge_atTop (max L 0)).and ?_
    exact Ioo_mem_nhdsLT (by linarith [Real.pi_gt_three])
  obtain ⟨b, hb1, hb2⟩ := hev.exists
  have hbII : b ∈ II := ⟨by linarith [Real.pi_pos, hb2.1], hb2.2⟩
  refine ⟨b, hbII, by linarith [hb2.1], ?_⟩
  have : aa b = b * Real.tan b := by unfold aa; rw [Real.tan_eq_sin_div_cos]; ring
  rw [this]
  have ht : 0 ≤ Real.tan b := le_trans (le_max_right _ _) hb1
  nlinarith [le_max_left L 0, hb2.1]

lemma τ_surj (t : ℝ) : ∃ b ∈ II, τ b = t := by
  obtain ⟨b, hb, hb0, hL⟩ := exists_aa_ge |t|
  have hτb : |t| ≤ τ b := le_trans hL (aa_le_τ hb hb0)
  have hsub : Set.Icc (-b) b ⊆ II := by
    intro x hx
    exact ⟨by linarith [hx.1, hb.2], by linarith [hx.2, hb.2]⟩
  have hcont : ContinuousOn τ (Set.Icc (-b) b) := by
    intro x hx
    exact (hasDerivAt_τ (hsub hx)).continuousAt.continuousWithinAt
  have := intermediate_value_Icc (by linarith : -b ≤ b) hcont
  have ht : t ∈ Set.Icc (τ (-b)) (τ b) := by
    rw [τ_neg]
    constructor
    · linarith [neg_abs_le t]
    · linarith [le_abs_self t]
  obtain ⟨c, hc, hτc⟩ := this ht
  exact ⟨c, hsub hc, hτc⟩

noncomputable def β (t : ℝ) : ℝ := Classical.choose (τ_surj t)

lemma β_mem (t : ℝ) : β t ∈ II := (Classical.choose_spec (τ_surj t)).1

lemma τ_β (t : ℝ) : τ (β t) = t := (Classical.choose_spec (τ_surj t)).2

lemma β_unique {t b : ℝ} (hb : b ∈ II) (h : τ b = t) : β t = b :=
  τ_strictMonoOn.injOn (β_mem t) hb (by rw [τ_β, h])

lemma β_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ β t := by
  by_contra h
  push Not at h
  have := τ_strictMonoOn (β_mem t) zero_mem_II h
  rw [τ_β, τ_zero] at this
  linarith

noncomputable def F (t : ℝ) : ℝ := aa (β t)

lemma F_nonneg (t : ℝ) : 0 ≤ F t := aa_nonneg (β_mem t)

lemma F_le {t : ℝ} (ht : 0 ≤ t) : F t ≤ t := by
  have := aa_le_τ (β_mem t) (β_nonneg ht)
  rw [τ_β] at this
  exact this

lemma β_zero : β 0 = 0 := β_unique zero_mem_II τ_zero

lemma F_zero : F 0 = 0 := by simp [F, β_zero, aa]

lemma analyticAt_aa {b : ℝ} (hb : b ∈ II) : AnalyticAt ℝ aa b := by
  have hc := (cos_pos_II hb).ne'
  unfold aa
  exact (analyticAt_id.mul Real.analyticAt_sin).div Real.analyticAt_cos hc

lemma analyticAt_τ {b : ℝ} (hb : b ∈ II) : AnalyticAt ℝ τ b := by
  have hc := (cos_pos_II hb).ne'
  have h1 : AnalyticAt ℝ (fun x => Real.exp (aa x)) b := (analyticAt_aa hb).rexp'
  exact (analyticAt_id.mul h1).div Real.analyticAt_cos hc

lemma analyticAt_β (t₀ : ℝ) : AnalyticAt ℝ β t₀ := by
  set b₀ := β t₀ with hb₀def
  have hb₀ : b₀ ∈ II := β_mem t₀
  have hτan := analyticAt_τ hb₀
  have hstrict : HasStrictDerivAt τ (Dτ b₀) b₀ := by
    have := hτan.hasStrictDerivAt
    rwa [(hasDerivAt_τ hb₀).deriv] at this
  have hs := hstrict.hasStrictFDerivAt_equiv (Dτ_pos hb₀).ne'
  set PH := HasStrictFDerivAt.toOpenPartialHomeomorph τ hs with hPH
  have hsrc : b₀ ∈ PH.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source hs
  have htgt : τ b₀ ∈ PH.target := HasStrictFDerivAt.image_mem_toOpenPartialHomeomorph_target hs
  have hcoe : (PH : ℝ → ℝ) = τ := HasStrictFDerivAt.toOpenPartialHomeomorph_coe hs
  have hτb₀ : τ b₀ = t₀ := τ_β t₀
  have hsymm0 : PH.symm (τ b₀) = b₀ := by
    have := PH.left_inv hsrc
    rwa [hcoe] at this
  have han : AnalyticAt ℝ PH.symm (τ b₀) := by
    refine PH.analyticAt_symm (i := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (Dτ b₀) (Dτ_pos hb₀).ne')) htgt ?_ ?_
    · rw [hsymm0, hcoe]; exact hτan
    · rw [hsymm0, hcoe]; exact hs.hasFDerivAt.fderiv
  rw [hτb₀] at han htgt
  apply han.congr
  have h1 : ∀ᶠ t in 𝓝 t₀, t ∈ PH.target := PH.open_target.mem_nhds htgt
  have hca : ContinuousAt PH.symm t₀ := PH.continuousAt_symm htgt
  have hsymm0' : PH.symm t₀ = b₀ := by rw [← hτb₀]; exact hsymm0
  have h2 : ∀ᶠ t in 𝓝 t₀, PH.symm t ∈ II := by
    apply hca.preimage_mem_nhds
    rw [hsymm0']
    exact II_open.mem_nhds hb₀
  filter_upwards [h1, h2] with t ht1 ht2
  symm
  apply β_unique ht2
  have := PH.right_inv ht1
  rwa [hcoe] at this

lemma analyticAt_F (t : ℝ) : AnalyticAt ℝ F t :=
  (analyticAt_aa (β_mem t)).comp (analyticAt_β t)


/-! Matching the power series near zero. -/

lemma curve_char {A B t : ℝ} (hB : B ∈ II)
    (h : ((A : ℂ) + B * Complex.I) * Complex.exp (A + B * Complex.I) = t * Complex.I) :
    A = aa B ∧ τ B = t := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [Complex.exp_re, Complex.exp_im] at hre him
  have hc := cos_pos_II hB
  have he := Real.exp_pos A
  have h1 : A * Real.cos B = B * Real.sin B := by
    have : Real.exp A * (A * Real.cos B - B * Real.sin B) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have hA : A = aa B := by
    unfold aa
    field_simp
    linarith
  refine ⟨hA, ?_⟩
  unfold τ
  rw [← hA]
  have h2 : B = (A * Real.sin B + B * Real.cos B) * Real.cos B := by
    have := Real.sin_sq_add_cos_sq B
    linear_combination (-Real.sin B) * h1 - B * this
  rw [div_eq_iff hc.ne']
  rw [← him]
  linear_combination Real.exp A * h2

lemma negI_pow_even (m : ℕ) : (-Complex.I) ^ (2 * m) = (-1) ^ m := by
  rw [pow_mul]
  simp

lemma negI_pow_odd (m : ℕ) : (-Complex.I) ^ (2 * m + 1) = (-1) ^ m * (-Complex.I) := by
  rw [pow_succ, negI_pow_even]

theorem series_near_zero : ∀ᶠ t in 𝓝 (0 : ℝ),
    HasSum (fun k : ℕ =>
      (-1 : ℝ) ^ k * ((2 * (k + 1) : ℕ) : ℝ) ^ (2 * k + 1)
        * t ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ)) (F t) := by
  have hT0 : Tendsto (fun t : ℝ => T (-((t : ℂ) * Complex.I))) (𝓝 0) (𝓝 0) := by
    have h := (hasDerivAt_T 0 (mem_ball_quarter (by norm_num))).continuousAt
    have h2 : Tendsto (fun t : ℝ => -((t : ℂ) * Complex.I)) (𝓝 0) (𝓝 0) := by
      have : Continuous (fun t : ℝ => -((t : ℂ) * Complex.I)) := by fun_prop
      simpa using this.tendsto 0
    have := h.tendsto.comp h2
    rwa [T_zero] at this
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4),
    hT0.eventually (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with t ht hTt
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  simp only [dist_zero_right] at hTt
  set u : ℂ := -((t : ℂ) * Complex.I) with hu
  have hun : ‖u‖ < 1 / 4 := by
    rw [hu, norm_neg, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    exact ht
  have htree := tree_eq u hun
  set w : ℂ := -T u with hw
  have hwe : w * Complex.exp w = t * Complex.I := by
    rw [hw]
    linear_combination -htree
  have hwdecomp : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
  have hB : w.im ∈ II := by
    have h1 : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
    have h2 : ‖w‖ < 1 := by rw [hw, norm_neg]; exact hTt
    have h3 := Real.pi_gt_three
    constructor <;> linarith [abs_le.mp h1]
  rw [hwdecomp] at hwe
  obtain ⟨hA, hτ⟩ := curve_char hB hwe
  have hFt : F t = w.re := by
    unfold F
    rw [β_unique hB hτ, hA]
  rw [hFt]
  -- the series for `T u`
  have hsum : HasSum (fun n : ℕ => (ca n : ℂ) * u ^ n) (T u) :=
    (Summable.of_norm_bounded summable_ρ (fun n => bound1 n u hun.le)).hasSum
  have hsum2 := (Complex.hasSum_re hsum.neg)
  rw [← hw] at hsum2
  have hf : ∀ n : ℕ, (-((ca n : ℂ) * u ^ n)).re = -(ca n * t ^ n * ((-Complex.I) ^ n).re) := by
    intro n
    rw [hu, show -((t : ℂ) * Complex.I) = (-Complex.I) * (t : ℂ) by ring, mul_pow,
      ← Complex.ofReal_pow, show (ca n : ℂ) * ((-Complex.I) ^ n * ((t ^ n : ℝ) : ℂ))
        = ((ca n * t ^ n : ℝ) : ℂ) * (-Complex.I) ^ n by push_cast; ring,
      Complex.neg_re, Complex.re_ofReal_mul]
  have hinj : Function.Injective (fun k : ℕ => 2 * (k + 1)) := by
    intro a b h
    simp only at h
    omega
  rw [← hinj.hasSum_iff] at hsum2
  · convert hsum2 using 1
    ext k
    simp only [Function.comp_apply]
    rw [hf, show 2 * (k + 1) = 2 * (k + 1) from rfl, negI_pow_even]
    unfold ca
    have hk : ((2 * (k + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, pow_succ (((2 * k + 1 + 1 : ℕ) : ℝ))]
    push_cast
    rw [show ((-1 : ℂ) ^ (k + 1)).re = (-1 : ℝ) ^ (k + 1) by
      rw [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_pow, Complex.ofReal_re]]
    have hk' : (2 * (k : ℝ) + 1 + 1) ≠ 0 := by positivity
    field_simp
    ring
  · intro n hn
    rw [hf]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases m with _ | m
      · simp [ca]
      · exact absurd ⟨m, rfl⟩ hn
    · rw [negI_pow_odd]
      have : ((-1 : ℂ) ^ m) = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.re_ofReal_mul]
      simp


/-! The contour argument, through a primitive of an entire function. -/

noncomputable def gg (w : ℂ) : ℂ := Complex.exp (Complex.I * w * Complex.exp w)

lemma gg_differentiable : Differentiable ℂ gg := by unfold gg; fun_prop

lemma hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun x => (f x).re) f'.re x := by
  have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
  exact this

lemma gg_ofReal_re (r : ℝ) : (gg r).re = Real.cos (r * Real.exp r) := by
  unfold gg
  rw [show Complex.I * (r : ℂ) * Complex.exp r = ((r * Real.exp r : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.exp_ofReal_mul_I_re _

lemma cos_int (G : ℂ → ℂ) (hG : ∀ z, HasDerivAt G (gg z) z) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ x in ε..1, Real.cos (Real.log x / x) / x = (G ((-Real.log ε : ℝ) : ℂ)).re - (G 0).re := by
  have hd : ∀ x ∈ Set.uIcc ε 1, HasDerivAt (fun x => -(G ((-Real.log x : ℝ) : ℂ)).re)
      (Real.cos (Real.log x / x) / x) x := by
    intro x hx
    rw [Set.uIcc_of_le hε1] at hx
    have hx0 : 0 < x := lt_of_lt_of_le hε hx.1
    have h1 : HasDerivAt (fun x : ℝ => ((-Real.log x : ℝ) : ℂ)) ((-x⁻¹ : ℝ) : ℂ) x :=
      ((Real.hasDerivAt_log hx0.ne').neg).ofReal_comp
    have h2 := hasDerivAt_re ((hG ((-Real.log x : ℝ) : ℂ)).comp x h1)
    have h3 := h2.neg
    refine h3.congr_deriv ?_
    rw [show ((gg ((-Real.log x : ℝ) : ℂ)) * ((-x⁻¹ : ℝ) : ℂ))
        = ((-x⁻¹ : ℝ) : ℂ) * gg ((-Real.log x : ℝ) : ℂ) by ring, Complex.re_ofReal_mul,
      gg_ofReal_re, Real.exp_neg, Real.exp_log hx0]
    have : Real.cos (-Real.log x * x⁻¹) = Real.cos (Real.log x / x) := by
      rw [← Real.cos_neg]; ring_nf
    rw [this]
    field_simp
  have hint : IntervalIntegrable (fun x => Real.cos (Real.log x / x) / x)
      MeasureTheory.volume ε 1 := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    rw [Set.uIcc_of_le hε1] at hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le hε hx.1).ne'
    apply ContinuousAt.continuousWithinAt
    exact ((Real.continuous_cos.continuousAt).comp
      ((Real.continuousAt_log hx0).div continuousAt_id hx0)).div continuousAt_id hx0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp only [Real.log_one, neg_zero, Complex.ofReal_zero]
  ring

lemma curve_eq {b : ℝ} (hb : b ∈ II) :
    ((aa b : ℂ) + b * Complex.I) * Complex.exp (aa b + b * Complex.I) = τ b * Complex.I := by
  have hc := cos_pos_II hb
  have h1 : aa b * Real.cos b = b * Real.sin b := by unfold aa; field_simp
  apply Complex.ext
  · simp [Complex.exp_re, Complex.exp_im]
    linear_combination Real.exp (aa b) * h1
  · simp [Complex.exp_re, Complex.exp_im]
    unfold τ
    rw [eq_div_iff hc.ne']
    have := Real.sin_sq_add_cos_sq b
    linear_combination Real.exp (aa b) * Real.sin b * h1 + b * Real.exp (aa b) * this

lemma F_continuous : Continuous F :=
  continuous_iff_continuousAt.mpr (fun t => (analyticAt_F t).continuousAt)

lemma borel_int (G : ℂ → ℂ) (hG : ∀ z, HasDerivAt G (gg z) z) {R : ℝ} (hR : 0 ≤ R) :
    ∫ t in (0 : ℝ)..R, Real.exp (-t) * F t
      = (G ((F R : ℂ) + (β R : ℂ) * Complex.I)).re - Real.exp (-R) * F R - (G 0).re := by
  set ω : ℝ → ℂ := fun t => (F t : ℂ) + (β t : ℂ) * Complex.I with hω
  have hωe : ∀ t, gg (ω t) = (Real.exp (-t) : ℂ) := by
    intro t
    have h := curve_eq (β_mem t)
    rw [τ_β] at h
    have h2 : Complex.I * ω t * Complex.exp (ω t) = -(t : ℂ) := by
      simp only [hω, F]
      rw [mul_assoc, h]
      ring_nf
      rw [Complex.I_sq]
      ring
    unfold gg
    rw [h2]
    push_cast
    rfl
  have hωd : ∀ t, HasDerivAt ω (((deriv F t : ℝ) : ℂ) + ((deriv β t : ℝ) : ℂ) * Complex.I) t := by
    intro t
    exact ((analyticAt_F t).differentiableAt.hasDerivAt.ofReal_comp).add
      (((analyticAt_β t).differentiableAt.hasDerivAt.ofReal_comp).mul_const Complex.I)
  have hd : ∀ t ∈ Set.uIcc 0 R, HasDerivAt (fun t => (G (ω t)).re - Real.exp (-t) * F t)
      (Real.exp (-t) * F t) t := by
    intro t _
    have h1 := hasDerivAt_re ((hG (ω t)).comp t (hωd t))
    have h2 : HasDerivAt (fun t => Real.exp (-t) * F t)
        (-Real.exp (-t) * F t + Real.exp (-t) * deriv F t) t := by
      have := ((hasDerivAt_neg t).exp).mul (analyticAt_F t).differentiableAt.hasDerivAt
      refine this.congr_deriv ?_
      ring
    refine (h1.sub h2).congr_deriv ?_
    rw [hωe t, Complex.re_ofReal_mul]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one]
    ring
  have hcont : Continuous (fun t => Real.exp (-t) * F t) := by
    have := F_continuous
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
  simp [hω, F_zero, β_zero]

lemma vertical (G : ℂ → ℂ) (hG : ∀ z, HasDerivAt G (gg z) z) {L B : ℝ} (hL : 1 ≤ L)
    (hB0 : 0 ≤ B) (hB1 : B ≤ Real.pi / 2) :
    |(G ((L : ℂ) + (B : ℂ) * Complex.I)).re - (G (L : ℂ)).re| ≤ Real.pi / 2 * Real.exp (-L) := by
  set c := 2 / Real.pi * Real.exp L with hc
  have hcpos : 0 < c := by have := Real.pi_pos; positivity
  have hV : ∀ y : ℝ, HasDerivAt (fun y : ℝ => (G ((L : ℂ) + (y : ℂ) * Complex.I)).re)
      ((gg ((L : ℂ) + (y : ℂ) * Complex.I) * Complex.I).re) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => (L : ℂ) + (y : ℂ) * Complex.I) Complex.I y := by
      simpa using (((hasDerivAt_id y).ofReal_comp).mul_const Complex.I).const_add (L : ℂ)
    exact hasDerivAt_re ((hG _).comp y h1)
  have hcontV : Continuous (fun y : ℝ => (gg ((L : ℂ) + (y : ℂ) * Complex.I) * Complex.I).re) := by
    unfold gg; fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := B)
    (fun y _ => hV y) (hcontV.intervalIntegrable _ _)
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hftc
  rw [← hftc]
  have hbound : ∀ y ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      ‖(gg ((L : ℂ) + (y : ℂ) * Complex.I) * Complex.I).re‖ ≤ Real.exp (-(c * y)) := by
    intro y hy
    rw [Real.norm_eq_abs]
    refine le_trans (Complex.abs_re_le_norm _) ?_
    rw [norm_mul, Complex.norm_I, mul_one]
    unfold gg
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : (Complex.I * ((L : ℂ) + (y : ℂ) * Complex.I) *
        Complex.exp ((L : ℂ) + (y : ℂ) * Complex.I)).re
        = -(Real.exp L * (L * Real.sin y + y * Real.cos y)) := by
      simp [Complex.exp_re, Complex.exp_im]
      ring
    rw [hre]
    have hs := Real.mul_le_sin hy.1 hy.2
    have hcos : 0 ≤ Real.cos y :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hy.1], hy.2⟩
    have hpi : 0 < 2 / Real.pi := by have := Real.pi_pos; positivity
    have hsin : 0 ≤ Real.sin y := le_trans (mul_nonneg hpi.le hy.1) hs
    have he := Real.exp_pos L
    have key : 2 / Real.pi * y ≤ L * Real.sin y + y * Real.cos y := by
      nlinarith [mul_nonneg hy.1 hcos, mul_nonneg (sub_nonneg.mpr hL) hsin]
    have := mul_le_mul_of_nonneg_left key he.le
    rw [hc]
    nlinarith
  have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) hB0
    (MeasureTheory.ae_of_all _ (fun y hy => hbound y ⟨hy.1.le, le_trans hy.2 hB1⟩))
    ((by fun_prop : Continuous (fun y : ℝ => Real.exp (-(c * y)))).intervalIntegrable 0 B)
  have hE : ∫ y in (0 : ℝ)..B, Real.exp (-(c * y)) = (1 - Real.exp (-(c * B))) / c := by
    have hd : ∀ y ∈ Set.uIcc 0 B, HasDerivAt (fun y => -Real.exp (-(c * y)) / c)
        (Real.exp (-(c * y))) y := by
      intro y _
      have := ((((hasDerivAt_id y).const_mul c).neg).exp).neg.div_const c
      refine this.congr_deriv ?_
      field_simp
      simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous (fun y : ℝ => Real.exp (-(c * y)))).intervalIntegrable 0 B)]
    simp
    field_simp
    ring
  rw [hE, Real.norm_eq_abs] at h1
  refine le_trans h1 ?_
  have hpos := Real.exp_pos (-(c * B))
  calc (1 - Real.exp (-(c * B))) / c ≤ 1 / c := by
        apply div_le_div_of_nonneg_right _ hcpos.le; linarith
    _ = Real.pi / 2 * Real.exp (-L) := by
        rw [hc, Real.exp_neg]
        have := Real.pi_pos
        field_simp

lemma borel_integrable : MeasureTheory.IntegrableOn (fun t => Real.exp (-t) * F t) (Set.Ioi 0) := by
  have hG := Real.GammaIntegral_convergent (s := 2) (by norm_num)
  refine hG.mono' ?_ ?_
  · have := F_continuous
    exact (by fun_prop : Continuous (fun t => Real.exp (-t) * F t)).aestronglyMeasurable
  · refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi ?_
    intro t ht
    have ht0 : 0 < t := ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (F_nonneg t))]
    norm_num
    exact mul_le_mul_of_nonneg_left (F_le ht0.le) (Real.exp_pos _).le

end A117231

open A117231 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a117231.main := by
  obtain ⟨G, hG⟩ := gg_differentiable.isExactOn_univ
  have hG' : ∀ z, HasDerivAt G (gg z) z := fun z => hG z (Set.mem_univ z)
  set S := ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * F t with hS
  have hBorel : Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, Real.exp (-t) * F t) atTop (𝓝 S) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 borel_integrable tendsto_id
  refine ⟨F, S, fun t _ => analyticAt_F t, series_near_zero, hBorel, ?_⟩
  have hRex : ∀ L : ℝ, ∃ R : ℝ, 1 ≤ L → (F R = L ∧ L ≤ R) := by
    intro L
    by_cases hL : 1 ≤ L
    · obtain ⟨b, hb, hb0, hLb⟩ := exists_aa_ge L
      have hFt : F (τ b) = aa b := by unfold F; rw [β_unique hb rfl]
      have ht0 : 0 ≤ τ b := le_trans (le_trans (by linarith) hLb) (aa_le_τ hb hb0)
      have := intermediate_value_Icc ht0 F_continuous.continuousOn
      rw [F_zero, hFt] at this
      obtain ⟨R, hR, hFR⟩ := this ⟨by linarith, hLb⟩
      exact ⟨R, fun _ => ⟨hFR, hFR ▸ F_le hR.1⟩⟩
    · exact ⟨0, fun h => absurd h hL⟩
  choose R hR using hRex
  have hRtend : Tendsto R atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop 1] with L hL
    exact (hR L hL).2
  have hA : Tendsto (fun L : ℝ => (G (L : ℂ)).re - (G 0).re) atTop (𝓝 S) := by
    have h1 := hBorel.comp hRtend
    have h2 : Tendsto (fun L : ℝ => Real.exp (-(R L)) * L) atTop (𝓝 0) := by
      have hlim := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      apply squeeze_zero' ?_ ?_ hlim
      · filter_upwards [eventually_ge_atTop 1] with L hL
        have := Real.exp_pos (-(R L))
        positivity
      · filter_upwards [eventually_ge_atTop 1] with L hL
        simp only [pow_one]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [(hR L hL).2]))
          (by linarith)
    have h3 : Tendsto (fun L : ℝ => (G (L : ℂ)).re
        - (G ((L : ℂ) + (β (R L) : ℂ) * Complex.I)).re) atTop (𝓝 0) := by
      have hlim : Tendsto (fun L : ℝ => Real.pi / 2 * Real.exp (-L)) atTop (𝓝 0) := by
        have := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (Real.pi / 2)
        simpa using this
      apply squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_ge_atTop 1] with L hL
      rw [Real.norm_eq_abs, abs_sub_comm]
      have hR0 : 0 ≤ R L := by linarith [(hR L hL).2]
      exact vertical G hG' hL (β_nonneg hR0) (β_mem (R L)).2.le
    have h4 := (h1.add h2).add h3
    rw [add_zero, add_zero] at h4
    apply h4.congr'
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hR0 : 0 ≤ R L := by linarith [(hR L hL).2]
    simp only [Function.comp_apply]
    rw [borel_int G hG' hR0, (hR L hL).1]
    ring
  have hlog : Tendsto (fun ε : ℝ => -Real.log ε) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have := hA.comp hlog
  apply this.congr'
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
  simp only [Function.comp_apply]
  rw [cos_int G hG' hε.1 hε.2.le]
