import OMAStatements.S_arxiv_2004_06937
import Mathlib

-- Disproof: the equivalence fails because QuantumComplete holds while ClassicalComplete fails.
-- Classical: with y = 0 and zeta = -1 the path x = t, xi = 1/(1 - cos t), z = sin t/(cos t - 1)
-- solves the equations on (0, 1) and xi blows up as t -> 0+, so it has no global extension.
-- Quantum: for y in (0, 2 pi), c = 2 - cos y > 1; for each m the recurrence in n is a Jacobi
-- equation; its real part forces the sum of n^2 |u_n|^2 to converge, and the imaginary part
-- (a Green identity) gives eps times the partial sums of |u_n|^2 = -b_N Im(conj u_N u_(N+1)) -> 0.

namespace OMA.P2004
open Complex Filter Topology

lemma core (c μ ε : ℝ) (hc : 1 < c) (hε : ε ≠ 0) (w : ℕ → ℂ) (hw0 : w 0 = 0)
    (hs : Summable (fun n => ‖w n‖ ^ 2))
    (hrec : ∀ n : ℕ, 1 ≤ n → ((c : ℂ) * (n : ℂ) ^ 2 + (n : ℂ) * (μ : ℂ) - (ε : ℂ) * I) * w n =
      (n : ℂ) * ((n : ℂ) - 1) / 2 * w (n - 1) + (n : ℂ) * ((n : ℂ) + 1) / 2 * w (n + 1)) :
    ∀ n, w n = 0 := by
  set a : ℕ → ℝ := fun n => ‖w n‖ ^ 2 with ha
  set b : ℕ → ℝ := fun n => (n : ℝ) * ((n : ℝ) + 1) / 2 with hb
  set P : ℕ → ℂ := fun n => starRingEnd ℂ (w n) * w (n + 1) with hP
  have ha0 : ∀ n, 0 ≤ a n := fun n => by positivity
  have hb0 : ∀ n, 0 ≤ b n := fun n => by positivity
  have hkey : ∀ k : ℕ,
      (((c * ((k + 1 : ℕ) : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ) * μ) * a (k + 1) : ℝ) : ℂ) -
          ((ε * a (k + 1) : ℝ) : ℂ) * I =
        ((b k : ℝ) : ℂ) * starRingEnd ℂ (P k) + ((b (k + 1) : ℝ) : ℂ) * P (k + 1) := by
    intro k
    have h := hrec (k + 1) (by omega)
    have hn2 : starRingEnd ℂ (w (k + 1)) * w (k + 1) = ((‖w (k + 1)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']
      push_cast
      ring
    simp only [hP, hb, ha, map_mul, Complex.conj_conj, Nat.add_sub_cancel] at h hn2 ⊢
    push_cast at h hn2 ⊢
    linear_combination (starRingEnd ℂ (w (k + 1))) * h -
      ((c : ℂ) * ((k : ℂ) + 1) ^ 2 + ((k : ℂ) + 1) * (μ : ℂ) - (ε : ℂ) * I) * hn2
  have hre : ∀ k : ℕ, (c * ((k + 1 : ℕ) : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ) * μ) * a (k + 1) =
      b k * (P k).re + b (k + 1) * (P (k + 1)).re := by
    intro k
    have := congrArg Complex.re (hkey k)
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
      Complex.conj_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, sub_zero] at this
    exact this
  have him : ∀ k : ℕ, -(ε * a (k + 1)) = -(b k * (P k).im) + b (k + 1) * (P (k + 1)).im := by
    intro k
    have := congrArg Complex.im (hkey k)
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul,
      Complex.conj_im, Complex.mul_I_im, Complex.ofReal_re, zero_sub, mul_neg] at this
    exact this
  have hPn : ∀ n, ‖P n‖ ≤ (a n + a (n + 1)) / 2 := by
    intro n
    simp only [hP, ha, norm_mul, Complex.norm_conj]
    nlinarith [sq_nonneg (‖w n‖ - ‖w (n + 1)‖)]
  have hR : ∀ n, (P n).re ≤ (a n + a (n + 1)) / 2 := fun n =>
    le_trans (Complex.re_le_norm _) (hPn n)
  have hJ : ∀ n, |(P n).im| ≤ (a n + a (n + 1)) / 2 := fun n =>
    le_trans (Complex.abs_im_le_norm _) (hPn n)
  -- imaginary telescoping
  have hIm : ∀ N, ε * ∑ n ∈ Finset.range (N + 1), a n = -(b N * (P N).im) := by
    intro N
    induction N with
    | zero => simp [ha, hb, hw0]
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      linarith [him N]
  -- real telescoping
  set t : ℕ → ℝ := fun n => ((c - 1) * (n : ℝ) ^ 2 + (n : ℝ) * μ) * a n with ht
  set K : ℕ → ℝ := fun n => b n * (a (n + 1) - a n) / 2 with hK
  set D : ℕ → ℝ := fun n => b n * ((P n).re - (a n + a (n + 1)) / 2) with hD
  have hDle : ∀ n, D n ≤ 0 := fun n =>
    mul_nonpos_of_nonneg_of_nonpos (hb0 n) (by linarith [hR n])
  have hstep : ∀ k : ℕ, t (k + 1) = D k + D (k + 1) + K (k + 1) - K k := by
    intro k
    have h := hre k
    simp only [ht, hD, hK, hb] at h ⊢
    push_cast at h ⊢
    linear_combination h
  have hA : ∀ N, ∑ n ∈ Finset.range (N + 1), t n ≤ K N + D N := by
    intro N
    induction N with
    | zero => simp [ht, hK, hD, hb]
    | succ N ih =>
      rw [Finset.sum_range_succ, hstep N]
      linarith [hDle N]
  have hAK : ∀ N, ∑ n ∈ Finset.range (N + 1), t n ≤ K N := fun N => by
    linarith [hA N, hDle N]
  have hc1 : 0 < c - 1 := by linarith
  set n1 : ℕ := ⌈2 * |μ| / (c - 1)⌉₊ + 1 with hn1
  have htn : ∀ n, n1 ≤ n → (c - 1) / 2 * ((n : ℝ) ^ 2 * a n) ≤ t n := by
    intro n hn
    have h1 : 2 * |μ| / (c - 1) < n := by
      have h0 := Nat.le_ceil (2 * |μ| / (c - 1))
      have h5 : (n1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [hn1] at h5
      push_cast at h5
      linarith
    have h2 : 2 * |μ| < (c - 1) * n := by
      rw [div_lt_iff₀ hc1] at h1
      linarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h3 : (c - 1) / 2 * (n : ℝ) ^ 2 ≤ (c - 1) * (n : ℝ) ^ 2 + n * μ := by
      nlinarith [mul_nonneg hn0 (show 0 ≤ μ + |μ| by linarith [neg_abs_le μ]),
        mul_nonneg hn0 (show 0 ≤ (c - 1) * n - 2 * |μ| by linarith)]
    simp only [ht]
    nlinarith [mul_le_mul_of_nonneg_right h3 (ha0 n)]
  have htpos : ∀ n, n1 ≤ n → 0 ≤ t n := fun n hn =>
    le_trans (mul_nonneg (by linarith) (mul_nonneg (sq_nonneg _) (ha0 n))) (htn n hn)
  have htend : Tendsto a atTop (𝓝 0) := hs.tendsto_atTop_zero
  have hneg : ∀ N, n1 ≤ N → ∑ n ∈ Finset.range (N + 1), t n ≤ 0 := by
    intro N hN
    by_contra hpos
    push Not at hpos
    have hmono : ∀ M, N ≤ M →
        ∑ n ∈ Finset.range (N + 1), t n ≤ ∑ n ∈ Finset.range (M + 1), t n := by
      intro M hM
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega)
      intro i hi hi'
      simp only [Finset.mem_range, not_lt] at hi hi'
      exact htpos i (by omega)
    have hinc : ∀ M, N ≤ M → a M < a (M + 1) := by
      intro M hM
      have h1 := hAK M
      have h2 := hmono M hM
      have h3 : 0 < K M := by linarith
      simp only [hK] at h3
      by_contra hle
      push Not at hle
      have := mul_nonpos_of_nonneg_of_nonpos (hb0 M) (by linarith : a (M + 1) - a M ≤ 0)
      linarith
    have hge : ∀ j, a (N + 1) ≤ a (N + 1 + j) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have := hinc (N + 1 + j) (by omega)
        rw [← add_assoc]
        linarith
    have hpos' : 0 < a (N + 1) := lt_of_le_of_lt (ha0 N) (hinc N le_rfl)
    obtain ⟨M, hM⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hpos'))
    have h1 := hM (N + 1 + M) (by omega)
    have h2 := hge M
    linarith
  set C : ℝ := |∑ n ∈ Finset.range n1, t n| with hC
  have hsumg : Summable (fun x => t (n1 + x)) := by
    apply summable_of_sum_range_le (c := C)
    · intro x
      exact htpos _ (by omega)
    · intro M
      rcases Nat.eq_zero_or_pos M with hM | hM
      · subst hM
        simp [hC]
      · have h1 := Finset.sum_range_add t n1 M
        have h2 := hneg (n1 + M - 1) (by omega)
        rw [show n1 + M - 1 + 1 = n1 + M by omega] at h2
        have h3 := neg_abs_le (∑ n ∈ Finset.range n1, t n)
        linarith
  have hq : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * a n) atTop (𝓝 0) := by
    have hg := hsumg.tendsto_atTop_zero
    rw [← Filter.tendsto_add_atTop_iff_nat n1]
    have hg2 : Tendsto (fun x => (2 / (c - 1)) * t (n1 + x)) atTop (𝓝 0) := by
      simpa using hg.const_mul (2 / (c - 1))
    refine squeeze_zero (fun x => mul_nonneg (sq_nonneg _) (ha0 _)) (fun x => ?_) hg2
    have h := htn (x + n1) (by omega)
    rw [show n1 + x = x + n1 by omega]
    calc ((x + n1 : ℕ) : ℝ) ^ 2 * a (x + n1)
        = (2 / (c - 1)) * ((c - 1) / 2 * (((x + n1 : ℕ) : ℝ) ^ 2 * a (x + n1))) := by
          field_simp
      _ ≤ (2 / (c - 1)) * t (x + n1) := mul_le_mul_of_nonneg_left h (by positivity)
  have hq1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * a (n + 1)) atTop (𝓝 0) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hq
  have hbJ : Tendsto (fun N => b N * |(P N).im|) atTop (𝓝 0) := by
    have hsum := hq.add hq1
    rw [add_zero] at hsum
    refine squeeze_zero (fun N => mul_nonneg (hb0 N) (abs_nonneg _)) (fun N => ?_) hsum
    have h2 := mul_le_mul_of_nonneg_left (hJ N) (hb0 N)
    have hN' : (0 : ℝ) ≤ (N : ℝ) * (3 * N - 1) := by
      rcases Nat.eq_zero_or_pos N with h | h
      · subst h
        simp
      · have : (1 : ℝ) ≤ N := by exact_mod_cast h
        nlinarith
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    simp only [hb] at h2 ⊢
    push_cast
    nlinarith [mul_nonneg hN' (ha0 N), mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ N + 1)
      (by linarith : (0 : ℝ) ≤ 3 * N + 4)) (ha0 (N + 1))]
  intro n0
  have hle : ∀ N, n0 ≤ N → |ε| * a n0 ≤ b N * |(P N).im| := by
    intro N hN
    have h1 : a n0 ≤ ∑ n ∈ Finset.range (N + 1), a n :=
      Finset.single_le_sum (fun i _ => ha0 i) (Finset.mem_range.mpr (by omega))
    have h2 := congrArg abs (hIm N)
    have h3 : 0 ≤ ∑ n ∈ Finset.range (N + 1), a n := Finset.sum_nonneg (fun i _ => ha0 i)
    rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (hb0 N), abs_of_nonneg h3] at h2
    calc |ε| * a n0 ≤ |ε| * ∑ n ∈ Finset.range (N + 1), a n :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg ε)
      _ = _ := h2
  have hlim : |ε| * a n0 ≤ 0 := ge_of_tendsto hbJ (eventually_atTop.mpr ⟨n0, hle⟩)
  have ha00 : a n0 = 0 := by
    have := abs_pos.mpr hε
    nlinarith [ha0 n0]
  simpa [ha] using ha00

end OMA.P2004

namespace OMA.P2004
open Set MeasureTheory Complex Filter Topology
open OMA.S_arxiv_2004_06937

lemma cos_lt_one_of (t : ℝ) (h0 : 0 < t) (h1 : t < 2 * Real.pi) : Real.cos t < 1 := by
  have hne : Real.cos t ≠ 1 := by
    intro h
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) h1).mp h
    linarith
  exact lt_of_le_of_ne (Real.cos_le_one t) hne

noncomputable def badPath : Path where
  x := fun t => t
  y := fun _ => 0
  z := fun t => Real.sin t / (Real.cos t - 1)
  ξ := fun t => (1 - Real.cos t)⁻¹
  η := fun _ => 0
  ζ := fun _ => -1

lemma bad_integrates : Integrates badPath (Ioo 0 1) := by
  intro t ht
  have hc : Real.cos t < 1 := cos_lt_one_of t ht.1 (by linarith [ht.2, Real.pi_gt_three])
  have hne : 1 - Real.cos t ≠ 0 := by linarith
  have hne' : Real.cos t - 1 ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : 2 * coefficient (badPath.x t) (badPath.y t) * badPath.ξ t + badPath.ζ t = 1 := by
      simp only [badPath, coefficient, Real.cos_zero]
      field_simp
      ring
    rw [e]
    exact hasDerivAt_id t
  · exact hasDerivAt_const t 0
  · have h := (Real.hasDerivAt_sin t).div ((Real.hasDerivAt_cos t).sub_const 1) hne'
    refine h.congr_deriv ?_
    simp only [badPath]
    have hs := Real.sin_sq_add_cos_sq t
    field_simp
    nlinarith [hs]
  · have h1 : HasDerivAt (fun s => 1 - Real.cos s) (Real.sin t) t := by
      simpa using (Real.hasDerivAt_cos t).const_sub 1
    have h : HasDerivAt (fun s => (1 - Real.cos s)⁻¹) (-(Real.sin t) / (1 - Real.cos t) ^ 2) t :=
      h1.inv hne
    refine h.congr_deriv ?_
    simp only [badPath]
    field_simp
  · refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
    simp [badPath]
  · exact hasDerivAt_const t (-1 : ℝ)

lemma not_classical : ¬ ClassicalComplete := by
  intro h
  obtain ⟨q, hq, -, -, -, hξ, -, -⟩ := h 0 1 badPath one_pos bad_integrates
  have hd := (hq 0 (mem_univ 0)).2.2.2.1
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hd.continuousAt 1 one_pos
  set M : ℝ := |q.ξ 0| + 1 with hM
  have hM1 : 1 ≤ M := by have := abs_nonneg (q.ξ 0); linarith
  set t : ℝ := min (δ / 2) (min (1 / 2) (1 / M)) with htdef
  have ht0 : 0 < t := lt_min (by linarith) (lt_min (by norm_num) (by positivity))
  have ht2 : t ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have htM : t ≤ 1 / M := le_trans (min_le_right _ _) (min_le_right _ _)
  have htδ : t ≤ δ / 2 := min_le_left _ _
  have h1 := hball (x := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; linarith)
  have h2 : q.ξ t = (1 - Real.cos t)⁻¹ := (hξ ⟨ht0, by linarith⟩).symm
  have hcos : Real.cos t < 1 := cos_lt_one_of t ht0 (by linarith [Real.pi_gt_three])
  have hle : 1 - Real.cos t ≤ t ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  have h3 : 2 / t ^ 2 ≤ (1 - Real.cos t)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ (by positivity) (by linarith)]
    linarith
  have hMt : M * t ≤ 1 := by
    rw [le_div_iff₀ (by linarith)] at htM
    linarith
  have h4 : 2 * M ≤ 2 / t ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  rw [Real.dist_eq, h2] at h1
  have h5 := le_abs_self (q.ξ 0)
  have h6 := (abs_lt.mp h1).2
  linarith

lemma fe_zero (ε y : ℝ) (hε0 : ε ≠ 0) (v : ℤ → ℂ) (m : ℤ)
    (h : FourierEquation ε y v m 0) : v 0 = 0 := by
  have h' : ((ε : ℂ) * I) * v 0 = 0 := by
    simp only [FourierEquation] at h
    push_cast at h
    linear_combination -h
  rcases mul_eq_zero.mp h' with h1 | h1
  · exact absurd h1 (mul_ne_zero (Complex.ofReal_ne_zero.mpr hε0) Complex.I_ne_zero)
  · exact h1

lemma fe_pos (ε y : ℝ) (v : ℤ → ℂ) (m : ℤ) (k : ℕ) (hk : 1 ≤ k)
    (h : FourierEquation ε y v m k) :
    (((2 - Real.cos y : ℝ) : ℂ) * (k : ℂ) ^ 2 + (k : ℂ) * (((m : ℝ)) : ℂ) - (ε : ℂ) * I) * v k =
      (k : ℂ) * ((k : ℂ) - 1) / 2 * v ((k - 1 : ℕ) : ℤ) +
        (k : ℂ) * ((k : ℂ) + 1) / 2 * v ((k + 1 : ℕ) : ℤ) := by
  simp only [FourierEquation] at h
  rw [show (((k - 1 : ℕ) : ℤ)) = (k : ℤ) - 1 by omega,
    show (((k + 1 : ℕ) : ℤ)) = (k : ℤ) + 1 by push_cast; ring]
  push_cast at h ⊢
  linear_combination h

lemma fe_neg (ε y : ℝ) (v : ℤ → ℂ) (m : ℤ) (k : ℕ) (hk : 1 ≤ k)
    (h : FourierEquation ε y v m (-(k : ℤ))) :
    (((2 - Real.cos y : ℝ) : ℂ) * (k : ℂ) ^ 2 + (k : ℂ) * Complex.ofReal (-(m : ℝ)) - (ε : ℂ) * I) *
        v (-(k : ℤ)) =
      (k : ℂ) * ((k : ℂ) - 1) / 2 * v (-((k - 1 : ℕ) : ℤ)) +
        (k : ℂ) * ((k : ℂ) + 1) / 2 * v (-((k + 1 : ℕ) : ℤ)) := by
  simp only [FourierEquation] at h
  rw [show -(((k - 1 : ℕ) : ℤ)) = -(k : ℤ) + 1 by omega,
    show -(((k + 1 : ℕ) : ℤ)) = -(k : ℤ) - 1 by push_cast; ring]
  push_cast at h ⊢
  linear_combination h

lemma pointwise (ε y : ℝ) (hε0 : ε ≠ 0) (hc : 1 < 2 - Real.cos y) (v : ℤ → ℂ) (m : ℤ)
    (hsm : Summable (fun n : ℤ => ‖v n‖ ^ 2)) (hrec : ∀ n, FourierEquation ε y v m n) :
    ∀ n, v n = 0 := by
  have h0 := fe_zero ε y hε0 v m (hrec 0)
  have hpos : ∀ k : ℕ, v k = 0 :=
    core (2 - Real.cos y) (m : ℝ) ε hc hε0 (fun k : ℕ => v k) (by simpa using h0)
      (hsm.comp_injective Nat.cast_injective) (fun k hk => fe_pos ε y v m k hk (hrec k))
  have hinj : Function.Injective (fun k : ℕ => -(k : ℤ)) := fun a b hab => by
    simpa using hab
  have hneg : ∀ k : ℕ, v (-(k : ℤ)) = 0 :=
    core (2 - Real.cos y) (-(m : ℝ)) ε hc hε0 (fun k : ℕ => v (-(k : ℤ))) (by simpa using h0)
      (hsm.comp_injective hinj) (fun k hk => fe_neg ε y v m k hk (hrec (-(k : ℤ))))
  intro n
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact hpos k
  · obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat (le_of_lt hn)
    rw [hk]
    exact hneg k

lemma quantum : QuantumComplete := by
  intro ε u hε hsq heq
  have hε0 : ε ≠ 0 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have hmem : ∀ᵐ y ∂transverseMeasure, y ∈ Ioo 0 (2 * Real.pi) :=
    ae_restrict_mem measurableSet_Ioo
  filter_upwards [hmem, hsq.2.1, heq] with y hy hsum hrec
  have hc : 1 < 2 - Real.cos y := by linarith [cos_lt_one_of y hy.1 hy.2]
  have hsum' : Summable (fun k : ℤ × ℤ => ‖u y k.1 k.2‖ ^ 2) := hsum
  have hsm : ∀ m : ℤ, Summable (fun n : ℤ => ‖u y m n‖ ^ 2) := by
    intro m
    have := hsum'.comp_injective (Prod.mk_right_injective m)
    exact this
  have hall : ∀ m n, u y m n = 0 := fun m n =>
    pointwise ε y hε0 hc (u y m) m (hsm m) (fun n => hrec m n) n
  funext m n
  exact hall m n

end OMA.P2004

open OMA.P2004 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2004_06937.main) := by
  intro h
  exact not_classical (h.mp quantum)
