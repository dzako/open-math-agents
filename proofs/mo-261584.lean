import OMAStatements.S_mo_261584
import Mathlib

open MeasureTheory Set Filter Topology Real

namespace M261

lemma int_exp_I (m : ℤ) :
    ∫ θ in Icc (-π) π, Complex.exp (((θ : ℝ) : ℂ) * m * Complex.I) =
      if m = 0 then ((2 * π : ℝ) : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
  split_ifs with hm
  · subst hm; simp; ring
  · have hc : (m : ℂ) * Complex.I ≠ 0 := by
      apply mul_ne_zero (by exact_mod_cast hm) Complex.I_ne_zero
    have e : (fun θ : ℝ => Complex.exp ((θ : ℂ) * m * Complex.I)) =
        fun θ : ℝ => Complex.exp ((m : ℂ) * Complex.I * θ) := by
      funext θ; ring_nf
    rw [e, integral_exp_mul_complex hc]
    have h2 : Complex.exp ((m : ℂ) * Complex.I * ((π : ℝ) : ℂ)) =
        Complex.exp ((m : ℂ) * Complex.I * ((-π : ℝ) : ℂ)) := by
      have h3 : (m : ℂ) * Complex.I * ((π : ℝ) : ℂ) =
          (m : ℂ) * Complex.I * ((-π : ℝ) : ℂ) + (m : ℂ) * (2 * π * Complex.I) := by
        push_cast; ring
      rw [h3, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [h2, sub_self, zero_div]

lemma int_box (m1 m2 : ℤ) :
    ∫ θ in Icc (-π) π ×ˢ Icc (-π) π,
      Complex.exp ((((θ.1 : ℝ) : ℂ) * m1 + ((θ.2 : ℝ) : ℂ) * m2) * Complex.I) =
      if m1 = 0 ∧ m2 = 0 then ((4 * π ^ 2 : ℝ) : ℂ) else 0 := by
  have e : (fun θ : ℝ × ℝ => Complex.exp ((((θ.1 : ℝ) : ℂ) * m1 + ((θ.2 : ℝ) : ℂ) * m2) *
      Complex.I)) = fun θ => Complex.exp (((θ.1 : ℝ) : ℂ) * m1 * Complex.I) *
        Complex.exp (((θ.2 : ℝ) : ℂ) * m2 * Complex.I) := by
    funext θ; rw [← Complex.exp_add]; ring_nf
  rw [e, Measure.volume_eq_prod]
  have hp := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun x : ℝ => Complex.exp (((x : ℝ) : ℂ) * m1 * Complex.I))
    (fun y : ℝ => Complex.exp (((y : ℝ) : ℂ) * m2 * Complex.I)) (Icc (-π) π) (Icc (-π) π)
  rw [hp, int_exp_I, int_exp_I]
  by_cases h1 : m1 = 0 <;> by_cases h2 : m2 = 0 <;> simp [h1, h2]
  ring

variable {S : Type} [Fintype S]

lemma fourier2 (f g : S → ℤ) (n : ℕ) :
    (((Finset.univ.filter (fun x : Fin n → S =>
        ∑ i, f (x i) = 0 ∧ ∑ i, g (x i) = 0)).card : ℝ) : ℂ) * ((4 * π ^ 2 : ℝ) : ℂ) =
      ∫ θ in Icc (-π) π ×ˢ Icc (-π) π,
        (∑ s, Complex.exp ((((θ.1 : ℝ) : ℂ) * f s + ((θ.2 : ℝ) : ℂ) * g s) * Complex.I)) ^ n := by
  classical
  have hpow : ∀ θ : ℝ × ℝ,
      (∑ s, Complex.exp ((((θ.1 : ℝ) : ℂ) * f s + ((θ.2 : ℝ) : ℂ) * g s) * Complex.I)) ^ n =
      ∑ x : Fin n → S, Complex.exp ((((θ.1 : ℝ) : ℂ) * ((∑ i, f (x i) : ℤ) : ℂ) +
        ((θ.2 : ℝ) : ℂ) * ((∑ i, g (x i) : ℤ) : ℂ)) * Complex.I) := by
    intro θ
    rw [← Fin.prod_const, Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
  simp_rw [hpow]
  have hint : ∀ x : Fin n → S, IntegrableOn (fun θ : ℝ × ℝ =>
      Complex.exp ((((θ.1 : ℝ) : ℂ) * ((∑ i, f (x i) : ℤ) : ℂ) +
        ((θ.2 : ℝ) : ℂ) * ((∑ i, g (x i) : ℤ) : ℂ)) * Complex.I))
      (Icc (-π) π ×ˢ Icc (-π) π) := by
    intro x
    exact ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      (Continuous.continuousOn (by fun_prop))
  rw [integral_finset_sum _ (fun x _ => hint x)]
  simp_rw [int_box]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  push_cast; ring

lemma sym_sum (f g : S → ℤ) (σ : S ≃ S) (hf : ∀ s, f (σ s) = - f s) (hg : ∀ s, g (σ s) = - g s)
    (θ : ℝ × ℝ) :
    ∑ s, Complex.exp ((((θ.1 : ℝ) : ℂ) * f s + ((θ.2 : ℝ) : ℂ) * g s) * Complex.I) =
      ((∑ s, Real.cos (θ.1 * f s + θ.2 * g s) : ℝ) : ℂ) := by
  have e : ∀ s, Complex.exp ((((θ.1 : ℝ) : ℂ) * f s + ((θ.2 : ℝ) : ℂ) * g s) * Complex.I) =
      ((Real.cos (θ.1 * f s + θ.2 * g s) : ℝ) : ℂ) +
        ((Real.sin (θ.1 * f s + θ.2 * g s) : ℝ) : ℂ) * Complex.I := by
    intro s
    have : (((θ.1 : ℝ) : ℂ) * f s + ((θ.2 : ℝ) : ℂ) * g s) =
        (((θ.1 * f s + θ.2 * g s : ℝ)) : ℂ) := by push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [Finset.sum_congr rfl (fun s _ => e s)]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have hsin : ∑ s, Real.sin (θ.1 * f s + θ.2 * g s) = 0 := by
    have h1 : ∑ s, Real.sin (θ.1 * f s + θ.2 * g s) =
        ∑ s, Real.sin (θ.1 * f (σ s) + θ.2 * g (σ s)) :=
      (Fintype.sum_equiv σ _ _ (fun s => rfl)).symm
    simp only [hf, hg] at h1
    push_cast at h1
    have h2 : ∀ s, Real.sin (θ.1 * -(f s : ℝ) + θ.2 * -(g s : ℝ)) =
        - Real.sin (θ.1 * f s + θ.2 * g s) := by
      intro s; rw [← Real.sin_neg]; ring_nf
    simp only [h2, Finset.sum_neg_distrib] at h1
    linarith
  rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, hsin]; simp

lemma fourier2_real (f g : S → ℤ) (σ : S ≃ S) (hf : ∀ s, f (σ s) = - f s)
    (hg : ∀ s, g (σ s) = - g s) (n : ℕ) :
    ((Finset.univ.filter (fun x : Fin n → S =>
        ∑ i, f (x i) = 0 ∧ ∑ i, g (x i) = 0)).card : ℝ) * (4 * π ^ 2) =
      ∫ θ in Icc (-π) π ×ˢ Icc (-π) π, (∑ s, Real.cos (θ.1 * f s + θ.2 * g s)) ^ n := by
  have h := fourier2 f g n
  simp_rw [sym_sum f g σ hf hg] at h
  have h2 : ∫ θ in Icc (-π) π ×ˢ Icc (-π) π,
      ((∑ s, Real.cos (θ.1 * f s + θ.2 * g s) : ℝ) : ℂ) ^ n =
      ((∫ θ in Icc (-π) π ×ˢ Icc (-π) π, (∑ s, Real.cos (θ.1 * f s + θ.2 * g s)) ^ n : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_pow]; exact integral_ofReal
  rw [h2] at h
  exact_mod_cast h

end M261

open MeasureTheory Set Filter Topology Real

namespace M261

variable {S : Type} [Fintype S]

lemma bound2 (f g : S → ℤ) (s0 s1 s2 : S) (h0f : f s0 = 0) (h0g : g s0 = 0)
    (h1f : f s1 = 1) (h1g : g s1 = 0) (h2f : f s2 = 0) (h2g : g s2 = 1)
    (θ : ℝ × ℝ) (hθ : θ ∈ Icc (-π) π ×ˢ Icc (-π) π) :
    |(∑ s, Real.cos (θ.1 * f s + θ.2 * g s)) / Fintype.card S| ≤
      1 - 1 / (Fintype.card S * π ^ 2) * (θ.1 ^ 2 + θ.2 ^ 2) := by
  classical
  have hN : (1 : ℝ) ≤ Fintype.card S := by
    have : 0 < Fintype.card S := Fintype.card_pos_iff.2 ⟨s0⟩
    exact_mod_cast this
  have hNpos : (0 : ℝ) < Fintype.card S := by linarith
  have hs12 : s1 ≠ s2 := by intro h; rw [h, h2f] at h1f; exact absurd h1f (by norm_num)
  obtain ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ := hθ
  have habs1 : |θ.1| ≤ π := abs_le.2 ⟨h1a, h1b⟩
  have habs2 : |θ.2| ≤ π := abs_le.2 ⟨h2a, h2b⟩
  have hc1 := cos_le_one_sub_mul_cos_sq habs1
  have hc2 := cos_le_one_sub_mul_cos_sq habs2
  -- upper bound
  have hup : ∑ s, Real.cos (θ.1 * f s + θ.2 * g s) ≤
      Fintype.card S - 2 / π ^ 2 * (θ.1 ^ 2 + θ.2 ^ 2) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s1),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hs12, Finset.mem_univ s2⟩)]
    have hrest : ∑ s ∈ (Finset.univ.erase s1).erase s2, Real.cos (θ.1 * f s + θ.2 * g s) ≤
        ((Finset.univ.erase s1).erase s2).card := by
      have := Finset.sum_le_card_nsmul ((Finset.univ.erase s1).erase s2)
        (fun s => Real.cos (θ.1 * f s + θ.2 * g s)) 1 (fun s _ => Real.cos_le_one _)
      simpa using this
    have hcard : (((Finset.univ.erase s1).erase s2).card : ℝ) = Fintype.card S - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hs12, Finset.mem_univ s2⟩),
        Finset.card_erase_of_mem (Finset.mem_univ s1), Finset.card_univ]
      have : 2 ≤ Fintype.card S := by
        rw [← Finset.card_univ]
        exact Finset.one_lt_card.2 ⟨s1, Finset.mem_univ _, s2, Finset.mem_univ _, hs12⟩
      push_cast [Nat.sub_sub, this]; ring
    rw [h1f, h1g, h2f, h2g]
    push_cast
    simp only [mul_one, mul_zero, add_zero, zero_add]
    rw [hcard] at hrest
    nlinarith
  -- lower bound
  have hlow : 2 - (Fintype.card S : ℝ) ≤ ∑ s, Real.cos (θ.1 * f s + θ.2 * g s) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s0)]
    have hrest : -(((Finset.univ.erase s0).card : ℕ) : ℝ) ≤
        ∑ s ∈ Finset.univ.erase s0, Real.cos (θ.1 * f s + θ.2 * g s) := by
      have := Finset.card_nsmul_le_sum (Finset.univ.erase s0)
        (fun s => Real.cos (θ.1 * f s + θ.2 * g s)) (-1) (fun s _ => Real.neg_one_le_cos _)
      simpa using this
    rw [Finset.card_erase_of_mem (Finset.mem_univ s0), Finset.card_univ] at hrest
    have : 1 ≤ Fintype.card S := Fintype.card_pos_iff.2 ⟨s0⟩
    push_cast [this] at hrest
    rw [h0f, h0g]; simp only [Int.cast_zero, mul_zero, add_zero, Real.cos_zero]
    linarith
  have hθ2 : θ.1 ^ 2 + θ.2 ^ 2 ≤ 2 * π ^ 2 := by
    have := sq_le_sq' (abs_le.1 habs1).1 (abs_le.1 habs1).2
    have := sq_le_sq' (abs_le.1 habs2).1 (abs_le.1 habs2).2
    nlinarith
  have hpi : 0 < π ^ 2 := by positivity
  rw [abs_le]
  constructor
  · rw [le_div_iff₀ hNpos]
    have : 1 / (Fintype.card S * π ^ 2) * (θ.1 ^ 2 + θ.2 ^ 2) * Fintype.card S =
        (θ.1 ^ 2 + θ.2 ^ 2) / π ^ 2 := by field_simp
    have h3 : (θ.1 ^ 2 + θ.2 ^ 2) / π ^ 2 ≤ 2 := by rw [div_le_iff₀ hpi]; linarith
    nlinarith
  · rw [div_le_iff₀ hNpos]
    have : 1 / (Fintype.card S * π ^ 2) * (θ.1 ^ 2 + θ.2 ^ 2) * Fintype.card S =
        (θ.1 ^ 2 + θ.2 ^ 2) / π ^ 2 := by field_simp
    have h4 : 2 / π ^ 2 * (θ.1 ^ 2 + θ.2 ^ 2) = 2 * ((θ.1 ^ 2 + θ.2 ^ 2) / π ^ 2) := by ring
    have h5 : 0 ≤ (θ.1 ^ 2 + θ.2 ^ 2) / π ^ 2 := by positivity
    nlinarith

lemma bound1 (f : S → ℤ) (s0 s1 : S) (h0f : f s0 = 0) (h1f : f s1 = 1)
    (θ : ℝ) (hθ : θ ∈ Icc (-π) π) :
    |(∑ s, Real.cos (θ * f s)) / Fintype.card S| ≤
      1 - 1 / (Fintype.card S * π ^ 2) * θ ^ 2 := by
  classical
  have hN : (1 : ℝ) ≤ Fintype.card S := by
    have : 0 < Fintype.card S := Fintype.card_pos_iff.2 ⟨s0⟩
    exact_mod_cast this
  have hNpos : (0 : ℝ) < Fintype.card S := by linarith
  obtain ⟨h1a, h1b⟩ := hθ
  have habs1 : |θ| ≤ π := abs_le.2 ⟨h1a, h1b⟩
  have hc1 := cos_le_one_sub_mul_cos_sq habs1
  have hup : ∑ s, Real.cos (θ * f s) ≤ Fintype.card S - 2 / π ^ 2 * θ ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s1)]
    have hrest : ∑ s ∈ Finset.univ.erase s1, Real.cos (θ * f s) ≤
        ((Finset.univ.erase s1).card : ℝ) := by
      have := Finset.sum_le_card_nsmul (Finset.univ.erase s1)
        (fun s => Real.cos (θ * f s)) 1 (fun s _ => Real.cos_le_one _)
      simpa using this
    rw [Finset.card_erase_of_mem (Finset.mem_univ s1), Finset.card_univ] at hrest
    have : 1 ≤ Fintype.card S := Fintype.card_pos_iff.2 ⟨s0⟩
    push_cast [this] at hrest
    rw [h1f]; push_cast; simp only [mul_one]
    linarith
  have hlow : 2 - (Fintype.card S : ℝ) ≤ ∑ s, Real.cos (θ * f s) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s0)]
    have hrest : -(((Finset.univ.erase s0).card : ℕ) : ℝ) ≤
        ∑ s ∈ Finset.univ.erase s0, Real.cos (θ * f s) := by
      have := Finset.card_nsmul_le_sum (Finset.univ.erase s0)
        (fun s => Real.cos (θ * f s)) (-1) (fun s _ => Real.neg_one_le_cos _)
      simpa using this
    rw [Finset.card_erase_of_mem (Finset.mem_univ s0), Finset.card_univ] at hrest
    have : 1 ≤ Fintype.card S := Fintype.card_pos_iff.2 ⟨s0⟩
    push_cast [this] at hrest
    rw [h0f]; simp only [Int.cast_zero, mul_zero, Real.cos_zero]
    linarith
  have hθ2 : θ ^ 2 ≤ π ^ 2 := sq_le_sq' (abs_le.1 habs1).1 (abs_le.1 habs1).2
  have hpi : 0 < π ^ 2 := by positivity
  have h3 : θ ^ 2 / π ^ 2 ≤ 1 := by rw [div_le_iff₀ hpi]; linarith
  have h5 : 0 ≤ θ ^ 2 / π ^ 2 := by positivity
  have e1 : 1 / (Fintype.card S * π ^ 2) * θ ^ 2 * Fintype.card S = θ ^ 2 / π ^ 2 := by
    field_simp
  rw [abs_le]
  constructor
  · rw [le_div_iff₀ hNpos]
    nlinarith
  · rw [div_le_iff₀ hNpos]
    have h4 : 2 / π ^ 2 * θ ^ 2 = 2 * (θ ^ 2 / π ^ 2) := by ring
    nlinarith

end M261

open MeasureTheory Set Filter Topology Real

namespace M261

lemma cos_lim (y : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * (Real.cos (y / √n) - 1)) atTop (𝓝 (-(y ^ 2 / 2))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _)) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (5 / 96 * y ^ 4))
  filter_upwards [eventually_ge_atTop (⌈y ^ 2⌉₊ + 1)] with n hn
  have hn1 : (1 : ℝ) ≤ n := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hy : y ^ 2 ≤ n := by
    have h1 : y ^ 2 ≤ (⌈y ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈y ^ 2⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈y ^ 2⌉₊ ≤ n)
    linarith
  have hnpos : (0 : ℝ) < n := by linarith
  have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hnpos.le
  have hsqpos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnpos
  have hz : |y / √n| ≤ 1 := by
    rw [abs_div, abs_of_pos hsqpos, div_le_one hsqpos]
    exact Real.abs_le_sqrt hy
  have hb := Real.cos_bound hz
  have e : (n : ℝ) * (Real.cos (y / √n) - 1) - -(y ^ 2 / 2) =
      n * (Real.cos (y / √n) - (1 - (y / √n) ^ 2 / 2)) := by
    rw [div_pow, hsq]; field_simp; ring
  rw [Real.norm_eq_abs, e, abs_mul, abs_of_nonneg hnpos.le]
  have h4 : |y / √n| ^ 4 = y ^ 4 / n ^ 2 := by
    rw [abs_div, abs_of_pos hsqpos, div_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul,
      hsq, sq_abs]
    ring
  calc (n : ℝ) * |Real.cos (y / √n) - (1 - (y / √n) ^ 2 / 2)|
      ≤ n * (|y / √n| ^ 4 * (5 / 96)) := mul_le_mul_of_nonneg_left hb hnpos.le
    _ = 5 / 96 * y ^ 4 / n := by rw [h4]; field_simp

variable {S : Type} [Fintype S]

lemma avg_lim (y : S → ℝ) (hS : 0 < Fintype.card S) :
    Tendsto (fun n : ℕ => ((∑ s, Real.cos (y s / √n)) / Fintype.card S) ^ n) atTop
      (𝓝 (Real.exp (-(∑ s, y s ^ 2) / (2 * Fintype.card S)))) := by
  have hN : (0 : ℝ) < Fintype.card S := by exact_mod_cast hS
  have e : ∀ n : ℕ, ((∑ s, Real.cos (y s / √n)) / Fintype.card S) =
      1 + (1 / (Fintype.card S : ℝ)) * ∑ s, (Real.cos (y s / √n) - 1) := by
    intro n
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    field_simp; ring
  simp_rw [e]
  apply Real.tendsto_one_add_pow_exp_of_tendsto
  have h := (tendsto_finset_sum Finset.univ (fun s _ => cos_lim (y s))).const_mul
    (1 / (Fintype.card S : ℝ))
  have e2 : (1 / (Fintype.card S : ℝ)) * ∑ s, -(y s ^ 2 / 2) =
      -(∑ s, y s ^ 2) / (2 * Fintype.card S) := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_div]; field_simp
  rw [e2] at h
  refine h.congr (fun n => ?_)
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro s _; ring

end M261

open MeasureTheory Set Filter Topology Real

namespace M261

variable {S : Type} [Fintype S]

noncomputable def psi2 (f g : S → ℤ) (θ : ℝ × ℝ) : ℝ :=
  (∑ s, Real.cos (θ.1 * f s + θ.2 * g s)) / Fintype.card S

noncomputable def psi1 (f : S → ℤ) (θ : ℝ) : ℝ :=
  (∑ s, Real.cos (θ * f s)) / Fintype.card S

def box : Set (ℝ × ℝ) := Icc (-π) π ×ˢ Icc (-π) π

lemma box_meas : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc

lemma scale2 (h : ℝ × ℝ → ℝ) (n : ℕ) :
    (n : ℝ) * ∫ θ in box, h θ = ∫ t, box.indicator h ((√n)⁻¹ • t) := by
  rw [Measure.integral_comp_smul (μ := volume) (box.indicator h) ((√n)⁻¹), integral_indicator box_meas]
  have : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [this, smul_eq_mul]
  congr 1
  rw [inv_pow, inv_inv, Real.sq_sqrt (by positivity), abs_of_nonneg (by positivity)]

lemma scale1 (h : ℝ → ℝ) (n : ℕ) :
    √(n : ℝ) * ∫ θ in Icc (-π) π, h θ = ∫ t, (Icc (-π) π).indicator h ((√n)⁻¹ • t) := by
  rw [Measure.integral_comp_smul (μ := volume) ((Icc (-π) π).indicator h) ((√n)⁻¹),
    integral_indicator measurableSet_Icc]
  rw [Module.finrank_self, smul_eq_mul, pow_one, inv_inv, abs_of_nonneg (by positivity)]

lemma sqrt_inv_tendsto : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

lemma box_nhds : box ∈ 𝓝 ((0 : ℝ × ℝ)) :=
  prod_mem_nhds (Icc_mem_nhds (by linarith [pi_pos]) pi_pos)
    (Icc_mem_nhds (by linarith [pi_pos]) pi_pos)

lemma dct2 (f g : S → ℤ) (s0 s1 s2 : S) (h0f : f s0 = 0) (h0g : g s0 = 0)
    (h1f : f s1 = 1) (h1g : g s1 = 0) (h2f : f s2 = 0) (h2g : g s2 = 1) :
    Tendsto (fun n : ℕ => ∫ t, box.indicator (fun θ => psi2 f g θ ^ n) ((√n)⁻¹ • t)) atTop
      (𝓝 (∫ t : ℝ × ℝ,
        Real.exp (-(∑ s, (t.1 * f s + t.2 * g s) ^ 2) / (2 * Fintype.card S)))) := by
  have hS : 0 < Fintype.card S := Fintype.card_pos_iff.2 ⟨s0⟩
  have hN : (0 : ℝ) < Fintype.card S := by exact_mod_cast hS
  set c : ℝ := 1 / (Fintype.card S * π ^ 2) with hc
  have hcpos : 0 < c := by rw [hc]; positivity
  have hcont : Continuous (psi2 f g) := by unfold psi2; fun_prop
  apply tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ × ℝ => Real.exp (-c * t.1 ^ 2) * Real.exp (-c * t.2 ^ 2))
  · exact Eventually.of_forall (fun n => (((hcont.pow n).measurable.indicator box_meas).comp
      (measurable_const_smul _)).aestronglyMeasurable)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    refine Eventually.of_forall (fun t => ?_)
    by_cases hmem : (√(n : ℝ))⁻¹ • t ∈ box
    · rw [indicator_of_mem hmem, norm_pow, Real.norm_eq_abs]
      have hb := bound2 f g s0 s1 s2 h0f h0g h1f h1g h2f h2g _ hmem
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have hq : ((√(n : ℝ))⁻¹ • t).1 ^ 2 + ((√(n : ℝ))⁻¹ • t).2 ^ 2 =
          (t.1 ^ 2 + t.2 ^ 2) / n := by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, inv_pow,
          Real.sq_sqrt hnpos.le]
        field_simp
      rw [hq] at hb
      have h0 : 0 ≤ 1 - c * ((t.1 ^ 2 + t.2 ^ 2) / n) :=
        le_trans (abs_nonneg _) hb
      calc |psi2 f g ((√(n : ℝ))⁻¹ • t)| ^ n
          ≤ (1 - c * ((t.1 ^ 2 + t.2 ^ 2) / n)) ^ n :=
            pow_le_pow_left₀ (abs_nonneg _) hb n
        _ ≤ (Real.exp (-(c * ((t.1 ^ 2 + t.2 ^ 2) / n)))) ^ n :=
            pow_le_pow_left₀ h0 (Real.one_sub_le_exp_neg _) n
        _ = Real.exp (-c * t.1 ^ 2) * Real.exp (-c * t.2 ^ 2) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            congr 1; field_simp; ring
    · rw [indicator_of_notMem hmem, norm_zero]; positivity
  · rw [Measure.volume_eq_prod]
    exact (integrable_exp_neg_mul_sq hcpos).mul_prod (integrable_exp_neg_mul_sq hcpos)
  · refine Eventually.of_forall (fun t => ?_)
    have hev : ∀ᶠ n : ℕ in atTop, (√(n : ℝ))⁻¹ • t ∈ box := by
      have h1 : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹ • t) atTop (𝓝 ((0 : ℝ) • t)) :=
        sqrt_inv_tendsto.smul_const t
      rw [zero_smul] at h1
      exact h1 box_nhds
    have hl := avg_lim (fun s => t.1 * f s + t.2 * g s) hS
    refine (hl.congr' ?_)
    filter_upwards [hev] with n hn
    rw [indicator_of_mem hn]
    unfold psi2
    congr 2
    apply Finset.sum_congr rfl; intro s _
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    congr 1; ring

lemma dct1 (f : S → ℤ) (s0 s1 : S) (h0f : f s0 = 0) (h1f : f s1 = 1) :
    Tendsto (fun n : ℕ => ∫ t, (Icc (-π) π).indicator (fun θ => psi1 f θ ^ n) ((√n)⁻¹ • t))
      atTop (𝓝 (∫ t : ℝ, Real.exp (-(∑ s, (t * f s) ^ 2) / (2 * Fintype.card S)))) := by
  have hS : 0 < Fintype.card S := Fintype.card_pos_iff.2 ⟨s0⟩
  have hN : (0 : ℝ) < Fintype.card S := by exact_mod_cast hS
  set c : ℝ := 1 / (Fintype.card S * π ^ 2) with hc
  have hcpos : 0 < c := by rw [hc]; positivity
  have hcont : Continuous (psi1 f) := by unfold psi1; fun_prop
  apply tendsto_integral_filter_of_dominated_convergence (fun t : ℝ => Real.exp (-c * t ^ 2))
  · exact Eventually.of_forall (fun n => (((hcont.pow n).measurable.indicator measurableSet_Icc).comp
      (measurable_const_smul _)).aestronglyMeasurable)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    refine Eventually.of_forall (fun t => ?_)
    by_cases hmem : (√(n : ℝ))⁻¹ • t ∈ Icc (-π) π
    · rw [indicator_of_mem hmem, norm_pow, Real.norm_eq_abs]
      have hb := bound1 f s0 s1 h0f h1f _ hmem
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have hq : ((√(n : ℝ))⁻¹ • t) ^ 2 = t ^ 2 / n := by
        simp only [smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hnpos.le]
        field_simp
      rw [hq] at hb
      have h0 : 0 ≤ 1 - c * (t ^ 2 / n) := le_trans (abs_nonneg _) hb
      calc |psi1 f ((√(n : ℝ))⁻¹ • t)| ^ n
          ≤ (1 - c * (t ^ 2 / n)) ^ n := pow_le_pow_left₀ (abs_nonneg _) hb n
        _ ≤ (Real.exp (-(c * (t ^ 2 / n)))) ^ n :=
            pow_le_pow_left₀ h0 (Real.one_sub_le_exp_neg _) n
        _ = Real.exp (-c * t ^ 2) := by
            rw [← Real.exp_nat_mul]
            congr 1; field_simp
    · rw [indicator_of_notMem hmem, norm_zero]; positivity
  · exact integrable_exp_neg_mul_sq hcpos
  · refine Eventually.of_forall (fun t => ?_)
    have hev : ∀ᶠ n : ℕ in atTop, (√(n : ℝ))⁻¹ • t ∈ Icc (-π) π := by
      have h1 : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹ • t) atTop (𝓝 ((0 : ℝ) • t)) :=
        sqrt_inv_tendsto.smul_const t
      rw [zero_smul] at h1
      exact h1 (Icc_mem_nhds (by linarith [pi_pos]) pi_pos)
    have hl := avg_lim (fun s => t * f s) hS
    refine (hl.congr' ?_)
    filter_upwards [hev] with n hn
    rw [indicator_of_mem hn]
    unfold psi1
    congr 2
    apply Finset.sum_congr rfl; intro s _
    simp only [smul_eq_mul]
    congr 1; ring

end M261

open MeasureTheory Set Filter Topology Real OMA.S_mo_261584

namespace M261

lemma sum_range_lin (k : ℕ) (c : ℝ) :
    ∑ i ∈ Finset.range k, ((i : ℝ) - c) = k * (k - 1) / 2 - k * c := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_range_sq (k : ℕ) (c : ℝ) :
    ∑ i ∈ Finset.range k, ((i : ℝ) - c) ^ 2 =
      (k - 1) * k * (2 * k - 1) / 6 - c * k * (k - 1) + k * c ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma S1 (m : ℕ) : ∑ i : Fin (2 * m + 1), (centered m i : ℝ) = 0 := by
  simp only [centered]; push_cast
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ) - m), sum_range_lin]
  push_cast; ring

lemma S2 (m : ℕ) : ∑ i : Fin (2 * m + 1), (centered m i : ℝ) ^ 2 =
    (2 * m + 1) * variance m := by
  simp only [centered, variance]; push_cast
  rw [Fin.sum_univ_eq_sum_range (fun i => ((i : ℝ) - m) ^ 2), sum_range_sq]
  push_cast; ring

lemma S0 (m : ℕ) : ∑ _i : Fin (2 * m + 1), (1 : ℝ) = 2 * m + 1 := by
  simp

lemma sum4 {a b c d : ℕ} (p : Fin (2 * a + 1) → ℝ) (q : Fin (2 * b + 1) → ℝ)
    (r : Fin (2 * c + 1) → ℝ) (w : Fin (2 * d + 1) → ℝ) :
    ∑ s : Sample a b c d, p s.1 * q s.2.1 * r s.2.2.1 * w s.2.2.2 =
      (∑ i, p i) * (∑ i, q i) * (∑ i, r i) * (∑ i, w i) := by
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

lemma cardS (a b c d : ℕ) : (Fintype.card (Sample a b c d) : ℝ) =
    (2 * a + 1) * (2 * b + 1) * (2 * c + 1) * (2 * d + 1) := by
  simp [Sample, Fintype.card_prod]; ring

lemma sumff (a b c d : ℕ) : ∑ s : Sample a b c d, ((reTerm a b c d s : ℤ) : ℝ) ^ 2 =
    Fintype.card (Sample a b c d) * (variance a * variance c + variance b * variance d) := by
  have e : ∀ s : Sample a b c d, ((reTerm a b c d s : ℤ) : ℝ) ^ 2 =
      (centered a s.1 : ℝ) ^ 2 * 1 * (centered c s.2.2.1 : ℝ) ^ 2 * 1 +
      2 * ((centered a s.1 : ℝ) * (centered b s.2.1 : ℝ) * (centered c s.2.2.1 : ℝ) *
        (centered d s.2.2.2 : ℝ)) +
      1 * (centered b s.2.1 : ℝ) ^ 2 * 1 * (centered d s.2.2.2 : ℝ) ^ 2 := by
    intro s; simp only [reTerm]; push_cast; ring
  have h0 := sum4 (a := a) (b := b) (c := c) (d := d) (fun i => (centered a i : ℝ) ^ 2) (fun _ => (1 : ℝ)) (fun i => (centered c i : ℝ) ^ 2) (fun _ => (1 : ℝ))
  have h1 := sum4 (a := a) (b := b) (c := c) (d := d) (fun i => (centered a i : ℝ)) (fun i => (centered b i : ℝ)) (fun i => (centered c i : ℝ)) (fun i => (centered d i : ℝ))
  have h2 := sum4 (a := a) (b := b) (c := c) (d := d) (fun _ => (1 : ℝ)) (fun i => (centered b i : ℝ) ^ 2) (fun _ => (1 : ℝ)) (fun i => (centered d i : ℝ) ^ 2)
  beta_reduce at h0 h1 h2
  rw [Finset.sum_congr rfl (fun s _ => e s), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, h0, h1, h2, S1, S2, S2, S2, S2, S0, S0, S0, S0, cardS]; ring

lemma sumgg (a b c d : ℕ) : ∑ s : Sample a b c d, ((imTerm a b c d s : ℤ) : ℝ) ^ 2 =
    Fintype.card (Sample a b c d) * (variance a * variance d + variance b * variance c) := by
  have e : ∀ s : Sample a b c d, ((imTerm a b c d s : ℤ) : ℝ) ^ 2 =
      (centered a s.1 : ℝ) ^ 2 * 1 * 1 * (centered d s.2.2.2 : ℝ) ^ 2 -
      2 * ((centered a s.1 : ℝ) * (centered b s.2.1 : ℝ) * (centered c s.2.2.1 : ℝ) *
        (centered d s.2.2.2 : ℝ)) +
      1 * (centered b s.2.1 : ℝ) ^ 2 * (centered c s.2.2.1 : ℝ) ^ 2 * 1 := by
    intro s; simp only [imTerm]; push_cast; ring
  have h0 := sum4 (a := a) (b := b) (c := c) (d := d) (fun i => (centered a i : ℝ) ^ 2) (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) (fun i => (centered d i : ℝ) ^ 2)
  have h1 := sum4 (a := a) (b := b) (c := c) (d := d) (fun i => (centered a i : ℝ)) (fun i => (centered b i : ℝ)) (fun i => (centered c i : ℝ)) (fun i => (centered d i : ℝ))
  have h2 := sum4 (a := a) (b := b) (c := c) (d := d) (fun _ => (1 : ℝ)) (fun i => (centered b i : ℝ) ^ 2) (fun i => (centered c i : ℝ) ^ 2) (fun _ => (1 : ℝ))
  beta_reduce at h0 h1 h2
  rw [Finset.sum_congr rfl (fun s _ => e s), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, h0, h1, h2, S1, S2, S2, S2, S2, S0, S0, S0, S0, cardS]; ring

lemma sumfg (a b c d : ℕ) :
    ∑ s : Sample a b c d, ((reTerm a b c d s : ℤ) : ℝ) * ((imTerm a b c d s : ℤ) : ℝ) = 0 := by
  have e : ∀ s : Sample a b c d, ((reTerm a b c d s : ℤ) : ℝ) * ((imTerm a b c d s : ℤ) : ℝ) =
      (centered a s.1 : ℝ) ^ 2 * 1 * (centered c s.2.2.1 : ℝ) * (centered d s.2.2.2 : ℝ) -
      (centered a s.1 : ℝ) * (centered b s.2.1 : ℝ) * (centered c s.2.2.1 : ℝ) ^ 2 * 1 +
      (centered a s.1 : ℝ) * (centered b s.2.1 : ℝ) * 1 * (centered d s.2.2.2 : ℝ) ^ 2 -
      1 * (centered b s.2.1 : ℝ) ^ 2 * (centered c s.2.2.1 : ℝ) * (centered d s.2.2.2 : ℝ) := by
    intro s; simp only [reTerm, imTerm]; push_cast; ring
  have h0 := sum4 (a := a) (b := b) (c := c) (d := d) (fun i => (centered a i : ℝ) ^ 2) (fun _ => (1 : ℝ)) (fun i => (centered c i : ℝ)) (fun i => (centered d i : ℝ))
  have h1 := sum4 (a := a) (b := b) (c := c) (d := d) (fun i => (centered a i : ℝ)) (fun i => (centered b i : ℝ)) (fun i => (centered c i : ℝ) ^ 2) (fun _ => (1 : ℝ))
  have h2 := sum4 (a := a) (b := b) (c := c) (d := d) (fun i => (centered a i : ℝ)) (fun i => (centered b i : ℝ)) (fun _ => (1 : ℝ)) (fun i => (centered d i : ℝ) ^ 2)
  have h3 := sum4 (a := a) (b := b) (c := c) (d := d) (fun _ => (1 : ℝ)) (fun i => (centered b i : ℝ) ^ 2) (fun i => (centered c i : ℝ)) (fun i => (centered d i : ℝ))
  beta_reduce at h0 h1 h2 h3
  rw [Finset.sum_congr rfl (fun s _ => e s), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, h0, h1, h2, h3, S1, S1, S1]; ring

lemma centered_rev (m : ℕ) (i : Fin (2 * m + 1)) : centered m (Fin.rev i) = - centered m i := by
  simp only [centered, Fin.val_rev]
  have := i.2
  rw [Nat.cast_sub (by omega)]; push_cast; ring

def sig (a b c d : ℕ) : Sample a b c d ≃ Sample a b c d :=
  Equiv.prodCongr Fin.revPerm (Equiv.prodCongr Fin.revPerm (Equiv.refl _))

lemma re_sig (a b c d : ℕ) (s : Sample a b c d) :
    reTerm a b c d (sig a b c d s) = - reTerm a b c d s := by
  simp only [sig, reTerm, Equiv.prodCongr_apply, Prod.map, Fin.revPerm_apply, Equiv.refl_apply,
    centered_rev]; ring

lemma im_sig (a b c d : ℕ) (s : Sample a b c d) :
    imTerm a b c d (sig a b c d s) = - imTerm a b c d s := by
  simp only [sig, imTerm, Equiv.prodCongr_apply, Prod.map, Fin.revPerm_apply, Equiv.refl_apply,
    centered_rev]; ring

def mid (m : ℕ) : Fin (2 * m + 1) := ⟨m, by omega⟩
def plus (m : ℕ) (h : 0 < m) : Fin (2 * m + 1) := ⟨m + 1, by omega⟩
def minus (m : ℕ) (h : 0 < m) : Fin (2 * m + 1) := ⟨m - 1, by omega⟩

lemma c_mid (m : ℕ) : centered m (mid m) = 0 := by simp [centered, mid]
lemma c_plus (m : ℕ) (h : 0 < m) : centered m (plus m h) = 1 := by simp [centered, plus]
lemma c_minus (m : ℕ) (h : 0 < m) : centered m (minus m h) = -1 := by
  simp only [centered, minus]; rw [Nat.cast_sub (by omega)]; push_cast; ring

lemma var_pos (m : ℕ) (h : 0 < m) : 0 < variance m := by
  unfold variance; have : (0 : ℝ) < m := by exact_mod_cast h
  positivity

lemma var_zero_iff (m : ℕ) : variance m = 0 ↔ m = 0 := by
  constructor
  · intro h; by_contra hm
    have := var_pos m (Nat.pos_of_ne_zero hm); linarith
  · rintro rfl; simp [variance]

lemma var_nonneg (m : ℕ) : 0 ≤ variance m := by unfold variance; positivity

end M261

open MeasureTheory Set Filter Topology Real OMA.S_mo_261584

namespace M261

lemma probZero_eq (a b c d n : ℕ) :
    probZero a b c d n * (4 * π ^ 2) =
      (∫ θ in box, (∑ s : Sample a b c d,
        Real.cos (θ.1 * (reTerm a b c d s : ℤ) + θ.2 * (imTerm a b c d s : ℤ))) ^ n) /
        (Fintype.card (Sample a b c d) : ℝ) ^ n := by
  have hF := fourier2_real (reTerm a b c d) (imTerm a b c d) (sig a b c d) (re_sig a b c d)
    (im_sig a b c d) n
  have hN : (0 : ℝ) < Fintype.card (Sample a b c d) := by
    have : 0 < Fintype.card (Sample a b c d) := Fintype.card_pos
    exact_mod_cast this
  unfold probZero box
  rw [← hF, Fintype.card_fun, Fintype.card_fin]
  push_cast
  field_simp

lemma psi2_int (a b c d n : ℕ) :
    ∫ θ in box, psi2 (reTerm a b c d) (imTerm a b c d) θ ^ n = probZero a b c d n * (4 * π ^ 2) := by
  rw [probZero_eq]
  unfold psi2
  simp_rw [div_pow]
  rw [integral_div]

lemma box_fst (h : ℝ → ℝ) : ∫ θ in box, h θ.1 = 2 * π * ∫ x in Icc (-π) π, h x := by
  have hp := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    h (fun _ => (1 : ℝ)) (Icc (-π) π) (Icc (-π) π)
  simp only [mul_one] at hp
  unfold box
  rw [Measure.volume_eq_prod, hp, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Icc_of_le (by linarith [pi_pos])]
  ring

lemma sq_expand (a b c d : ℕ) (t : ℝ × ℝ) :
    ∑ s : Sample a b c d, (t.1 * ((reTerm a b c d s : ℤ) : ℝ) + t.2 * ((imTerm a b c d s : ℤ) : ℝ)) ^ 2
      = t.1 ^ 2 * ∑ s : Sample a b c d, ((reTerm a b c d s : ℤ) : ℝ) ^ 2 +
        2 * t.1 * t.2 * ∑ s : Sample a b c d, ((reTerm a b c d s : ℤ) : ℝ) * ((imTerm a b c d s : ℤ) : ℝ) +
        t.2 ^ 2 * ∑ s : Sample a b c d, ((imTerm a b c d s : ℤ) : ℝ) ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro s _; ring

theorem part1_core (a b c d : ℕ) (u v : ℝ)
    (hu_def : u = variance a * variance c + variance b * variance d)
    (hv_def : v = variance a * variance d + variance b * variance c)
    (hu : 0 < u) (hv : 0 < v) (s0 s1 s2 : Sample a b c d)
    (h0f : reTerm a b c d s0 = 0) (h0g : imTerm a b c d s0 = 0)
    (h1f : reTerm a b c d s1 = 1) (h1g : imTerm a b c d s1 = 0)
    (h2f : reTerm a b c d s2 = 0) (h2g : imTerm a b c d s2 = 1) :
    Tendsto (fun n : ℕ => (n : ℝ) * probZero a b c d n) atTop
      (𝓝 (1 / (2 * π * √(u * v)))) := by
  have hN : (0 : ℝ) < Fintype.card (Sample a b c d) := by
    have : 0 < Fintype.card (Sample a b c d) := Fintype.card_pos
    exact_mod_cast this
  have key : ∀ n : ℕ, (n : ℝ) * probZero a b c d n = 1 / (4 * π ^ 2) *
      ∫ t, box.indicator (fun θ => psi2 (reTerm a b c d) (imTerm a b c d) θ ^ n)
        ((√(n : ℝ))⁻¹ • t) := by
    intro n
    rw [← scale2, psi2_int]
    field_simp
  have hlim := (dct2 (reTerm a b c d) (imTerm a b c d) s0 s1 s2 h0f h0g h1f h1g h2f h2g).const_mul
    (1 / (4 * π ^ 2))
  have e : ∀ t : ℝ × ℝ, Real.exp (-(∑ s : Sample a b c d,
      (t.1 * ((reTerm a b c d s : ℤ) : ℝ) + t.2 * ((imTerm a b c d s : ℤ) : ℝ)) ^ 2) /
        (2 * Fintype.card (Sample a b c d))) =
      Real.exp (-(u / 2) * t.1 ^ 2) * Real.exp (-(v / 2) * t.2 ^ 2) := by
    intro t
    rw [sq_expand, sumff, sumfg, sumgg, ← Real.exp_add]
    congr 1; rw [hu_def, hv_def]; field_simp; ring
  have hG : ∫ t : ℝ × ℝ, Real.exp (-(∑ s : Sample a b c d,
      (t.1 * ((reTerm a b c d s : ℤ) : ℝ) + t.2 * ((imTerm a b c d s : ℤ) : ℝ)) ^ 2) /
        (2 * Fintype.card (Sample a b c d))) = √(π / (u / 2)) * √(π / (v / 2)) := by
    simp_rw [e]
    rw [Measure.volume_eq_prod]
    rw [integral_prod_mul (fun x : ℝ => Real.exp (-(u / 2) * x ^ 2))
      (fun y : ℝ => Real.exp (-(v / 2) * y ^ 2)), integral_gaussian, integral_gaussian]
  rw [hG] at hlim
  have hval : 1 / (4 * π ^ 2) * (√(π / (u / 2)) * √(π / (v / 2))) = 1 / (2 * π * √(u * v)) := by
    have h1 : √(π / (u / 2)) * √(π / (v / 2)) = 2 * π / √(u * v) := by
      rw [← Real.sqrt_mul (by positivity)]
      rw [show π / (u / 2) * (π / (v / 2)) = (2 * π) ^ 2 / (u * v) by field_simp]
      rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]
    rw [h1]
    have : 0 < √(u * v) := Real.sqrt_pos.2 (by positivity)
    field_simp
    ring
  rw [hval] at hlim
  exact hlim.congr (fun n => (key n).symm)

theorem part2_core (a b c d : ℕ) (u : ℝ)
    (hu_def : u = variance a * variance c + variance b * variance d)
    (hu : 0 < u) (hg : ∀ s, imTerm a b c d s = 0) (s0 s1 : Sample a b c d)
    (h0f : reTerm a b c d s0 = 0) (h1f : reTerm a b c d s1 = 1) :
    Tendsto (fun n : ℕ => √(n : ℝ) * probZero a b c d n) atTop
      (𝓝 (1 / √(2 * π * u))) := by
  have hN : (0 : ℝ) < Fintype.card (Sample a b c d) := by
    have : 0 < Fintype.card (Sample a b c d) := Fintype.card_pos
    exact_mod_cast this
  have hv0 : variance a * variance d + variance b * variance c = 0 := by
    have h := sumgg a b c d
    simp only [hg, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at h
    have := mul_eq_zero.1 h.symm
    rcases this with h1 | h1
    · linarith
    · exact h1
  have key : ∀ n : ℕ, √(n : ℝ) * probZero a b c d n = 1 / (2 * π) *
      ∫ t, (Icc (-π) π).indicator (fun θ => psi1 (reTerm a b c d) θ ^ n) ((√(n : ℝ))⁻¹ • t) := by
    intro n
    rw [← scale1]
    have h1 := psi2_int a b c d n
    have h2 : ∫ θ in box, psi2 (reTerm a b c d) (imTerm a b c d) θ ^ n =
        2 * π * ∫ x in Icc (-π) π, psi1 (reTerm a b c d) x ^ n := by
      rw [← box_fst]
      congr 1; funext θ
      unfold psi2 psi1
      congr 2
      apply Finset.sum_congr rfl; intro s _
      rw [hg s]; simp
    rw [h2] at h1
    have hpi : 0 < π := pi_pos
    have hX : ∫ x in Icc (-π) π, psi1 (reTerm a b c d) x ^ n = probZero a b c d n * (2 * π) :=
      mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) (by rw [h1]; ring)
    rw [hX]; field_simp
  have hlim := (dct1 (reTerm a b c d) s0 s1 h0f h1f).const_mul (1 / (2 * π))
  have e : ∀ t : ℝ, Real.exp (-(∑ s : Sample a b c d, (t * ((reTerm a b c d s : ℤ) : ℝ)) ^ 2) /
        (2 * Fintype.card (Sample a b c d))) = Real.exp (-(u / 2) * t ^ 2) := by
    intro t
    have hs : ∑ s : Sample a b c d, (t * ((reTerm a b c d s : ℤ) : ℝ)) ^ 2 =
        t ^ 2 * ∑ s : Sample a b c d, ((reTerm a b c d s : ℤ) : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring
    rw [hs, sumff]
    congr 1; rw [hu_def]; field_simp
  simp_rw [e] at hlim
  rw [integral_gaussian] at hlim
  have hval : 1 / (2 * π) * √(π / (u / 2)) = 1 / √(2 * π * u) := by
    have h1 : √(π / (u / 2)) * √(2 * π * u) = 2 * π := by
      rw [← Real.sqrt_mul (by positivity)]
      rw [show π / (u / 2) * (2 * π * u) = (2 * π) ^ 2 by field_simp]
      exact Real.sqrt_sq (by positivity)
    have hpos : 0 < √(2 * π * u) := Real.sqrt_pos.2 (by positivity)
    have hpi : 0 < π := pi_pos
    rw [eq_div_iff hpos.ne']
    calc 1 / (2 * π) * √(π / (u / 2)) * √(2 * π * u)
        = (√(π / (u / 2)) * √(2 * π * u)) / (2 * π) := by ring
      _ = 1 := by rw [h1]; field_simp
  rw [hval] at hlim
  exact hlim.congr (fun n => (key n).symm)

end M261

open MeasureTheory Set Filter Topology Real OMA.S_mo_261584

namespace M261

lemma c_zero (i : Fin (2 * 0 + 1)) : centered 0 i = 0 := by
  have := i.2; simp only [centered]; omega

lemma prod_zero {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y = 0) : x = 0 ∧ y = 0 :=
  ⟨by linarith, by linarith⟩

lemma var_mul_zero {m k : ℕ} (h : variance m * variance k = 0) : m = 0 ∨ k = 0 := by
  rcases mul_eq_zero.1 h with h | h
  · exact Or.inl ((var_zero_iff m).1 h)
  · exact Or.inr ((var_zero_iff k).1 h)

lemma var_mul_pos {m k : ℕ} (h : 0 < variance m * variance k) : 0 < m ∧ 0 < k := by
  constructor
  · by_contra hm; push Not at hm
    have : m = 0 := by omega
    subst this; simp [variance] at h
  · by_contra hk; push Not at hk
    have : k = 0 := by omega
    subst this; simp [variance] at h

theorem solve : ∀ a b c d : Nat, c <= a -> d <= b ->
    let u := variance a * variance c + variance b * variance d
    let v := variance a * variance d + variance b * variance c
    (0 < u -> 0 < v -> Tendsto (fun n : Nat => (n : Real) * probZero a b c d n)
      atTop (nhds (1 / (2 * Real.pi * Real.sqrt (u*v))))) /\
    (0 < u -> v = 0 -> Tendsto (fun n : Nat => Real.sqrt (n : Real) * probZero a b c d n)
      atTop (nhds (1 / Real.sqrt (2*Real.pi*u)))) /\
    (u = 0 -> 0 < v -> Tendsto (fun n : Nat => Real.sqrt (n : Real) * probZero a b c d n)
      atTop (nhds (1 / Real.sqrt (2*Real.pi*v)))) /\
    (u = 0 -> v = 0 -> forall n : Nat, probZero a b c d n = 1) := by
  intro a b c d hca hdb u v
  have hac := mul_nonneg (var_nonneg a) (var_nonneg c)
  have hbd := mul_nonneg (var_nonneg b) (var_nonneg d)
  have had := mul_nonneg (var_nonneg a) (var_nonneg d)
  have hbc := mul_nonneg (var_nonneg b) (var_nonneg c)
  have hu0 : u = 0 → c = 0 ∧ d = 0 := by
    intro h
    obtain ⟨h1, h2⟩ := prod_zero hac hbd h
    constructor
    · rcases var_mul_zero h1 with h | h <;> omega
    · rcases var_mul_zero h2 with h | h <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hu hv
    by_cases hc : 0 < c
    · have ha : 0 < a := by omega
      by_cases hd : 0 < d
      · have hb : 0 < b := by omega
        exact part1_core a b c d u v rfl rfl hu hv (mid a, mid b, mid c, mid d)
          (plus a ha, mid b, plus c hc, mid d) (plus a ha, mid b, mid c, plus d hd)
          (by simp [reTerm, c_mid]) (by simp [imTerm, c_mid])
          (by simp [reTerm, c_mid, c_plus]) (by simp [imTerm, c_mid, c_plus])
          (by simp [reTerm, c_mid, c_plus]) (by simp [imTerm, c_mid, c_plus])
      · have hd0 : d = 0 := by omega
        subst hd0
        have hbcpos : 0 < variance b * variance c := by
          have : variance a * variance 0 = 0 := by simp [variance]
          have hv' : 0 < variance a * variance 0 + variance b * variance c := hv
          linarith
        have hb : 0 < b := (var_mul_pos hbcpos).1
        exact part1_core a b c 0 u v rfl rfl hu hv (mid a, mid b, mid c, mid 0)
          (plus a ha, mid b, plus c hc, mid 0) (mid a, minus b hb, plus c hc, mid 0)
          (by simp [reTerm, c_mid]) (by simp [imTerm, c_mid])
          (by simp [reTerm, c_mid, c_plus]) (by simp [imTerm, c_mid, c_plus])
          (by simp [reTerm, c_mid, c_plus, c_minus]) (by simp [imTerm, c_mid, c_plus, c_minus])
    · have hc0 : c = 0 := by omega
      subst hc0
      have hbdpos : 0 < variance b * variance d := by
        have : variance a * variance 0 = 0 := by simp [variance]
        have hu' : 0 < variance a * variance 0 + variance b * variance d := hu
        linarith
      have hadpos : 0 < variance a * variance d := by
        have : variance b * variance 0 = 0 := by simp [variance]
        have hv' : 0 < variance a * variance d + variance b * variance 0 := hv
        linarith
      have hb := (var_mul_pos hbdpos).1
      have hd := (var_mul_pos hbdpos).2
      have ha := (var_mul_pos hadpos).1
      exact part1_core a b 0 d u v rfl rfl hu hv (mid a, mid b, mid 0, mid d)
        (mid a, plus b hb, mid 0, plus d hd) (plus a ha, mid b, mid 0, plus d hd)
        (by simp [reTerm, c_mid]) (by simp [imTerm, c_mid])
        (by simp [reTerm, c_mid, c_plus]) (by simp [imTerm, c_mid, c_plus])
        (by simp [reTerm, c_mid, c_plus]) (by simp [imTerm, c_mid, c_plus])
  · intro hu hv
    obtain ⟨hv1, hv2⟩ := prod_zero had hbc hv
    by_cases hc : 0 < c
    · have ha : 0 < a := by omega
      have hb0 : b = 0 := by
        rcases var_mul_zero hv2 with h | h
        · exact h
        · omega
      have hd0 : d = 0 := by omega
      subst hb0; subst hd0
      exact part2_core a 0 c 0 u rfl hu (fun s => by simp [imTerm, c_zero])
        (mid a, mid 0, mid c, mid 0) (plus a ha, mid 0, plus c hc, mid 0)
        (by simp [reTerm, c_mid]) (by simp [reTerm, c_mid, c_plus])
    · have hc0 : c = 0 := by omega
      subst hc0
      have hbdpos : 0 < variance b * variance d := by
        have : variance a * variance 0 = 0 := by simp [variance]
        have hu' : 0 < variance a * variance 0 + variance b * variance d := hu
        linarith
      have hb := (var_mul_pos hbdpos).1
      have hd := (var_mul_pos hbdpos).2
      have ha0 : a = 0 := by
        rcases var_mul_zero hv1 with h | h
        · exact h
        · omega
      subst ha0
      exact part2_core 0 b 0 d u rfl hu (fun s => by simp [imTerm, c_zero])
        (mid 0, mid b, mid 0, mid d) (mid 0, plus b hb, mid 0, plus d hd)
        (by simp [reTerm, c_mid]) (by simp [reTerm, c_mid, c_plus])
  · intro hu hv
    obtain ⟨hc0, hd0⟩ := hu0 hu
    subst hc0; subst hd0
    have : v = 0 := by simp [v, variance]
    linarith
  · intro hu _ n
    obtain ⟨hc0, hd0⟩ := hu0 hu
    subst hc0; subst hd0
    unfold probZero
    rw [Finset.filter_true_of_mem]
    · rw [Finset.card_univ]
      have : (0 : ℝ) < Fintype.card (Fin n → Sample a b 0 0) := by
        have : 0 < Fintype.card (Fin n → Sample a b 0 0) := Fintype.card_pos
        exact_mod_cast this
      field_simp
    · intro x _
      constructor
      · apply Finset.sum_eq_zero; intro i _; simp [reTerm, c_zero]
      · apply Finset.sum_eq_zero; intro i _; simp [imTerm, c_zero]

end M261

theorem OMA.solution : type_of% @OMA.S_mo_261584.main := M261.solve
