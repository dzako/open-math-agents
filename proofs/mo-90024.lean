import OMAStatements.S_mo_90024
import Mathlib

/-!
The statement is false as formalized: a power series with integer coefficients that converges on
all of `ℝ` is a polynomial.
* Convergence at `x = 1` makes `∑ a k` summable, so `a k → 0`. Since the `a k` are integers, they
  vanish from some index `K` on, and `P x = ∑_{k < K} a k x^k`.
* Put `Q m = ∑_{k < K} a k m^k` for integers `m`. Each `3^k - 1^k` is divisible by `3 - 1 = 2`
  (`sub_dvd_pow_sub_pow`), so `2 ∣ Q 3 - Q 1`. But `Q 1 = p₁ = 2` and `Q 3 = p₃ = 5`, and
  `2 ∤ 3`.
-/

open Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_90024.main) := by
  rintro ⟨a, P, hP, hval⟩
  have h1 := hP 1
  simp only [one_pow, mul_one] at h1
  have hlim : Tendsto (fun k => (a k : ℝ)) atTop (𝓝 0) := h1.summable.tendsto_atTop_zero
  obtain ⟨K, hK⟩ : ∃ K, ∀ k ≥ K, a k = 0 := by
    have hev := hlim.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨K, hK⟩ := hev
    refine ⟨K, fun k hk => ?_⟩
    have h := hK k hk
    simp only [Real.dist_eq, sub_zero] at h
    have h' : |a k| < 1 := by exact_mod_cast h
    exact Int.abs_lt_one_iff.mp h'
  have hPx : ∀ x : ℝ, P x = ∑ k ∈ Finset.range K, (a k : ℝ) * x ^ k := by
    intro x
    have hfin : HasSum (fun k : ℕ => (a k : ℝ) * x ^ k)
        (∑ k ∈ Finset.range K, (a k : ℝ) * x ^ k) := by
      apply hasSum_sum_of_ne_finset_zero
      intro k hk
      rw [Finset.mem_range, not_lt] at hk
      simp [hK k hk]
    exact (hP x).unique hfin
  let Q : ℤ → ℤ := fun m => ∑ k ∈ Finset.range K, a k * m ^ k
  have hcast : ∀ m : ℤ, P (m : ℝ) = (Q m : ℝ) := by
    intro m
    rw [hPx]
    simp [Q]
  have h0 := hval 0
  have h2 := hval 2
  rw [Nat.nth_prime_zero_eq_two] at h0
  rw [Nat.nth_prime_two_eq_five] at h2
  have e1 : Q 1 = 2 := by
    have := hcast 1
    rw [show ((1 : ℤ) : ℝ) = ((0 + 1 : ℕ) : ℝ) by norm_num, h0] at this
    exact_mod_cast this.symm
  have e3 : Q 3 = 5 := by
    have := hcast 3
    rw [show ((3 : ℤ) : ℝ) = ((2 + 1 : ℕ) : ℝ) by norm_num, h2] at this
    exact_mod_cast this.symm
  have hdvd : (2 : ℤ) ∣ Q 3 - Q 1 := by
    simp only [Q]
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro k _
    rw [← mul_sub]
    apply Dvd.dvd.mul_left
    have := sub_dvd_pow_sub_pow (3 : ℤ) 1 k
    norm_num at this
    rw [one_pow]
    exact this
  rw [e1, e3] at hdvd
  norm_num at hdvd
