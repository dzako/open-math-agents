import OMAStatements.S_mo_13805
import Mathlib

namespace OMA.Aux13805

lemma mu_sum (R : Type) [CommRing R] (f : ℕ) :
    ∑ d ∈ f.divisors, (ArithmeticFunction.moebius d : R) = if f = 1 then 1 else 0 := by
  have h := congrArg (fun F : ArithmeticFunction R => F f)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := R))
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply,
    ArithmeticFunction.intCoe_apply] at h
  exact h

lemma reindex (R : Type) [CommRing R] (g : ℕ) (F : ℕ → ℕ → R) :
    ∑ x ∈ g.divisors.sigma (fun d => (g / d).divisors), F x.1 (x.1 * x.2)
      = ∑ y ∈ g.divisors.sigma (fun f => f.divisors), F y.2 y.1 := by
  apply Finset.sum_bij' (fun x _ => (⟨x.1 * x.2, x.1⟩ : Σ _ : ℕ, ℕ))
    (fun y _ => (⟨y.2, y.1 / y.2⟩ : Σ _ : ℕ, ℕ))
  · rintro ⟨d, e⟩ hx
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hx ⊢
    obtain ⟨⟨hdg, hg0⟩, heg, hgd0⟩ := hx
    have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hg0 hdg
    have he0 : e ≠ 0 := ne_zero_of_dvd_ne_zero hgd0 heg
    refine ⟨⟨?_, hg0⟩, Dvd.intro e rfl, mul_ne_zero hd0 he0⟩
    have h1 : d * e ∣ d * (g / d) := Nat.mul_dvd_mul_left d heg
    rwa [Nat.mul_div_cancel' hdg] at h1
  · rintro ⟨f, d⟩ hy
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hy ⊢
    obtain ⟨⟨hfg, hg0⟩, hdf, hf0⟩ := hy
    have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hf0 hdf
    obtain ⟨a, rfl⟩ := hdf
    obtain ⟨b, rfl⟩ := hfg
    have e1 : d * a / d = a := Nat.mul_div_cancel_left a (Nat.pos_of_ne_zero hd0)
    have e2 : d * a * b / d = a * b := by
      rw [mul_assoc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0)]
    refine ⟨⟨Dvd.intro (a * b) (by ring), hg0⟩, ?_, ?_⟩
    · rw [e1, e2]
      exact Dvd.intro b rfl
    · rw [e2]
      intro h0
      apply hg0
      rw [mul_assoc, h0, mul_zero]
  · rintro ⟨d, e⟩ hx
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hx
    have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hx.1.2 hx.1.1
    simp only
    rw [Nat.mul_div_cancel_left e (Nat.pos_of_ne_zero hd0)]
  · rintro ⟨f, d⟩ hy
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hy
    simp only
    rw [Nat.mul_div_cancel' hy.2.1]
  · rintro ⟨d, e⟩ _
    rfl

end OMA.Aux13805

theorem OMA.solution : type_of% @OMA.S_mo_13805.main := by
  intro R _ T hT m n hm hn
  have hg : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
  have step1 : ∀ d ∈ (Nat.gcd m n).divisors,
      (ArithmeticFunction.moebius d : R) * (T (m / d) * T (n / d))
        = ∑ e ∈ (Nat.gcd m n / d).divisors,
            (ArithmeticFunction.moebius d : R) * T (m * n / (d * e) ^ 2) := by
    intro d hd
    have hdg : d ∣ Nat.gcd m n := Nat.dvd_of_mem_divisors hd
    have hdm : d ∣ m := hdg.trans (Nat.gcd_dvd_left m n)
    have hdn : d ∣ n := hdg.trans (Nat.gcd_dvd_right m n)
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdg hg
    have hmd : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm hdm) hd0
    have hnd : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdn) hd0
    rw [hT (m / d) (n / d) hmd hnd, Finset.mul_sum, Nat.gcd_div hdm hdn]
    apply Finset.sum_congr rfl
    intro e _
    have e1 : m / d * (n / d) / e ^ 2 = m * n / (d * e) ^ 2 := by
      rw [Nat.div_mul_div_comm hdm hdn, Nat.div_div_eq_div_mul]
      congr 1
      ring
    rw [e1]
  rw [Finset.sum_congr rfl step1]
  rw [Finset.sum_sigma' (Nat.gcd m n).divisors (fun d => (Nat.gcd m n / d).divisors)
    (fun d e => (ArithmeticFunction.moebius d : R) * T (m * n / (d * e) ^ 2))]
  rw [OMA.Aux13805.reindex R (Nat.gcd m n)
    (fun d f => (ArithmeticFunction.moebius d : R) * T (m * n / f ^ 2))]
  rw [← Finset.sum_sigma' (Nat.gcd m n).divisors (fun f => f.divisors)
    (fun f d => (ArithmeticFunction.moebius d : R) * T (m * n / f ^ 2))]
  have step3 : ∀ f ∈ (Nat.gcd m n).divisors,
      ∑ d ∈ f.divisors, (ArithmeticFunction.moebius d : R) * T (m * n / f ^ 2)
        = (if f = 1 then 1 else 0) * T (m * n / f ^ 2) := by
    intro f _
    rw [← Finset.sum_mul, OMA.Aux13805.mu_sum]
  rw [Finset.sum_congr rfl step3, Finset.sum_eq_single 1]
  · simp
  · intro f _ hf
    rw [if_neg hf, zero_mul]
  · intro h1
    exfalso
    apply h1
    rw [Nat.mem_divisors]
    exact ⟨one_dvd _, hg.ne'⟩
