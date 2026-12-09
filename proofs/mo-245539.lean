import OMAStatements.S_mo_245539
import Mathlib

theorem mo245539_msum (m : ℕ) (hm : m ≠ 1) :
    (∑ n ∈ m.divisors, (ArithmeticFunction.moebius n : ℝ)) = 0 := by
  have h := congrArg (fun F : ArithmeticFunction ℤ => F m) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply_ne hm] at h
  have h' : ((∑ n ∈ m.divisors, ArithmeticFunction.moebius n : ℤ) : ℝ) = 0 := by rw [h]; simp
  simpa [Int.cast_sum] using h'

theorem OMA.solution : type_of% @OMA.S_mo_245539.main := by
  intro P Q ℓ f g w hP hQ hbij hpf hf hg hgf hg1 hw
  have hprod : ∀ d ∈ Q.divisors, (∏ q ∈ d.primeFactors, (g (ℓ q) - 1)) =
      ∏ p ∈ (ℓ d).primeFactors, (g p - 1) := by
    intro d hd
    exact Finset.prod_nbij ℓ (fun a ha => (hpf d hd).mapsTo ha) (hpf d hd).injOn
      (hpf d hd).surjOn (fun a ha => rfl)
  have hq : ∀ d ∈ Q.divisors, ∀ q ∈ d.primeFactors, 1 < g (ℓ q) ∧ g (ℓ q) ≤ f q := by
    intro d hd q hq
    have hqQ : q ∈ Q.divisors := by
      rw [Nat.mem_divisors] at hd ⊢
      exact ⟨(Nat.dvd_of_mem_primeFactors hq).trans hd.1, hd.2⟩
    have hqp := Nat.prime_of_mem_primeFactors hq
    have h1 : ℓ q ∈ (ℓ q).primeFactors := by
      have hm : q ∈ q.primeFactors := by simp [hqp.primeFactors]
      exact (hpf q hqQ).mapsTo hm
    have hlP : ℓ q ∈ P.divisors := hbij.mapsTo hqQ
    have hlp : ℓ q ∈ P.primeFactors := by
      rw [Nat.mem_divisors] at hlP
      exact Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors h1, hlP.1, hlP.2⟩
    exact ⟨hg1 _ hlp, hgf q hqQ⟩
  constructor
  · apply Finset.sum_le_sum
    intro d hd
    by_cases h1 : d = 1
    · subst h1
      simp
    · have hdpos := Nat.pos_of_mem_divisors hd
      obtain ⟨q, hq'⟩ : d.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 (by omega)
      have hlq : ℓ q ∈ (ℓ d).primeFactors := (hpf d hd).mapsTo hq'
      have hld1 : ℓ d ≠ 1 := by
        intro h
        rw [h] at hlq
        simp at hlq
      have hwle : OMA.S_mo_245539.divisorWeight w (ℓ d) ≤ 0 := by
        have := hw (ℓ d) (hbij.mapsTo hd)
        rwa [mo245539_msum _ hld1] at this
      have hgpos : 0 < ∏ q ∈ d.primeFactors, (g (ℓ q) - 1) :=
        Finset.prod_pos (fun q hq2 => by linarith [(hq d hd q hq2).1])
      have hle : ∏ q ∈ d.primeFactors, (g (ℓ q) - 1) ≤ ∏ q ∈ d.primeFactors, (f q - 1) :=
        Finset.prod_le_prod (fun q hq2 => by linarith [(hq d hd q hq2).1])
          (fun q hq2 => by linarith [(hq d hd q hq2).2])
      have hfpos : 0 < ∏ q ∈ d.primeFactors, (f q - 1) := lt_of_lt_of_le hgpos hle
      rw [div_le_div_iff₀ hgpos hfpos]
      exact mul_le_mul_of_nonpos_left hle hwle
  · exact Finset.sum_nbij ℓ (fun a ha => hbij.mapsTo ha) hbij.injOn hbij.surjOn
      (fun a ha => by rw [hprod a ha])
