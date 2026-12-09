import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3
import Mathlib

/-!
Step DensityHypothesis.guth_maynard_zero_density.R1.H2.R3.H2: for `4/5 ≤ σ ≤ 1`,
`zetaZeroCount σ 2 ≤ zetaZeroCount (4/5) 2`.

Proof. The zero count is monotone: the rectangle `σ ≤ Re s ≤ 1, 0 < Im s ≤ 2` lies inside the
rectangle `4/5 ≤ Re s ≤ 1, 0 < Im s ≤ 2`, both meet the zeros of `ζ` in a finite set
(`zetaZeroSet_finite`), and a multiplicity-weighted count over a finite set only grows on a
larger set (the order of a zero is a natural number, so the extra terms are nonnegative).
This is the monotonicity argument used inside the reduction itself.
-/

namespace OMA.DensityHypothesisR1H2R3H2Proof

open DensityHypothesis

theorem finite_zero_support {S : Set ℂ} {σ T : ℝ}
    (hS : S ⊆ {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ T}) :
    (S ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite :=
  (zetaZeroSet_finite σ T).subset fun z hz => by
    have hh := hS hz.1
    have hzero : riemannZeta z = 0 := by
      by_contra hn
      exact hz.2 (Complex.analyticOrderNatAt_eq_zero_of_ne_zero hn)
    exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2, hzero⟩

theorem count_mono {σ τ T U : ℝ} (hσ : σ ≤ τ) (hT : T ≤ U) :
    zetaZeroCount τ T ≤ zetaZeroCount σ U := by
  let A := {z : ℂ | τ ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ T}
  let B := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ U}
  have hAB : A ⊆ B := fun z hz => ⟨hσ.trans hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.trans hT⟩
  have hB := finite_zero_support (σ := σ) (T := U) (S := B) Set.Subset.rfl
  have hA := finite_zero_support hAB
  change Complex.zeroCountOn riemannZeta A ≤ Complex.zeroCountOn riemannZeta B
  unfold Complex.zeroCountOn
  rw [finsum_mem_eq_sum _ hA, finsum_mem_eq_sum _ hB]
  apply Finset.sum_le_sum_of_subset
  intro z hz
  rw [Set.Finite.mem_toFinset] at hz ⊢
  exact ⟨hAB hz.1, hz.2⟩

end OMA.DensityHypothesisR1H2R3H2Proof

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3.H2 := by
  intro σ hσ _
  exact OMA.DensityHypothesisR1H2R3H2Proof.count_mono hσ le_rfl
