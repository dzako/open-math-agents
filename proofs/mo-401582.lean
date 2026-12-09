import OMAStatements.S_mo_401582
import Mathlib

/-!
Let S be the union of the supports. The even moments and the quadratic values give
equality of all moments of order j < 2d, i.e. the sum over S of (a r - b r) r^j vanishes.
Hence the sum of (a r - b r) P(r) vanishes for each polynomial P of degree < 2d. For r0 in S
take P the product of (X - s) over s in S minus r0 (degree card S - 1 < 2d): only the r0 term
survives and P(r0) is nonzero, so a r0 = b r0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_401582.main := by
  intro h d a b hh ha hb hk
  set S := a.support ∪ b.support
  have hsa : a.support ⊆ S := Finset.subset_union_left
  have hsb : b.support ⊆ S := Finset.subset_union_right
  have hmom : ∀ f : ℝ →₀ ℝ, f.support ⊆ S → ∀ k,
      OMA.S_mo_401582.moment f k = ∑ r ∈ S, f r * r ^ k := fun f hf _ =>
    Finsupp.sum_of_support_subset f hf _ (fun _ _ => zero_mul _)
  have hquad : ∀ f : ℝ →₀ ℝ, f.support ⊆ S → ∀ k,
      OMA.S_mo_401582.quadraticValue f h k = ∑ r ∈ S, f r * ((1 - r) / h) * r ^ (2 * k) :=
    fun f hf _ => Finsupp.sum_of_support_subset f hf _ (fun _ _ => by ring)
  have hsplit : ∀ f : ℝ →₀ ℝ, ∀ k, ∑ r ∈ S, f r * ((1 - r) / h) * r ^ (2 * k) =
      (∑ r ∈ S, f r * r ^ (2 * k) - ∑ r ∈ S, f r * r ^ (2 * k + 1)) / h := by
    intro f k
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  have hE : ∀ j < 2 * d, ∑ r ∈ S, (a r - b r) * r ^ j = 0 := by
    intro j hj
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
    · have hk' : k < d := by omega
      have h1 := (hk k hk').1
      rw [hmom a hsa, hmom b hsb] at h1
      simp only [sub_mul, Finset.sum_sub_distrib, h1, sub_self]
    · have hk' : k < d := by omega
      have h1 := (hk k hk').1
      have h2 := (hk k hk').2
      rw [hmom a hsa, hmom b hsb] at h1
      rw [hquad a hsa, hquad b hsb, hsplit a, hsplit b, h1] at h2
      have h5 := sub_right_inj.1 ((div_left_inj' hh).1 h2)
      simp only [sub_mul, Finset.sum_sub_distrib, h5, sub_self]
  have hP : ∀ P : Polynomial ℝ, P.natDegree < 2 * d →
      ∑ r ∈ S, (a r - b r) * P.eval r = 0 := by
    intro P hP
    simp_rw [Polynomial.eval_eq_sum_range' hP, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i hi => ?_
    have := hE i (Finset.mem_range.1 hi)
    calc ∑ r ∈ S, (a r - b r) * (P.coeff i * r ^ i)
        = P.coeff i * ∑ r ∈ S, (a r - b r) * r ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          ring
      _ = 0 := by rw [this, mul_zero]
  have hS2 : S.card ≤ 2 * d := (Finset.card_union_le _ _).trans (by omega)
  ext r0
  by_cases hr0 : r0 ∈ S
  · let P : Polynomial ℝ := ∏ s ∈ S.erase r0, (Polynomial.X - Polynomial.C s)
    have hdeg : P.natDegree < 2 * d := by
      calc P.natDegree ≤ ∑ s ∈ S.erase r0, (Polynomial.X - Polynomial.C s).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ = (S.erase r0).card := by simp
        _ < 2 * d := by
          rw [Finset.card_erase_of_mem hr0]
          have := Finset.card_pos.2 ⟨r0, hr0⟩
          omega
    have hev := hP P hdeg
    have hev2 : ∑ r ∈ S, (a r - b r) * P.eval r = (a r0 - b r0) * P.eval r0 := by
      refine Finset.sum_eq_single r0 (fun r hr hne => ?_) (fun h => absurd hr0 h)
      have : P.eval r = 0 := by
        simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne, hr⟩) (sub_self r)
      rw [this, mul_zero]
    have hne : P.eval r0 ≠ 0 := by
      simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      exact Finset.prod_ne_zero_iff.2 fun s hs => sub_ne_zero.2 (Finset.ne_of_mem_erase hs).symm
    rw [hev2] at hev
    exact sub_eq_zero.1 ((mul_eq_zero.1 hev).resolve_right hne)
  · have h1 : r0 ∉ a.support := fun h => hr0 (hsa h)
    have h2 : r0 ∉ b.support := fun h => hr0 (hsb h)
    rw [Finsupp.notMem_support_iff.1 h1, Finsupp.notMem_support_iff.1 h2]
