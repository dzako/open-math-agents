import OMAStatements.S_mo_304315
import Mathlib

open MvPolynomial

private lemma coeff_mul_homog_two_eq_zero {k σ : Type} [Field k]
    (r q : MvPolynomial σ k) (hq : q.IsHomogeneous 2)
    (d : σ →₀ ℕ) (hd : Finsupp.weight 1 d = 1) :
    coeff d (r * q) = 0 := by
  classical
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hsum : x.1 + x.2 = d := by simpa using hx
  have hdeg : Finsupp.weight 1 x.1 + Finsupp.weight 1 x.2 = 1 := by
    rw [← map_add, hsum, hd]
  have hq0 : coeff x.2 q = 0 := by
    by_contra hne
    have h2 : Finsupp.weight 1 x.2 = 2 := hq hne
    omega
  rw [hq0, mul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_304315.main := by
  intro k σ _ q₁ q₂ hq₁ hq₂ hprime a b u v hu hv hu0 hv0 heq
  let P : Ideal (MvPolynomial σ k) := Ideal.span ({q₁, q₂} : Set (MvPolynomial σ k))
  have hq1P : q₁ ∈ P := Ideal.subset_span (by simp)
  have hq2P : q₂ ∈ P := Ideal.subset_span (by simp)
  have huvP : u * v ∈ P := by
    rw [← heq]
    exact P.add_mem (P.mul_mem_left (C a) hq1P) (P.mul_mem_left (C b) hq2P)
  have hnotmem : ∀ w : MvPolynomial σ k, w.IsHomogeneous 1 → w ≠ 0 → w ∉ P := by
    intro w hw hw0 hwP
    obtain ⟨r₁, r₂, hr⟩ := Ideal.mem_span_pair.mp hwP
    have hne : w.support.Nonempty := MvPolynomial.support_nonempty.mpr hw0
    rcases hne with ⟨d, hd⟩
    have hdw : coeff d w ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hd1 : Finsupp.weight 1 d = 1 := hw hdw
    have h0 : coeff d w = 0 := by
      rw [← hr, coeff_add, coeff_mul_homog_two_eq_zero r₁ q₁ hq₁ d hd1,
        coeff_mul_homog_two_eq_zero r₂ q₂ hq₂ d hd1, add_zero]
    exact hdw h0
  rcases hprime.mem_or_mem huvP with huP | hvP
  · exact hnotmem u hu hu0 huP
  · exact hnotmem v hv hv0 hvP
