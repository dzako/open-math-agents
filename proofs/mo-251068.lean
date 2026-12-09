import OMAStatements.S_mo_251068

open MvPolynomial Finset OMA.S_mo_251068

namespace OMA.S_mo_251068_Proof

private lemma prod_monomial {ι : Type*} (s : Finset ι)
    (e : ι → (Fin 2 →₀ ℕ)) (w : ι → Polynomial ℚ) :
    (∏ i ∈ s, MvPolynomial.monomial (e i) (w i)) =
      MvPolynomial.monomial (∑ i ∈ s, e i) (∏ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [MvPolynomial.monomial_zero']
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, MvPolynomial.monomial_mul,
        Finset.sum_insert ha, Finset.prod_insert ha]

private lemma sum_degree_eq_iff {n d : ℕ} (m : Fin (d + 1) → Fin (n + 1)) :
    (∑ j : Fin (d + 1), degree (m j : ℕ) ((j : ℕ) * (m j : ℕ))) = degree n d ↔
      (∑ j : Fin (d + 1), (m j : ℕ)) = n ∧
      (∑ j : Fin (d + 1), (j : ℕ) * (m j : ℕ)) = d := by
  constructor
  · intro h
    constructor
    · have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
      simpa [degree, Finsupp.finsetSum_apply] using h0
    · have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
      simpa [degree, Finsupp.finsetSum_apply] using h1
  · rintro ⟨hn, hd⟩
    ext i
    fin_cases i
    · simpa [degree, Finsupp.finsetSum_apply] using hn
    · simpa [degree, Finsupp.finsetSum_apply] using hd

private lemma main_proof : ∀ n d : ℕ,
    MvPolynomial.coeff (degree n d) (∏ j : Fin (d + 1), factor n j) =
      ∑ multiplicity ∈ (Finset.univ : Finset (Fin (d + 1) → Fin (n + 1))).filter
        (fun m => (∑ j : Fin (d + 1), (m j : ℕ)) = n ∧
          (∑ j : Fin (d + 1), (j : ℕ) * (m j : ℕ)) = d),
        ∏ j, weight (multiplicity j) := by
  intro n d
  unfold factor
  rw [Finset.prod_univ_sum]
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ m : Fin (d + 1) → Fin (n + 1),
      MvPolynomial.coeff (degree n d)
        (∏ j : Fin (d + 1), MvPolynomial.monomial (degree (m j : ℕ) ((j : ℕ) * (m j : ℕ)))
          (weight (m j : ℕ))) =
      if (∑ j : Fin (d + 1), (m j : ℕ)) = n ∧ (∑ j : Fin (d + 1), (j : ℕ) * (m j : ℕ)) = d
      then ∏ j : Fin (d + 1), weight (m j : ℕ) else 0 := by
    intro m
    rw [prod_monomial, MvPolynomial.coeff_monomial]
    by_cases h : (∑ j : Fin (d + 1), (m j : ℕ)) = n ∧ (∑ j : Fin (d + 1), (j : ℕ) * (m j : ℕ)) = d
    · rw [if_pos ((sum_degree_eq_iff m).mpr h), if_pos h]
    · rw [if_neg (fun heq => h ((sum_degree_eq_iff m).mp heq)), if_neg h]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Fintype.piFinset_univ]

end OMA.S_mo_251068_Proof

theorem OMA.solution : type_of% @OMA.S_mo_251068.main :=
  OMA.S_mo_251068_Proof.main_proof
