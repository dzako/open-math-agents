import OMAStatements.S_mo_208109

/-!
# Spectral second-moment bounds for distance and squared-distance matrices

Credit: @Oceanswave

For any real symmetric matrix `A`, the spectral theorem gives
`∑ i, (hA.eigenvalues i) ^ 2 = (A * A).trace = ∑ i, ∑ j, (A i j) ^ 2`.
Applying this to the distance matrix `D x` and squared-distance matrix `H x` gives
`sD = ∑ i, ∑ j, H x i j` and `sH = ∑ i, ∑ j, (H x i j) ^ 2`.
Since every entry of `H x` is nonnegative, the two inequalities follow from
`sum_sq_le_sq_sum_of_nonneg` and Cauchy–Schwarz (`sq_sum_le_card_mul_sum_sq`).
-/

open OMA.S_mo_208109 Matrix

private lemma sum_sq_eigenvalues_eq_sum_sq_entries {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    ∑ i, (hA.eigenvalues i) ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := by
  have htr : (A * A).trace = ∑ i, (hA.eigenvalues i) ^ 2 := by
    conv_lhs =>
      rw [hA.spectral_theorem, ← map_mul,
        Matrix.diagonal_mul_diagonal, Unitary.conjStarAlgAut_apply,
        Matrix.trace_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul,
        Matrix.trace_diagonal]
    simp [sq]
  have hsym : ∀ i j, A j i = A i j := fun i j => by
    have hij := congr_fun (congr_fun hA i) j
    simpa [Matrix.conjTranspose_apply] using hij
  rw [← htr]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hsym i j, sq]

theorem OMA.solution : type_of% @OMA.S_mo_208109.main := by
  intro n d x
  have hD : (D x).IsHermitian := by
    show (D x)ᴴ = D x
    ext i j
    simp [D, Matrix.conjTranspose_apply, dist_comm]
  have hH : (H x).IsHermitian := by
    show (H x)ᴴ = H x
    ext i j
    simp [H, Matrix.conjTranspose_apply, dist_comm]
  refine ⟨hD, hH, ?_⟩
  dsimp only
  have hsD : ∑ i, (hD.eigenvalues i) ^ 2 = ∑ i, ∑ j, H x i j := by
    rw [sum_sq_eigenvalues_eq_sum_sq_entries hD]
    simp [D, H]
  have hsH : ∑ i, (hH.eigenvalues i) ^ 2 = ∑ i, ∑ j, (H x i j) ^ 2 :=
    sum_sq_eigenvalues_eq_sum_sq_entries hH
  let f : Fin n × Fin n → ℝ := fun p => H x p.1 p.2
  have hf_nonneg : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)), 0 ≤ f p := fun p _ => by
    simp [f, H]
  have hsD_prod : ∑ i, ∑ j, H x i j = ∑ p : Fin n × Fin n, f p :=
    (Fintype.sum_prod_type f).symm
  have hsH_prod : ∑ i, ∑ j, (H x i j) ^ 2 = ∑ p : Fin n × Fin n, (f p) ^ 2 :=
    (Fintype.sum_prod_type fun p => (f p) ^ 2).symm
  refine ⟨hsD, ?_, ?_⟩
  · rw [hsD, hsH, hsD_prod, hsH_prod]
    exact Finset.sum_sq_le_sq_sum_of_nonneg hf_nonneg
  · rw [hsD, hsH, hsD_prod, hsH_prod]
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n × Fin n))) (f := f)
    simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, sq] using hcs
