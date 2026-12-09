import OMAStatements.S_mo_387043
import Mathlib

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

namespace OMA_mo_387043_proof

private lemma exp_smul_hermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (s : ℝ) :
    exp (s • A) =
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        diagonal (fun i => Real.exp (s * hA.eigenvalues i)) *
        star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
  let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  let u : (Matrix (Fin n) (Fin n) ℝ)ˣ :=
    Units.mk U (star U) (Unitary.coe_mul_star_self hA.eigenvectorUnitary)
      (Unitary.coe_star_mul_self hA.eigenvectorUnitary)
  have hspec : A = (u : Matrix (Fin n) (Fin n) ℝ) * diagonal hA.eigenvalues *
      ((u⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) := by
    simpa [u, U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem
  have hsA : s • A = (u : Matrix (Fin n) (Fin n) ℝ) *
      diagonal (fun i => s * hA.eigenvalues i) *
      ((u⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) := by
    conv_lhs => rw [hspec]
    rw [← smul_mul_assoc, ← mul_smul_comm]
    congr 2
    ext i j
    by_cases h : i = j <;> simp [h]
  conv_lhs => rw [hsA]
  rw [Matrix.exp_units_conj, Matrix.exp_diagonal]
  have hexp : exp (fun i => s * hA.eigenvalues i) =
      fun i => Real.exp (s * hA.eigenvalues i) := by
    rw [Pi.exp_def]
    ext i
    rw [Real.exp_eq_exp_ℝ]
  rw [hexp]
  rfl

private lemma entry_abs_le_l2_opNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |M i j| ≤ ‖M‖ := by
  let e : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have he : ‖e‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ k : Fin n, ‖e.ofLp k‖ ^ 2 = 1 := by
      simp [e, Pi.single_apply]
    rw [hsum, Real.sqrt_one]
  have h1 : |M i j| = ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M e).ofLp i‖ := by
    simp [e, Matrix.mulVec_single, MulOpposite.op_one]
  have h2 : ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M e).ofLp i‖ ≤
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M e‖ :=
    PiLp.norm_apply_le _ i
  have h3 : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M e‖ ≤
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M‖ * ‖e‖ :=
    ContinuousLinearMap.le_opNorm _ e
  rw [he, mul_one, Matrix.l2_opNorm_toEuclideanCLM] at h3
  exact h1 ▸ h2.trans h3

private lemma l2_opNorm_le_sum_abs {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖M‖ ≤ ∑ i, ∑ j, |M i j| := by
  set S : ℝ := ∑ i, ∑ j, |M i j|
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  rw [← Matrix.l2_opNorm_toEuclideanCLM M]
  refine ContinuousLinearMap.opNorm_le_bound _ hS fun x => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hS (norm_nonneg x))).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  have hrow : ∀ i : Fin n,
      ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M x).ofLp i‖ ≤ (∑ j, |M i j|) * ‖x‖ := by
    intro i
    rw [Matrix.ofLp_toEuclideanCLM, Real.norm_eq_abs, Matrix.mulVec, dotProduct]
    calc |∑ j, M i j * x.ofLp j|
        ≤ ∑ j, |M i j * x.ofLp j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |M i j| * ‖x.ofLp j‖ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [abs_mul, Real.norm_eq_abs]
      _ ≤ ∑ j, |M i j| * ‖x‖ := Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (abs_nonneg _)
      _ = (∑ j, |M i j|) * ‖x‖ := (Finset.sum_mul _ _ _).symm
  have hsq_sum : ∑ i : Fin n, (∑ j, |M i j|) ^ 2 ≤ S ^ 2 := by
    calc ∑ i : Fin n, (∑ j, |M i j|) ^ 2
        = ∑ i : Fin n, (∑ j, |M i j|) * (∑ j, |M i j|) := by
            refine Finset.sum_congr rfl fun i _ => sq _
      _ ≤ ∑ i : Fin n, (∑ j, |M i j|) * S := by
            refine Finset.sum_le_sum fun i _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun j _ => abs_nonneg _)
            exact Finset.single_le_sum (f := fun k => ∑ j, |M k j|)
              (fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
              (Finset.mem_univ i)
      _ = S * S := (Finset.sum_mul _ _ _).symm
      _ = S ^ 2 := (sq S).symm
  calc ∑ i : Fin n, ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M x).ofLp i‖ ^ 2
      ≤ ∑ i : Fin n, ((∑ j, |M i j|) * ‖x‖) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2
    _ = (∑ i : Fin n, (∑ j, |M i j|) ^ 2) * ‖x‖ ^ 2 := by
          simp_rw [mul_pow, ← Finset.sum_mul]
    _ ≤ S ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hsq_sum (sq_nonneg _)
    _ = (S * ‖x‖) ^ 2 := (mul_pow S ‖x‖ 2).symm

end OMA_mo_387043_proof

theorem OMA.solution : type_of% @OMA.S_mo_387043.main := by
  intro n A B hA hB
  let UA : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  let UB : Matrix (Fin n) (Fin n) ℝ := hB.eigenvectorUnitary
  let W : Matrix (Fin n) (Fin n) ℝ := star UA * UB
  let Y : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t =>
    diagonal (fun i => Real.exp ((t / 2) * hA.eigenvalues i)) * W *
      diagonal (fun j => Real.exp ((t / 2) * hB.eigenvalues j))
  have hnorm_eq : ∀ t : ℝ,
      ‖exp ((t / 2) • B) * exp (t • A) * exp ((t / 2) • B)‖ = ‖Y t‖ ^ 2 := by
    intro t
    have hsplit : t • A = (t / 2) • A + (t / 2) • A := by
      rw [← add_smul]
      congr 1
      ring
    have hexpA : exp (t • A) = exp ((t / 2) • A) * exp ((t / 2) • A) := by
      rw [hsplit, Matrix.exp_add_of_commute _ _ (Commute.refl _)]
    have hEA : (exp ((t / 2) • A))ᴴ = exp ((t / 2) • A) := by
      rw [← Matrix.exp_conjTranspose, conjTranspose_smul, star_trivial, hA.eq]
    have hEB : (exp ((t / 2) • B))ᴴ = exp ((t / 2) • B) := by
      rw [← Matrix.exp_conjTranspose, conjTranspose_smul, star_trivial, hB.eq]
    let X : Matrix (Fin n) (Fin n) ℝ := exp ((t / 2) • A) * exp ((t / 2) • B)
    have hM : exp ((t / 2) • B) * exp (t • A) * exp ((t / 2) • B) = Xᴴ * X := by
      dsimp only [X]
      rw [conjTranspose_mul, hEA, hEB, hexpA]
      simp only [Matrix.mul_assoc]
    have hX : X = UA * Y t * star UB := by
      dsimp only [X, Y, W, UA, UB]
      rw [OMA_mo_387043_proof.exp_smul_hermitian hA (t / 2),
        OMA_mo_387043_proof.exp_smul_hermitian hB (t / 2)]
      simp only [Matrix.mul_assoc]
    have hXnorm : ‖X‖ = ‖Y t‖ := by
      rw [hX]
      have h1 : ‖UA * Y t * star UB‖ = ‖UA * Y t‖ := by
        simpa [UB, Unitary.coe_star] using
          CStarRing.norm_mul_coe_unitary (UA * Y t) (star hB.eigenvectorUnitary)
      have h2 : ‖UA * Y t‖ = ‖Y t‖ :=
        CStarRing.norm_coe_unitary_mul hA.eigenvectorUnitary (Y t)
      exact h1.trans h2
    rw [hM, Matrix.l2_opNorm_conjTranspose_mul_self, hXnorm, sq]
  have hYentry : ∀ (t : ℝ) (i j : Fin n),
      Y t i j = W i j * Real.exp ((t / 2) * (hA.eigenvalues i + hB.eigenvalues j)) := by
    intro t i j
    simp only [Y, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [mul_add, Real.exp_add]
    ring
  constructor
  · rintro ⟨C, hC⟩ i j hWij
    by_contra hnot
    have hpos : 0 < hA.eigenvalues i + hB.eigenvalues j := lt_of_not_ge hnot
    set α : ℝ := hA.eigenvalues i + hB.eigenvalues j
    have hW2 : 0 < (W i j) ^ 2 := sq_pos_of_ne_zero hWij
    set t : ℝ := max 0 ((max C 0 + 1) / ((W i j) ^ 2 * α))
    have ht0 : 0 ≤ t := le_max_left _ _
    have ht1 : (max C 0 + 1) / ((W i j) ^ 2 * α) ≤ t := le_max_right _ _
    have hden_pos : 0 < (W i j) ^ 2 * α := mul_pos hW2 hpos
    have hmul_ge : max C 0 + 1 ≤ (W i j) ^ 2 * (t * α) := by
      have h1 := (div_le_iff₀ hden_pos).mp ht1
      linarith
    have hexp_ge : 1 + t * α ≤ Real.exp (t * α) := by
      linarith [Real.add_one_le_exp (t * α)]
    have hYsq : (Y t i j) ^ 2 = (W i j) ^ 2 * Real.exp (t * α) := by
      rw [hYentry t i j, mul_pow, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    have hle_norm : (Y t i j) ^ 2 ≤ ‖Y t‖ ^ 2 := by
      have h1 := OMA_mo_387043_proof.entry_abs_le_l2_opNorm (Y t) i j
      calc (Y t i j) ^ 2 = |Y t i j| ^ 2 := (sq_abs _).symm
        _ ≤ ‖Y t‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hbound : ‖Y t‖ ^ 2 ≤ C := by
      rw [← hnorm_eq t]
      exact hC t ht0
    have hbig : C < (W i j) ^ 2 * Real.exp (t * α) := by
      have h1 : (W i j) ^ 2 * (1 + t * α) ≤ (W i j) ^ 2 * Real.exp (t * α) :=
        mul_le_mul_of_nonneg_left hexp_ge hW2.le
      have hCmax : C ≤ max C 0 := le_max_left _ _
      nlinarith
    linarith [hYsq ▸ hle_norm]
  · intro hcond
    refine ⟨(∑ i, ∑ j, |W i j|) ^ 2, fun t ht => ?_⟩
    rw [hnorm_eq t]
    have hYle : ‖Y t‖ ≤ ∑ i, ∑ j, |W i j| := by
      refine (OMA_mo_387043_proof.l2_opNorm_le_sum_abs (Y t)).trans ?_
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [hYentry t i j, abs_mul, abs_of_pos (Real.exp_pos _)]
      by_cases hWij : W i j = 0
      · simp [hWij]
      · have hle0 : hA.eigenvalues i + hB.eigenvalues j ≤ 0 := hcond i j hWij
        have harg : (t / 2) * (hA.eigenvalues i + hB.eigenvalues j) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) hle0
        have hexp_le : Real.exp ((t / 2) * (hA.eigenvalues i + hB.eigenvalues j)) ≤ 1 :=
          Real.exp_le_one_iff.mpr harg
        calc |W i j| * Real.exp ((t / 2) * (hA.eigenvalues i + hB.eigenvalues j))
            ≤ |W i j| * 1 := mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
          _ = |W i j| := mul_one _
    exact pow_le_pow_left₀ (norm_nonneg _) hYle 2
