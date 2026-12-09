import OMAStatements.S_mo_410423

namespace OMA.P_mo_410423

open scoped Matrix.Norms.Frobenius

private noncomputable def hermToFun (n : ℕ) :
    OMA.S_mo_410423.HermitianSpace n →ₗ[ℝ] (Fin n × Fin n → ℝ) where
  toFun X p := if p.1 ≤ p.2 then ((X : OMA.S_mo_410423.Square n) p.1 p.2).re
    else ((X : OMA.S_mo_410423.Square n) p.2 p.1).im
  map_add' X Y := by
    ext p
    by_cases hp : p.1 ≤ p.2 <;> simp [hp]
  map_smul' r X := by
    ext p
    by_cases hp : p.1 ≤ p.2 <;> simp [hp]

private def funToMat (n : ℕ) (f : Fin n × Fin n → ℝ) : OMA.S_mo_410423.Square n :=
  fun i j =>
    if i = j then (f (i, j) : ℂ)
    else if i < j then ⟨f (i, j), f (j, i)⟩
    else ⟨f (j, i), -f (i, j)⟩

private lemma funToMat_mem (n : ℕ) (f : Fin n × Fin n → ℝ) :
    funToMat n f ∈ selfAdjoint.submodule ℝ (OMA.S_mo_410423.Square n) := by
  change funToMat n f ∈ selfAdjoint (OMA.S_mo_410423.Square n)
  rw [selfAdjoint.mem_iff]
  ext i j
  simp only [Matrix.star_apply, funToMat, RCLike.star_def]
  rcases lt_trichotomy i j with hij | rfl | hij
  · have hji : ¬ (j = i) := hij.ne'
    have hjlt : ¬ (j < i) := not_lt_of_gt hij
    simp [hij.ne, hij, hji, hjlt, Complex.ext_iff]
  · simp
  · have hij' : ¬ (i = j) := hij.ne'
    have hilt : ¬ (i < j) := not_lt_of_gt hij
    simp [hij.ne, hij, hij', hilt, Complex.ext_iff]

private noncomputable def hermitianEquiv (n : ℕ) :
    OMA.S_mo_410423.HermitianSpace n ≃ₗ[ℝ] (Fin n × Fin n → ℝ) where
  toLinearMap := hermToFun n
  invFun f := ⟨funToMat n f, funToMat_mem n f⟩
  left_inv X := by
    ext i j
    have hX : star (X : OMA.S_mo_410423.Square n) = (X : OMA.S_mo_410423.Square n) :=
      selfAdjoint.mem_iff.mp X.2
    have hji : star ((X : OMA.S_mo_410423.Square n) j i) = (X : OMA.S_mo_410423.Square n) i j := by
      have := congrArg (fun M : OMA.S_mo_410423.Square n => M i j) hX
      simpa [Matrix.star_apply] using this
    simp only [hermToFun, funToMat]
    rcases lt_trichotomy i j with hij | rfl | hij
    · have hle : i ≤ j := hij.le
      have hnle : ¬ (j ≤ i) := not_le_of_gt hij
      simp [hij.ne, hij, hle, hnle]
    · have him : ((X : OMA.S_mo_410423.Square n) i i).im = 0 := by
        have := congrArg Complex.im hji
        simp only [RCLike.star_def, Complex.conj_im] at this
        linarith
      simp [Complex.ext_iff, him]
    · have hij' : ¬ (i = j) := hij.ne'
      have hilt : ¬ (i < j) := not_lt_of_gt hij
      have hnle : ¬ (i ≤ j) := not_le_of_gt hij
      have hle : j ≤ i := hij.le
      have hre := congrArg Complex.re hji
      have him := congrArg Complex.im hji
      simp only [RCLike.star_def, Complex.conj_re, Complex.conj_im] at hre him
      simp [hij', hilt, hnle, hle, hre, him]
  right_inv f := by
    ext p
    rcases p with ⟨i, j⟩
    simp only [hermToFun, funToMat]
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij.le, hij.ne, hij]
    · simp
    · simp [not_le_of_gt hij, hij.ne, hij]

private noncomputable def toCoords (n : ℕ) :
    OMA.S_mo_410423.Square n →ₗ[ℝ] OMA.S_mo_410423.Coordinates n where
  toFun M := WithLp.toLp 2 (fun p : Bool × (Fin n × Fin n) =>
    if p.1 then (M p.2.1 p.2.2).im else (M p.2.1 p.2.2).re)
  map_add' M N := by
    ext p
    by_cases hp : p.1 <;> simp [hp]
  map_smul' r M := by
    ext p
    by_cases hp : p.1 <;> simp [hp]

private lemma toCoords_norm_sq (n : ℕ) (M : OMA.S_mo_410423.Square n) :
    ‖toCoords n M‖ ^ 2 = ‖M‖ ^ 2 := by
  have h1 : ‖toCoords n M‖ ^ 2 =
      ∑ p : Bool × (Fin n × Fin n), ‖(toCoords n M) p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  have h2 : ‖M‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by
      refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
      positivity)]
    simp
  rw [h1, h2, Fintype.sum_prod_type, Fintype.sum_bool]
  simp [toCoords]
  have hpair : ∀ i j : Fin n, (M i j).im ^ 2 + (M i j).re ^ 2 = ‖M i j‖ ^ 2 := fun i j => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq, add_comm]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => hpair i j

end OMA.P_mo_410423

/-- Proof showing `dim_ℝ Herm_n = n²` and casting the weighted Hermitian commutation objective
as a linear least-squares residual over `WithLp 2 (Coordinates n × Coordinates n)`. -/
theorem OMA.solution : type_of% @OMA.S_mo_410423.main := by
  intro n A B α β hα hβ
  constructor
  · rw [(OMA.P_mo_410423.hermitianEquiv n).finrank_eq, Module.finrank_fintype_fun_eq_card,
      Fintype.card_prod, Fintype.card_fin, sq]
  · let L : OMA.S_mo_410423.HermitianSpace n →ₗ[ℝ] OMA.S_mo_410423.Residual n :=
      { toFun := fun X => WithLp.toLp 2
          (Real.sqrt α • OMA.P_mo_410423.toCoords n (X : OMA.S_mo_410423.Square n),
           Real.sqrt β • OMA.P_mo_410423.toCoords n
             ((X : OMA.S_mo_410423.Square n) * (B : OMA.S_mo_410423.Square n) -
              (B : OMA.S_mo_410423.Square n) * (X : OMA.S_mo_410423.Square n)))
        map_add' := fun X Y => by
          rw [← WithLp.toLp_add]
          congr 1
          apply Prod.ext
          · simp
          · simp only [Prod.snd_add, Submodule.coe_add, add_mul, mul_add, map_add, map_sub,
              smul_add, smul_sub]
            abel
        map_smul' := fun r X => by
          rw [RingHom.id_apply, ← WithLp.toLp_smul]
          congr 1
          apply Prod.ext
          · simp [smul_smul]
            rw [mul_comm r]
          · simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub, smul_smul]
            try simp only [← map_sub]
            try rw [mul_comm r] }
    let y : OMA.S_mo_410423.Residual n :=
      WithLp.toLp 2 (Real.sqrt α • OMA.P_mo_410423.toCoords n (A : OMA.S_mo_410423.Square n), 0)
    refine ⟨L, y, fun X => ?_⟩
    have hdiff : L X - y = WithLp.toLp 2
        (Real.sqrt α • OMA.P_mo_410423.toCoords n
          ((X : OMA.S_mo_410423.Square n) - (A : OMA.S_mo_410423.Square n)),
         Real.sqrt β • OMA.P_mo_410423.toCoords n
          ((X : OMA.S_mo_410423.Square n) * (B : OMA.S_mo_410423.Square n) -
           (B : OMA.S_mo_410423.Square n) * (X : OMA.S_mo_410423.Square n))) := by
      show L X - y = _
      dsimp only [L, y]
      rw [← WithLp.toLp_sub]
      congr 1
      apply Prod.ext <;> simp [map_sub, smul_sub]
    rw [hdiff, WithLp.prod_norm_sq_eq_of_L2]
    change ‖Real.sqrt α • OMA.P_mo_410423.toCoords n
          ((X : OMA.S_mo_410423.Square n) - (A : OMA.S_mo_410423.Square n))‖ ^ 2 +
        ‖Real.sqrt β • OMA.P_mo_410423.toCoords n
          ((X : OMA.S_mo_410423.Square n) * (B : OMA.S_mo_410423.Square n) -
           (B : OMA.S_mo_410423.Square n) * (X : OMA.S_mo_410423.Square n))‖ ^ 2 = _
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, mul_pow, Real.sq_sqrt hα.le, Real.sq_sqrt hβ.le,
      OMA.P_mo_410423.toCoords_norm_sq, OMA.P_mo_410423.toCoords_norm_sq]
