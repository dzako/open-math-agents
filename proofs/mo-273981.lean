import OMAStatements.S_mo_273981
import Mathlib

/-!
# Disproof of OMA.S_mo_273981.main

We show that the coordinate ring of `V_N^σ` is not reduced already for `r = 2`, `N = 1`.
Writing `M(X) = M₀ + M₁ X` over the quotient ring `R`, the defining equations give
`M₀ᵀ * M₀ = 1`, `M₀ᵀ * M₁ = M₁ᵀ * M₀`, and `M₁ᵀ * M₁ = 0`. Since `M₀ᵀ * M₀ = 1` over a
commutative ring implies `M₀ * M₀ᵀ = 1`, the matrix `B := M₀ᵀ * M₁` is symmetric and
satisfies `B * B = 0`, which yields `(tr B)^3 = 0` in `R`.
On the other hand, evaluating `M₀ ↦ I₂` and `M₁ ↦ T • I₂` into `ℂ[T]` sends every
generator of `involutionIdeal 2 1` to a multiple of `T^2`, whereas `tr (M₀ᵀ * M₁)` maps
to `2 * T`, so `tr (M₀ᵀ * M₁) ∉ involutionIdeal 2 1` and `tr B` is a nonzero nilpotent.
-/

open Matrix

namespace OMA.P_mo_273981

private noncomputable def A0 (i j : Fin 2) :
    MvPolynomial (OMA.S_mo_273981.CoeffIdx 2 1) ℂ :=
  MvPolynomial.X (i, j, 0)

private noncomputable def A1 (i j : Fin 2) :
    MvPolynomial (OMA.S_mo_273981.CoeffIdx 2 1) ℂ :=
  MvPolynomial.X (i, j, 1)

private noncomputable def trBPoly :
    MvPolynomial (OMA.S_mo_273981.CoeffIdx 2 1) ℂ :=
  ∑ i : Fin 2, ∑ k : Fin 2, A0 k i * A1 k i

private noncomputable def evalPhi :
    MvPolynomial (OMA.S_mo_273981.CoeffIdx 2 1) ℂ →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval fun idx =>
    if idx.1 = idx.2.1 then
      if idx.2.2 = 0 then (1 : Polynomial ℂ) else Polynomial.X
    else 0

private lemma poly_map_generic (i j : Fin 2) :
    (OMA.S_mo_273981.genericMatrix 2 1 i j).map evalPhi.toRingHom =
      if i = j then
        Polynomial.C (1 : Polynomial ℂ) + Polynomial.C Polynomial.X * Polynomial.X
      else 0 := by
  dsimp [OMA.S_mo_273981.genericMatrix]
  rw [Fin.sum_univ_two]
  simp only [Polynomial.map_add, Polynomial.map_monomial, RingHom.coe_coe,
    evalPhi, MvPolynomial.aeval_X, Fin.val_zero, Fin.val_one]
  by_cases hij : i = j
  · subst hij
    simp [(by decide : (1 : Fin 2) ≠ 0), Polynomial.monomial_zero_left,
      ← Polynomial.C_mul_X_eq_monomial]
  · simp [hij]

private lemma invIdeal_eval_coeff_one (p : MvPolynomial (OMA.S_mo_273981.CoeffIdx 2 1) ℂ)
    (hp : p ∈ OMA.S_mo_273981.involutionIdeal 2 1) :
    Polynomial.X ^ 2 ∣ evalPhi p := by
  have hmem : p ∈ (Ideal.span {(Polynomial.X : Polynomial ℂ) ^ 2}).comap evalPhi.toRingHom := by
    refine Ideal.span_le.mpr ?_ hp
    rintro z ⟨i, j, d, rfl⟩
    change evalPhi (Polynomial.coeff (OMA.S_mo_273981.involutionEq 2 1 i j) d) ∈
      Ideal.span {(Polynomial.X : Polynomial ℂ) ^ 2}
    have hce : evalPhi (Polynomial.coeff (OMA.S_mo_273981.involutionEq 2 1 i j) d) =
        Polynomial.coeff ((OMA.S_mo_273981.involutionEq 2 1 i j).map evalPhi.toRingHom) d :=
      (Polynomial.coeff_map evalPhi.toRingHom d).symm
    rw [hce]
    have hL : ∀ a b : Fin 2,
        (((OMA.S_mo_273981.genericMatrix 2 1).transpose.map
          (fun q => q.comp (-Polynomial.X))) a b).map evalPhi.toRingHom =
          if a = b then
            Polynomial.C (1 : Polynomial ℂ) - Polynomial.C Polynomial.X * Polynomial.X
          else 0 := by
      intro a b
      change ((OMA.S_mo_273981.genericMatrix 2 1 b a).comp (-Polynomial.X)).map evalPhi.toRingHom = _
      rw [Polynomial.map_comp, poly_map_generic b a]
      by_cases hab : a = b
      · subst hab
        simp only [ite_true, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.X_comp, Polynomial.map_neg, Polynomial.map_X]
        ring
      · have hba : b ≠ a := Ne.symm hab
        simp [hab, hba]
    have hmap_entry : (OMA.S_mo_273981.involutionEq 2 1 i j).map evalPhi.toRingHom =
        if i = j then - (Polynomial.C ((Polynomial.X : Polynomial ℂ) ^ 2) * Polynomial.X ^ 2)
        else 0 := by
      change (((OMA.S_mo_273981.genericMatrix 2 1).transpose.map (fun q => q.comp (-Polynomial.X)) *
          OMA.S_mo_273981.genericMatrix 2 1) i j -
          (1 : Matrix (Fin 2) (Fin 2) _) i j).map evalPhi.toRingHom = _
      rw [Matrix.mul_apply, Fin.sum_univ_two, Polynomial.map_sub, Polynomial.map_add,
        Polynomial.map_mul, Polynomial.map_mul,
        hL i 0, hL i 1, poly_map_generic 0 j, poly_map_generic 1 j]
      fin_cases i <;> fin_cases j <;> simp <;> ring
    rw [hmap_entry]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      rw [Polynomial.coeff_neg, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
      split_ifs with hd
      · exact Submodule.neg_mem _ (Ideal.subset_span (Set.mem_singleton _))
      · simp
    · simp [hij]
  rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Ideal.mem_span_singleton] at hmem
  exact hmem

end OMA.P_mo_273981

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273981.main) := by
  intro hmain
  have hred := hmain 2 1
  let I := OMA.S_mo_273981.involutionIdeal 2 1
  let R := MvPolynomial (OMA.S_mo_273981.CoeffIdx 2 1) ℂ ⧸ I
  let π : MvPolynomial (OMA.S_mo_273981.CoeffIdx 2 1) ℂ →+* R := Ideal.Quotient.mk I
  let M0 : Matrix (Fin 2) (Fin 2) R := fun i j => π (OMA.P_mo_273981.A0 i j)
  let M1 : Matrix (Fin 2) (Fin 2) R := fun i j => π (OMA.P_mo_273981.A1 i j)
  have hgen : ∀ (i j : Fin 2) (d : ℕ),
      π (Polynomial.coeff (OMA.S_mo_273981.involutionEq 2 1 i j) d) = 0 := by
    intro i j d
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, j, d, rfl⟩)
  have hcoeff_eq : ∀ i j : Fin 2,
      (OMA.S_mo_273981.involutionEq 2 1 i j) =
        Polynomial.C (∑ k : Fin 2, OMA.P_mo_273981.A0 k i * OMA.P_mo_273981.A0 k j -
            if i = j then 1 else 0) +
        Polynomial.C (∑ k : Fin 2, (OMA.P_mo_273981.A0 k i * OMA.P_mo_273981.A1 k j -
            OMA.P_mo_273981.A1 k i * OMA.P_mo_273981.A0 k j)) * Polynomial.X -
        Polynomial.C (∑ k : Fin 2, OMA.P_mo_273981.A1 k i * OMA.P_mo_273981.A1 k j) *
          Polynomial.X ^ 2 := by
    intro i j
    change (((OMA.S_mo_273981.genericMatrix 2 1).transpose.map (fun q => q.comp (-Polynomial.X)) *
        OMA.S_mo_273981.genericMatrix 2 1) i j -
        (1 : Matrix (Fin 2) (Fin 2) _) i j) = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    dsimp [OMA.S_mo_273981.genericMatrix, OMA.P_mo_273981.A0, OMA.P_mo_273981.A1]
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [Polynomial.monomial_zero_left, ← Polynomial.C_mul_X_eq_monomial] <;> ring
  have hM00 : M0.transpose * M0 = 1 := by
    ext i j
    have hg := hgen i j 0
    rw [hcoeff_eq i j] at hg
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_C, Polynomial.coeff_X_zero, mul_zero,
      Polynomial.coeff_X_pow] at hg
    have hg' : M0 0 i * M0 0 j + M0 1 i * M0 1 j = if i = j then 1 else 0 := by
      simpa [M0, Fin.sum_univ_two, sub_eq_zero] using hg
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply]
    exact hg'
  have hM01 : M0.transpose * M1 = M1.transpose * M0 := by
    ext i j
    have hg := hgen i j 1
    rw [hcoeff_eq i j] at hg
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_C, Polynomial.coeff_X_one, mul_one,
      Polynomial.coeff_X_pow] at hg
    have hg' : (M0 0 i * M1 0 j + M0 1 i * M1 1 j) -
        (M1 0 i * M0 0 j + M1 1 i * M0 1 j) = 0 := by
      simpa [M0, M1, Fin.sum_univ_two] using hg
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    linear_combination hg'
  have hM11 : M1.transpose * M1 = 0 := by
    ext i j
    have hg := hgen i j 2
    rw [hcoeff_eq i j] at hg
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow] at hg
    have hg' : -(M1 0 i * M1 0 j + M1 1 i * M1 1 j) = 0 := by
      simpa [M1, Fin.sum_univ_two] using hg
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.zero_apply]
    linear_combination -hg'
  have hdet2 : M0.det * M0.det = 1 := by
    have hd := congrArg Matrix.det hM00
    simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using hd
  have hadj : M0.det • M0.transpose = M0.adjugate := by
    have hsm : M0.det • M0.transpose =
        M0.transpose * (M0.det • (1 : Matrix (Fin 2) (Fin 2) R)) := by
      ext a b
      simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.one_apply, smul_eq_mul]
      fin_cases a <;> fin_cases b <;> simp <;> ring
    rw [hsm, ← Matrix.mul_adjugate, ← Matrix.mul_assoc, hM00, Matrix.one_mul]
  have hM00_comm : M0 * M0.transpose = 1 := by
    have hsm : (M0.det * M0.det) • (M0 * M0.transpose) =
        M0.det • (M0 * (M0.det • M0.transpose)) := by
      ext a b
      simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul]
      ring
    calc M0 * M0.transpose
        = (M0.det * M0.det) • (M0 * M0.transpose) := by rw [hdet2, one_smul]
      _ = M0.det • (M0 * (M0.det • M0.transpose)) := hsm
      _ = M0.det • (M0 * M0.adjugate) := by rw [hadj]
      _ = M0.det • (M0.det • (1 : Matrix (Fin 2) (Fin 2) R)) := by rw [Matrix.mul_adjugate]
      _ = (M0.det * M0.det) • (1 : Matrix (Fin 2) (Fin 2) R) := by
          ext a b
          simp only [Matrix.smul_apply, smul_eq_mul]
          ring
      _ = 1 := by rw [hdet2, one_smul]
  let B : Matrix (Fin 2) (Fin 2) R := M0.transpose * M1
  have hBT : B.transpose = B := by
    dsimp [B]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hM01]
  have hBB : B * B = 0 := by
    calc B * B = B.transpose * B := by rw [hBT]
      _ = (M1.transpose * M0) * (M0.transpose * M1) := by
          dsimp [B]
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = M1.transpose * ((M0 * M0.transpose) * M1) := by
          simp only [Matrix.mul_assoc]
      _ = M1.transpose * M1 := by rw [hM00_comm, Matrix.one_mul]
      _ = 0 := hM11
  let x : R := B 0 0
  let y : R := B 0 1
  let z : R := B 1 1
  have hyT : B 1 0 = y := by
    exact congrFun (congrFun hBT 0) 1
  have hx : x ^ 2 + y ^ 2 = 0 := by
    have h00 := congrFun (congrFun hBB 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, hyT] at h00
    simpa [x, y, pow_two] using h00
  have hy : y * (x + z) = 0 := by
    have h01 := congrFun (congrFun hBB 0) 1
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h01
    have : x * y + y * z = 0 := by simpa [x, y, z] using h01
    linear_combination this
  have hz : y ^ 2 + z ^ 2 = 0 := by
    have h11 := congrFun (congrFun hBB 1) 1
    rw [Matrix.mul_apply, Fin.sum_univ_two, hyT] at h11
    simpa [y, z, pow_two] using h11
  have hcube : (x + z) ^ 3 = 0 := by
    linear_combination (x + 3 * z) * hx + (3 * x + z) * hz - 4 * y * hy
  have htr : π OMA.P_mo_273981.trBPoly = x + z := by
    have hx_eq : x = M0 0 0 * M1 0 0 + M0 1 0 * M1 1 0 := by
      dsimp [x, B]
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      rfl
    have hz_eq : z = M0 0 1 * M1 0 1 + M0 1 1 * M1 1 1 := by
      dsimp [z, B]
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      rfl
    rw [hx_eq, hz_eq]
    dsimp [OMA.P_mo_273981.trBPoly, M0, M1]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [map_add, map_mul]
  have hzero : π OMA.P_mo_273981.trBPoly = 0 := by
    rw [htr]
    exact eq_zero_of_pow_eq_zero hcube
  have hmem : OMA.P_mo_273981.trBPoly ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hzero
  have hdvd : Polynomial.X ^ 2 ∣ OMA.P_mo_273981.evalPhi OMA.P_mo_273981.trBPoly :=
    OMA.P_mo_273981.invIdeal_eval_coeff_one _ hmem
  have heval : OMA.P_mo_273981.evalPhi OMA.P_mo_273981.trBPoly = 2 * Polynomial.X := by
    dsimp [OMA.P_mo_273981.trBPoly, OMA.P_mo_273981.A0, OMA.P_mo_273981.A1,
      OMA.P_mo_273981.evalPhi]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp
    ring
  rw [heval] at hdvd
  have hne : (2 * Polynomial.X : Polynomial ℂ) ≠ 0 := by
    intro h
    have hc := congrArg (fun p : Polynomial ℂ => p.coeff 1) h
    simp at hc
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd hne
  have h1 : (2 * Polynomial.X : Polynomial ℂ).natDegree ≤
      (2 : Polynomial ℂ).natDegree + (Polynomial.X : Polynomial ℂ).natDegree :=
    Polynomial.natDegree_mul_le
  simp at hdeg h1
