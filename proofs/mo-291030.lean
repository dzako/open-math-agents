import OMAStatements.S_mo_291030
import Mathlib

open OMA.S_mo_291030 MvPolynomial

private lemma eval_normForm {d n p : ℕ} (hp : Even p)
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (v : Fin d → ℝ) :
    MvPolynomial.eval v (normForm p A) = ∑ i : Fin n, |A v i| ^ p := by
  unfold normForm
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, map_sum]
  have hlin : ∑ j : Fin d, MvPolynomial.eval v (C (A (Pi.single j 1) i) * X j) = A v i := by
    have hv : v = ∑ j : Fin d, v j • Pi.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    simp only [map_mul, eval_C, eval_X, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hlin, hp.pow_abs]

theorem OMA.solution : type_of% @OMA.S_mo_291030.main := by
  intro d n p _ hp A B hA hB
  let eA : (Fin d → ℝ) ≃ₗ[ℝ] A.range := LinearEquiv.ofInjective A hA
  let eB : (Fin d → ℝ) ≃ₗ[ℝ] B.range := LinearEquiv.ofInjective B hB
  constructor
  · rintro ⟨e, he⟩
    let T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := eA.trans (e.trans eB.symm)
    refine ⟨T, ?_⟩
    apply MvPolynomial.funext
    intro v
    rw [eval_normForm hp A v, eval_normForm hp (B.comp T.toLinearMap) v]
    have hBT : (B.comp T.toLinearMap) v = (e (eA v) : Fin n → ℝ) := by
      have h1 : eB (T v) = e (eA v) := eB.apply_symm_apply (e (eA v))
      exact congrArg Subtype.val h1
    rw [hBT, he (eA v)]
    rfl
  · rintro ⟨T, hT⟩
    let e : A.range ≃ₗ[ℝ] B.range := eA.symm.trans (T.trans eB)
    refine ⟨e, fun x => ?_⟩
    let v : Fin d → ℝ := eA.symm x
    have hvx : (x : Fin n → ℝ) = A v := by
      have : eA v = x := eA.apply_symm_apply x
      exact congrArg Subtype.val this.symm
    have hev : (e x : Fin n → ℝ) = (B.comp T.toLinearMap) v := rfl
    rw [hvx, hev, ← eval_normForm hp A v, ← eval_normForm hp (B.comp T.toLinearMap) v, hT]
