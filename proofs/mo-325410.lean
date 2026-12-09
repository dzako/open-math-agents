import OMAStatements.S_mo_325410
import Mathlib

/-!
# Fast characteristic polynomial via the Weinstein-Aronszajn identity

Proves `OMA.S_mo_325410.main` by identifying `Aᴴ * selected e * A` with `Uᴴ * U`
(where `U = rows e A`), applying the generalized matrix determinant lemma
(`Matrix.det_add_mul`) away from the diagonal entries `d i`, and concluding
polynomial uniqueness from agreement on the cofinite (hence infinite) complement
of `{d i | i : Fin m}` in `ℂ`.
-/

namespace OMA.S_mo_325410

open Matrix

private lemma selected_eq_rows_mul (m n : ℕ) (e : Fin n ↪ Fin m) (A : Matrix (Fin m) (Fin m) ℂ) :
    Aᴴ * selected e * A = (rows e A)ᴴ * rows e A := by
  ext j k
  have hset : (Finset.univ.filter fun a : Fin m => a ∈ Set.range e) = Finset.univ.image e := by
    ext a
    simp [Set.mem_range, eq_comm]
  calc
    (Aᴴ * selected e * A) j k
        = ∑ a : Fin m, (Aᴴ * selected e) j a * A a k := by rw [Matrix.mul_apply]
    _ = ∑ a : Fin m, (if a ∈ Set.range e then star (A a j) * A a k else 0) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Matrix.mul_apply, selected, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
            ite_mul, zero_mul, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    _ = ∑ a ∈ Finset.univ.filter (fun a : Fin m => a ∈ Set.range e), star (A a j) * A a k := by
          rw [Finset.sum_filter]
    _ = ∑ a ∈ Finset.univ.image e, star (A a j) * A a k := by rw [hset]
    _ = ∑ i : Fin n, star (A (e i) j) * A (e i) k := by
          rw [Finset.sum_image (fun x _ y _ h => e.injective h)]
    _ = ((rows e A)ᴴ * rows e A) j k := by
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply, rows]

end OMA.S_mo_325410

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_325410.main := by
  intro m n e A d
  dsimp only
  set C := Aᴴ * OMA.S_mo_325410.selected e * A + Matrix.diagonal (fun i => (d i : ℂ))
  set U := OMA.S_mo_325410.rows e A
  have hchar : ∀ t : ℂ, (∀ i, t ≠ (d i : ℂ)) →
      C.charpoly.eval t = (∏ i, (t - (d i : ℂ))) *
        (1 - U * Matrix.diagonal (fun i => (t - (d i : ℂ))⁻¹) * Uᴴ).det := by
    intro t ht
    rw [Matrix.eval_charpoly]
    let D₀ : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal (fun i => t - (d i : ℂ))
    have hD₀_det : D₀.det = ∏ i, (t - (d i : ℂ)) := Matrix.det_diagonal
    have hD₀_unit : IsUnit D₀.det := by
      rw [hD₀_det, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
      intro i _
      exact sub_ne_zero.2 (ht i)
    have hD₀_inv : D₀⁻¹ = Matrix.diagonal (fun i => (t - (d i : ℂ))⁻¹) := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [mul_inv_cancel₀ (sub_ne_zero.2 (ht i))]
      · simp [hij]
    have hsplit : Matrix.scalar (Fin m) t - C = D₀ + (-Uᴴ) * U := by
      have hsel : Aᴴ * OMA.S_mo_325410.selected e * A = Uᴴ * U :=
        OMA.S_mo_325410.selected_eq_rows_mul m n e A
      ext i j
      have hC : C i j = (Uᴴ * U) i j + Matrix.diagonal (fun k => (d k : ℂ)) i j := by
        dsimp [C]
        rw [hsel]
      rw [Matrix.sub_apply, Matrix.add_apply, hC, Matrix.neg_mul, Matrix.neg_apply,
        Matrix.scalar_apply]
      by_cases hij : i = j
      · subst hij
        simp only [D₀, Matrix.diagonal_apply, ↓reduceIte]
        ring
      · simp only [D₀, Matrix.diagonal_apply, hij, ↓reduceIte]
        ring
    rw [hsplit, Matrix.det_add_mul (-Uᴴ) U hD₀_unit, hD₀_det, hD₀_inv]
    congr 1
    congr 1
    rw [Matrix.mul_neg, ← sub_eq_add_neg]
  refine ⟨hchar, ?_⟩
  intro p hp
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_univ.sdiff (Set.finite_range (fun i : Fin m => (d i : ℂ)))).mono ?_
  intro t ht
  have hne : ∀ i : Fin m, t ≠ (d i : ℂ) := fun i hi => ht.2 ⟨i, hi.symm⟩
  exact (hp t hne).trans (hchar t hne).symm
