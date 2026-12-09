import OMAStatements.S_mo_486574
import Mathlib

open scoped BigOperators
open MvPolynomial OMA.S_mo_486574

namespace OMA.P_mo_486574

private theorem map_adjoin_le {k R S ι : Type*} [CommSemiring k] [Semiring R] [Semiring S]
    [Algebra k R] [Algebra k S] (f : R →ₐ[k] S) (g : ι → R) (T : Subalgebra k S)
    (hg : ∀ i, f (g i) ∈ T) : (Algebra.adjoin k (Set.range g)).map f ≤ T := by
  rw [f.map_adjoin]
  apply Algebra.adjoin_le
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  exact hg i

variable {k : Type*} [Field k] {n : ℕ}

private abbrev M (k : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) k

private theorem diagonal_product (A : (M k n)ˣ) (i : Fin n) :
    ∃ j, A.val i j * (A⁻¹).val j i ≠ 0 := by
  by_contra! h
  have hOne : (A.val * (A⁻¹).val) i i = (1 : M k n) i i :=
    congrArg (fun matrix : M k n => matrix i i) A.mul_inv
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_zero (fun j _ => h j)] at hOne
  exact zero_ne_one hOne

private theorem affineLift_generator (A : (M k n)ˣ) (i : Fin n) :
    affineLift A (X (Sum.inl i) * X (Sum.inr i)) =
      (∑ j, C ((A⁻¹).val j i) * X (Sum.inl j)) *
        (∑ j, C (A.val i j) * X (Sum.inr j)) := by
  simp [affineLift]

private theorem off_diagonal_vanishes (A : (M k n)ˣ)
    (h : (affineDiagonal k n).map (affineLift A) ≤ affineDiagonal k n)
    (i j l : Fin n) (hjl : j ≠ l) : A.val i j * (A⁻¹).val l i = 0 := by
  let e : AffineCotangent k n →ₐ[k] k := aeval (Sum.elim
    (fun t => if t = l then 1 else 0) (fun t => if t = j then 1 else 0))
  let z : AffineCotangent k n →ₐ[k] k := aeval (fun _ => 0)
  have hequal : affineDiagonal k n ≤ e.equalizer z := by
    apply AlgHom.adjoin_le_equalizer
    rintro _ ⟨t, rfl⟩
    by_cases htl : t = l
    · simp [e, z, htl, Ne.symm hjl]
    · simp [e, z, htl]
  have hmem : X (Sum.inl i) * X (Sum.inr i) ∈ affineDiagonal k n :=
    Algebra.subset_adjoin (Set.mem_range_self i)
  have himage : affineLift A (X (Sum.inl i) * X (Sum.inr i)) ∈ affineDiagonal k n :=
    h (Subalgebra.mem_map.mpr ⟨_, hmem, rfl⟩)
  have hEval := (AlgHom.mem_equalizer e z _).mp (hequal himage)
  rw [affineLift_generator] at hEval
  simpa [e, z, map_sum, MvPolynomial.aeval_C, mul_ite, mul_comm] using hEval

private theorem monomial_of_affine_preserved (A : (M k n)ˣ)
    (h : (affineDiagonal k n).map (affineLift A) ≤ affineDiagonal k n) : Monomial A := by
  intro i
  obtain ⟨j, hprod⟩ := diagonal_product A i
  have hj : A.val i j ≠ 0 := fun hzero => hprod (by simp [hzero])
  have hinv : (A⁻¹).val j i ≠ 0 := fun hzero => hprod (by simp [hzero])
  refine ⟨j, hj, fun l hl => ?_⟩
  exact (mul_eq_zero.mp (off_diagonal_vanishes A h i l j hl)).resolve_right hinv

private theorem affine_preserved_of_monomial (A : (M k n)ˣ)
    (h : Monomial A) : (affineDiagonal k n).map (affineLift A) ≤ affineDiagonal k n := by
  change (Algebra.adjoin k (Set.range fun i : Fin n =>
      (X (Sum.inl i) : AffineCotangent k n) * X (Sum.inr i))).map (affineLift A) ≤
    affineDiagonal k n
  apply map_adjoin_le
  intro i
  obtain ⟨j, hj, hrow⟩ := h i
  have hentry (t : Fin n) :
      A.val i j * (A⁻¹).val j t = (1 : M k n) i t := by
    calc
      _ = (A.val * (A⁻¹).val) i t := by
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · intro l _ hl
          simp [hrow l hl]
        · simp
      _ = _ := by rw [A.mul_inv]
  have hcol (l : Fin n) (hl : l ≠ j) : (A⁻¹).val l i = 0 := by
    obtain ⟨t, ht⟩ := diagonal_product A⁻¹ l
    have hat : A.val t l ≠ 0 := by
      intro hzero
      apply ht
      simp [hzero]
    have hti : t ≠ i := by
      rintro rfl
      exact hat (hrow l hl)
    obtain ⟨s, hs, hsupport⟩ := h t
    have hls : l = s := by
      by_contra hne
      exact hat (hsupport l hne)
    have hprod : A.val t l * (A⁻¹).val l i = 0 := by
      have hmul := congrArg (fun matrix : M k n => matrix t i) A.mul_inv
      change (A.val * (A⁻¹).val) t i = (1 : M k n) t i at hmul
      rw [Matrix.mul_apply, Finset.sum_eq_single l, Matrix.one_apply_ne hti] at hmul
      · exact hmul
      · intro a _ ha
        simp [hsupport a (hls ▸ ha)]
      · simp
    exact (mul_eq_zero.mp hprod).resolve_left hat
  rw [affineLift_generator, Finset.sum_eq_single j, Finset.sum_eq_single j]
  · have hscalar : (A⁻¹).val j i * A.val i j = 1 := by
      simpa [Matrix.one_apply_eq, mul_comm] using hentry i
    have himage :
        C ((A⁻¹).val j i) * X (Sum.inl j) * (C (A.val i j) * X (Sum.inr j)) =
          (X (Sum.inl j) : AffineCotangent k n) * X (Sum.inr j) := by
      calc
        _ = (C ((A⁻¹).val j i) * C (A.val i j)) *
            (X (Sum.inl j) * X (Sum.inr j)) := by ac_rfl
        _ = _ := by rw [← C.map_mul, hscalar, C.map_one, one_mul]
    rw [himage]
    exact Algebra.subset_adjoin (Set.mem_range_self j)
  · intro l _ hl
    simp [hrow l hl]
  · simp
  · intro l _ hl
    simp [hcol l hl]
  · simp

private theorem torus_preserved (E : (Matrix (Fin n) (Fin n) ℤ)ˣ)
    (c : Multiplicative (Fin n → ℤ) →* kˣ) :
    (torusDiagonal k n).map (torusLift E c) ≤ torusDiagonal k n := by
  change (Algebra.adjoin k (Set.range (X : Fin n → TorusCotangent k n))).map (torusLift E c) ≤
    torusDiagonal k n
  apply map_adjoin_le
  intro i
  simp only [torusLift, aevalTower_X]
  apply Subalgebra.sum_mem
  intro j _
  exact (torusDiagonal k n).mul_mem ((torusDiagonal k n).intCast_mem _)
    (Algebra.subset_adjoin (Set.mem_range_self j))

end OMA.P_mo_486574

open OMA.P_mo_486574 in
theorem OMA.solution : type_of% @OMA.S_mo_486574.main := by
  intro k _ _ _ n
  constructor
  · intro G _
    exact ⟨fun h A hA => monomial_of_affine_preserved A (h A hA),
      fun h A hA => affine_preserved_of_monomial A (h A hA)⟩
  · intro G _ hLift g hg
    obtain ⟨E, c, hEq⟩ := hLift g hg
    rw [hEq]
    exact torus_preserved E c
