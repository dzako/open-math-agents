import OMAStatements.S_mo_181255

/-!
# Dimension of the sum of images of transpose

Source: https://mathoverflow.net/questions/181255
Credit: @tbarton16

Let `K` be a finite field of cardinality `q`. Index the rows and columns of
the square matrices by `Fin n`, using zero-based indices. For an arbitrary
set `E` of allowed row-column positions, let `W` be the span of the matrix
units at those positions, and let `Wᵗ` be the space of their transposes.

For matrices `A` and `B` acting on column vectors, define `rank(A,B)` as the
dimension of the sum of their images. Define `f(W)` by summing
`1 / q ^ rank(A,B)` in the rationals over all ordered pairs from `W`,
including pairs with `A = B`.

The question is to characterize the supports for which `f(W) ≥ f(Wᵗ)`.
The support criterion compares two sums: for each subset `S` of rows, count
its neighboring columns `N(S)` using the allowed positions and add
`(q - 1) ^ |S| / q ^ (2 * |N(S)|)`. Include every subset, including the
empty subset and the full row set. Compute the second sum with rows and
columns interchanged. The inequality holds exactly when the first sum is
at least the second.
-/

namespace Src.S_mo_181255

open scoped BigOperators

def supportSpace {n : ℕ} (K : Type*) [Field K]
    (E : Finset (Fin n × Fin n)) : Submodule K (Matrix (Fin n) (Fin n) K) :=
  Submodule.span K
    ((fun ij : Fin n × Fin n => Matrix.single ij.1 ij.2 (1 : K)) ''
      (E : Set (Fin n × Fin n)))

noncomputable def pairRank {n : ℕ} {K : Type*} [Field K]
    (A B : Matrix (Fin n) (Fin n) K) : ℕ :=
  let S : Submodule K (Fin n → K) :=
    (Matrix.mulVecLin A).range ⊔ (Matrix.mulVecLin B).range
  Module.finrank K ↥S

noncomputable def f {n : ℕ} {K : Type*} [Field K] [Fintype K]
    (W : Submodule K (Matrix (Fin n) (Fin n) K)) : ℚ := by
  classical
  letI : Fintype W := Fintype.ofFinite W
  exact ∑ A : W, ∑ B : W, 1 / (Fintype.card K : ℚ) ^ pairRank A.val B.val

def transposeSupport {n : ℕ} (E : Finset (Fin n × Fin n)) :
    Finset (Fin n × Fin n) :=
  E.image Prod.swap

def neighbors {n : ℕ} (E : Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter fun j => ∃ i ∈ S, (i, j) ∈ E

def neighborhoodSum {n : ℕ} (q : ℕ) (E : Finset (Fin n × Fin n)) : ℚ :=
  (Finset.univ : Finset (Fin n)).powerset.sum fun S =>
    ((q : ℚ) - 1) ^ S.card / (q : ℚ) ^ (2 * (neighbors E S).card)

def Claim : Prop :=
    ∀ (n : ℕ) (K : Type*) [Field K] [Fintype K] (E : Finset (Fin n × Fin n)),
      f (supportSpace K E) ≥ f (supportSpace K (transposeSupport E)) ↔
        neighborhoodSum (Fintype.card K) E ≥
          neighborhoodSum (Fintype.card K) (transposeSupport E) 

end Src.S_mo_181255


noncomputable instance classicalDecidable (p : Prop) : Decidable p := Classical.propDecidable p

noncomputable instance finiteFintype {α : Type*} [Finite α] : Fintype α := Fintype.ofFinite α

noncomputable instance submoduleFintype {R M : Type*} [Field R] [Fintype R] [AddCommGroup M]
    [Module R M] [FiniteDimensional R M] (S : Submodule R M) : Fintype ↥S :=
  @Fintype.ofFinite _ (Module.finite_of_finite (R := R) (M := ↥S))

open scoped BigOperators
open Matrix

namespace Task

open Src.S_mo_181255

noncomputable def dotForm (n : ℕ) (K : Type*) [Field K] : LinearMap.BilinForm K (Fin n → K) :=
  LinearMap.mk₂ K (fun x y => x ⬝ᵥ y)
    (by intro x y z; simp [add_dotProduct])
    (by intro c x y; simp [smul_dotProduct])
    (by intro x y z; simp [dotProduct_add])
    (by intro c x y; simp [dotProduct_smul])

lemma dotForm_nondegenerate (n : ℕ) (K : Type*) [Field K] :
    (dotForm n K).Nondegenerate := by
  constructor
  · intro x hx
    exact dotProduct_eq_zero x hx
  · intro y hy
    apply dotProduct_eq_zero y
    intro x
    rw [dotProduct_comm]
    exact hy x

end Task

namespace Task

open Src.S_mo_181255

def supportVec {n : ℕ} {K : Type*} [Field K] {E : Finset (Fin n × Fin n)} :
    ↥E → Matrix (Fin n) (Fin n) K :=
  fun e => Matrix.single e.1.1 e.1.2 (1 : K)

noncomputable def supportMatrix {n : ℕ} {K : Type*} [Field K] {E : Finset (Fin n × Fin n)} :
    (↥E → K) →ₗ[K] Matrix (Fin n) (Fin n) K :=
  Fintype.linearCombination K (supportVec (K := K) (E := E))

lemma supportVec_linearIndependent {n : ℕ} {K : Type*} [Field K] {E : Finset (Fin n × Fin n)} :
    LinearIndependent K (supportVec (K := K) (E := E)) := by
  classical
  have hstd := (Matrix.stdBasis K (Fin n) (Fin n)).linearIndependent.comp
    (fun e : ↥E => (e : Fin n × Fin n)) Subtype.val_injective
  convert hstd using 1
  funext e
  exact (Matrix.stdBasis_eq_single (R := K) e.1.1 e.1.2).symm

set_option maxHeartbeats 800000 in
lemma supportMatrix_injective {n : ℕ} {K : Type*} [Field K] {E : Finset (Fin n × Fin n)} :
    Function.Injective (supportMatrix (K := K) (E := E)) := by
  classical
  intro c d hcd
  funext e
  have hsum : ∑ i, c i • supportVec (K := K) (E := E) i =
      ∑ i, d i • supportVec (K := K) (E := E) i := by
    simpa [supportMatrix, Fintype.linearCombination_apply] using hcd
  exact LinearIndependent.eq_coords_of_eq (supportVec_linearIndependent (K := K) (E := E)) hsum e

lemma supportMatrix_range {n : ℕ} {K : Type*} [Field K] {E : Finset (Fin n × Fin n)} :
    LinearMap.range (supportMatrix (K := K) (E := E)) = supportSpace K E := by
  classical
  rw [supportMatrix, Fintype.range_linearCombination]
  congr 1
  ext M
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.1, e.2, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, rfl⟩

noncomputable def supportEquiv {n : ℕ} {K : Type*} [Field K] {E : Finset (Fin n × Fin n)} :
    (↥E → K) ≃ₗ[K] ↥(supportSpace K E) :=
  (LinearEquiv.ofInjective _ supportMatrix_injective).trans
    (LinearEquiv.ofEq _ _ supportMatrix_range)

lemma supportEquiv_apply {n : ℕ} {K : Type*} [Field K] {E : Finset (Fin n × Fin n)}
    (c : ↥E → K) :
    ((supportEquiv (K := K) (E := E)) c : Matrix (Fin n) (Fin n) K) = supportMatrix c := rfl

end Task

namespace Task

open Src.S_mo_181255

noncomputable def supportFinset {n : ℕ} {K : Type*} [Zero K] (y : Fin n → K) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun i => y i ≠ 0) (Classical.decPred _) Finset.univ

lemma mem_supportFinset {n : ℕ} {K : Type*} [Zero K] (y : Fin n → K) (i : Fin n) :
    i ∈ supportFinset y ↔ y i ≠ 0 := by
  classical
  simp [supportFinset]

lemma mem_neighbors {n : ℕ} {E : Finset (Fin n × Fin n)} {S : Finset (Fin n)} {j : Fin n} :
    j ∈ neighbors E S ↔ ∃ i ∈ S, (i, j) ∈ E := by
  classical
  simp [neighbors]

lemma leftMul_single {n : ℕ} {K : Type*} [Field K] (y : Fin n → K) (i j : Fin n) :
    y ᵥ* Matrix.single i j (1 : K) = y i • Pi.single j (1 : K) := by
  classical
  ext k
  by_cases hjk : j = k
  · subst k
    rw [Matrix.vecMul_apply_eq_sum]
    trans y i * Matrix.single i j (1 : K) i j
    · apply Finset.sum_eq_single i
      · intro l _ hli
        rw [Matrix.single_apply_of_ne i j (1 : K) l j (fun h => hli h.1.symm), mul_zero]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    · simp
  · rw [Matrix.vecMul_apply_eq_sum]
    trans (0 : K)
    · apply Finset.sum_eq_zero
      intro l _
      rw [Matrix.single_apply_of_ne i j (1 : K) l k (fun h => hjk h.2), mul_zero]
    · symm
      simp [Pi.smul_apply, Pi.single_eq_of_ne (M := fun _ : Fin n => K) (Ne.symm hjk) (1 : K)]

end Task

namespace Task

open Src.S_mo_181255

noncomputable def constraintMap {n : ℕ} {K : Type*} [Field K] {E : Finset (Fin n × Fin n)}
    (y : Fin n → K) : (↥E → K) →ₗ[K] (Fin n → K) :=
  (Matrix.vecMulBilin K K y).comp (supportMatrix (K := K) (E := E))

lemma constraintMap_apply {n : ℕ} {K : Type*} [Field K] {E : Finset (Fin n × Fin n)}
    (y : Fin n → K) (c : ↥E → K) :
    constraintMap (E := E) y c = y ᵥ* supportMatrix c := rfl

def neighborVec {n : ℕ} {K : Type*} [Field K] {E : Finset (Fin n × Fin n)} {S : Finset (Fin n)} :
    ↥(neighbors E S) → (Fin n → K) :=
  fun j => Pi.single j.1 (1 : K)

lemma neighborVec_linearIndependent {n : ℕ} {K : Type*} [Field K] {E : Finset (Fin n × Fin n)}
    {S : Finset (Fin n)} :
    LinearIndependent K (neighborVec (K := K) (E := E) (S := S)) := by
  classical
  have h := (Pi.basisFun K (Fin n)).linearIndependent.comp
    (fun j : ↥(neighbors E S) => j.1) Subtype.val_injective
  unfold neighborVec
  convert h using 1
  funext j
  exact (Pi.basisFun_apply K (Fin n) j.1).symm

lemma leftMul_single_mem_span {n : ℕ} {K : Type*} [Field K] {E : Finset (Fin n × Fin n)}
    (y : Fin n → K) (e : ↥E) :
    (Matrix.vecMulBilin K K y) (supportVec (K := K) (E := E) e) ∈
      Submodule.span K (Set.range (neighborVec (K := K) (E := E) (S := supportFinset y))) := by
  classical
  rw [Matrix.vecMulBilin_apply, supportVec, leftMul_single]
  by_cases hN : e.1.2 ∈ neighbors E (supportFinset y)
  · apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨⟨e.1.2, hN⟩, rfl⟩
  · have hyi : y e.1.1 = 0 := by
      by_contra hne
      apply hN
      exact mem_neighbors.2 ⟨e.1.1, (mem_supportFinset y e.1.1).2 hne, e.2⟩
    rw [hyi, zero_smul]
    exact Submodule.zero_mem _

lemma range_constraintMap {n : ℕ} {K : Type*} [Field K] {E : Finset (Fin n × Fin n)}
    (y : Fin n → K) :
    LinearMap.range (constraintMap (E := E) y) =
      Submodule.span K (Set.range (neighborVec (K := K) (E := E) (S := supportFinset y))) := by
  classical
  apply le_antisymm
  · rintro z ⟨c, rfl⟩
    have hdecomp : constraintMap (E := E) y c =
        ∑ e, c e • (Matrix.vecMulBilin K K y) (supportVec (K := K) (E := E) e) := by
      rw [constraintMap_apply, supportMatrix, Fintype.linearCombination_apply]
      change (Matrix.vecMulBilin K K y) (∑ e, c e • supportVec (K := K) (E := E) e) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [LinearMap.map_smul]
    rw [hdecomp]
    apply Submodule.sum_mem
    intro e _
    exact Submodule.smul_mem _ _ (leftMul_single_mem_span y e)
  · apply Submodule.span_le.2
    rintro z ⟨jN, rfl⟩
    apply LinearMap.mem_range.2
    obtain ⟨i, hiS, hE⟩ := mem_neighbors.1 jN.2
    let e : ↥E := ⟨(i, jN.1), hE⟩
    have hyi : y i ≠ 0 := (mem_supportFinset y i).1 hiS
    refine ⟨Pi.single e (y i)⁻¹, ?_⟩
    change constraintMap (E := E) y (Pi.single e (y i)⁻¹) = Pi.single jN.1 (1 : K)
    have hstep : constraintMap (E := E) y (Pi.single e (y i)⁻¹) =
        (y i)⁻¹ • (Matrix.vecMulBilin K K y) (supportVec (K := K) (E := E) e) := by
      rw [constraintMap_apply, supportMatrix, Fintype.linearCombination_apply_single]
      change (Matrix.vecMulBilin K K y) ((y i)⁻¹ • supportVec (K := K) (E := E) e) = _
      exact LinearMap.map_smul (Matrix.vecMulBilin K K y) (y i)⁻¹ (supportVec (K := K) (E := E) e)
    rw [hstep, Matrix.vecMulBilin_apply, supportVec, leftMul_single]
    ext k
    simp [e, Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hyi]

end Task

namespace Task

open Src.S_mo_181255

lemma finrank_range_constraintMap {n : ℕ} {K : Type*} [Field K] [Fintype K]
    {E : Finset (Fin n × Fin n)} (y : Fin n → K) :
    Module.finrank K ↥(LinearMap.range (constraintMap (E := E) y)) =
      (neighbors E (supportFinset y)).card := by
  classical
  rw [range_constraintMap, finrank_span_eq_card neighborVec_linearIndependent]
  exact Fintype.card_coe _

lemma finrank_ker_constraintMap {n : ℕ} {K : Type*} [Field K] [Fintype K]
    {E : Finset (Fin n × Fin n)} (y : Fin n → K) :
    Module.finrank K ↥(LinearMap.ker (constraintMap (E := E) y)) =
      E.card - (neighbors E (supportFinset y)).card := by
  classical
  have hrn := LinearMap.finrank_range_add_finrank_ker (constraintMap (E := E) y)
  rw [finrank_range_constraintMap, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrn
  omega

lemma card_ker_constraintMap {n : ℕ} {K : Type*} [Field K] [Fintype K]
    {E : Finset (Fin n × Fin n)} (y : Fin n → K) :
    Nat.card ↥(LinearMap.ker (constraintMap (E := E) y)) =
      Nat.card K ^ (E.card - (neighbors E (supportFinset y)).card) := by
  classical
  rw [Module.natCard_eq_pow_finrank (K := K) (V := ↥(LinearMap.ker (constraintMap (E := E) y))), finrank_ker_constraintMap]

end Task

namespace Task

open Src.S_mo_181255

def pairSubmodule {n : ℕ} {K : Type*} [Field K] (A B : Matrix (Fin n) (Fin n) K) :
    Submodule K (Fin n → K) :=
  (Matrix.mulVecLin A).range ⊔ (Matrix.mulVecLin B).range

noncomputable def pairOrthogonal {n : ℕ} {K : Type*} [Field K] (A B : Matrix (Fin n) (Fin n) K) :
    Submodule K (Fin n → K) :=
  (dotForm n K).orthogonal (pairSubmodule A B)

lemma pairRank_eq {n : ℕ} {K : Type*} [Field K] (A B : Matrix (Fin n) (Fin n) K) :
    pairRank A B = Module.finrank K ↥(pairSubmodule A B) := rfl

lemma finrank_pairOrthogonal {n : ℕ} {K : Type*} [Field K] (A B : Matrix (Fin n) (Fin n) K) :
    Module.finrank K ↥(pairOrthogonal A B) = n - pairRank A B := by
  classical
  rw [pairOrthogonal, LinearMap.BilinForm.finrank_orthogonal (dotForm_nondegenerate n K),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, pairRank_eq]

lemma natCard_pairOrthogonal {n : ℕ} {K : Type*} [Field K] [Fintype K]
    (A B : Matrix (Fin n) (Fin n) K) :
    Nat.card ↥(pairOrthogonal A B) = Fintype.card K ^ (n - pairRank A B) := by
  classical
  rw [Module.natCard_eq_pow_finrank (K := K) (V := ↥(pairOrthogonal A B)), finrank_pairOrthogonal]
  rw [Nat.card_eq_fintype_card]

lemma dotForm_mulVec {n : ℕ} {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K)
    (x y : Fin n → K) :
    dotForm n K (A *ᵥ x) y = (y ᵥ* A) ⬝ᵥ x := by
  change (A *ᵥ x) ⬝ᵥ y = _
  rw [dotProduct_comm, dotProduct_mulVec]

lemma leftMul_eq_zero_of_forall {n : ℕ} {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K)
    (y : Fin n → K) (h : ∀ x, dotForm n K (A *ᵥ x) y = 0) : y ᵥ* A = 0 := by
  apply dotProduct_eq_zero
  intro x
  rw [← dotProduct_mulVec, ← dotProduct_comm]
  exact h x

lemma mem_pairOrthogonal {n : ℕ} {K : Type*} [Field K] (A B : Matrix (Fin n) (Fin n) K)
    (y : Fin n → K) :
    y ∈ pairOrthogonal A B ↔ y ᵥ* A = 0 ∧ y ᵥ* B = 0 := by
  classical
  constructor
  · intro h
    have horth : ∀ u ∈ pairSubmodule A B, dotForm n K u y = 0 := by
      exact (LinearMap.BilinForm.mem_orthogonal_iff.1 h)
    constructor
    · apply leftMul_eq_zero_of_forall
      intro x
      exact horth _ (Submodule.mem_sup_left (LinearMap.mem_range_self _ x))
    · apply leftMul_eq_zero_of_forall
      intro x
      exact horth _ (Submodule.mem_sup_right (LinearMap.mem_range_self _ x))
  · rintro ⟨hA, hB⟩
    apply LinearMap.BilinForm.mem_orthogonal_iff.2
    intro u hu
    let T : Submodule K (Fin n → K) := LinearMap.ker ((LinearMap.flip (dotForm n K)) y)
    have hAT : (Matrix.mulVecLin A).range ≤ T := by
      rintro u ⟨x, rfl⟩
      change (LinearMap.flip (dotForm n K) y) (A *ᵥ x) = 0
      rw [LinearMap.flip_apply, dotForm_mulVec, hA, zero_dotProduct]
    have hBT : (Matrix.mulVecLin B).range ≤ T := by
      rintro u ⟨x, rfl⟩
      change (LinearMap.flip (dotForm n K) y) (B *ᵥ x) = 0
      rw [LinearMap.flip_apply, dotForm_mulVec, hB, zero_dotProduct]
    have hUT : pairSubmodule A B ≤ T := sup_le_iff.2 ⟨hAT, hBT⟩
    exact hUT hu

end Task

namespace Task

open Src.S_mo_181255

lemma inv_pow_pairRank_eq_card_div {n : ℕ} {K : Type*} [Field K] [Fintype K]
    (A B : Matrix (Fin n) (Fin n) K) :
    (1 : ℚ) / (Fintype.card K : ℚ) ^ pairRank A B =
      (Nat.card ↥(pairOrthogonal A B) : ℚ) / (Fintype.card K : ℚ) ^ n := by
  classical
  have hle : pairRank A B ≤ n := by
    rw [pairRank_eq]
    have h := Submodule.finrank_le (pairSubmodule A B)
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  have hnat : Fintype.card K ^ pairRank A B * Nat.card ↥(pairOrthogonal A B) =
      Fintype.card K ^ n := by
    rw [natCard_pairOrthogonal, ← pow_add, Nat.add_sub_cancel' hle]
  have hqpos : (0 : ℚ) < Fintype.card K := by
    exact_mod_cast Fintype.card_pos
  have hpowr : (0 : ℚ) < (Fintype.card K : ℚ) ^ pairRank A B := pow_pos hqpos _
  have hpowN : (0 : ℚ) < (Fintype.card K : ℚ) ^ n := pow_pos hqpos _
  have hcast : (Fintype.card K : ℚ) ^ pairRank A B * (Nat.card ↥(pairOrthogonal A B) : ℚ) =
      (Fintype.card K : ℚ) ^ n := by
    exact_mod_cast hnat
  rw [div_eq_div_iff hpowr.ne' hpowN.ne', one_mul]
  exact hcast.symm.trans (mul_comm _ _)

end Task

namespace Task

open Src.S_mo_181255

lemma supportMatrix_symm {n : ℕ} {K : Type*} [Field K] {E : Finset (Fin n × Fin n)}
    (A : ↥(supportSpace K E)) :
    supportMatrix (K := K) (E := E) ((supportEquiv (K := K) (E := E)).symm A) = A.val := by
  have h := supportEquiv_apply (K := K) (E := E)
    ((supportEquiv (K := K) (E := E)).symm A)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

def condA {n : ℕ} {K : Type*} [Field K] {E : Finset (Fin n × Fin n)}
    (y : Fin n → K) (A : ↥(supportSpace K E)) : Prop :=
  y ᵥ* A.val = 0

noncomputable def solutionEquiv {n : ℕ} {K : Type*} [Field K] {E : Finset (Fin n × Fin n)}
    (y : Fin n → K) :
    {A : ↥(supportSpace K E) // condA y A} ≃ ↥(LinearMap.ker (constraintMap (E := E) y)) := by
  classical
  apply Equiv.subtypeEquiv (supportEquiv (K := K) (E := E)).symm.toEquiv
  intro A
  dsimp [condA]
  constructor
  · intro hcond
    apply LinearMap.mem_ker.2
    rw [constraintMap_apply, supportMatrix_symm]
    exact hcond
  · intro hker
    have h := LinearMap.mem_ker.1 hker
    rw [constraintMap_apply, supportMatrix_symm] at h
    exact h

lemma natCard_solution {n : ℕ} {K : Type*} [Field K] {E : Finset (Fin n × Fin n)}
    (y : Fin n → K) :
    Nat.card {A : ↥(supportSpace K E) // condA y A} =
      Nat.card ↥(LinearMap.ker (constraintMap (E := E) y)) :=
  Nat.card_congr (solutionEquiv y)

end Task

namespace Task

open Src.S_mo_181255

lemma natCard_pairOrthogonal_eq_sum {n : ℕ} {K : Type*} [Field K] [Fintype K]
    (A B : Matrix (Fin n) (Fin n) K) :
    (Nat.card ↥(pairOrthogonal A B) : ℚ) =
      ∑ y : Fin n → K, if y ∈ pairOrthogonal A B then (1 : ℚ) else 0 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact (Finset.sum_boole _ _).symm

lemma indicator_pairOrthogonal {n : ℕ} {K : Type*} [Field K] {E : Finset (Fin n × Fin n)}
    (y : Fin n → K) (A B : ↥(supportSpace K E)) :
    (if y ∈ pairOrthogonal A.val B.val then (1 : ℚ) else 0) =
      (if condA y A then (1 : ℚ) else 0) * (if condA y B then (1 : ℚ) else 0) := by
  classical
  by_cases hA : y ᵥ* A.val = 0 <;> by_cases hB : y ᵥ* B.val = 0 <;>
    simp [mem_pairOrthogonal, condA, hA, hB]

lemma double_sum_card {n : ℕ} {K : Type*} [Field K] [Fintype K] {E : Finset (Fin n × Fin n)} :
    (∑ A : ↥(supportSpace K E), ∑ B : ↥(supportSpace K E),
        (Nat.card ↥(pairOrthogonal A.val B.val) : ℚ)) =
      ∑ y : Fin n → K, (∑ A : ↥(supportSpace K E), if condA y A then (1 : ℚ) else 0) ^ 2 := by
  classical
  calc
    (∑ A : ↥(supportSpace K E), ∑ B : ↥(supportSpace K E),
        (Nat.card ↥(pairOrthogonal A.val B.val) : ℚ)) =
        ∑ A : ↥(supportSpace K E), ∑ B : ↥(supportSpace K E), ∑ y : Fin n → K,
          (if condA y A then (1 : ℚ) else 0) * (if condA y B then (1 : ℚ) else 0) := by
          apply Finset.sum_congr rfl
          intro A _
          apply Finset.sum_congr rfl
          intro B _
          rw [natCard_pairOrthogonal_eq_sum]
          apply Finset.sum_congr rfl
          intro y _
          exact indicator_pairOrthogonal y A B
    _ = ∑ A : ↥(supportSpace K E), ∑ y : Fin n → K, ∑ B : ↥(supportSpace K E),
          (if condA y A then (1 : ℚ) else 0) * (if condA y B then (1 : ℚ) else 0) := by
          apply Finset.sum_congr rfl
          intro A _
          exact Finset.sum_comm
    _ = ∑ y : Fin n → K, ∑ A : ↥(supportSpace K E), ∑ B : ↥(supportSpace K E),
          (if condA y A then (1 : ℚ) else 0) * (if condA y B then (1 : ℚ) else 0) :=
          Finset.sum_comm
    _ = ∑ y : Fin n → K, (∑ A : ↥(supportSpace K E), if condA y A then (1 : ℚ) else 0) ^ 2 := by
          apply Finset.sum_congr rfl
          intro y _
          rw [pow_two, Fintype.sum_mul_sum]

end Task

namespace Task

open Src.S_mo_181255

lemma sum_indicator_solution {n : ℕ} {K : Type*} [Field K] [Fintype K] {E : Finset (Fin n × Fin n)}
    (y : Fin n → K) :
    (∑ A : ↥(supportSpace K E), if condA y A then (1 : ℚ) else 0) =
      (Fintype.card K : ℚ) ^ (E.card - (neighbors E (supportFinset y)).card) := by
  classical
  have hsum : (∑ A : ↥(supportSpace K E), if condA y A then (1 : ℚ) else 0) =
      (Nat.card ↥(LinearMap.ker (constraintMap (E := E) y)) : ℚ) := by
    rw [Finset.sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact_mod_cast natCard_solution y
  rw [hsum]
  have h := card_ker_constraintMap (E := E) y
  rw [Nat.card_eq_fintype_card (α := K)] at h
  exact_mod_cast h

end Task

namespace Task

open Src.S_mo_181255

noncomputable def supportFiberEquiv {n : ℕ} {K : Type*} [Field K] (S : Finset (Fin n)) :
    {y : Fin n → K // supportFinset y = S} ≃ (↥S → {x : K // x ≠ 0}) := by
  classical
  exact
    { toFun := fun y i => ⟨y.1 i.1, (mem_supportFinset y.1 i.1).1 (y.2.symm ▸ i.2)⟩
      invFun := fun g => ⟨fun i => if h : i ∈ S then g ⟨i, h⟩ else 0, by
        ext i
        by_cases h : i ∈ S
        · simp [supportFinset, h, (g ⟨i, h⟩).2]
        · simp [supportFinset, h]⟩
      left_inv := fun y => by
        apply Subtype.ext
        funext i
        by_cases h : i ∈ S
        · simp [h]
        · have hy0 : y.1 i = 0 := by
            by_contra hne
            apply h
            rw [← y.2]
            exact (mem_supportFinset y.1 i).2 hne
          simp [h, hy0]
      right_inv := fun g => by
        funext i
        simp [i.2] }

lemma card_nonzero {K : Type*} [Field K] [Fintype K] :
    Fintype.card {x : K // x ≠ 0} = Fintype.card K - 1 := by
  classical
  have h := Fintype.card_subtype_compl (fun x : K => x = 0)
  rw [Fintype.card_subtype_eq (0 : K)] at h
  exact h

lemma card_support_fiber {n : ℕ} {K : Type*} [Field K] [Fintype K] (S : Finset (Fin n)) :
    Fintype.card {y : Fin n → K // supportFinset y = S} =
      (Fintype.card K - 1) ^ S.card := by
  classical
  rw [Fintype.card_congr (supportFiberEquiv S), Fintype.card_fun, Fintype.card_coe, card_nonzero]

lemma filter_card_support {n : ℕ} {K : Type*} [Field K] [Fintype K] (S : Finset (Fin n)) :
    (Finset.univ.filter (fun y : Fin n → K => supportFinset y = S)).card =
      (Fintype.card K - 1) ^ S.card := by
  classical
  rw [← Fintype.card_subtype]
  exact card_support_fiber S

end Task

namespace Task

open Src.S_mo_181255

lemma sum_over_y_factor {n : ℕ} {K : Type*} [Field K] [Fintype K]
    (F : Finset (Fin n) → ℚ) :
    (∑ y : Fin n → K, F (supportFinset y)) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        ((Fintype.card K : ℚ) - 1) ^ S.card * F S := by
  classical
  have hmaps : ∀ y ∈ (Finset.univ : Finset (Fin n → K)),
      supportFinset y ∈ (Finset.univ : Finset (Fin n)).powerset := by
    intro y _
    exact Finset.mem_powerset.2 (Finset.subset_univ _)
  have h := Finset.sum_fiberwise_of_maps_to' (s := Finset.univ)
    (t := (Finset.univ : Finset (Fin n)).powerset) (g := supportFinset) (f := F) hmaps
  rw [← h]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard := filter_card_support (K := K) S
  have hq : 1 ≤ Fintype.card K := Fintype.card_pos
  rw [hcard, Nat.cast_pow, Nat.cast_sub hq, Nat.cast_one]

end Task

namespace Task

open Src.S_mo_181255

lemma neighbor_card_le {n : ℕ} {K : Type*} [Field K] [Fintype K]
    {E : Finset (Fin n × Fin n)} (S : Finset (Fin n)) :
    (neighbors E S).card ≤ E.card := by
  classical
  let y : Fin n → K := fun i => if i ∈ S then 1 else 0
  have hsupp : supportFinset y = S := by
    ext i
    simp [supportFinset, y]
  have hrn := LinearMap.finrank_range_add_finrank_ker (constraintMap (E := E) y)
  rw [finrank_range_constraintMap, hsupp, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrn
  omega

lemma double_sum_card_pow {n : ℕ} {K : Type*} [Field K] [Fintype K] {E : Finset (Fin n × Fin n)} :
    (∑ A : ↥(supportSpace K E), ∑ B : ↥(supportSpace K E),
        (Nat.card ↥(pairOrthogonal A.val B.val) : ℚ)) =
      ∑ y : Fin n → K,
        ((Fintype.card K : ℚ) ^ (E.card - (neighbors E (supportFinset y)).card)) ^ 2 := by
  classical
  rw [double_sum_card]
  apply Finset.sum_congr rfl
  intro y _
  rw [sum_indicator_solution]

lemma double_sum_card_grouped {n : ℕ} {K : Type*} [Field K] [Fintype K] {E : Finset (Fin n × Fin n)} :
    (∑ A : ↥(supportSpace K E), ∑ B : ↥(supportSpace K E),
        (Nat.card ↥(pairOrthogonal A.val B.val) : ℚ)) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        ((Fintype.card K : ℚ) - 1) ^ S.card *
          ((Fintype.card K : ℚ) ^ (E.card - (neighbors E S).card)) ^ 2 := by
  classical
  rw [double_sum_card_pow]
  exact sum_over_y_factor (K := K)
    (fun S => ((Fintype.card K : ℚ) ^ (E.card - (neighbors E S).card)) ^ 2)

lemma pow_sub_two_mul {q E N : ℕ} (hq : (q : ℚ) ≠ 0) (h : N ≤ E) :
    ((q : ℚ) ^ (E - N)) ^ 2 = (q : ℚ) ^ (2 * E) / (q : ℚ) ^ (2 * N) := by
  rw [← pow_mul]
  have hexp : (E - N) * 2 = 2 * E - 2 * N := by omega
  rw [hexp, pow_sub₀ _ hq (by omega), div_eq_mul_inv]

end Task

namespace Task

open Src.S_mo_181255

lemma double_sum_card_eq_neighborhood {n : ℕ} {K : Type*} [Field K] [Fintype K]
    {E : Finset (Fin n × Fin n)} :
    (∑ A : ↥(supportSpace K E), ∑ B : ↥(supportSpace K E),
        (Nat.card ↥(pairOrthogonal A.val B.val) : ℚ)) =
      (Fintype.card K : ℚ) ^ (2 * E.card) * neighborhoodSum (Fintype.card K) E := by
  classical
  have hq : (Fintype.card K : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := K)).ne'
  rw [double_sum_card_grouped]
  calc
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        ((Fintype.card K : ℚ) - 1) ^ S.card *
          ((Fintype.card K : ℚ) ^ (E.card - (neighbors E S).card)) ^ 2) =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
          ((Fintype.card K : ℚ) - 1) ^ S.card *
            ((Fintype.card K : ℚ) ^ (2 * E.card) / (Fintype.card K : ℚ) ^ (2 * (neighbors E S).card)) := by
          apply Finset.sum_congr rfl
          intro S _
          rw [pow_sub_two_mul hq (neighbor_card_le (K := K) S)]
    _ = ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
          (Fintype.card K : ℚ) ^ (2 * E.card) *
            (((Fintype.card K : ℚ) - 1) ^ S.card / (Fintype.card K : ℚ) ^ (2 * (neighbors E S).card)) := by
          apply Finset.sum_congr rfl
          intro S _
          rw [mul_div_assoc', mul_comm (((Fintype.card K : ℚ) - 1) ^ S.card)
            ((Fintype.card K : ℚ) ^ (2 * E.card)), mul_div_assoc]
    _ = (Fintype.card K : ℚ) ^ (2 * E.card) *
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
            ((Fintype.card K : ℚ) - 1) ^ S.card / (Fintype.card K : ℚ) ^ (2 * (neighbors E S).card) :=
          (Finset.mul_sum _ _ _).symm
    _ = (Fintype.card K : ℚ) ^ (2 * E.card) * neighborhoodSum (Fintype.card K) E := rfl

end Task

namespace Task

open Src.S_mo_181255

lemma f_supportSpace_eq {n : ℕ} {K : Type*} [Field K] [Fintype K] {E : Finset (Fin n × Fin n)} :
    f (supportSpace K E) =
      ((Fintype.card K : ℚ) ^ (2 * E.card) / (Fintype.card K : ℚ) ^ n) *
        neighborhoodSum (Fintype.card K) E := by
  classical
  unfold f
  calc
    (∑ A : ↥(supportSpace K E), ∑ B : ↥(supportSpace K E),
        1 / (Fintype.card K : ℚ) ^ pairRank A.val B.val) =
        ∑ A : ↥(supportSpace K E), ∑ B : ↥(supportSpace K E),
          (Nat.card ↥(pairOrthogonal A.val B.val) : ℚ) / (Fintype.card K : ℚ) ^ n := by
          apply Finset.sum_congr rfl
          intro A _
          apply Finset.sum_congr rfl
          intro B _
          exact inv_pow_pairRank_eq_card_div A.val B.val
    _ = ∑ A : ↥(supportSpace K E),
          (∑ B : ↥(supportSpace K E), (Nat.card ↥(pairOrthogonal A.val B.val) : ℚ)) /
            (Fintype.card K : ℚ) ^ n := by
          apply Finset.sum_congr rfl
          intro A _
          rw [← Finset.sum_div]
    _ = (∑ A : ↥(supportSpace K E), ∑ B : ↥(supportSpace K E),
          (Nat.card ↥(pairOrthogonal A.val B.val) : ℚ)) / (Fintype.card K : ℚ) ^ n := by
          rw [← Finset.sum_div]
    _ = ((Fintype.card K : ℚ) ^ (2 * E.card) * neighborhoodSum (Fintype.card K) E) /
          (Fintype.card K : ℚ) ^ n := by
          rw [double_sum_card_eq_neighborhood]
    _ = ((Fintype.card K : ℚ) ^ (2 * E.card) / (Fintype.card K : ℚ) ^ n) *
          neighborhoodSum (Fintype.card K) E := by
          rw [mul_div_right_comm]

end Task

namespace Task

open Src.S_mo_181255

theorem claim_holds : Src.S_mo_181255.Claim := by
  intro n K _ _ E
  classical
  have hcard : (transposeSupport E).card = E.card := by
    exact Finset.card_image_of_injective E Prod.swap_injective
  have hE := f_supportSpace_eq (K := K) (E := E)
  have hET := f_supportSpace_eq (K := K) (E := transposeSupport E)
  rw [hcard] at hET
  have hqpos : (0 : ℚ) < Fintype.card K := by
    exact_mod_cast Fintype.card_pos
  have hC : (0 : ℚ) <
      (Fintype.card K : ℚ) ^ (2 * E.card) / (Fintype.card K : ℚ) ^ n :=
    div_pos (pow_pos hqpos _) (pow_pos hqpos _)
  rw [hE, hET]
  constructor
  · intro h
    exact le_of_mul_le_mul_left h hC
  · intro h
    exact mul_le_mul_of_nonneg_left h hC.le

end Task

namespace Bridge

open Src.S_mo_181255 Task

/-! Relating the merged definitions to ours. -/

def patternEquiv {n : ℕ} {K : Type} [Field K] {E : Finset (Fin n × Fin n)} :
    OMA.S_mo_181255.PatternMatrices K E ≃ (↥E → K) where
  toFun A e := A e.1.2 ⟨e.1.1, e.2⟩
  invFun c j i := c ⟨(i.1, j), i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma supportMatrix_patternEquiv {n : ℕ} {K : Type} [Field K] {E : Finset (Fin n × Fin n)}
    (A : OMA.S_mo_181255.PatternMatrices K E) :
    supportMatrix (K := K) (E := E) (patternEquiv A) = OMA.S_mo_181255.toMatrix A := by
  ext i j
  rw [supportMatrix, Fintype.linearCombination_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, supportVec, Matrix.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, OMA.S_mo_181255.toMatrix]
  by_cases h : (i, j) ∈ E
  · rw [dif_pos h, Finset.sum_eq_single ⟨(i, j), h⟩]
    · simp [patternEquiv]
    · intro e _ he
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact he (Subtype.ext (Prod.ext h1 h2))
    · intro hn
      exact (hn (Finset.mem_univ _)).elim
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro e _
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply h
    have he : (e : Fin n × Fin n) = (i, j) := Prod.ext h1 h2
    rw [← he]
    exact e.2

lemma range_fromCols {n : ℕ} {K : Type} [Field K] (X Y : Matrix (Fin n) (Fin n) K) :
    LinearMap.range (Matrix.fromCols X Y).mulVecLin =
      LinearMap.range X.mulVecLin ⊔ LinearMap.range Y.mulVecLin := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.fromCols_mulVec]
    exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩
  · intro hv
    obtain ⟨y, ⟨a, rfl⟩, z, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv
    exact ⟨Sum.elim a b, by
      rw [Matrix.mulVecLin_apply, Matrix.fromCols_mulVec_sumElim]
      rfl⟩

lemma rank_fromCols {n : ℕ} {K : Type} [Field K] (X Y : Matrix (Fin n) (Fin n) K) :
    (Matrix.fromCols X Y).rank = pairRank X Y := by
  simp only [Matrix.rank, pairRank]
  rw [range_fromCols]

lemma score_eq {n : ℕ} (K : Type) [Field K] [Fintype K] (E : Finset (Fin n × Fin n)) :
    OMA.S_mo_181255.score K E = f (supportSpace K E) := by
  let e := (patternEquiv (K := K) (E := E)).trans (supportEquiv (K := K) (E := E)).toEquiv
  have hv : ∀ A, ((e A : ↥(supportSpace K E)) : Matrix (Fin n) (Fin n) K) =
      OMA.S_mo_181255.toMatrix A := fun A =>
    (supportEquiv_apply _).trans (supportMatrix_patternEquiv A)
  unfold OMA.S_mo_181255.score f
  refine Fintype.sum_equiv e _ _ (fun A => ?_)
  refine Fintype.sum_equiv e _ _ (fun B => ?_)
  rw [hv, hv, rank_fromCols]

lemma transposePattern_eq {n : ℕ} (E : Finset (Fin n × Fin n)) :
    OMA.S_mo_181255.transposePattern E = transposeSupport E := by
  rw [OMA.S_mo_181255.transposePattern, transposeSupport, Finset.map_eq_image]
  rfl

lemma patternSum_eq {n : ℕ} (q : ℕ) (E : Finset (Fin n × Fin n)) :
    OMA.S_mo_181255.patternSum q E = neighborhoodSum q E := by
  rw [OMA.S_mo_181255.patternSum, neighborhoodSum, Finset.powerset_univ]
  rfl

/-! The rectangle case. -/

lemma transpose_missingRect {n : ℕ} (R C : Finset (Fin n)) :
    OMA.S_mo_181255.transposePattern (OMA.S_mo_181255.missingRect R C) =
      OMA.S_mo_181255.missingRect C R := by
  ext ⟨i, j⟩
  simp [OMA.S_mo_181255.transposePattern, OMA.S_mo_181255.missingRect, or_comm]

lemma rowNeighbors_rect_empty {n : ℕ} (R C : Finset (Fin n)) :
    (OMA.S_mo_181255.rowNeighbors (OMA.S_mo_181255.missingRect R C) ∅).card = 0 := by
  simp [OMA.S_mo_181255.rowNeighbors]

lemma rowNeighbors_rect_sub {n : ℕ} (R C S : Finset (Fin n)) (hS : S.Nonempty) (h : S ⊆ R) :
    (OMA.S_mo_181255.rowNeighbors (OMA.S_mo_181255.missingRect R C) S).card = n - C.card := by
  have hN : OMA.S_mo_181255.rowNeighbors (OMA.S_mo_181255.missingRect R C) S = Cᶜ := by
    ext j
    simp only [OMA.S_mo_181255.rowNeighbors, OMA.S_mo_181255.missingRect, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_compl]
    constructor
    · rintro ⟨i, hi, h'⟩
      rcases h' with h' | h'
      · exact (h' (h hi)).elim
      · exact h'
    · intro hj
      obtain ⟨i, hi⟩ := hS
      exact ⟨i, hi, Or.inr hj⟩
  rw [hN, Finset.card_compl, Fintype.card_fin]

lemma rowNeighbors_rect_not {n : ℕ} (R C S : Finset (Fin n)) (h : ¬ S ⊆ R) :
    (OMA.S_mo_181255.rowNeighbors (OMA.S_mo_181255.missingRect R C) S).card = n := by
  obtain ⟨i, hiS, hiR⟩ := Finset.not_subset.1 h
  have hN : OMA.S_mo_181255.rowNeighbors (OMA.S_mo_181255.missingRect R C) S = Finset.univ := by
    ext j
    simp only [OMA.S_mo_181255.rowNeighbors, OMA.S_mo_181255.missingRect, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    exact ⟨i, hiS, Or.inl hiR⟩
  rw [hN, Finset.card_univ, Fintype.card_fin]

lemma patternSum_rect {n : ℕ} (q : ℕ) (R C : Finset (Fin n)) :
    OMA.S_mo_181255.patternSum q (OMA.S_mo_181255.missingRect R C) =
      1 / (q : ℚ) ^ (2 * n) * (q : ℚ) ^ n +
        (1 / (q : ℚ) ^ (2 * (n - C.card)) - 1 / (q : ℚ) ^ (2 * n)) * (q : ℚ) ^ R.card +
        (1 - 1 / (q : ℚ) ^ (2 * (n - C.card))) := by
  set x : ℚ := 1 / (q : ℚ) ^ (2 * n)
  set y : ℚ := 1 / (q : ℚ) ^ (2 * (n - C.card))
  have hterm : ∀ S : Finset (Fin n),
      ((q : ℚ) - 1) ^ S.card /
          (q : ℚ) ^ (2 * (OMA.S_mo_181255.rowNeighbors (OMA.S_mo_181255.missingRect R C) S).card) =
        ((q : ℚ) - 1) ^ S.card * x +
          (if S ∈ R.powerset then ((q : ℚ) - 1) ^ S.card * (y - x) else 0) +
          (if S = ∅ then ((q : ℚ) - 1) ^ S.card * (1 - y) else 0) := by
    intro S
    by_cases h0 : S = ∅
    · subst h0
      rw [rowNeighbors_rect_empty, if_pos (Finset.mem_powerset.2 (Finset.empty_subset R)), if_pos rfl]
      simp only [Finset.card_empty, pow_zero, mul_zero]
      ring
    · rw [if_neg h0, add_zero]
      by_cases hR : S ⊆ R
      · rw [rowNeighbors_rect_sub R C S (Finset.nonempty_iff_ne_empty.2 h0) hR,
          if_pos (Finset.mem_powerset.2 hR), div_eq_mul_one_div]
        ring
      · rw [rowNeighbors_rect_not R C S hR, if_neg (fun h => hR (Finset.mem_powerset.1 h)),
          div_eq_mul_one_div]
        ring
  have hall : ∑ S : Finset (Fin n), ((q : ℚ) - 1) ^ S.card = (q : ℚ) ^ n := by
    have h := Fintype.sum_pow_mul_eq_add_pow (Fin n) ((q : ℚ) - 1) 1
    simp only [one_pow, mul_one, sub_add_cancel, Fintype.card_fin] at h
    exact h
  have hsub : ∑ S ∈ R.powerset, ((q : ℚ) - 1) ^ S.card = (q : ℚ) ^ R.card := by
    have h := Finset.sum_pow_mul_eq_add_pow ((q : ℚ) - 1) 1 R
    simp only [one_pow, mul_one, sub_add_cancel] at h
    exact h
  rw [OMA.S_mo_181255.patternSum]
  simp only [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hall, Finset.sum_ite_mem,
    Finset.univ_inter, ← Finset.sum_mul, hsub, Finset.sum_ite_eq' Finset.univ ∅
      (fun S : Finset (Fin n) => ((q : ℚ) - 1) ^ S.card * (1 - y)), if_pos (Finset.mem_univ _)]
  simp only [Finset.card_empty, pow_zero, one_mul]
  ring

lemma pow_two_sub {n c : ℕ} (q : ℚ) (hq : q ≠ 0) (hc : c ≤ n) :
    1 / q ^ (2 * (n - c)) = (q ^ c) ^ 2 / (q ^ n) ^ 2 := by
  have hsplit : (q ^ n) ^ 2 = q ^ (2 * (n - c)) * (q ^ c) ^ 2 := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    omega
  rw [hsplit, div_mul_eq_div_div_swap, div_self (pow_ne_zero _ (pow_ne_zero _ hq)), one_div]

lemma rect_compare {n : ℕ} (q : ℕ) (hq : 1 < q) (R C : Finset (Fin n))
    (hR : R.Nonempty) (hC : C.Nonempty) :
    OMA.S_mo_181255.patternSum q (OMA.S_mo_181255.missingRect C R) ≤
        OMA.S_mo_181255.patternSum q (OMA.S_mo_181255.missingRect R C) ↔ R.card ≤ C.card := by
  have hq' : (1 : ℚ) < q := by exact_mod_cast hq
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have hRn : R.card ≤ n := by simpa using Finset.card_le_univ R
  have hCn : C.card ≤ n := by simpa using Finset.card_le_univ C
  rw [patternSum_rect, patternSum_rect, pow_two_sub _ hq0 hRn, pow_two_sub _ hq0 hCn]
  have hx : 1 / (q : ℚ) ^ (2 * n) = 1 / ((q : ℚ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [hx]
  have ha : 1 < (q : ℚ) ^ R.card := one_lt_pow₀ hq' (Finset.card_ne_zero.2 hR)
  have hb : 1 < (q : ℚ) ^ C.card := one_lt_pow₀ hq' (Finset.card_ne_zero.2 hC)
  have hQ : 0 < ((q : ℚ) ^ n) ^ 2 := by positivity
  rw [← pow_le_pow_iff_right₀ hq', ← sub_nonneg]
  set a := (q : ℚ) ^ R.card
  set b := (q : ℚ) ^ C.card
  set Q := (q : ℚ) ^ n
  have hdiff :
      (1 / Q ^ 2 * Q + (b ^ 2 / Q ^ 2 - 1 / Q ^ 2) * a + (1 - b ^ 2 / Q ^ 2)) -
          (1 / Q ^ 2 * Q + (a ^ 2 / Q ^ 2 - 1 / Q ^ 2) * b + (1 - a ^ 2 / Q ^ 2)) =
        (b - a) * ((a - 1) * (b - 1)) / Q ^ 2 := by
    field_simp
    ring
  rw [hdiff, le_div_iff₀ hQ, zero_mul, mul_nonneg_iff_of_pos_right (by nlinarith), sub_nonneg]

end Bridge

theorem OMA.solution : type_of% @OMA.S_mo_181255.main := by
  intro K _ _ n
  have hpart : ∀ E : Finset (Fin n × Fin n),
      OMA.S_mo_181255.score K E = (Fintype.card K : ℚ) ^ (2 * E.card) / (Fintype.card K : ℚ) ^ n *
          OMA.S_mo_181255.patternSum (Fintype.card K) E ∧
        (OMA.S_mo_181255.score K (OMA.S_mo_181255.transposePattern E) ≤ OMA.S_mo_181255.score K E ↔
          OMA.S_mo_181255.patternSum (Fintype.card K) (OMA.S_mo_181255.transposePattern E) ≤
            OMA.S_mo_181255.patternSum (Fintype.card K) E) := by
    intro E
    constructor
    · rw [Bridge.score_eq, Bridge.patternSum_eq]
      exact Task.f_supportSpace_eq
    · rw [Bridge.score_eq, Bridge.score_eq, Bridge.transposePattern_eq, Bridge.patternSum_eq,
        Bridge.patternSum_eq]
      exact Task.claim_holds n K E
  refine ⟨hpart, fun R C hR hC => ?_⟩
  rw [(hpart _).2, Bridge.transpose_missingRect]
  exact Bridge.rect_compare _ Fintype.one_lt_card R C hR hC
