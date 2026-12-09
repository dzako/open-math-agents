import OMAStatements.S_mo_212657
import Mathlib

/-!
# Proof of MathOverflow 212657: Uniqueness of positive edge weights from resistance distances

For `n1 = 0` or `n2 = 0`, the weight matrix space is a subsingleton. When `n1 ≥ 1` and
`n2 ≥ 1`, `M S = lap S + (1/(n1+n2)) • J` is symmetric and positive definite (hence invertible),
and satisfies `M S *ᵥ 1 = 1`. Therefore `(Ldag S) *ᵥ 1 = 0`, which allows recovering the diagonal
and all entries of `Ldag S` uniquely from `resist S`. Equality `Ldag S = Ldag S'` implies
`(M S)⁻¹ = (M S')⁻¹`, hence `M S = M S'`, `lap S = lap S'`, and `S = S'`.
-/

namespace OMA.P_mo_212657

open OMA.S_mo_212657
open Matrix

private noncomputable def regLap {n1 n2 : ℕ} (S : Matrix (Fin n1) (Fin n2) ℝ) :
    Matrix (Fin n1 ⊕ Fin n2) (Fin n1 ⊕ Fin n2) ℝ :=
  lap S + (1 / (n1 + n2 : ℝ)) • J n1 n2

private lemma dotProduct_sum {n1 n2 : ℕ} (f g : Fin n1 ⊕ Fin n2 → ℝ) :
    dotProduct f g = (∑ i : Fin n1, f (Sum.inl i) * g (Sum.inl i)) +
      (∑ j : Fin n2, f (Sum.inr j) * g (Sum.inr j)) := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma lap_mulVec_inl {n1 n2 : ℕ} (S : Matrix (Fin n1) (Fin n2) ℝ)
    (x : Fin n1 ⊕ Fin n2 → ℝ) (i : Fin n1) :
    (lap S).mulVec x (Sum.inl i) =
      ∑ j : Fin n2, S i j * (x (Sum.inl i) - x (Sum.inr j)) := by
  simp only [lap, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.diagonal_apply, Matrix.neg_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma lap_mulVec_inr {n1 n2 : ℕ} (S : Matrix (Fin n1) (Fin n2) ℝ)
    (x : Fin n1 ⊕ Fin n2 → ℝ) (j : Fin n2) :
    (lap S).mulVec x (Sum.inr j) =
      ∑ i : Fin n1, S i j * (x (Sum.inr j) - x (Sum.inl i)) := by
  simp only [lap, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply, Matrix.neg_apply, Matrix.transpose_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma quadForm_regLap {n1 n2 : ℕ} (S : Matrix (Fin n1) (Fin n2) ℝ)
    (x : Fin n1 ⊕ Fin n2 → ℝ) :
    dotProduct x ((regLap S).mulVec x) =
      (∑ i : Fin n1, ∑ j : Fin n2, S i j * (x (Sum.inl i) - x (Sum.inr j)) ^ 2) +
      (1 / (n1 + n2 : ℝ)) * (∑ u : Fin n1 ⊕ Fin n2, x u) ^ 2 := by
  rw [regLap, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hlap : dotProduct x ((lap S).mulVec x) =
      ∑ i : Fin n1, ∑ j : Fin n2, S i j * (x (Sum.inl i) - x (Sum.inr j)) ^ 2 := by
    rw [dotProduct_sum]
    simp_rw [lap_mulVec_inl, lap_mulVec_inr, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j i => x (Sum.inr j) * (S i j * (x (Sum.inr j) - x (Sum.inl i))))]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hJ : dotProduct x ((OMA.S_mo_212657.J n1 n2).mulVec x) =
      (∑ u : Fin n1 ⊕ Fin n2, x u) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, OMA.S_mo_212657.J, Matrix.of_apply, one_mul]
    rw [← Finset.sum_mul, sq]
  rw [hlap, hJ]

private lemma isUnit_det_regLap {n1 n2 : ℕ} (hn1 : 0 < n1) (hn2 : 0 < n2)
    (S : Matrix (Fin n1) (Fin n2) ℝ) (hS : ∀ i j, 0 < S i j) :
    IsUnit (regLap S).det := by
  apply Ne.isUnit
  intro hdet
  rw [← Matrix.exists_mulVec_eq_zero_iff] at hdet
  obtain ⟨x, hxne, hx⟩ := hdet
  have hq : dotProduct x ((regLap S).mulVec x) = 0 := by
    rw [hx, dotProduct_zero]
  rw [quadForm_regLap] at hq
  have hc : (0 : ℝ) < 1 / (n1 + n2 : ℝ) := by positivity
  have h1_nn : 0 ≤ ∑ i : Fin n1, ∑ j : Fin n2, S i j * (x (Sum.inl i) - x (Sum.inr j)) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hS i j).le (sq_nonneg _)
  have h2_nn : 0 ≤ (1 / (n1 + n2 : ℝ)) * (∑ u : Fin n1 ⊕ Fin n2, x u) ^ 2 :=
    mul_nonneg hc.le (sq_nonneg _)
  have h1_eq : ∑ i : Fin n1, ∑ j : Fin n2, S i j * (x (Sum.inl i) - x (Sum.inr j)) ^ 2 = 0 := by
    linarith
  have h2_eq : (1 / (n1 + n2 : ℝ)) * (∑ u : Fin n1 ⊕ Fin n2, x u) ^ 2 = 0 := by
    linarith
  have hsum_zero : ∑ u : Fin n1 ⊕ Fin n2, x u = 0 := by
    have hsq0 : (∑ u : Fin n1 ⊕ Fin n2, x u) ^ 2 = 0 := (mul_eq_zero.mp h2_eq).resolve_left hc.ne'
    exact sq_eq_zero_iff.mp hsq0
  have hdiff_zero : ∀ i : Fin n1, ∀ j : Fin n2, x (Sum.inl i) = x (Sum.inr j) := by
    intro i j
    have hi : ∑ j' : Fin n2, S i j' * (x (Sum.inl i) - x (Sum.inr j')) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ =>
        Finset.sum_nonneg fun j' _ => mul_nonneg (hS i' j').le (sq_nonneg _))).mp
        h1_eq i (Finset.mem_univ i)
    have hij : S i j * (x (Sum.inl i) - x (Sum.inr j)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ =>
        mul_nonneg (hS i j').le (sq_nonneg _))).mp
        hi j (Finset.mem_univ j)
    have hsq : (x (Sum.inl i) - x (Sum.inr j)) ^ 2 = 0 :=
      (mul_eq_zero.mp hij).resolve_left (hS i j).ne'
    linarith [sq_eq_zero_iff.mp hsq]
  let i0 : Fin n1 := ⟨0, hn1⟩
  let j0 : Fin n2 := ⟨0, hn2⟩
  have hconst : ∀ u : Fin n1 ⊕ Fin n2, x u = x (Sum.inr j0) := by
    intro u
    cases u with
    | inl i => exact hdiff_zero i j0
    | inr j => exact (hdiff_zero i0 j).symm.trans (hdiff_zero i0 j0)
  have hsum_const : ∑ u : Fin n1 ⊕ Fin n2, x u = (n1 + n2 : ℝ) * x (Sum.inr j0) := by
    calc ∑ u : Fin n1 ⊕ Fin n2, x u
        = ∑ _u : Fin n1 ⊕ Fin n2, x (Sum.inr j0) :=
          Finset.sum_congr rfl fun u _ => hconst u
      _ = (Fintype.card (Fin n1 ⊕ Fin n2) : ℝ) * x (Sum.inr j0) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (n1 + n2 : ℝ) * x (Sum.inr j0) := by
          simp [Fintype.card_sum]
  have hnpos : (n1 + n2 : ℝ) ≠ 0 := by positivity
  have hj0 : x (Sum.inr j0) = 0 := by
    rw [hsum_const] at hsum_zero
    exact (mul_eq_zero.mp hsum_zero).resolve_left hnpos
  apply hxne
  ext u
  rw [hconst u, hj0]
  rfl

private lemma Ldag_row_sum {n1 n2 : ℕ} (hn1 : 0 < n1) (hn2 : 0 < n2)
    (S : Matrix (Fin n1) (Fin n2) ℝ) (hS : ∀ i j, 0 < S i j) (u : Fin n1 ⊕ Fin n2) :
    ∑ v : Fin n1 ⊕ Fin n2, Ldag S u v = 0 := by
  let ones : Fin n1 ⊕ Fin n2 → ℝ := fun _ => 1
  have hlap1 : (lap S).mulVec ones = 0 := by
    ext w
    cases w with
    | inl i => simp [lap_mulVec_inl, ones]
    | inr j => simp [lap_mulVec_inr, ones]
  have hJ1 : ((1 / (n1 + n2 : ℝ)) • OMA.S_mo_212657.J n1 n2).mulVec ones = ones := by
    rw [Matrix.smul_mulVec]
    ext w
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, OMA.S_mo_212657.J,
      Matrix.of_apply, ones, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_sum, Fintype.card_fin, Nat.cast_add, one_div]
    exact inv_mul_cancel₀ (by positivity)
  have hM1 : (regLap S).mulVec ones = ones := by
    rw [regLap, Matrix.add_mulVec, hlap1, zero_add, hJ1]
  have hdet := isUnit_det_regLap hn1 hn2 S hS
  have hMinv1 : (regLap S)⁻¹.mulVec ones = ones := by
    calc (regLap S)⁻¹.mulVec ones
        = (regLap S)⁻¹.mulVec ((regLap S).mulVec ones) := by rw [hM1]
      _ = ((regLap S)⁻¹ * regLap S).mulVec ones := by rw [Matrix.mulVec_mulVec]
      _ = (1 : Matrix (Fin n1 ⊕ Fin n2) (Fin n1 ⊕ Fin n2) ℝ).mulVec ones := by
          rw [Matrix.nonsing_inv_mul _ hdet]
      _ = ones := Matrix.one_mulVec ones
  have hLdag1 : (Ldag S).mulVec ones = 0 := by
    change ((regLap S)⁻¹ - (1 / (n1 + n2 : ℝ)) • J n1 n2).mulVec ones = 0
    rw [Matrix.sub_mulVec, hMinv1, hJ1, sub_self]
  have hu := congr_fun hLdag1 u
  simp only [Matrix.mulVec, dotProduct, ones, mul_one, Pi.zero_apply] at hu
  exact hu

private lemma resist_eq_implies_Ldag_eq {n1 n2 : ℕ} (hn1 : 0 < n1) (hn2 : 0 < n2)
    (S S' : Matrix (Fin n1) (Fin n2) ℝ)
    (hS : ∀ i j, 0 < S i j) (hS' : ∀ i j, 0 < S' i j)
    (hres : ∀ u v, resist S u v = resist S' u v) :
    Ldag S = Ldag S' := by
  have row_sum_resist : ∀ (A : Matrix (Fin n1) (Fin n2) ℝ)
      (hA : ∀ i j, 0 < A i j) (u : Fin n1 ⊕ Fin n2),
      ∑ v : Fin n1 ⊕ Fin n2, resist A u v =
        (n1 + n2 : ℝ) * Ldag A u u + ∑ v : Fin n1 ⊕ Fin n2, Ldag A v v := by
    intro A hA u
    have hsumA := Ldag_row_sum hn1 hn2 A hA u
    simp only [resist]
    calc ∑ v : Fin n1 ⊕ Fin n2, (Ldag A u u + Ldag A v v - 2 * Ldag A u v)
        = (∑ _v : Fin n1 ⊕ Fin n2, Ldag A u u) + ∑ v : Fin n1 ⊕ Fin n2, Ldag A v v -
            2 * ∑ v : Fin n1 ⊕ Fin n2, Ldag A u v := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ = (n1 + n2 : ℝ) * Ldag A u u + ∑ v : Fin n1 ⊕ Fin n2, Ldag A v v := by
          rw [hsumA, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.cast_add]
  have total_sum_resist : ∀ (A : Matrix (Fin n1) (Fin n2) ℝ) (hA : ∀ i j, 0 < A i j),
      ∑ u : Fin n1 ⊕ Fin n2, ∑ v : Fin n1 ⊕ Fin n2, resist A u v =
        2 * (n1 + n2 : ℝ) * ∑ v : Fin n1 ⊕ Fin n2, Ldag A v v := by
    intro A hA
    simp_rw [row_sum_resist A hA]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.cast_add]
    ring
  have hnpos : (n1 + n2 : ℝ) ≠ 0 := by positivity
  have htr : ∑ v : Fin n1 ⊕ Fin n2, Ldag S v v = ∑ v : Fin n1 ⊕ Fin n2, Ldag S' v v := by
    have htot :
        ∑ u : Fin n1 ⊕ Fin n2, ∑ v : Fin n1 ⊕ Fin n2, resist S u v =
        ∑ u : Fin n1 ⊕ Fin n2, ∑ v : Fin n1 ⊕ Fin n2, resist S' u v := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hres u v
    rw [total_sum_resist S hS, total_sum_resist S' hS'] at htot
    have h2n : 2 * (n1 + n2 : ℝ) ≠ 0 := by positivity
    exact mul_left_cancel₀ h2n htot
  have hdiag : ∀ u : Fin n1 ⊕ Fin n2, Ldag S u u = Ldag S' u u := by
    intro u
    have hu : ∑ v : Fin n1 ⊕ Fin n2, resist S u v = ∑ v : Fin n1 ⊕ Fin n2, resist S' u v :=
      Finset.sum_congr rfl fun v _ => hres u v
    rw [row_sum_resist S hS u, row_sum_resist S' hS' u, htr] at hu
    exact mul_left_cancel₀ hnpos (add_right_cancel hu)
  ext u v
  have huv := hres u v
  simp only [resist, hdiag u, hdiag v] at huv
  linarith

theorem proof_main : ∀ (n1 n2 : ℕ) (S S' : Matrix (Fin n1) (Fin n2) ℝ),
    (∀ i j, 0 < S i j) → (∀ i j, 0 < S' i j) →
    (∀ u v, resist S u v = resist S' u v) → S = S' := by
  intro n1 n2 S S' hS hS' hres
  by_cases hn1 : n1 = 0
  · subst hn1; ext i; exact Fin.elim0 i
  by_cases hn2 : n2 = 0
  · subst hn2; ext _ j; exact Fin.elim0 j
  have hn1pos : 0 < n1 := Nat.pos_of_ne_zero hn1
  have hn2pos : 0 < n2 := Nat.pos_of_ne_zero hn2
  have hLdag := resist_eq_implies_Ldag_eq hn1pos hn2pos S S' hS hS' hres
  have hinv : (regLap S)⁻¹ = (regLap S')⁻¹ := by
    have h := congrArg (fun M => M + (1 / (n1 + n2 : ℝ)) • J n1 n2) hLdag
    dsimp only [Ldag, regLap] at h ⊢
    simp only [sub_add_cancel] at h
    exact h
  have hdet := isUnit_det_regLap hn1pos hn2pos S hS
  have hdet' := isUnit_det_regLap hn1pos hn2pos S' hS'
  have hreg : regLap S = regLap S' := by
    calc regLap S
        = regLap S * ((regLap S')⁻¹ * regLap S') := by
          rw [Matrix.nonsing_inv_mul _ hdet', mul_one]
      _ = regLap S * ((regLap S)⁻¹ * regLap S') := by
          rw [hinv]
      _ = (regLap S * (regLap S)⁻¹) * regLap S' := (Matrix.mul_assoc _ _ _).symm
      _ = regLap S' := by
          rw [Matrix.mul_nonsing_inv _ hdet, one_mul]
  have hlap : lap S = lap S' := by
    have h := congrArg (fun M => M - (1 / (n1 + n2 : ℝ)) • J n1 n2) hreg
    dsimp only [regLap] at h
    simp only [add_sub_cancel_right] at h
    exact h
  ext i j
  have hij := congr_fun (congr_fun hlap (Sum.inl i)) (Sum.inr j)
  simp only [lap, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply] at hij
  linarith

end OMA.P_mo_212657

theorem OMA.solution : type_of% @OMA.S_mo_212657.main := @OMA.P_mo_212657.proof_main
