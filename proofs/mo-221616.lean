import OMAStatements.S_mo_221616
import Mathlib

open Matrix

lemma P221_pow {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (A : Matrix a a ℝ) (B : Matrix a b ℝ) (C : Matrix b a ℝ) (D : Matrix b b ℝ) (n : ℕ) :
    OMA.S_mo_221616.blockPowers A B C D n =
      (((fromBlocks A B C D) ^ n).toBlocks₁₁, ((fromBlocks A B C D) ^ n).toBlocks₁₂,
       ((fromBlocks A B C D) ^ n).toBlocks₂₁, ((fromBlocks A B C D) ^ n).toBlocks₂₂) := by
  induction n with
  | zero =>
    simp only [OMA.S_mo_221616.blockPowers, pow_zero, ← fromBlocks_one, toBlocks_fromBlocks₁₁,
      toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  | succ n ih =>
    simp only [OMA.S_mo_221616.blockPowers, ih]
    rw [pow_succ]
    conv_rhs => rw [← fromBlocks_toBlocks ((fromBlocks A B C D) ^ n), fromBlocks_multiply]
    simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂]

lemma P221_elim {α β γ : Type*} (f f' : α → γ) (g g' : β → γ) :
    Sum.elim f g = Sum.elim f' g' ↔ f = f' ∧ g = g' := by
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (Sum.inl i), funext fun i => congrFun h (Sum.inr i)⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem OMA.solution : type_of% @OMA.S_mo_221616.main := by
  intro a b _ _ _ _ A B C D H hH M N
  have hM : M = NormedSpace.exp H := by
    rw [congrFun (NormedSpace.exp_eq_tsum ℝ) H]
    simp only [M, P221_pow, fromBlocks_toBlocks]
    rfl
  have hHt : Hᵀ = H := by
    have := hH.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  set G := NormedSpace.exp ((1/2 : ℝ) • H) with hG
  have hGG : NormedSpace.exp H = G * G := by
    rw [hG, ← sq, ← Matrix.exp_nsmul, two_smul, ← add_smul]; norm_num
  have hGt : Gᵀ = G := by
    rw [hG, ← Matrix.exp_transpose, transpose_smul, hHt]
  have hGu : IsUnit G := Matrix.isUnit_exp _
  have hNM : N = M := hM.symm
  set P := M.toBlocks₁₁
  set Q := M.toBlocks₁₂
  set R := M.toBlocks₂₁
  set S := M.toBlocks₂₂
  have hMb : M = fromBlocks P Q R S := (fromBlocks_toBlocks M).symm
  have hPdet : P.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hPv⟩ := (exists_mulVec_eq_zero_iff).2 h0
    have h1 : Sum.elim v (0 : b → ℝ) ⬝ᵥ (M *ᵥ Sum.elim v 0) = 0 := by
      rw [hMb, fromBlocks_mulVec]
      simp [Sum.elim_comp_inl, Sum.elim_comp_inr, hPv, dotProduct, Fintype.sum_sum_type]
    have hvG : ∀ u, u ᵥ* G = G *ᵥ u := fun u => by
      conv_lhs => rw [← hGt]
      exact vecMul_transpose G u
    rw [hM, hGG, ← mulVec_mulVec, dotProduct_mulVec, hvG, dotProduct_self_eq_zero] at h1
    have h2 : Sum.elim v (0 : b → ℝ) = 0 :=
      (mulVec_injective_iff_isUnit.2 hGu) (by rw [h1, mulVec_zero])
    apply hv
    funext i
    have := congrFun h2 (Sum.inl i)
    simpa using this
  have hPu : IsUnit P.det := isUnit_iff_ne_zero.2 hPdet
  refine ⟨hPu, fun x y z w => ?_⟩
  have hinv : P⁻¹ * P = 1 := nonsing_inv_mul P hPu
  have hinv' : P * P⁻¹ = 1 := mul_nonsing_inv P hPu
  rw [hNM, hMb, fromBlocks_mulVec, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, P221_elim]
  constructor
  · rintro ⟨h1, h2⟩
    subst h1 h2
    refine ⟨?_, ?_⟩ <;>
    · simp only [mulVec_add, neg_mulVec, mulVec_neg, sub_mulVec, mulVec_mulVec, mul_neg, neg_mul,
        ← mul_assoc, hinv, hinv', one_mul, mul_one, one_mulVec]
      try simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left,
        Matrix.nonsing_inv_mul_cancel_left, hPu, hinv, hinv', Matrix.mul_one, Matrix.one_mul]
      abel
  · rintro ⟨h1, h2⟩
    subst h1 h2
    refine ⟨?_, ?_⟩ <;>
    · simp only [mulVec_add, neg_mulVec, mulVec_neg, sub_mulVec, mulVec_mulVec, mul_neg, neg_mul,
        ← mul_assoc, hinv, hinv', one_mul, mul_one, one_mulVec]
      try simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left,
        Matrix.nonsing_inv_mul_cancel_left, hPu, hinv, hinv', Matrix.mul_one, Matrix.one_mul]
      abel
