import OMAStatements.S_mo_454235
import Mathlib

open Matrix
open scoped ComplexOrder

namespace OMA.Aux454235
open Matrix
open scoped ComplexOrder

lemma extract {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (hP : P.PosSemidef) (hr : P.rank ≤ 1) :
    ∃ v : Fin n → ℂ, ∀ a b, P a b = star (v a) * v b := by
  obtain ⟨m, u, hu⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hP
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin m) (Fin n) ℂ, ∀ i b, B i b = star (u i b) :=
    ⟨fun i b => star (u i b), fun _ _ => rfl⟩
  have hPB : P = Bᴴ * B := by
    ext a b
    rw [hu, Matrix.sum_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp [Matrix.vecMulVec_apply, hB]
  rw [hPB, Matrix.rank_conjTranspose_mul_self, Matrix.rank_eq_finrank_span_row,
    finrank_le_one_iff] at hr
  obtain ⟨⟨v0, hv0⟩, hv⟩ := hr
  have hrow : ∀ j, ∃ c : ℂ, ∀ x, B j x = c * v0 x := by
    intro j
    obtain ⟨c, hc⟩ := hv ⟨B.row j, Submodule.subset_span (Set.mem_range_self j)⟩
    refine ⟨c, fun x => ?_⟩
    have h1 := congrArg Subtype.val hc
    have h2 := congrFun h1 x
    simpa using h2.symm
  choose c hc using hrow
  have hs : (0 : ℝ) ≤ ∑ j, ‖c j‖ ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hsq : ((Real.sqrt (∑ j, ‖c j‖ ^ 2) : ℝ) : ℂ) * ((Real.sqrt (∑ j, ‖c j‖ ^ 2) : ℝ) : ℂ)
      = ∑ j, star (c j) * c j := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hs, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  refine ⟨fun a => ((Real.sqrt (∑ j, ‖c j‖ ^ 2) : ℝ) : ℂ) * v0 a, fun a b => ?_⟩
  rw [hPB, Matrix.mul_apply]
  calc ∑ j, Bᴴ a j * B j b = ∑ j, (star (c j) * c j) * (star (v0 a) * v0 b) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Matrix.conjTranspose_apply, hc j a, hc j b, star_mul']
        ring
    _ = (∑ j, star (c j) * c j) * (star (v0 a) * v0 b) := (Finset.sum_mul _ _ _).symm
    _ = star (((Real.sqrt (∑ j, ‖c j‖ ^ 2) : ℝ) : ℂ) * v0 a)
          * (((Real.sqrt (∑ j, ‖c j‖ ^ 2) : ℝ) : ℂ) * v0 b) := by
        rw [← hsq]
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
        ring

end OMA.Aux454235

theorem OMA.solution : type_of% @OMA.S_mo_454235.main := by
  intro n A
  constructor
  · rintro ⟨U, hU, hUA⟩
    refine ⟨fun i => (Matrix.replicateRow (Fin 1) (U i)).conjTranspose
      * Matrix.replicateRow (Fin 1) (U i), ?_, ?_⟩
    · intro i
      refine ⟨Matrix.posSemidef_conjTranspose_mul_self _, ?_, ?_⟩
      · calc ((Matrix.replicateRow (Fin 1) (U i)).conjTranspose
              * Matrix.replicateRow (Fin 1) (U i)).rank
            ≤ (Matrix.replicateRow (Fin 1) (U i)).rank := Matrix.rank_mul_le_right _ _
          _ ≤ Fintype.card (Fin 1) := Matrix.rank_le_card_height _
          _ = 1 := Fintype.card_fin 1
      · rw [Matrix.mul_assoc, ← Matrix.replicateRow_vecMul, hUA i]
        ext a b
        simp
    · ext a b
      rw [Matrix.sum_apply, ← hU, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro i _
      simp [Matrix.mul_apply]
  · rintro ⟨P, hP, hsum⟩
    have hex : ∀ i, ∃ v : Fin n → ℂ, ∀ a b, P i a b = star (v a) * v b :=
      fun i => OMA.Aux454235.extract (P i) (hP i).1 (hP i).2.1
    choose v hv using hex
    refine ⟨Matrix.of v, ?_, ?_⟩
    · ext a b
      rw [Matrix.mul_apply, ← hsum, Matrix.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [hv i a b]
      rfl
    · intro i
      have h0 := (hP i).2.2
      show Matrix.vecMul (v i) (A i) = 0
      by_cases hz : v i = 0
      · rw [hz]
        exact Matrix.zero_vecMul _
      · obtain ⟨a, ha⟩ : ∃ a, v i a ≠ 0 := Function.ne_iff.mp hz
        funext c
        have h1 := congrFun (congrFun h0 a) c
        rw [Matrix.mul_apply] at h1
        simp only [hv i] at h1
        have h2 : star (v i a) * (Matrix.vecMul (v i) (A i)) c = 0 := by
          have h1' : ∑ x, star (v i a) * v i x * A i x c = 0 := h1
          refine Eq.trans ?_ h1'
          simp only [Matrix.vecMul, dotProduct, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          ring
        rcases mul_eq_zero.mp h2 with h3 | h3
        · exact absurd (star_eq_zero.mp h3) ha
        · exact h3
