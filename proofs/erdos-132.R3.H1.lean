import OMAReductions.R_erdos_132_R3
import Mathlib

namespace Erdos132R3H1

open Filter OMA.S_erdos_132

private lemma exists_finset_card (n : ℕ) :
    ∃ A : Finset (EuclideanSpace ℝ (Fin 2)), A.card = n := by
  let f : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun i => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(i : ℝ), 0]
  have hf : Function.Injective f := by
    intro i j hij
    have h0 := congrArg (fun v => (EuclideanSpace.equiv (Fin 2) ℝ v) 0) hij
    simp only [f, LinearIsometryEquiv.apply_symm_apply, Matrix.cons_val_zero] at h0
    exact Nat.cast_injective h0
  refine ⟨(Finset.range n).image f, ?_⟩
  rw [Finset.card_image_of_injective _ hf, Finset.card_range]

private theorem solve_H1 : OMA.R_erdos_132_R3.H1 := by
  rintro ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  rw [Filter.tendsto_atTop_atTop]
  intro B
  let M : ℕ := ⌈max B 0⌉₊
  have hev := h2 M
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn => ?_⟩
  have hM_le : M ≤ minRareCount n := by
    unfold minRareCount
    obtain ⟨A₀, hA₀⟩ := exists_finset_card n
    refine le_csInf ⟨(rareDistances A₀).card, A₀, hA₀, rfl⟩ ?_
    rintro k ⟨A, hA_card, rfl⟩
    exact hN n hn A hA_card
  have hB_le_M : B ≤ (M : ℝ) := le_trans (le_max_left B 0) (Nat.le_ceil _)
  have hM_le_R : (M : ℝ) ≤ (minRareCount n : ℝ) := by exact_mod_cast hM_le
  linarith

end Erdos132R3H1

theorem OMA.solution : OMA.R_erdos_132_R3.H1 :=
  Erdos132R3H1.solve_H1
