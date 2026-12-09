import OMAStatements.S_mo_231738
import Mathlib

open OMA.S_mo_231738
open Filter
open scoped Matrix Topology

def vv : Fin 4 → Fin 2 → ℝ := ![![1, 0], ![0, 1], ![1, 1], ![1, -1]]

lemma fixed : step vv (initial 2) = initial 2 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [step, initial, vv, Fin.sum_univ_four, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.one_apply] <;> norm_num

theorem X_main : ¬ (∀ (n N : ℕ), 0 < n → 0 < N →
    ∀ v : Fin N → Fin n → ℝ,
      Function.Injective v →
      (∀ a, v a ≠ 0) →
      Submodule.span ℝ (Set.range v) = ⊤ →
      (¬ Pairwise (fun a b => v a ⬝ᵥ v b = 0)) →
      ∃ L : Matrix (Fin n) (Fin n) ℝ,
        L.transpose = L ∧ L * L = L ∧ L.rank = 1 ∧
        Tendsto (fun k : ℕ => (step v)^[k] (initial n)) atTop (𝓝 L)) := by
  intro h
  have hinj : Function.Injective vv := by
    intro a b hab
    have h0 := congrFun hab 0
    have h1 := congrFun hab 1
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; simp [vv] at h0 h1 <;> norm_num at h0 h1)
  have hne : ∀ a, vv a ≠ 0 := by
    intro a; fin_cases a <;> simp [vv, funext_iff, Fin.forall_fin_two]
  have hspan : Submodule.span ℝ (Set.range vv) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    have hx : x = x 0 • vv 0 + x 1 • vv 1 := by
      funext i; fin_cases i <;> simp [vv]
    rw [hx]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hpw : ¬ Pairwise (fun a b => vv a ⬝ᵥ vv b = 0) := by
    intro hp
    have := hp (show (0 : Fin 4) ≠ 2 by decide)
    simp [vv, dotProduct, Fin.sum_univ_two] at this
  obtain ⟨L, -, hLL, -, hT⟩ := h 2 4 (by norm_num) (by norm_num) vv hinj hne hspan hpw
  have hc : (fun k : ℕ => (step vv)^[k] (initial 2)) = fun _ => initial 2 := by
    funext k; exact Function.iterate_fixed fixed k
  rw [hc] at hT
  have hL := tendsto_nhds_unique tendsto_const_nhds hT
  subst hL
  have := congrFun (congrFun hLL 0) 0
  simp [initial, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at this


theorem OMA.solution : type_of% @OMA.S_mo_231738.main := X_main
