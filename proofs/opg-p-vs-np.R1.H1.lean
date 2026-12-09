import OMAReductions.R_opg_p_vs_np_R1

open OMA.S_opg_p_vs_np

theorem OMA.solution : OMA.R_opg_p_vs_np_R1.H1 := by
  rintro ⟨d, R, L, hR, hlen, hiff, hnotP⟩
  have hL_NP : L ∈ NPClass := by
    refine ⟨Polynomial.X ^ d + Polynomial.C d, R, hR, fun x => ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    constructor
    · intro hx
      obtain ⟨w, hwl, hRw⟩ := (hiff x).mp hx
      exact ⟨w, le_of_eq hwl, hRw⟩
    · rintro ⟨w, _, hRw⟩
      exact (hiff x).mpr ⟨w, hlen x w hRw, hRw⟩
  intro hEq
  have hL_P : L ∈ PClass := hEq ▸ hL_NP
  exact hnotP hL_P
