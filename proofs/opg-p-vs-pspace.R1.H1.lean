import OMAReductions.R_opg_p_vs_pspace_R1

open OMA.S_opg_p_vs_pspace Computability

theorem OMA.solution : OMA.R_opg_p_vs_pspace_R1.H1 := by
  rintro ⟨d, V, hV, hnotP⟩
  refine ⟨fun x => gameVal (fun r => V (Nat.pair x r)) (2 * ((encodeNat x).length ^ d + d)) [],
    ?_, hnotP⟩
  refine ⟨Polynomial.X ^ d + Polynomial.C d, V, hV, fun x => ?_⟩
  simp [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
