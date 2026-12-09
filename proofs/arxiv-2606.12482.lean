import OMAStatements.S_arxiv_2606_12482
import Mathlib

namespace OMA.P_arxiv_2606_12482

open OMA.S_arxiv_2606_12482

theorem solution_main : type_of% @OMA.S_arxiv_2606_12482.main := by
  intro X I G H G' H' _ _ _ _ _ _ _ _ _ M M' W _ _ g h F0 F1 c0 c1 hb ha hc
  obtain ⟨h1, h2, h3, h4⟩ := hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i x hi
    exact (congrArg F0 (h1 i x hi)).trans (map_one F0)
  · intro i j k x hi hj hk
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [← hb, ← map_mul, ← map_mul, h2 i j k x hi hj hk]
  · intro i j x hi hj
    exact ⟨(congrArg F1 (h3 i j x hi hj).1).trans (map_one F1),
      (congrArg F1 (h3 i j x hi hj).2).trans (map_one F1)⟩
  · intro i j k l x hi hj hk hl
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [← ha, ← map_mul, ← map_mul, h4 i j k l x hi hj hk hl]

end OMA.P_arxiv_2606_12482

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_12482.main :=
  OMA.P_arxiv_2606_12482.solution_main
