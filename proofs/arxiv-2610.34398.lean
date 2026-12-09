import OMAStatements.S_arxiv_2610_34398
import Mathlib

namespace OMA.P_arxiv_2610_34398

open CategoryTheory OMA.S_arxiv_2610_34398

universe u

theorem gen_of_add {R : Type u} [Ring R] (T B : ModuleCat.{u} R)
    (hB : Add T B) : Gen T B :=
  ⟨B, hB, 𝟙 B, inferInstance⟩

theorem solution_main : type_of% @OMA.S_arxiv_2610_34398.main := by
  intro k R _ _ _ _ T T₀ _ g hg
  refine ⟨gen_of_add T T₀ hg.1, ?_⟩
  intro X hX h
  obtain ⟨Y, hY, p, hp⟩ := hX
  obtain ⟨v', hv'⟩ := hg.2 Y hY (Projective.factorThru h p)
  refine ⟨v' ≫ p, ?_⟩
  rw [← Category.assoc, hv', Projective.factorThru_comp]

end OMA.P_arxiv_2610_34398

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_34398.main :=
  OMA.P_arxiv_2610_34398.solution_main
