import OMAStatements.S_arxiv_2511_02111
import Mathlib

open unitInterval in
theorem OMA.solution : type_of% @OMA.S_arxiv_2511_02111.main := by
  intro n X _ h
  let mix : (Fin n → I) × I × I × I → (Fin n → I) × I := fun p =>
    (p.1, ⟨(1 - (p.2.2.2 : ℝ)) * p.2.1 + p.2.2.2 * p.2.2.1, by
      have hx := p.2.1.2; have hy := p.2.2.1.2; have ht := p.2.2.2.2
      constructor
      · nlinarith [hx.1, hx.2, hy.1, hy.2, ht.1, ht.2]
      · nlinarith [hx.1, hx.2, hy.1, hy.2, ht.1, ht.2]⟩)
  have hmix : Continuous mix := by
    refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
    fun_prop
  refine ⟨h.comp ⟨mix, hmix⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro u a b <;>
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, mix] <;> congr 2 <;>
    apply Subtype.ext <;> simp [OMA.S_arxiv_2511_02111.fold] <;> ring
