import OMAStatements.S_mo_484326
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_484326.main := by
  intro V _ _ T g hg
  constructor
  · intro h
    refine ⟨fun t => g (0, t), ?_, ?_⟩
    · have hc : ContinuousOn (g ∘ fun t : ℝ => ((0 : ℝ), t)) (Set.Icc 0 T) := by
        refine hg.comp (Continuous.continuousOn (by fun_prop)) ?_
        intro t ht
        exact ⟨le_rfl, ht.1, ht.2⟩
      exact hc
    · intro s t hs hst htT
      have := h 0 s t le_rfl hs hst htT
      show g (s, t) = g (0, t) - g (0, s)
      exact (sub_eq_zero.1 this).symm
  · rintro ⟨f, -, hf⟩ s u t hs hsu hut htT
    rw [hf s t hs (hsu.trans hut) htT, hf s u hs hsu (hut.trans htT),
      hf u t (hs.trans hsu) hut htT]
    abel
