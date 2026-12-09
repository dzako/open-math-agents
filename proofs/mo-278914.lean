import OMAStatements.S_mo_278914
import Mathlib

open OMA.S_mo_278914 in
theorem OMA.solution : type_of% @OMA.S_mo_278914.main := by
  intro X _
  constructor
  · intro hI
    refine ⟨⟨hI.nonempty.some⟩, fun g => ?_⟩
    have c1 : Continuous fun x => (g x).1.1 := continuous_fst.comp (continuous_subtype_val.comp g.continuous)
    have c2 : Continuous fun x => (g x).1.2 := continuous_snd.comp (continuous_subtype_val.comp g.continuous)
    by_cases h2 : ∃ x, (g x).1.2
    · by_cases h1 : ∃ x, (g x).1.1
      · exfalso
        obtain ⟨x, -, hx1, hx2⟩ := hI.isPreirreducible _ _ (continuous_Prop.mp c1) (continuous_Prop.mp c2)
          (by obtain ⟨x, hx⟩ := h1; exact ⟨x, trivial, hx⟩) (by obtain ⟨x, hx⟩ := h2; exact ⟨x, trivial, hx⟩)
        exact (g x).2 ⟨hx1, hx2⟩
      · push Not at h1
        right
        refine ⟨⟨fun x => (g x).1.2, c2⟩, ?_⟩
        ext x
        · simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, right]
          exact ⟨False.elim, fun h => h1 x h⟩
        · simp [right]
    · push Not at h2
      left
      refine ⟨⟨fun x => (g x).1.1, c1⟩, ?_⟩
      ext x
      · simp [left]
      · simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, left]
        exact ⟨False.elim, fun h => h2 x h⟩
  · rintro ⟨hne, hg⟩
    refine ⟨Set.univ_nonempty, ?_⟩
    rintro u v hu hv ⟨x, -, hx⟩ ⟨y, -, hy⟩
    by_contra hc
    have hd : ∀ z, ¬ (z ∈ u ∧ z ∈ v) := fun z hz => hc ⟨z, trivial, hz⟩
    let g : C(X, Fork) := ⟨fun z => ⟨(z ∈ u, z ∈ v), hd z⟩,
      ((continuous_Prop.mpr hu).prodMk (continuous_Prop.mpr hv)).subtype_mk _⟩
    rcases hg g with ⟨f, hf⟩ | ⟨f, hf⟩
    · have := congrArg (fun k => (k y).1.2) hf
      simp [left, g] at this
      exact this hy
    · have := congrArg (fun k => (k x).1.1) hf
      simp [right, g] at this
      exact this hx
