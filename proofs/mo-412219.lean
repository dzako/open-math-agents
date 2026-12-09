import OMAStatements.S_mo_412219
import Mathlib

open OMA.S_mo_412219 in
theorem OMA.solution : type_of% @OMA.S_mo_412219.main := by
  intro G _
  refine ⟨fun _ => inferInstance, ?_, ?_⟩
  · intro hfg
    classical
    obtain ⟨S, hS⟩ := hfg.out
    let c : G →* (G → G) := Pi.constMonoidHom G G
    rw [Group.fg_iff_subgroup_fg]
    refine ⟨S.image c ∪ {fun x : G => x}, ?_⟩
    apply le_antisymm
    · apply Subgroup.closure_mono
      intro f hf
      simp only [Finset.coe_union, Finset.coe_image, Finset.coe_singleton, Set.mem_union,
        Set.mem_image, Set.mem_singleton_iff] at hf
      rcases hf with ⟨g, -, rfl⟩ | rfl
      · exact Or.inl ⟨g, rfl⟩
      · exact Or.inr rfl
    · rw [E, Subgroup.closure_le]
      rintro f (⟨g, rfl⟩ | hf)
      · have hg : g ∈ Subgroup.closure (S : Set G) := by rw [hS]; trivial
        have h1 : c g ∈ (Subgroup.closure (S : Set G)).map c := ⟨g, hg, rfl⟩
        rw [MonoidHom.map_closure] at h1
        refine Subgroup.closure_mono ?_ h1
        intro f hf
        obtain ⟨s, hs, rfl⟩ := hf
        simp only [Finset.coe_union, Finset.coe_image, Finset.coe_singleton]
        exact Or.inl ⟨s, hs, rfl⟩
      · rw [Set.mem_singleton_iff] at hf
        subst hf
        apply Subgroup.subset_closure
        simp
  · intro hRF φ hφ
    have : ∃ x, φ.1 x ≠ 1 := by
      by_contra h
      push Not at h
      apply hφ
      ext x
      exact h x
    obtain ⟨x, hx⟩ := this
    obtain ⟨N, hN, hNf, hxN⟩ := hRF _ hx
    let ev : E G →* G := (Pi.evalMonoidHom (fun _ : G => G) x).comp (E G).subtype
    refine ⟨N.comap ev, hN.comap ev, ⟨?_⟩, ?_⟩
    · rw [Subgroup.index_comap]
      haveI := hN
      intro h0
      have hd := Subgroup.relIndex_dvd_index_of_normal N ev.range
      rw [h0] at hd
      exact hNf.1 (Nat.eq_zero_of_zero_dvd hd)
    · rw [Subgroup.mem_comap]
      exact hxN
