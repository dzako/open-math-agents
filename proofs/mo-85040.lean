import OMAStatements.S_mo_85040
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_85040.main := by
  constructor
  · intro G _ _ _ f
    constructor
    · rintro ⟨hcont, hmem⟩
      refine ⟨hcont, fun S => ?_⟩
      let res : (G → G) → (S → G) := fun g x => g x.1
      have hres : Continuous res := continuous_pi fun x => continuous_apply x.1
      have himg : res '' (Set.range fun n : ℤ => fun x : G => x ^ n) =
          Set.range fun n : ℤ => fun x : S => (x : G) ^ n := by
        ext h
        simp only [Set.mem_image, Set.mem_range, res]
        constructor
        · rintro ⟨g, ⟨n, rfl⟩, rfl⟩
          exact ⟨n, rfl⟩
        · rintro ⟨n, rfl⟩
          exact ⟨fun x : G => x ^ n, ⟨n, rfl⟩, rfl⟩
      rw [← himg]
      exact image_closure_subset_closure_image hres ⟨f, hmem, rfl⟩
    · rintro ⟨hcont, hfin⟩
      refine ⟨hcont, ?_⟩
      rw [mem_closure_iff_nhds]
      intro U hU
      rw [nhds_pi, Filter.mem_pi] at hU
      obtain ⟨I, hI, t, ht, hsub⟩ := hU
      let S : Finset G := hI.toFinset
      let V : Set (S → G) := Set.pi Set.univ fun x : S => t x.1
      have hV : V ∈ 𝓝 (fun x : S => f x.1) := by
        rw [nhds_pi]
        exact Filter.mem_pi.mpr ⟨Set.univ, Set.finite_univ, fun x : S => t x.1,
          fun x => ht x.1, subset_rfl⟩
      obtain ⟨h, hhV, n, rfl⟩ := mem_closure_iff_nhds.mp (hfin S) V hV
      refine ⟨fun x : G => x ^ n, hsub ?_, ⟨n, rfl⟩⟩
      intro x hx
      exact hhV ⟨x, hI.mem_toFinset.mpr hx⟩ (Set.mem_univ _)
  · intro G _ _ _ Y _ k
    rw [continuous_induced_rng]
    exact continuous_pi_iff
