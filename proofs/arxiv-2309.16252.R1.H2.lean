import OMAReductions.R_arxiv_2309_16252_R1

theorem OMA.solution : OMA.R_arxiv_2309_16252_R1.H2 := by
  intro n w R
  refine ⟨?_, ?_⟩
  · have hgen : ∀ i : Fin n, PresentedGroup.mk R (FreeGroup.of i) ∈
        commutator (PresentedGroup R) := by
      intro i
      have h1 : PresentedGroup.mk R (FreeGroup.of i * (w i).val⁻¹) = (1 : PresentedGroup R) :=
        PresentedGroup.one_of_mem ⟨i, rfl⟩
      rw [map_mul, map_inv, mul_inv_eq_one] at h1
      rw [h1]
      have hmem : PresentedGroup.mk R (w i).val ∈
          (commutator (FreeGroup (Fin n))).map (PresentedGroup.mk R) :=
        Subgroup.mem_map_of_mem _ (w i).property
      have hsub : (commutator (FreeGroup (Fin n))).map (PresentedGroup.mk R) ≤
          commutator (PresentedGroup R) := by
        rw [commutator_def, Subgroup.map_commutator]
        exact Subgroup.commutator_mono le_top le_top
      exact hsub hmem
    have hmem_all : ∀ y : FreeGroup (Fin n),
        PresentedGroup.mk R y ∈ commutator (PresentedGroup R) := by
      intro y
      induction y using FreeGroup.induction_on with
      | C1 => exact one_mem _
      | of i => exact hgen i
      | inv_of i =>
        rw [map_inv]
        exact inv_mem (hgen i)
      | mul x y hx hy =>
        rw [map_mul]
        exact mul_mem hx hy
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, rfl⟩ := PresentedGroup.mk_surjective R x
    exact hmem_all y
  · intro H _ f hf heq
    have hlift : FreeGroup.lift (fun i => f (FreeGroup.of i)) = f := by
      ext i
      simp
    have hrels : ∀ r ∈ R, FreeGroup.lift (fun i => f (FreeGroup.of i)) r = 1 := by
      rintro r ⟨i, rfl⟩
      rw [hlift, map_mul, map_inv, heq i, mul_inv_cancel]
    let g : PresentedGroup R →* H := PresentedGroup.toGroup hrels
    have hcomp : g.comp (PresentedGroup.mk R) = f := by
      ext i
      exact PresentedGroup.toGroup.of hrels
    refine ⟨g, ?_⟩
    intro y
    obtain ⟨x, rfl⟩ := hf y
    refine ⟨PresentedGroup.mk R x, ?_⟩
    exact DFunLike.congr_fun hcomp x
