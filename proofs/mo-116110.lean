import OMAStatements.S_mo_116110

open OMA.S_mo_116110 SimpleGraph

private lemma indepNum_le_of_nonadj_map {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : V → W)
    (hf : ∀ u v, u ≠ v → ¬ G.Adj u v → f u ≠ f v ∧ ¬ H.Adj (f u) (f v)) :
    G.indepNum ≤ H.indepNum := by
  obtain ⟨S, hS_indep, hS_card⟩ := G.exists_isNIndepSet_indepNum
  have h_inj : Set.InjOn f S := by
    intro u hu v hv huv
    by_contra hne
    exact (hf u v hne (hS_indep hu hv hne)).1 huv
  have h_img_indep : H.IsIndepSet (S.image f : Set W) := by
    intro a ha b hb hab
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨v, hv, rfl⟩ := hb
    have huv : u ≠ v := fun h => hab (congrArg f h)
    exact (hf u v huv (hS_indep hu hv huv)).2
  rw [← hS_card, ← Finset.card_image_of_injOn h_inj]
  exact h_img_indep.card_le_indepNum

private lemma strongPower_indepNum_le {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (k : ℕ) (f : V → W)
    (hf : ∀ u v, u ≠ v → ¬ G.Adj u v → f u ≠ f v ∧ ¬ H.Adj (f u) (f v)) :
    (strongPower G k).indepNum ≤ (strongPower H k).indepNum := by
  apply indepNum_le_of_nonadj_map (fun (x : Fin k → V) (i : Fin k) => f (x i))
  intro x y hxy h_nonadj
  simp only [strongPower, ne_eq, not_and, not_forall, not_or] at h_nonadj
  obtain ⟨i, hi_ne, hi_nonadj⟩ := h_nonadj hxy
  obtain ⟨hfi_ne, hfi_nonadj⟩ := hf (x i) (y i) hi_ne hi_nonadj
  refine ⟨fun h => hfi_ne (congrFun h i), ?_⟩
  simp only [strongPower, ne_eq, not_and, not_forall, not_or]
  intro _
  exact ⟨i, hfi_ne, hfi_nonadj⟩

private lemma wheel_indepNum_eq (rem : Finset (Fin 5))
    (hrem : rem ⊆ {0, 1}) (k : ℕ) :
    (strongPower (wheel rem) k).indepNum = (strongPower (cycleGraph 5) k).indepNum := by
  apply le_antisymm
  · let phi : Option (Fin 5) → Fin 5 := fun o => match o with
      | none => 3
      | some i => i
    apply strongPower_indepNum_le k phi
    intro u v huv h_nonadj
    cases u with
    | none =>
      cases v with
      | none => exact absurd rfl huv
      | some j =>
        have hj : j ∈ rem := by
          simpa [wheel] using h_nonadj
        have hj01 : j = 0 ∨ j = 1 := by
          simpa using hrem hj
        rcases hj01 with rfl | rfl
        · refine ⟨by decide, ?_⟩
          simp [phi, cycleGraph_adj] <;> decide
        · refine ⟨by decide, ?_⟩
          simp [phi, cycleGraph_adj] <;> decide
    | some i =>
      cases v with
      | none =>
        have hi : i ∈ rem := by
          simpa [wheel] using h_nonadj
        have hi01 : i = 0 ∨ i = 1 := by
          simpa using hrem hi
        rcases hi01 with rfl | rfl
        · refine ⟨by decide, ?_⟩
          simp [phi, cycleGraph_adj] <;> decide
        · refine ⟨by decide, ?_⟩
          simp [phi, cycleGraph_adj] <;> decide
      | some j =>
        have hij : i ≠ j := fun h => huv (congrArg some h)
        exact ⟨hij, h_nonadj⟩
  · apply strongPower_indepNum_le k some
    intro u v huv h_nonadj
    exact ⟨fun h => huv (Option.some.inj h), h_nonadj⟩

private lemma shannonCapacity_wheel_eq (rem : Finset (Fin 5)) (hrem : rem ⊆ {0, 1}) :
    shannonCapacity (wheel rem) = shannonCapacity (cycleGraph 5) := by
  simp only [shannonCapacity, wheel_indepNum_eq rem hrem]

theorem OMA.solution : type_of% @OMA.S_mo_116110.main := by
  refine ⟨?_, ?_, ?_⟩
  · exact shannonCapacity_wheel_eq ∅ (Finset.empty_subset _)
  · exact shannonCapacity_wheel_eq {0} (by decide)
  · exact shannonCapacity_wheel_eq {0, 1} (Finset.Subset.refl _)
