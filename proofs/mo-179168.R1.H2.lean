import OMAReductions.R_mo_179168_R1

-- Step mo-179168.R1.H2: Compactness (Tychonoff) reduction for simultaneous nonzero linear functional over a finite field
-- Credit: @PhantasticUniverse

namespace Mo179168H2

private theorem solve_H2 : OMA.R_mo_179168_R1.H2 := by
  classical
  intro K V ι _ _ _ _ v hfin
  letI : TopologicalSpace K := ⊥
  haveI : DiscreteTopology K := ⟨rfl⟩
  haveI : CompactSpace K := Finite.compactSpace
  let Lin : Set (V → K) :=
    {f | (∀ x y : V, f (x + y) = f x + f y) ∧ (∀ (c : K) (x : V), f (c • x) = c * f x)}
  have hLin_closed : IsClosed Lin := by
    have h1 : IsClosed {f : V → K | ∀ x y : V, f (x + y) = f x + f y} := by
      have : {f : V → K | ∀ x y : V, f (x + y) = f x + f y} =
          ⋂ x : V, ⋂ y : V, {f : V → K | f (x + y) = f x + f y} := by
        ext f; simp
      rw [this]
      refine isClosed_iInter fun x => isClosed_iInter fun y => ?_
      exact isClosed_eq (continuous_apply (x + y)) ((continuous_apply x).add (continuous_apply y))
    have h2 : IsClosed {f : V → K | ∀ (c : K) (x : V), f (c • x) = c * f x} := by
      have : {f : V → K | ∀ (c : K) (x : V), f (c • x) = c * f x} =
          ⋂ c : K, ⋂ x : V, {f : V → K | f (c • x) = c * f x} := by
        ext f; simp
      rw [this]
      refine isClosed_iInter fun c => isClosed_iInter fun x => ?_
      exact isClosed_eq (continuous_apply (c • x)) (continuous_const.mul (continuous_apply x))
    exact h1.inter h2
  let F : Finset ι → Set (V → K) := fun s => Lin ∩ ⋂ i ∈ s, {f : V → K | f (v i) ≠ 0}
  have hF_closed : ∀ s : Finset ι, IsClosed (F s) := by
    intro s
    refine hLin_closed.inter (isClosed_biInter fun i _ => ?_)
    show IsClosed ((fun f : V → K => f (v i)) ⁻¹' ({0}ᶜ : Set K))
    exact (isClosed_discrete ({0}ᶜ : Set K)).preimage (continuous_apply (v i))
  have hF_compact : ∀ s : Finset ι, IsCompact (F s) := fun s => (hF_closed s).isCompact
  have hF_ne : ∀ s : Finset ι, (F s).Nonempty := by
    intro s
    obtain ⟨f, hf⟩ := hfin s
    refine ⟨f, ⟨fun x y => f.map_add x y, fun c x => f.map_smul c x⟩, ?_⟩
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    exact hf
  have hF_dir : Directed (· ⊇ ·) F := by
    intro s₁ s₂
    refine ⟨s₁ ∪ s₂, ?_, ?_⟩
    · intro f ⟨hfL, hfI⟩
      refine ⟨hfL, ?_⟩
      simp only [Set.mem_iInter, Set.mem_setOf_eq] at hfI ⊢
      exact fun i hi => hfI i (Finset.mem_union_left s₂ hi)
    · intro f ⟨hfL, hfI⟩
      refine ⟨hfL, ?_⟩
      simp only [Set.mem_iInter, Set.mem_setOf_eq] at hfI ⊢
      exact fun i hi => hfI i (Finset.mem_union_right s₁ hi)
  obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    F hF_dir hF_ne hF_compact hF_closed
  have hf_empty : f ∈ F ∅ := Set.mem_iInter.mp hf ∅
  let g : V →ₗ[K] K :=
    { toFun := f
      map_add' := hf_empty.1.1
      map_smul' := hf_empty.1.2 }
  refine ⟨g, fun i => ?_⟩
  have hfi : f ∈ F {i} := Set.mem_iInter.mp hf {i}
  have := hfi.2
  simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Set.mem_setOf_eq] at this
  exact this

end Mo179168H2

theorem OMA.solution : OMA.R_mo_179168_R1.H2 :=
  Mo179168H2.solve_H2
