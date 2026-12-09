import OMAStatements.S_arxiv_2106_00618
import Mathlib

namespace OMA.P_arxiv_2106_00618

open OMA.S_arxiv_2106_00618

theorem isInducing_g (S : Set FreeUltrafilter) :
    Topology.IsInducing (fun v : S => v.val.val) :=
  Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal

theorem sep_of_discrete (S : Set FreeUltrafilter) [DiscreteTopology S] (u : S) :
    ∃ s : Set ℕ, s ∈ u.val.val ∧ ∀ v : S, s ∈ v.val.val → v = u := by
  have ho : IsOpen ({u} : Set S) := isOpen_discrete _
  obtain ⟨t, ht, hpre⟩ := (isInducing_g S).isOpen_iff.mp ho
  have hut : u.val.val ∈ t := by
    have : u ∈ (fun v : S => v.val.val) ⁻¹' t := by rw [hpre]; rfl
    exact this
  obtain ⟨b, hb, hub, hbt⟩ := (ultrafilterBasis_is_basis (α := ℕ)).isOpen_iff.mp ht _ hut
  obtain ⟨s, rfl⟩ := hb
  refine ⟨s, hub, fun v hv => ?_⟩
  have : v ∈ (fun v : S => v.val.val) ⁻¹' t := hbt hv
  rw [hpre] at this
  exact this

theorem main_proof : ∀ (S : Set FreeUltrafilter) (hS : S.Countable),
    (∃ A : S → Set ℕ, (∀ u : S, A u ∈ u.val.val) ∧
      Pairwise (fun u v => Disjoint (A u) (A v))) ↔
    DiscreteTopology S := by
  intro S hS
  constructor
  · rintro ⟨A, hA, hdisj⟩
    rw [discreteTopology_iff_isOpen_singleton]
    intro u
    rw [(isInducing_g S).isOpen_iff]
    refine ⟨{w : Ultrafilter ℕ | A u ∈ w}, ultrafilter_isOpen_basic _, ?_⟩
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hv
      by_contra hne
      have hd : Disjoint (A v) (A u) := hdisj hne
      have h1 : A v ∩ A u ∈ v.val.val := Filter.inter_mem (hA v) hv
      rw [hd.inter_eq] at h1
      exact v.val.val.empty_notMem h1
    · rintro rfl
      exact hA v
  · intro hD
    choose s hs hsep using sep_of_discrete S
    have : Countable S := hS.to_subtype
    obtain ⟨f, hf⟩ := Countable.exists_injective_nat S
    let A : S → Set ℕ := fun u => s u ∩ ⋂ v ∈ {v : S | f v < f u}, (s v)ᶜ
    refine ⟨A, fun u => ?_, fun u v huv => ?_⟩
    · have hfin : {v : S | f v < f u}.Finite :=
        Set.Finite.preimage hf.injOn (Set.finite_Iio (f u))
      refine Filter.inter_mem (hs u) ((Filter.biInter_mem hfin).mpr ?_)
      intro v hv
      have hne : v ≠ u := by
        intro h
        rw [h] at hv
        exact lt_irrefl (f u) hv
      refine (Ultrafilter.compl_mem_iff_notMem (f := u.val.val)).mpr ?_
      intro hmem
      exact hne (hsep v u hmem).symm
    · show Disjoint (A u) (A v)
      have hfne : f u ≠ f v := fun h => huv (hf h)
      rcases lt_or_gt_of_ne hfne with h | h
      · rw [Set.disjoint_iff]
        rintro x ⟨⟨hxu, _⟩, ⟨_, hxv⟩⟩
        have := Set.mem_iInter₂.mp hxv u h
        exact this hxu
      · rw [Set.disjoint_iff]
        rintro x ⟨⟨_, hxu⟩, ⟨hxv, _⟩⟩
        have := Set.mem_iInter₂.mp hxu v h
        exact this hxv

theorem solution_main : type_of% @OMA.S_arxiv_2106_00618.main := main_proof

end OMA.P_arxiv_2106_00618

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_00618.main :=
  OMA.P_arxiv_2106_00618.solution_main
