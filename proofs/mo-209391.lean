import OMAStatements.S_mo_209391
import Mathlib

open Topology

theorem OMA.solution : type_of% @OMA.S_mo_209391.main := by
  constructor
  · rintro X _ _ ⟨f, hemb, hdense, hns⟩ hT2
    have hcomp : IsCompact (Set.range f) := isCompact_range hemb.continuous
    have hclosed : IsClosed (Set.range f) := hcomp.isClosed
    have h1 : closure (Set.range f) = Set.univ := hdense.closure_range
    rw [hclosed.closure_eq] at h1
    exact hns (Set.range_eq_univ.mp h1)
  · haveI : Infinite (CofiniteTopology ℕ) :=
      Infinite.of_injective CofiniteTopology.of CofiniteTopology.of.injective
    have hinj : Function.Injective
        (fun x : CofiniteTopology ℕ => CofiniteTopology.of (CofiniteTopology.of.symm x + 1)) := by
      intro a b hab
      have h1 := CofiniteTopology.of.injective hab
      have h2 : CofiniteTopology.of.symm a = CofiniteTopology.of.symm b := by omega
      exact CofiniteTopology.of.symm.injective h2
    refine ⟨fun x => CofiniteTopology.of (CofiniteTopology.of.symm x + 1), ?_, ?_, ?_⟩
    · apply IsOpenEmbedding.isEmbedding
      apply IsOpenEmbedding.of_continuous_injective_isOpenMap
      · rw [continuous_def]
        intro t ht
        rw [CofiniteTopology.isOpen_iff'] at ht ⊢
        rcases ht with ht | ht
        · left
          rw [ht]
          rfl
        · right
          rw [← Set.preimage_compl]
          exact ht.preimage hinj.injOn
      · exact hinj
      · intro s hs
        rw [CofiniteTopology.isOpen_iff'] at hs ⊢
        rcases hs with hs | hs
        · left
          rw [hs]
          exact Set.image_empty _
        · right
          apply Set.Finite.subset ((hs.image
            (fun x : CofiniteTopology ℕ => CofiniteTopology.of (CofiniteTopology.of.symm x + 1))).union
            (Set.finite_singleton (CofiniteTopology.of 0)))
          intro z hz
          by_cases hz0 : CofiniteTopology.of.symm z = 0
          · right
            rw [Set.mem_singleton_iff]
            rw [← hz0]
            simp
          · left
            refine ⟨CofiniteTopology.of (CofiniteTopology.of.symm z - 1), ?_, ?_⟩
            · intro hmem
              apply hz
              refine ⟨_, hmem, ?_⟩
              simp only [Equiv.symm_apply_apply]
              rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hz0)]
              simp
            · simp only [Equiv.symm_apply_apply]
              rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hz0)]
              simp
    · rw [DenseRange, dense_iff_closure_eq]
      have hcl : IsClosed (closure (Set.range
          (fun x : CofiniteTopology ℕ => CofiniteTopology.of (CofiniteTopology.of.symm x + 1)))) :=
        isClosed_closure
      rw [CofiniteTopology.isClosed_iff] at hcl
      rcases hcl with hcl | hcl
      · exact hcl
      · exfalso
        exact (Set.infinite_range_of_injective hinj) (hcl.subset subset_closure)
    · intro hsurj
      obtain ⟨a, ha⟩ := hsurj (CofiniteTopology.of 0)
      have h1 := CofiniteTopology.of.injective ha
      omega
