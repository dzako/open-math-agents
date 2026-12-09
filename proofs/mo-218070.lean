import OMAStatements.S_mo_218070
import Mathlib

/-!
Part 1: distinct partitions have distinct maps, so i ↦ p i is injective into
Fin (s*k) → Fin k, a type with k^(s*k) elements.
Part 2: double counting. The (ell+1)-subsets of the blocks (i, a) are pairwise distinct
families: a set of size ell+1 inside two blocks of different partitions contradicts the
intersection bound, and two different blocks of one partition are disjoint. So the union has
m * k * C(s, ell+1) elements, all among the C(s*k, ell+1) subsets of size ell+1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_218070.main := by
  intro s k m ell _ _ p hdist hblk hint
  constructor
  · have hinj : Function.Injective p := by
      intro i j h
      by_contra hne
      exact hdist i j hne (by rw [h])
    have := Fintype.card_le_of_injective p hinj
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at this
    exact this
  · let blk : Fin m → Fin k → Finset (Fin (s * k)) :=
      fun i a => Finset.univ.filter (fun x => p i x = a)
    have hdisj : ((Finset.univ : Finset (Fin m × Fin k)) : Set (Fin m × Fin k)).PairwiseDisjoint
        (fun ia => Finset.powersetCard (ell + 1) (blk ia.1 ia.2)) := by
      intro ia _ jb _ hne
      change Disjoint (Finset.powersetCard (ell + 1) (blk ia.1 ia.2))
        (Finset.powersetCard (ell + 1) (blk jb.1 jb.2))
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rw [Finset.mem_powersetCard] at hS1 hS2
      obtain ⟨hsub1, hc1⟩ := hS1
      obtain ⟨hsub2, hc2⟩ := hS2
      by_cases hij : ia.1 = jb.1
      · have hab : ia.2 ≠ jb.2 := fun h => hne (Prod.ext hij h)
        obtain ⟨x, hx⟩ : S.Nonempty := by
          rw [← Finset.card_pos, hc1]
          omega
        have h1 := hsub1 hx
        have h2 := hsub2 hx
        simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rw [hij] at h1
        exact hab (h1.symm.trans h2)
      · have hsub : S ⊆ Finset.univ.filter (fun x => p ia.1 x = ia.2 ∧ p jb.1 x = jb.2) := by
          intro x hx
          have h1 := hsub1 hx
          have h2 := hsub2 hx
          simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 ⊢
          exact ⟨h1, h2⟩
        have h3 := Finset.card_le_card hsub
        have h4 := hint ia.1 jb.1 hij ia.2 jb.2
        omega
    have hsubU : (Finset.univ : Finset (Fin m × Fin k)).biUnion
        (fun ia => Finset.powersetCard (ell + 1) (blk ia.1 ia.2)) ⊆
        Finset.powersetCard (ell + 1) (Finset.univ : Finset (Fin (s * k))) := by
      intro S hS
      rw [Finset.mem_biUnion] at hS
      obtain ⟨ia, -, hS⟩ := hS
      rw [Finset.mem_powersetCard] at hS ⊢
      exact ⟨Finset.subset_univ _, hS.2⟩
    have hc : ∀ ia : Fin m × Fin k,
        (Finset.powersetCard (ell + 1) (blk ia.1 ia.2)).card = s.choose (ell + 1) := by
      intro ia
      rw [Finset.card_powersetCard]
      simp only [blk]
      rw [hblk]
    have hsum : ∑ ia ∈ (Finset.univ : Finset (Fin m × Fin k)),
        (Finset.powersetCard (ell + 1) (blk ia.1 ia.2)).card = m * k * s.choose (ell + 1) := by
      simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        smul_eq_mul]
    have hcard := Finset.card_le_card hsubU
    rw [Finset.card_biUnion hdisj, hsum, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin] at hcard
    exact hcard
