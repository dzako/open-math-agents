import OMAReductions.R_Erdos101_erdos_101_R5_H2_R1_H2_R1_H2_R3
import Mathlib

namespace Erdos101R5GreedyH1

open EuclideanGeometry Finset
open scoped Classical

private lemma greedy_extract :
    ∀ k : ℕ, ∀ (W : Finset ℝ²), W.card ≤ k →
      ∀ (f : Fin 3 → ℝ² → ℝ),
        (∀ i x, (W.filter (fun v => f i v = x)).card ≤ 4) →
        ∃ T ⊆ W, W.card ≤ 10 * T.card ∧ ∀ i, Set.InjOn (f i) (T : Set ℝ²) := by
  intro k
  induction k with
  | zero =>
    intro W hW f _
    have h0 : W = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hW)
    subst h0
    exact ⟨∅, Finset.Subset.refl _, by simp, fun _ => by simp⟩
  | succ k ih =>
    intro W hW f hf
    rcases W.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact ⟨∅, Finset.Subset.refl _, by simp, fun _ => by simp⟩
    · let S0 := W.filter (fun w => f 0 w = f 0 v)
      let S1 := W.filter (fun w => f 1 w = f 1 v)
      let S2 := W.filter (fun w => f 2 w = f 2 v)
      let bad := S0 ∪ S1 ∪ S2
      have hv0 : v ∈ S0 := Finset.mem_filter.mpr ⟨hv, rfl⟩
      have hv1 : v ∈ S1 := Finset.mem_filter.mpr ⟨hv, rfl⟩
      have hv2 : v ∈ S2 := Finset.mem_filter.mpr ⟨hv, rfl⟩
      have hv_bad : v ∈ bad := Finset.mem_union_left _ (Finset.mem_union_left _ hv0)
      have hbad_sub : bad ⊆ W :=
        Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          (Finset.filter_subset _ _)
      have hbad_card : bad.card ≤ 10 := by
        have h1 : (bad.erase v).card ≤ (S0.erase v).card + (S1.erase v).card + (S2.erase v).card := by
          have hsub : bad.erase v ⊆ (S0.erase v) ∪ (S1.erase v) ∪ (S2.erase v) := by
            intro w hw
            rw [Finset.mem_erase] at hw
            rcases hw with ⟨hwv, hw_bad⟩
            simp only [bad, Finset.mem_union] at hw_bad
            rcases hw_bad with (h0 | h1) | h2
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwv, h0⟩))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hwv, h1⟩))
            · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hwv, h2⟩)
          exact le_trans (Finset.card_le_card hsub)
            (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        have hS0 : (S0.erase v).card ≤ 3 := by
          have h4 : S0.card ≤ 4 := hf 0 (f 0 v)
          have hcard := Finset.card_erase_of_mem hv0
          omega
        have hS1 : (S1.erase v).card ≤ 3 := by
          have h4 : S1.card ≤ 4 := hf 1 (f 1 v)
          have hcard := Finset.card_erase_of_mem hv1
          omega
        have hS2 : (S2.erase v).card ≤ 3 := by
          have h4 : S2.card ≤ 4 := hf 2 (f 2 v)
          have hcard := Finset.card_erase_of_mem hv2
          omega
        have herase := Finset.card_erase_of_mem hv_bad
        have hpos : 1 ≤ bad.card := Finset.one_le_card.mpr ⟨v, hv_bad⟩
        omega
      let W' := W \ bad
      have hW'_lt : W'.card < W.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
        exact ⟨v, hv, fun h => (Finset.mem_sdiff.mp h).2 hv_bad⟩
      have hW'_le : W'.card ≤ k := by omega
      have hf' : ∀ i x, (W'.filter (fun w => f i w = x)).card ≤ 4 := fun i x =>
        le_trans (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)) (hf i x)
      obtain ⟨T', hT'_sub, hT'_card, hT'_inj⟩ := ih W' hW'_le f hf'
      have hv_not_T' : v ∉ T' := fun h => (Finset.mem_sdiff.mp (hT'_sub h)).2 hv_bad
      refine ⟨insert v T', Finset.insert_subset hv (Finset.Subset.trans hT'_sub Finset.sdiff_subset), ?_, ?_⟩
      · have hW_eq : W'.card + bad.card = W.card := Finset.card_sdiff_add_card_eq_card hbad_sub
        rw [Finset.card_insert_of_notMem hv_not_T']
        omega
      · intro i x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
        · rfl
        · exfalso
          have hy_sdiff := Finset.mem_sdiff.mp (hT'_sub hy')
          have hy_bad : y ∈ bad := by
            fin_cases i
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy_sdiff.1, hxy.symm⟩))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy_sdiff.1, hxy.symm⟩))
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy_sdiff.1, hxy.symm⟩)
          exact hy_sdiff.2 hy_bad
        · exfalso
          have hx_sdiff := Finset.mem_sdiff.mp (hT'_sub hx')
          have hx_bad : x ∈ bad := by
            fin_cases i
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx_sdiff.1, hxy⟩))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx_sdiff.1, hxy⟩))
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx_sdiff.1, hxy⟩)
          exact hx_sdiff.2 hx_bad
        · exact hT'_inj i hx' hy' hxy

private theorem solve_H1 : OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R1_H2_R3.H1 :=
  fun W f hf => greedy_extract W.card W (le_refl _) f hf

end Erdos101R5GreedyH1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R1_H2_R3.H1 :=
  Erdos101R5GreedyH1.solve_H1
