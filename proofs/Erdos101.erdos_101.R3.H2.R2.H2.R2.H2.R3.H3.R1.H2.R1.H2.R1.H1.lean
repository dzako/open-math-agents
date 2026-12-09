import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H3_R1_H2_R1_H2_R1
-- Credit: @Oceanswave

/-!
Iterative low-degree peeling for four-point lines by strong induction on `U.card`:
if some point `p ∈ U` lies on fewer than `d` four-point lines of `U`, then erasing `p`
retains every four-point line of `U` avoiding `p` as a four-point line of `U.erase p`,
so `d * (U.erase p).card < (linesWithPointsFor 4 (U.erase p)).ncard` is preserved.
-/

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H3_R1_H2_R1_H2_R1.H1 := by
  classical
  intro U d hcard
  have hfin : ∀ W : Finset (EuclideanSpace ℝ (Fin 2)),
      (EuclideanGeometry.linesWithPointsFor 4 (W : Set (EuclideanSpace ℝ (Fin 2)))).Finite := by
    intro W
    refine ((W ×ˢ W).image
      (fun pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
        affineSpan ℝ ({pq.1, pq.2} : Set (EuclideanSpace ℝ (Fin 2))))).finite_toSet.subset ?_
    intro L hL
    dsimp only [EuclideanGeometry.linesWithPointsFor] at hL
    obtain ⟨⟨a, ha, b, hb, _, hLab⟩, _⟩ := hL
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_coe.mp ha, Finset.mem_coe.mp hb⟩, hLab⟩)
  have hdrop : ∀ (W : Finset (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2)),
      EuclideanGeometry.linesWithPointsFor 4 (W : Set (EuclideanSpace ℝ (Fin 2))) \
        {L ∈ EuclideanGeometry.linesWithPointsFor 4 (W : Set (EuclideanSpace ℝ (Fin 2))) |
          p ∈ L} ⊆
      EuclideanGeometry.linesWithPointsFor 4
        ((W.erase p : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro W p L hL
    obtain ⟨hLW, hnot⟩ := hL
    have hpL : p ∉ L := fun hp => hnot ⟨hLW, hp⟩
    dsimp only [EuclideanGeometry.linesWithPointsFor] at hLW ⊢
    obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, hncard⟩ := hLW
    have hap : a ≠ p := fun h => hpL (h ▸ left_mem_affineSpan_pair ℝ a b)
    have hbp : b ≠ p := fun h => hpL (h ▸ right_mem_affineSpan_pair ℝ a b)
    refine ⟨⟨a, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hap, Finset.mem_coe.mp ha⟩),
      b, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hbp, Finset.mem_coe.mp hb⟩), hab, rfl⟩, ?_⟩
    have hinter :
        (affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) ∩
          ((W.erase p : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) =
        (affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) ∩ (W : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext q
      simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.mem_erase]
      constructor
      · rintro ⟨hqL, ⟨_, hqW⟩⟩
        exact ⟨hqL, hqW⟩
      · rintro ⟨hqL, hqW⟩
        exact ⟨hqL, ⟨fun h => hpL (h ▸ hqL), hqW⟩⟩
    rw [hinter]
    exact hncard
  suffices ∀ n : ℕ, ∀ U : Finset (EuclideanSpace ℝ (Fin 2)),
      U.card = n →
      d * U.card <
        (EuclideanGeometry.linesWithPointsFor 4 (U : Set (EuclideanSpace ℝ (Fin 2)))).ncard →
      ∃ V ⊆ U, V.Nonempty ∧ ∀ p ∈ V,
        d ≤ ({L ∈ EuclideanGeometry.linesWithPointsFor 4
          (V : Set (EuclideanSpace ℝ (Fin 2))) | p ∈ L}).ncard by
    exact this U.card U rfl hcard
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hUn hlt
    by_cases hgood : ∀ p ∈ U,
        d ≤ ({L ∈ EuclideanGeometry.linesWithPointsFor 4
          (U : Set (EuclideanSpace ℝ (Fin 2))) | p ∈ L}).ncard
    · have hUne : U.Nonempty := by
        refine Finset.nonempty_iff_ne_empty.mpr (fun hU => ?_)
        have hempty :
            EuclideanGeometry.linesWithPointsFor 4 (U : Set (EuclideanSpace ℝ (Fin 2))) = ∅ := by
          ext L
          simp only [Set.mem_empty_iff_false, iff_false]
          intro hL
          dsimp only [EuclideanGeometry.linesWithPointsFor] at hL
          obtain ⟨⟨a, ha, _⟩, _⟩ := hL
          subst hU
          simp at ha
        rw [hempty, Set.ncard_empty] at hlt
        omega
      exact ⟨U, Finset.Subset.refl U, hUne, hgood⟩
    · have hbad : ∃ p ∈ U,
          ({L ∈ EuclideanGeometry.linesWithPointsFor 4
            (U : Set (EuclideanSpace ℝ (Fin 2))) | p ∈ L}).ncard < d := by
        by_contra hnone
        apply hgood
        intro p hp
        by_contra hlt'
        exact hnone ⟨p, hp, Nat.lt_of_not_ge hlt'⟩
      obtain ⟨p, hpU, hdeg⟩ := hbad
      let U' := U.erase p
      have hU'card : U'.card + 1 = U.card := by
        rw [Finset.card_erase_of_mem hpU]
        exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨p, hpU⟩)
      have hsdiff :
          (EuclideanGeometry.linesWithPointsFor 4 (U : Set (EuclideanSpace ℝ (Fin 2))) \
            {L ∈ EuclideanGeometry.linesWithPointsFor 4 (U : Set (EuclideanSpace ℝ (Fin 2))) |
              p ∈ L}).ncard =
          (EuclideanGeometry.linesWithPointsFor 4 (U : Set (EuclideanSpace ℝ (Fin 2)))).ncard -
            ({L ∈ EuclideanGeometry.linesWithPointsFor 4 (U : Set (EuclideanSpace ℝ (Fin 2))) |
              p ∈ L}).ncard :=
        Set.ncard_sdiff' (fun _ h => h.1) (hfin U)
      have hle :
          (EuclideanGeometry.linesWithPointsFor 4 (U : Set (EuclideanSpace ℝ (Fin 2))) \
            {L ∈ EuclideanGeometry.linesWithPointsFor 4 (U : Set (EuclideanSpace ℝ (Fin 2))) |
              p ∈ L}).ncard ≤
          (EuclideanGeometry.linesWithPointsFor 4 (U' : Set (EuclideanSpace ℝ (Fin 2)))).ncard :=
        Set.ncard_le_ncard (hdrop U p) (hfin U')
      have hlt' : d * U'.card <
          (EuclideanGeometry.linesWithPointsFor 4 (U' : Set (EuclideanSpace ℝ (Fin 2)))).ncard := by
        have hmul : d * U'.card + d = d * U.card := by
          rw [← hU'card, Nat.mul_add, mul_one]
        omega
      obtain ⟨V, hVU', hVne, hVgood⟩ := ih U'.card (by omega) U' rfl hlt'
      exact ⟨V, hVU'.trans (Finset.erase_subset p U), hVne, hVgood⟩
