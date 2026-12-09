import OMAReductions.R_Erdos101_erdos_101_R1_H1_R6_H2_R3
-- Credit: @Oceanswave

/-!
# Greedy packing of common neighbors on four-point anchor lines

Proves `Erdos101.erdos_101.R1.H1.R6.H2.R3.H1` by discarding anchor-secant collisions and
selecting a maximum-cardinality pairwise-disjoint block packing:

1. Let `A = as.toFinset` (`A.card ≤ as.length`). Every line joining two distinct anchors
   `a, b ∈ A` that hits `W` lies in `linesWithPointsFor 4 S`, hence contains at most `4` points
   of `W`. Removing all points of `W` on such anchor-anchor lines leaves `W₀ ⊆ W` with
   `W.card - W₀.card ≤ 4 * as.length ^ 2`, giving `S.card ≤ 2 * D * W₀.card`.
2. For each `w ∈ W₀` and `a ∈ A`, the companion set `C a w = ((S.filter (· ∈ line[ℝ, a, w])).erase a).erase w`
   has size `2`, avoids `A` and `w`, and is pairwise disjoint across `a ∈ A`. Thus the block
   `B w = insert w (A.biUnion (fun a => C a w))` has size at most `1 + 2 * as.length`.
3. Every point `p : ℝ²` lies in `B w` for at most `1 + 3 * as.length` points `w ∈ W₀` (at most
   one with `w = p` and at most `3` per anchor `a ∈ A` along `line[ℝ, a, p]`).
4. Taking `U ⊆ W₀` of maximum cardinality with pairwise-disjoint blocks `B u` (`u ∈ U`), every
   `w ∈ W₀` meets some `B u`, giving `W₀.card ≤ ((1 + 2 * m) * (1 + 3 * m)) * U.card`.
   Enumerating each 2-element companion set `C a w` yields the desired injective map `f`.
-/

open EuclideanGeometry
open OMA.R_Erdos101_erdos_101_R1 (four_points line_through)
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R3.H1 := by
  classical
  intro D hD S W as hS hasS hWS hDW hL4
  let A : Finset ℝ² := as.toFinset
  let m : ℕ := as.length
  have hAm : A.card ≤ m := List.toFinset_card_le as
  have hAS : ∀ a ∈ A, a ∈ S := fun a ha => hasS a (List.mem_toFinset.mp ha)
  have hL4A : ∀ a ∈ A, ∀ w ∈ W, a ≠ w ∧ line[ℝ, a, w] ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    fun a ha w hw => hL4 a (List.mem_toFinset.mp ha) w hw
  let Wbad : Finset ℝ² := W.filter (fun w => ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ w ∈ line[ℝ, a, b])
  let W₀ : Finset ℝ² := W \ Wbad
  have hWbad_le : Wbad.card ≤ 4 * m ^ 2 := by
    have hsub : Wbad ⊆ A.offDiag.biUnion (fun p => W.filter (fun w => w ∈ line[ℝ, p.1, p.2])) := by
      intro w hw
      obtain ⟨hwW, a, haA, b, hbA, hab, hwL⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨haA, hbA, hab⟩,
        Finset.mem_filter.mpr ⟨hwW, hwL⟩⟩
    have heach : ∀ p ∈ A.offDiag, (W.filter (fun w => w ∈ line[ℝ, p.1, p.2])).card ≤ 4 := by
      rintro ⟨a, b⟩ hp
      obtain ⟨haA, _, _⟩ := Finset.mem_offDiag.mp hp
      by_cases hne : (W.filter (fun w => w ∈ line[ℝ, a, b])).Nonempty
      · obtain ⟨w₀, hw₀⟩ := hne
        obtain ⟨hw₀W, hw₀L⟩ := Finset.mem_filter.mp hw₀
        obtain ⟨haw₀, hLw₀⟩ := hL4A a haA w₀ hw₀W
        have hline_eq : line[ℝ, a, w₀] = line[ℝ, a, b] :=
          affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ a b) hw₀L haw₀
        have h4 : (S.filter (fun q => q ∈ line[ℝ, a, b])).card = 4 := by
          rw [← hline_eq]
          exact four_points hLw₀
        have hsubS : W.filter (fun w => w ∈ line[ℝ, a, b]) ⊆ S.filter (fun q => q ∈ line[ℝ, a, b]) :=
          fun w hw => Finset.mem_filter.mpr ⟨hWS (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩
        exact (Finset.card_le_card hsubS).trans_eq h4
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le 4
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ∑ p ∈ A.offDiag, (W.filter (fun w => w ∈ line[ℝ, p.1, p.2])).card ≤
        A.offDiag.card * 4 := by
      calc ∑ p ∈ A.offDiag, (W.filter (fun w => w ∈ line[ℝ, p.1, p.2])).card
          ≤ ∑ _p ∈ A.offDiag, 4 := Finset.sum_le_sum heach
        _ = A.offDiag.card * 4 := by rw [Finset.sum_const, smul_eq_mul]
    have h3 : A.offDiag.card ≤ m ^ 2 := by
      rw [Finset.offDiag_card]
      have hsq : A.card * A.card ≤ m ^ 2 := by rw [sq]; exact Nat.mul_le_mul hAm hAm
      exact (Nat.sub_le _ _).trans hsq
    calc Wbad.card ≤ A.offDiag.card * 4 := h1.trans h2
      _ ≤ m ^ 2 * 4 := Nat.mul_le_mul_right 4 h3
      _ = 4 * m ^ 2 := by ring
  have hW₀W : W₀ ⊆ W := Finset.sdiff_subset
  have hS_le_W₀ : S.card ≤ 2 * D * W₀.card := by
    have hsum : W₀.card + Wbad.card = W.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hmul : 2 * S.card ≤ 2 * D * W₀.card + 8 * D * m ^ 2 := by
      calc 2 * S.card ≤ 2 * (D * W.card) := Nat.mul_le_mul_left 2 hDW
        _ = 2 * D * (W₀.card + Wbad.card) := by rw [hsum]; ring
        _ = 2 * D * W₀.card + 2 * D * Wbad.card := by ring
        _ ≤ 2 * D * W₀.card + 2 * D * (4 * m ^ 2) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left (2 * D) hWbad_le) _
        _ = 2 * D * W₀.card + 8 * D * m ^ 2 := by ring
    dsimp only [m] at hmul
    omega
  let C : ℝ² → ℝ² → Finset ℝ² := fun a w =>
    ((S.filter (fun p => p ∈ line[ℝ, a, w])).erase a).erase w
  have hC_card : ∀ a ∈ A, ∀ w ∈ W₀, (C a w).card = 2 := by
    intro a ha w hw
    have hwW : w ∈ W := hW₀W hw
    obtain ⟨haw, h4L⟩ := hL4A a ha w hwW
    have h4 : (S.filter (fun p => p ∈ line[ℝ, a, w])).card = 4 := four_points h4L
    have ha_in : a ∈ S.filter (fun p => p ∈ line[ℝ, a, w]) :=
      Finset.mem_filter.mpr ⟨hAS a ha, left_mem_affineSpan_pair ℝ a w⟩
    have hw_in : w ∈ (S.filter (fun p => p ∈ line[ℝ, a, w])).erase a :=
      Finset.mem_erase.mpr ⟨Ne.symm haw, Finset.mem_filter.mpr ⟨hWS hwW, right_mem_affineSpan_pair ℝ a w⟩⟩
    have hc1 := Finset.card_erase_of_mem ha_in
    have hc2 := Finset.card_erase_of_mem hw_in
    dsimp only [C]
    omega
  have hC_not_A : ∀ a ∈ A, ∀ w ∈ W₀, ∀ p ∈ C a w, p ∉ A := by
    intro a ha w hw p hp hpA
    have hp1 := Finset.mem_erase.mp hp
    have hp2 := Finset.mem_erase.mp hp1.2
    have hpa : p ≠ a := hp2.1
    have hpL : p ∈ line[ℝ, a, w] := (Finset.mem_filter.mp hp2.2).2
    have hwW : w ∈ W := hW₀W hw
    obtain ⟨_, h4L⟩ := hL4A a ha w hwW
    have hline_eq : line[ℝ, a, p] = line[ℝ, a, w] :=
      line_through h4L (left_mem_affineSpan_pair ℝ a w) hpL (Ne.symm hpa)
    have hw_bad : w ∈ Wbad :=
      Finset.mem_filter.mpr ⟨hwW, a, ha, p, hpA, Ne.symm hpa,
        hline_eq.symm ▸ right_mem_affineSpan_pair ℝ a w⟩
    exact (Finset.mem_sdiff.mp hw).2 hw_bad
  have hC_disj : ∀ w ∈ W₀, ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → Disjoint (C a₁ w) (C a₂ w) := by
    intro w hw a₁ ha₁ a₂ ha₂ hne
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have hpw : p ≠ w := (Finset.mem_erase.mp hp₁).1
    have hpL₁ : p ∈ line[ℝ, a₁, w] := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp₁).2).2).2
    have hpL₂ : p ∈ line[ℝ, a₂, w] := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp₂).2).2).2
    have hwW : w ∈ W := hW₀W hw
    obtain ⟨_, h4L₁⟩ := hL4A a₁ ha₁ w hwW
    obtain ⟨_, h4L₂⟩ := hL4A a₂ ha₂ w hwW
    have h1 : line[ℝ, p, w] = line[ℝ, a₁, w] :=
      line_through h4L₁ hpL₁ (right_mem_affineSpan_pair ℝ a₁ w) hpw
    have h2 : line[ℝ, p, w] = line[ℝ, a₂, w] :=
      line_through h4L₂ hpL₂ (right_mem_affineSpan_pair ℝ a₂ w) hpw
    have ha₂L₁ : a₂ ∈ line[ℝ, a₁, w] := by
      rw [← h1, h2]
      exact left_mem_affineSpan_pair ℝ a₂ w
    have h3 : line[ℝ, a₁, a₂] = line[ℝ, a₁, w] :=
      line_through h4L₁ (left_mem_affineSpan_pair ℝ a₁ w) ha₂L₁ hne
    have hw_bad : w ∈ Wbad :=
      Finset.mem_filter.mpr ⟨hwW, a₁, ha₁, a₂, ha₂, hne,
        h3.symm ▸ right_mem_affineSpan_pair ℝ a₁ w⟩
    exact (Finset.mem_sdiff.mp hw).2 hw_bad
  let B : ℝ² → Finset ℝ² := fun w => insert w (A.biUnion (fun a => C a w))
  have hB_card : ∀ w ∈ W₀, (B w).card ≤ 1 + 2 * m := by
    intro w hw
    have h1 : (B w).card ≤ 1 + (A.biUnion (fun a => C a w)).card := by
      have h := Finset.card_insert_le w (A.biUnion (fun a => C a w))
      dsimp only [B]
      omega
    have h2 : (A.biUnion (fun a => C a w)).card ≤ 2 * m := by
      calc (A.biUnion (fun a => C a w)).card
          ≤ ∑ a ∈ A, (C a w).card := Finset.card_biUnion_le
        _ = ∑ _a ∈ A, 2 := Finset.sum_congr rfl fun a ha => hC_card a ha w hw
        _ = A.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ m * 2 := Nat.mul_le_mul_right 2 hAm
        _ = 2 * m := by ring
    omega
  let Hit : ℝ² → Finset ℝ² := fun p => W₀.filter (fun w => p ∈ B w)
  have hHit_card : ∀ p : ℝ², (Hit p).card ≤ 1 + 3 * m := by
    intro p
    have hsub : Hit p ⊆ insert p (A.biUnion (fun a => W₀.filter (fun w => p ∈ C a w))) := by
      intro w hw
      obtain ⟨hw₀, hpB⟩ := Finset.mem_filter.mp hw
      rcases Finset.mem_insert.mp hpB with rfl | hpU
      · exact Finset.mem_insert_self _ _
      · obtain ⟨a, haA, hpC⟩ := Finset.mem_biUnion.mp hpU
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, haA, Finset.mem_filter.mpr ⟨hw₀, hpC⟩⟩)
    have heach : ∀ a ∈ A, (W₀.filter (fun w => p ∈ C a w)).card ≤ 3 := by
      intro a haA
      by_cases hne : (W₀.filter (fun w => p ∈ C a w)).Nonempty
      · obtain ⟨w₀, hw₀⟩ := hne
        obtain ⟨hw₀₀, hpC₀⟩ := Finset.mem_filter.mp hw₀
        have hp_ne_a : p ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hpC₀).2).1
        have hpL₀ : p ∈ line[ℝ, a, w₀] :=
          (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hpC₀).2).2).2
        obtain ⟨_, h4L₀⟩ := hL4A a haA w₀ (hW₀W hw₀₀)
        have hLap : line[ℝ, a, p] = line[ℝ, a, w₀] :=
          line_through h4L₀ (left_mem_affineSpan_pair ℝ a w₀) hpL₀ (Ne.symm hp_ne_a)
        have h4ap : (S.filter (fun q => q ∈ line[ℝ, a, p])).card = 4 := by
          rw [hLap]
          exact four_points h4L₀
        have hsubE : W₀.filter (fun w => p ∈ C a w) ⊆
            (S.filter (fun q => q ∈ line[ℝ, a, p])).erase a := by
          intro w hw
          obtain ⟨hw₀', hpC⟩ := Finset.mem_filter.mp hw
          have hwW : w ∈ W := hW₀W hw₀'
          obtain ⟨haw, h4Lw⟩ := hL4A a haA w hwW
          have hpLw : p ∈ line[ℝ, a, w] :=
            (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hpC).2).2).2
          have hLaw : line[ℝ, a, p] = line[ℝ, a, w] :=
            line_through h4Lw (left_mem_affineSpan_pair ℝ a w) hpLw (Ne.symm hp_ne_a)
          exact Finset.mem_erase.mpr ⟨Ne.symm haw,
            Finset.mem_filter.mpr ⟨hWS hwW, hLaw.symm ▸ right_mem_affineSpan_pair ℝ a w⟩⟩
        have ha_in : a ∈ S.filter (fun q => q ∈ line[ℝ, a, p]) :=
          Finset.mem_filter.mpr ⟨hAS a haA, left_mem_affineSpan_pair ℝ a p⟩
        have her := Finset.card_erase_of_mem ha_in
        have hle := Finset.card_le_card hsubE
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le 3
    have h1 : (Hit p).card ≤ 1 + (A.biUnion (fun a => W₀.filter (fun w => p ∈ C a w))).card := by
      have ha := Finset.card_le_card hsub
      have hb := Finset.card_insert_le p (A.biUnion (fun a => W₀.filter (fun w => p ∈ C a w)))
      omega
    have h2 : (A.biUnion (fun a => W₀.filter (fun w => p ∈ C a w))).card ≤ 3 * m := by
      calc (A.biUnion (fun a => W₀.filter (fun w => p ∈ C a w))).card
          ≤ ∑ a ∈ A, (W₀.filter (fun w => p ∈ C a w)).card := Finset.card_biUnion_le
        _ ≤ ∑ _a ∈ A, 3 := Finset.sum_le_sum heach
        _ = A.card * 3 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ m * 3 := Nat.mul_le_mul_right 3 hAm
        _ = 3 * m := by ring
    omega
  let Packs : Finset (Finset ℝ²) :=
    W₀.powerset.filter (fun U => (U : Set ℝ²).PairwiseDisjoint B)
  have hPacks_ne : Packs.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    simp
  obtain ⟨U, hU_mem, hU_max⟩ := Finset.exists_max_image Packs Finset.card hPacks_ne
  obtain ⟨hU_pow, hU_disj⟩ := Finset.mem_filter.mp hU_mem
  have hU_W₀ : U ⊆ W₀ := Finset.mem_powerset.mp hU_pow
  have hU_W : U ⊆ W := hU_W₀.trans hW₀W
  have hW₀_cov : W₀ ⊆ U.biUnion (fun u => (B u).biUnion Hit) := by
    intro w hw
    have hex : ∃ u ∈ U, ¬ Disjoint (B w) (B u) := by
      by_cases hwU : w ∈ U
      · refine ⟨w, hwU, ?_⟩
        intro hd
        exact Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
      · by_contra hdisj_all
        have hpd : ((insert w U : Finset ℝ²) : Set ℝ²).PairwiseDisjoint B := by
          intro x hx y hy hxy
          rw [Finset.mem_coe, Finset.mem_insert] at hx hy
          rcases hx with rfl | hxU <;> rcases hy with rfl | hyU
          · exact False.elim (hxy rfl)
          · by_contra hnd
            exact hdisj_all ⟨y, hyU, hnd⟩
          · by_contra hnd
            exact hdisj_all ⟨x, hxU, fun hd => hnd hd.symm⟩
          · exact hU_disj hxU hyU hxy
        have hins_mem : insert w U ∈ Packs :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hw hU_W₀), hpd⟩
        have hle := hU_max (insert w U) hins_mem
        rw [Finset.card_insert_of_notMem hwU] at hle
        omega
    obtain ⟨u, huU, hnd⟩ := hex
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨p, hpBw, hpBu⟩ := hnd
    exact Finset.mem_biUnion.mpr ⟨u, huU, Finset.mem_biUnion.mpr ⟨p, hpBu,
      Finset.mem_filter.mpr ⟨hw, hpBw⟩⟩⟩
  have hW₀_le_U : W₀.card ≤ ((1 + 2 * m) * (1 + 3 * m)) * U.card := by
    calc W₀.card ≤ (U.biUnion (fun u => (B u).biUnion Hit)).card := Finset.card_le_card hW₀_cov
      _ ≤ ∑ u ∈ U, ((B u).biUnion Hit).card := Finset.card_biUnion_le
      _ ≤ ∑ u ∈ U, ∑ p ∈ B u, (Hit p).card :=
          Finset.sum_le_sum fun u _ => Finset.card_biUnion_le
      _ ≤ ∑ u ∈ U, ∑ _p ∈ B u, (1 + 3 * m) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun p _ => hHit_card p
      _ = ∑ u ∈ U, (B u).card * (1 + 3 * m) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ _u ∈ U, ((1 + 2 * m) * (1 + 3 * m)) :=
          Finset.sum_le_sum fun u hu => Nat.mul_le_mul_right _ (hB_card u (hU_W₀ hu))
      _ = U.card * ((1 + 2 * m) * (1 + 3 * m)) := by rw [Finset.sum_const, smul_eq_mul]
      _ = ((1 + 2 * m) * (1 + 3 * m)) * U.card := by ring
  have hcard_final : S.card ≤ D * (2 * ((1 + 2 * m) * (1 + 3 * m))) * U.card := by
    calc S.card ≤ 2 * D * W₀.card := hS_le_W₀
      _ ≤ 2 * D * (((1 + 2 * m) * (1 + 3 * m)) * U.card) :=
          Nat.mul_le_mul_left (2 * D) hW₀_le_U
      _ = D * (2 * ((1 + 2 * m) * (1 + 3 * m))) * U.card := by ring
  have hex_pair : ∀ a w, a ∈ A ∧ w ∈ U → ∃ g : Fin 2 → ℝ²,
      (∀ i : Fin 2, g i ∈ C a w) ∧ g 0 ≠ g 1 := by
    rintro a w ⟨ha, hw⟩
    obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp (hC_card a ha w (hU_W₀ hw))
    refine ⟨fun i => if i = 0 then x else y, fun i => ?_, ?_⟩
    · fin_cases i <;> simp [heq]
    · simpa using hxy
  let f : ℝ² → ℝ² → Fin 2 → ℝ² := fun a w i =>
    if h : a ∈ A ∧ w ∈ U then (Classical.choose (hex_pair a w h)) i else 0
  have hf_mem : ∀ a ∈ A, ∀ w ∈ U, ∀ i : Fin 2, f a w i ∈ C a w := by
    intro a ha w hw i
    have h : a ∈ A ∧ w ∈ U := ⟨ha, hw⟩
    dsimp only [f]
    rw [dif_pos h]
    exact (Classical.choose_spec (hex_pair a w h)).1 i
  have hf_ne : ∀ a ∈ A, ∀ w ∈ U, f a w 0 ≠ f a w 1 := by
    intro a ha w hw
    have h : a ∈ A ∧ w ∈ U := ⟨ha, hw⟩
    dsimp only [f]
    rw [dif_pos h, dif_pos h]
    exact (Classical.choose_spec (hex_pair a w h)).2
  refine ⟨U, hU_W, hcard_final, f, ?_, ?_⟩
  · intro a ha w hw i
    have haA : a ∈ A := List.mem_toFinset.mpr ha
    have hfC : f a w i ∈ C a w := hf_mem a haA w hw i
    have hf_ne_w : f a w i ≠ w := (Finset.mem_erase.mp hfC).1
    have hf_f := Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hfC).2).2
    have hf_not_U : f a w i ∉ U := by
      intro hmemU
      by_cases heqw : f a w i = w
      · exact hf_ne_w heqw
      · have hdisj := hU_disj (Finset.mem_coe.mpr hmemU) (Finset.mem_coe.mpr hw) heqw
        have hin1 : f a w i ∈ B (f a w i) := Finset.mem_insert_self _ _
        have hin2 : f a w i ∈ B w :=
          Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, haA, hfC⟩)
        exact Finset.disjoint_left.mp hdisj hin1 hin2
    have hf_not_as : f a w i ∉ as := fun h => hC_not_A a haA w (hU_W₀ hw) (f a w i) hfC
      (List.mem_toFinset.mpr h)
    exact ⟨hf_f.1, hf_not_U, hf_not_as, hf_f.2⟩
  · rintro ⟨a₁, w₁, i₁⟩ h₁ ⟨a₂, w₂, i₂⟩ h₂ heq
    dsimp only at heq
    have ha₁ : a₁ ∈ A := Finset.mem_coe.mp h₁.1
    have hw₁ : w₁ ∈ U := Finset.mem_coe.mp h₁.2.1
    have ha₂ : a₂ ∈ A := Finset.mem_coe.mp h₂.1
    have hw₂ : w₂ ∈ U := Finset.mem_coe.mp h₂.2.1
    have hc₁ : f a₁ w₁ i₁ ∈ C a₁ w₁ := hf_mem a₁ ha₁ w₁ hw₁ i₁
    have hc₂ : f a₂ w₂ i₂ ∈ C a₂ w₂ := hf_mem a₂ ha₂ w₂ hw₂ i₂
    have hw_eq : w₁ = w₂ := by
      by_contra hne
      have hdisj := hU_disj (Finset.mem_coe.mpr hw₁) (Finset.mem_coe.mpr hw₂) hne
      have hin1 : f a₁ w₁ i₁ ∈ B w₁ :=
        Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a₁, ha₁, hc₁⟩)
      have hin2 : f a₁ w₁ i₁ ∈ B w₂ := by
        rw [heq]
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a₂, ha₂, hc₂⟩)
      exact Finset.disjoint_left.mp hdisj hin1 hin2
    subst hw_eq
    have ha_eq : a₁ = a₂ := by
      by_contra hne
      have hdisj := hC_disj w₁ (hU_W₀ hw₁) a₁ ha₁ a₂ ha₂ hne
      exact Finset.disjoint_left.mp hdisj hc₁ (heq ▸ hc₂)
    subst ha_eq
    have hi_eq : i₁ = i₂ := by
      have hne01 := hf_ne a₁ ha₁ w₁ hw₁
      fin_cases i₁ <;> fin_cases i₂
      · rfl
      · exact False.elim (hne01 heq)
      · exact False.elim (hne01 heq.symm)
      · rfl
    rw [hi_eq]
