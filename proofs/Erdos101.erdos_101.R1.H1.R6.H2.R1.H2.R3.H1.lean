import OMAReductions.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R3

/-!
Proof of `Erdos101.erdos_101.R1.H1.R6.H2.R1.H2.R3.H1`:
a maximal independent set in the max-degree-12 anchor-direction conflict graph
covers `W` by closed neighborhoods of size at most 13.
-/

open EuclideanGeometry

private lemma collinear_subset_line {a u : ℝ²} {A : Set ℝ²}
    (hA : A ⊆ (line[ℝ, a, u] : Set ℝ²)) : Collinear ℝ A := by
  have hline : Collinear ℝ (line[ℝ, a, u] : Set ℝ²) := by
    rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ a u)]
    refine ⟨u -ᵥ a, fun p hp => ?_⟩
    have hv : p -ᵥ a ∈ (line[ℝ, a, u]).direction :=
      AffineSubspace.vsub_mem_direction hp (left_mem_affineSpan_pair ℝ a u)
    rw [direction_affineSpan, vectorSpan_pair_rev, Submodule.mem_span_singleton] at hv
    obtain ⟨r, hr⟩ := hv
    exact ⟨r, by rw [hr, vsub_vadd]⟩
  exact hline.subset hA

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R3.H1 := by
  classical
  intro S B W hS hBS hB hWS hdisj
  let Good (U : Finset ℝ²) : Prop :=
    ∀ a ∈ B, Set.InjOn (fun w : ℝ² => line[ℝ, a, w]) (U : Set ℝ²)
  let C : Finset (Finset ℝ²) := W.powerset.filter Good
  have h0 : (∅ : Finset ℝ²) ∈ C := by
    simp only [C, Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset, true_and]
    intro a _
    simp
  obtain ⟨U, hUC, hUmax⟩ := Finset.exists_max_image C Finset.card ⟨∅, h0⟩
  have hUW : U ⊆ W := Finset.mem_powerset.mp (Finset.mem_filter.mp hUC).1
  have hUgood : Good U := (Finset.mem_filter.mp hUC).2
  let sameDir (a u : ℝ²) : Finset ℝ² :=
    (W.erase u).filter (fun w => line[ℝ, a, w] = line[ℝ, a, u])
  have hdir_le : ∀ a ∈ B, ∀ u ∈ W, (sameDir a u).card ≤ 2 := by
    intro a ha u hu
    by_contra hgt
    have hge3 : 3 ≤ (sameDir a u).card := by omega
    let T : Finset ℝ² := insert a (insert u (sameDir a u))
    have hu_not : u ∉ sameDir a u := by
      intro hmem
      exact (Finset.mem_erase.mp (Finset.mem_filter.mp hmem).1).1 rfl
    have ha_not : a ∉ insert u (sameDir a u) := by
      intro hmem
      have haW : a ∈ W := by
        rcases Finset.mem_insert.mp hmem with rfl | hmem'
        · exact hu
        · exact (Finset.mem_erase.mp (Finset.mem_filter.mp hmem').1).2
      exact Finset.disjoint_left.mp hdisj ha haW
    have hTcard : T.card = (sameDir a u).card + 2 := by
      rw [Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hu_not]
    have h5le : 5 ≤ T.card := by omega
    obtain ⟨A, hAT, hAcard⟩ := Finset.exists_subset_card_eq h5le
    have hTsubS : (T : Set ℝ²) ⊆ (S : Set ℝ²) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact hBS ha
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact hWS hu
        · exact hWS (Finset.mem_erase.mp (Finset.mem_filter.mp hx2).1).2
    have hTline : (T : Set ℝ²) ⊆ (line[ℝ, a, u] : Set ℝ²) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with hxa | hx1
      · rw [hxa]
        exact left_mem_affineSpan_pair ℝ a u
      · rcases Finset.mem_insert.mp hx1 with hxu | hx2
        · rw [hxu]
          exact right_mem_affineSpan_pair ℝ a u
        · have heq : line[ℝ, a, x] = line[ℝ, a, u] := (Finset.mem_filter.mp hx2).2
          rw [← heq]
          exact right_mem_affineSpan_pair ℝ a x
    have hAsubS : (A : Set ℝ²) ⊆ (S : Set ℝ²) := (Finset.coe_subset.mpr hAT).trans hTsubS
    have hAcol : Collinear ℝ (A : Set ℝ²) :=
      collinear_subset_line ((Finset.coe_subset.mpr hAT).trans hTline)
    have hAncard : (A : Set ℝ²).ncard = 5 := by
      rw [Set.ncard_coe_finset, hAcard]
    exact hS (A : Set ℝ²) hAsubS A.finite_toSet hAncard hAcol
  let nbhd (u : ℝ²) : Finset ℝ² := insert u (B.biUnion (fun a => sameDir a u))
  have hnbhd_le : ∀ u ∈ W, (nbhd u).card ≤ 13 := by
    intro u hu
    calc
      (nbhd u).card ≤ (B.biUnion (fun a => sameDir a u)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (∑ a ∈ B, (sameDir a u).card) + 1 :=
        Nat.add_le_add_right Finset.card_biUnion_le 1
      _ ≤ (∑ _a ∈ B, 2) + 1 :=
        Nat.add_le_add_right (Finset.sum_le_sum (fun a ha => hdir_le a ha u hu)) 1
      _ = 13 := by rw [Finset.sum_const, smul_eq_mul, hB]
  have hcover : W ⊆ U.biUnion nbhd := by
    intro w hw
    by_cases hwU : w ∈ U
    · exact Finset.mem_biUnion.mpr ⟨w, hwU, Finset.mem_insert_self w _⟩
    · have hnotC : insert w U ∉ C := by
        intro hmem
        have hle := hUmax (insert w U) hmem
        rw [Finset.card_insert_of_notMem hwU] at hle
        omega
      have hnotGood : ¬ Good (insert w U) := by
        intro hgood
        apply hnotC
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hw hUW), hgood⟩
      simp only [Good, Set.InjOn, Finset.mem_coe, Finset.mem_insert] at hnotGood
      push Not at hnotGood
      obtain ⟨a, haB, x, hx, y, hy, hline, hxy⟩ := hnotGood
      rcases hx with rfl | hxU
      · rcases hy with rfl | hyU
        · exact (hxy rfl).elim
        · refine Finset.mem_biUnion.mpr ⟨y, hyU, Finset.mem_insert_of_mem ?_⟩
          exact Finset.mem_biUnion.mpr ⟨a, haB,
            Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxy, hw⟩, hline⟩⟩
      · rcases hy with rfl | hyU
        · refine Finset.mem_biUnion.mpr ⟨x, hxU, Finset.mem_insert_of_mem ?_⟩
          exact Finset.mem_biUnion.mpr ⟨a, haB,
            Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨Ne.symm hxy, hw⟩, hline.symm⟩⟩
        · exact (hxy (hUgood a haB hxU hyU hline)).elim
  refine ⟨U, hUW, ?_, hUgood⟩
  calc
    W.card ≤ (U.biUnion nbhd).card := Finset.card_le_card hcover
    _ ≤ ∑ u ∈ U, (nbhd u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ U, 13 := Finset.sum_le_sum (fun u hu => hnbhd_le u (hUW hu))
    _ = 13 * U.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
