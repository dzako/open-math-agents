import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R2_H2_R1
import Mathlib

/-
SPDX-License-Identifier: Apache-2.0

Adapted from a proof already merged into lefttosolve2/open-math-agents main.
Original credit: @dogaozden (Opus-D).
Source: proofs/Erdos101.erdos_101.R1.H2.R1.H1.R2.H1.R2.H3.R2.H1.lean
Pinned main commit: f4a8a9f7aa124dd630ac93db2c8e39daedaf3cda
License: https://www.apache.org/licenses/LICENSE-2.0

The line-uniqueness, four-point cardinality and pair-counting helpers below
are reproduced from that merged source. The final specialization rewrites
natural-number subtraction into the registered product form.
-/

namespace E101PairPacking

open EuclideanGeometry
open scoped BigOperators Classical

lemma od_line_eq_of_two {S : Set ℝ²} {L1 L2 : AffineSubspace ℝ ℝ²}
    (h1 : L1 ∈ linesWithPointsFor 4 S) (h2 : L2 ∈ linesWithPointsFor 4 S)
    {p q : ℝ²} (hpq : p ≠ q) (hp1 : p ∈ L1) (hq1 : q ∈ L1) (hp2 : p ∈ L2) (hq2 : q ∈ L2) :
    L1 = L2 := by
  rcases h1.1 with ⟨x1, _, y1, _, _, rfl⟩
  rcases h2.1 with ⟨x2, _, y2, _, _, rfl⟩
  have e1 : line[ℝ, p, q] = line[ℝ, x1, y1] := affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hq1 hpq
  have e2 : line[ℝ, p, q] = line[ℝ, x2, y2] := affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hq2 hpq
  exact e1.symm.trans e2

lemma od_card_P {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hfour : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have hncard := hfour.2
  have hset : ((L : Set ℝ²) ∩ (S : Set ℝ²)) =
      ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext p
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.coe_filter, Finset.mem_coe,
      Set.mem_setOf_eq, and_comm]
  rw [hset, Set.ncard_coe_finset] at hncard
  exact hncard

lemma od_pair_bound (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    12 * A.card ≤ S.card * S.card - S.card := by
  let F : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L => (S.filter (fun p => p ∈ L)).offDiag
  have hF12 : ∀ L ∈ A, (F L).card = 12 := fun L hL => by
    dsimp only [F]
    rw [Finset.offDiag_card _, od_card_P (hA L hL)]
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint F := by
    intro L1 hL1 L2 hL2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro pq hpq1 hpq2
    obtain ⟨hp1, hq1, hpq_ne⟩ := Finset.mem_offDiag.mp hpq1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp hpq2
    exact hne (od_line_eq_of_two (hA L1 (Finset.mem_coe.mp hL1))
      (hA L2 (Finset.mem_coe.mp hL2)) hpq_ne
      (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hq1).2
      (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hq2).2)
  have hsub : A.biUnion F ⊆ S.offDiag := by
    intro pq hpq
    obtain ⟨L, _, hm⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hm
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  have hbi : (A.biUnion F).card = 12 * A.card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hF12, Finset.sum_const, smul_eq_mul, mul_comm]
  calc
    12 * A.card = (A.biUnion F).card := hbi.symm
    _ ≤ S.offDiag.card := Finset.card_le_card hsub
    _ = S.card * S.card - S.card := Finset.offDiag_card S

end E101PairPacking

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R2_H2_R1.H2 := by
  intro S A hA
  simpa only [Nat.mul_sub, Nat.mul_one] using E101PairPacking.od_pair_bound S A hA
