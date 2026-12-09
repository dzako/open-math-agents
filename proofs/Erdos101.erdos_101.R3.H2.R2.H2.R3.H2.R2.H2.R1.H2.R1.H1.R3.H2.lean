import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H1_R3
import Mathlib

open EuclideanGeometry
open scoped Classical

namespace St5Pack

lemma lines_eq {S : Set ℝ²} {L1 L2 : AffineSubspace ℝ ℝ²}
    (h1 : L1 ∈ linesWithPointsFor 4 S) (h2 : L2 ∈ linesWithPointsFor 4 S)
    {p q : ℝ²} (hpq : p ≠ q) (a1 : p ∈ L1) (b1 : q ∈ L1) (a2 : p ∈ L2) (b2 : q ∈ L2) :
    L1 = L2 := by
  obtain ⟨x1, _, y1, _, _, e1⟩ := h1.1
  obtain ⟨x2, _, y2, _, _, e2⟩ := h2.1
  subst e1
  subst e2
  rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne a1 b1 hpq,
    ← affineSpan_pair_eq_of_mem_of_mem_of_ne a2 b2 hpq]

lemma card_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have h4 := h.2
  have : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext p
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.coe_filter, Finset.mem_coe,
      Set.mem_setOf_eq, and_comm]
  rw [this, Set.ncard_coe_finset] at h4
  exact h4

end St5Pack

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H1_R3.H2 := by
  classical
  intro S A hA
  let F : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L => (S.filter (fun p => p ∈ L)).offDiag
  have hF : ∀ L ∈ A, (F L).card = 12 := fun L hL => by
    simp only [F, Finset.offDiag_card]
    rw [St5Pack.card_four (hA L hL)]
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint F := by
    intro L1 hL1 L2 hL2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro pq h1 h2
    obtain ⟨p1, q1, n1⟩ := Finset.mem_offDiag.mp h1
    obtain ⟨p2, q2, _⟩ := Finset.mem_offDiag.mp h2
    exact hne (St5Pack.lines_eq (hA L1 hL1) (hA L2 hL2) n1
      (Finset.mem_filter.mp p1).2 (Finset.mem_filter.mp q1).2
      (Finset.mem_filter.mp p2).2 (Finset.mem_filter.mp q2).2)
  have hsub : A.biUnion F ⊆ S.offDiag := by
    intro pq hpq
    obtain ⟨L, _, hm⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hm
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  have hbi : (A.biUnion F).card = 12 * A.card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hF, Finset.sum_const, smul_eq_mul, mul_comm]
  have := Finset.card_le_card hsub
  rw [hbi, Finset.offDiag_card] at this
  rw [Nat.mul_sub, mul_one]
  exact this
