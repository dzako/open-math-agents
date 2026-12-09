import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H1_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H1_R3.H2 := by
  intro N A hN hA
  refine ⟨fun t ht => ?_, ?_⟩
  · interval_cases t <;> omega
  · have hM : 4 * (N / 4) ≤ N := by omega
    have hMpos : 0 < N / 4 := by omega
    have h1 : A ⊆ (A.filter (· < 4 * (N / 4))) ∪ Finset.Ico (4 * (N / 4)) N := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
      by_cases h : x < 4 * (N / 4)
      · exact Or.inl ⟨hx, h⟩
      · have := Finset.mem_range.1 (hA hx)
        exact Or.inr ⟨by omega, this⟩
    have h2 : (Finset.Ico (4 * (N / 4)) N).card ≤ 3 := by
      rw [Nat.card_Ico]; omega
    have h3 : A.filter (· < 4 * (N / 4)) ⊆ (Finset.range 4).biUnion (fun t =>
        ((Finset.range (N / 4)).filter (fun i => t * (N / 4) + i * 1 ∈ A)).image
          (fun i => t * (N / 4) + i * 1)) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨hxA, hxl⟩ := hx
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      have hdm := Nat.div_add_mod x (N / 4)
      have hlt : x / (N / 4) < 4 := Nat.div_lt_of_lt_mul (by linarith)
      have hmod : x % (N / 4) < N / 4 := Nat.mod_lt _ hMpos
      refine ⟨x / (N / 4), hlt, x % (N / 4), ⟨hmod, ?_⟩, ?_⟩
      · have : x / (N / 4) * (N / 4) + x % (N / 4) * 1 = x := by
          rw [mul_one, mul_comm]; exact hdm
        rw [this]; exact hxA
      · rw [mul_one, mul_comm]; exact hdm
    calc A.card ≤ ((A.filter (· < 4 * (N / 4))) ∪ Finset.Ico (4 * (N / 4)) N).card :=
          Finset.card_le_card h1
      _ ≤ (A.filter (· < 4 * (N / 4))).card + (Finset.Ico (4 * (N / 4)) N).card :=
          Finset.card_union_le _ _
      _ ≤ _ + 3 := by
          refine Nat.add_le_add ?_ h2
          refine (Finset.card_le_card h3).trans ?_
          refine Finset.card_biUnion_le.trans ?_
          exact Finset.sum_le_sum fun t _ => Finset.card_image_le
