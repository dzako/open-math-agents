import OMAReductions.R_Erdos101_erdos_101_R16_H2_R3

/-!
# Proof of Erdos101.erdos_101.R16.H2.R3.H1

Fiber-splitting bound over `b ∈ S`: heavy centers (`|F b| > t * |S|`, at most `t * |S|`
centers each contributing at most `|S|^3`) plus light centers (`|F b| ≤ t * |S|`, at most
`|S|` centers each contributing at most `t * |S|^3`) give at most `2 * t * |S|^4`.
-/

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R16_H2_R3.H1 := by
  intro S t ht hbig
  let F : ℝ² → Finset ℝ² := fun b =>
    S.filter (fun a => a ≠ b ∧ line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²))
  let Target := (S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
    let (b, a1, a2, a3) := q
    a1 ≠ b ∧ a2 ≠ b ∧ a3 ≠ b ∧
    line[ℝ, a1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, a2, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, a3, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, a1, b] ≠ line[ℝ, a2, b] ∧
    line[ℝ, a1, b] ≠ line[ℝ, a3, b] ∧
    line[ℝ, a2, b] ≠ line[ℝ, a3, b])
  have hTarget_sub : Target ⊆ S.biUnion (fun b =>
      (F b ×ˢ (F b ×ˢ F b)).image (fun a => (b, a.1, a.2.1, a.2.2))) := by
    intro q hq
    rcases q with ⟨b, a1, a2, a3⟩
    rcases Finset.mem_filter.mp hq with ⟨hmem, hcond⟩
    rcases Finset.mem_product.mp hmem with ⟨hbS, hmem1⟩
    rcases Finset.mem_product.mp hmem1 with ⟨ha1S, hmem2⟩
    rcases Finset.mem_product.mp hmem2 with ⟨ha2S, ha3S⟩
    rcases hcond with ⟨h1b, h2b, h3b, hl1, hl2, hl3, _, _, _⟩
    refine Finset.mem_biUnion.mpr ⟨b, hbS, Finset.mem_image.mpr ⟨(a1, a2, a3),
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ha1S, h1b, hl1⟩,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ha2S, h2b, hl2⟩,
          Finset.mem_filter.mpr ⟨ha3S, h3b, hl3⟩⟩⟩, rfl⟩⟩
  have hTarget_le : Target.card ≤ ∑ b ∈ S, (F b).card ^ 3 := by
    calc Target.card ≤ ∑ b ∈ S, ((F b ×ˢ (F b ×ˢ F b)).image (fun a => (b, a.1, a.2.1, a.2.2))).card :=
          (Finset.card_le_card hTarget_sub).trans Finset.card_biUnion_le
      _ ≤ ∑ b ∈ S, (F b ×ˢ (F b ×ˢ F b)).card :=
          Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ = ∑ b ∈ S, (F b).card ^ 3 := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.card_product, Finset.card_product]; ring
  have hTarget_leR : (Target.card : ℝ) ≤ ∑ b ∈ S, ((F b).card : ℝ) ^ 3 := by
    have hR := Nat.cast_le (α := ℝ).mpr hTarget_le
    push_cast at hR
    exact hR
  let Big := S.filter (fun b => t * (S.card : ℝ) < ((F b).card : ℝ))
  let Small := S.filter (fun b => ¬ t * (S.card : ℝ) < ((F b).card : ℝ))
  have hsplit : ∑ b ∈ S, ((F b).card : ℝ) ^ 3 =
      (∑ b ∈ Big, ((F b).card : ℝ) ^ 3) + (∑ b ∈ Small, ((F b).card : ℝ) ^ 3) :=
    (Finset.sum_filter_add_sum_filter_not S _ _).symm
  have hF_le_S : ∀ b, ((F b).card : ℝ) ≤ (S.card : ℝ) := fun b =>
    Nat.cast_le.mpr (Finset.card_filter_le _ _)
  have hBig_sum : ∑ b ∈ Big, ((F b).card : ℝ) ^ 3 ≤ t * (S.card : ℝ) ^ 4 := by
    have h1 : ∑ b ∈ Big, ((F b).card : ℝ) ^ 3 ≤ ∑ _b ∈ Big, (S.card : ℝ) ^ 3 :=
      Finset.sum_le_sum fun b _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (hF_le_S b) 3
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (Big.card : ℝ) * (S.card : ℝ) ^ 3 ≤ (t * (S.card : ℝ)) * (S.card : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right hbig (by positivity)
    linarith
  have hSmall_sum : ∑ b ∈ Small, ((F b).card : ℝ) ^ 3 ≤ t * (S.card : ℝ) ^ 4 := by
    have h1 : ∑ b ∈ Small, ((F b).card : ℝ) ^ 3 ≤ ∑ _b ∈ Small, (t * (S.card : ℝ) ^ 3) := by
      apply Finset.sum_le_sum
      intro b hb
      have hle : ((F b).card : ℝ) ≤ t * (S.card : ℝ) := le_of_not_gt (Finset.mem_filter.mp hb).2
      have hsq : ((F b).card : ℝ) ^ 2 ≤ (S.card : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (hF_le_S b) 2
      have hmul := mul_le_mul hle hsq (sq_nonneg _) (by positivity)
      linarith
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hSmall_le : (Small.card : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr (Finset.card_filter_le _ _)
    have h2 : (Small.card : ℝ) * (t * (S.card : ℝ) ^ 3) ≤ (S.card : ℝ) * (t * (S.card : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_right hSmall_le (by positivity)
    linarith
  change (Target.card : ℝ) ≤ (2 * t) * (S.card : ℝ) ^ 4
  linarith
