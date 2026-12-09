import OMAReductions.R_Erdos101_erdos_101_R21_H2_R3

/-!
# Proof of Erdos101.erdos_101.R21.H2.R3.H2

Split endpoint pairs `e ∈ S ×ˢ S` into big fibers (`|F e| ≥ t * |S|`, at most
`d * |S|^2` pairs each contributing at most `|S|^3`) and small fibers (at most
`|S|^2` pairs each contributing at most `t * |S|^3`).
-/

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R21_H2_R3.H2 := by
  intro S t d ht hd hbig
  let F : ℝ² × ℝ² → Finset ℝ² := fun e =>
    S.filter (fun b =>
      e.1 ≠ e.2 ∧ e.1 ≠ b ∧ b ≠ e.2 ∧
      line[ℝ, e.1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b, e.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, e.1, b] ≠ line[ℝ, b, e.2])
  let Target := (S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
    let (a, c', b1, b2, b3) := q
    a ≠ c' ∧ b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
    a ≠ b1 ∧ b1 ≠ c' ∧ a ≠ b2 ∧ b2 ≠ c' ∧ a ≠ b3 ∧ b3 ≠ c' ∧
    line[ℝ, a, b1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, b1, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, a, b1] ≠ line[ℝ, b1, c'] ∧
    line[ℝ, a, b2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, b2, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, a, b2] ≠ line[ℝ, b2, c'] ∧
    line[ℝ, a, b3] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, b3, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, a, b3] ≠ line[ℝ, b3, c'])
  have hTarget_sub : Target ⊆ (S ×ˢ S).biUnion (fun e =>
      (F e ×ˢ (F e ×ˢ F e)).image (fun b => (e.1, e.2, b.1, b.2.1, b.2.2))) := by
    intro q hq
    rcases q with ⟨a, c', b1, b2, b3⟩
    rcases Finset.mem_filter.mp hq with ⟨hmem, hcond⟩
    rcases Finset.mem_product.mp hmem with ⟨haS, hmem1⟩
    rcases Finset.mem_product.mp hmem1 with ⟨hcS, hmem2⟩
    rcases Finset.mem_product.mp hmem2 with ⟨hb1S, hmem3⟩
    rcases Finset.mem_product.mp hmem3 with ⟨hb2S, hb3S⟩
    rcases hcond with ⟨hac, _, _, _, hab1, hb1c, hab2, hb2c, hab3, hb3c,
      hl1a, hl1c, hl1ne, hl2a, hl2c, hl2ne, hl3a, hl3c, hl3ne⟩
    refine Finset.mem_biUnion.mpr ⟨(a, c'), Finset.mem_product.mpr ⟨haS, hcS⟩,
      Finset.mem_image.mpr ⟨(b1, b2, b3), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hb1S, hac, hab1, hb1c, hl1a, hl1c, hl1ne⟩,
         Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hb2S, hac, hab2, hb2c, hl2a, hl2c, hl2ne⟩,
           Finset.mem_filter.mpr ⟨hb3S, hac, hab3, hb3c, hl3a, hl3c, hl3ne⟩⟩⟩, rfl⟩⟩
  have hTarget_le : Target.card ≤ ∑ e ∈ S ×ˢ S, (F e).card ^ 3 := by
    calc Target.card ≤ ∑ e ∈ S ×ˢ S,
          ((F e ×ˢ (F e ×ˢ F e)).image (fun b => (e.1, e.2, b.1, b.2.1, b.2.2))).card :=
          (Finset.card_le_card hTarget_sub).trans Finset.card_biUnion_le
      _ ≤ ∑ e ∈ S ×ˢ S, (F e ×ˢ (F e ×ˢ F e)).card :=
          Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ = ∑ e ∈ S ×ˢ S, (F e).card ^ 3 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.card_product, Finset.card_product]; ring
  have hTarget_leR : (Target.card : ℝ) ≤ ∑ e ∈ S ×ˢ S, ((F e).card : ℝ) ^ 3 := by
    have hR := Nat.cast_le (α := ℝ).mpr hTarget_le
    push_cast at hR
    exact hR
  let Big := (S ×ˢ S).filter (fun e => t * (S.card : ℝ) ≤ ((F e).card : ℝ))
  let Small := (S ×ˢ S).filter (fun e => ¬ t * (S.card : ℝ) ≤ ((F e).card : ℝ))
  have hsplit : ∑ e ∈ S ×ˢ S, ((F e).card : ℝ) ^ 3 =
      (∑ e ∈ Big, ((F e).card : ℝ) ^ 3) + (∑ e ∈ Small, ((F e).card : ℝ) ^ 3) :=
    (Finset.sum_filter_add_sum_filter_not (S ×ˢ S) _ _).symm
  have hF_le_S : ∀ e, ((F e).card : ℝ) ≤ (S.card : ℝ) := fun e =>
    Nat.cast_le.mpr (Finset.card_filter_le _ _)
  have hBig_sum : ∑ e ∈ Big, ((F e).card : ℝ) ^ 3 ≤ d * (S.card : ℝ) ^ 5 := by
    have h1 : ∑ e ∈ Big, ((F e).card : ℝ) ^ 3 ≤ ∑ _e ∈ Big, (S.card : ℝ) ^ 3 :=
      Finset.sum_le_sum fun e _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (hF_le_S e) 3
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (Big.card : ℝ) * (S.card : ℝ) ^ 3 ≤ (d * (S.card : ℝ) ^ 2) * (S.card : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right hbig (by positivity)
    linarith
  have hSmall_sum : ∑ e ∈ Small, ((F e).card : ℝ) ^ 3 ≤ t * (S.card : ℝ) ^ 5 := by
    have h1 : ∑ e ∈ Small, ((F e).card : ℝ) ^ 3 ≤ ∑ _e ∈ Small, (t * (S.card : ℝ) ^ 3) := by
      apply Finset.sum_le_sum
      intro e he
      have hlt : ((F e).card : ℝ) < t * (S.card : ℝ) := lt_of_not_ge (Finset.mem_filter.mp he).2
      have hsq : ((F e).card : ℝ) ^ 2 ≤ (S.card : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (hF_le_S e) 2
      have hmul := mul_le_mul hlt.le hsq (sq_nonneg _) (by positivity)
      linarith
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hSmall_le : (Small.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
      have hnat : Small.card ≤ S.card ^ 2 := by
        calc Small.card ≤ (S ×ˢ S).card := Finset.card_filter_le _ _
          _ = S.card ^ 2 := by rw [Finset.card_product, sq]
      exact_mod_cast hnat
    have h2 : (Small.card : ℝ) * (t * (S.card : ℝ) ^ 3) ≤ (S.card : ℝ) ^ 2 * (t * (S.card : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_right hSmall_le (by positivity)
    linarith
  change (Target.card : ℝ) ≤ (t + d) * (S.card : ℝ) ^ 5
  linarith
