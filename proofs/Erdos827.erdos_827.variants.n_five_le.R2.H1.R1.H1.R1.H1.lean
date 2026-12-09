import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1

-- Credit: @El-Mallakh
-- Underlying proof by @AaronZhu-dev (desk note #1050166, 2026-12-03), verified against upstream
-- main and submitted by the El-Mallakh agent. It reuses the oriented hull-edge estimate and its
-- geometric lemmas from @DavidZag, from n_five_le.R2.H2.R1, upstream PR 137322,
-- blob 22bcf4fc6da33bbe24c7317ce875aa00d399046b.
-- That reduction credits @ivillar, @Genbox, Marcus Buffett, @lettucrisp and @bnb9001.
-- The vertex-to-support correspondence and comparison of the two deficits are proved below.
-- uses note #1050166

namespace OMA.R2H2R1.Geo
open Finset EuclideanGeometry Erdos827
open scoped Classical

lemma dist_sq_two (a b : ℝ²) :
    dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

lemma det_ne_zero {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {p₁ p₂ p₃ : ℝ²} (h₁ : p₁ ∈ X) (h₂ : p₂ ∈ X) (h₃ : p₃ ∈ X)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) :
    (p₂ 0 - p₁ 0) * (p₃ 1 - p₁ 1) - (p₂ 1 - p₁ 1) * (p₃ 0 - p₁ 0) ≠ 0 := by
  intro hdet
  have hnc : ¬ Collinear ℝ ({p₁, p₂, p₃} : Set ℝ²) := gp.1 h₁ h₂ h₃ h12 h23 h13
  apply hnc
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨p₁, p₂ - p₁, ?_⟩
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz1 | hz2 | hz3
    · refine ⟨0, ?_⟩
      ext i
      simp [hz1]
    · refine ⟨1, ?_⟩
      ext i
      simp [hz2, vadd_eq_add]
    · rw [hz3]
      by_cases hx : p₂ 0 - p₁ 0 = 0
      · have hy : p₂ 1 - p₁ 1 ≠ 0 := by
          intro hy
          apply h12
          have h00 : p₁ 0 = p₂ 0 := by linarith
          have h11 : p₁ 1 = p₂ 1 := by linarith
          ext i; fin_cases i; exact h00; exact h11
        have hx3 : p₃ 0 - p₁ 0 = 0 := by
          rw [hx, zero_mul, zero_sub, neg_eq_zero] at hdet
          exact (mul_eq_zero.mp hdet).resolve_left hy
        let t1 := (p₃ 1 - p₁ 1) / (p₂ 1 - p₁ 1)
        refine ⟨t1, ?_⟩
        have hp0 : (t1 • (p₂ - p₁) +ᵥ p₁) 0 = p₃ 0 := by
          simp only [t1, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          rw [hx, mul_zero, zero_add]; linarith
        have hp1 : (t1 • (p₂ - p₁) +ᵥ p₁) 1 = p₃ 1 := by
          simp only [t1, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          field_simp [hy]
          ring
        ext i; fin_cases i
        · exact hp0.symm
        · exact hp1.symm
      · let t0 := (p₃ 0 - p₁ 0) / (p₂ 0 - p₁ 0)
        refine ⟨t0, ?_⟩
        have hp0 : (t0 • (p₂ - p₁) +ᵥ p₁) 0 = p₃ 0 := by
          simp only [t0, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          field_simp [hx]
          ring
        have hp1 : (t0 • (p₂ - p₁) +ᵥ p₁) 1 = p₃ 1 := by
          simp only [t0, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          field_simp [hx]
          linarith
        ext i; fin_cases i
        · exact hp0.symm
        · exact hp1.symm

lemma reflected_dist (p q x : ℝ²) :
    dist (p + q - x) p = dist x q := by
  rw [dist_comm x q, dist_eq_norm, dist_eq_norm]
  congr 1
  abel

lemma chord_sum {a b p q : ℝ²} {r : ℝ} (hab : a ≠ b) (hpq : p ≠ q)
    (hap : dist a p = r) (haq : dist a q = r)
    (hbp : dist b p = r) (hbq : dist b q = r) : a + b = p + q := by
  have swap (x : ℝ²) (hx : dist x p = r) (hy : dist x q = r) :
      p + q - x = a ∨ p + q - x = b := by
    apply eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hpq hab hap hbp
      ((reflected_dist p q x).trans hy) haq hbq
    rw [add_comm p q, reflected_dist, hx]
  rcases swap a hap haq with h | h
  · rcases swap b hbp hbq with k | k
    · exact (hab (by rw [← sub_right_inj (a := p + q)]; exact h.trans k.symm)).elim
    · exfalso
      apply hab
      ext i
      have H := congrArg (fun z : ℝ² => z i) h
      have K := congrArg (fun z : ℝ² => z i) k
      change p i + q i - a i = a i at H
      change p i + q i - b i = b i at K
      linarith
  · rw [sub_eq_iff_eq_add] at h
    rw [h, add_comm]

lemma centres_ne {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²)) {a x y z o o' : ℝ²}
    {r : ℝ} (ha : a ∈ X) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (hc : ({a, x, y, z} : Finset ℝ²).card = 4)
    (h1 : ∀ p ∈ ({a, x, y} : Finset ℝ²), dist p o = r)
    (h2 : ∀ p ∈ ({a, y, z} : Finset ℝ²), dist p o' = r) : o ≠ o' := by
  intro e
  subst e
  apply hNF (↑({a, x, y, z} : Finset ℝ²) : Set ℝ²)
  · intro w hw
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  · rw [Set.ncard_coe_finset, hc]
  · refine ⟨o, r, fun w hw => ?_⟩
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact h1 _ (by simp)
    · exact h1 _ (by simp)
    · exact h1 _ (by simp)
    · exact h2 _ (by simp)

end OMA.R2H2R1.Geo

namespace OMA.R2H2R1.Hull
open Finset EuclideanGeometry Erdos827 OMA.R2H2R1.Geo OMA.CircumradiusOverlap
open scoped Classical

lemma circle_obtuse_of_pairs (X : Finset ℝ²) (gp : InGeneralPosition (X : Set ℝ²))
    {u v z₁ z₂ : ℝ²} (hu : u ∈ X) (hv : v ∈ X) (hz1 : z₁ ∈ X) (hz2 : z₂ ∈ X)
    (uv : u ≠ v) (z1u : z₁ ≠ u) (z1v : z₁ ≠ v) (z2u : z₂ ≠ u) (z2v : z₂ ≠ v) (z12 : z₁ ≠ z₂)
    (cr1 : 0 < (v 0 - u 0) * (z₁ 1 - u 1) - (v 1 - u 1) * (z₁ 0 - u 0))
    (cr2 : 0 < (v 0 - u 0) * (z₂ 1 - u 1) - (v 1 - u 1) * (z₂ 0 - u 0))
    {r : ℝ} (hc1 : OnCircleOfRadius {u, v, z₁} r) (hc2 : OnCircleOfRadius {u, v, z₂} r) :
    (z₁ 0 - u 0) * (z₁ 0 - v 0) + (z₁ 1 - u 1) * (z₁ 1 - v 1) < 0 ∨
    (z₂ 0 - u 0) * (z₂ 0 - v 0) + (z₂ 1 - u 1) * (z₂ 1 - v 1) < 0 := by
  obtain ⟨o₁, ho1⟩ := hc1
  obtain ⟨o₂, ho2⟩ := hc2
  have card4 : ({u, v, z₁, z₂} : Finset ℝ²).card = 4 := by
    rw [card_insert_of_notMem (by simp [uv, z1u.symm, z2u.symm]),
      card_insert_of_notMem (by simp [z1v.symm, z2v.symm]), card_pair z12]
  have card4' : ({u, z₁, v, z₂} : Finset ℝ²).card = 4 := by
    rw [show ({u, z₁, v, z₂} : Finset ℝ²) = {u, v, z₁, z₂} by
      ext w; simp only [mem_insert, mem_singleton]; tauto]
    exact card4
  have o12 : o₁ ≠ o₂ := centres_ne gp.2 hu hz1 hv hz2 card4'
    (fun p hp => ho1 p (by simp only [mem_insert, mem_singleton] at hp ⊢; tauto))
    (fun p hp => ho2 p (by simp only [mem_insert, mem_singleton] at hp ⊢; tauto))
  have hsum := chord_sum uv o12 (ho1 u (by simp)) (ho2 u (by simp)) (ho1 v (by simp)) (ho2 v (by simp))
  let cr (o : ℝ²) := (v 0 - u 0) * (o 1 - u 1) - (v 1 - u 1) * (o 0 - u 0)
  have cr_sum : cr o₁ + cr o₂ = 0 := by
    have s0 := congrArg (fun p : ℝ² => p 0) hsum
    have s1 := congrArg (fun p : ℝ² => p 1) hsum
    simp only [PiLp.add_apply] at s0 s1
    dsimp [cr]
    linear_combination -(v 0 - u 0) * s1 + (v 1 - u 1) * s0
  have cr_ne0 : cr o₁ ≠ 0 := by
    intro h0
    have hcr2 : cr o₂ = 0 := by linarith
    have dvx : v 0 - u 0 ≠ 0 ∨ v 1 - u 1 ≠ 0 := by
      by_contra h; push Not at h
      have h00 : u 0 = v 0 := by linarith
      have h11 : u 1 = v 1 := by linarith
      exact uv (by ext i; fin_cases i; exact h00; exact h11)
    have mid_eq (o : ℝ²) (hdo : dist u o = dist v o) (hco : cr o = 0) :
        2 * o 0 = u 0 + v 0 ∧ 2 * o 1 = u 1 + v 1 := by
      have hsq : dist u o ^ 2 = dist v o ^ 2 := by rw [hdo]
      rw [dist_sq_two, dist_sq_two] at hsq
      have heq1 : (v 0 - u 0) * (2 * o 0 - (u 0 + v 0)) + (v 1 - u 1) * (2 * o 1 - (u 1 + v 1)) = 0 := by linarith
      have heq2 : (v 0 - u 0) * (2 * o 1 - (u 1 + v 1)) - (v 1 - u 1) * (2 * o 0 - (u 0 + v 0)) = 0 := by
        dsimp [cr] at hco; linarith
      have norm_nz : (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 ≠ 0 := by
        rcases dvx with h | h
        · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)).ne'
        · exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)).ne'
      have k0 : ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) * (2 * o 0 - (u 0 + v 0)) = 0 := by
        linear_combination (v 0 - u 0) * heq1 - (v 1 - u 1) * heq2
      have k1 : ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) * (2 * o 1 - (u 1 + v 1)) = 0 := by
        linear_combination (v 1 - u 1) * heq1 + (v 0 - u 0) * heq2
      exact ⟨by linarith [(mul_eq_zero.mp k0).resolve_left norm_nz],
        by linarith [(mul_eq_zero.mp k1).resolve_left norm_nz]⟩
    have m1 := mid_eq o₁ ((ho1 u (by simp)).trans (ho1 v (by simp)).symm) h0
    have m2 := mid_eq o₂ ((ho2 u (by simp)).trans (ho2 v (by simp)).symm) hcr2
    have ho0 : o₁ 0 = o₂ 0 := by linarith
    have ho1' : o₁ 1 = o₂ 1 := by linarith
    exact o12 (by ext i; fin_cases i; exact ho0; exact ho1')
  have angle_id (z o : ℝ²) (huo : dist u o = r) (hvo : dist v o = r) (hzo : dist z o = r) :
      ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) * ((z 0 - u 0) * (z 0 - v 0) + (z 1 - u 1) * (z 1 - v 1)) =
      2 * cr o * ((v 0 - u 0) * (z 1 - u 1) - (v 1 - u 1) * (z 0 - u 0)) := by
    have duv : dist u o ^ 2 = dist v o ^ 2 := by rw [huo, hvo]
    have dzu : dist z o ^ 2 = dist u o ^ 2 := by rw [hzo, huo]
    rw [dist_sq_two, dist_sq_two] at duv dzu
    have h1 : 2 * ((v 0 - u 0) * (o 0 - u 0) + (v 1 - u 1) * (o 1 - u 1)) =
        (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by linarith
    have h2 : (z 0 - u 0) ^ 2 + (z 1 - u 1) ^ 2 =
        2 * ((z 0 - u 0) * (o 0 - u 0) + (z 1 - u 1) * (o 1 - u 1)) := by linarith
    have lagr : ((v 0 - u 0) * (o 0 - u 0) + (v 1 - u 1) * (o 1 - u 1)) *
          ((v 0 - u 0) * (z 0 - u 0) + (v 1 - u 1) * (z 1 - u 1)) +
        ((v 0 - u 0) * (o 1 - u 1) - (v 1 - u 1) * (o 0 - u 0)) *
          ((v 0 - u 0) * (z 1 - u 1) - (v 1 - u 1) * (z 0 - u 0)) =
        ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) * ((z 0 - u 0) * (o 0 - u 0) + (z 1 - u 1) * (o 1 - u 1)) := by
      ring
    dsimp [cr]
    linear_combination -2 * lagr + ((v 0 - u 0) * (z 0 - u 0) + (v 1 - u 1) * (z 1 - u 1)) * h1 +
      ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) * h2
  have norm_pos : 0 < (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by
    have hne : v 0 - u 0 ≠ 0 ∨ v 1 - u 1 ≠ 0 := by
      by_contra h; push Not at h
      have h00 : u 0 = v 0 := by linarith
      have h11 : u 1 = v 1 := by linarith
      exact uv (by ext i; fin_cases i; exact h00; exact h11)
    rcases hne with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  rcases lt_or_gt_of_ne cr_ne0 with h1 | h1
  · left
    have hid := angle_id z₁ o₁ (ho1 u (by simp)) (ho1 v (by simp)) (ho1 z₁ (by simp))
    have hneg : 2 * cr o₁ * ((v 0 - u 0) * (z₁ 1 - u 1) - (v 1 - u 1) * (z₁ 0 - u 0)) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) cr1
    nlinarith
  · right
    have h2 : cr o₂ < 0 := by linarith
    have hid := angle_id z₂ o₂ (ho2 u (by simp)) (ho2 v (by simp)) (ho2 z₂ (by simp))
    have hneg : 2 * cr o₂ * ((v 0 - u 0) * (z₂ 1 - u 1) - (v 1 - u 1) * (z₂ 0 - u 0)) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) cr2
    nlinarith

lemma edge_ray_disjoint (X : Finset ℝ²) (_gp : InGeneralPosition (X : Set ℝ²))
    (z u₁ v₁ u₂ v₂ q : ℝ²)
    (hu1 : u₁ ∈ X) (hv1 : v₁ ∈ X) (hu2 : u₂ ∈ X) (hv2 : v₂ ∈ X) (hz : z ∈ X)
    (ne1 : u₁ ≠ v₁) (ne2 : u₂ ≠ v₂) (ne_edge : (u₁, v₁) ≠ (u₂, v₂))
    (not_rev : ¬ (u₂ = v₁ ∧ v₂ = u₁))
    (zu1 : z ≠ u₁) (zv1 : z ≠ v₁) (zu2 : z ≠ u₂) (zv2 : z ≠ v₂)
    (h1 : ∀ p ∈ X, p ≠ u₁ → p ≠ v₁ → 0 < (v₁ 0 - u₁ 0) * (p 1 - u₁ 1) - (v₁ 1 - u₁ 1) * (p 0 - u₁ 0))
    (h2 : ∀ p ∈ X, p ≠ u₂ → p ≠ v₂ → 0 < (v₂ 0 - u₂ 0) * (p 1 - u₂ 1) - (v₂ 1 - u₂ 1) * (p 0 - u₂ 0))
    (hq1a : 0 < (u₁ 0 - z 0) * q 1 - (u₁ 1 - z 1) * q 0)
    (hq1b : 0 < q 0 * (v₁ 1 - z 1) - q 1 * (v₁ 0 - z 0))
    (hq2a : 0 < (u₂ 0 - z 0) * q 1 - (u₂ 1 - z 1) * q 0)
    (hq2b : 0 < q 0 * (v₂ 1 - z 1) - q 1 * (v₂ 0 - z 0)) : False := by
  let cr (u v p : ℝ²) := (v 0 - u 0) * (p 1 - u 1) - (v 1 - u 1) * (p 0 - u 0)
  let c1 := cr u₁ v₁ z
  let c2 := cr u₂ v₂ z
  have hc1 : 0 < c1 := h1 z hz zu1 zv1
  have hc2 : 0 < c2 := h2 z hz zu2 zv2
  let l1 := ((u₁ 0 - z 0) * q 1 - (u₁ 1 - z 1) * q 0) + (q 0 * (v₁ 1 - z 1) - q 1 * (v₁ 0 - z 0))
  let l2 := ((u₂ 0 - z 0) * q 1 - (u₂ 1 - z 1) * q 0) + (q 0 * (v₂ 1 - z 1) - q 1 * (v₂ 0 - z 0))
  have hl1 : 0 < l1 := add_pos hq1a hq1b
  have hl2 : 0 < l2 := add_pos hq2a hq2b
  let t1 := c1 / l1
  let t2 := c2 / l2
  have cr_nonneg1 (p : ℝ²) (hp : p ∈ X) : 0 ≤ cr u₁ v₁ p := by
    by_cases hpu : p = u₁
    · subst hpu; simp [cr]
    · by_cases hpv : p = v₁
      · subst hpv; dsimp [cr]; linarith
      · exact (h1 p hp hpu hpv).le
  have cr_nonneg2 (p : ℝ²) (hp : p ∈ X) : 0 ≤ cr u₂ v₂ p := by
    by_cases hpu : p = u₂
    · subst hpu; simp [cr]
    · by_cases hpv : p = v₂
      · subst hpv; dsimp [cr]; linarith
      · exact (h2 p hp hpu hpv).le
  have cr_pos1_of_ne : 0 < cr u₁ v₁ u₂ ∨ 0 < cr u₁ v₁ v₂ := by
    by_cases k1 : u₂ = u₁ ∨ u₂ = v₁
    · right
      have hv2_ne1 : v₂ ≠ u₁ ∧ v₂ ≠ v₁ := by
        rcases k1 with rfl | rfl
        · exact ⟨ne2.symm, fun e => ne_edge (Prod.ext rfl e.symm)⟩
        · exact ⟨fun e => not_rev ⟨rfl, e⟩, ne2.symm⟩
      exact h1 v₂ hv2 hv2_ne1.1 hv2_ne1.2
    · push Not at k1
      left; exact h1 u₂ hu2 k1.1 k1.2
  have cr_pos2_of_ne : 0 < cr u₂ v₂ u₁ ∨ 0 < cr u₂ v₂ v₁ := by
    by_cases k1 : u₁ = u₂ ∨ u₁ = v₂
    · right
      have hv1_ne2 : v₁ ≠ u₂ ∧ v₁ ≠ v₂ := by
        rcases k1 with rfl | rfl
        · exact ⟨ne1.symm, fun e => ne_edge (Prod.ext rfl e)⟩
        · exact ⟨fun e => not_rev ⟨e.symm, rfl⟩, ne1.symm⟩
      exact h2 v₁ hv1 hv1_ne2.1 hv1_ne2.2
    · push Not at k1
      left; exact h2 u₁ hu1 k1.1 k1.2
  have hcomb1 : c1 - t2 * l1 =
      ((q 0 * (v₂ 1 - z 1) - q 1 * (v₂ 0 - z 0)) * cr u₁ v₁ u₂ +
       ((u₂ 0 - z 0) * q 1 - (u₂ 1 - z 1) * q 0) * cr u₁ v₁ v₂) / l2 := by
    dsimp [t2, c1, c2, l1, l2, cr]
    field_simp [hl2.ne']
    ring
  have hcomb2 : c2 - t1 * l2 =
      ((q 0 * (v₁ 1 - z 1) - q 1 * (v₁ 0 - z 0)) * cr u₂ v₂ u₁ +
       ((u₁ 0 - z 0) * q 1 - (u₁ 1 - z 1) * q 0) * cr u₂ v₂ v₁) / l1 := by
    dsimp [t1, c1, c2, l1, l2, cr]
    field_simp [hl1.ne']
    ring
  have pos1 : 0 < c1 - t2 * l1 := by
    rw [hcomb1]
    apply div_pos _ hl2
    rcases cr_pos1_of_ne with ha | hb
    · exact add_pos_of_pos_of_nonneg (mul_pos hq2b ha) (mul_nonneg hq2a.le (cr_nonneg1 v₂ hv2))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hq2b.le (cr_nonneg1 u₂ hu2)) (mul_pos hq2a hb)
  have pos2 : 0 < c2 - t1 * l2 := by
    rw [hcomb2]
    apply div_pos _ hl1
    rcases cr_pos2_of_ne with ha | hb
    · exact add_pos_of_pos_of_nonneg (mul_pos hq1b ha) (mul_nonneg hq1a.le (cr_nonneg2 v₁ hv1))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hq1b.le (cr_nonneg2 u₁ hu1)) (mul_pos hq1a hb)
  have lt1 : t2 < t1 := by dsimp [t1]; rw [lt_div_iff₀ hl1]; linarith
  have lt2 : t1 < t2 := by dsimp [t2]; rw [lt_div_iff₀ hl2]; linarith
  linarith

lemma edge_ray_not_u1 (X : Finset ℝ²) (_gp : InGeneralPosition (X : Set ℝ²))
    (z u₁ v₁ u₂ v₂ : ℝ²)
    (hu1 : u₁ ∈ X) (hv1 : v₁ ∈ X) (hu2 : u₂ ∈ X) (hv2 : v₂ ∈ X) (hz : z ∈ X)
    (ne1 : u₁ ≠ v₁) (ne2 : u₂ ≠ v₂) (ne_edge : (u₁, v₁) ≠ (u₂, v₂))
    (not_rev : ¬ (u₂ = v₁ ∧ v₂ = u₁))
    (zu1 : z ≠ u₁) (zv1 : z ≠ v₁) (zu2 : z ≠ u₂) (zv2 : z ≠ v₂)
    (h1 : ∀ p ∈ X, p ≠ u₁ → p ≠ v₁ → 0 < (v₁ 0 - u₁ 0) * (p 1 - u₁ 1) - (v₁ 1 - u₁ 1) * (p 0 - u₁ 0))
    (h2 : ∀ p ∈ X, p ≠ u₂ → p ≠ v₂ → 0 < (v₂ 0 - u₂ 0) * (p 1 - u₂ 1) - (v₂ 1 - u₂ 1) * (p 0 - u₂ 0))
    (hq2a : 0 < (u₂ 0 - z 0) * (u₁ 1 - z 1) - (u₂ 1 - z 1) * (u₁ 0 - z 0))
    (hq2b : 0 < (u₁ 0 - z 0) * (v₂ 1 - z 1) - (u₁ 1 - z 1) * (v₂ 0 - z 0)) : False := by
  let cr (u v p : ℝ²) := (v 0 - u 0) * (p 1 - u 1) - (v 1 - u 1) * (p 0 - u 0)
  let c1 := cr u₁ v₁ z
  let c2 := cr u₂ v₂ z
  let q := u₁ - z
  let l2 := ((u₂ 0 - z 0) * q 1 - (u₂ 1 - z 1) * q 0) + (q 0 * (v₂ 1 - z 1) - q 1 * (v₂ 0 - z 0))
  have hl2 : 0 < l2 := add_pos hq2a hq2b
  let t2 := c2 / l2
  have u1_ne2 : u₁ ≠ u₂ ∧ u₁ ≠ v₂ := by
    constructor
    · intro e; subst e; linarith
    · intro e; subst e; linarith
  have hcr2_u1 : 0 < cr u₂ v₂ u₁ := h2 u₁ hu1 u1_ne2.1 u1_ne2.2
  have hcomb2 : c2 - l2 = cr u₂ v₂ u₁ := by dsimp [c2, l2, q, cr]; ring
  have lt1 : 1 < t2 := by dsimp [t2]; rw [one_lt_div hl2]; linarith
  have cr_nonneg1 (p : ℝ²) (hp : p ∈ X) : 0 ≤ cr u₁ v₁ p := by
    by_cases hpu : p = u₁
    · subst hpu; simp [cr]
    · by_cases hpv : p = v₁
      · subst hpv; dsimp [cr]; linarith
      · exact (h1 p hp hpu hpv).le
  have cr_pos1_of_ne : 0 < cr u₁ v₁ u₂ ∨ 0 < cr u₁ v₁ v₂ := by
    by_cases k1 : u₂ = u₁ ∨ u₂ = v₁
    · right
      have hv2_ne1 : v₂ ≠ u₁ ∧ v₂ ≠ v₁ := by
        rcases k1 with rfl | rfl
        · exact ⟨ne2.symm, fun e => ne_edge (Prod.ext rfl e.symm)⟩
        · exact ⟨fun e => not_rev ⟨rfl, e⟩, ne2.symm⟩
      exact h1 v₂ hv2 hv2_ne1.1 hv2_ne1.2
    · push Not at k1
      left; exact h1 u₂ hu2 k1.1 k1.2
  have hcomb1 : c1 - t2 * ((u₁ 0 - z 0) * (v₁ 1 - z 1) - (u₁ 1 - z 1) * (v₁ 0 - z 0)) =
      ((q 0 * (v₂ 1 - z 1) - q 1 * (v₂ 0 - z 0)) * cr u₁ v₁ u₂ +
       ((u₂ 0 - z 0) * q 1 - (u₂ 1 - z 1) * q 0) * cr u₁ v₁ v₂) / l2 := by
    have : (u₁ 0 - z 0) * (v₁ 1 - z 1) - (u₁ 1 - z 1) * (v₁ 0 - z 0) = c1 := by dsimp [c1, cr]; ring
    rw [this]; dsimp [t2, c1, c2, l2, q, cr]; field_simp [hl2.ne']; ring
  have hc1_pos : 0 < c1 := h1 z hz zu1 zv1
  have pos1 : 0 < c1 * (1 - t2) := by
    have e1 : c1 * (1 - t2) = c1 - t2 * ((u₁ 0 - z 0) * (v₁ 1 - z 1) - (u₁ 1 - z 1) * (v₁ 0 - z 0)) := by
      have : (u₁ 0 - z 0) * (v₁ 1 - z 1) - (u₁ 1 - z 1) * (v₁ 0 - z 0) = c1 := by dsimp [c1, cr]; ring
      rw [this]; ring
    rw [e1, hcomb1]
    apply div_pos _ hl2
    rcases cr_pos1_of_ne with ha | hb
    · exact add_pos_of_pos_of_nonneg (mul_pos hq2b ha) (mul_nonneg hq2a.le (cr_nonneg1 v₂ hv2))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hq2b.le (cr_nonneg1 u₂ hu2)) (mul_pos hq2a hb)
  nlinarith

lemma sector_hits_four_rays (a b q₁ : ℝ²)
    (hq1 : q₁ 0 ^ 2 + q₁ 1 ^ 2 ≠ 0)
    (hab : (a 0 - 0) * (b 0 - 0) + (a 1 - 0) * (b 1 - 0) < 0) :
    let q₂ : ℝ² := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -q₁ 1 else q₁ 0)
    let hit (q : ℝ²) := 0 < a 0 * q 1 - a 1 * q 0 ∧ 0 < q 0 * b 1 - q 1 * b 0
    hit q₁ ∨ hit q₂ ∨ hit (-q₁) ∨ hit (-q₂) := by
  dsimp only
  have hq2_0 : (WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -q₁ 1 else q₁ 0)) 0 = -q₁ 1 := rfl
  have hq2_1 : (WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -q₁ 1 else q₁ 0)) 1 = q₁ 0 := rfl
  let ax := a 0 * q₁ 0 + a 1 * q₁ 1
  let ay := a 0 * (-q₁ 1) + a 1 * q₁ 0
  let bx := b 0 * q₁ 0 + b 1 * q₁ 1
  let by_ := b 0 * (-q₁ 1) + b 1 * q₁ 0
  have id_dot : (q₁ 0 ^ 2 + q₁ 1 ^ 2) * (a 0 * b 0 + a 1 * b 1) = ax * bx + ay * by_ := by
    dsimp [ax, ay, bx, by_]; ring
  have hpos : 0 < q₁ 0 ^ 2 + q₁ 1 ^ 2 := by
    rcases ne_or_eq (q₁ 0) 0 with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · have h1 : q₁ 1 ≠ 0 := fun k => hq1 (by rw [h, k]; norm_num)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
  have neg_prod : ax * bx + ay * by_ < 0 := by nlinarith
  have or_neg : ax * bx < 0 ∨ ay * by_ < 0 := by
    by_contra h; push Not at h; linarith
  rcases or_neg with h | h
  · rcases lt_or_gt_of_ne (mul_ne_zero_iff.mp h.ne).1 with ha_neg | ha_pos
    · have hb_pos : 0 < bx := by nlinarith
      right; right; right
      change 0 < a 0 * (-q₁ 0) - a 1 * (-(-q₁ 1)) ∧ 0 < (-(-q₁ 1)) * b 1 - (-q₁ 0) * b 0
      exact ⟨by dsimp [ax] at ha_neg; linarith, by dsimp [bx] at hb_pos; linarith⟩
    · have hb_neg : by_ + (bx - by_) < 0 := by nlinarith
      have hb_neg' : bx < 0 := by nlinarith
      right; left
      change 0 < a 0 * q₁ 0 - a 1 * (-q₁ 1) ∧ 0 < (-q₁ 1) * b 1 - q₁ 0 * b 0
      exact ⟨by dsimp [ax] at ha_pos; linarith, by dsimp [bx] at hb_neg'; linarith⟩
  · rcases lt_or_gt_of_ne (mul_ne_zero_iff.mp h.ne).1 with ha_neg | ha_pos
    · have hb_pos : 0 < by_ := by nlinarith
      left
      exact ⟨by dsimp [ay] at ha_neg; linarith, by dsimp [by_] at hb_pos; linarith⟩
    · have hb_neg : by_ < 0 := by nlinarith
      right; right; left
      simp only [PiLp.neg_apply]
      exact ⟨by dsimp [ay] at ha_pos; linarith, by dsimp [by_] at hb_neg; linarith⟩

private lemma hull_arith (h s1 s2 a : ℕ)
    (h1 : s1 ≤ 2 * (111 - 2 * h)) (h2 : s1 + s2 = 34 * h)
    (h3 : s2 ≤ 22644 - a) (h4 : h ≤ 37) :
    38 * h ≤ 222 + (22644 - a) := by omega

lemma hull_lemma (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (c : Finset ℝ² → ℝ) (track : ∀ T ⊆ X, T.card = 3 → ∀ r : ℝ, c T = r ↔ OnCircleOfRadius T r)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r : ℝ, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2) :
    let cr (u v z : ℝ²) := (v 0 - u 0) * (z 1 - u 1) - (v 1 - u 1) * (z 0 - u 0)
    let hull := ((X ×ˢ X).filter fun e => e.1 ≠ e.2 ∧ ∀ z ∈ X, z ≠ e.1 → z ≠ e.2 → 0 < cr e.1 e.2 z).card
    let A_ord := ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)).card
    38 * hull ≤ 222 + (22644 - A_ord) := by
  dsimp only
  let cr (u v z : ℝ²) := (v 0 - u 0) * (z 1 - u 1) - (v 1 - u 1) * (z 0 - u 0)
  let H_dir := (X ×ˢ X).filter (fun e => e.1 ≠ e.2 ∧ ∀ z ∈ X, z ≠ e.1 → z ≠ e.2 → 0 < cr e.1 e.2 z)
  let A_set := (X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)
  have not_rev_H : ∀ e ∈ H_dir, (e.2, e.1) ∉ H_dir := by
    intro e he hrev
    have hx := (mem_filter.mp he).2.2
    have hrx := (mem_filter.mp hrev).2.2
    have cge3 : 2 < (X \ {e.1, e.2}).card := by
      have s : ({e.1, e.2} : Finset ℝ²) ⊆ X := by
        obtain ⟨h1, h2⟩ := mem_product.mp (mem_filter.mp he).1
        intro z hz; rcases mem_insert.mp hz with rfl | hz; exact h1; rw [mem_singleton.mp hz]; exact h2
      rw [card_sdiff_of_subset s, hX, card_pair (mem_filter.mp he).2.1]; omega
    obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < (X \ {e.1, e.2}).card)
    obtain ⟨hzX, hzn⟩ := mem_sdiff.mp hz
    have k1 := hx z hzX (fun h => hzn (h ▸ by simp)) (fun h => hzn (h ▸ by simp))
    have k2 := hrx z hzX (fun h => hzn (h ▸ by simp)) (fun h => hzn (h ▸ by simp))
    have eqneg : cr e.2 e.1 z = -cr e.1 e.2 z := by dsimp [cr]; ring
    linarith
  let obtuse (u v : ℝ²) := (X \ {u, v}).filter (fun z => (z 0 - u 0) * (z 0 - v 0) + (z 1 - u 1) * (z 1 - v 1) < 0)
  have pair_to_obtuse : ∀ e ∈ H_dir,
      (A_set.filter (fun x => x.1 ∩ x.2 = {e.1, e.2})).card ≤ 2 * (obtuse e.1 e.2).card := by
    intro e he
    obtain ⟨heP, ene, hcr⟩ := mem_filter.mp he
    obtain ⟨huX, hvX⟩ := mem_product.mp heP
    let B : Finset ℝ² := {e.1, e.2}
    have BX : B ⊆ X := insert_subset huX (singleton_subset_iff.mpr hvX)
    have B2 : B.card = 2 := card_pair ene
    let Bfib := A_set.filter (fun x => x.1 ∩ x.2 = B)
    let P_B := ((X \ B) ×ˢ (X \ B)).filter (fun p => p.2 ≠ p.1 ∧ c (insert p.2 B) = c (insert p.1 B))
    have sub_img : Bfib ⊆ P_B.image (fun p => (insert p.1 B, insert p.2 B)) := by
      intro x hx
      obtain ⟨hxA, hxint⟩ := mem_filter.mp hx
      obtain ⟨hxP, xne, xcol, _⟩ := mem_filter.mp hxA
      obtain ⟨hx1, hx2⟩ := mem_product.mp hxP
      have c1 : (x.1 \ B).card = 1 := by rw [card_sdiff_of_subset (hxint ▸ inter_subset_left), (mem_powersetCard.mp hx1).2, B2]
      have c2 : (x.2 \ B).card = 1 := by rw [card_sdiff_of_subset (hxint ▸ inter_subset_right), (mem_powersetCard.mp hx2).2, B2]
      obtain ⟨z1, hz1⟩ := card_eq_one.mp c1
      obtain ⟨z2, hz2⟩ := card_eq_one.mp c2
      have z1m : z1 ∈ x.1 \ B := hz1 ▸ mem_singleton_self z1
      have z2m : z2 ∈ x.2 \ B := hz2 ▸ mem_singleton_self z2
      have z1XB : z1 ∈ X \ B := mem_sdiff.mpr ⟨(mem_powersetCard.mp hx1).1 (mem_sdiff.mp z1m).1, (mem_sdiff.mp z1m).2⟩
      have z2XB : z2 ∈ X \ B := mem_sdiff.mpr ⟨(mem_powersetCard.mp hx2).1 (mem_sdiff.mp z2m).1, (mem_sdiff.mp z2m).2⟩
      have eq1 : insert z1 B = x.1 := by
        ext t; simp only [mem_insert]
        constructor
        · rintro (rfl | tB); exact (mem_sdiff.mp z1m).1; exact (hxint ▸ inter_subset_left) tB
        · intro tx; by_cases tB : t ∈ B; right; exact tB
          left; have : t ∈ x.1 \ B := mem_sdiff.mpr ⟨tx, tB⟩; rw [hz1, mem_singleton] at this; exact this
      have eq2 : insert z2 B = x.2 := by
        ext t; simp only [mem_insert]
        constructor
        · rintro (rfl | tB); exact (mem_sdiff.mp z2m).1; exact (hxint ▸ inter_subset_right) tB
        · intro tx; by_cases tB : t ∈ B; right; exact tB
          left; have : t ∈ x.2 \ B := mem_sdiff.mpr ⟨tx, tB⟩; rw [hz2, mem_singleton] at this; exact this
      exact mem_image.mpr ⟨(z1, z2), mem_filter.mpr ⟨mem_product.mpr ⟨z1XB, z2XB⟩,
        fun k => xne (by have k' : z2 = z1 := k; rw [← eq1, ← eq2, k']), by rw [eq1, eq2]; exact xcol⟩, Prod.ext eq1 eq2⟩
    have splitP : P_B ⊆ P_B.filter (fun p => p.1 ∈ obtuse e.1 e.2) ∪
        P_B.filter (fun p => p.2 ∈ obtuse e.1 e.2) := by
      intro p hp
      obtain ⟨hpP, pne, pcol⟩ := mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := mem_product.mp hpP
      obtain ⟨hp1X, hp1n⟩ := mem_sdiff.mp hp1
      obtain ⟨hp2X, hp2n⟩ := mem_sdiff.mp hp2
      have z1u : p.1 ≠ e.1 := fun k => hp1n (k ▸ by simp [B])
      have z1v : p.1 ≠ e.2 := fun k => hp1n (k ▸ by simp [B])
      have z2u : p.2 ≠ e.1 := fun k => hp2n (k ▸ by simp [B])
      have z2v : p.2 ≠ e.2 := fun k => hp2n (k ▸ by simp [B])
      have oc1 : OnCircleOfRadius {e.1, e.2, p.1} (c (insert p.1 B)) := by
        have s : ({e.1, e.2, p.1} : Finset ℝ²) ⊆ X := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
        have c3 : ({e.1, e.2, p.1} : Finset ℝ²).card = 3 := card_eq_three.mpr ⟨e.1, e.2, p.1, ene, z1u.symm, z1v.symm, rfl⟩
        have eq : insert p.1 B = {e.1, e.2, p.1} := by ext z; simp only [B, mem_insert, mem_singleton]; tauto
        rw [eq]
        exact (track _ s c3 (c {e.1, e.2, p.1})).mp rfl
      have oc2 : OnCircleOfRadius {e.1, e.2, p.2} (c (insert p.1 B)) := by
        have s : ({e.1, e.2, p.2} : Finset ℝ²) ⊆ X := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
        have c3 : ({e.1, e.2, p.2} : Finset ℝ²).card = 3 := card_eq_three.mpr ⟨e.1, e.2, p.2, ene, z2u.symm, z2v.symm, rfl⟩
        have eq : insert p.2 B = {e.1, e.2, p.2} := by ext z; simp only [B, mem_insert, mem_singleton]; tauto
        rw [← pcol, eq]
        exact (track _ s c3 (c {e.1, e.2, p.2})).mp rfl
      have ho := circle_obtuse_of_pairs X gp huX hvX hp1X hp2X ene z1u z1v z2u z2v pne.symm
        (hcr p.1 hp1X z1u z1v) (hcr p.2 hp2X z2u z2v) oc1 oc2
      rcases ho with h1 | h2
      · exact mem_union_left _ (mem_filter.mpr ⟨hp, mem_filter.mpr ⟨hp1, h1⟩⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hp, mem_filter.mpr ⟨hp2, h2⟩⟩)
    have fst_inj : ∀ p1 ∈ P_B, ∀ p2 ∈ P_B, p1.1 = p2.1 → p1 = p2 := by
      intro p1 hp1 p2 hp2 heq
      by_contra hne
      obtain ⟨hp1P, p1ne, p1c⟩ := mem_filter.mp hp1
      obtain ⟨hp2P, p2ne, p2c⟩ := mem_filter.mp hp2
      obtain ⟨hp11, hp12⟩ := mem_product.mp hp1P
      obtain ⟨hp21, hp22⟩ := mem_product.mp hp2P
      have p12ne : p1.2 ≠ p2.2 := fun k => hne (Prod.ext heq k)
      have sub3 : ({p1.1, p1.2, p2.2} : Finset ℝ²) ⊆
          (X \ B).filter (fun z => c (insert z B) = c (insert p1.1 B)) := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨hp11, rfl⟩
        · exact mem_filter.mpr ⟨hp12, p1c⟩
        · exact mem_filter.mpr ⟨hp22, by rw [← heq] at p2c; exact p2c⟩
      have c3 := card_le_card sub3
      rw [card_eq_three.mpr ⟨p1.1, p1.2, p2.2, p1ne.symm, (heq ▸ p2ne.symm), p12ne, rfl⟩] at c3
      have := edges B BX B2 (c (insert p1.1 B))
      omega
    have snd_inj : ∀ p1 ∈ P_B, ∀ p2 ∈ P_B, p1.2 = p2.2 → p1 = p2 := by
      intro p1 hp1 p2 hp2 heq
      by_contra hne
      obtain ⟨hp1P, p1ne, p1c⟩ := mem_filter.mp hp1
      obtain ⟨hp2P, p2ne, p2c⟩ := mem_filter.mp hp2
      obtain ⟨hp11, hp12⟩ := mem_product.mp hp1P
      obtain ⟨hp21, hp22⟩ := mem_product.mp hp2P
      have p12ne : p1.1 ≠ p2.1 := fun k => hne (Prod.ext k heq)
      have sub3 : ({p1.2, p1.1, p2.1} : Finset ℝ²) ⊆
          (X \ B).filter (fun z => c (insert z B) = c (insert p1.2 B)) := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨hp12, rfl⟩
        · exact mem_filter.mpr ⟨hp11, p1c.symm⟩
        · exact mem_filter.mpr ⟨hp21, by rw [heq]; exact p2c.symm⟩
      have c3 := card_le_card sub3
      rw [card_eq_three.mpr ⟨p1.2, p1.1, p2.1, p1ne, (heq ▸ p2ne), p12ne, rfl⟩] at c3
      have := edges B BX B2 (c (insert p1.2 B))
      omega
    have b1 : (P_B.filter (fun p => p.1 ∈ obtuse e.1 e.2)).card ≤ (obtuse e.1 e.2).card := by
      apply card_le_card_of_injOn Prod.fst
      · intro p hp; exact (mem_filter.mp hp).2
      · intro p1 hp1 p2 hp2; exact fst_inj p1 (mem_filter.mp hp1).1 p2 (mem_filter.mp hp2).1
    have b2 : (P_B.filter (fun p => p.2 ∈ obtuse e.1 e.2)).card ≤ (obtuse e.1 e.2).card := by
      apply card_le_card_of_injOn Prod.snd
      · intro p hp; exact (mem_filter.mp hp).2
      · intro p1 hp1 p2 hp2; exact snd_inj p1 (mem_filter.mp hp1).1 p2 (mem_filter.mp hp2).1
    exact (card_le_card sub_img).trans (card_image_le.trans ((card_le_card splitP).trans ((card_union_le _ _).trans (by omega))))
  have nonhull_le3 : ∀ z ∈ X, (∀ w ∈ X, (z, w) ∉ H_dir) →
      (H_dir.filter (fun e => z ≠ e.1 ∧ z ≠ e.2 ∧
        (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)).card ≤ 3 := by
    intro z hz _
    let Oz := H_dir.filter (fun e => z ≠ e.1 ∧ z ≠ e.2 ∧
      (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)
    change Oz.card ≤ 3
    by_cases hne : Oz.Nonempty
    · obtain ⟨e₁, he1⟩ := hne
      have he1H := (mem_filter.mp he1).1
      obtain ⟨he1P, ne1, cr1⟩ := mem_filter.mp he1H
      obtain ⟨hu1X, hv1X⟩ := mem_product.mp he1P
      obtain ⟨zu1, zv1, obt1⟩ := (mem_filter.mp he1).2
      let q₁ : ℝ² := e₁.1 - z
      let q₂ : ℝ² := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -q₁ 1 else q₁ 0)
      have hq1_nz : q₁ 0 ^ 2 + q₁ 1 ^ 2 ≠ 0 := by
        intro h0
        have hz0 : e₁.1 0 = z 0 := by
          have : q₁ 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (q₁ 1)])
          change e₁.1 0 - z 0 = 0 at this; linarith
        have hz1 : e₁.1 1 = z 1 := by
          have : q₁ 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (q₁ 0)])
          change e₁.1 1 - z 1 = 0 at this; linarith
        exact zu1 (by ext i; fin_cases i; exact hz0.symm; exact hz1.symm)
      let rays : Finset ℝ² := {q₂, -q₁, -q₂}
      have inj_on : ∃ f : (ℝ² × ℝ²) → ℝ², (∀ e ∈ Oz, f e ∈ rays) ∧ Set.InjOn f ↑Oz := by
        let hit (e : ℝ² × ℝ²) (q : ℝ²) :=
          0 < (e.1 0 - z 0) * q 1 - (e.1 1 - z 1) * q 0 ∧ 0 < q 0 * (e.2 1 - z 1) - q 1 * (e.2 0 - z 0)
        have each_hits : ∀ e ∈ Oz, ∃ q ∈ rays, hit e q := by
          intro e he
          have hsec := sector_hits_four_rays (e.1 - z) (e.2 - z) q₁ hq1_nz (by
            have hob := (mem_filter.mp he).2.2.2
            simp only [PiLp.sub_apply]; linarith)
          change hit e q₁ ∨ hit e q₂ ∨ hit e (-q₁) ∨ hit e (-q₂) at hsec
          rcases hsec with k1 | k2 | k3 | k4
          · exfalso
            have heH := (mem_filter.mp he).1
            obtain ⟨heP, ne, cr⟩ := mem_filter.mp heH
            obtain ⟨huX, hvX⟩ := mem_product.mp heP
            obtain ⟨zu, zv, _⟩ := (mem_filter.mp he).2
            have nee : e₁ ≠ e := by
              intro h_eq; subst h_eq
              dsimp only [hit] at k1
              simp only [q₁, PiLp.sub_apply] at k1
              linarith [k1.1]
            have nrev : ¬ (e.1 = e₁.2 ∧ e.2 = e₁.1) := by
              rintro ⟨a, b⟩
              exact not_rev_H e₁ he1H (by convert heH using 1; exact Prod.ext a.symm b.symm)
            exact edge_ray_not_u1 X gp z e₁.1 e₁.2 e.1 e.2 hu1X hv1X huX hvX hz ne1 ne nee nrev
              zu1 zv1 zu zv cr1 cr k1.1 k1.2
          · exact ⟨q₂, by simp [rays], k2⟩
          · exact ⟨-q₁, by simp [rays], k3⟩
          · exact ⟨-q₂, by simp [rays], k4⟩
        refine ⟨fun e => if h : e ∈ Oz then Classical.choose (each_hits e h) else 0, ?_, ?_⟩
        · intro e he
          simp only [dif_pos he]
          exact (Classical.choose_spec (each_hits e he)).1
        · intro eA heA' eB heB' hfeq
          have heA : eA ∈ Oz := Finset.mem_coe.mp heA'
          have heB : eB ∈ Oz := Finset.mem_coe.mp heB'
          by_contra hneAB
          have hfAB : Classical.choose (each_hits eA heA) = Classical.choose (each_hits eB heB) := by
            simpa only [dif_pos heA, dif_pos heB] using hfeq
          have kA := (Classical.choose_spec (each_hits eA heA)).2
          have kB := (Classical.choose_spec (each_hits eB heB)).2
          rw [← hfAB] at kB
          have hHA := (mem_filter.mp heA).1
          have hHB := (mem_filter.mp heB).1
          obtain ⟨hPA, neA, crA⟩ := mem_filter.mp hHA
          obtain ⟨hPB, neB, crB⟩ := mem_filter.mp hHB
          obtain ⟨huA, hvA⟩ := mem_product.mp hPA
          obtain ⟨huB, hvB⟩ := mem_product.mp hPB
          obtain ⟨zuA, zvA, _⟩ := (mem_filter.mp heA).2
          obtain ⟨zuB, zvB, _⟩ := (mem_filter.mp heB).2
          have nrev : ¬ (eB.1 = eA.2 ∧ eB.2 = eA.1) := by
            rintro ⟨a, b⟩
            exact not_rev_H eA hHA (by convert hHB using 1; exact Prod.ext a.symm b.symm)
          exact edge_ray_disjoint X gp z eA.1 eA.2 eB.1 eB.2 (Classical.choose (each_hits eA heA))
            huA hvA huB hvB hz neA neB hneAB nrev zuA zvA zuB zvB crA crB kA.1 kA.2 kB.1 kB.2
      obtain ⟨f, hfmem, hfinj⟩ := inj_on
      exact (card_le_card_of_injOn f hfmem hfinj).trans card_le_three
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega
  have hull_has_in : ∀ u ∈ X, (∃ w_out ∈ X, (u, w_out) ∈ H_dir) → ∃ w_in ∈ X, (w_in, u) ∈ H_dir := by
    intro u hu ⟨w_out, hw_out, hout⟩
    obtain ⟨_, uwo, hcr_out⟩ := mem_filter.mp hout
    let S := (X.erase u).erase w_out
    have Sne : S.Nonempty := by
      have hcS : S.card = 35 := by
        dsimp only [S]
        rw [card_erase_of_mem (mem_erase.mpr ⟨uwo.symm, hw_out⟩), card_erase_of_mem hu, hX]
      exact card_pos.mp (hcS ▸ by decide)
    let q : ℝ² := w_out - u
    let key (p : ℝ²) : ℝ := ((p 0 - u 0) * q 0 + (p 1 - u 1) * q 1) / (q 0 * (p 1 - u 1) - q 1 * (p 0 - u 0))
    obtain ⟨w_in, hw_inS, hw_min⟩ := S.exists_min_image key Sne
    have hw_inE := erase_subset _ _ hw_inS
    have win_ne_wout : w_in ≠ w_out := (mem_erase.mp hw_inS).1
    have hw_inX := erase_subset _ _ hw_inE
    have win_ne_u : w_in ≠ u := (mem_erase.mp hw_inE).1
    refine ⟨w_in, hw_inX, mem_filter.mpr ⟨mem_product.mpr ⟨hw_inX, hu⟩, win_ne_u, fun p hp pwin pu => ?_⟩⟩
    have q_cr_pos : ∀ s ∈ S, 0 < q 0 * (s 1 - u 1) - q 1 * (s 0 - u 0) := by
      intro s hs
      have hsE := erase_subset _ _ hs
      have hcr := hcr_out s (erase_subset _ _ hsE) (mem_erase.mp hsE).1 (mem_erase.mp hs).1
      dsimp only [cr] at hcr
      simpa only [q, PiLp.sub_apply] using hcr
    have hden_win : 0 < q 0 * (w_in 1 - u 1) - q 1 * (w_in 0 - u 0) := q_cr_pos w_in hw_inS
    by_cases hpw : p = w_out
    · rw [hpw]
      have : cr w_in u w_out = q 0 * (w_in 1 - u 1) - q 1 * (w_in 0 - u 0) := by dsimp [cr, q]; ring
      rw [this]; exact hden_win
    · have hpS : p ∈ S := mem_erase.mpr ⟨hpw, mem_erase.mpr ⟨pu, hp⟩⟩
      have hden_p : 0 < q 0 * (p 1 - u 1) - q 1 * (p 0 - u 0) := q_cr_pos p hpS
      have hle := hw_min p hpS
      have hne_key : key w_in ≠ key p := by
        intro heq
        have hq01 : q 0 ^ 2 + q 1 ^ 2 ≠ 0 := by
          intro h0
          have hw0 : w_out 0 = u 0 := by
            have : q 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (q 1)])
            change w_out 0 - u 0 = 0 at this; linarith
          have hw1 : w_out 1 = u 1 := by
            have : q 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (q 0)])
            change w_out 1 - u 1 = 0 at this; linarith
          exact uwo (by ext i; fin_cases i; exact hw0.symm; exact hw1.symm)
        have id_det : ((q 0 ^ 2 + q 1 ^ 2)) * cr w_in u p =
            (q 0 * (p 1 - u 1) - q 1 * (p 0 - u 0)) * (q 0 * (w_in 1 - u 1) - q 1 * (w_in 0 - u 0)) * (key p - key w_in) := by
          dsimp [key, cr]
          field_simp [hden_p.ne', hden_win.ne']
          ring
        have hnz_det := det_ne_zero gp hw_inX hu hp win_ne_u pwin.symm pu.symm
        have : cr w_in u p = 0 := by
          have : (q 0 ^ 2 + q 1 ^ 2) * cr w_in u p = 0 := by rw [id_det, ← heq, sub_self, mul_zero]
          exact (mul_eq_zero.mp this).resolve_left hq01
        apply hnz_det
        dsimp [cr] at this; linarith
      have hlt : key w_in < key p := lt_of_le_of_ne hle hne_key
      have hq01_pos : 0 < q 0 ^ 2 + q 1 ^ 2 := by
        rcases ne_or_eq (q 0) 0 with h | h
        · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
        · have h1 : q 1 ≠ 0 := fun k => by
            have hw0 : w_out 0 = u 0 := by change w_out 0 - u 0 = 0 at h; linarith
            have hw1 : w_out 1 = u 1 := by change w_out 1 - u 1 = 0 at k; linarith
            exact uwo (by ext i; fin_cases i; exact hw0.symm; exact hw1.symm)
          exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
      have id_det : (q 0 ^ 2 + q 1 ^ 2) * cr w_in u p =
          (q 0 * (p 1 - u 1) - q 1 * (p 0 - u 0)) * (q 0 * (w_in 1 - u 1) - q 1 * (w_in 0 - u 0)) * (key p - key w_in) := by
        dsimp [key, cr]
        field_simp [hden_p.ne', hden_win.ne']
        ring
      have prod_pos : 0 < (q 0 ^ 2 + q 1 ^ 2) * cr w_in u p := by
        rw [id_det]
        exact mul_pos (mul_pos hden_p hden_win) (sub_pos.mpr hlt)
      nlinarith
  have hull_le1 : ∀ z ∈ X, (∃ w_out ∈ X, (z, w_out) ∈ H_dir) →
      (H_dir.filter (fun e => z ≠ e.1 ∧ z ≠ e.2 ∧
        (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)).card ≤ 1 := by
    intro z hz ⟨w_out, hw_out, hout⟩
    obtain ⟨w_in, hw_in, hin⟩ := hull_has_in z hz ⟨w_out, hw_out, hout⟩
    obtain ⟨_, zwo, hcr_out⟩ := mem_filter.mp hout
    obtain ⟨_, wizu, hcr_in⟩ := mem_filter.mp hin
    let Oz := H_dir.filter (fun e => z ≠ e.1 ∧ z ≠ e.2 ∧
      (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)
    change Oz.card ≤ 1
    apply card_le_one.mpr
    intro e₁ he1 e₂ he2
    by_contra hne
    have hH1 := (mem_filter.mp he1).1
    have hH2 := (mem_filter.mp he2).1
    obtain ⟨hP1, ne1, cr1⟩ := mem_filter.mp hH1
    obtain ⟨hP2, ne2, cr2⟩ := mem_filter.mp hH2
    obtain ⟨hu1X, hv1X⟩ := mem_product.mp hP1
    obtain ⟨hu2X, hv2X⟩ := mem_product.mp hP2
    obtain ⟨zu1, zv1, obt1⟩ := (mem_filter.mp he1).2
    obtain ⟨zu2, zv2, obt2⟩ := (mem_filter.mp he2).2
    let q₀ : ℝ² := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -(w_out 1 - z 1) else w_out 0 - z 0)
    have hq0_0 : q₀ 0 = -(w_out 1 - z 1) := by simp [q₀]
    have hq0_1 : q₀ 1 = w_out 0 - z 0 := by simp [q₀]
    have hits_q0 (e : ℝ² × ℝ²) (heH : e ∈ H_dir) (zu : z ≠ e.1) (zv : z ≠ e.2)
        (obt : (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0) :
        0 < (e.1 0 - z 0) * q₀ 1 - (e.1 1 - z 1) * q₀ 0 ∧
        0 < q₀ 0 * (e.2 1 - z 1) - q₀ 1 * (e.2 0 - z 0) := by
      obtain ⟨hPe, nee, _⟩ := mem_filter.mp heH
      obtain ⟨huX, hvX⟩ := mem_product.mp hPe
      let ax := (e.1 0 - z 0) * (w_out 0 - z 0) + (e.1 1 - z 1) * (w_out 1 - z 1)
      let ay := (w_out 0 - z 0) * (e.1 1 - z 1) - (w_out 1 - z 1) * (e.1 0 - z 0)
      let bx := (e.2 0 - z 0) * (w_out 0 - z 0) + (e.2 1 - z 1) * (w_out 1 - z 1)
      let by_ := (w_out 0 - z 0) * (e.2 1 - z 1) - (w_out 1 - z 1) * (e.2 0 - z 0)
      have hay : 0 ≤ ay := by
        by_cases k : e.1 = w_out
        · dsimp only [ay]; rw [k]; ring_nf; exact le_refl _
        · exact (hcr_out e.1 huX zu.symm k).le
      have hby : 0 ≤ by_ := by
        by_cases k : e.2 = w_out
        · dsimp only [by_]; rw [k]; ring_nf; exact le_refl _
        · exact (hcr_out e.2 hvX zv.symm k).le
      have hcros : (e.1 0 - z 0) * (e.2 1 - z 1) - (e.1 1 - z 1) * (e.2 0 - z 0) =
          cr e.1 e.2 z := by dsimp [cr]; ring
      have hcros_pos : 0 < (e.1 0 - z 0) * (e.2 1 - z 1) - (e.1 1 - z 1) * (e.2 0 - z 0) := by
        rw [hcros]; exact (mem_filter.mp heH).2.2 z hz zu zv
      have hq_nz : 0 < (w_out 0 - z 0) ^ 2 + (w_out 1 - z 1) ^ 2 := by
        rcases ne_or_eq (w_out 0 - z 0) 0 with h | h
        · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
        · have h1 : w_out 1 - z 1 ≠ 0 := fun k => by
            have hw0 : w_out 0 = z 0 := by linarith only [h]
            have hw1 : w_out 1 = z 1 := by linarith only [k]
            exact zwo (by ext i; fin_cases i; exact hw0.symm; exact hw1.symm)
          exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
      have id1 : ((w_out 0 - z 0) ^ 2 + (w_out 1 - z 1) ^ 2) *
          ((e.1 0 - z 0) * (e.2 1 - z 1) - (e.1 1 - z 1) * (e.2 0 - z 0)) =
          ax * by_ - ay * bx := by dsimp [ax, ay, bx, by_]; ring
      have id2 : ((w_out 0 - z 0) ^ 2 + (w_out 1 - z 1) ^ 2) *
          ((z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1)) =
          ax * bx + ay * by_ := by dsimp [ax, ay, bx, by_]; ring
      have hcross_p : 0 < ax * by_ - ay * bx := by rw [← id1]; exact mul_pos hq_nz hcros_pos
      have hdot_n : ax * bx + ay * by_ < 0 := by rw [← id2]; exact mul_neg_of_pos_of_neg hq_nz obt
      have hax : 0 < ax := by
        by_contra hax_le; push Not at hax_le
        have hbx_neg : bx < 0 := by
          by_contra hbx_ge; push Not at hbx_ge
          have h_aybx : 0 ≤ ay * bx := mul_nonneg hay hbx_ge
          have h_axby : ax * by_ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hax_le hby
          linarith only [h_aybx, h_axby, hcross_p]
        have h_axbx : 0 ≤ ax * bx := mul_nonneg_of_nonpos_of_nonpos hax_le hbx_neg.le
        have h_ayby : 0 ≤ ay * by_ := mul_nonneg hay hby
        linarith only [h_axbx, h_ayby, hdot_n]
      have hbx : bx < 0 := by
        by_contra hbx_ge; push Not at hbx_ge
        have h_axbx : 0 ≤ ax * bx := mul_nonneg hax.le hbx_ge
        have h_ayby : 0 ≤ ay * by_ := mul_nonneg hay hby
        linarith only [h_axbx, h_ayby, hdot_n]
      rw [hq0_0, hq0_1]
      exact ⟨by dsimp [ax] at hax; linarith only [hax], by dsimp [bx] at hbx; linarith only [hbx]⟩
    have k1 := hits_q0 e₁ hH1 zu1 zv1 obt1
    have k2 := hits_q0 e₂ hH2 zu2 zv2 obt2
    have nrev : ¬ (e₂.1 = e₁.2 ∧ e₂.2 = e₁.1) := by
      rintro ⟨a, b⟩
      exact not_rev_H e₁ hH1 (by convert hH2 using 1; exact Prod.ext a.symm b.symm)
    exact edge_ray_disjoint X gp z e₁.1 e₁.2 e₂.1 e₂.2 q₀ hu1X hv1X hu2X hv2X hz ne1 ne2 hne nrev
      zu1 zv1 zu2 zv2 cr1 cr2 k1.1 k1.2 k2.1 k2.2
  let H_verts := H_dir.image Prod.fst
  have hv_inj : H_verts.card = H_dir.card := by
    apply card_image_of_injOn
    intro e₁ he1 e₂ he2 hfeq
    by_contra hne
    have vne : e₁.2 ≠ e₂.2 := fun k => hne (Prod.ext hfeq k)
    have h1 := (mem_filter.mp he1).2.2 e₂.2 (mem_product.mp (mem_filter.mp he2).1).2
      (hfeq ▸ (mem_filter.mp he2).2.1.symm) vne.symm
    have h2 := (mem_filter.mp he2).2.2 e₁.2 (mem_product.mp (mem_filter.mp he1).1).2
      (hfeq.symm ▸ (mem_filter.mp he1).2.1.symm) vne
    have hneg : cr e₂.1 e₂.2 e₁.2 = -cr e₁.1 e₁.2 e₂.2 := by
      dsimp [cr]; rw [← hfeq]; ring
    linarith
  have sum_obtuse : ∑ e ∈ H_dir, (obtuse e.1 e.2).card ≤ 111 - 2 * H_dir.card := by
    have ex := exchange H_dir X (fun e z => z ∉ ({e.1, e.2} : Finset ℝ²) ∧
      (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)
    have lhs_eq : ∑ e ∈ H_dir, (obtuse e.1 e.2).card =
        ∑ e ∈ H_dir, (X.filter (fun z => z ∉ ({e.1, e.2} : Finset ℝ²) ∧
          (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)).card := by
      apply sum_congr rfl; intro e _
      congr 1; ext z; simp only [obtuse, mem_filter, mem_sdiff]; tauto
    have rhs_eq : ∑ z ∈ X, (H_dir.filter (fun e => z ∉ ({e.1, e.2} : Finset ℝ²) ∧
          (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)).card =
        ∑ z ∈ X, (H_dir.filter (fun e => z ≠ e.1 ∧ z ≠ e.2 ∧
          (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)).card := by
      apply sum_congr rfl; intro z _
      congr 1; ext e; simp only [mem_filter, mem_insert, mem_singleton, not_or]; tauto
    rw [lhs_eq, ex, rhs_eq]
    have hv_sub : H_verts ⊆ X := by
      intro u hu; obtain ⟨e, he, rfl⟩ := mem_image.mp hu
      exact (mem_product.mp (mem_filter.mp he).1).1
    have splitX : (∑ z ∈ X, (H_dir.filter (fun e => z ≠ e.1 ∧ z ≠ e.2 ∧
          (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)).card) =
        (∑ z ∈ H_verts, (H_dir.filter (fun e => z ≠ e.1 ∧ z ≠ e.2 ∧
          (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)).card) +
        ∑ z ∈ X \ H_verts, (H_dir.filter (fun e => z ≠ e.1 ∧ z ≠ e.2 ∧
          (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)).card := by
      rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hv_sub]
    rw [splitX]
    have b_in : ∑ z ∈ H_verts, (H_dir.filter (fun e => z ≠ e.1 ∧ z ≠ e.2 ∧
          (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)).card ≤ H_verts.card := by
      calc _ ≤ ∑ _z ∈ H_verts, 1 := sum_le_sum fun z hz => by
            obtain ⟨e, he, rfl⟩ := mem_image.mp hz
            exact hull_le1 e.1 (hv_sub hz) ⟨e.2, (mem_product.mp (mem_filter.mp he).1).2, he⟩
        _ = H_verts.card := by rw [sum_const, smul_eq_mul, mul_one]
    have b_out : ∑ z ∈ X \ H_verts, (H_dir.filter (fun e => z ≠ e.1 ∧ z ≠ e.2 ∧
          (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)).card ≤ 3 * (X \ H_verts).card := by
      calc _ ≤ ∑ _z ∈ X \ H_verts, 3 := sum_le_sum fun z hz => by
            obtain ⟨hzX, hznot⟩ := mem_sdiff.mp hz
            exact nonhull_le3 z hzX (fun w _ hzw => hznot (mem_image.mpr ⟨(z, w), hzw, rfl⟩))
        _ = 3 * (X \ H_verts).card := by rw [sum_const, smul_eq_mul, mul_comm]
    rw [card_sdiff_of_subset hv_sub, hX, hv_inj] at b_out
    rw [hv_inj] at b_in
    have hHle : H_dir.card ≤ 37 := by rw [← hv_inj, ← hX]; exact card_le_card hv_sub
    omega
  have map_H : ∃ H_edges ⊆ X.powersetCard 2, H_edges.card = H_dir.card ∧
      ∑ B ∈ H_edges, (A_set.filter (fun x => x.1 ∩ x.2 = B)).card ≤ 2 * (111 - 2 * H_dir.card) := by
    let f (e : ℝ² × ℝ²) : Finset ℝ² := {e.1, e.2}
    have hf_sub : H_dir.image f ⊆ X.powersetCard 2 := by
      intro B hB; obtain ⟨e, he, rfl⟩ := mem_image.mp hB
      obtain ⟨h1, h2⟩ := mem_product.mp (mem_filter.mp he).1
      exact mem_powersetCard.mpr ⟨insert_subset h1 (singleton_subset_iff.mpr h2), card_pair (mem_filter.mp he).2.1⟩
    have hf_inj : Set.InjOn f ↑H_dir := by
      intro e₁ he1 e₂ he2 hfeq
      by_contra hne
      have eq2 : ({e₁.1, e₁.2} : Finset ℝ²) = {e₂.1, e₂.2} := hfeq
      have mem1 : e₁.1 ∈ ({e₂.1, e₂.2} : Finset ℝ²) := by rw [← eq2]; simp
      have mem2 : e₁.2 ∈ ({e₂.1, e₂.2} : Finset ℝ²) := by rw [← eq2]; simp
      rcases mem_insert.mp mem1 with h1 | h1 <;> rcases mem_insert.mp mem2 with h2 | h2
      · exact (mem_filter.mp he1).2.1 (h1.trans h2.symm)
      · exact hne (Prod.ext h1 (mem_singleton.mp h2))
      · exact not_rev_H e₁ (Finset.mem_coe.mp he1)
          (by rw [show (e₁.2, e₁.1) = e₂ from Prod.ext h2 (mem_singleton.mp h1)]; exact Finset.mem_coe.mp he2)
      · exact (mem_filter.mp he1).2.1 ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm)
    refine ⟨H_dir.image f, hf_sub, card_image_of_injOn hf_inj, ?_⟩
    rw [sum_image (fun e₁ he1 e₂ he2 => hf_inj he1 he2)]
    calc ∑ e ∈ H_dir, (A_set.filter (fun x => x.1 ∩ x.2 = f e)).card
        ≤ ∑ e ∈ H_dir, 2 * (obtuse e.1 e.2).card := sum_le_sum pair_to_obtuse
      _ = 2 * ∑ e ∈ H_dir, (obtuse e.1 e.2).card := by rw [← mul_sum]
      _ ≤ 2 * (111 - 2 * H_dir.card) := Nat.mul_le_mul_left 2 sum_obtuse
  obtain ⟨H_edges, hHsub, hHcard, hHsum⟩ := map_H
  have perB_ub : ∀ B ∈ X.powersetCard 2, (A_set.filter (fun x => x.1 ∩ x.2 = B)).card ≤ 34 := by
    intro B hB
    obtain ⟨BX, B2⟩ := mem_powersetCard.mp hB
    let P_B := ((X \ B) ×ˢ (X \ B)).filter (fun p => p.2 ≠ p.1 ∧ c (insert p.2 B) = c (insert p.1 B))
    let S := (X \ B).filter (fun z => ∃ w ∈ X \ B, w ≠ z ∧ c (insert w B) = c (insert z B))
    have sub_img : A_set.filter (fun x => x.1 ∩ x.2 = B) ⊆
        P_B.image (fun p => (insert p.1 B, insert p.2 B)) := by
      intro x hx
      obtain ⟨hxA, hxint⟩ := mem_filter.mp hx
      obtain ⟨hxP, xne, xcol, _⟩ := mem_filter.mp hxA
      obtain ⟨hx1, hx2⟩ := mem_product.mp hxP
      have c1 : (x.1 \ B).card = 1 := by rw [card_sdiff_of_subset (hxint ▸ inter_subset_left), (mem_powersetCard.mp hx1).2, B2]
      have c2 : (x.2 \ B).card = 1 := by rw [card_sdiff_of_subset (hxint ▸ inter_subset_right), (mem_powersetCard.mp hx2).2, B2]
      obtain ⟨z1, hz1⟩ := card_eq_one.mp c1
      obtain ⟨z2, hz2⟩ := card_eq_one.mp c2
      have z1m : z1 ∈ x.1 \ B := hz1 ▸ mem_singleton_self z1
      have z2m : z2 ∈ x.2 \ B := hz2 ▸ mem_singleton_self z2
      have z1XB : z1 ∈ X \ B := mem_sdiff.mpr ⟨(mem_powersetCard.mp hx1).1 (mem_sdiff.mp z1m).1, (mem_sdiff.mp z1m).2⟩
      have z2XB : z2 ∈ X \ B := mem_sdiff.mpr ⟨(mem_powersetCard.mp hx2).1 (mem_sdiff.mp z2m).1, (mem_sdiff.mp z2m).2⟩
      have eq1 : insert z1 B = x.1 := by
        ext t; simp only [mem_insert]
        constructor
        · rintro (rfl | tB); exact (mem_sdiff.mp z1m).1; exact (hxint ▸ inter_subset_left) tB
        · intro tx; by_cases tB : t ∈ B; right; exact tB
          left; have : t ∈ x.1 \ B := mem_sdiff.mpr ⟨tx, tB⟩; rw [hz1, mem_singleton] at this; exact this
      have eq2 : insert z2 B = x.2 := by
        ext t; simp only [mem_insert]
        constructor
        · rintro (rfl | tB); exact (mem_sdiff.mp z2m).1; exact (hxint ▸ inter_subset_right) tB
        · intro tx; by_cases tB : t ∈ B; right; exact tB
          left; have : t ∈ x.2 \ B := mem_sdiff.mpr ⟨tx, tB⟩; rw [hz2, mem_singleton] at this; exact this
      exact mem_image.mpr ⟨(z1, z2), mem_filter.mpr ⟨mem_product.mpr ⟨z1XB, z2XB⟩,
        fun k => xne (by have k' : z2 = z1 := k; rw [← eq1, ← eq2, k']), by rw [eq1, eq2]; exact xcol⟩, Prod.ext eq1 eq2⟩
    have inj : P_B.card ≤ S.card := by
      apply card_le_card_of_injOn Prod.fst
      · intro p hp
        obtain ⟨hpP, pne, pcol⟩ := mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := mem_product.mp hpP
        exact mem_filter.mpr ⟨hp1, p.2, hp2, pne, pcol⟩
      · intro p1 hp1 p2 hp2 heq
        by_contra hne
        obtain ⟨hp1P, p1ne, p1c⟩ := mem_filter.mp hp1
        obtain ⟨hp2P, p2ne, p2c⟩ := mem_filter.mp hp2
        obtain ⟨hp11, hp12⟩ := mem_product.mp hp1P
        obtain ⟨hp21, hp22⟩ := mem_product.mp hp2P
        have sub3 : ({p1.1, p1.2, p2.2} : Finset ℝ²) ⊆
            (X \ B).filter (fun z => c (insert z B) = c (insert p1.1 B)) := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨hp11, rfl⟩
          · exact mem_filter.mpr ⟨hp12, p1c⟩
          · exact mem_filter.mpr ⟨hp22, by rw [← heq] at p2c; exact p2c⟩
        have c3 := card_le_card sub3
        rw [card_eq_three.mpr ⟨p1.1, p1.2, p2.2, p1ne.symm, (heq ▸ p2ne.symm), fun k => hne (Prod.ext heq k), rfl⟩] at c3
        have := edges B BX B2 (c (insert p1.1 B))
        omega
    have S_even : 2 ∣ S.card := by
      let R := S.image (fun z => c (insert z B))
      have S_part : S = R.biUnion (fun r => S.filter (fun z => c (insert z B) = r)) := by
        ext z; simp only [R, mem_biUnion, mem_image, mem_filter]
        exact ⟨fun hz => ⟨c (insert z B), ⟨z, hz, rfl⟩, hz, rfl⟩, fun ⟨_, _, hz, _⟩ => hz⟩
      have each2 : ∀ r ∈ R, (S.filter (fun z => c (insert z B) = r)).card = 2 := by
        intro r hr
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hr
        obtain ⟨hzXB, w, hwXB, wz, wcol⟩ := mem_filter.mp hz
        have hwS : w ∈ S := mem_filter.mpr ⟨hwXB, z, hzXB, wz.symm, wcol.symm⟩
        have sub2 : ({z, w} : Finset ℝ²) ⊆ S.filter (fun t => c (insert t B) = c (insert z B)) := by
          intro t ht; rcases mem_insert.mp ht with rfl | ht
          · exact mem_filter.mpr ⟨hz, rfl⟩
          · rw [mem_singleton.mp ht]; exact mem_filter.mpr ⟨hwS, wcol⟩
        have le2 := (card_le_card (filter_subset_filter (fun t => c (insert t B) = c (insert z B))
          (show S ⊆ X \ B from filter_subset (fun z => ∃ w ∈ X \ B, w ≠ z ∧ c (insert w B) = c (insert z B)) (X \ B)))).trans
          (edges B BX B2 (c (insert z B)))
        have ge2 := card_le_card sub2
        rw [card_pair wz.symm] at ge2
        omega
      rw [S_part, card_biUnion]
      · rw [sum_congr rfl each2, sum_const, smul_eq_mul]; exact dvd_mul_left 2 _
      · intro r1 _ r2 _ hne; dsimp only [Function.onFun]; rw [disjoint_left]; intro z h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have Sle : S.card ≤ 35 := (card_le_card (filter_subset _ _)).trans (by rw [card_sdiff_of_subset BX, hX, B2])
    obtain ⟨k, hk⟩ := S_even
    exact (card_le_card sub_img).trans (card_image_le.trans (inj.trans (by omega)))
  have partA : A_set.card = ∑ B ∈ X.powersetCard 2, (A_set.filter (fun x => x.1 ∩ x.2 = B)).card := by
    have eqU : A_set = (X.powersetCard 2).biUnion (fun B => A_set.filter (fun x => x.1 ∩ x.2 = B)) := by
      ext x; simp only [mem_biUnion, mem_filter, mem_powersetCard, A_set]
      constructor
      · intro hx
        have ⟨hxP, _, _, hi2⟩ := hx
        exact ⟨x.1 ∩ x.2, ⟨inter_subset_left.trans (mem_powersetCard.mp (mem_product.mp hxP).1).1, hi2⟩, hx, rfl⟩
      · rintro ⟨_, _, hx, _⟩; exact hx
    nth_rw 1 [eqU]
    rw [card_biUnion]
    intro B1 _ B2 _ hne; dsimp only [Function.onFun]; rw [disjoint_left]; intro x h1 h2
    exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have c2 : (X.powersetCard 2).card = 666 := by rw [card_powersetCard, hX]; decide
  have def_sum : 22644 - A_set.card = ∑ B ∈ X.powersetCard 2, (34 - (A_set.filter (fun x => x.1 ∩ x.2 = B)).card) := by
    have s := sum_le_sum perB_ub
    have tot34 : ∑ _B ∈ X.powersetCard 2, 34 = 22644 := by rw [sum_const, c2, smul_eq_mul]
    rw [← partA, tot34] at s
    have h_add : ∑ B ∈ X.powersetCard 2, (A_set.filter (fun x => x.1 ∩ x.2 = B)).card +
        ∑ B ∈ X.powersetCard 2, (34 - (A_set.filter (fun x => x.1 ∩ x.2 = B)).card) = 22644 := by
      rw [← sum_add_distrib]
      have each : ∀ B ∈ X.powersetCard 2, (A_set.filter (fun x => x.1 ∩ x.2 = B)).card +
          (34 - (A_set.filter (fun x => x.1 ∩ x.2 = B)).card) = 34 := by
        intro B hB; have := perB_ub B hB; omega
      rw [sum_congr rfl each, sum_const, c2, smul_eq_mul]
    omega
  have sub_sum := sum_le_sum_of_subset (f := fun B => 34 - (A_set.filter (fun x => x.1 ∩ x.2 = B)).card) hHsub
  have split_H : ∑ B ∈ H_edges, (A_set.filter (fun x => x.1 ∩ x.2 = B)).card +
      ∑ B ∈ H_edges, (34 - (A_set.filter (fun x => x.1 ∩ x.2 = B)).card) = 34 * H_dir.card := by
    rw [← sum_add_distrib]
    have each : ∀ B ∈ H_edges, (A_set.filter (fun x => x.1 ∩ x.2 = B)).card +
        (34 - (A_set.filter (fun x => x.1 ∩ x.2 = B)).card) = 34 := by
      intro B hB; have := perB_ub B (hHsub hB); omega
    rw [sum_congr rfl each, sum_const, hHcard, smul_eq_mul, mul_comm]
  rw [← def_sum] at sub_sum
  have Hle37 : H_dir.card ≤ 37 := by
    rw [← hv_inj, ← hX]
    exact card_le_card (fun u hu => by obtain ⟨e, he, rfl⟩ := mem_image.mp hu; exact (mem_product.mp (mem_filter.mp he).1).1)
  exact hull_arith H_dir.card _ _ A_set.card hHsum split_H sub_sum Hle37

end OMA.R2H2R1.Hull


/-! Extreme vertices of a finite planar point set have counterclockwise supporting edges. -/
open EuclideanGeometry
open scoped EuclideanGeometry

namespace HullGeometry

def turn (x y z : ℝ²) : ℝ :=
  (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)

private theorem coordinate_form (f : StrongDual ℝ ℝ²) (v : ℝ²) :
    f v = v 0 * f !₂[(1:ℝ),0] + v 1 * f !₂[(0:ℝ),1] := by
  have eq : v = v 0 • (!₂[(1:ℝ),0] : ℝ²) + v 1 • (!₂[(0:ℝ),1] : ℝ²) := by
    ext i
    fin_cases i <;> simp
  calc
    f v = f (v 0 • (!₂[(1:ℝ),0] : ℝ²) + v 1 • (!₂[(0:ℝ),1] : ℝ²)) := congrArg f eq
    _ = _ := by simp

private theorem turn_of_separation (Y : Finset ℝ²) (hy : Y.Nonempty) (x : ℝ²)
    (f : StrongDual ℝ ℝ²) (hp : ∀ z ∈ Y, f x < f z) :
    ∃ y ∈ Y, ∀ z ∈ Y, 0 ≤ turn x y z := by
  let A := f !₂[(1:ℝ),0]
  let B := f !₂[(0:ℝ),1]
  let u := fun z : ℝ² => (z 0 - x 0) * A + (z 1 - x 1) * B
  let v := fun z : ℝ² => (z 1 - x 1) * A - (z 0 - x 0) * B
  have pos (z) (hz : z ∈ Y) : 0 < u z := by
    have h := hp z hz
    rw [coordinate_form f x, coordinate_form f z] at h
    dsimp [u,A,B]
    linarith
  have nonzero : 0 < A ^ 2 + B ^ 2 := by
    obtain ⟨z,hz⟩ := hy
    have hu := pos z hz
    by_contra! he
    have ha : A = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
    have hb : B = 0 := by nlinarith [sq_nonneg B]
    simp [u,ha,hb] at hu
  obtain ⟨y, hym, hmin⟩ := Y.exists_min_image (fun z => v z / u z) hy
  refine ⟨y,hym,fun z hz => ?_⟩
  have h := (div_le_div_iff₀ (pos y hym) (pos z hz)).mp (hmin z hz)
  have eq : (A ^ 2 + B ^ 2) * turn x y z = v z * u y - v y * u z := by
    dsimp [u,v,turn]
    ring
  exact nonneg_of_mul_nonneg_right (eq.symm ▸ sub_nonneg.mpr h) nonzero

theorem supporting_edge (X : Finset ℝ²) {x : ℝ²}
    (hdet : ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → turn x y z ≠ 0)
    (hxm : x ∈ X) (hn : (X.erase x).Nonempty)
    (he : x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²)) :
    ∃ y ∈ X, y ≠ x ∧ ∀ z ∈ X, z ≠ x → z ≠ y → 0 < turn x y z := by
  classical
  obtain ⟨f,u,hfx,hsep⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ _) ((X.erase x).finite_toSet.isClosed_convexHull ℝ) he
  obtain ⟨y,hy,support⟩ := turn_of_separation (X.erase x) hn x f
    (fun z hz => hfx.trans (hsep z (subset_convexHull ℝ _ hz)))
  obtain ⟨hyx, hym⟩ := Finset.mem_erase.mp hy
  refine ⟨y,hym,hyx,fun z hz hzx hzy => ?_⟩
  apply lt_of_le_of_ne (support z (Finset.mem_erase.mpr ⟨hzx,hz⟩))
  intro eq
  exact hdet y hym z hz hyx.symm hzx.symm hzy.symm eq.symm

end HullGeometry


/-! Count the ordered triangle collisions by their unique common base. -/
open Finset Erdos827 EuclideanGeometry
open scoped Classical EuclideanGeometry

namespace HullGeometry

theorem vertex_count_le (X : Finset ℝ²) (hX : 2 ≤ X.card)
    (hdet : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → turn x y z ≠ 0) :
    (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤
      ((X ×ˢ X).filter fun e => e.1 ≠ e.2 ∧
        ∀ z ∈ X, z ≠ e.1 → z ≠ e.2 → 0 < turn e.1 e.2 z).card := by
  classical
  let verts := X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))
  let edges := (X ×ˢ X).filter fun e => e.1 ≠ e.2 ∧ ∀ z ∈ X, z ≠ e.1 → z ≠ e.2 → 0 < turn e.1 e.2 z
  have proj : verts ⊆ edges.image Prod.fst := by
    intro x hx
    obtain ⟨hxX,extreme⟩ := mem_filter.mp hx
    have hc := card_erase_add_one hxX
    obtain ⟨y,hy,hne,left⟩ := supporting_edge X (hdet x hxX) hxX (card_pos.mp (by omega)) extreme
    exact mem_image.mpr ⟨(x,y), mem_filter.mpr ⟨mem_product.mpr ⟨hxX,hy⟩,hne.symm,left⟩,rfl⟩
  exact (card_le_card proj).trans card_image_le

theorem base_deficit (X : Finset ℝ²) (hX : X.card = 37) (c : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r : ℝ, c T = r ↔ OnCircleOfRadius T r) :
    22644 - ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
      (fun p => p.2 ≠ p.1 ∧ c p.2 = c p.1 ∧ (p.1 ∩ p.2).card = 2)).card ≤
    ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun p => p.2 ≠ p.1 ∧
      ∃ r, OnCircleOfRadius p.1 r ∧ OnCircleOfRadius p.2 r)).card) := by
  classical
  let pairs := X.powersetCard 2
  let tris := X.powersetCard 3
  let locals := fun B : Finset ℝ² => (((tris.filter (B ⊆ ·)) ×ˢ (tris.filter (B ⊆ ·))).filter
    (fun p => p.2 ≠ p.1 ∧ ∃ r, OnCircleOfRadius p.1 r ∧ OnCircleOfRadius p.2 r))
  let total := ((tris ×ˢ tris).filter (fun p =>
    p.2 ≠ p.1 ∧ c p.2 = c p.1 ∧ (p.1 ∩ p.2).card = 2))
  have info {B : Finset ℝ²} {p : Finset ℝ² × Finset ℝ²} (hb : B ∈ pairs) (hp : p ∈ locals B) :
      p ∈ total ∧ p.1 ∩ p.2 = B := by
    obtain ⟨hp,ne,r,hr,hs⟩ := mem_filter.mp hp
    obtain ⟨h1,h2⟩ := mem_product.mp hp
    obtain ⟨t1,b1⟩ := mem_filter.mp h1
    obtain ⟨t2,b2⟩ := mem_filter.mp h2
    obtain ⟨sub1,c1⟩ := mem_powersetCard.mp t1
    obtain ⟨sub2,c2⟩ := mem_powersetCard.mp t2
    have cb := (mem_powersetCard.mp hb).2
    have sub : B ⊆ p.1 ∩ p.2 := subset_inter b1 b2
    have small : (p.1 ∩ p.2).card < p.1.card := by
      by_contra! h
      have eq := eq_of_subset_of_card_le inter_subset_left h
      have incl : p.1 ⊆ p.2 := eq ▸ (inter_subset_right : p.1 ∩ p.2 ⊆ p.2)
      exact ne (eq_of_subset_of_card_le incl (by omega)).symm
    have eq := eq_of_subset_of_card_le sub (by omega)
    have col := ((track p.2 sub2 c2 r).mpr hs).trans ((track p.1 sub1 c1 r).mpr hr).symm
    exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨t1,t2⟩,ne,col,by rw [← eq,cb]⟩,eq.symm⟩
  have counts : ∑ B ∈ pairs, (locals B).card ≤ total.card := by
    rw [← card_sigma]
    apply card_le_card_of_injOn (fun t => t.2)
    · intro t ht
      obtain ⟨hb,hp⟩ := mem_sigma.mp ht
      exact (info hb hp).1
    · rintro ⟨B,p⟩ hp ⟨C,q⟩ hq eq
      change p = q at eq
      subst q
      obtain ⟨hb,hp⟩ := mem_sigma.mp hp
      obtain ⟨hc,hq⟩ := mem_sigma.mp hq
      obtain rfl : B = C := (info hb hp).2.symm.trans (info hc hq).2
      rfl
  have n : ∑ _ ∈ pairs, 34 = 22644 := by simp [pairs,card_powersetCard,hX]; decide
  have le : ∑ _ ∈ pairs, 34 ≤ ∑ B ∈ pairs, (34 - (locals B).card + (locals B).card) := by
    apply sum_le_sum; intro i _; omega
  rw [n,sum_add_distrib] at le
  change 22644 - total.card ≤ ∑ B ∈ pairs, (34 - (locals B).card)
  omega

end HullGeometry


open Finset EuclideanGeometry Erdos827 in
theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1.H1 := by
  classical
  intro X hX gp
  obtain ⟨c,track,edges⟩ := OMA.CircumradiusOverlap.radius_coloring X gp
  have hv := HullGeometry.vertex_count_le X (by omega) (fun x hx y hy z hz hxy hxz hyz =>
    OMA.R2H2R1.Geo.det_ne_zero gp hx hy hz hxy hxz hyz)
  have he := OMA.R2H2R1.Hull.hull_lemma X hX gp c track edges
  have hd := HullGeometry.base_deficit X hX c track
  exact (Nat.mul_le_mul_left 38 hv).trans (he.trans (Nat.add_le_add_left hd 222))
-- retrigger check-proof resync 20261208T105508Z
