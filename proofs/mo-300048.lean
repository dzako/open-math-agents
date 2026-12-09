import OMAStatements.S_mo_300048
import Mathlib

namespace OMA.P300048

open OMA.S_mo_300048

theorem hull_le {V : Type} (p : V → Space) (S : Set Space) (l : Space →ₗ[ℝ] ℝ) (b : ℝ)
    (h : ∀ x ∈ S, l x ≤ b) : ∀ x ∈ convexHull ℝ S, l x ≤ b := by
  intro x hx
  have hc : Convex ℝ {y : Space | l y ≤ b} := convex_halfSpace_le l.isLinear b
  exact convexHull_min h hc hx

theorem hull_ge {V : Type} (p : V → Space) (S : Set Space) (l : Space →ₗ[ℝ] ℝ) (b : ℝ)
    (h : ∀ x ∈ S, b ≤ l x) : ∀ x ∈ convexHull ℝ S, b ≤ l x := by
  intro x hx
  have hc : Convex ℝ {y : Space | b ≤ l y} := convex_halfSpace_ge l.isLinear b
  exact convexHull_min h hc hx

theorem interior_lt {V : Type} (p : V → Space) (o : Space)
    (ho : o ∈ interior (convexHull ℝ (Set.range p))) (l : Space →ₗ[ℝ] ℝ) (b : ℝ) (hl : l ≠ 0)
    (hle : ∀ k, l (p k) ≤ b) : l o < b := by
  have hall : ∀ x ∈ convexHull ℝ (Set.range p), l x ≤ b :=
    hull_le p _ l b (by rintro _ ⟨k, rfl⟩; exact hle k)
  obtain ⟨v0, hv0⟩ : ∃ v, l v ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hl (LinearMap.ext hc)
  obtain ⟨v, hv⟩ : ∃ v, 0 < l v := by
    rcases lt_or_gt_of_ne hv0 with h | h
    · exact ⟨-v0, by rw [map_neg]; linarith⟩
    · exact ⟨v0, h⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 ho)
  have hv1 : 0 < ‖v‖ + 1 := by positivity
  set c : ℝ := ε / 2 / (‖v‖ + 1) with hc
  have hc0 : 0 < c := by positivity
  set w : Space := c • v with hw
  have hwn : ‖w‖ < ε := by
    rw [hw, norm_smul, Real.norm_of_nonneg hc0.le, hc, div_mul_eq_mul_div, div_lt_iff₀ hv1]
    nlinarith [norm_nonneg v]
  have hmem : o + w ∈ convexHull ℝ (Set.range p) := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hwn
  have h1 := hall _ hmem
  have hlw : 0 < l w := by
    rw [hw, map_smul, smul_eq_mul]
    exact mul_pos hc0 hv
  have h2 := hall o (interior_subset ho)
  rw [map_add] at h1
  by_contra hcon
  push Not at hcon
  linarith

end OMA.P300048

open OMA.S_mo_300048 OMA.P300048 in
theorem OMA.solution : type_of% @OMA.S_mo_300048.main := by
  intro V _ _ p hp F hvert hF hsecond o ho hplane hcones i j
  constructor
  · rintro ⟨hij, s, hs, hi, hj⟩
    obtain ⟨u, hu, hsu⟩ := hsecond s hs i hi j hj hij
    obtain ⟨l1, b1, ho1, hs1, hn1⟩ := hplane s hs
    obtain ⟨l2, b2, ho2, hs2, hn2⟩ := hplane u hu
    have hiu : i ∈ u := by
      have : i ∈ s ∩ u := by rw [hsu]; simp
      exact (Finset.mem_inter.1 this).2
    have hju : j ∈ u := by
      have : j ∈ s ∩ u := by rw [hsu]; simp
      exact (Finset.mem_inter.1 this).2
    refine ⟨hij, l1 + l2, b1 + b2, ?_, ?_, ?_, ?_⟩
    · intro h0
      have e1 : (l1 + l2) (p i) = b1 + b2 := by
        rw [LinearMap.add_apply, hs1 i hi, hs2 i hiu]
      have e2 : (l1 + l2) o = l1 o + l2 o := LinearMap.add_apply _ _ _
      rw [h0] at e1 e2
      simp at e1 e2
      linarith
    · rw [LinearMap.add_apply, hs1 i hi, hs2 i hiu]
    · rw [LinearMap.add_apply, hs1 j hj, hs2 j hju]
    · intro k hki hkj
      rw [LinearMap.add_apply]
      have hk : k ∉ s ∩ u := by rw [hsu]; simp [hki, hkj]
      have le1 : l1 (p k) ≤ b1 := by
        by_cases h : k ∈ s
        · exact (hs1 k h).le
        · exact (hn1 k h).le
      have le2 : l2 (p k) ≤ b2 := by
        by_cases h : k ∈ u
        · exact (hs2 k h).le
        · exact (hn2 k h).le
      by_cases h : k ∈ s
      · have h' : k ∉ u := fun h' => hk (Finset.mem_inter.2 ⟨h, h'⟩)
        have := hn2 k h'
        linarith
      · have := hn1 k h
        linarith
  · rintro ⟨hij, l, b, hl0, hli, hlj, hlk⟩
    refine ⟨hij, ?_⟩
    have hle : ∀ k, l (p k) ≤ b := by
      intro k
      by_cases hk1 : k = i
      · rw [hk1, hli]
      by_cases hk2 : k = j
      · rw [hk2, hlj]
      exact (hlk k hk1 hk2).le
    have hlo := interior_lt p o ho l b hl0 hle
    set m : Space := (1/2 : ℝ) • (p i + p j) with hm
    have hlm : l m = b := by
      rw [hm, map_smul, map_add, hli, hlj, smul_eq_mul]; ring
    have hd : m - o ≠ 0 := by
      intro h
      have : l (m - o) = 0 := by rw [h, map_zero]
      rw [map_sub, hlm] at this
      linarith
    obtain ⟨s, hs, t, ht, hq⟩ := hcones (m - o) hd
    obtain ⟨ls, bs, hos, hss, hns⟩ := hplane s hs
    have hqs : ls (o + t • (m - o)) = bs := by
      apply le_antisymm
      · exact hull_le p _ ls bs (by rintro _ ⟨k, hk, rfl⟩; exact (hss k hk).le) _ hq
      · exact hull_ge p _ ls bs (by rintro _ ⟨k, hk, rfl⟩; exact (hss k hk).ge) _ hq
    have hsub : convexHull ℝ (p '' (↑s : Set V)) ⊆ convexHull ℝ (Set.range p) :=
      convexHull_mono (by rintro _ ⟨k, _, rfl⟩; exact ⟨k, rfl⟩)
    have hlq : l (o + t • (m - o)) ≤ b :=
      hull_le p _ l b (by rintro _ ⟨k, rfl⟩; exact hle k) _ (hsub hq)
    rw [map_add, map_smul, map_sub, hlm, smul_eq_mul] at hlq
    have ht1 : t ≤ 1 := by nlinarith
    have hlsle : ∀ k, ls (p k) ≤ bs := by
      intro k
      by_cases hk : k ∈ s
      · exact (hss k hk).le
      · exact (hns k hk).le
    have hlsm : ls m ≤ bs := by
      rw [hm, map_smul, map_add, smul_eq_mul]
      have := hlsle i; have := hlsle j
      linarith
    rw [map_add, map_smul, map_sub, smul_eq_mul] at hqs
    have hlsm' : ls m = bs := by
      apply le_antisymm hlsm
      nlinarith
    have hsum : ls (p i) + ls (p j) = 2 * bs := by
      rw [hm, map_smul, map_add, smul_eq_mul] at hlsm'
      linarith
    have hi : ls (p i) = bs := by have := hlsle i; have := hlsle j; linarith
    have hj : ls (p j) = bs := by have := hlsle i; have := hlsle j; linarith
    refine ⟨s, hs, ?_, ?_⟩
    · by_contra h; have := hns i h; linarith
    · by_contra h; have := hns j h; linarith
