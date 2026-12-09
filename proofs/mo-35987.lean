import OMAStatements.S_mo_35987
import Mathlib

/-!
Pick t in (lo, hi) avoiding the first coordinates of S. Let w vanish on S and on the four lines
(a product of squares), positive at (t, t), and d p = (p.1 - t)^2 + (p.2 - t)^2. Then
F p = (d / (d + w), p.1 - p.2) works.
-/

theorem OMA.solution : type_of% @OMA.S_mo_35987.main := by
  intro S lo hi hlo hlohi hhi
  obtain ⟨t, ⟨hlt, hth⟩, htS⟩ :=
    (Set.Ioo_infinite hlohi).exists_notMem_finset (S.image Prod.fst)
  have ht1 : -1 < t := by linarith
  have ht2 : t < 1 := by linarith
  have htS' : ∀ s ∈ S, s.1 ≠ t := fun s hs h => htS (Finset.mem_image.2 ⟨s, hs, h⟩)
  obtain ⟨w, hwc, hw⟩ : ∃ w : ℝ × ℝ → ℝ, Continuous w ∧ ∀ p, w p =
      (p.1 + 1) ^ 2 * (p.1 - 1) ^ 2 * (p.2 + 1) ^ 2 * (p.2 - 1) ^ 2 *
        ∏ s ∈ S, ((p.1 - s.1) ^ 2 + (p.2 - s.2) ^ 2) :=
    ⟨_, by fun_prop, fun _ => rfl⟩
  obtain ⟨d, hdc, hd⟩ : ∃ d : ℝ × ℝ → ℝ, Continuous d ∧ ∀ p, d p =
      (p.1 - t) ^ 2 + (p.2 - t) ^ 2 := ⟨_, by fun_prop, fun _ => rfl⟩
  have hw0 : ∀ p, 0 ≤ w p := by
    intro p
    rw [hw]
    positivity
  have hd0 : ∀ p, 0 ≤ d p := by
    intro p
    rw [hd]
    positivity
  have hdz : ∀ p, d p = 0 ↔ p = (t, t) := by
    rintro ⟨x, y⟩
    rw [hd]
    constructor
    · intro h
      have h1 : (x - t) ^ 2 = 0 := by nlinarith [sq_nonneg (x - t), sq_nonneg (y - t)]
      have h2 : (y - t) ^ 2 = 0 := by nlinarith [sq_nonneg (x - t), sq_nonneg (y - t)]
      have hx : x = t := sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1)
      have hy : y = t := sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)
      rw [hx, hy]
    · intro h
      simp only [Prod.mk.injEq] at h
      rw [h.1, h.2]
      ring
  have hwt : 0 < w (t, t) := by
    rw [hw]
    have a1 : 0 < (t + 1) ^ 2 := pow_pos (by linarith) 2
    have a2 : 0 < (t - 1) ^ 2 := by nlinarith
    have a3 : 0 < ∏ s ∈ S, ((((t, t) : ℝ × ℝ).1 - s.1) ^ 2 + (((t, t) : ℝ × ℝ).2 - s.2) ^ 2) := by
      apply Finset.prod_pos
      intro s hs
      have h : t - s.1 ≠ 0 := sub_ne_zero.2 (Ne.symm (htS' s hs))
      have b1 : 0 < (t - s.1) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h))
      have b2 := sq_nonneg (t - s.2)
      show 0 < (t - s.1) ^ 2 + (t - s.2) ^ 2
      linarith
    exact mul_pos (mul_pos (mul_pos (mul_pos a1 a2) a1) a2) a3
  have hpos : ∀ p, 0 < d p + w p := by
    intro p
    by_cases h : p = (t, t)
    · rw [h]
      linarith [hd0 (t, t)]
    · have h1 : d p ≠ 0 := fun h' => h ((hdz p).1 h')
      have h2 : 0 < d p := lt_of_le_of_ne (hd0 p) (Ne.symm h1)
      linarith [hw0 p]
  refine ⟨fun p => (d p / (d p + w p), p.1 - p.2), t,
    Continuous.prodMk (Continuous.div hdc (hdc.add hwc) (fun p => (hpos p).ne')) (by fun_prop),
    hlt, hth, ?_, ?_⟩
  · intro p hp
    have hwp : w p = 0 := by
      rw [hw]
      rcases hp with hp | hp | hp | hp | hp
      · apply mul_eq_zero_of_right
        exact Finset.prod_eq_zero hp (by ring)
      · rw [hp]
        ring
      · rw [hp]
        ring
      · rw [hp]
        ring
      · rw [hp]
        ring
    have h2 := hpos p
    rw [hwp, add_zero] at h2
    show (d p / (d p + w p), p.1 - p.2) = (1, p.1 - p.2)
    rw [hwp, add_zero, div_self h2.ne']
  · intro p
    show (d p / (d p + w p), p.1 - p.2) = (0, 0) ↔ _
    rw [Prod.mk.injEq, div_eq_zero_iff]
    constructor
    · rintro ⟨h1 | h1, _⟩
      · exact (hdz p).1 h1
      · exact absurd h1 (hpos p).ne'
    · intro h
      refine ⟨Or.inl ((hdz p).2 h), ?_⟩
      subst h
      simp
