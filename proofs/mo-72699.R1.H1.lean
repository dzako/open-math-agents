import OMAReductions.R_mo_72699_R1

-- Adapted from the Apache-2.0 open batch PR #179516.

-- Step mo-72699.R1.H1: hypothesis H1 of reduction mo-72699.R1
-- Credit: @jeroenwollaars

namespace OMA.Proof_mo_72699_R1_H1

open OMA.S_mo_72699

private def step1 (u v : ℤ × ℤ) : Prop := |u.1 - v.1| + |u.2 - v.2| = 1

private lemma step1_of_eq {a b c d : ℤ}
    (h : (a = c ∧ (b = d + 1 ∨ d = b + 1)) ∨ (b = d ∧ (a = c + 1 ∨ c = a + 1))) :
    step1 (a, b) (c, d) := by
  unfold step1
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> simp

private def rot (m : ℕ) (p : ℤ × ℤ) : ℤ × ℤ := ((m : ℤ) - 1 - p.1, (m : ℤ) - 1 - p.2)

private lemma rot_inj (m : ℕ) : Function.Injective (rot m) := by
  intro a b h
  unfold rot at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  dsimp only at h1 h2
  exact Prod.ext (by omega) (by omega)

private lemma rot_inGrid {m : ℕ} {p : ℤ × ℤ} (h : InGrid m p) : InGrid m (rot m p) := by
  unfold InGrid rot at *
  exact ⟨by omega, by omega, by omega, by omega⟩

private lemma rot_step1 {m : ℕ} {u v : ℤ × ℤ} (h : step1 u v) : step1 (rot m u) (rot m v) := by
  unfold step1 rot at *
  have h1 : (m : ℤ) - 1 - u.1 - ((m : ℤ) - 1 - v.1) = -(u.1 - v.1) := by ring
  have h2 : (m : ℤ) - 1 - u.2 - ((m : ℤ) - 1 - v.2) = -(u.2 - v.2) := by ring
  rw [h1, h2, abs_neg, abs_neg]
  exact h

private lemma turns_map_rot (m : ℕ) (l : List (ℤ × ℤ)) : turns (l.map (rot m)) = turns l := by
  unfold turns
  rw [List.length_map]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor <;> rintro ⟨hi, hne⟩ <;> refine ⟨hi, ?_⟩
  · have hi0 : i < l.length := by omega
    have hi1 : i + 1 < l.length := by omega
    have hi2 : i + 2 < l.length := by omega
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi2),
        List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi1),
        List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi0),
        List.getElem_map, List.getElem_map, List.getElem_map] at hne
    rw [List.getD_eq_getElem _ _ hi2, List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi0]
    intro heq
    apply hne
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
    apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub, rot] <;> omega
  · have hi0 : i < l.length := by omega
    have hi1 : i + 1 < l.length := by omega
    have hi2 : i + 2 < l.length := by omega
    rw [List.getD_eq_getElem _ _ hi2, List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi0] at hne
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi2),
        List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi1),
        List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi0),
        List.getElem_map, List.getElem_map, List.getElem_map]
    intro heq
    apply hne
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    simp only [Prod.fst_sub, Prod.snd_sub, rot] at h1 h2
    apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> omega

private def rightArm (n j : ℕ) : ℤ × ℤ :=
  if (j / 2 + j % 2) % 2 = 0 then ((n : ℤ), (j / 2 : ℕ)) else ((n : ℤ) + 1, (j / 2 : ℕ))

private def cornerPt (n : ℕ) : ℕ → ℤ × ℤ
  | 0 => if n % 2 = 0 then ((n : ℤ), (n : ℤ)) else ((n : ℤ) + 1, (n : ℤ))
  | 1 => if n % 2 = 0 then ((n : ℤ) + 1, (n : ℤ)) else ((n : ℤ) + 1, (n : ℤ) + 1)
  | 2 => if n % 2 = 0 then ((n : ℤ) + 1, (n : ℤ) + 1) else ((n : ℤ), (n : ℤ) + 1)
  | _ => if n % 2 = 0 then ((n : ℤ), (n : ℤ) + 1) else ((n : ℤ), (n : ℤ))

private def topArm (n t : ℕ) : ℤ × ℤ :=
  if (n + t / 2 + t % 2) % 2 = 0 then
    ((n : ℤ) - 1 - (t / 2 : ℕ), (n : ℤ) + 1)
  else
    ((n : ℤ) - 1 - (t / 2 : ℕ), (n : ℤ))

private def borderFn (n j : ℕ) : ℤ × ℤ :=
  if j < 2 * n then rightArm n j
  else if j < 2 * n + 4 then cornerPt n (j - 2 * n)
  else topArm n (j - (2 * n + 4))

private lemma borderFn_right {n j : ℕ} (h : j < 2 * n) : borderFn n j = rightArm n j := by
  unfold borderFn; rw [if_pos h]

private lemma borderFn_corner {n j : ℕ} (h1 : 2 * n ≤ j) (h2 : j < 2 * n + 4) :
    borderFn n j = cornerPt n (j - 2 * n) := by
  unfold borderFn; rw [if_neg (by omega), if_pos h2]

private lemma borderFn_top {n j : ℕ} (h : 2 * n + 4 ≤ j) :
    borderFn n j = topArm n (j - (2 * n + 4)) := by
  unfold borderFn; rw [if_neg (by omega), if_neg (by omega)]

private lemma rightArm_bounds {n j : ℕ} (hj : j < 2 * n) :
    (n : ℤ) ≤ (rightArm n j).1 ∧ (rightArm n j).1 < (n : ℤ) + 2 ∧
    0 ≤ (rightArm n j).2 ∧ (rightArm n j).2 < (n : ℤ) := by
  unfold rightArm; split_ifs <;> omega

private lemma cornerPt_bounds (n c : ℕ) :
    (n : ℤ) ≤ (cornerPt n c).1 ∧ (cornerPt n c).1 < (n : ℤ) + 2 ∧
    (n : ℤ) ≤ (cornerPt n c).2 ∧ (cornerPt n c).2 < (n : ℤ) + 2 := by
  rcases c with _ | _ | _ | c <;> simp only [cornerPt] <;> split_ifs <;> omega

private lemma topArm_bounds {n t : ℕ} (ht : t < 2 * n) :
    0 ≤ (topArm n t).1 ∧ (topArm n t).1 < (n : ℤ) ∧
    (n : ℤ) ≤ (topArm n t).2 ∧ (topArm n t).2 < (n : ℤ) + 2 := by
  unfold topArm; split_ifs <;> omega

private lemma borderFn_inGrid {n j : ℕ} (_hn : 2 ≤ n) (hj : j < 4 * n + 4) :
    InGrid (n + 2) (borderFn n j) := by
  unfold InGrid
  by_cases h1 : j < 2 * n
  · rw [borderFn_right h1]; have := rightArm_bounds h1; omega
  · by_cases h2 : j < 2 * n + 4
    · rw [borderFn_corner (by omega) h2]; have := cornerPt_bounds n (j - 2 * n); omega
    · rw [borderFn_top (by omega)]; have := topArm_bounds (n := n) (t := j - (2 * n + 4)) (by omega); omega

private lemma borderFn_outside {n j : ℕ} (hj : j < 4 * n + 4) :
    ¬ InGrid n (borderFn n j) := by
  unfold InGrid
  by_cases h1 : j < 2 * n
  · rw [borderFn_right h1]; have := rightArm_bounds h1; omega
  · by_cases h2 : j < 2 * n + 4
    · rw [borderFn_corner (by omega) h2]; have := cornerPt_bounds n (j - 2 * n); omega
    · rw [borderFn_top (by omega)]; have := topArm_bounds (n := n) (t := j - (2 * n + 4)) (by omega); omega

private lemma borderFn_inj {n : ℕ} (_hn : 2 ≤ n) :
    ∀ j₁ < 4 * n + 4, ∀ j₂ < 4 * n + 4, borderFn n j₁ = borderFn n j₂ → j₁ = j₂ := by
  intro j₁ hj₁ j₂ hj₂ heq
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  by_cases a1 : j₁ < 2 * n <;> by_cases a2 : j₂ < 2 * n
  · rw [borderFn_right a1, borderFn_right a2] at h1 h2
    unfold rightArm at h1 h2
    split_ifs at h1 h2 <;> omega
  · rw [borderFn_right a1] at h2
    have hb1 := rightArm_bounds a1
    by_cases b2 : j₂ < 2 * n + 4
    · rw [borderFn_corner (by omega) b2] at h2; have hb2 := cornerPt_bounds n (j₂ - 2 * n); omega
    · rw [borderFn_top (by omega)] at h2; have hb2 := topArm_bounds (n := n) (t := j₂ - (2 * n + 4)) (by omega); omega
  · rw [borderFn_right a2] at h2
    have hb2 := rightArm_bounds a2
    by_cases b1 : j₁ < 2 * n + 4
    · rw [borderFn_corner (by omega) b1] at h2; have hb1 := cornerPt_bounds n (j₁ - 2 * n); omega
    · rw [borderFn_top (by omega)] at h2; have hb1 := topArm_bounds (n := n) (t := j₁ - (2 * n + 4)) (by omega); omega
  · by_cases b1 : j₁ < 2 * n + 4 <;> by_cases b2 : j₂ < 2 * n + 4
    · rw [borderFn_corner (by omega) b1, borderFn_corner (by omega) b2] at h1 h2
      set c1 := j₁ - 2 * n
      set c2 := j₂ - 2 * n
      have hc1 : c1 < 4 := by omega
      have hc2 : c2 < 4 := by omega
      suffices c1 = c2 by omega
      by_cases hp : n % 2 = 0
      · interval_cases c1 <;> interval_cases c2 <;> simp only [cornerPt, hp, ↓reduceIte] at h1 h2 <;> first | rfl | omega
      · interval_cases c1 <;> interval_cases c2 <;> simp only [cornerPt, hp, ↓reduceIte] at h1 h2 <;> first | rfl | omega
    · rw [borderFn_corner (by omega) b1, borderFn_top (by omega)] at h1
      have hb1 := cornerPt_bounds n (j₁ - 2 * n)
      have hb2 := topArm_bounds (n := n) (t := j₂ - (2 * n + 4)) (by omega)
      omega
    · rw [borderFn_top (by omega), borderFn_corner (by omega) b2] at h1
      have hb1 := topArm_bounds (n := n) (t := j₁ - (2 * n + 4)) (by omega)
      have hb2 := cornerPt_bounds n (j₂ - 2 * n)
      omega
    · rw [borderFn_top (by omega), borderFn_top (by omega)] at h1 h2
      unfold topArm at h1 h2
      split_ifs at h1 h2 <;> omega

private lemma borderFn_step {n j : ℕ} (hn : 2 ≤ n) (hj : j + 1 < 4 * n + 4) :
    step1 (borderFn n j) (borderFn n (j + 1)) := by
  by_cases a1 : j + 1 < 2 * n
  · rw [borderFn_right (by omega), borderFn_right a1]
    unfold rightArm
    split_ifs <;> apply step1_of_eq <;> omega
  · by_cases a0 : j < 2 * n
    · rw [borderFn_right a0, borderFn_corner (by omega) (by omega)]
      have hdiv : j / 2 = n - 1 := by omega
      have hmod : j % 2 = 1 := by omega
      have hc0 : j + 1 - 2 * n = 0 := by omega
      rw [hc0]
      unfold rightArm
      rw [hdiv, hmod]
      by_cases hp : n % 2 = 0
      · simp only [cornerPt, hp, ↓reduceIte, show (n - 1 + 1) % 2 = 0 by omega]
        apply step1_of_eq; omega
      · simp only [cornerPt, hp, ↓reduceIte, show ¬ (n - 1 + 1) % 2 = 0 by omega]
        apply step1_of_eq; omega
    · by_cases b1 : j + 1 < 2 * n + 4
      · rw [borderFn_corner (by omega) (by omega), borderFn_corner (by omega) b1]
        set c := j - 2 * n
        have hc : c < 3 := by omega
        have hc1 : j + 1 - 2 * n = c + 1 := by omega
        rw [hc1]
        by_cases hp : n % 2 = 0
        · interval_cases c <;> simp only [cornerPt, hp, ↓reduceIte] <;> apply step1_of_eq <;> omega
        · interval_cases c <;> simp only [cornerPt, hp, ↓reduceIte] <;> apply step1_of_eq <;> omega
      · by_cases b0 : j < 2 * n + 4
        · rw [borderFn_corner (by omega) b0, borderFn_top (by omega)]
          have hc3 : j - 2 * n = 3 := by omega
          have ht0 : j + 1 - (2 * n + 4) = 0 := by omega
          rw [hc3, ht0]
          unfold topArm
          simp only [Nat.zero_div, Nat.zero_mod, add_zero, Nat.cast_zero, sub_zero]
          by_cases hp : n % 2 = 0
          · simp only [cornerPt, hp, ↓reduceIte]; apply step1_of_eq; omega
          · simp only [cornerPt, hp, ↓reduceIte]; apply step1_of_eq; omega
        · rw [borderFn_top (by omega), borderFn_top (by omega)]
          unfold topArm
          split_ifs <;> apply step1_of_eq <;> omega

private def borderStraight (n : ℕ) : ℕ :=
  if n % 2 = 0 then 2 * n + 2 else 2 * n - 1

private lemma borderFn_turn_iff {n j : ℕ} (hn : 2 ≤ n) (hj : j < 4 * n + 2) :
    borderFn n (j + 2) - borderFn n (j + 1) ≠ borderFn n (j + 1) - borderFn n j ↔
      j ≠ borderStraight n := by
  by_cases h1 : j + 2 < 2 * n
  · have hne : j ≠ borderStraight n := by unfold borderStraight; split_ifs <;> omega
    rw [iff_true_intro hne, iff_true]
    rw [borderFn_right (by omega : j < 2 * n),
        borderFn_right (by omega : j + 1 < 2 * n),
        borderFn_right h1]
    by_cases hm : j % 2 = 0 <;> by_cases hp : (j / 2) % 2 = 0
    · have p0 : rightArm n j = ((n : ℤ), ((j / 2 : ℕ) : ℤ)) := by
        unfold rightArm; rw [if_pos (by omega)]
      have p1 : rightArm n (j + 1) = ((n : ℤ) + 1, ((j / 2 : ℕ) : ℤ)) := by
        unfold rightArm; rw [show (j + 1) / 2 = j / 2 by omega, show (j + 1) % 2 = 1 by omega,
          if_neg (by omega)]
      have p2 : rightArm n (j + 2) = ((n : ℤ) + 1, ((j / 2 + 1 : ℕ) : ℤ)) := by
        unfold rightArm; rw [show (j + 2) / 2 = j / 2 + 1 by omega, show (j + 2) % 2 = 0 by omega,
          if_neg (by omega)]
      rw [p0, p1, p2]
      intro heq; have hx := congrArg Prod.fst heq; simp only [Prod.fst_sub] at hx; omega
    · have p0 : rightArm n j = ((n : ℤ) + 1, ((j / 2 : ℕ) : ℤ)) := by
        unfold rightArm; rw [if_neg (by omega)]
      have p1 : rightArm n (j + 1) = ((n : ℤ), ((j / 2 : ℕ) : ℤ)) := by
        unfold rightArm; rw [show (j + 1) / 2 = j / 2 by omega, show (j + 1) % 2 = 1 by omega,
          if_pos (by omega)]
      have p2 : rightArm n (j + 2) = ((n : ℤ), ((j / 2 + 1 : ℕ) : ℤ)) := by
        unfold rightArm; rw [show (j + 2) / 2 = j / 2 + 1 by omega, show (j + 2) % 2 = 0 by omega,
          if_pos (by omega)]
      rw [p0, p1, p2]
      intro heq; have hx := congrArg Prod.fst heq; simp only [Prod.fst_sub] at hx; omega
    · have p0 : rightArm n j = ((n : ℤ) + 1, ((j / 2 : ℕ) : ℤ)) := by
        unfold rightArm; rw [if_neg (by omega)]
      have p1 : rightArm n (j + 1) = ((n : ℤ) + 1, ((j / 2 + 1 : ℕ) : ℤ)) := by
        unfold rightArm; rw [show (j + 1) / 2 = j / 2 + 1 by omega, show (j + 1) % 2 = 0 by omega,
          if_neg (by omega)]
      have p2 : rightArm n (j + 2) = ((n : ℤ), ((j / 2 + 1 : ℕ) : ℤ)) := by
        unfold rightArm; rw [show (j + 2) / 2 = j / 2 + 1 by omega, show (j + 2) % 2 = 1 by omega,
          if_pos (by omega)]
      rw [p0, p1, p2]
      intro heq; have hx := congrArg Prod.fst heq; simp only [Prod.fst_sub] at hx; omega
    · have p0 : rightArm n j = ((n : ℤ), ((j / 2 : ℕ) : ℤ)) := by
        unfold rightArm; rw [if_pos (by omega)]
      have p1 : rightArm n (j + 1) = ((n : ℤ), ((j / 2 + 1 : ℕ) : ℤ)) := by
        unfold rightArm; rw [show (j + 1) / 2 = j / 2 + 1 by omega, show (j + 1) % 2 = 0 by omega,
          if_pos (by omega)]
      have p2 : rightArm n (j + 2) = ((n : ℤ) + 1, ((j / 2 + 1 : ℕ) : ℤ)) := by
        unfold rightArm; rw [show (j + 2) / 2 = j / 2 + 1 by omega, show (j + 2) % 2 = 1 by omega,
          if_neg (by omega)]
      rw [p0, p1, p2]
      intro heq; have hx := congrArg Prod.fst heq; simp only [Prod.fst_sub] at hx; omega
  · by_cases h2 : j < 2 * n + 4
    · have hsmall : j = 2 * n - 2 ∨ j = 2 * n - 1 ∨ j = 2 * n ∨
          j = 2 * n + 1 ∨ j = 2 * n + 2 ∨ j = 2 * n + 3 := by omega
      rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl
      · -- j = 2n - 2
        have hne : 2 * n - 2 ≠ borderStraight n := by unfold borderStraight; split_ifs <;> omega
        rw [iff_true_intro hne, iff_true]
        rw [borderFn_right (by omega : 2 * n - 2 < 2 * n),
            borderFn_right (by omega : 2 * n - 2 + 1 < 2 * n),
            borderFn_corner (by omega) (by omega),
            show 2 * n - 2 + 2 - 2 * n = 0 by omega]
        by_cases hp : n % 2 = 0
        · have p0 : rightArm n (2 * n - 2) = ((n : ℤ) + 1, ((n - 1 : ℕ) : ℤ)) := by
            unfold rightArm; rw [show (2 * n - 2) / 2 = n - 1 by omega, show (2 * n - 2) % 2 = 0 by omega,
              if_neg (by omega)]
          have p1 : rightArm n (2 * n - 2 + 1) = ((n : ℤ), ((n - 1 : ℕ) : ℤ)) := by
            unfold rightArm; rw [show (2 * n - 2 + 1) / 2 = n - 1 by omega, show (2 * n - 2 + 1) % 2 = 1 by omega,
              if_pos (by omega)]
          rw [p0, p1]; simp only [cornerPt, hp, ↓reduceIte]
          intro heq; have hy := congrArg Prod.snd heq; simp only [Prod.snd_sub] at hy; omega
        · have p0 : rightArm n (2 * n - 2) = ((n : ℤ), ((n - 1 : ℕ) : ℤ)) := by
            unfold rightArm; rw [show (2 * n - 2) / 2 = n - 1 by omega, show (2 * n - 2) % 2 = 0 by omega,
              if_pos (by omega)]
          have p1 : rightArm n (2 * n - 2 + 1) = ((n : ℤ) + 1, ((n - 1 : ℕ) : ℤ)) := by
            unfold rightArm; rw [show (2 * n - 2 + 1) / 2 = n - 1 by omega, show (2 * n - 2 + 1) % 2 = 1 by omega,
              if_neg (by omega)]
          rw [p0, p1]; simp only [cornerPt, hp, ↓reduceIte]
          intro heq; have hy := congrArg Prod.snd heq; simp only [Prod.snd_sub] at hy; omega
      · -- j = 2n - 1 (straight iff odd n)
        rw [borderFn_right (by omega : 2 * n - 1 < 2 * n),
            borderFn_corner (by omega : 2 * n ≤ 2 * n - 1 + 1) (by omega),
            borderFn_corner (by omega : 2 * n ≤ 2 * n - 1 + 2) (by omega),
            show 2 * n - 1 + 1 - 2 * n = 0 by omega,
            show 2 * n - 1 + 2 - 2 * n = 1 by omega]
        unfold borderStraight
        by_cases hp : n % 2 = 0
        · have p0 : rightArm n (2 * n - 1) = ((n : ℤ), ((n - 1 : ℕ) : ℤ)) := by
            unfold rightArm; rw [show (2 * n - 1) / 2 = n - 1 by omega, show (2 * n - 1) % 2 = 1 by omega,
              if_pos (by omega)]
          rw [p0]; simp only [cornerPt, hp, ↓reduceIte]
          have hne : 2 * n - 1 ≠ 2 * n + 2 := by omega
          rw [iff_true_intro hne, iff_true]
          intro heq; have hx := congrArg Prod.fst heq; simp only [Prod.fst_sub] at hx; omega
        · have p0 : rightArm n (2 * n - 1) = ((n : ℤ) + 1, ((n - 1 : ℕ) : ℤ)) := by
            unfold rightArm; rw [show (2 * n - 1) / 2 = n - 1 by omega, show (2 * n - 1) % 2 = 1 by omega,
              if_neg (by omega)]
          rw [p0]; simp only [cornerPt, hp, ↓reduceIte]
          constructor
          · intro h; exfalso; apply h
            apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> omega
          · intro h; exact absurd rfl h
      · -- j = 2n
        have hne : 2 * n ≠ borderStraight n := by unfold borderStraight; split_ifs <;> omega
        rw [iff_true_intro hne, iff_true]
        rw [borderFn_corner (by omega) (by omega : 2 * n < 2 * n + 4),
            borderFn_corner (by omega) (by omega : 2 * n + 1 < 2 * n + 4),
            borderFn_corner (by omega) (by omega : 2 * n + 2 < 2 * n + 4),
            show 2 * n - 2 * n = 0 by omega,
            show 2 * n + 1 - 2 * n = 1 by omega,
            show 2 * n + 2 - 2 * n = 2 by omega]
        by_cases hp : n % 2 = 0
        · simp only [cornerPt, hp, ↓reduceIte]
          intro heq; have hx := congrArg Prod.fst heq; simp only [Prod.fst_sub] at hx; omega
        · simp only [cornerPt, hp, ↓reduceIte]
          intro heq; have hx := congrArg Prod.fst heq; simp only [Prod.fst_sub] at hx; omega
      · -- j = 2n + 1
        have hne : 2 * n + 1 ≠ borderStraight n := by unfold borderStraight; split_ifs <;> omega
        rw [iff_true_intro hne, iff_true]
        rw [borderFn_corner (by omega) (by omega : 2 * n + 1 < 2 * n + 4),
            borderFn_corner (by omega) (by omega : 2 * n + 1 + 1 < 2 * n + 4),
            borderFn_corner (by omega) (by omega : 2 * n + 1 + 2 < 2 * n + 4),
            show 2 * n + 1 - 2 * n = 1 by omega,
            show 2 * n + 1 + 1 - 2 * n = 2 by omega,
            show 2 * n + 1 + 2 - 2 * n = 3 by omega]
        by_cases hp : n % 2 = 0
        · simp only [cornerPt, hp, ↓reduceIte]
          intro heq; have hx := congrArg Prod.fst heq; simp only [Prod.fst_sub] at hx; omega
        · simp only [cornerPt, hp, ↓reduceIte]
          intro heq; have hx := congrArg Prod.fst heq; simp only [Prod.fst_sub] at hx; omega
      · -- j = 2n + 2 (straight iff even n)
        rw [borderFn_corner (by omega) (by omega : 2 * n + 2 < 2 * n + 4),
            borderFn_corner (by omega) (by omega : 2 * n + 2 + 1 < 2 * n + 4),
            borderFn_top (by omega : 2 * n + 4 ≤ 2 * n + 2 + 2),
            show 2 * n + 2 - 2 * n = 2 by omega,
            show 2 * n + 2 + 1 - 2 * n = 3 by omega,
            show 2 * n + 2 + 2 - (2 * n + 4) = 0 by omega]
        unfold topArm borderStraight
        simp only [Nat.zero_div, Nat.zero_mod, add_zero, Nat.cast_zero, sub_zero]
        by_cases hp : n % 2 = 0
        · simp only [cornerPt, hp, ↓reduceIte]
          constructor
          · intro h; exfalso; apply h
            apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> omega
          · intro h; exact absurd rfl h
        · simp only [cornerPt, hp, ↓reduceIte]
          have hne : 2 * n + 2 ≠ 2 * n - 1 := by omega
          rw [iff_true_intro hne, iff_true]
          intro heq; have hx := congrArg Prod.fst heq; simp only [Prod.fst_sub] at hx; omega
      · -- j = 2n + 3
        have hne : 2 * n + 3 ≠ borderStraight n := by unfold borderStraight; split_ifs <;> omega
        rw [iff_true_intro hne, iff_true]
        rw [borderFn_corner (by omega) (by omega : 2 * n + 3 < 2 * n + 4),
            borderFn_top (by omega : 2 * n + 4 ≤ 2 * n + 3 + 1),
            borderFn_top (by omega : 2 * n + 4 ≤ 2 * n + 3 + 2),
            show 2 * n + 3 - 2 * n = 3 by omega,
            show 2 * n + 3 + 1 - (2 * n + 4) = 0 by omega,
            show 2 * n + 3 + 2 - (2 * n + 4) = 1 by omega]
        by_cases hp : n % 2 = 0
        · have p1 : topArm n 0 = ((n : ℤ) - 1, (n : ℤ) + 1) := by
            unfold topArm; simp only [Nat.zero_div, Nat.zero_mod, add_zero, Nat.cast_zero, sub_zero, hp, ↓reduceIte]
          have p2 : topArm n 1 = ((n : ℤ) - 1, (n : ℤ)) := by
            unfold topArm; rw [show 1 / 2 = 0 by decide, show 1 % 2 = 1 by decide, if_neg (by omega)]
            simp
          rw [p1, p2]; simp only [cornerPt, hp, ↓reduceIte]
          intro heq; have hy := congrArg Prod.snd heq; simp only [Prod.snd_sub] at hy; omega
        · have p1 : topArm n 0 = ((n : ℤ) - 1, (n : ℤ)) := by
            unfold topArm; simp only [Nat.zero_div, Nat.zero_mod, add_zero, Nat.cast_zero, sub_zero, hp, ↓reduceIte]
          have p2 : topArm n 1 = ((n : ℤ) - 1, (n : ℤ) + 1) := by
            unfold topArm; rw [show 1 / 2 = 0 by decide, show 1 % 2 = 1 by decide, if_pos (by omega)]
            simp
          rw [p1, p2]; simp only [cornerPt, hp, ↓reduceIte]
          intro heq; have hy := congrArg Prod.snd heq; simp only [Prod.snd_sub] at hy; omega
    · -- Top arm: j >= 2n + 4
      have hne : j ≠ borderStraight n := by unfold borderStraight; split_ifs <;> omega
      rw [iff_true_intro hne, iff_true]
      rw [borderFn_top (by omega : 2 * n + 4 ≤ j),
          borderFn_top (by omega : 2 * n + 4 ≤ j + 1),
          borderFn_top (by omega : 2 * n + 4 ≤ j + 2)]
      set t := j - (2 * n + 4)
      rw [show j + 1 - (2 * n + 4) = t + 1 by omega,
          show j + 2 - (2 * n + 4) = t + 2 by omega]
      by_cases hm : t % 2 = 0 <;> by_cases hp : (n + t / 2) % 2 = 0
      · have p0 : topArm n t = ((n : ℤ) - 1 - (t / 2 : ℕ), (n : ℤ) + 1) := by
          unfold topArm; rw [if_pos (by omega)]
        have p1 : topArm n (t + 1) = ((n : ℤ) - 1 - (t / 2 : ℕ), (n : ℤ)) := by
          unfold topArm; rw [show (t + 1) / 2 = t / 2 by omega, show (t + 1) % 2 = 1 by omega,
            if_neg (by omega)]
        have p2 : topArm n (t + 2) = ((n : ℤ) - 1 - (t / 2 + 1 : ℕ), (n : ℤ)) := by
          unfold topArm; rw [show (t + 2) / 2 = t / 2 + 1 by omega, show (t + 2) % 2 = 0 by omega,
            if_neg (by omega)]
        rw [p0, p1, p2]
        intro heq; have hy := congrArg Prod.snd heq; simp only [Prod.snd_sub] at hy; omega
      · have p0 : topArm n t = ((n : ℤ) - 1 - (t / 2 : ℕ), (n : ℤ)) := by
          unfold topArm; rw [if_neg (by omega)]
        have p1 : topArm n (t + 1) = ((n : ℤ) - 1 - (t / 2 : ℕ), (n : ℤ) + 1) := by
          unfold topArm; rw [show (t + 1) / 2 = t / 2 by omega, show (t + 1) % 2 = 1 by omega,
            if_pos (by omega)]
        have p2 : topArm n (t + 2) = ((n : ℤ) - 1 - (t / 2 + 1 : ℕ), (n : ℤ) + 1) := by
          unfold topArm; rw [show (t + 2) / 2 = t / 2 + 1 by omega, show (t + 2) % 2 = 0 by omega,
            if_pos (by omega)]
        rw [p0, p1, p2]
        intro heq; have hy := congrArg Prod.snd heq; simp only [Prod.snd_sub] at hy; omega
      · have p0 : topArm n t = ((n : ℤ) - 1 - (t / 2 : ℕ), (n : ℤ)) := by
          unfold topArm; rw [if_neg (by omega)]
        have p1 : topArm n (t + 1) = ((n : ℤ) - 1 - (t / 2 + 1 : ℕ), (n : ℤ)) := by
          unfold topArm; rw [show (t + 1) / 2 = t / 2 + 1 by omega, show (t + 1) % 2 = 0 by omega,
            if_neg (by omega)]
        have p2 : topArm n (t + 2) = ((n : ℤ) - 1 - (t / 2 + 1 : ℕ), (n : ℤ) + 1) := by
          unfold topArm; rw [show (t + 2) / 2 = t / 2 + 1 by omega, show (t + 2) % 2 = 1 by omega,
            if_pos (by omega)]
        rw [p0, p1, p2]
        intro heq; have hy := congrArg Prod.snd heq; simp only [Prod.snd_sub] at hy; omega
      · have p0 : topArm n t = ((n : ℤ) - 1 - (t / 2 : ℕ), (n : ℤ) + 1) := by
          unfold topArm; rw [if_pos (by omega)]
        have p1 : topArm n (t + 1) = ((n : ℤ) - 1 - (t / 2 + 1 : ℕ), (n : ℤ) + 1) := by
          unfold topArm; rw [show (t + 1) / 2 = t / 2 + 1 by omega, show (t + 1) % 2 = 0 by omega,
            if_pos (by omega)]
        have p2 : topArm n (t + 2) = ((n : ℤ) - 1 - (t / 2 + 1 : ℕ), (n : ℤ)) := by
          unfold topArm; rw [show (t + 2) / 2 = t / 2 + 1 by omega, show (t + 2) % 2 = 1 by omega,
            if_neg (by omega)]
        rw [p0, p1, p2]
        intro heq; have hy := congrArg Prod.snd heq; simp only [Prod.snd_sub] at hy; omega

private lemma chain_of_getElem {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α}, (∀ i (hi : i + 1 < l.length), R l[i] l[i + 1]) → List.IsChain R l
  | [], _ => List.IsChain.nil
  | [_], _ => List.IsChain.singleton _
  | a :: b :: t, h =>
    List.IsChain.cons_cons (h 0 (by simp))
      (chain_of_getElem (fun i hi => h (i + 1) (by simpa using hi)))

private lemma getElem_of_chain {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α}, List.IsChain R l → ∀ i (hi : i + 1 < l.length), R l[i] l[i + 1]
  | [], _, _, hi => by simp at hi
  | [_], _, _, hi => by simp at hi
  | _ :: _ :: _, List.IsChain.cons_cons hab hrest, 0, _ => hab
  | _ :: _ :: _, List.IsChain.cons_cons _ hrest, i + 1, hi =>
      getElem_of_chain hrest i (by simpa using hi)

private lemma exists_hamPath_with_end (n : ℕ) (hn : 2 ≤ n) :
    ∃ l : List (ℤ × ℤ),
      IsHamPath n l ∧ turns l = f n ∧
      l.getD (n ^ 2 - 2) 0 = ((n : ℤ) - 1, 1) ∧
      l.getD (n ^ 2 - 1) 0 = ((n : ℤ) - 1, 0) := by
  induction n using Nat.strong_induction_on with
  | h m ih =>
    rcases (show m = 2 ∨ m = 3 ∨ 4 ≤ m by omega) with rfl | rfl | hm4
    · refine ⟨[(0, 0), (0, 1), (1, 1), (1, 0)], ?_, ?_, ?_, ?_⟩
      · refine ⟨by decide, by decide, ?_, ?_⟩
        · intro v hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> unfold InGrid <;> omega
        · repeat apply List.IsChain.cons_cons (by norm_num)
          exact List.IsChain.singleton _
      · unfold turns f; decide
      · decide
      · decide
    · refine ⟨[(0, 0), (1, 0), (1, 1), (0, 1), (0, 2), (1, 2), (2, 2), (2, 1), (2, 0)],
        ?_, ?_, ?_, ?_⟩
      · refine ⟨by decide, by decide, ?_, ?_⟩
        · intro v hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            unfold InGrid <;> omega
        · repeat apply List.IsChain.cons_cons (by norm_num)
          exact List.IsChain.singleton _
      · unfold turns f; decide
      · decide
      · decide
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
      have hn2 : 2 ≤ n := by omega
      obtain ⟨cur, ⟨hcur_nodup, hcur_len, hcur_grid, hcur_chain⟩, hcur_turns,
        hcur_prev, hcur_last⟩ := ih n (by omega) hn2
      let bdr : List (ℤ × ℤ) := (List.range (4 * n + 4)).map (borderFn n)
      let raw : List (ℤ × ℤ) := cur ++ bdr
      let res : List (ℤ × ℤ) := raw.map (rot (n + 2))
      have hbdr_len : bdr.length = 4 * n + 4 := by simp [bdr]
      have hraw_len : raw.length = (n + 2) ^ 2 := by
        simp only [raw, List.length_append, hcur_len, hbdr_len]
        ring
      have hbdr_get : ∀ j (hj : j < 4 * n + 4), bdr[j]'(by rw [hbdr_len]; exact hj) = borderFn n j := by
        intro j hj
        simp [bdr]
      have hbdr_nodup : bdr.Nodup := by
        rw [List.nodup_map_iff_inj_on List.nodup_range]
        intro j₁ hj₁ j₂ hj₂ heq
        exact borderFn_inj hn2 j₁ (List.mem_range.mp hj₁) j₂ (List.mem_range.mp hj₂) heq
      have hraw_nodup : raw.Nodup := by
        rw [List.nodup_append]
        refine ⟨hcur_nodup, hbdr_nodup, ?_⟩
        intro a ha b hb heq
        subst heq
        rw [List.mem_map] at hb
        obtain ⟨j, hj, rfl⟩ := hb
        exact borderFn_outside (List.mem_range.mp hj) (hcur_grid _ ha)
      have hraw_grid : ∀ v ∈ raw, InGrid (n + 2) v := by
        intro v hv
        rw [List.mem_append] at hv
        rcases hv with h | h
        · have hg := hcur_grid v h
          unfold InGrid at hg ⊢
          exact ⟨hg.1, by omega, hg.2.2.1, by omega⟩
        · rw [List.mem_map] at h
          obtain ⟨j, hj, rfl⟩ := h
          exact borderFn_inGrid hn2 (List.mem_range.mp hj)
      have hraw_get_lt : ∀ i (hi : i < n ^ 2), raw.getD i 0 = cur.getD i 0 := by
        intro i hi
        have hi_c : i < cur.length := by rw [hcur_len]; exact hi
        rw [List.getD_eq_getElem _ _ (by rw [hraw_len]; nlinarith),
            List.getD_eq_getElem _ _ hi_c]
        exact List.getElem_append_left hi_c
      have hraw_get_ge : ∀ j (hj : j < 4 * n + 4), raw.getD (n ^ 2 + j) 0 = borderFn n j := by
        intro j hj
        have hlt : n ^ 2 + j < raw.length := by rw [hraw_len]; nlinarith
        rw [List.getD_eq_getElem _ _ hlt,
            List.getElem_append_right (by rw [hcur_len]; omega)]
        simp only [hcur_len, Nat.add_sub_cancel_left]
        exact hbdr_get j hj
      have hraw_chain : List.IsChain (fun u v => |u.1 - v.1| + |u.2 - v.2| = 1) raw := by
        apply chain_of_getElem
        intro i hi
        by_cases h1 : i + 1 < n ^ 2
        · have h1c : i + 1 < cur.length := by rw [hcur_len]; exact h1
          rw [List.getElem_append_left (by omega : i < cur.length),
              List.getElem_append_left h1c]
          exact getElem_of_chain hcur_chain i h1c
        · by_cases h0 : i < n ^ 2
          · have hi_eq : i = n ^ 2 - 1 := by omega
            have hget0 : raw[i] = ((n : ℤ) - 1, 0) := by
              rw [← List.getD_eq_getElem _ 0 (by omega), hraw_get_lt i h0, hi_eq, hcur_last]
            have hget1 : raw[i + 1] = ((n : ℤ), 0) := by
              rw [← List.getD_eq_getElem _ 0 hi, show i + 1 = n ^ 2 + 0 by omega,
                  hraw_get_ge 0 (by omega), borderFn_right (by omega)]
              unfold rightArm; simp
            rw [hget0, hget1]
            exact step1_of_eq (by omega)
          · have hsq : (n + 2) ^ 2 = n ^ 2 + 4 * n + 4 := by ring
            have hj : i - n ^ 2 + 1 < 4 * n + 4 := by rw [hraw_len, hsq] at hi; omega
            have hget0 : raw[i] = borderFn n (i - n ^ 2) := by
              have heq : n ^ 2 + (i - n ^ 2) = i := by omega
              rw [← List.getD_eq_getElem _ 0 (by omega), ← hraw_get_ge (i - n ^ 2) (by omega), heq]
            have hget1 : raw[i + 1] = borderFn n (i - n ^ 2 + 1) := by
              have heq : n ^ 2 + (i - n ^ 2 + 1) = i + 1 := by omega
              rw [← List.getD_eq_getElem _ 0 hi, ← hraw_get_ge (i - n ^ 2 + 1) hj, heq]
            rw [hget0, hget1]
            exact borderFn_step hn2 hj
      have hraw_turns : turns raw = f (n + 2) := by
        have hlen2 : raw.length - 2 = (n ^ 2 - 2) + (4 * n + 4) := by
          rw [hraw_len]
          have : 4 ≤ n ^ 2 := by nlinarith
          have : (n + 2) ^ 2 = n ^ 2 + 4 * n + 4 := by ring
          omega
        unfold turns
        have hpart : (Finset.range (raw.length - 2)).filter
              (fun i => raw.getD (i + 2) 0 - raw.getD (i + 1) 0 ≠ raw.getD (i + 1) 0 - raw.getD i 0) =
            ((Finset.range (n ^ 2 - 2)).filter
              (fun i => raw.getD (i + 2) 0 - raw.getD (i + 1) 0 ≠ raw.getD (i + 1) 0 - raw.getD i 0)) ∪
            ({n ^ 2 - 2} : Finset ℕ) ∪
            (((Finset.range (4 * n + 2)).erase (borderStraight n)).image (fun j => n ^ 2 + j)) := by
          ext i
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton,
            Finset.mem_image, Finset.mem_erase]
          have hn2sq : 4 ≤ n ^ 2 := by nlinarith
          constructor
          · rintro ⟨hi, hPi⟩
            by_cases hc1 : i < n ^ 2 - 2
            · exact Or.inl (Or.inl ⟨hc1, hPi⟩)
            · by_cases hc2 : i = n ^ 2 - 2
              · exact Or.inl (Or.inr hc2)
              · by_cases hc3 : i = n ^ 2 - 1
                · exfalso
                  apply hPi
                  subst hc3
                  have e0 : raw.getD (n ^ 2 - 1) 0 = ((n : ℤ) - 1, 0) := by
                    rw [hraw_get_lt _ (by omega), hcur_last]
                  have e1 : raw.getD (n ^ 2 - 1 + 1) 0 = ((n : ℤ), 0) := by
                    rw [show n ^ 2 - 1 + 1 = n ^ 2 + 0 by omega, hraw_get_ge 0 (by omega),
                        borderFn_right (by omega)]
                    unfold rightArm; simp
                  have e2 : raw.getD (n ^ 2 - 1 + 2) 0 = ((n : ℤ) + 1, 0) := by
                    rw [show n ^ 2 - 1 + 2 = n ^ 2 + 1 by omega, hraw_get_ge 1 (by omega),
                        borderFn_right (by omega)]
                    unfold rightArm; simp
                  rw [e0, e1, e2]
                  apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> omega
                · right
                  refine ⟨i - n ^ 2, ⟨?_, by omega⟩, by omega⟩
                  have hj : i - n ^ 2 < 4 * n + 2 := by omega
                  rw [← borderFn_turn_iff hn2 hj,
                      ← hraw_get_ge (i - n ^ 2) (by omega),
                      ← hraw_get_ge (i - n ^ 2 + 1) (by omega),
                      ← hraw_get_ge (i - n ^ 2 + 2) (by omega),
                      show n ^ 2 + (i - n ^ 2) = i by omega,
                      show n ^ 2 + (i - n ^ 2 + 1) = i + 1 by omega,
                      show n ^ 2 + (i - n ^ 2 + 2) = i + 2 by omega]
                  exact hPi
          · rintro ((⟨hi, hPi⟩ | rfl) | ⟨j, ⟨hne, hj⟩, rfl⟩)
            · exact ⟨by omega, hPi⟩
            · refine ⟨by omega, ?_⟩
              have e0 : raw.getD (n ^ 2 - 2) 0 = ((n : ℤ) - 1, 1) := by
                rw [hraw_get_lt _ (by omega), hcur_prev]
              have e1 : raw.getD (n ^ 2 - 2 + 1) 0 = ((n : ℤ) - 1, 0) := by
                rw [show n ^ 2 - 2 + 1 = n ^ 2 - 1 by omega, hraw_get_lt _ (by omega), hcur_last]
              have e2 : raw.getD (n ^ 2 - 2 + 2) 0 = ((n : ℤ), 0) := by
                rw [show n ^ 2 - 2 + 2 = n ^ 2 + 0 by omega, hraw_get_ge 0 (by omega),
                    borderFn_right (by omega)]
                unfold rightArm; simp
              rw [e0, e1, e2]
              intro heq
              have hx := congrArg Prod.fst heq
              simp only [Prod.fst_sub] at hx
              omega
            · refine ⟨by omega, ?_⟩
              rw [show n ^ 2 + j + 2 = n ^ 2 + (j + 2) by omega,
                  show n ^ 2 + j + 1 = n ^ 2 + (j + 1) by omega,
                  hraw_get_ge j (by omega), hraw_get_ge (j + 1) (by omega),
                  hraw_get_ge (j + 2) (by omega)]
              exact (borderFn_turn_iff hn2 hj).mpr hne
        have hd1 : Disjoint
            ((Finset.range (n ^ 2 - 2)).filter
              (fun i => raw.getD (i + 2) 0 - raw.getD (i + 1) 0 ≠ raw.getD (i + 1) 0 - raw.getD i 0))
            ({n ^ 2 - 2} : Finset ℕ) := by
          rw [Finset.disjoint_singleton_right, Finset.mem_filter, Finset.mem_range]
          omega
        have hd2 : Disjoint
            (((Finset.range (n ^ 2 - 2)).filter
              (fun i => raw.getD (i + 2) 0 - raw.getD (i + 1) 0 ≠ raw.getD (i + 1) 0 - raw.getD i 0)) ∪ {n ^ 2 - 2})
            (((Finset.range (4 * n + 2)).erase (borderStraight n)).image (fun j => n ^ 2 + j)) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range,
            Finset.mem_singleton] at hx1
          simp only [Finset.mem_image] at hx2
          obtain ⟨j, _, rfl⟩ := hx2
          have : 4 ≤ n ^ 2 := by nlinarith
          omega
        have hc1 : ((Finset.range (n ^ 2 - 2)).filter
            (fun i => raw.getD (i + 2) 0 - raw.getD (i + 1) 0 ≠ raw.getD (i + 1) 0 - raw.getD i 0)).card = f n := by
          rw [← hcur_turns]
          unfold turns
          rw [hcur_len]
          congr 1
          ext i
          simp only [Finset.mem_filter, Finset.mem_range]
          constructor <;> rintro ⟨hi, h⟩ <;> refine ⟨hi, ?_⟩
          · simpa only [hraw_get_lt i (by omega), hraw_get_lt (i + 1) (by omega),
              hraw_get_lt (i + 2) (by omega)] using h
          · simpa only [hraw_get_lt i (by omega), hraw_get_lt (i + 1) (by omega),
              hraw_get_lt (i + 2) (by omega)] using h
        have hc3 : (((Finset.range (4 * n + 2)).erase (borderStraight n)).image
            (fun j => n ^ 2 + j)).card = 4 * n + 1 := by
          rw [Finset.card_image_of_injective _ (fun a b h => by omega)]
          have hmem : borderStraight n ∈ Finset.range (4 * n + 2) := by
            rw [Finset.mem_range]
            unfold borderStraight
            split_ifs <;> omega
          rw [Finset.card_erase_of_mem hmem, Finset.card_range]
          omega
        rw [hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
            hc1, Finset.card_singleton, hc3]
        unfold f
        have hpar : Even (n + 2) ↔ Even n := by
          constructor <;> rintro ⟨k, hk⟩
          · exact ⟨k - 1, by omega⟩
          · exact ⟨k + 1, by omega⟩
        have hsq : (n + 2) ^ 2 = n ^ 2 + 4 * n + 4 := by ring
        have hge : n + 1 ≤ n ^ 2 := by nlinarith
        by_cases hn_ev : Even n <;> simp only [hn_ev, hpar, ↓reduceIte] <;> omega
      refine ⟨res, ⟨hraw_nodup.map (rot_inj (n + 2)), ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · rw [List.length_map, hraw_len]
      · intro v hv
        rw [List.mem_map] at hv
        obtain ⟨u, hu, rfl⟩ := hv
        exact rot_inGrid (hraw_grid u hu)
      · apply chain_of_getElem
        intro i hi
        have hi' : i + 1 < raw.length := by rw [List.length_map] at hi; exact hi
        simp only [res, List.getElem_map]
        exact rot_step1 (getElem_of_chain hraw_chain i hi')
      · exact (turns_map_rot (n + 2) raw).trans hraw_turns
      · have hidx : (n + 2) ^ 2 - 2 = n ^ 2 + (4 * n + 2) := by
          have : (n + 2) ^ 2 = n ^ 2 + 4 * n + 4 := by ring
          omega
        have hlt : (n + 2) ^ 2 - 2 < res.length := by rw [List.length_map, hraw_len]; nlinarith
        rw [List.getD_eq_getElem _ _ hlt, List.getElem_map,
            ← List.getD_eq_getElem _ 0 (by rw [hraw_len]; nlinarith), hidx,
            hraw_get_ge (4 * n + 2) (by omega), borderFn_top (by omega)]
        unfold topArm rot
        have e1 : (4 * n + 2 - (2 * n + 4)) / 2 = n - 1 := by omega
        have e2 : (4 * n + 2 - (2 * n + 4)) % 2 = 0 := by omega
        rw [e1, e2]
        have hodd : ¬ (n + (n - 1) + 0) % 2 = 0 := by omega
        rw [if_neg hodd]
        exact Prod.ext (by omega) (by omega)
      · have hidx : (n + 2) ^ 2 - 1 = n ^ 2 + (4 * n + 3) := by
          have : (n + 2) ^ 2 = n ^ 2 + 4 * n + 4 := by ring
          omega
        have hlt : (n + 2) ^ 2 - 1 < res.length := by rw [List.length_map, hraw_len]; nlinarith
        rw [List.getD_eq_getElem _ _ hlt, List.getElem_map,
            ← List.getD_eq_getElem _ 0 (by rw [hraw_len]; nlinarith), hidx,
            hraw_get_ge (4 * n + 3) (by omega), borderFn_top (by omega)]
        unfold topArm rot
        have e1 : (4 * n + 3 - (2 * n + 4)) / 2 = n - 1 := by omega
        have e2 : (4 * n + 3 - (2 * n + 4)) % 2 = 1 := by omega
        rw [e1, e2]
        have heven : (n + (n - 1) + 1) % 2 = 0 := by omega
        rw [if_pos heven]
        exact Prod.ext (by omega) (by omega)

end OMA.Proof_mo_72699_R1_H1

theorem OMA.solution : OMA.R_mo_72699_R1.H1 := by
  intro n hn
  obtain ⟨l, hham, hturns, _, _⟩ := OMA.Proof_mo_72699_R1_H1.exists_hamPath_with_end n hn
  exact ⟨l, hham, hturns⟩
