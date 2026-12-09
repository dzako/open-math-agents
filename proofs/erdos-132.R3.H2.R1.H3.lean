import OMAReductions.R_erdos_132_R3_H2_R1

/-!
# Proof of `erdos-132.R3.H2.R1.H3`

Proves that for every `M : ℕ`, eventually every `n`-point planar set `A` with diameter `D = dist a b`
covered by at most `2 M` circles centered at `a` and `b` (`∀ x ∈ A, dist a x ∈ T ∨ dist b x ∈ T`
with `T.card ≤ M`) has at least `M` rare distances.

Proof outline:
1. Two distinct circles intersect in at most 2 points (`circle_inter_le_two`), so every `x ∈ A \ {a, b}`
   (and also `x ∈ {a, b}` for `d ∉ T`) has at most `4 M` partners in `A` at any distance `d`.
2. In orthonormal coordinates with `a = (0, 0)` and `b = (D, 0)`, every `x ∈ A \ {a, b}` lies in the
   open strip `0 < x₀ < D`, so each circle `S(a, r)` or `S(b, r)` intersected with `A \ {a, b}` lies
   strictly in an open semicircle where the second coordinate `x₁` is injective.
3. Trimming the `t = 8 M^2` highest-`x₁` and `t` lowest-`x₁` points from each of the `≤ 2 M` arcs
   (plus `{a, b}`) produces a boundary set `E ⊆ A` of size `≤ 2 + 4 M t ≤ n / (4 M)`.
   Every distance `d ∉ T` exceeding `W = diam(A \ E)` only occurs on pairs touching `E`, hence has
   `pairMultiplicity A d ≤ 4 M * |E| ≤ n` (rare).
4. Let `(u, v)` achieve `dist u v = W` in `A \ E`. On the open semicircle containing `u`, pure
   quadratic algebra shows that either all `≥ t` points strictly above `u` in `x₁`, or all `≥ t`
   points strictly below `u` in `x₁`, lie strictly farther from `v` than `W`. Since `v ∉ {a, b}` has
   at most `4 M` partners at any distance, this yields at least `t / (4 M) = 2 M` distinct distances
   `> W`, of which at least `2 M - M = M` lie outside `T` and are therefore rare.
-/

namespace Erdos132R3H2R1H3

open Finset Filter
open scoped Classical InnerProductSpace
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

private lemma lt_of_sq_lt_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) : a < b := by
  nlinarith

private lemma dist_sq_coords (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

private lemma circle_inter_le_two (o p : EuclideanSpace ℝ (Fin 2)) (hpo : p ≠ o) (r d : ℝ)
    (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hS : ∀ x ∈ S, dist x o = r ∧ dist x p = d) : S.card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, h12, h13, h23⟩ := two_lt_card.mp hgt
  let v0 : ℝ := p 0 - o 0
  let v1 : ℝ := p 1 - o 1
  have hv_ne : v0 ≠ 0 ∨ v1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hpo
    ext i
    fin_cases i
    · change p 0 = o 0; linarith [h.1]
    · change p 1 = o 1; linarith [h.2]
  have heq_pt : ∀ x ∈ S,
      (x 0 - o 0) ^ 2 + (x 1 - o 1) ^ 2 = r ^ 2 ∧
      2 * v0 * (x 0 - o 0) + 2 * v1 * (x 1 - o 1) = r ^ 2 + v0 ^ 2 + v1 ^ 2 - d ^ 2 := by
    intro x hx
    obtain ⟨hxo, hxp⟩ := hS x hx
    have h1 : (x 0 - o 0) ^ 2 + (x 1 - o 1) ^ 2 = r ^ 2 := by
      have := dist_sq_coords x o; rw [hxo] at this; linarith
    have h2 : (x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2 = d ^ 2 := by
      have := dist_sq_coords x p; rw [hxp] at this; linarith
    have hxp0 : x 0 - p 0 = (x 0 - o 0) - v0 := by dsimp [v0]; ring
    have hxp1 : x 1 - p 1 = (x 1 - o 1) - v1 := by dsimp [v1]; ring
    rw [hxp0, hxp1] at h2
    exact ⟨h1, by nlinarith⟩
  have ⟨hq1, hl1⟩ := heq_pt x₁ hx₁
  have ⟨hq2, hl2⟩ := heq_pt x₂ hx₂
  have ⟨hq3, hl3⟩ := heq_pt x₃ hx₃
  let C : ℝ := r ^ 2 + v0 ^ 2 + v1 ^ 2 - d ^ 2
  have quad_three : ∀ (A B K t₁ t₂ t₃ : ℝ), 0 < A →
      A * t₁ ^ 2 + B * t₁ + K = 0 →
      A * t₂ ^ 2 + B * t₂ + K = 0 →
      A * t₃ ^ 2 + B * t₃ + K = 0 →
      t₁ = t₂ ∨ t₁ = t₃ ∨ t₂ = t₃ := by
    intro A B K t₁ t₂ t₃ hA e1 e2 e3
    by_contra h
    push Not at h
    obtain ⟨hne12, hne13, hne23⟩ := h
    have f12 : (t₁ - t₂) * (A * (t₁ + t₂) + B) = 0 := by nlinarith
    have f13 : (t₁ - t₃) * (A * (t₁ + t₃) + B) = 0 := by nlinarith
    have s12 : A * (t₁ + t₂) + B = 0 := (mul_eq_zero.mp f12).resolve_left (sub_ne_zero.mpr hne12)
    have s13 : A * (t₁ + t₃) + B = 0 := (mul_eq_zero.mp f13).resolve_left (sub_ne_zero.mpr hne13)
    have hA23 : A * (t₂ - t₃) = 0 := by linarith
    exact hne23 (sub_eq_zero.mp ((mul_eq_zero.mp hA23).resolve_left hA.ne'))
  have ext2 : ∀ x y : EuclideanSpace ℝ (Fin 2), x 0 = y 0 → x 1 = y 1 → x = y := by
    intro x y h0 h1; ext i; fin_cases i <;> assumption
  rcases hv_ne with hv0 | hv1
  · have hApos : 0 < 4 * (v0 ^ 2 + v1 ^ 2) := by positivity
    have hpoly : ∀ x : EuclideanSpace ℝ (Fin 2),
        (x 0 - o 0) ^ 2 + (x 1 - o 1) ^ 2 = r ^ 2 →
        2 * v0 * (x 0 - o 0) + 2 * v1 * (x 1 - o 1) = C →
        4 * (v0 ^ 2 + v1 ^ 2) * (x 1 - o 1) ^ 2 + (-4 * C * v1) * (x 1 - o 1) +
          (C ^ 2 - 4 * v0 ^ 2 * r ^ 2) = 0 := by
      intro x hq hl
      linear_combination (4 * v0 ^ 2) * hq - (2 * v0 * (x 0 - o 0) - 2 * v1 * (x 1 - o 1) + C) * hl
    have hcases := quad_three _ _ _ (x₁ 1 - o 1) (x₂ 1 - o 1) (x₃ 1 - o 1) hApos
      (hpoly x₁ hq1 hl1) (hpoly x₂ hq2 hl2) (hpoly x₃ hq3 hl3)
    have hsame : ∀ x y : EuclideanSpace ℝ (Fin 2),
        2 * v0 * (x 0 - o 0) + 2 * v1 * (x 1 - o 1) = C →
        2 * v0 * (y 0 - o 0) + 2 * v1 * (y 1 - o 1) = C →
        x 1 - o 1 = y 1 - o 1 → x = y := by
      intro x y hx hy h1
      have h2v0 : 2 * v0 * (x 0 - y 0) = 0 := by linear_combination hx - hy - (2 * v1) * h1
      have hx0 : x 0 = y 0 := sub_eq_zero.mp ((mul_eq_zero.mp h2v0).resolve_left (by positivity))
      exact ext2 x y hx0 (by linarith)
    rcases hcases with h | h | h
    · exact h12 (hsame x₁ x₂ hl1 hl2 h)
    · exact h13 (hsame x₁ x₃ hl1 hl3 h)
    · exact h23 (hsame x₂ x₃ hl2 hl3 h)
  · have hApos : 0 < 4 * (v0 ^ 2 + v1 ^ 2) := by positivity
    have hpoly : ∀ x : EuclideanSpace ℝ (Fin 2),
        (x 0 - o 0) ^ 2 + (x 1 - o 1) ^ 2 = r ^ 2 →
        2 * v0 * (x 0 - o 0) + 2 * v1 * (x 1 - o 1) = C →
        4 * (v0 ^ 2 + v1 ^ 2) * (x 0 - o 0) ^ 2 + (-4 * C * v0) * (x 0 - o 0) +
          (C ^ 2 - 4 * v1 ^ 2 * r ^ 2) = 0 := by
      intro x hq hl
      linear_combination (4 * v1 ^ 2) * hq - (2 * v1 * (x 1 - o 1) - 2 * v0 * (x 0 - o 0) + C) * hl
    have hcases := quad_three _ _ _ (x₁ 0 - o 0) (x₂ 0 - o 0) (x₃ 0 - o 0) hApos
      (hpoly x₁ hq1 hl1) (hpoly x₂ hq2 hl2) (hpoly x₃ hq3 hl3)
    have hsame : ∀ x y : EuclideanSpace ℝ (Fin 2),
        2 * v0 * (x 0 - o 0) + 2 * v1 * (x 1 - o 1) = C →
        2 * v0 * (y 0 - o 0) + 2 * v1 * (y 1 - o 1) = C →
        x 0 - o 0 = y 0 - o 0 → x = y := by
      intro x y hx hy h0
      have h2v1 : 2 * v1 * (x 1 - y 1) = 0 := by linear_combination hx - hy - (2 * v0) * h0
      have hx1 : x 1 = y 1 := sub_eq_zero.mp ((mul_eq_zero.mp h2v1).resolve_left (by positivity))
      exact ext2 x y (by linarith) hx1
    rcases hcases with h | h | h
    · exact h12 (hsame x₁ x₂ hl1 hl2 h)
    · exact h13 (hsame x₁ x₃ hl1 hl3 h)
    · exact h23 (hsame x₂ x₃ hl2 hl3 h)

/-- Degree bound for any `x ∉ {a, b}` at any distance `d`, and for `x ∈ {a, b}` when `d ∉ T`. -/
private lemma deg_le_four_mul {A : Finset (EuclideanSpace ℝ (Fin 2))}
    {a b : EuclideanSpace ℝ (Fin 2)} {T : Finset ℝ} {M : ℕ}
    (hab : a ≠ b) (hT : T.card ≤ M)
    (hcov : ∀ x ∈ A, dist a x ∈ T ∨ dist b x ∈ T)
    (x : EuclideanSpace ℝ (Fin 2)) (d : ℝ)
    (hx : (x ≠ a ∧ x ≠ b) ∨ d ∉ T) :
    (A.filter (fun y => dist x y = d)).card ≤ 4 * M := by
  have hbound_center : ∀ (c : EuclideanSpace ℝ (Fin 2)), x ≠ c →
      (A.filter (fun y => dist x y = d ∧ dist c y ∈ T)).card ≤ 2 * M := by
    intro c hxc
    have hsub : A.filter (fun y => dist x y = d ∧ dist c y ∈ T) ⊆
        T.biUnion (fun r => A.filter (fun y => dist y c = r ∧ dist y x = d)) := by
      intro y hy
      rcases mem_filter.mp hy with ⟨hyA, hyd, hyT⟩
      refine mem_biUnion.mpr ⟨dist c y, hyT, mem_filter.mpr ⟨hyA, dist_comm y c, ?_⟩⟩
      rw [dist_comm, hyd]
    calc (A.filter (fun y => dist x y = d ∧ dist c y ∈ T)).card
        ≤ (T.biUnion (fun r => A.filter (fun y => dist y c = r ∧ dist y x = d))).card :=
          card_le_card hsub
      _ ≤ ∑ r ∈ T, (A.filter (fun y => dist y c = r ∧ dist y x = d)).card := card_biUnion_le
      _ ≤ ∑ _r ∈ T, 2 := sum_le_sum fun r _ =>
          circle_inter_le_two c x hxc r d _ (fun y hy => (mem_filter.mp hy).2)
      _ = 2 * T.card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * M := Nat.mul_le_mul_left 2 hT
  rcases hx with ⟨hxa, hxb⟩ | hdT
  · have hsub : A.filter (fun y => dist x y = d) ⊆
        A.filter (fun y => dist x y = d ∧ dist a y ∈ T) ∪
        A.filter (fun y => dist x y = d ∧ dist b y ∈ T) := by
      intro y hy
      rcases mem_filter.mp hy with ⟨hyA, hyd⟩
      rcases hcov y hyA with ha | hb
      · exact mem_union_left _ (mem_filter.mpr ⟨hyA, hyd, ha⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hyA, hyd, hb⟩)
    calc (A.filter (fun y => dist x y = d)).card
        ≤ (A.filter (fun y => dist x y = d ∧ dist a y ∈ T) ∪
            A.filter (fun y => dist x y = d ∧ dist b y ∈ T)).card := card_le_card hsub
      _ ≤ (A.filter (fun y => dist x y = d ∧ dist a y ∈ T)).card +
            (A.filter (fun y => dist x y = d ∧ dist b y ∈ T)).card := card_union_le _ _
      _ ≤ 2 * M + 2 * M := Nat.add_le_add (hbound_center a hxa) (hbound_center b hxb)
      _ = 4 * M := by omega
  · by_cases hxa : x = a
    · subst hxa
      have hsub : A.filter (fun y => dist x y = d) ⊆
          A.filter (fun y => dist x y = d ∧ dist b y ∈ T) := by
        intro y hy
        rcases mem_filter.mp hy with ⟨hyA, hyd⟩
        rcases hcov y hyA with ha | hb
        · rw [hyd] at ha; exact absurd ha hdT
        · exact mem_filter.mpr ⟨hyA, hyd, hb⟩
      exact (card_le_card hsub).trans ((hbound_center b hab).trans (by omega))
    · by_cases hxb : x = b
      · subst hxb
        have hsub : A.filter (fun y => dist x y = d) ⊆
            A.filter (fun y => dist x y = d ∧ dist a y ∈ T) := by
          intro y hy
          rcases mem_filter.mp hy with ⟨hyA, hyd⟩
          rcases hcov y hyA with ha | hb
          · exact mem_filter.mpr ⟨hyA, hyd, ha⟩
          · rw [hyd] at hb; exact absurd hb hdT
        exact (card_le_card hsub).trans ((hbound_center a (Ne.symm hab)).trans (by omega))
      · have hsub : A.filter (fun y => dist x y = d) ⊆
            A.filter (fun y => dist x y = d ∧ dist a y ∈ T) ∪
            A.filter (fun y => dist x y = d ∧ dist b y ∈ T) := by
          intro y hy
          rcases mem_filter.mp hy with ⟨hyA, hyd⟩
          rcases hcov y hyA with ha | hb
          · exact mem_union_left _ (mem_filter.mpr ⟨hyA, hyd, ha⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨hyA, hyd, hb⟩)
        calc (A.filter (fun y => dist x y = d)).card
            ≤ (A.filter (fun y => dist x y = d ∧ dist a y ∈ T) ∪
                A.filter (fun y => dist x y = d ∧ dist b y ∈ T)).card := card_le_card hsub
          _ ≤ (A.filter (fun y => dist x y = d ∧ dist a y ∈ T)).card +
                (A.filter (fun y => dist x y = d ∧ dist b y ∈ T)).card := card_union_le _ _
          _ ≤ 2 * M + 2 * M := Nat.add_le_add (hbound_center a hxa) (hbound_center b hxb)
          _ = 4 * M := by omega

/-- Pure algebraic semicircle monotonicity: on the right open semicircle `x₀ > 0`, `x₀^2 + x₁^2 = r^2`,
for any `v = (v₀, v₁)` with `v₀ > 0`, either all points strictly above `u` in `x₁` or all points
strictly below `u` in `x₁` are strictly farther from `v` than `u`. -/
private lemma semicircle_farther {u₀ u₁ v₀ v₁ r : ℝ}
    (hu₀ : 0 < u₀) (hv₀ : 0 < v₀) (hu : u₀ ^ 2 + u₁ ^ 2 = r ^ 2) :
    (∀ y₀ y₁ : ℝ, 0 < y₀ → y₀ ^ 2 + y₁ ^ 2 = r ^ 2 → u₁ < y₁ →
      (u₀ - v₀) ^ 2 + (u₁ - v₁) ^ 2 < (y₀ - v₀) ^ 2 + (y₁ - v₁) ^ 2) ∨
    (∀ y₀ y₁ : ℝ, 0 < y₀ → y₀ ^ 2 + y₁ ^ 2 = r ^ 2 → y₁ < u₁ →
      (u₀ - v₀) ^ 2 + (u₁ - v₁) ^ 2 < (y₀ - v₀) ^ 2 + (y₁ - v₁) ^ 2) := by
  by_cases hs : u₀ * v₁ ≤ u₁ * v₀
  · left
    intro y₀ y₁ _ hy hlt
    have hdiff : 0 < (u₀ - y₀) ^ 2 + (u₁ - y₁) ^ 2 := by nlinarith
    have h1 : (u₁ - y₁) * (u₀ * v₁) ≥ (u₁ - y₁) * (u₁ * v₀) := by nlinarith
    have h2 : u₀ * ((u₀ - y₀) * v₀ + (u₁ - y₁) * v₁) ≥
        v₀ * (u₀ * (u₀ - y₀) + u₁ * (u₁ - y₁)) := by nlinarith
    have h3 : 2 * (u₀ * (u₀ - y₀) + u₁ * (u₁ - y₁)) = (u₀ - y₀) ^ 2 + (u₁ - y₁) ^ 2 := by
      nlinarith
    have h4 : 0 < (u₀ - y₀) * v₀ + (u₁ - y₁) * v₁ := by nlinarith
    nlinarith
  · right
    intro y₀ y₁ _ hy hlt
    have hs' : u₁ * v₀ ≤ u₀ * v₁ := le_of_not_ge hs
    have hdiff : 0 < (u₀ - y₀) ^ 2 + (u₁ - y₁) ^ 2 := by nlinarith
    have h1 : (u₁ - y₁) * (u₀ * v₁) ≥ (u₁ - y₁) * (u₁ * v₀) := by nlinarith
    have h2 : u₀ * ((u₀ - y₀) * v₀ + (u₁ - y₁) * v₁) ≥
        v₀ * (u₀ * (u₀ - y₀) + u₁ * (u₁ - y₁)) := by nlinarith
    have h3 : 2 * (u₀ * (u₀ - y₀) + u₁ * (u₁ - y₁)) = (u₀ - y₀) ^ 2 + (u₁ - y₁) ^ 2 := by
      nlinarith
    have h4 : 0 < (u₀ - y₀) * v₀ + (u₁ - y₁) * v₁ := by nlinarith
    nlinarith

/-- If `f` is injective on `S`, at most `t` elements of `S` have fewer than `t` elements strictly
above them under `f`. -/
private lemma card_top_le {α : Type*} (S : Finset α) (f : α → ℝ) (t : ℕ)
    (hinj : Set.InjOn f (S : Set α)) :
    (S.filter (fun x => (S.filter (fun y => f x < f y)).card < t)).card ≤ t := by
  let rank (x : α) : ℕ := (S.filter (fun y => f x < f y)).card
  have hmaps : Set.MapsTo rank
      ((S.filter (fun x => rank x < t)) : Set α) (Finset.range t : Set ℕ) := by
    intro x hx
    simp only [mem_coe, mem_filter, mem_range] at hx ⊢
    exact hx.2
  have hrinj : Set.InjOn rank ((S.filter (fun x => rank x < t)) : Set α) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hx₁S : x₁ ∈ S := (mem_filter.mp (mem_coe.mp hx₁)).1
    have hx₂S : x₂ ∈ S := (mem_filter.mp (mem_coe.mp hx₂)).1
    by_contra hne
    have hne_f : f x₁ ≠ f x₂ := fun hf => hne (hinj hx₁S hx₂S hf)
    rcases lt_or_gt_of_ne hne_f with hlt | hlt
    · have hss : S.filter (fun y => f x₂ < f y) ⊂ S.filter (fun y => f x₁ < f y) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro y hy
          rcases mem_filter.mp hy with ⟨hyS, hy2⟩
          exact mem_filter.mpr ⟨hyS, hlt.trans hy2⟩
        · intro hEq
          have hmem : x₂ ∈ S.filter (fun y => f x₁ < f y) := mem_filter.mpr ⟨hx₂S, hlt⟩
          rw [← hEq] at hmem
          exact lt_irrefl (f x₂) (mem_filter.mp hmem).2
      have hcard_lt : rank x₂ < rank x₁ := card_lt_card hss
      omega
    · have hss : S.filter (fun y => f x₁ < f y) ⊂ S.filter (fun y => f x₂ < f y) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro y hy
          rcases mem_filter.mp hy with ⟨hyS, hy1⟩
          exact mem_filter.mpr ⟨hyS, hlt.trans hy1⟩
        · intro hEq
          have hmem : x₁ ∈ S.filter (fun y => f x₂ < f y) := mem_filter.mpr ⟨hx₁S, hlt⟩
          rw [← hEq] at hmem
          exact lt_irrefl (f x₁) (mem_filter.mp hmem).2
      have hcard_lt : rank x₁ < rank x₂ := card_lt_card hss
      omega
  calc (S.filter (fun x => rank x < t)).card
      ≤ (Finset.range t).card := card_le_card_of_injOn rank hmaps hrinj
    _ = t := card_range t

private lemma card_bot_le {α : Type*} (S : Finset α) (f : α → ℝ) (t : ℕ)
    (hinj : Set.InjOn f (S : Set α)) :
    (S.filter (fun x => (S.filter (fun y => f y < f x)).card < t)).card ≤ t := by
  have hinj' : Set.InjOn (fun x => -f x) (S : Set α) := by
    intro x hx y hy h
    exact hinj hx hy (neg_inj.mp h)
  simpa only [neg_lt_neg_iff] using card_top_le S (fun x => -f x) t hinj'

end Erdos132R3H2R1H3

open Finset Filter Erdos132R3H2R1H3
open scoped Classical InnerProductSpace
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

theorem OMA.solution : OMA.R_erdos_132_R3_H2_R1.H3 := by
  intro M
  by_cases hM0 : M = 0
  · subst hM0
    filter_upwards with n A a b D T _ _ _ _ _ _ _ _
    exact Nat.zero_le _
  have hMpos : 1 ≤ M := by omega
  let t : ℕ := 8 * M ^ 2
  let N : ℕ := 4 * M * (2 + 4 * M * t) + 2
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  intro A a b D T hcard ha hb hab hdiam hmid hT hcov
  have hDpos : 0 < D := by
    rcases hmid with ⟨p, _, q, _, h1, h2⟩
    linarith
  have hab_ne : a ≠ b := by
    rintro rfl
    rw [dist_self] at hab
    linarith
  -- Orthonormal frame with a = (0, 0), b = (D, 0)
  let e1 : EuclideanSpace ℝ (Fin 2) := D⁻¹ • (b - a)
  let e2 : EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-(e1 1), e1 0]
  have he1_sq : e1 0 ^ 2 + e1 1 ^ 2 = 1 := by
    have hnorm : ‖e1‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hDpos), ← dist_eq_norm,
        dist_comm, hab, inv_mul_cancel₀ hDpos.ne']
    have hsq : ‖e1‖ ^ 2 = e1 0 ^ 2 + e1 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm] at hsq
    linarith
  have he2_0 : e2 0 = -(e1 1) := rfl
  have he2_1 : e2 1 = e1 0 := rfl
  let c0 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (x 0 - a 0) * e1 0 + (x 1 - a 1) * e1 1
  let c1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (x 0 - a 0) * e2 0 + (x 1 - a 1) * e2 1
  have hdist_c : ∀ x y : EuclideanSpace ℝ (Fin 2),
      dist x y ^ 2 = (c0 x - c0 y) ^ 2 + (c1 x - c1 y) ^ 2 := by
    intro x y
    rw [dist_sq_coords]
    dsimp [c0, c1]
    rw [he2_0, he2_1]
    have hx : (x 0 - a 0) - (y 0 - a 0) = x 0 - y 0 := by ring
    have hy : (x 1 - a 1) - (y 1 - a 1) = x 1 - y 1 := by ring
    calc (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2
        = ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) * (e1 0 ^ 2 + e1 1 ^ 2) := by rw [he1_sq, mul_one]
      _ = ((x 0 - y 0) * e1 0 + (x 1 - y 1) * e1 1) ^ 2 +
            ((x 0 - y 0) * -(e1 1) + (x 1 - y 1) * e1 0) ^ 2 := by ring
      _ = _ := by ring
  have hc0_a : c0 a = 0 := by simp [c0]
  have hc1_a : c1 a = 0 := by simp [c1]
  have hc0_b : c0 b = D := by
    dsimp [c0, e1]
    have h0 : (b - a) 0 = b 0 - a 0 := rfl
    have h1 : (b - a) 1 = b 1 - a 1 := rfl
    have hba : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 = D ^ 2 := by
      have := dist_sq_coords b a
      rw [dist_comm, hab] at this
      linarith
    change (b 0 - a 0) * (D⁻¹ * (b 0 - a 0)) + (b 1 - a 1) * (D⁻¹ * (b 1 - a 1)) = D
    have hne : D ≠ 0 := hDpos.ne'
    field_simp [hne]
    linarith
  have hc1_b : c1 b = 0 := by
    dsimp [c1]
    rw [he2_0, he2_1]
    change (b 0 - a 0) * -(D⁻¹ * (b 1 - a 1)) + (b 1 - a 1) * (D⁻¹ * (b 0 - a 0)) = 0
    ring
  have hdist_a : ∀ x : EuclideanSpace ℝ (Fin 2), dist a x ^ 2 = c0 x ^ 2 + c1 x ^ 2 := by
    intro x
    rw [dist_comm, hdist_c x a, hc0_a, hc1_a]
    ring
  have hdist_b : ∀ x : EuclideanSpace ℝ (Fin 2), dist b x ^ 2 = (D - c0 x) ^ 2 + c1 x ^ 2 := by
    intro x
    rw [dist_comm, hdist_c x b, hc0_b, hc1_b]
    ring
  have hc0_pos : ∀ x ∈ A, x ≠ a → 0 < c0 x := by
    intro x hx hxa
    have hpos : 0 < dist a x ^ 2 := sq_pos_of_pos (dist_pos.mpr (Ne.symm hxa))
    have hle : dist b x ^ 2 ≤ D ^ 2 := sq_le_sq₀ dist_nonneg hDpos.le |>.mpr (hdiam b hb x hx)
    have ha_sq := hdist_a x
    have hb_sq := hdist_b x
    nlinarith
  have hc0_lt_D : ∀ x ∈ A, x ≠ b → c0 x < D := by
    intro x hx hxb
    have hpos : 0 < dist b x ^ 2 := sq_pos_of_pos (dist_pos.mpr (Ne.symm hxb))
    have hle : dist a x ^ 2 ≤ D ^ 2 := sq_le_sq₀ dist_nonneg hDpos.le |>.mpr (hdiam a ha x hx)
    have ha_sq := hdist_a x
    have hb_sq := hdist_b x
    nlinarith
  -- Construct trimmed arcs and boundary set E
  let A' : Finset (EuclideanSpace ℝ (Fin 2)) := (A.erase a).erase b
  let Sa (r : ℝ) : Finset (EuclideanSpace ℝ (Fin 2)) := A'.filter (fun x => dist a x = r)
  let Sb (r : ℝ) : Finset (EuclideanSpace ℝ (Fin 2)) := A'.filter (fun x => dist b x = r)
  let top (S : Finset (EuclideanSpace ℝ (Fin 2))) : Finset (EuclideanSpace ℝ (Fin 2)) :=
    S.filter (fun x => (S.filter (fun y => c1 x < c1 y)).card < t)
  let bot (S : Finset (EuclideanSpace ℝ (Fin 2))) : Finset (EuclideanSpace ℝ (Fin 2)) :=
    S.filter (fun x => (S.filter (fun y => c1 y < c1 x)).card < t)
  have hSa_inj : ∀ r : ℝ, Set.InjOn c1 (Sa r : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro r x hx y hy h1
    rcases mem_filter.mp (mem_coe.mp hx) with ⟨hxA', hxr⟩
    rcases mem_filter.mp (mem_coe.mp hy) with ⟨hyA', hyr⟩
    have hxA : x ∈ A := mem_of_mem_erase (mem_of_mem_erase hxA')
    have hyA : y ∈ A := mem_of_mem_erase (mem_of_mem_erase hyA')
    have hxa : x ≠ a := (mem_erase.mp (mem_of_mem_erase hxA')).1
    have hya : y ≠ a := (mem_erase.mp (mem_of_mem_erase hyA')).1
    have hx0 : 0 < c0 x := hc0_pos x hxA hxa
    have hy0 : 0 < c0 y := hc0_pos y hyA hya
    have hsqx : c0 x ^ 2 + c1 x ^ 2 = r ^ 2 := by rw [← hdist_a x, hxr]
    have hsqy : c0 y ^ 2 + c1 y ^ 2 = r ^ 2 := by rw [← hdist_a y, hyr]
    have hsq : (c0 x - c0 y) * (c0 x + c0 y) = 0 := by
      linear_combination hsqx - hsqy - (c1 x + c1 y) * h1
    have h0 : c0 x = c0 y := sub_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right (by linarith))
    have hd0 : dist x y ^ 2 = 0 := by rw [hdist_c x y, h0, h1]; ring
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp hd0)
  have hSb_inj : ∀ r : ℝ, Set.InjOn c1 (Sb r : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro r x hx y hy h1
    rcases mem_filter.mp (mem_coe.mp hx) with ⟨hxA', hxr⟩
    rcases mem_filter.mp (mem_coe.mp hy) with ⟨hyA', hyr⟩
    have hxA : x ∈ A := mem_of_mem_erase (mem_of_mem_erase hxA')
    have hyA : y ∈ A := mem_of_mem_erase (mem_of_mem_erase hyA')
    have hxb : x ≠ b := (mem_erase.mp hxA').1
    have hyb : y ≠ b := (mem_erase.mp hyA').1
    have hx0 : c0 x < D := hc0_lt_D x hxA hxb
    have hy0 : c0 y < D := hc0_lt_D y hyA hyb
    have hsqx : (D - c0 x) ^ 2 + c1 x ^ 2 = r ^ 2 := by rw [← hdist_b x, hxr]
    have hsqy : (D - c0 y) ^ 2 + c1 y ^ 2 = r ^ 2 := by rw [← hdist_b y, hyr]
    have hsq : ((D - c0 x) - (D - c0 y)) * ((D - c0 x) + (D - c0 y)) = 0 := by
      linear_combination hsqx - hsqy - (c1 x + c1 y) * h1
    have h0 : c0 x = c0 y := by
      have hsub := (mul_eq_zero.mp hsq).resolve_right (by linarith)
      linarith
    have hd0 : dist x y ^ 2 = 0 := by rw [hdist_c x y, h0, h1]; ring
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp hd0)
  let E : Finset (EuclideanSpace ℝ (Fin 2)) :=
    {a, b} ∪ T.biUnion (fun r => (top (Sa r) ∪ bot (Sa r)) ∪ (top (Sb r) ∪ bot (Sb r)))
  have hE_sub : E ⊆ A := by
    intro x hx
    rcases mem_union.mp hx with habx | hbi
    · simp only [mem_insert, mem_singleton] at habx
      rcases habx with rfl | rfl <;> assumption
    · rcases mem_biUnion.mp hbi with ⟨r, _, hxr⟩
      have hfrom : ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), S ⊆ A' → x ∈ top S ∪ bot S → x ∈ A := by
        intro S hS hmem
        have hxS : x ∈ S := by
          rcases mem_union.mp hmem with h1 | h2
          · exact (mem_filter.mp h1).1
          · exact (mem_filter.mp h2).1
        exact mem_of_mem_erase (mem_of_mem_erase (hS hxS))
      rcases mem_union.mp hxr with hSa | hSb
      · exact hfrom (Sa r) (filter_subset _ _) hSa
      · exact hfrom (Sb r) (filter_subset _ _) hSb
  have hE_card : E.card ≤ 2 + 4 * M * t := by
    have hpiece : ∀ r ∈ T, ((top (Sa r) ∪ bot (Sa r)) ∪ (top (Sb r) ∪ bot (Sb r))).card ≤ 4 * t := by
      intro r _
      have h1 : (top (Sa r)).card ≤ t := card_top_le (Sa r) c1 t (hSa_inj r)
      have h2 : (bot (Sa r)).card ≤ t := card_bot_le (Sa r) c1 t (hSa_inj r)
      have h3 : (top (Sb r)).card ≤ t := card_top_le (Sb r) c1 t (hSb_inj r)
      have h4 : (bot (Sb r)).card ≤ t := card_bot_le (Sb r) c1 t (hSb_inj r)
      calc ((top (Sa r) ∪ bot (Sa r)) ∪ (top (Sb r) ∪ bot (Sb r))).card
          ≤ (top (Sa r) ∪ bot (Sa r)).card + (top (Sb r) ∪ bot (Sb r)).card := card_union_le _ _
        _ ≤ ((top (Sa r)).card + (bot (Sa r)).card) + ((top (Sb r)).card + (bot (Sb r)).card) :=
            Nat.add_le_add (card_union_le _ _) (card_union_le _ _)
        _ ≤ 4 * t := by omega
    calc E.card
        ≤ ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))).card +
            (T.biUnion (fun r => (top (Sa r) ∪ bot (Sa r)) ∪ (top (Sb r) ∪ bot (Sb r)))).card :=
          card_union_le _ _
      _ ≤ 2 + ∑ r ∈ T, ((top (Sa r) ∪ bot (Sa r)) ∪ (top (Sb r) ∪ bot (Sb r))).card :=
          Nat.add_le_add card_le_two card_biUnion_le
      _ ≤ 2 + ∑ _r ∈ T, (4 * t) := Nat.add_le_add_left (sum_le_sum hpiece) 2
      _ = 2 + T.card * (4 * t) := by rw [sum_const, smul_eq_mul]
      _ ≤ 2 + M * (4 * t) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hT) 2
      _ = 2 + 4 * M * t := by ring
  -- Non-boundary set B = A \ E has size >= 2
  let B : Finset (EuclideanSpace ℝ (Fin 2)) := A \ E
  have hB_card : 2 ≤ B.card := by
    have hadd : B.card + E.card = A.card := card_sdiff_add_card_eq_card hE_sub
    have h4M : 1 ≤ 4 * M := by omega
    have hE_le : E.card + 2 ≤ N := by
      have : 2 + 4 * M * t ≤ 4 * M * (2 + 4 * M * t) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    omega
  -- Diameter W of B achieved by u, v ∈ B
  obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ := one_lt_card.mp hB_card
  let B_dists := B.offDiag.image (fun p => dist p.1 p.2)
  have hBd_ne : B_dists.Nonempty :=
    ⟨dist u₀ v₀, mem_image.mpr ⟨(u₀, v₀), mem_offDiag.mpr ⟨hu₀, hv₀, huv₀⟩, rfl⟩⟩
  let W : ℝ := B_dists.max' hBd_ne
  have hW_mem : W ∈ B_dists := max'_mem B_dists hBd_ne
  obtain ⟨⟨u, v⟩, huv_off, huv_dist⟩ := mem_image.mp hW_mem
  obtain ⟨huB, hvB, huv_ne⟩ := mem_offDiag.mp huv_off
  have hW_pos : 0 < W := by
    rw [← huv_dist]
    exact dist_pos.mpr huv_ne
  have hW_bound : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ W := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy; rw [dist_self]; exact hW_pos.le
    · exact le_max' B_dists _ (mem_image.mpr ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩)
  -- Unpack u, v ∈ B = A \ E
  have huA : u ∈ A := (mem_sdiff.mp huB).1
  have huE : u ∉ E := (mem_sdiff.mp huB).2
  have hvA : v ∈ A := (mem_sdiff.mp hvB).1
  have hvE : v ∉ E := (mem_sdiff.mp hvB).2
  have hua : u ≠ a := fun h => huE (mem_union_left _ (by simp [h]))
  have hub : u ≠ b := fun h => huE (mem_union_left _ (by simp [h]))
  have hva : v ≠ a := fun h => hvE (mem_union_left _ (by simp [h]))
  have hvb : v ≠ b := fun h => hvE (mem_union_left _ (by simp [h]))
  have huA' : u ∈ A' := mem_erase.mpr ⟨hub, mem_erase.mpr ⟨hua, huA⟩⟩
  -- Find a set Y ⊆ A of size >= t with dist v y > W for all y ∈ Y
  have hexists_Y : ∃ Y : Finset (EuclideanSpace ℝ (Fin 2)),
      Y ⊆ A ∧ t ≤ Y.card ∧ ∀ y ∈ Y, W < dist v y := by
    rcases hcov u huA with haT | hbT
    · set r := dist a u
      have huSa : u ∈ Sa r := mem_filter.mpr ⟨huA', rfl⟩
      have hu_nottop : u ∉ top (Sa r) := fun h =>
        huE (mem_union_right _ (mem_biUnion.mpr ⟨r, haT, mem_union_left _ (mem_union_left _ h)⟩))
      have hu_notbot : u ∉ bot (Sa r) := fun h =>
        huE (mem_union_right _ (mem_biUnion.mpr ⟨r, haT, mem_union_left _ (mem_union_right _ h)⟩))
      have hge_top : t ≤ ((Sa r).filter (fun y => c1 u < c1 y)).card := by
        by_contra hlt
        push Not at hlt
        exact hu_nottop (mem_filter.mpr ⟨huSa, hlt⟩)
      have hge_bot : t ≤ ((Sa r).filter (fun y => c1 y < c1 u)).card := by
        by_contra hlt
        push Not at hlt
        exact hu_notbot (mem_filter.mpr ⟨huSa, hlt⟩)
      have hsemi := semicircle_farther (v₁ := c1 v) (hc0_pos u huA hua) (hc0_pos v hvA hva)
        (show c0 u ^ 2 + c1 u ^ 2 = r ^ 2 by rw [← hdist_a u])
      rcases hsemi with hup | hdn
      · refine ⟨(Sa r).filter (fun y => c1 u < c1 y), ?_, hge_top, ?_⟩
        · intro y hy
          exact mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp (mem_filter.mp hy).1).1)
        · intro y hy
          rcases mem_filter.mp hy with ⟨hySa, hlt⟩
          rcases mem_filter.mp hySa with ⟨hyA', hyr⟩
          have hyA : y ∈ A := mem_of_mem_erase (mem_of_mem_erase hyA')
          have hya : y ≠ a := (mem_erase.mp (mem_of_mem_erase hyA')).1
          have hsq : dist u v ^ 2 < dist y v ^ 2 := by
            rw [hdist_c u v, hdist_c y v]
            exact hup (c0 y) (c1 y) (hc0_pos y hyA hya)
              (by rw [← hdist_a y, hyr]) hlt
          rw [huv_dist, dist_comm y v] at hsq
          exact lt_of_sq_lt_sq_nonneg dist_nonneg hsq
      · refine ⟨(Sa r).filter (fun y => c1 y < c1 u), ?_, hge_bot, ?_⟩
        · intro y hy
          exact mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp (mem_filter.mp hy).1).1)
        · intro y hy
          rcases mem_filter.mp hy with ⟨hySa, hlt⟩
          rcases mem_filter.mp hySa with ⟨hyA', hyr⟩
          have hyA : y ∈ A := mem_of_mem_erase (mem_of_mem_erase hyA')
          have hya : y ≠ a := (mem_erase.mp (mem_of_mem_erase hyA')).1
          have hsq : dist u v ^ 2 < dist y v ^ 2 := by
            rw [hdist_c u v, hdist_c y v]
            exact hdn (c0 y) (c1 y) (hc0_pos y hyA hya)
              (by rw [← hdist_a y, hyr]) hlt
          rw [huv_dist, dist_comm y v] at hsq
          exact lt_of_sq_lt_sq_nonneg dist_nonneg hsq
    · set r := dist b u
      have huSb : u ∈ Sb r := mem_filter.mpr ⟨huA', rfl⟩
      have hu_nottop : u ∉ top (Sb r) := fun h =>
        huE (mem_union_right _ (mem_biUnion.mpr ⟨r, hbT, mem_union_right _ (mem_union_left _ h)⟩))
      have hu_notbot : u ∉ bot (Sb r) := fun h =>
        huE (mem_union_right _ (mem_biUnion.mpr ⟨r, hbT, mem_union_right _ (mem_union_right _ h)⟩))
      have hge_top : t ≤ ((Sb r).filter (fun y => c1 u < c1 y)).card := by
        by_contra hlt
        push Not at hlt
        exact hu_nottop (mem_filter.mpr ⟨huSb, hlt⟩)
      have hge_bot : t ≤ ((Sb r).filter (fun y => c1 y < c1 u)).card := by
        by_contra hlt
        push Not at hlt
        exact hu_notbot (mem_filter.mpr ⟨huSb, hlt⟩)
      have hsemi := semicircle_farther (v₁ := c1 v)
        (sub_pos.mpr (hc0_lt_D u huA hub)) (sub_pos.mpr (hc0_lt_D v hvA hvb))
        (show (D - c0 u) ^ 2 + c1 u ^ 2 = r ^ 2 by rw [← hdist_b u])
      rcases hsemi with hup | hdn
      · refine ⟨(Sb r).filter (fun y => c1 u < c1 y), ?_, hge_top, ?_⟩
        · intro y hy
          exact mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp (mem_filter.mp hy).1).1)
        · intro y hy
          rcases mem_filter.mp hy with ⟨hySb, hlt⟩
          rcases mem_filter.mp hySb with ⟨hyA', hyr⟩
          have hyA : y ∈ A := mem_of_mem_erase (mem_of_mem_erase hyA')
          have hyb : y ≠ b := (mem_erase.mp hyA').1
          have hsq : dist u v ^ 2 < dist y v ^ 2 := by
            have hstep := hup (D - c0 y) (c1 y) (sub_pos.mpr (hc0_lt_D y hyA hyb))
              (by rw [← hdist_b y, hyr]) hlt
            rw [hdist_c u v, hdist_c y v]
            linarith [show ((D - c0 u) - (D - c0 v)) ^ 2 = (c0 u - c0 v) ^ 2 by ring,
                      show ((D - c0 y) - (D - c0 v)) ^ 2 = (c0 y - c0 v) ^ 2 by ring]
          rw [huv_dist, dist_comm y v] at hsq
          exact lt_of_sq_lt_sq_nonneg dist_nonneg hsq
      · refine ⟨(Sb r).filter (fun y => c1 y < c1 u), ?_, hge_bot, ?_⟩
        · intro y hy
          exact mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp (mem_filter.mp hy).1).1)
        · intro y hy
          rcases mem_filter.mp hy with ⟨hySb, hlt⟩
          rcases mem_filter.mp hySb with ⟨hyA', hyr⟩
          have hyA : y ∈ A := mem_of_mem_erase (mem_of_mem_erase hyA')
          have hyb : y ≠ b := (mem_erase.mp hyA').1
          have hsq : dist u v ^ 2 < dist y v ^ 2 := by
            have hstep := hdn (D - c0 y) (c1 y) (sub_pos.mpr (hc0_lt_D y hyA hyb))
              (by rw [← hdist_b y, hyr]) hlt
            rw [hdist_c u v, hdist_c y v]
            linarith [show ((D - c0 u) - (D - c0 v)) ^ 2 = (c0 u - c0 v) ^ 2 by ring,
                      show ((D - c0 y) - (D - c0 v)) ^ 2 = (c0 y - c0 v) ^ 2 by ring]
          rw [huv_dist, dist_comm y v] at hsq
          exact lt_of_sq_lt_sq_nonneg dist_nonneg hsq
  obtain ⟨Y, hYA, hYcard, hYgt⟩ := hexists_Y
  let D_high : Finset ℝ := Y.image (fun y => dist v y)
  have hD_high_card : 2 * M ≤ D_high.card := by
    have hfib : Y.card ≤ D_high.card * (4 * M) := by
      calc Y.card
          = ∑ d ∈ D_high, (Y.filter (fun y => dist v y = d)).card :=
            card_eq_sum_card_fiberwise (fun y hy => mem_image_of_mem _ hy)
        _ ≤ ∑ _d ∈ D_high, (4 * M) := by
            refine sum_le_sum fun d _ => ?_
            have hsub : Y.filter (fun y => dist v y = d) ⊆ A.filter (fun y => dist v y = d) :=
              filter_subset_filter _ hYA
            exact (card_le_card hsub).trans (deg_le_four_mul hab_ne hT hcov v d (Or.inl ⟨hva, hvb⟩))
        _ = D_high.card * (4 * M) := by rw [sum_const, smul_eq_mul]
    have hmul : (2 * M) * (4 * M) ≤ D_high.card * (4 * M) := by
      have : (2 * M) * (4 * M) = t := by dsimp [t]; ring
      omega
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  let D_good : Finset ℝ := D_high \ T
  have hD_good_card : M ≤ D_good.card := by
    have h1 : D_high.card ≤ D_good.card + T.card := by
      have hsub : D_high ⊆ D_good ∪ T := by
        intro d hd
        by_cases hdT : d ∈ T
        · exact mem_union_right _ hdT
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hd, hdT⟩)
      exact (card_le_card hsub).trans (card_union_le _ _)
    omega
  have hD_good_sub : D_good ⊆ rareDistances A := by
    intro d hd
    rcases mem_sdiff.mp hd with ⟨hdH, hdT⟩
    rcases mem_image.mp hdH with ⟨y, hyY, rfl⟩
    have hyA : y ∈ A := hYA hyY
    have hWlt : W < dist v y := hYgt y hyY
    have hvy_ne : v ≠ y := by
      rintro rfl
      rw [dist_self] at hWlt
      linarith
    have hmem_img : dist v y ∈ A.offDiag.image (fun p => dist p.1 p.2) :=
      mem_image.mpr ⟨(v, y), mem_offDiag.mpr ⟨hvA, hyA, hvy_ne⟩, rfl⟩
    have hone : 1 ≤ pairMultiplicity A (dist v y) := by
      have h1 : (v, y) ∈ A.offDiag.filter (fun p => dist p.1 p.2 = dist v y) :=
        mem_filter.mpr ⟨mem_offDiag.mpr ⟨hvA, hyA, hvy_ne⟩, rfl⟩
      have h2 : (y, v) ∈ A.offDiag.filter (fun p => dist p.1 p.2 = dist v y) :=
        mem_filter.mpr ⟨mem_offDiag.mpr ⟨hyA, hvA, hvy_ne.symm⟩, dist_comm y v⟩
      have hne_pair : (v, y) ≠ (y, v) := fun h => hvy_ne (congrArg Prod.fst h)
      have h2le : 2 ≤ (A.offDiag.filter (fun p => dist p.1 p.2 = dist v y)).card :=
        one_lt_card.mpr ⟨(v, y), h1, (y, v), h2, hne_pair⟩
      unfold pairMultiplicity
      omega
    have hle_n : pairMultiplicity A (dist v y) ≤ A.card := by
      let P := A.offDiag.filter (fun p => dist p.1 p.2 = dist v y)
      let P1 := P.filter (fun p => p.1 ∈ E)
      let P2 := P.filter (fun p => p.2 ∈ E)
      have hP_sub : P ⊆ P1 ∪ P2 := by
        intro p hp
        have hpoff : p ∈ A.offDiag := (mem_filter.mp hp).1
        have hpdist : dist p.1 p.2 = dist v y := (mem_filter.mp hp).2
        by_cases h1 : p.1 ∈ E
        · exact mem_union_left _ (mem_filter.mpr ⟨hp, h1⟩)
        · by_cases h2 : p.2 ∈ E
          · exact mem_union_right _ (mem_filter.mpr ⟨hp, h2⟩)
          · exfalso
            have hp1B : p.1 ∈ B := mem_sdiff.mpr ⟨(mem_offDiag.mp hpoff).1, h1⟩
            have hp2B : p.2 ∈ B := mem_sdiff.mpr ⟨(mem_offDiag.mp hpoff).2.1, h2⟩
            have hleW := hW_bound p.1 hp1B p.2 hp2B
            linarith
      have hP1_le : P1.card ≤ E.card * (4 * M) := by
        calc P1.card
            = ∑ x ∈ E, (P1.filter (fun p => p.1 = x)).card :=
              card_eq_sum_card_fiberwise (fun p hp => (mem_filter.mp hp).2)
          _ ≤ ∑ _x ∈ E, (4 * M) := by
              refine sum_le_sum fun x _ => ?_
              have hle_deg : (P1.filter (fun p => p.1 = x)).card ≤
                  (A.filter (fun z => dist x z = dist v y)).card := by
                refine card_le_card_of_injOn Prod.snd ?_ ?_
                · intro p hp
                  rcases mem_filter.mp (mem_coe.mp hp) with ⟨hp1, hpx⟩
                  rcases mem_filter.mp hp1 with ⟨hpP, _⟩
                  rcases mem_filter.mp hpP with ⟨hpoff, hpdist⟩
                  rw [hpx] at hpdist
                  exact mem_coe.mpr (mem_filter.mpr ⟨(mem_offDiag.mp hpoff).2.1, hpdist⟩)
                · intro p₁ hp₁ p₂ hp₂ hsnd
                  have h1 := (mem_filter.mp (mem_coe.mp hp₁)).2
                  have h2 := (mem_filter.mp (mem_coe.mp hp₂)).2
                  exact Prod.ext (h1.trans h2.symm) hsnd
              exact hle_deg.trans (deg_le_four_mul hab_ne hT hcov x (dist v y) (Or.inr hdT))
          _ = E.card * (4 * M) := by rw [sum_const, smul_eq_mul]
      have hP2_le : P2.card ≤ E.card * (4 * M) := by
        have hswap_card : P2.card = P1.card := by
          refine card_bij (fun p _ => p.swap) ?_ ?_ ?_
          · intro p hp
            rcases mem_filter.mp hp with ⟨hpP, hp2E⟩
            rcases mem_filter.mp hpP with ⟨hpoff, hpdist⟩
            rcases mem_offDiag.mp hpoff with ⟨h1, h2, hne⟩
            refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨h2, h1, hne.symm⟩, ?_⟩, hp2E⟩
            rw [Prod.fst_swap, Prod.snd_swap, dist_comm, hpdist]
          · intro p₁ _ p₂ _ h
            exact Prod.swap_injective h
          · intro p hp
            rcases mem_filter.mp hp with ⟨hpP, hp1E⟩
            rcases mem_filter.mp hpP with ⟨hpoff, hpdist⟩
            rcases mem_offDiag.mp hpoff with ⟨h1, h2, hne⟩
            refine ⟨p.swap, ?_, Prod.swap_swap p⟩
            refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨h2, h1, hne.symm⟩, ?_⟩, hp1E⟩
            rw [Prod.fst_swap, Prod.snd_swap, dist_comm, hpdist]
        rw [hswap_card]
        exact hP1_le
      have hP_le : P.card ≤ 2 * A.card := by
        have h1 : P.card ≤ 2 * (E.card * (4 * M)) := by
          have := (card_le_card hP_sub).trans (card_union_le P1 P2)
          omega
        have h2 : E.card * (4 * M) ≤ A.card := by
          have hmul : E.card * (4 * M) ≤ (2 + 4 * M * t) * (4 * M) :=
            Nat.mul_le_mul_right (4 * M) hE_card
          have hN_eq : (2 + 4 * M * t) * (4 * M) + 2 = N := by dsimp [N]; ring
          omega
        omega
      unfold pairMultiplicity
      change P.card / 2 ≤ A.card
      omega
    exact mem_filter.mpr ⟨hmem_img, hone, hle_n⟩
  exact hD_good_card.trans (card_le_card hD_good_sub)
