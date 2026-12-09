import OMAStatements.S_mo_476434
import Mathlib

open scoped NNReal

open OMA.S_mo_476434

theorem OMA.chain {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X}
    {f : X → ℝ} (hs : Convex ℝ s) {δ B : ℝ} (h : scaleBound s f δ B) :
    ∀ n : ℕ, ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ (n + 1) * δ →
      dist (f x) (f y) ≤ (n + 1) * B := by
  intro n
  induction n with
  | zero =>
    intro x hx y hy hd
    simp only [Nat.cast_zero, zero_add, one_mul] at hd ⊢
    exact h x hx y hy hd
  | succ n ih =>
    intro x hx y hy hd
    push_cast at hd ⊢
    set t : ℝ := 1 / ((n : ℝ) + 2) with ht
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have t0 : 0 ≤ t := by positivity
    have t1 : t ≤ 1 := by
      rw [ht, div_le_one hn]; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith
    have hz : x + t • (y - x) ∈ s := hs.add_smul_sub_mem hx hy ⟨t0, t1⟩
    have d1 : dist x (x + t • (y - x)) = t * dist x y := by
      rw [dist_eq_norm, dist_eq_norm]
      rw [show x - (x + t • (y - x)) = t • (x - y) by module]
      rw [norm_smul, Real.norm_of_nonneg t0]
    have d2 : dist (x + t • (y - x)) y = (1 - t) * dist x y := by
      rw [dist_eq_norm, dist_eq_norm]
      rw [show x + t • (y - x) - y = (1 - t) • (x - y) by module]
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    have dd : 0 ≤ dist x y := dist_nonneg
    have e1 : dist x (x + t • (y - x)) ≤ δ := by
      rw [d1, ht, div_mul_eq_mul_div, one_mul, div_le_iff₀ hn]; linarith
    have e2 : dist (x + t • (y - x)) y ≤ (n + 1) * δ := by
      rw [d2]
      have : 1 - t = ((n:ℝ) + 1) / ((n : ℝ) + 2) := by
        rw [ht]; field_simp; ring
      rw [this, div_mul_eq_mul_div, div_le_iff₀ hn]
      have h0 : (0:ℝ) ≤ (n:ℝ) + 1 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hd h0]
    have f1 := h x hx _ hz e1
    have f2 := ih _ hz y hy e2
    calc dist (f x) (f y) ≤ dist (f x) (f (x + t • (y - x))) + dist (f (x + t • (y - x))) (f y) :=
          dist_triangle _ _ _
      _ ≤ B + (n + 1) * B := add_le_add f1 f2
      _ = (n + 1 + 1) * B := by ring

theorem OMA.approx {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X}
    {f : X → ℝ} (hs : Convex ℝ s) {δ K : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K)
    (h : scaleBound s f δ (K * δ)) :
    ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ K * dist x y + K * δ := by
  intro x hx y hy
  have dd : 0 ≤ dist x y := dist_nonneg
  set n := ⌊dist x y / δ⌋₊ with hn
  have a1 : (n : ℝ) ≤ dist x y / δ := Nat.floor_le (by positivity)
  have a2 : dist x y / δ < n + 1 := Nat.lt_floor_add_one _
  have b1 : (n : ℝ) * δ ≤ dist x y := by rwa [le_div_iff₀ hδ] at a1
  have b2 : dist x y ≤ (n + 1) * δ := by rw [div_lt_iff₀ hδ] at a2; linarith
  have := OMA.chain hs h n x hx y hy b2
  calc dist (f x) (f y) ≤ (n + 1) * (K * δ) := this
    _ = K * ((n : ℝ) * δ) + K * δ := by ring
    _ ≤ K * dist x y + K * δ := by gcongr

theorem OMA.lip {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X}
    {f : X → ℝ} (hs : Convex ℝ s) {K : ℝ} (hK : 0 < K)
    (h : ∀ ε > (0:ℝ), ∃ δ, 0 < δ ∧ δ < ε ∧ scaleBound s f δ (K * δ)) :
    ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ K * dist x y := by
  intro x hx y hy
  apply le_of_forall_pos_le_add
  intro e he
  obtain ⟨δ, hδ, hδe, hb⟩ := h (e / K) (by positivity)
  have := OMA.approx hs hδ hK.le hb x hx y hy
  have : K * δ ≤ e := by rw [lt_div_iff₀ hK] at hδe; linarith
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_476434.main := by
  intro X _ _ s f hs
  constructor
  · constructor
    · intro H x hx y hy
      have key : ∀ K > (0:ℝ), dist (f x) (f y) ≤ K * dist x y := by
        intro K hK
        obtain ⟨ε, hε, hH⟩ := H K hK
        refine OMA.lip hs hK ?_ x hx y hy
        intro e he
        refine ⟨min (ε / 2) (e / 2), by positivity, ?_, hH _ (by positivity) ?_⟩
        · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
        · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have dd : 0 ≤ dist x y := dist_nonneg
      have : dist (f x) (f y) ≤ 0 := by
        apply le_of_forall_pos_le_add
        intro e he
        have := key (e / (dist x y + 1)) (by positivity)
        have h2 : e / (dist x y + 1) * dist x y ≤ e := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
        linarith
      have := dist_le_zero.mp this
      exact this
    · intro H K hK
      refine ⟨1, one_pos, fun δ hδ _ x hx y hy _ => ?_⟩
      rw [H x hx y hy, dist_self]; positivity
  · constructor
    · rintro H ⟨K0, hL⟩
      obtain ⟨ε, hε, hH⟩ := H ((K0 : ℝ) + 1) (by positivity)
      apply hH (ε / 2) (by positivity) (by linarith)
      intro x hx y hy hd
      have := hL.dist_le_mul x hx y hy
      have k0 : (0:ℝ) ≤ K0 := K0.2
      nlinarith [mul_le_mul_of_nonneg_left hd k0, hd, dist_nonneg (x := x) (y := y)]
    · intro hno
      by_contra hl
      apply hno
      push_neg at hl
      obtain ⟨K, hK, hK2⟩ := hl
      refine ⟨K.toNNReal, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
      rw [Real.coe_toNNReal _ hK.le]
      refine OMA.lip hs hK (fun e he => ?_) x hx y hy
      obtain ⟨δ, hδ, hδe, hb⟩ := hK2 e he
      exact ⟨δ, hδ, hδe, hb⟩
