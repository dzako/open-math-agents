import OMAStatements.S_mo_50156
import Mathlib

namespace P14mo50156
open OMA.S_mo_50156

theorem bound (a b c p q r : ℝ) (hp : p ≠ 0) (h : p * a + q * b + r * c = 0)
    (hb : |a| + |b| + |c| ≤ 1) :
    2 * a - b - c ≤ (2 * (|q| + |r|) + |p|) / (|p| + (|q| + |r|)) := by
  have hpa : 0 < |p| := abs_pos.mpr hp
  have hM : 0 ≤ |q| + |r| := by positivity
  have h1 : |p| * |a| ≤ (|q| + |r|) * (|b| + |c|) := by
    have : p * a = -(q * b + r * c) := by linarith
    calc |p| * |a| = |p * a| := (abs_mul p a).symm
      _ = |q * b + r * c| := by rw [this, abs_neg]
      _ ≤ |q * b| + |r * c| := abs_add_le _ _
      _ = |q| * |b| + |r| * |c| := by rw [abs_mul, abs_mul]
      _ ≤ (|q| + |r|) * (|b| + |c|) := by
        nlinarith [abs_nonneg q, abs_nonneg r, abs_nonneg b, abs_nonneg c]
  have h2 : 2 * a - b - c ≤ 2 * |a| + (|b| + |c|) := by
    have := le_abs_self a
    have := neg_abs_le b
    have := neg_abs_le c
    linarith
  rw [le_div_iff₀ (by linarith)]
  have h3 : (2 * (|q| + |r|) + |p|) * (|a| + (|b| + |c|)) ≤ 2 * (|q| + |r|) + |p| := by
    have : 0 ≤ 2 * (|q| + |r|) + |p| := by positivity
    nlinarith
  nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]

theorem C_lt (p q r : ℝ) (hp : p ≠ 0) : (2 * (|q| + |r|) + |p|) / (|p| + (|q| + |r|)) < 2 := by
  have hpa : 0 < |p| := abs_pos.mpr hp
  have hM : 0 ≤ |q| + |r| := by positivity
  rw [div_lt_iff₀ (by linarith)]
  linarith

theorem contra (W : Submodule ℝ Vec) (x : Vec) (hx2 : 2 ≤ ‖x‖) (C : ℝ) (hC : C < 2)
    (hb : ∀ y ∈ testBall W, pairing x y ≤ C) (h : ‖x‖ = sSup (pairing x '' testBall W)) : False := by
  have hne : (pairing x '' testBall W).Nonempty :=
    ⟨pairing x 0, 0, ⟨W.zero_mem, by simp⟩, rfl⟩
  have : sSup (pairing x '' testBall W) ≤ C := by
    apply csSup_le hne
    rintro _ ⟨y, hy, rfl⟩
    exact hb y hy
  linarith

noncomputable def v1 : Vec := ![1, -1, 0]
noncomputable def v2 : Vec := ![0, 1, -1]
noncomputable def V : Submodule ℝ Vec := Submodule.span ℝ (Set.range ![v1, v2])

theorem finrankV : Module.finrank ℝ V = 2 := by
  unfold V
  rw [finrank_span_eq_card]
  · simp
  · rw [LinearIndependent.pair_iff]
    intro s t hst
    have h0 := congrFun hst 0
    have h1 := congrFun hst 1
    simp [v1, v2] at h0 h1
    constructor <;> linarith

theorem memV (s t : ℝ) : s • v1 + t • v2 ∈ V :=
  Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

end P14mo50156

open P14mo50156 OMA.S_mo_50156 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_50156.main) := by
  intro H
  obtain ⟨W, hW, hnorm⟩ := H V finrankV
  have hlt : W < ⊤ := by
    refine lt_of_le_of_ne le_top (fun h => ?_)
    rw [h, finrank_top, Module.finrank_fin_fun] at hW
    norm_num at hW
  obtain ⟨f, hf0, hWf⟩ := W.exists_le_ker_of_lt_top hlt
  set n : Fin 3 → ℝ := fun i => f (fun j => if i = j then 1 else 0) with hn_def
  have hfy : ∀ y, f y = ∑ i, y i * n i := by
    intro y
    rw [LinearMap.pi_apply_eq_sum_univ]
    simp [smul_eq_mul, n]
  have hW0 : ∀ y ∈ W, n 0 * y 0 + n 1 * y 1 + n 2 * y 2 = 0 := by
    intro y hy
    have := hWf hy
    rw [LinearMap.mem_ker, hfy, Fin.sum_univ_three] at this
    linarith
  have hball : ∀ y ∈ testBall W, |y 0| + |y 1| + |y 2| ≤ 1 := by
    intro y hy
    have := hy.2
    rw [Fin.sum_univ_three] at this
    exact this
  have hex : ∃ j, n j ≠ 0 := by
    by_contra h
    push Not at h
    apply hf0
    apply LinearMap.ext; intro y
    rw [hfy]
    simp [h]
  obtain ⟨j, hj⟩ := hex
  fin_cases j
  · -- x = (2, -1, -1) = 2 v1 + v2
    have hx : (2 : ℝ) • v1 + (1 : ℝ) • v2 ∈ V := memV 2 1
    have h := hnorm _ hx
    have hx0 : ((2 : ℝ) • v1 + (1 : ℝ) • v2) 0 = 2 := by norm_num [v1, v2]
    have hx2 : 2 ≤ ‖(2 : ℝ) • v1 + (1 : ℝ) • v2‖ := by
      have := norm_le_pi_norm ((2 : ℝ) • v1 + (1 : ℝ) • v2) 0
      rw [hx0] at this
      simpa using this
    refine contra W _ hx2 _ (C_lt (n 0) (n 1) (n 2) hj) ?_ h
    intro y hy
    have e : pairing ((2 : ℝ) • v1 + (1 : ℝ) • v2) y = 2 * y 0 - y 1 - y 2 := by
      simp [pairing, Fin.sum_univ_three, v1, v2]; ring
    rw [e]
    exact bound (y 0) (y 1) (y 2) (n 0) (n 1) (n 2) hj (hW0 y hy.1) (hball y hy)
  · -- x = (-1, 2, -1) = -v1 + v2
    have hx : (-1 : ℝ) • v1 + (1 : ℝ) • v2 ∈ V := memV (-1) 1
    have h := hnorm _ hx
    have hx0 : ((-1 : ℝ) • v1 + (1 : ℝ) • v2) 1 = 2 := by norm_num [v1, v2]
    have hx2 : 2 ≤ ‖(-1 : ℝ) • v1 + (1 : ℝ) • v2‖ := by
      have := norm_le_pi_norm ((-1 : ℝ) • v1 + (1 : ℝ) • v2) 1
      rw [hx0] at this
      simpa using this
    refine contra W _ hx2 _ (C_lt (n 1) (n 0) (n 2) hj) ?_ h
    intro y hy
    have e : pairing ((-1 : ℝ) • v1 + (1 : ℝ) • v2) y = 2 * y 1 - y 0 - y 2 := by
      simp [pairing, Fin.sum_univ_three, v1, v2]; ring
    rw [e]
    have := hW0 y hy.1
    have hb := hball y hy
    exact bound (y 1) (y 0) (y 2) (n 1) (n 0) (n 2) hj (by linarith) (by linarith)
  · -- x = (-1, -1, 2) = -v1 - 2 v2
    have hx : (-1 : ℝ) • v1 + (-2 : ℝ) • v2 ∈ V := memV (-1) (-2)
    have h := hnorm _ hx
    have hx0 : ((-1 : ℝ) • v1 + (-2 : ℝ) • v2) 2 = 2 := by
      have a1 : v1 2 = 0 := rfl
      have a2 : v2 2 = -1 := rfl
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a1, a2]
      norm_num
    have hx2 : 2 ≤ ‖(-1 : ℝ) • v1 + (-2 : ℝ) • v2‖ := by
      have := norm_le_pi_norm ((-1 : ℝ) • v1 + (-2 : ℝ) • v2) 2
      rw [hx0] at this
      simpa using this
    refine contra W _ hx2 _ (C_lt (n 2) (n 0) (n 1) hj) ?_ h
    intro y hy
    have e : pairing ((-1 : ℝ) • v1 + (-2 : ℝ) • v2) y = 2 * y 2 - y 0 - y 1 := by
      simp [pairing, Fin.sum_univ_three, v1, v2]; ring
    rw [e]
    have := hW0 y hy.1
    have hb := hball y hy
    exact bound (y 2) (y 0) (y 1) (n 2) (n 0) (n 1) hj (by linarith) (by linarith)
