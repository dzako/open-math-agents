import OMAStatements.S_arxiv_2602_18215
import Mathlib

theorem mvtB (g : ℝ → ℝ) (hg : Differentiable ℝ g) (h0 : g 0 = 0) (K η : ℝ) (k : ℕ) (hK : 0 ≤ K)
    (hb : ∀ s, |s| < η → |deriv g s| ≤ K * |s| ^ k) (δ : ℝ) (hδ : |δ| < η) :
    |g δ| ≤ K * |δ| ^ (k + 1) := by
  have hx : ∀ x ∈ Set.uIcc 0 δ, |x| ≤ |δ| := by
    intro x hx
    rcases Set.mem_uIcc.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
    · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
  have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := g) (s := Set.uIcc 0 δ)
    (C := K * |δ| ^ k) (fun x _ => hg x)
    (fun x hxs => by
      rw [Real.norm_eq_abs]
      calc |deriv g x| ≤ K * |x| ^ k := hb x (lt_of_le_of_lt (hx x hxs) hδ)
        _ ≤ K * |δ| ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) (hx x hxs) k) hK)
    (convex_uIcc 0 δ) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at this
  rw [pow_succ]; linarith [this]

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2602_18215.main := by
  intro f hf hf1 hf2
  set f1 := deriv f with hf1def
  set f2 := deriv f1 with hf2def
  set c := deriv f2 0 with hcdef
  set g2 : ℝ → ℝ := fun s => f2 s - f2 0 - c * s with hg2
  set g1 : ℝ → ℝ := fun s => f1 s - f1 0 - f2 0 * s - c * s ^ 2 / 2 with hg1
  set g0 : ℝ → ℝ := fun s => f s - f 0 - f1 0 * s - f2 0 * s ^ 2 / 2 - c * s ^ 3 / 6 with hg0
  have d1 : ∀ s, HasDerivAt g1 (g2 s) s := by
    intro s
    have := ((((hf1 s).hasDerivAt.sub_const (f1 0)).sub ((hasDerivAt_id s).const_mul (f2 0))).sub
      (((hasDerivAt_pow 2 s).const_mul c).div_const 2))
    exact this.congr_deriv (by simp [g2]; ring)
  have d0 : ∀ s, HasDerivAt g0 (g1 s) s := by
    intro s
    have := (((((hf s).hasDerivAt.sub_const (f 0)).sub ((hasDerivAt_id s).const_mul (f1 0))).sub
      (((hasDerivAt_pow 2 s).const_mul (f2 0)).div_const 2)).sub
      (((hasDerivAt_pow 3 s).const_mul c).div_const 6))
    exact this.congr_deriv (by simp [g1, f1]; ring)
  have hc : HasDerivAt f2 c 0 := (hf2 0).hasDerivAt
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hε' : 0 < ε / 10 := by positivity
  have hlo := (hasDerivAt_iff_isLittleO.mp hc).def hε'
  obtain ⟨η, hη, hηb⟩ := Metric.eventually_nhds_iff.mp hlo
  have b2 : ∀ s, |s| < η → |deriv g1 s| ≤ ε / 10 * |s| ^ 1 := by
    intro s hs
    have := hηb (show dist s 0 < η by simpa using hs)
    rw [(d1 s).deriv, pow_one]
    simpa [g2, Real.norm_eq_abs, mul_comm] using this
  have b1 : ∀ s, |s| < η → |g1 s| ≤ ε / 10 * |s| ^ 2 :=
    fun s hs => mvtB g1 (fun x => (d1 x).differentiableAt) (by simp [g1]) _ η 1 hε'.le b2 s hs
  have b1' : ∀ s, |s| < η → |deriv g0 s| ≤ ε / 10 * |s| ^ 2 := by
    intro s hs; rw [(d0 s).deriv]; exact b1 s hs
  have b0 : ∀ s, |s| < η → |g0 s| ≤ ε / 10 * |s| ^ 3 :=
    fun s hs => mvtB g0 (fun x => (d0 x).differentiableAt) (by simp [g0]) _ η 2 hε'.le b1' s hs
  refine ⟨η, hη, fun {δ} hδne hδ => ?_⟩
  have hδ' : |δ| < η := by simpa using hδ
  have hne : δ ≠ 0 := hδne
  have hpos : 0 < |δ| := abs_pos.mpr hne
  have e2 := b2 δ hδ'
  rw [(d1 δ).deriv, pow_one] at e2
  have e1 := b1 δ hδ'
  have e0 := b0 δ hδ'
  have key : (deriv (deriv f) δ - 2 * ((deriv f δ - (f δ - f 0) / δ) / δ)) / δ - deriv (deriv (deriv f)) 0 / 3
      = (δ ^ 2 * g2 δ - 2 * δ * g1 δ + 2 * g0 δ) / δ ^ 3 := by
    simp only [g2, g1, g0, ← hf1def, ← hf2def, ← hcdef]
    field_simp
    ring
  rw [Real.dist_eq, key, abs_div, abs_pow, div_lt_iff₀ (by positivity)]
  have t1 : |δ ^ 2 * g2 δ| ≤ |δ| ^ 2 * (ε / 10 * |δ|) := by
    rw [abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_left e2 (by positivity)
  have t2 : |2 * δ * g1 δ| ≤ 2 * |δ| * (ε / 10 * |δ| ^ 2) := by
    rw [abs_mul, abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left e1 (by positivity)
  have t3 : |2 * g0 δ| ≤ 2 * (ε / 10 * |δ| ^ 3) := by
    rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left e0 (by positivity)
  have tri : |δ ^ 2 * g2 δ - 2 * δ * g1 δ + 2 * g0 δ| ≤ |δ ^ 2 * g2 δ| + |2 * δ * g1 δ| + |2 * g0 δ| := by
    calc _ ≤ |δ ^ 2 * g2 δ - 2 * δ * g1 δ| + |2 * g0 δ| := abs_add_le _ _
      _ ≤ _ := by gcongr; exact abs_sub _ _
  have h3 : 0 < |δ| ^ 3 := by positivity
  nlinarith
