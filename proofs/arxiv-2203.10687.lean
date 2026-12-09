import OMAStatements.S_arxiv_2203_10687
import Mathlib

namespace OMA.P_arxiv_2203_10687

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma normalize_bound (x y : V) (r : ℝ) (hr : 0 < r) (hx : r ≤ ‖x‖) (hy : r ≤ ‖y‖) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 * r⁻¹ * ‖x - y‖ := by
  have hxp : 0 < ‖x‖ := lt_of_lt_of_le hr hx
  have hyp : 0 < ‖y‖ := lt_of_lt_of_le hr hy
  have e : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y = ‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y := by
    rw [smul_sub, sub_smul]; abel
  have e2 : (‖x‖⁻¹ - ‖y‖⁻¹) * ‖y‖ = ‖x‖⁻¹ * (‖y‖ - ‖x‖) := by
    field_simp
  rw [e]
  calc ‖‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y‖
      ≤ ‖‖x‖⁻¹ • (x - y)‖ + ‖(‖x‖⁻¹ - ‖y‖⁻¹) • y‖ := norm_add_le _ _
    _ = ‖x‖⁻¹ * ‖x - y‖ + |(‖x‖⁻¹ - ‖y‖⁻¹) * ‖y‖| := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_norm,
          abs_mul, abs_norm]
    _ = ‖x‖⁻¹ * ‖x - y‖ + ‖x‖⁻¹ * |‖y‖ - ‖x‖| := by
        rw [e2, abs_mul, abs_of_pos (inv_pos.mpr hxp)]
    _ ≤ ‖x‖⁻¹ * ‖x - y‖ + ‖x‖⁻¹ * ‖x - y‖ := by
        gcongr
        rw [abs_sub_comm]
        exact abs_norm_sub_norm_le x y
    _ = 2 * ‖x‖⁻¹ * ‖x - y‖ := by ring
    _ ≤ 2 * r⁻¹ * ‖x - y‖ := by
        gcongr

noncomputable def cosF (p : V × V) : ℝ := inner ℝ p.1 p.2 / (‖p.1‖ * ‖p.2‖)

lemma cosF_eq (x y : V) (hx : x ≠ 0) (hy : y ≠ 0) :
    cosF (x, y) = inner ℝ (‖x‖⁻¹ • x) (‖y‖⁻¹ • y) := by
  unfold cosF
  rw [real_inner_smul_left, real_inner_smul_right]
  have : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  field_simp

lemma cosF_bound (r : ℝ) (hr : 0 < r) (p q : V × V)
    (hp : r ≤ ‖p.1‖ ∧ r ≤ ‖p.2‖) (hq : r ≤ ‖q.1‖ ∧ r ≤ ‖q.2‖) :
    |cosF p - cosF q| ≤ 2 * r⁻¹ * (‖p.1 - q.1‖ + ‖p.2 - q.2‖) := by
  have h1 : p.1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr hp.1)
  have h2 : p.2 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr hp.2)
  have h3 : q.1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr hq.1)
  have h4 : q.2 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr hq.2)
  have ep : cosF p = cosF (p.1, p.2) := rfl
  have eq' : cosF q = cosF (q.1, q.2) := rfl
  rw [ep, eq', cosF_eq _ _ h1 h2, cosF_eq _ _ h3 h4]
  set u := ‖p.1‖⁻¹ • p.1
  set v := ‖p.2‖⁻¹ • p.2
  set u' := ‖q.1‖⁻¹ • q.1
  set v' := ‖q.2‖⁻¹ • q.2
  have nv : ‖v‖ = 1 := norm_smul_inv_norm h2
  have nu' : ‖u'‖ = 1 := norm_smul_inv_norm h3
  have e : inner ℝ u v - inner ℝ u' v' = inner ℝ (u - u') v + inner ℝ u' (v - v') := by
    rw [inner_sub_left, inner_sub_right]; ring
  rw [e]
  calc |inner ℝ (u - u') v + inner ℝ u' (v - v')|
      ≤ |inner ℝ (u - u') v| + |inner ℝ u' (v - v')| := abs_add_le _ _
    _ ≤ ‖u - u'‖ * ‖v‖ + ‖u'‖ * ‖v - v'‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ = ‖u - u'‖ + ‖v - v'‖ := by rw [nv, nu']; ring
    _ ≤ 2 * r⁻¹ * ‖p.1 - q.1‖ + 2 * r⁻¹ * ‖p.2 - q.2‖ :=
        add_le_add (normalize_bound _ _ r hr hp.1 hq.1) (normalize_bound _ _ r hr hp.2 hq.2)
    _ = 2 * r⁻¹ * (‖p.1 - q.1‖ + ‖p.2 - q.2‖) := by ring

lemma cosF_uc (r : ℝ) (hr : 0 < r) :
    UniformContinuousOn (cosF (V := V)) {p : V × V | r ≤ ‖p.1‖ ∧ r ≤ ‖p.2‖} := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  refine ⟨ε * r / 4, by positivity, ?_⟩
  intro p hp q hq hd
  rw [Real.dist_eq]
  have d1 : ‖p.1 - q.1‖ < ε * r / 4 := by
    rw [← dist_eq_norm]; exact lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_left _ _) hd
  have d2 : ‖p.2 - q.2‖ < ε * r / 4 := by
    rw [← dist_eq_norm]; exact lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_right _ _) hd
  calc |cosF p - cosF q| ≤ 2 * r⁻¹ * (‖p.1 - q.1‖ + ‖p.2 - q.2‖) := cosF_bound r hr p q hp hq
    _ < 2 * r⁻¹ * (ε * r / 4 + ε * r / 4) := by gcongr
    _ = ε := by field_simp; ring

lemma comp_uc (g : ℝ → ℝ) (hg : Continuous g) (r : ℝ) (hr : 0 < r) :
    UniformContinuousOn (fun p : V × V => g (cosF p)) {p : V × V | r ≤ ‖p.1‖ ∧ r ≤ ‖p.2‖} := by
  have hg' : UniformContinuousOn g (Set.Icc (-1 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  have hm : Set.MapsTo (cosF (V := V)) {p : V × V | r ≤ ‖p.1‖ ∧ r ≤ ‖p.2‖}
      (Set.Icc (-1 : ℝ) 1) := by
    intro p _
    exact abs_le.mp (abs_real_inner_div_norm_mul_norm_le_one p.1 p.2)
  exact hg'.comp (cosF_uc r hr) hm

theorem solution_main : type_of% @OMA.S_arxiv_2203_10687.main := by
  intro m _ r hr
  constructor
  · exact comp_uc (fun t => Real.cos (Real.arccos t))
      (Real.continuous_cos.comp Real.continuous_arccos) r hr
  · exact comp_uc (fun t => Real.sin (Real.arccos t))
      (Real.continuous_sin.comp Real.continuous_arccos) r hr

end OMA.P_arxiv_2203_10687

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_10687.main :=
  OMA.P_arxiv_2203_10687.solution_main
