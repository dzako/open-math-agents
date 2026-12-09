import OMAStatements.S_arxiv_2501_05437
import Mathlib

namespace OMA.P_arxiv_2501_05437

open Filter Topology

lemma anti_aux (f f' : ℝ → ℝ) (ν c T : ℝ) (hν : 1 < ν) (hT : 0 < T)
    (hd : ∀ t, T ≤ t → HasDerivAt f (f' t) t)
    (hg : ∀ t, T ≤ t → t ^ ν * f' t ≤ c) :
    AntitoneOn (fun t => f t + c * t ^ (1 - ν) / (ν - 1)) (Set.Ici T) := by
  have hderiv : ∀ t, T ≤ t → HasDerivAt (fun t => f t + c * t ^ (1 - ν) / (ν - 1))
      (f' t + c * ((1 - ν) * t ^ (1 - ν - 1)) / (ν - 1)) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith
    exact (hd t ht).add (((Real.hasDerivAt_rpow_const (p := 1 - ν) (Or.inl ht0)).const_mul c).div_const
      (ν - 1))
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T)
  · intro t ht
    exact (hderiv t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    exact (hderiv t (le_of_lt ht)).hasDerivWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht' : T ≤ t := le_of_lt ht
    have tpos : 0 < t := by linarith
    have hP : 0 < t ^ ν := Real.rpow_pos_of_pos tpos ν
    have he : t ^ (1 - ν - 1) = (t ^ ν)⁻¹ := by
      rw [show 1 - ν - 1 = -ν by ring, Real.rpow_neg tpos.le]
    rw [he]
    have h1 := hg t ht'
    have hν1 : ν - 1 ≠ 0 := by linarith
    have key : f' t + c * ((1 - ν) * (t ^ ν)⁻¹) / (ν - 1) = (t ^ ν * f' t - c) / t ^ ν := by
      field_simp
      ring
    rw [key]
    apply div_nonpos_of_nonpos_of_nonneg _ hP.le
    linarith

lemma mono_aux (f f' : ℝ → ℝ) (ν c T : ℝ) (hν : 1 < ν) (hT : 0 < T)
    (hd : ∀ t, T ≤ t → HasDerivAt f (f' t) t)
    (hg : ∀ t, T ≤ t → c ≤ t ^ ν * f' t) :
    MonotoneOn (fun t => f t + c * t ^ (1 - ν) / (ν - 1)) (Set.Ici T) := by
  have h := anti_aux (fun t => -f t) (fun t => -f' t) ν (-c) T hν hT
    (fun t ht => (hd t ht).neg) (fun t ht => by have := hg t ht; linarith)
  intro x hx y hy hxy
  have := h hx hy hxy
  simp only at this
  have e1 : -c * x ^ (1 - ν) / (ν - 1) = -(c * x ^ (1 - ν) / (ν - 1)) := by ring
  have e2 : -c * y ^ (1 - ν) / (ν - 1) = -(c * y ^ (1 - ν) / (ν - 1)) := by ring
  rw [e1, e2] at this
  simp only
  linarith

lemma pow_tendsto (ν : ℝ) (hν : 1 < ν) :
    Tendsto (fun t : ℝ => t ^ (1 - ν)) atTop (𝓝 0) := by
  have := tendsto_rpow_neg_atTop (y := ν - 1) (by linarith)
  simpa [neg_sub] using this

lemma pow_mul_one (ν t : ℝ) (ht : 0 < t) : t ^ (ν - 1) * t ^ (1 - ν) = 1 := by
  rw [← Real.rpow_add ht]
  simp

lemma eventually_T (f f' : ℝ → ℝ) (ν a ε : ℝ) (hε : 0 < ε)
    (hd : ∀ᶠ t in atTop, HasDerivAt f (f' t) t)
    (hlim : Tendsto (fun t => t ^ ν * f' t) atTop (𝓝 a)) (T0 : ℝ) :
    ∃ T, 0 < T ∧ T0 ≤ T ∧ (∀ t, T ≤ t → HasDerivAt f (f' t) t) ∧
      (∀ t, T ≤ t → t ^ ν * f' t ≤ a + ε) ∧ (∀ t, T ≤ t → a - ε ≤ t ^ ν * f' t) := by
  have h1 : ∀ᶠ t in atTop, t ^ ν * f' t < a + ε :=
    (tendsto_order.1 hlim).2 _ (by linarith)
  have h2 : ∀ᶠ t in atTop, a - ε < t ^ ν * f' t :=
    (tendsto_order.1 hlim).1 _ (by linarith)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hd.and (h1.and h2))
  refine ⟨max (max T T0) 1, by positivity, by simp, ?_, ?_, ?_⟩
  · intro t ht; exact (hT t (le_trans (by simp) ht)).1
  · intro t ht; exact (hT t (le_trans (by simp) ht)).2.1.le
  · intro t ht; exact (hT t (le_trans (by simp) ht)).2.2.le

lemma exists_limit (f f' : ℝ → ℝ) (ν a : ℝ) (hν : 1 < ν)
    (hd : ∀ᶠ t in atTop, HasDerivAt f (f' t) t)
    (hlim : Tendsto (fun t => t ^ ν * f' t) atTop (𝓝 a)) :
    ∃ L : ℝ, Tendsto f atTop (𝓝 L) := by
  obtain ⟨T, hT0, -, hdT, hup, hlo⟩ := eventually_T f f' ν a 1 one_pos hd hlim 0
  set h : ℝ → ℝ := fun t => f t + (a + 1) * t ^ (1 - ν) / (ν - 1) with hh
  have hanti := anti_aux f f' ν (a + 1) T hν hT0 hdT hup
  have hmono := mono_aux f f' ν (a - 1) T hν hT0 hdT hlo
  set φ : ℝ → ℝ := fun t => h (max t T) with hφ
  have φanti : Antitone φ := by
    intro x y hxy
    exact hanti (Set.mem_Ici.2 (le_max_right _ _)) (Set.mem_Ici.2 (le_max_right _ _))
      (max_le_max hxy le_rfl)
  have hν1 : 0 < ν - 1 := by linarith
  have φbdd : BddBelow (Set.range φ) := by
    refine ⟨f T + (a - 1) * T ^ (1 - ν) / (ν - 1), ?_⟩
    rintro _ ⟨x, rfl⟩
    have hm := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (le_max_right x T)) (le_max_right x T)
    simp only at hm
    have hp : 0 < (max x T) ^ (1 - ν) := Real.rpow_pos_of_pos (by
      exact lt_of_lt_of_le hT0 (le_max_right _ _)) _
    have : (a - 1) * (max x T) ^ (1 - ν) / (ν - 1) ≤ (a + 1) * (max x T) ^ (1 - ν) / (ν - 1) := by
      apply div_le_div_of_nonneg_right _ hν1.le
      nlinarith
    simp only [hφ, hh]
    linarith
  have hφt := tendsto_atTop_ciInf φanti φbdd
  have hht : Tendsto h atTop (𝓝 (⨅ i, φ i)) := by
    apply hφt.congr'
    filter_upwards [eventually_ge_atTop T] with t ht
    simp [hφ, max_eq_left ht]
  refine ⟨⨅ i, φ i, ?_⟩
  have hp := ((pow_tendsto ν hν).const_mul (a + 1)).div_const (ν - 1)
  have := hht.sub hp
  simp only [zero_div, mul_zero, sub_zero] at this
  apply this.congr
  intro t
  simp [hh]

theorem solution_main : type_of% @OMA.S_arxiv_2501_05437.main := by
  intro f f' ν a hν hd hlim
  obtain ⟨L, hL⟩ := exists_limit f f' ν a hν hd hlim
  refine ⟨L, hL, ?_⟩
  have hν1 : 0 < ν - 1 := by linarith
  have bound : ∀ ε, 0 < ε → ∀ᶠ t in atTop,
      |t ^ (ν - 1) * (f t - L) - a / (1 - ν)| ≤ ε / (ν - 1) := by
    intro ε hε
    obtain ⟨T, hT0, -, hdT, hup, hlo⟩ := eventually_T f f' ν a ε hε hd hlim 0
    have hanti := anti_aux f f' ν (a + ε) T hν hT0 hdT hup
    have hmono := mono_aux f f' ν (a - ε) T hν hT0 hdT hlo
    have lim_c : ∀ c : ℝ, Tendsto (fun t => f t + c * t ^ (1 - ν) / (ν - 1)) atTop (𝓝 L) := by
      intro c
      have := hL.add (((pow_tendsto ν hν).const_mul c).div_const (ν - 1))
      simpa using this
    filter_upwards [eventually_ge_atTop T] with t ht
    have tpos : 0 < t := by linarith
    have ge1 : L ≤ f t + (a + ε) * t ^ (1 - ν) / (ν - 1) := by
      apply le_of_tendsto (lim_c (a + ε))
      filter_upwards [eventually_ge_atTop t] with s hs
      exact hanti (Set.mem_Ici.2 ht) (Set.mem_Ici.2 (le_trans ht hs)) hs
    have le1 : f t + (a - ε) * t ^ (1 - ν) / (ν - 1) ≤ L := by
      apply ge_of_tendsto (lim_c (a - ε))
      filter_upwards [eventually_ge_atTop t] with s hs
      exact hmono (Set.mem_Ici.2 ht) (Set.mem_Ici.2 (le_trans ht hs)) hs
    have hq : 0 < t ^ (ν - 1) := Real.rpow_pos_of_pos tpos _
    have hm := pow_mul_one ν t tpos
    set p := t ^ (1 - ν)
    set q := t ^ (ν - 1)
    have e1 : a / (1 - ν) = -a / (ν - 1) := by
      rw [show 1 - ν = -(ν - 1) by ring, div_neg, neg_div]
    rw [e1]
    have A : -(a + ε) * (q * p) ≤ q * (f t - L) * (ν - 1) := by
      have : -(a + ε) * p ≤ (f t - L) * (ν - 1) := by
        have := mul_le_mul_of_nonneg_right ge1 hν1.le
        rw [add_mul, div_mul_cancel₀ _ hν1.ne'] at this
        linarith
      nlinarith
    have B : q * (f t - L) * (ν - 1) ≤ -(a - ε) * (q * p) := by
      have : (f t - L) * (ν - 1) ≤ -(a - ε) * p := by
        have := mul_le_mul_of_nonneg_right le1 hν1.le
        rw [add_mul, div_mul_cancel₀ _ hν1.ne'] at this
        linarith
      nlinarith
    rw [hm] at A B
    have eX : q * (f t - L) - -a / (ν - 1) = (q * (f t - L) * (ν - 1) + a) / (ν - 1) := by
      field_simp
      ring
    rw [eX, abs_div, abs_of_pos hν1]
    apply div_le_div_of_nonneg_right _ hν1.le
    rw [abs_le]
    constructor <;> linarith
  rw [Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [bound (δ * (ν - 1) / 2) (by positivity)] with t ht
  rw [Real.dist_eq]
  have : δ * (ν - 1) / 2 / (ν - 1) = δ / 2 := by field_simp
  rw [this] at ht
  linarith

end OMA.P_arxiv_2501_05437

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_05437.main :=
  OMA.P_arxiv_2501_05437.solution_main
