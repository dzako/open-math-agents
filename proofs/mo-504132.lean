import OMAStatements.S_mo_504132
import Mathlib

open Set Filter Metric Topology
open scoped ENNReal

theorem OMA.part1_504132 (X Y ι : Type*) [MetricSpace X] [MetricSpace Y] (l : Filter ι)
    (A : ι → Set X) (S : Set X) (f : X → Y) (hS : IsClosed S) (hf : Continuous f)
    (hprop : ∀ (z : Y) (r : ℝ≥0∞), r ≠ ∞ → IsCompact (f ⁻¹' Metric.closedEBall z r))
    (hW : ∀ x : X, Tendsto (fun i => infEDist x (A i)) l (𝓝 (infEDist x S))) (y : Y) :
    Tendsto (fun i => infEDist y (closure (f '' A i))) l (𝓝 (infEDist y (closure (f '' S)))) := by
  simp only [infEDist_closure]
  rw [tendsto_order]
  constructor
  · intro a ha
    by_contra hcon
    rw [not_eventually] at hcon
    simp only [not_lt] at hcon
    obtain ⟨r, har, hrT⟩ := exists_between ha
    have hrtop : r ≠ ∞ := ne_top_of_lt hrT
    set K := f ⁻¹' Metric.closedEBall y r with hK
    have hKc : IsCompact K := hprop y r hrtop
    have hx : ∀ i, infEDist y (f '' A i) ≤ a → ∃ x ∈ A i, x ∈ K := by
      intro i hi
      obtain ⟨z, ⟨x, hx, rfl⟩, hz⟩ := infEDist_lt_iff.1 (lt_of_le_of_lt hi har)
      refine ⟨x, hx, ?_⟩
      show edist (f x) y ≤ r
      rw [edist_comm]; exact le_of_lt hz
    have hne : Nonempty X := by
      obtain ⟨i, hi⟩ := hcon.exists
      obtain ⟨x, _, _⟩ := hx i hi
      exact ⟨x⟩
    have hch : ∀ i, ∃ x : X, infEDist y (f '' A i) ≤ a → x ∈ A i ∧ x ∈ K := by
      intro i
      by_cases h : infEDist y (f '' A i) ≤ a
      · obtain ⟨x, h1, h2⟩ := hx i h
        exact ⟨x, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨Classical.arbitrary X, fun h' => absurd h' h⟩
    choose xs hxs using hch
    set l' := l ⊓ 𝓟 {i | infEDist y (f '' A i) ≤ a} with hl'
    have : l'.NeBot := frequently_iff_neBot.1 hcon
    have hP : ∀ᶠ i in l', infEDist y (f '' A i) ≤ a :=
      eventually_inf_principal.2 (Eventually.of_forall fun i hi => hi)
    have hmemK : ∀ᶠ i in l', xs i ∈ K := hP.mono fun i hi => (hxs i hi).2
    obtain ⟨z, hzK, hz⟩ := hKc (f := map xs l') (by rw [le_principal_iff]; exact hmemK)
    have hzS : z ∈ S := by
      rw [mem_iff_infEDist_zero_of_closed hS]
      by_contra hpos
      obtain ⟨ε, hε0, hεz⟩ := exists_between (pos_iff_ne_zero.2 hpos)
      have hev : ∀ᶠ i in l', ε < infEDist z (A i) :=
        ((hW z).eventually (lt_mem_nhds hεz)).filter_mono inf_le_left
      have hfr : ∃ᶠ i in l', edist (xs i) z < ε := by
        have := hz.frequently (EMetric.ball_mem_nhds z hε0)
        rw [frequently_map] at this
        exact this
      obtain ⟨i, hi1, hi2, hi3⟩ := (hfr.and_eventually (hev.and hP)).exists
      have : infEDist z (A i) < ε := by
        calc infEDist z (A i) ≤ edist z (xs i) := infEDist_le_edist_of_mem (hxs i hi3).1
          _ < ε := by rw [edist_comm]; exact hi1
      exact absurd hi2 (not_lt.2 this.le)
    have : infEDist y (f '' S) ≤ r :=
      le_trans (infEDist_le_edist_of_mem (mem_image_of_mem f hzS)) (by
        have h := hzK
        change edist (f z) y ≤ r at h
        rw [edist_comm]; exact h)
    exact absurd hrT (not_lt.2 this)
  · intro b hb
    obtain ⟨_, ⟨s, hs, rfl⟩, hsb⟩ := infEDist_lt_iff.1 hb
    have hU : IsOpen {x | edist y (f x) < b} :=
      isOpen_lt (continuous_const.edist hf) continuous_const
    obtain ⟨δ, hδ, hball⟩ := EMetric.isOpen_iff.1 hU s hsb
    have h0 : Tendsto (fun i => infEDist s (A i)) l (𝓝 0) := by
      simpa [infEDist_zero_of_mem hs] using hW s
    filter_upwards [h0.eventually (gt_mem_nhds hδ)] with i hi
    obtain ⟨x, hxA, hsx⟩ := infEDist_lt_iff.1 hi
    calc infEDist y (f '' A i) ≤ edist y (f x) := infEDist_le_edist_of_mem (mem_image_of_mem f hxA)
      _ < b := hball (by rw [EMetric.mem_ball, edist_comm]; exact hsx)

theorem OMA.solution : type_of% @OMA.S_mo_504132.main := by
  refine ⟨fun X Y ι _ _ l A S f hS hf hprop hW y =>
    OMA.part1_504132 X Y ι l A S f hS hf hprop hW y, ?_⟩
  refine ⟨fun x : ℝ => 1 / (1 + x ^ 2), fun n => {(n : ℝ)}, ∅,
    continuous_const.div (by fun_prop) (fun x => by positivity),
    fun n => isClosed_singleton, isClosed_empty, ?_, ?_⟩
  · intro x
    simp only [infEDist_singleton, infEDist_empty]
    simp only [edist_dist]
    apply ENNReal.tendsto_ofReal_atTop.comp
    apply tendsto_atTop_mono (fun n : ℕ => show (n : ℝ) - |x| ≤ dist x n by
      rw [Real.dist_eq]
      have h1 := le_abs_self x
      have h2 := le_abs_self (x - n)
      have h3 := neg_le_abs (x - n)
      linarith)
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  · intro h
    have h0 := h 0
    simp only [image_singleton, closure_singleton, infEDist_singleton, image_empty,
      closure_empty, infEDist_empty] at h0
    obtain ⟨n, hn⟩ := (h0.eventually (lt_mem_nhds (show (2 : ℝ≥0∞) < ⊤ by simp))).exists
    have hle : edist (0 : ℝ) (1 / (1 + (n : ℝ) ^ 2)) ≤ 1 := by
      rw [edist_dist, Real.dist_eq]
      have hpos : 0 < 1 + (n : ℝ) ^ 2 := by positivity
      have : |0 - 1 / (1 + (n : ℝ) ^ 2)| ≤ 1 := by
        rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
        rw [div_le_one hpos]; nlinarith [sq_nonneg (n : ℝ)]
      calc ENNReal.ofReal |0 - 1 / (1 + (n : ℝ) ^ 2)| ≤ ENNReal.ofReal 1 :=
            ENNReal.ofReal_le_ofReal this
        _ = 1 := ENNReal.ofReal_one
    have : (2 : ℝ≥0∞) ≤ 1 := le_trans hn.le hle
    norm_num at this
