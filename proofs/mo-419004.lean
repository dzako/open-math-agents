import OMAStatements.S_mo_419004
import Mathlib

open Diffeology Metric
open scoped ContDiff

namespace OMA.P419004

/-- The local condition: near the point, the set where `p` is `true` is relatively open,
or the set where `p` is `false` is relatively open. -/
def Good {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → Bool) : Prop :=
  ∀ x, ∃ v : Set (EuclideanSpace ℝ (Fin n)), IsOpen v ∧ x ∈ v ∧
    ((∃ U, IsOpen U ∧ {y | p y = true} ∩ v = U ∩ v) ∨
      (∃ U, IsOpen U ∧ {y | p y = false} ∩ v = U ∩ v))

theorem good_const {n : ℕ} (b : Bool) : Good (fun _ : EuclideanSpace ℝ (Fin n) => b) := by
  intro x
  refine ⟨Set.univ, isOpen_univ, trivial, Or.inl ?_⟩
  cases b
  · exact ⟨∅, isOpen_empty, by simp⟩
  · exact ⟨Set.univ, isOpen_univ, by simp⟩

theorem good_comp {n m : ℕ} {p : EuclideanSpace ℝ (Fin m) → Bool}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hp : Good p) (hf : Continuous f) :
    Good (p ∘ f) := by
  intro x
  obtain ⟨v, hv, hxv, h⟩ := hp (f x)
  refine ⟨f ⁻¹' v, hv.preimage hf, hxv, ?_⟩
  rcases h with ⟨U, hU, e⟩ | ⟨U, hU, e⟩
  · refine Or.inl ⟨f ⁻¹' U, hU.preimage hf, ?_⟩
    ext y
    have := Set.ext_iff.mp e (f y)
    simpa using this
  · refine Or.inr ⟨f ⁻¹' U, hU.preimage hf, ?_⟩
    ext y
    have := Set.ext_iff.mp e (f y)
    simpa using this

theorem good_local {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → Bool}
    (hp : ∀ x : EuclideanSpace ℝ (Fin n), ∃ u : Set (EuclideanSpace ℝ (Fin n)), IsOpen u ∧ x ∈ u ∧
      ∀ {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}, (∀ x, f x ∈ u) →
        ContDiff ℝ ∞ f → Good (p ∘ f)) : Good p := by
  intro x
  obtain ⟨u, hu, hxu, h⟩ := hp x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hu x hxu
  let b : ContDiffBump x := ⟨r / 2, r, by positivity, by linarith⟩
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y => x + b y • (y - x)
  have hb' : ContDiff ℝ ∞ (fun y => b y) := b.contDiff
  have hs : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) => y - x) := contDiff_id.sub contDiff_const
  have hfc : ContDiff ℝ ∞ f := contDiff_const.add (hb'.smul hs)
  have hfu : ∀ y, f y ∈ u := by
    intro y
    apply hball
    rw [mem_ball, dist_eq_norm]
    simp only [f, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (b.nonneg' y)]
    by_cases hy : r ≤ dist y x
    · rw [b.zero_of_le_dist hy]; simpa using hr
    · push Not at hy
      rw [dist_eq_norm] at hy
      calc b y * ‖y - x‖ ≤ 1 * ‖y - x‖ := by gcongr; exact b.le_one
        _ < r := by simpa using hy
  have hfid : ∀ y ∈ ball x (r / 2), f y = y := by
    intro y hy
    have : b y = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hy)
    simp [f, this]
  obtain ⟨v, hv, hxv, hg⟩ := h hfu hfc x
  refine ⟨v ∩ ball x (r / 2), hv.inter isOpen_ball, ⟨hxv, mem_ball_self (by positivity)⟩, ?_⟩
  rcases hg with ⟨U, hU, e⟩ | ⟨U, hU, e⟩
  · refine Or.inl ⟨U, hU, ?_⟩
    ext y
    constructor
    · rintro ⟨hy1, hy2, hy3⟩
      have := (Set.ext_iff.mp e y).mp ⟨by show p (f y) = _; rw [hfid y hy3]; exact hy1, hy2⟩
      exact ⟨this.1, hy2, hy3⟩
    · rintro ⟨hy1, hy2, hy3⟩
      have := (Set.ext_iff.mp e y).mpr ⟨hy1, hy2⟩
      refine ⟨?_, hy2, hy3⟩
      have h1 := this.1
      simp only [Set.mem_setOf_eq, Function.comp, hfid y hy3] at h1
      exact h1
  · refine Or.inr ⟨U, hU, ?_⟩
    ext y
    constructor
    · rintro ⟨hy1, hy2, hy3⟩
      have := (Set.ext_iff.mp e y).mp ⟨by show p (f y) = _; rw [hfid y hy3]; exact hy1, hy2⟩
      exact ⟨this.1, hy2, hy3⟩
    · rintro ⟨hy1, hy2, hy3⟩
      have := (Set.ext_iff.mp e y).mpr ⟨hy1, hy2⟩
      refine ⟨?_, hy2, hy3⟩
      have h1 := this.1
      simp only [Set.mem_setOf_eq, Function.comp, hfid y hy3] at h1
      exact h1

/-- All maps are plots. -/
def D1 : DiffeologicalSpace Bool where
  plots _ := Set.univ
  constant_plots _ := trivial
  plot_reparam _ _ := trivial
  locality _ := trivial

/-- Plots are the maps that are locally `true` on a relatively open set or `false` on one. -/
def D2 : DiffeologicalSpace Bool where
  plots _ := {p | Good p}
  constant_plots x := good_const x
  plot_reparam hp hf := good_comp hp hf.continuous
  locality hp := good_local hp

/-- `true` on the closed half-line. -/
noncomputable def q : EuclideanSpace ℝ (Fin 1) → Bool := fun y => decide (0 ≤ y 0)

/-- `true` on the open half-line. -/
noncomputable def q' : EuclideanSpace ℝ (Fin 1) → Bool := fun y => decide (0 < y 0)

theorem cont0 : Continuous (fun y : EuclideanSpace ℝ (Fin 1) => y 0) := by fun_prop

theorem good_q : Good q := by
  intro x
  refine ⟨Set.univ, isOpen_univ, trivial, Or.inr ⟨{y | y 0 < 0}, isOpen_lt cont0 continuous_const, ?_⟩⟩
  ext y; simp [q]

theorem good_q' : Good q' := by
  intro x
  refine ⟨Set.univ, isOpen_univ, trivial, Or.inl ⟨{y | 0 < y 0}, isOpen_lt continuous_const cont0, ?_⟩⟩
  ext y; simp [q']

theorem not_open_ge : ¬ IsOpen {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0} := by
  intro h
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp h 0 (by simp)
  have : EuclideanSpace.single 0 (-(ε / 2)) ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) ε := by
    rw [mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity)]
    linarith
  have := hb this
  simp at this
  linarith

theorem not_open_le : ¬ IsOpen {y : EuclideanSpace ℝ (Fin 1) | y 0 ≤ 0} := by
  intro h
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp h 0 (by simp)
  have : EuclideanSpace.single 0 (ε / 2) ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) ε := by
    rw [mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have := hb this
  simp at this
  linarith

theorem indiscrete (D : DiffeologicalSpace Bool) (hq : q ∈ D.plots 1) (hq' : q' ∈ D.plots 1) :
    D.dTopology = ⊤ := by
  apply eq_top_iff.mpr
  intro u hu
  rw [TopologicalSpace.isOpen_top_iff]
  have hu' : ∀ {n : ℕ}, ∀ p ∈ D.plots n, IsOpen (p ⁻¹' u) := D.isOpen_iff_preimages_plots.mp hu
  by_cases ht : true ∈ u <;> by_cases hf : false ∈ u
  · right; ext b; cases b <;> simp [ht, hf]
  · exfalso
    apply not_open_ge
    have := hu' q hq
    convert this using 1
    ext y; simp only [Set.mem_setOf_eq, Set.mem_preimage, q]
    by_cases h : 0 ≤ y 0 <;> simp [h, ht, hf]
  · exfalso
    apply not_open_le
    have := hu' q' hq'
    convert this using 1
    ext y; simp only [Set.mem_setOf_eq, Set.mem_preimage, q']
    by_cases h : 0 < y 0 <;> simp [h, ht, hf] <;> linarith
  · left; ext b; cases b <;> simp [ht, hf]

theorem smooth_iff (D : DiffeologicalSpace Bool) (hq : q ∈ D.plots 1) (f : Bool → ℝ) :
    @DSmooth Bool ℝ D _ f ↔ f false = f true := by
  constructor
  · intro h
    have hp := h 1 q hq
    have hc : Continuous (f ∘ q) := hp.continuous
    by_contra hne
    have hcl : IsClosed ((f ∘ q) ⁻¹' {f false}) := isClosed_singleton.preimage hc
    have hop : IsOpen ((f ∘ q) ⁻¹' {f false}) := by
      have : (f ∘ q) ⁻¹' {f false} = {y | y 0 < 0} := by
        ext y
        simp only [Set.mem_preimage, Function.comp, Set.mem_singleton_iff, Set.mem_setOf_eq, q]
        by_cases h0 : 0 ≤ y 0
        · simp [h0, Ne.symm hne]
        · simp [h0]; linarith
      rw [this]; exact isOpen_lt cont0 continuous_const
    rcases isClopen_iff.mp ⟨hcl, hop⟩ with h1 | h1
    · have : EuclideanSpace.single (0 : Fin 1) (-1 : ℝ) ∈ (f ∘ q) ⁻¹' {f false} := by
        show f (q _) = f false
        congr 1
        simp [q, PiLp.single_apply]
      rw [h1] at this; exact this
    · have : (0 : EuclideanSpace ℝ (Fin 1)) ∈ (f ∘ q) ⁻¹' {f false} := by rw [h1]; trivial
      simp [q] at this
      exact hne this.symm
  · intro h n p _
    have : f ∘ p = fun _ => f true := by
      funext y; simp only [Function.comp]; cases p y <;> simp [h]
    rw [this]; exact isPlot_const

/-- The witness: `true` on the open right half-plane and on the closed upper half of the axis. -/
noncomputable def w : EuclideanSpace ℝ (Fin 2) → Bool :=
  fun y => decide (0 < y 0 ∨ (y 0 = 0 ∧ 0 ≤ y 1))

theorem not_good_w : ¬ Good w := by
  intro h
  obtain ⟨v, hv, h0v, hg⟩ := h 0
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hv 0 h0v
  rcases hg with ⟨U, hU, e⟩ | ⟨U, hU, e⟩
  · have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ U ∩ v := by
      rw [← e]; exact ⟨by simp [w], h0v⟩
    obtain ⟨δ, hδ, hb2⟩ := Metric.isOpen_iff.mp (hU.inter hv) 0 h0
    have ha : EuclideanSpace.single (0 : Fin 2) (-(δ / 2)) ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) δ := by
      rw [mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by positivity)]
      linarith
    have := hb2 ha
    rw [← e] at this
    have h1 := this.1
    simp [w] at h1
    rcases h1 with h1 | h1 <;> linarith
  · set b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (-(ε / 2)) with hbdef
    have hbv : b ∈ v := by
      apply hb
      rw [mem_ball, dist_zero_right, hbdef, PiLp.norm_single, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by positivity)]
      linarith
    have hbU : b ∈ U ∩ v := by
      rw [← e]; refine ⟨?_, hbv⟩
      simp [w, hbdef]
      linarith
    obtain ⟨δ, hδ, hb2⟩ := Metric.isOpen_iff.mp (hU.inter hv) b hbU
    set c : EuclideanSpace ℝ (Fin 2) := b + EuclideanSpace.single 0 (δ / 2) with hcdef
    have hc : c ∈ ball b δ := by
      rw [mem_ball, dist_eq_norm, hcdef, add_sub_cancel_left, PiLp.norm_single, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      linarith
    have := hb2 hc
    rw [← e] at this
    have h1 := this.1
    simp [w, hcdef, hbdef] at h1
    linarith [h1.1]

end OMA.P419004

open Diffeology OMA.P419004 in
theorem OMA.solution : type_of% @OMA.S_mo_419004.main := by
  have hq1 : q ∈ D1.plots 1 := trivial
  have hq1' : q' ∈ D1.plots 1 := trivial
  have hq2 : q ∈ D2.plots 1 := good_q
  have hq2' : q' ∈ D2.plots 1 := good_q'
  refine ⟨D1, D2, indiscrete D1 hq1 hq1', indiscrete D2 hq2 hq2', smooth_iff D1 hq1,
    smooth_iff D2 hq2, ?_⟩
  intro h
  exact not_good_w (h 2 w trivial)
