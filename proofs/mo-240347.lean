import OMAStatements.S_mo_240347
import Mathlib

namespace OMA.Aux_mo_240347
open OMA.S_mo_240347 MeasureTheory Set
open scoped NNReal

lemma reg_const (c : ℝ) : Regular (fun _ => c) := by
  refine ⟨⟨c, c, fun x => ⟨le_rfl, le_rfl⟩⟩, ?_, ∅, 0, ?_⟩
  · exact (monotoneOn_const (c := c) (s := univ)).locallyBoundedVariationOn
  · intro a b _
    exact (LipschitzWith.const c).lipschitzOnWith

noncomputable def ind (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0

lemma reg_ind : Regular ind := by
  refine ⟨⟨0, 1, fun x => ?_⟩, ?_, {0}, 0, ?_⟩
  · unfold ind; split_ifs <;> norm_num
  · have : Monotone ind := by
      intro x y hxy
      unfold ind
      split_ifs with h1 h2 <;> first | exact absurd (le_trans h1 hxy) h2 | norm_num
    exact (this.monotoneOn univ).locallyBoundedVariationOn
  · intro a b hab
    have h0 : ¬ (a ≤ 0 ∧ 0 ≤ b) := by
      intro h
      exact (Set.disjoint_left.mp hab) (a := 0) ⟨h.1, h.2⟩ (by simp)
    have hc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ind x = ind y := by
      intro x hx y hy
      unfold ind
      rcases not_and_or.mp h0 with h | h
      · have ha : 0 < a := lt_of_not_ge h
        rw [if_pos (by linarith [hx.1]), if_pos (by linarith [hy.1])]
      · have hb : b < 0 := lt_of_not_ge h
        rw [if_neg (by linarith [hx.2]), if_neg (by linarith [hy.2])]
    intro x hx y hy
    simp [hc x hx y hy]

lemma dl (x : ℝ) : DiffusionLaw (fun _ => 0) (fun _ => 0) x
    (Measure.dirac (ContinuousMap.const ℝ≥0 x : Path)) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [ae_dirac_eq]; simp
  · intro f _ _ s t _ A _
    have : ∀ᵐ ω ∂(Measure.dirac (ContinuousMap.const ℝ≥0 x : Path)),
        ((f (ω t) - f (ω s)) -
        (∫ u in (s : ℝ)..(t : ℝ), generator (fun _ => 0) (fun _ => 0) f (ω u.toNNReal))) = 0 := by
      rw [ae_dirac_eq]; simp [generator]
    rw [integral_congr_ae (g := fun _ => (0:ℝ)) (ae_restrict_of_ae this)]
    simp

lemma val (x : ℝ) : value (fun x => Measure.dirac (ContinuousMap.const NNReal x : Path)) 1 ind x
    = ind x := by
  unfold value
  rw [integral_dirac]
  simp only [ContinuousMap.const_apply]
  have : ∀ t : ℝ, Real.exp (-1 * t) * ind x = ind x * Real.exp (-t) := by
    intro t; ring_nf
  simp_rw [this]
  rw [integral_const_mul, integral_exp_neg_Ioi_zero]; simp

end OMA.Aux_mo_240347

open OMA.Aux_mo_240347 OMA.S_mo_240347 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_240347.main) := by
  intro h
  have hc := h (fun _ => 0) (fun _ => 0) ind (fun x => MeasureTheory.Measure.dirac (ContinuousMap.const NNReal x : Path)) 1
    (reg_const 0) (reg_const 0) reg_ind dl one_pos
  have hc' : Continuous ind := by
    have : value (fun x => MeasureTheory.Measure.dirac (ContinuousMap.const NNReal x : Path)) 1 ind = ind := funext val
    rwa [this] at hc
  have ho : IsOpen (ind ⁻¹' Set.Ioi (1/2 : ℝ)) := isOpen_Ioi.preimage hc'
  have hs : ind ⁻¹' Set.Ioi (1/2 : ℝ) = Set.Ici 0 := by
    ext y; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Ici, ind]
    split_ifs with h <;> simp [h] <;> norm_num
  rw [hs] at ho
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp ho 0 (Set.mem_Ici.mpr le_rfl)
  have : (-(ε/2) : ℝ) ∈ Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq]; rw [abs_of_neg (by linarith)]; linarith [hε]
  have := hb this
  simp at this; linarith
