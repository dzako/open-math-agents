import OMAStatements.S_mo_492461

namespace OMA.NeumannTruncation
open Set MeasureTheory Filter OMA.S_mo_492461
open scoped ENNReal Topology

variable {n : ℕ} {U : Set (E n)}

private theorem constant_h1 (hU : Bornology.IsBounded U) (a : ℝ) :
    H1 U (fun _ => a) := by
  let : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr (hU.measure_lt_top.ne)
  refine ⟨fun _ => a, Filter.EventuallyEq.rfl, memLp_const a, fun i => ?_⟩
  refine ⟨?_, Filter.Eventually.of_forall fun x b c _ => ?_⟩
  · simpa using (memLp_const (μ := volume.restrict U) (p := 2) (0 : ℝ))
  · exact (LipschitzWith.const a).lipschitzOnWith.absolutelyContinuousOnInterval

private theorem constant_trace [IsFiniteMeasure (surface U)] (a : ℝ) :
    Trace U (fun _ => a) (fun _ => a) := by
  refine ⟨memLp_const a, Filter.Eventually.of_forall fun x δ hδ => ?_⟩
  simpa [not_lt.mpr hδ.le] using
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ≥0∞)) (𝓝[>] 0) (𝓝 0))

private theorem trace_max [IsFiniteMeasure (surface U)] {f F : E n → ℝ}
    (ht : Trace U f F) (k : ℝ) :
    Trace U (fun x => max (f x) k) (fun x => max (F x) k) := by
  refine ⟨ht.1.sup (memLp_const k), ?_⟩
  filter_upwards [ht.2] with x hx
  intro δ hδ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hx δ hδ)
    (fun _ => bot_le) (fun r => ?_)
  apply ENNReal.div_le_div_right
  apply measure_mono
  intro y hy
  refine ⟨hy.1, ?_⟩
  change δ < |f y - F x|
  exact lt_of_lt_of_le hy.2 (abs_max_sub_max_le_abs (f y) (F x) k)

private theorem characterize [IsFiniteMeasure (surface U)] (hU : Bornology.IsBounded U)
    {F : E n → ℝ} (hF : MemLp F 2 (surface U)) (k : ℝ) :
    AllPairings U F (fun x => max (F x) k) ↔ ∀ᵐ x ∂surface U, k ≤ F x := by
  have hG : MemLp (fun x => max (F x) k) 2 (surface U) := hF.sup (memLp_const k)
  constructor
  · intro hall
    have hh := hall (fun _ => 1) (fun _ => 1) (constant_h1 hU _) (constant_trace _)
    simp only [mul_one] at hh
    have hf := hF.integrable (by norm_num)
    have hg := hG.integrable (by norm_num)
    have hle : F ≤ᵐ[surface U] (fun x => max (F x) k) :=
      Filter.Eventually.of_forall fun x => le_max_left _ _
    have he := (integral_eq_iff_of_ae_le hf hg hle).1 ((integral_mono_ae hf hg hle).antisymm hh)
    filter_upwards [he] with x hx
    exact hx ▸ le_max_right _ _
  · intro hle h H _ _
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [hle] with x hx
    rw [max_eq_left hx]

theorem large_boundary_increase (hU : Bornology.IsBounded U) [IsFiniteMeasure (surface U)]
    (hboundary : 0 < (surface U) Set.univ) (D : ℝ) :
    ∃ (c ε a b : ℝ), c < 0 ∧ 0 < ε ∧ c+ε < 0 ∧
      H1 U (fun _ => a) ∧ Trace U (fun _ => a) (fun _ => a) ∧
      Margin U (fun _ => a) c ∧ H1 U (fun _ => b) ∧ Trace U (fun _ => b) (fun _ => b) ∧
      (∫ _ : E n, max a (c+ε) * b ∂surface U) - (∫ _ : E n, a*b ∂surface U) > D := by
  let v := (volume U).toReal + 1
  have hv : 0 < v := by dsimp [v]; positivity
  let area := (surface U).real Set.univ
  have ha : 0 < area := ENNReal.toReal_pos hboundary.ne' (measure_ne_top _ _)
  let b := (|D|+1)/(area*v)
  refine ⟨-3*v, 2*v, -2*v, b, by linarith, by linarith, by linarith,
    constant_h1 hU _, constant_trace _, ⟨Filter.Eventually.of_forall (fun _ => by linarith), ?_⟩,
    constant_h1 hU _, constant_trace _, ?_⟩
  · intro δ hδ
    by_cases h : δ < v
    · exact ⟨U, Subset.rfl, Filter.Eventually.of_forall (fun _ => by linarith), by
        simpa using (ENNReal.ofReal_pos.mpr hδ)⟩
    · refine ⟨∅, empty_subset _, by simp, ?_⟩
      rw [sdiff_empty]
      apply (ENNReal.lt_ofReal_iff_toReal_lt (hU.measure_lt_top.ne)).2
      dsimp [v] at h
      linarith
  · rw [max_eq_right (by linarith : -2*v ≤ -3*v+2*v)]
    simp only [integral_const, smul_eq_mul]
    change area * ((-3*v+2*v)*b) - area*(-2*v*b) > D
    have he : area*v*b = |D|+1 := by dsimp [b]; field_simp
    nlinarith [le_abs_self D]


end OMA.NeumannTruncation

open OMA.S_mo_492461 OMA.NeumannTruncation in
theorem OMA.solution : type_of% @OMA.S_mo_492461.main := by
  intro n _ U _ hU _ hfinite f F c ε _ _ _ htrace _
  let := hfinite
  exact ⟨trace_max htrace _, characterize hU htrace.1 _⟩
