import OMAStatements.S_mo_326294
import Mathlib

/-! Smooth compactly supported functions with values in any real Banach space are dense in
`L^p` for `p < ∞` (Mathlib's `MemLp.exist_eLpNorm_sub_le`); compact support makes every
iterated derivative bounded. -/

open MeasureTheory Filter
open scoped ENNReal Topology ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_326294.main := by
  intro d R p f hp1 hptop hf
  have hp : p ≠ ⊤ := hptop.ne
  have key : ∀ n : ℕ, ∃ g : OMA.S_mo_326294.Euclidean d → OMA.S_mo_326294.BallLp d R,
      HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧
        eLpNorm (f - g) p volume ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n =>
    hf.exist_eLpNorm_sub_le hp hp1.le (by positivity)
  choose g hgc hgs hgl using key
  refine ⟨g, fun n => ⟨hgc n, (hgs n).of_le (by first | exact ENat.LEInfty.out | simp | exact WithTop.coe_le_coe.mpr le_top | decide), fun k _ => ?_⟩, ?_⟩
  · exact ((hgs n).continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      ((hgc n).iteratedFDeriv k)
  · have hup : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n => bot_le) (fun n => ?_)
    rw [eLpNorm_sub_comm]
    exact hgl n
