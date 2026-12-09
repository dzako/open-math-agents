import OMAStatements.S_mo_457020

/-
Radial boundary obstruction from the limited statement formalized by @Genbox.
Source: https://mathoverflow.net/questions/457020 .
Only the radial non-integrability is proved here; the Sobolev-space membership
of a proposed profile and the polar-coordinate reduction are outside this statement.
The proof uses Mathlib's criterion for non-integrability at a simple pole.
-/

open Filter Asymptotics MeasureTheory Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_457020.main := by
  intro k
  let f : ℝ → ℝ := fun r => r ^ (2 * k + 1) / (1 - r ^ 2)
  let h : ℝ → ℝ := fun r => -(r + 1) / r ^ (2 * k + 1)
  have hc : ContinuousAt h 1 := by
    dsimp [h]
    fun_prop (disch := norm_num)
  have hb : h =O[𝓝[≠] (1 : ℝ)] (fun _ => (1 : ℝ)) :=
    (hc.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  have he : (fun r : ℝ => h r * f r) =ᶠ[𝓝[≠] (1 : ℝ)]
      (fun r => (r - 1)⁻¹) := by
    have hp : ∀ᶠ r : ℝ in 𝓝[≠] (1 : ℝ), 0 < r :=
      (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [hp, self_mem_nhdsWithin] with r hr hne
    have hr0 : r ≠ 0 := ne_of_gt hr
    have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hne
    have hrp : r + 1 ≠ 0 := by positivity
    have hr2 : 1 - r ^ 2 ≠ 0 := by
      intro hz
      have : (r - 1) * (r + 1) = 0 := by nlinarith
      exact (mul_ne_zero hr1 hrp) this
    dsimp [f, h]
    field_simp [hr0, hr1, hr2]
    ring
  apply not_intervalIntegrable_of_sub_inv_isBigO_punctured
    (f := f) (c := 1) ?_ (by norm_num) (by norm_num [uIcc_of_le])
  simpa only [one_mul] using
    ((hb.mul (isBigO_refl f (𝓝[≠] (1 : ℝ)))).congr' he EventuallyEq.rfl)
