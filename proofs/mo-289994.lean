import OMAStatements.S_mo_289994
import Mathlib

open OMA.S_mo_289994

theorem OMA.solution : type_of% @OMA.S_mo_289994.main := by
  intro P Y _ _ _ T x₀ y₀ K r hK hr hT0 hLip hCont
  haveI : Nonempty Y := ⟨y₀⟩
  have hContr : ∀ x, ContractingWith K (T x) := fun x => ⟨hK, hLip x⟩
  let g : P → Y := fun x => ContractingWith.fixedPoint (T x) (hContr x)
  have hg_fix : ∀ x, T x (g x) = g x := fun x => (hContr x).fixedPoint_isFixedPt
  have hK1 : (0 : ℝ) < 1 - K := sub_pos.mpr hK
  let s : Set P := {x : P | dist (T x y₀) y₀ < (1 - K) * r}
  have hs_open : IsOpen s :=
    isOpen_lt ((hCont y₀).dist continuous_const) continuous_const
  have hx0 : x₀ ∈ s := by
    change dist (T x₀ y₀) y₀ < (1 - K) * r
    rw [hT0, dist_self]
    exact mul_pos hK1 hr
  have hg_ball : ∀ x ∈ s, g x ∈ Metric.closedBall y₀ r := by
    intro x hx
    rw [Metric.mem_closedBall]
    have htri := dist_triangle (T x (g x)) (T x y₀) y₀
    have hlip := (hLip x).dist_le_mul (g x) y₀
    rw [hg_fix x] at htri hlip
    have h2 : (1 - (K : ℝ)) * dist (g x) y₀ ≤ dist (T x y₀) y₀ := by linarith
    have h3 : (1 - (K : ℝ)) * dist (g x) y₀ < (1 - (K : ℝ)) * r := lt_of_le_of_lt h2 hx
    nlinarith
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hT_tend : Filter.Tendsto (fun x' => T x' (g x)) (nhds x) (nhds (T x (g x))) :=
      (hCont (g x)).continuousAt.tendsto
    rw [Metric.tendsto_nhds] at hT_tend
    filter_upwards [hT_tend ((1 - (K : ℝ)) * ε) (mul_pos hK1 hε)] with x' hx'
    have htri := dist_triangle (T x' (g x')) (T x' (g x)) (T x (g x))
    have hlip := (hLip x').dist_le_mul (g x') (g x)
    rw [hg_fix x'] at htri hlip
    rw [hg_fix x] at htri hx'
    have h2 : (1 - (K : ℝ)) * dist (g x') (g x) ≤ dist (T x' (g x)) (g x) := by linarith
    have h3 : (1 - (K : ℝ)) * dist (g x') (g x) < (1 - (K : ℝ)) * ε := lt_of_le_of_lt h2 hx'
    nlinarith
  refine ⟨s, hs_open, hx0, fun x => g x.1, hg_cont.comp continuous_subtype_val, ?_⟩
  intro x y
  constructor
  · rintro ⟨_, hy⟩
    exact (hContr x.1).fixedPoint_unique' hy (hg_fix x.1)
  · rintro rfl
    exact ⟨hg_ball x.1 x.2, hg_fix x.1⟩
