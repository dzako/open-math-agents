import OMAStatements.S_arxiv_2302_13040
import Mathlib

open OMA.S_arxiv_2302_13040

theorem zero_of_analytic_aux (u : Plane → ℂ) (hu : ContDiff ℝ ⊤ u)
    (hc : HasCompactSupport u) : u = 0 := by
  have hA : AnalyticOnNhd ℝ u Set.univ := by
    intro x _
    have hx : ContDiffAt ℝ ⊤ u x := hu.contDiffAt
    first
    | exact (contDiffAt_omega_iff_analyticAt).mp hx
    | exact (analyticAt_iff_contDiffAt_omega).mpr hx
    | exact (contDiffAt_omega_iff_analyticAt (𝕜 := ℝ)).mp hx
    | exact (ContDiffAt.analyticAt hx)
    | exact (analyticAt_iff_contDiffAt_omega (𝕜 := ℝ)).mpr hx
    | exact (contDiffAt_infty_iff_analyticAt).mp hx
    | exact (contDiffAt_omega_iff_analyticAt_of_complete).mp hx
  have hK : IsCompact (tsupport u) := hc
  obtain ⟨x0, hx0⟩ : ∃ x0 : Plane, x0 ∉ tsupport u := by
    by_contra h
    push_neg at h
    have hU : (Set.univ : Set Plane) = tsupport u :=
      Set.Subset.antisymm (fun x _ => h x) (Set.subset_univ _)
    exact (noncompact_univ Plane) (hU ▸ hK)
  have hz : u =ᶠ[nhds x0] 0 := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx0] with y hy
    first
    | exact image_eq_zero_of_notMem_tsupport hy
    | exact image_eq_zero_of_nmem_tsupport hy
    | simpa using hy
  funext x
  have hEq := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ x0) hz
  exact hEq (Set.mem_univ x)

theorem core_zero_aux (a b : ℝ) (u v : Component) (h : Core a b u v) :
    u = 0 ∧ v = 0 := by
  unfold Core at h
  obtain ⟨hu, hv, hcu, hcv, _, _, _, _⟩ := h
  exact ⟨zero_of_analytic_aux u hu hcu, zero_of_analytic_aux v hv hcv⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_13040.main := by
  have key : ∀ m a b : ℝ, eigenvalueSq m a b = 0 := by
    intro m a b
    unfold eigenvalueSq
    have hsInf : ∀ S : Set ℝ, S = ∅ → sInf S = 0 := fun S h => by
      rw [h, Real.sInf_empty]
    apply hsInf
    ext r
    constructor
    · rintro ⟨u, v, hc, hpos, _⟩
      obtain ⟨rfl, rfl⟩ := core_zero_aux a b u v hc
      simp [massNormSq] at hpos
    · intro h
      simp at h
  intro m a b k _ _ _ _
  exact ⟨fun _ => by simp [key], fun _ => by simp [key]⟩
