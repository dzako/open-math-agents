import OMAStatements.S_mo_291032
import Mathlib

namespace OMA.H291032
open OMA.S_mo_291032 MeasureTheory Filter Topology

theorem X : type_of% @OMA.S_mo_291032.main := by
  intro X _ μ H _ _ _ _ _ _ F
  let S : Submodule ℂ (Lp H 2 μ) :=
    { carrier := {f | ∀ᵐ x ∂μ, F.P x (f x) = f x}
      zero_mem' := by
        show ∀ᵐ x ∂μ, F.P x ((0 : Lp H 2 μ) x) = (0 : Lp H 2 μ) x
        filter_upwards [Lp.coeFn_zero H 2 μ] with x hx
        rw [hx]; simp
      add_mem' := by
        intro f g hf hg
        show ∀ᵐ x ∂μ, F.P x ((f + g : Lp H 2 μ) x) = (f + g : Lp H 2 μ) x
        filter_upwards [Lp.coeFn_add f g, hf, hg] with x hx h1 h2
        rw [hx, Pi.add_apply, map_add, h1, h2]
      smul_mem' := by
        intro c f hf
        show ∀ᵐ x ∂μ, F.P x ((c • f : Lp H 2 μ) x) = (c • f : Lp H 2 μ) x
        filter_upwards [Lp.coeFn_smul c f, hf] with x hx h1
        rw [hx, Pi.smul_apply, map_smul, h1] }
  refine ⟨S, ?_, fun f => Iff.rfl, fun f g => ?_⟩
  · apply IsSeqClosed.isClosed
    intro u f hu hlim
    have hm := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' u f).1 hlim
    have hmeas := tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      (fun n => (Lp.aestronglyMeasurable (u n))) (Lp.aestronglyMeasurable f) hm
    obtain ⟨ns, _, hns⟩ := hmeas.exists_seq_tendsto_ae
    have hall : ∀ᵐ x ∂μ, ∀ n, F.P x (u n x) = u n x := ae_all_iff.2 (fun n => hu n)
    show ∀ᵐ x ∂μ, F.P x (f x) = f x
    filter_upwards [hns, hall] with x hx hx2
    have h1 : Tendsto (fun i => F.P x (u (ns i) x)) atTop (𝓝 (F.P x (f x))) :=
      ((F.P x).continuous.tendsto _).comp hx
    have h2 : Tendsto (fun i => F.P x (u (ns i) x)) atTop (𝓝 (f x)) := by
      simpa only [hx2] using hx
    exact tendsto_nhds_unique h1 h2
  · exact MeasureTheory.L2.inner_def (f : Lp H 2 μ) (g : Lp H 2 μ)
end OMA.H291032

theorem OMA.solution : type_of% @OMA.S_mo_291032.main := OMA.H291032.X
