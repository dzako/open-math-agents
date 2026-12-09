import OMAStatements.S_mo_437044
import Mathlib
namespace OMA.S_mo_437044
private theorem cc {n} (v : V n) : C n (C n v) = v := funext fun i => star_star _
private theorem cs {n} (z : ℂ) (v : V n) : C n (z • v) = star z • C n v := funext fun i => map_mul (starRingEnd ℂ) _ _
private theorem promote {n} {g : V n → V n} {x} {L : V n →L[ℝ] V n} (h : HasFDerivAt g L x) (s : ∀ (z : ℂ) v, L (z • v) = z • L v) : DifferentiableAt ℂ g x := by
 let K : V n →L[ℂ] V n := { toFun := L, map_add' := L.map_add, map_smul' := s, cont := L.cont }
 exact (show HasFDerivAt g K x by rwa [hasFDerivAt_iff_isLittleO] at h ⊢).differentiableAt
private theorem post {n} (g : V n → V n) (x) : DifferentiableAt ℂ (C n ∘ g) x ↔ Anti g x := by
 constructor
 · intro h
   let D := fderiv ℂ (C n ∘ g) x
   refine ⟨(C n).toContinuousLinearMap.comp (D.restrictScalars ℝ), ?_, ?_⟩
   · simpa [cc] using ((C n).hasFDerivAt.comp x (h.hasFDerivAt.restrictScalars ℝ))
   · intro z v; show C n (D (z • v)) = star z • C n (D v); rw [map_smul, cs]
 · rintro ⟨L,h,s⟩
   apply promote ((C n).hasFDerivAt.comp x h)
   intro z v; show C n (L (z • v)) = z • C n (L v); rw [s, cs, star_star]
private theorem pre {n} (g : V n → V n) (x) : DifferentiableAt ℂ (g ∘ C n) (C n x) ↔ Anti g x := by
 constructor
 · intro h
   let D := fderiv ℂ (g ∘ C n) (C n x)
   have hd : HasFDerivAt _ D (C n x) := h.hasFDerivAt
   refine ⟨(D.restrictScalars ℝ).comp (C n).toContinuousLinearMap, ?_, ?_⟩
   · simpa [Function.comp_def, cc] using ((hd.restrictScalars ℝ).comp x (C n).hasFDerivAt)
   · intro z v; show D (C n (z • v)) = star z • D (C n v); rw [cs,map_smul]
 · rintro ⟨L,h,s⟩
   apply promote ((show HasFDerivAt g L (C n (C n x)) by rwa [cc]).comp (C n x) (C n).hasFDerivAt)
   intro z v; show L (C n (z • v)) = z • L (C n v); rw [cs,s,star_star]
end OMA.S_mo_437044
open OMA.S_mo_437044 in
theorem OMA.solution : type_of% @OMA.S_mo_437044.main := by
 intros; simp only [InCharts, post, pre]
