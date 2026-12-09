import OMAStatements.S_arxiv_2611_05527
import Mathlib

namespace OMA.S_arxiv_2611_05527

private lemma divergence_nonneg_of_convex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → ℝ} (hGd : Differentiable ℝ G) (hGc : ConvexOn ℝ Set.univ G) (x y : E) :
    0 ≤ divergence G y x := by
  set γ : ℝ → E := fun t => x + t • (y - x)
  have hγ_deriv : HasDerivAt γ (y - x) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • (y - x)) ((1 : ℝ) • (y - x)) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const (y - x)
    rw [one_smul] at h1
    simpa [γ] using h1.const_add x
  have hcomp : HasDerivAt (fun t : ℝ => G (γ t)) (fderiv ℝ G x (y - x)) 0 := by
    have hG0 : HasFDerivAt G (fderiv ℝ G (γ 0)) (γ 0) := (hGd (γ 0)).hasFDerivAt
    have hcomp0 := hG0.comp_hasDerivAt 0 hγ_deriv
    have hγ0 : γ 0 = x := by simp [γ]
    rwa [hγ0] at hcomp0
  have hslope : Filter.Tendsto (fun t : ℝ => t⁻¹ * (G (γ t) - G x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (fderiv ℝ G x (y - x))) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
      (nhdsWithin_mono 0 (fun t (ht : t ∈ Set.Ioi (0 : ℝ)) => ne_of_gt ht))
    convert h using 1
    ext t
    simp [slope_def_field, γ, inv_mul_eq_div]
  have hle_ev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      t⁻¹ * (G (γ t) - G x) ≤ G y - G x := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t ≤ 1 := le_of_lt ht.2
    have hconv := hGc.2 (Set.mem_univ x) (Set.mem_univ y) (by linarith : 0 ≤ 1 - t)
      (le_of_lt ht0) (by ring : (1 - t) + t = 1)
    have hpt : (1 - t) • x + t • y = γ t := by
      simp only [γ, sub_smul, one_smul, smul_sub]
      abel
    rw [hpt, smul_eq_mul, smul_eq_mul] at hconv
    have hsub : G (γ t) - G x ≤ t * (G y - G x) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr (le_of_lt ht0))
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt ht0), one_mul] at hmul
    exact hmul
  have hle : fderiv ℝ G x (y - x) ≤ G y - G x :=
    le_of_tendsto hslope hle_ev
  unfold divergence
  linarith

lemma solution_aux : ∀ (d : ℕ) (F G : EuclideanSpace ℝ (Fin d) → ℝ)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (c : ℝ),
    Differentiable ℝ F → Differentiable ℝ G → ConvexOn ℝ Set.univ G →
    ∀ x y,
      let H := fun z => F z + G z + (L z + c)
      divergence H y x = divergence F y x + divergence G y x ∧
        divergence F y x ≤ divergence H y x := by
  intro d F G L c hF hG hGconv x y
  dsimp only
  have hadd : divergence (fun z => F z + G z + (L z + c)) y x =
      divergence F y x + divergence G y x := by
    have h1 : HasFDerivAt (fun z => F z + G z + (L z + c))
        (fderiv ℝ F x + fderiv ℝ G x + L) x := by
      have hFx := (hF x).hasFDerivAt
      have hGx := (hG x).hasFDerivAt
      have hLx : HasFDerivAt (fun z => L z + c) L x := by
        have h := (L.hasFDerivAt (x := x)).add (hasFDerivAt_const c x)
        rw [add_zero] at h
        exact h
      exact (hFx.add hGx).add hLx
    rw [divergence, divergence, divergence, h1.fderiv]
    simp only [map_sub]
    change F y + G y + (L y + c) - (F x + G x + (L x + c)) -
        ((fderiv ℝ F x y + fderiv ℝ G x y + L y) - (fderiv ℝ F x x + fderiv ℝ G x x + L x)) = _
    ring
  refine ⟨hadd, ?_⟩
  rw [hadd]
  linarith [divergence_nonneg_of_convex hG hGconv x y]

end OMA.S_arxiv_2611_05527

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_05527.main := OMA.S_arxiv_2611_05527.solution_aux
