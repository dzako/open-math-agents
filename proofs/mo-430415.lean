import OMAStatements.S_mo_430415
import Mathlib

/-!
The statement is false. Take two points `p`, `q` at distance `1` and `a n i = p` if `i = 0`,
`q` otherwise, so `a 2 = ![p, q]`. For a putative `Z`, use the two test functions
`f 0 = bp`, `f 1 = bq`, smooth bumps centred at `p` and `q` with outer radius `1/2`, so that
`bp p = 1`, `bp q = 0`, `bq q = 1`. The cylinder function is `C^∞` at `0`, so its second
derivative is symmetric, but the required formula gives `D²(e₀, e₁) = bp p * bq q = 1` and
`D²(e₁, e₀) = bq p * bp q = 0`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430415.main) := by
  intro h
  obtain ⟨p, q, hpq⟩ : ∃ p q : EuclideanSpace ℝ (Fin 4), dist q p = 1 :=
    ⟨0, EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨bp, hbp⟩ : ∃ bp : ContDiffBump p, bp.rOut ≤ 1 :=
    ⟨⟨1/4, 1/2, by norm_num, by norm_num⟩, by norm_num⟩
  let bq : ContDiffBump q := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  have hp1 : bp p = 1 := bp.one_of_mem_closedBall (Metric.mem_closedBall_self bp.rIn_pos.le)
  have hq0 : bp q = 0 := bp.zero_of_le_dist (by rw [hpq]; exact hbp)
  have hqq : bq q = 1 := bq.one_of_mem_closedBall (Metric.mem_closedBall_self bq.rIn_pos.le)
  obtain ⟨Z, -, hZ⟩ := h (fun _ i => if (i : ℕ) = 0 then p else q)
  have hTest : ∀ j, OMA.S_mo_430415.Test (![⇑bp, ⇑bq] j) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · show OMA.S_mo_430415.Test ⇑bp
      exact And.intro bp.contDiff bp.hasCompactSupport
    · show OMA.S_mo_430415.Test ⇑bq
      exact And.intro bq.contDiff bq.hasCompactSupport
  obtain ⟨hcd, hform⟩ := hZ 2 ![⇑bp, ⇑bq] hTest
  have hs := hcd.isSymmSndFDerivAt
    (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have key : iteratedFDeriv ℝ 2 (OMA.S_mo_430415.normalizedCylinder Z ![⇑bp, ⇑bq]) 0
      ![![1, 0], ![0, 1]] =
      iteratedFDeriv ℝ 2 (OMA.S_mo_430415.normalizedCylinder Z ![⇑bp, ⇑bq]) 0
      ![![0, 1], ![1, 0]] := by
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    exact hs _ _
  rw [hform 2, hform 2] at key
  simp [Fin.sum_univ_two, Fin.prod_univ_two, hp1, hq0, hqq] at key
