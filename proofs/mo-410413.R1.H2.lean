import OMAReductions.R_mo_410413_R1

open OMA.S_mo_410413 Set Filter
open scoped Topology

/-- A twice differentiable function of positive second derivative has no
attained maximum on the open ray. This also applies after arbitrary relabeling. -/
theorem OMA.noRayMaximum (g : ℝ → ℝ) (hg : ∀ s ∈ ray, positiveSecond g s)
    (s : ℝ) (hs : s ∈ ray) : ¬ ∀ t ∈ ray, g t ≤ g s := by
  intro max
  have convex : StrictConvexOn ℝ ray g := by
    apply strictConvexOn_of_deriv2_pos' (convex_Ioi 0)
    · intro t ht
      obtain ⟨_,_,hd,_,_⟩ := hg t ht
      exact hd.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨_,_,_,hd,hp⟩ := hg t ht
      change 0 < deriv (deriv g) t
      rwa [hd.deriv]
  change 0 < s at hs
  have h₁ : s/2 ∈ ray := by change 0 < s/2; linarith
  have h₂ : 3*s/2 ∈ ray := by change 0 < 3*s/2; linarith
  have mid : g ((1/2 : ℝ) • (s/2) + (1/2 : ℝ) • (3*s/2)) <
      (1/2 : ℝ) • g (s/2) + (1/2 : ℝ) • g (3*s/2) :=
    convex.2 h₁ h₂ (by intro eq; linarith) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at mid
  rw [show (1/2 : ℝ)*(s/2)+(1/2)*(3*s/2)=s by ring] at mid
  linarith [max _ h₁, max _ h₂]

/-- Already the first scaled derivative of the exponential has an interior
maximum. Consequently no choice of the source bijection works for n≥1. -/
theorem OMA.expFails {n : ℕ} (hn : 1 ≤ n) : ¬ original Real.exp n := by
  rintro ⟨_,h,bij,curves⟩
  obtain ⟨s,hs,eq⟩ := bij.surjOn (show (1:ℝ) ∈ ray by norm_num)
  have formula (x : ℝ) : profile Real.exp 1 x = x * Real.exp (-x) := by
    have d := (Real.hasDerivAt_exp (x*(-1))).comp (-1) ((hasDerivAt_id (-1 : ℝ)).const_mul x)
    simpa [profile, iteratedDeriv_one, Function.comp_def, mul_comm] using d.deriv
  apply OMA.noRayMaximum _ (curves 1 hn) s hs
  intro t _
  change profile Real.exp 1 (h t) ≤ profile Real.exp 1 (h s)
  simpa [formula, eq] using Real.mul_exp_neg_le_exp_neg_one (h t)

theorem OMA.solution : OMA.R_mo_410413_R1.H2 := by
  intro J w e clk g v hg s hs
  have invmem {y : ℝ} (hy : y ∈ ray) : e.symm y ∈ J := by
    rw [← clk.1]
    exact e.map_target (clk.2.1.symm ▸ hy)
  have changeTime {y : ℝ} (hy : y ∈ ray) : HasDerivAt e.symm (w (e.symm y))⁻¹ y := by
    obtain ⟨hw,he⟩ := clk.2.2.2.1 _ (invmem hy)
    exact e.hasDerivAt_symm (clk.2.1.symm ▸ hy) hw.ne' he
  have first {y : ℝ} (hy : y ∈ ray) : HasDerivAt (g ∘ e.symm) (v (e.symm y)) y := by
    have hw := (clk.2.2.2.1 _ (invmem hy)).1.ne'
    have h := (hg _ (invmem hy)).1.comp y (changeTime hy)
    have cancel : w (e.symm y) * v (e.symm y) * (w (e.symm y))⁻¹ = v (e.symm y) := by
      field_simp
    rw [cancel] at h
    exact h
  have locally : deriv (g ∘ e.symm) =ᶠ[𝓝 s] v ∘ e.symm := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with y hy
    exact (first hy).deriv
  obtain ⟨a,ha,hv⟩ := (hg _ (invmem hs)).2
  obtain ⟨hw,_⟩ := clk.2.2.2.1 _ (invmem hs)
  exact ⟨v (e.symm s), a*(w (e.symm s))⁻¹, first hs,
    (hv.comp s (changeTime hs)).congr_of_eventuallyEq locally, mul_pos ha (inv_pos.mpr hw)⟩
