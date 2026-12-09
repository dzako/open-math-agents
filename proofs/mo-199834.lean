import OMAStatements.S_mo_199834

open OMA.S_mo_199834
open Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_199834.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)
  · intro r p hp
    change 0 < (p.1 + (r : ℂ)).im
    simpa using (show 0 < p.1.im from hp)
  · intro p
    simp [T]
  · intro r s p
    apply Prod.ext
    · simp [T, add_assoc, add_comm r s]
    · simp [T]
  · intro r p
    exact (hasFDerivAt_id (𝕜 := ℂ) p).add_const ((r : ℂ), 0)
  · intro v
    simp [omega, mul_comm]
  · intro v hv
    apply Prod.ext
    · simpa [omega] using hv (0, 1)
    · simpa [omega] using hv (1, 0)
  · intro v
    simp [omega]
  · refine ⟨(Complex.I, 0), rfl, ?_, ?_⟩
    · intro u hu
      simp [omega, hu]
    · rintro ⟨r, hr⟩
      have him := congrArg (fun v : V => v.1.im) hr
      simp at him
  · rintro ⟨A, hd, hreal⟩
    let p : U := ⟨(Complex.I, 0), by simp [U]⟩
    let f : ℂ → ℂ := fun t => (A t p).val.1
    let g : ℂ → ℂ := fun t => Complex.I + t
    have hf : Differentiable ℂ f := hd p
    have hg : Differentiable ℂ g := differentiable_id.const_add _
    have hfg (r : ℝ) : f (r : ℂ) = g (r : ℂ) :=
      congrArg Prod.fst (hreal r p)
    have hcast : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).continuousWithinAt.tendsto_nhdsWithin
          (t := {0}ᶜ) (by intro r hr; simpa using hr)
    have heq : f = g :=
      AnalyticOnNhd.eq_of_frequently_eq (fun z _ => hf.analyticAt z)
        (fun z _ => hg.analyticAt z) (hcast.frequently (Frequently.of_forall hfg))
    have hpos : 0 < (f (-Complex.I)).im := (A (-Complex.I) p).property
    simp [heq, g] at hpos
