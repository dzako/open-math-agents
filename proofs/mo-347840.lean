import OMAStatements.S_mo_347840

/-!
# Proof for MathOverflow 347840

We witness the nondiscrete locally compact Hausdorff spaces `A = ℝ × Bool` and `B = ℝ` with the
two-sheeted covering projection `f = Prod.fst : C(ℝ × Bool, ℝ)`. The section
`s x = (x, false)` satisfies `f ∘ s = id`, so `s* : C(ℝ × Bool, X) → C(ℝ, X)` is a continuous
left inverse to `f* : C(ℝ, X) → C(ℝ × Bool, X)`. For any compact Hausdorff space `X` and compact
`K ⊆ C(ℝ × Bool, X)`, `K` is closed in the Hausdorff space `C(ℝ × Bool, X)`, so `(f*)⁻¹' K` is
a closed subset of the compact image `(s*) '' K`, hence compact.
-/

/-- Proof of `OMA.S_mo_347840.main`: precomposition by the 2-to-1 covering `ℝ × Bool → ℝ` is
proper on `C(ℝ, X) → C(ℝ × Bool, X)` for every compact Hausdorff space `X`. -/
theorem OMA.solution : type_of% @OMA.S_mo_347840.main := by
  have hnot_disc_R : ¬ DiscreteTopology ℝ := by
    intro h
    have hopen : IsOpen ({0} : Set ℝ) := isOpen_discrete {0}
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 rfl
    have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      simp [Metric.mem_ball, abs_of_pos hε, hε]
    have h0 := Set.mem_singleton_iff.mp (hball hmem)
    linarith
  have hnot_disc_prod : ¬ DiscreteTopology (ℝ × Bool) := by
    intro h
    apply hnot_disc_R
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have hopen : IsOpen ({(x, false)} : Set (ℝ × Bool)) := isOpen_discrete {(x, false)}
    have hpre : (fun y : ℝ => (y, false)) ⁻¹' ({(x, false)} : Set (ℝ × Bool)) = {x} := by
      ext y
      simp
    rw [← hpre]
    exact hopen.preimage (continuous_id.prodMk continuous_const)
  refine ⟨ℝ × Bool, ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hnot_disc_prod, hnot_disc_R, ?_⟩
  let f : C(ℝ × Bool, ℝ) := ⟨Prod.fst, continuous_fst⟩
  let s : C(ℝ, ℝ × Bool) := ⟨fun x => (x, false), continuous_id.prodMk continuous_const⟩
  refine ⟨f, fun X _ _ _ K hK => ?_⟩
  have hcont_f : Continuous (fun g : C(ℝ, X) => g.comp f) :=
    ContinuousMap.continuous_precomp f
  have hcont_s : Continuous (fun h : C(ℝ × Bool, X) => h.comp s) :=
    ContinuousMap.continuous_precomp s
  have hK_closed : IsClosed K := hK.isClosed
  have hpre_closed : IsClosed ((fun g : C(ℝ, X) => g.comp f) ⁻¹' K) :=
    hK_closed.preimage hcont_f
  have himg_compact : IsCompact ((fun h : C(ℝ × Bool, X) => h.comp s) '' K) :=
    hK.image hcont_s
  refine IsCompact.of_isClosed_subset himg_compact hpre_closed ?_
  intro g hg
  refine ⟨g.comp f, hg, ?_⟩
  ext x
  rfl
