import OMAStatements.S_mo_495339

open Filter Set Topology

private theorem compactUnionLocallyCompact {X : Type*} [MetricSpace X]
    (arcs : ℕ → Set X) (hlocal : LocallyFinite arcs) (hcompact : ∀ n, IsCompact (arcs n))
    (hclosed : IsClosed (⋃ n, arcs n)) : WeaklyLocallyCompactSpace (⋃ n, arcs n : Set X) := by
  refine ⟨?_⟩
  intro x
  obtain ⟨u, hu, hfinite⟩ := hlocal x.val
  let K := ⋃ i ∈ {i | (arcs i ∩ u).Nonempty}, arcs i
  have hK : IsCompact K := hfinite.isCompact_biUnion (fun i _ => hcompact i)
  refine ⟨Subtype.val ⁻¹' K, hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage hK, ?_⟩
  apply mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hu)
  intro y hy
  obtain ⟨i, hi⟩ := mem_iUnion.mp y.property
  exact mem_iUnion₂.mpr ⟨i, ⟨y, hi, hy⟩, hi⟩

private theorem extendIntervalCoordinate {X : Type*} [MetricSpace X]
    (j : Ico (0 : ℝ) 1 → X) (hj : IsClosedEmbedding j) :
    ∃ g : C(X, Ico (0 : ℝ) 1), ∀ t, g (j t) = t := by
  let coord : C(Ico (0 : ℝ) 1, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hn : (Ico (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨g, hg, hEq⟩ := coord.exists_extension_forall_mem_of_isClosedEmbedding
    (fun t => t.property) hn hj
  refine ⟨⟨fun x => ⟨g x, hg x⟩, g.continuous.subtype_mk _⟩, fun t => Subtype.ext ?_⟩
  exact congr_fun hEq t

theorem OMA.solution : type_of% @OMA.S_mo_495339.main := by
  intro X _ arcs p hlocal harcs a e he _ htop
  have hcompact (n : ℕ) : IsCompact (arcs n) := by
    obtain ⟨f, hf, hrange, _, _⟩ := harcs n
    exact hrange ▸ isCompact_range hf.continuous
  let A : Set X := ⋃ n, arcs n
  have hA : IsClosed A := hlocal.isClosed_iUnion (fun n => (hcompact n).isClosed)
  let : WeaklyLocallyCompactSpace A := compactUnionLocallyCompact arcs hlocal hcompact hA

  -- Restrict the given arc to parameters strictly below its infinite endpoint.
  let incl : Ico (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun t => ⟨t.val, t.2.1, t.2.2.le⟩
  have hincl : IsEmbedding incl := by
    have hval : IsEmbedding (Subtype.val : Icc (0 : ℝ) 1 → ℝ) := IsEmbedding.subtypeVal
    apply (hval.of_comp_iff (f := incl)).1
    exact IsEmbedding.subtypeVal
  have hfinite (t : Ico (0 : ℝ) 1) : e (incl t) ≠ OnePoint.infty := by
    intro ht
    have h := congrArg Subtype.val (he.injective (ht.trans htop.symm))
    exact (ne_of_lt t.2.2) h
  classical
  choose f hf using fun t => OnePoint.ne_infty_iff_exists.mp (hfinite t)
  let coeA : A → OnePoint A := (↑)
  have hcomp : coeA ∘ f = e ∘ incl := funext hf
  have hfEmbedding : IsEmbedding f := by
    apply (OnePoint.isOpenEmbedding_coe.isEmbedding.of_comp_iff (f := f)).1
    change IsEmbedding (coeA ∘ f)
    rw [hcomp]
    exact he.comp hincl
  have hfRange : range f = coeA ⁻¹' range e := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨incl t, (hf t).symm⟩
    · rintro ⟨t, ht⟩
      have hlt : t.val < 1 := by
        refine lt_of_le_of_ne t.2.2 ?_
        intro h
        have ht' : t = ⟨1, by norm_num⟩ := Subtype.ext h
        exact OnePoint.coe_ne_infty y (ht.symm.trans ((congrArg e ht').trans htop))
      refine ⟨⟨t.val, t.2.1, hlt⟩, OnePoint.coe_injective ?_⟩
      exact (hf _).trans ht

  -- The compactification is Hausdorff, so the full compact arc is closed there.
  have hfClosed : IsClosedEmbedding f := by
    refine ⟨hfEmbedding, ?_⟩
    rw [hfRange]
    exact (isCompact_range he.continuous).isClosed.preimage OnePoint.continuous_coe
  let j : Ico (0 : ℝ) 1 → X := Subtype.val ∘ f
  have hjClosed : IsClosedEmbedding j := hA.isClosedEmbedding_subtypeVal.comp hfClosed
  let R : Set X := Subtype.val '' (coeA ⁻¹' range e)
  have hjRange : range j = R := by
    change range (Subtype.val ∘ f) = R
    rw [Set.range_comp, hfRange]

  -- Apply Tietze within the half-open interval, then map back into the arc.
  obtain ⟨g, hg⟩ := extendIntervalCoordinate j hjClosed
  change IsClosed R ∧ ∃ r : C(X, R), ∀ x : R, r x.val = x
  refine ⟨hjRange ▸ hjClosed.isClosed_range, ⟨⟨fun x => ⟨j (g x), ?_⟩, ?_⟩, ?_⟩⟩
  · rw [← hjRange]
    exact mem_range_self _
  · exact (hjClosed.continuous.comp g.continuous).subtype_mk _
  · intro x
    obtain ⟨t, ht⟩ : x.val ∈ range j := hjRange.symm ▸ x.property
    apply Subtype.ext
    change j (g x.val) = x.val
    rw [← ht, hg]
