import OMAStatements.S_mo_214503

/-!
# Proof of MathOverflow 214503 (Unique extension of the zero section on the doubled affine line)

For `X ⟶ Spec ℤ` covered by two affine line charts `j₀, j₁ : line ⟶ X` with `j₀ ≫ p = lineProjection`
and the generic origin `generic ≫ origin ≫ j₀` disjoint from `range j₁`:
1. Existence: `origin ≫ j₀` is a section extending `generic ≫ origin ≫ j₀`, since
   `origin ≫ lineProjection = 𝟙 base`.
2. Uniqueness: Any section `s` with `generic ≫ s = generic ≫ origin ≫ j₀` maps the generic point
   `generic η` (whose prime ideal is `⊥`) outside the open set `range j₁`. Since the closed set
   `s ⁻¹' (range j₁)ᶜ` is `PrimeSpectrum.zeroLocus S` for some `S ⊆ ℤ` and contains `⊥`, every
   element of `S` vanishes, so `s ⁻¹' range j₁ = ∅` and `range s ⊆ range j₀`. Lifting `s` through
   `j₀` gives `t : base ⟶ line` with `generic ≫ t = generic ≫ origin`, and fullness/faithfulness
   of `Scheme.Spec` forces `t = origin`.
-/

namespace OMA.P_mo_214503

open OMA.S_mo_214503 CategoryTheory AlgebraicGeometry Set

private lemma origin_comp_lineProjection : origin ≫ lineProjection = 𝟙 base := by
  rw [origin, lineProjection, ← Spec.map_comp]
  have hcomp : CommRingCat.ofHom (Polynomial.C : ℤ →+* Polynomial ℤ) ≫
      CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℤ)) = 𝟙 (CommRingCat.of ℤ) := by
    ext x
    simp
  rw [hcomp, Spec.map_id]

private theorem unique_zero_section :
    ∀ (X : Scheme) (p : X ⟶ base) (j₀ j₁ : line ⟶ X)
      [IsOpenImmersion j₀] [IsOpenImmersion j₁],
      j₀ ≫ p = lineProjection →
      range j₀ ∪ range j₁ = univ →
      Disjoint (range (generic ≫ origin ≫ j₀)) (range j₁) →
      ∃! s : base ⟶ X, s ≫ p = 𝟙 base ∧ generic ≫ s = generic ≫ origin ≫ j₀ := by
  intro X p j₀ j₁ _ _ hproj hcov hdisj
  refine ⟨origin ≫ j₀, ⟨?_, rfl⟩, ?_⟩
  · rw [Category.assoc, hproj, origin_comp_lineProjection]
  · intro s ⟨_, hs_gen⟩
    have hsub : range s ⊆ range j₀ := by
      let U : Set base := s ⁻¹' range j₁
      have hU_open : IsOpen U := (IsOpenImmersion.isOpen_range j₁).preimage s.continuous
      let η : Spec (CommRingCat.of ℚ) := ⟨⊥, Ideal.isPrime_bot⟩
      have hnot : generic η ∉ U := by
        intro hmem
        have h1 : s (generic η) ∈ range j₁ := hmem
        have h2 : s (generic η) ∈ range (generic ≫ origin ≫ j₀) := by
          refine ⟨η, ?_⟩
          change (generic ≫ origin ≫ j₀) η = s (generic η)
          rw [← hs_gen]
          rfl
        exact hdisj.notMem_of_mem_left h2 h1
      have hU_empty : ∀ b : base, b ∉ U := by
        intro b hb
        have hU_open' : IsOpen (U : Set (PrimeSpectrum (CommRingCat.of ℤ))) := hU_open
        have hbasis := PrimeSpectrum.isTopologicalBasis_basic_opens (R := CommRingCat.of ℤ)
        obtain ⟨_, ⟨r, rfl⟩, hbr, hVU⟩ := hbasis.isOpen_iff.mp hU_open' b hb
        have hr0 : r ≠ (0 : CommRingCat.of ℤ) := by
          intro hr
          rw [hr] at hbr
          have hbr' : (0 : CommRingCat.of ℤ) ∉ b.asIdeal := hbr
          exact hbr' (Ideal.zero_mem _)
        have hgen_mem : (generic η : PrimeSpectrum (CommRingCat.of ℤ)) ∈
            (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum (CommRingCat.of ℤ))) := by
          change r ∉ (generic η : PrimeSpectrum (CommRingCat.of ℤ)).asIdeal
          intro hmem
          change (Int.castRingHom ℚ) r ∈ (⊥ : Ideal ℚ) at hmem
          rw [Ideal.mem_bot, Int.coe_castRingHom] at hmem
          exact hr0 (Int.cast_eq_zero.mp hmem)
        exact hnot (hVU hgen_mem)
      intro z hz
      obtain ⟨b, rfl⟩ := hz
      have hnot1 : s b ∉ range j₁ := hU_empty b
      have hmem_univ : s b ∈ range j₀ ∪ range j₁ := by
        rw [hcov]
        exact mem_univ _
      rcases hmem_univ with h0 | h1
      · exact h0
      · exact absurd h1 hnot1
    let t : base ⟶ line := IsOpenImmersion.lift j₀ s hsub
    have ht_fac : t ≫ j₀ = s := IsOpenImmersion.lift_fac j₀ s hsub
    have hgen_t : generic ≫ t = generic ≫ origin := by
      rw [← cancel_mono j₀, Category.assoc, Category.assoc, ht_fac, hs_gen]
    have ht_eq : t = origin := by
      let f : CommRingCat.of (Polynomial ℤ) ⟶ CommRingCat.of ℤ :=
        (Scheme.Spec.preimage t).unop
      have hf_spec : Spec.map f = t := Scheme.Spec.map_preimage t
      have horig_spec : Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℤ))) =
          origin := rfl
      have hcomp_eq :
          Spec.map (f ≫ CommRingCat.ofHom (Int.castRingHom ℚ)) =
            Spec.map
              (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℤ)) ≫
                CommRingCat.ofHom (Int.castRingHom ℚ)) := by
        rw [Spec.map_comp, Spec.map_comp, hf_spec, horig_spec]
        exact hgen_t
      have hop := Scheme.Spec.map_injective hcomp_eq
      have hring : f ≫ CommRingCat.ofHom (Int.castRingHom ℚ) =
          CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℤ)) ≫
            CommRingCat.ofHom (Int.castRingHom ℚ) := Quiver.Hom.op_inj hop
      have hX : ((f.hom Polynomial.X : ℤ) : ℚ) = 0 := by
        have hx := congrArg (fun g : CommRingCat.of (Polynomial ℤ) ⟶ CommRingCat.of ℚ =>
          g.hom Polynomial.X) hring
        simpa using hx
      have hX0 : f.hom Polynomial.X = 0 := Int.cast_injective hX
      have hf_eq : f = CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℤ)) := by
        ext1
        refine Polynomial.ringHom_ext ?_ (by simpa using hX0)
        intro n
        simp
      rw [← hf_spec, hf_eq, horig_spec]
    rw [← ht_fac, ht_eq]

end OMA.P_mo_214503

theorem OMA.solution : type_of% @OMA.S_mo_214503.main :=
  OMA.P_mo_214503.unique_zero_section
