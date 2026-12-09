import OMAStatements.S_mo_267294

open OMA.S_mo_267294
open AlgebraicGeometry Set TopologicalSpace
open scoped Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_267294.main := by
  classical
  let R := CommRingCat.of (Polynomial (Polynomial ℚ))
  let X := Spec R
  let e₀ := Polynomial.evalRingHom (0 : Polynomial ℚ)
  let x : X := PrimeSpectrum.comap e₀ (⊥ : PrimeSpectrum (Polynomial ℚ))
  have he₀ : Function.Surjective e₀ := by
    intro n
    exact ⟨Polynomial.C n, by simp [e₀]⟩
  have hx : ¬ IsClosed ({x} : Set X) := by
    intro h
    have h' : IsClosed ({(⊥ : PrimeSpectrum (Polynomial ℚ))} : Set (PrimeSpectrum (Polynomial ℚ))) := by
      apply (PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _ he₀).isClosed_iff_image_isClosed.mpr
      rw [Set.image_singleton]
      exact h
    have hm := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp h'
    exact Polynomial.not_isField ℚ (Ring.isField_iff_maximal_bot.mpr hm)
  let s : Γ(X, ⊤) := (Scheme.ΓSpecIso R).inv Polynomial.X
  have hs : s ≠ 0 := by
    intro h
    have hh := congrArg (Scheme.ΓSpecIso R).hom h
    simpa [s, R] using hh
  have hsu : ¬ IsUnit (X.presheaf.germ ⊤ x trivial s) := by
    rw [← Scheme.mem_basicOpen_top, show X.basicOpen s = PrimeSpectrum.basicOpen (Polynomial.X : Polynomial (Polynomial ℚ)) from basicOpen_eq_of_affine _]
    change ¬ Polynomial.X ∉ (PrimeSpectrum.comap e₀ (⊥ : PrimeSpectrum (Polynomial ℚ))).asIdeal
    simp [e₀]
  let M : PrimeSystem X := fun y =>
    if y = x then {IsLocalRing.closedPoint (X.presheaf.stalk y)} else univ
  have hM : ∀ y, IsClosed (M y) ∧ (M y).Nonempty := by
    intro y
    by_cases h : y = x
    · simp only [M, if_pos h]
      exact ⟨IsLocalRing.isClosed_singleton_closedPoint _, singleton_nonempty _⟩
    · simp only [M, if_neg h]
      exact ⟨isClosed_univ, ⟨IsLocalRing.closedPoint _, trivial⟩⟩
  refine ⟨X, M, hM, ?_⟩
  intro Y
  refine ⟨fun E => ?_⟩
  letI : QuasiSober (LocalizedPoint X M) := E.isClosedEmbedding.quasiSober
  let C : Set X := closure {x}
  let D : Set X := C ∩ closedPoints X
  letI : JacobsonSpace X := by
    change JacobsonSpace (PrimeSpectrum (Polynomial (Polynomial ℚ)))
    infer_instance
  have hD : closure D = C := closure_inter_closedPoints isClosed_closure
  have hDi : IsIrreducible D := by
    rw [← isIrreducible_iff_closure, hD]
    exact isIrreducible_singleton.closure
  let f : D → LocalizedPoint X M := fun y =>
    ⟨y, ⊥, by
      have h : (y : X) ≠ x := fun h => hx (h ▸ y.property.2)
      simp [M, h]⟩
  have hf : Continuous f := by
    apply continuous_generateFrom_iff.mpr
    rintro V ⟨U, t, rfl⟩
    by_cases ht : t = 0
    · subst t
      have hh : f ⁻¹' basic X M U 0 = ∅ := by
        ext y
        simp [basic, f]
      rw [hh]
      exact isOpen_empty
    · have hh : f ⁻¹' basic X M U t = Subtype.val ⁻¹' (U : Set X) := by
        ext y
        change (∃ h : (y : X) ∈ U, X.presheaf.germ U y h t ∉ (⊥ : PrimeSpectrum (X.presheaf.stalk y)).asIdeal) ↔ (y : X) ∈ U
        constructor
        · exact fun h => h.choose
        · intro h
          refine ⟨h, ?_⟩
          simpa using fun hz => ht (germ_injective_of_isIntegral X y h (by simpa using hz))
      rw [hh]
      exact U.isOpen.preimage continuous_subtype_val
  let p : LocalizedPoint X M → X := LocalizedPoint.base
  have hp : Continuous p := by
    apply continuous_def.mpr
    intro V hV
    let U : X.Opens := ⟨V, hV⟩
    have hh : p ⁻¹' V = basic X M U 1 := by
      ext y
      change y.base ∈ U ↔ ∃ h : y.base ∈ U, X.presheaf.germ U y.base h 1 ∉ y.prime.asIdeal
      simp only [map_one]
      exact ⟨fun h => ⟨h, Ideal.one_notMem _⟩, fun h => h.choose⟩
    rw [hh]
    exact isOpen_generateFrom_of_mem ⟨U, 1, rfl⟩
  letI : IrreducibleSpace D := isIrreducible_iff_irreducibleSpace.mp hDi
  have hF : IsIrreducible (range f) := by
    rw [← image_univ]
    exact (IrreducibleSpace.isIrreducible_univ D).image f hf.continuousOn
  obtain ⟨z, hz⟩ := QuasiSober.sober hF.closure isClosed_closure
  have hpx : IsGenericPoint (p z) C := by
    have h := hz.image hp
    rw [closure_image_closure hp] at h
    have he : p '' range f = D := by
      ext y
      constructor
      · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
        exact w.property
      · intro hy
        exact ⟨f ⟨y, hy⟩, mem_range_self _, rfl⟩
    rwa [he, hD] at h
  have hb : z.base = x := hpx.eq isGenericPoint_closure
  have hzprime : z.prime = IsLocalRing.closedPoint _ := by
    have h := z.selected
    simpa [M, hb] using h
  let V := basic X M ⊤ s
  have hV : IsOpen V := isOpen_generateFrom_of_mem ⟨⊤, s, rfl⟩
  obtain ⟨w⟩ := (inferInstance : Nonempty D)
  have hw : f w ∈ V := by
    refine ⟨trivial, ?_⟩
    change X.presheaf.germ ⊤ w trivial s ∉ (⊥ : PrimeSpectrum (X.presheaf.stalk w)).asIdeal
    simp only [PrimeSpectrum.asIdeal_bot, Ideal.mem_bot]
    intro h
    exact hs (germ_injective_of_isIntegral X (U := ⊤) w trivial (by simpa using h))
  have hzV : z ∈ V := (hz.mem_open_set_iff hV).mpr
    ⟨f w, subset_closure (mem_range_self _), hw⟩
  obtain ⟨h, hh⟩ := hzV
  rw [hzprime] at hh
  apply hsu
  have hu : IsUnit (X.presheaf.germ ⊤ z.base h s) := IsLocalRing.notMem_maximalIdeal.mp hh
  rwa [hb] at hu
