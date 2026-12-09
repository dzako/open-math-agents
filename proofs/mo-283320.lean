import OMAStatements.S_mo_283320
import Mathlib

open Cardinal

lemma e9_exists_aut : ∃ σ : ℂ ≃+* ℂ, ∃ r : ℝ, σ (r : ℂ) ≠ (r : ℂ) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℂ
  have hcard : #s = #ℂ :=
    (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
      (Cardinal.mk_le_aleph0) (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)).symm
  have hinf : s.Infinite := by
    intro hfin
    have : #s < ℵ₀ := Cardinal.lt_aleph0_iff_set_finite.mpr hfin
    rw [hcard, Cardinal.mk_complex] at this
    exact absurd this (not_lt.mpr Cardinal.aleph0_le_continuum)
  obtain ⟨t1, ht1⟩ := hinf.nonempty
  obtain ⟨t2, ht2, hne⟩ := (hinf.diff (Set.toFinite {t1, (starRingEnd ℂ) t1})).nonempty
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
  let v : s → ℂ := Subtype.val
  haveI := IsAlgClosed.isAlgClosure_of_transcendence_basis v hs
  let i1 : s := ⟨t1, ht1⟩
  let i2 : s := ⟨t2, ht2⟩
  let sw : s ≃ s := Equiv.swap i1 i2
  let τ : Algebra.adjoin ℚ (Set.range v) ≃+* Algebra.adjoin ℚ (Set.range v) :=
    hs.1.aevalEquiv.symm.toRingEquiv.trans
      ((AlgEquiv.ofAlgHom (MvPolynomial.rename sw) (MvPolynomial.rename sw.symm)
        (by ext; simp) (by ext; simp)).toRingEquiv.trans hs.1.aevalEquiv.toRingEquiv)
  let σ : ℂ ≃+* ℂ := IsAlgClosure.equivOfEquiv ℂ ℂ τ
  have hX : ∀ i : s, hs.1.aevalEquiv (MvPolynomial.X i) =
      ⟨(i : ℂ), Algebra.subset_adjoin ⟨i, rfl⟩⟩ := by
    intro i
    apply Subtype.ext
    simp [v]
  have key : σ t1 = t2 := by
    have h1 : (t1 : ℂ) = algebraMap (Algebra.adjoin ℚ (Set.range v)) ℂ
        ⟨t1, Algebra.subset_adjoin ⟨i1, rfl⟩⟩ := rfl
    rw [h1, IsAlgClosure.equivOfEquiv_algebraMap]
    have h2 : hs.1.aevalEquiv.symm ⟨t1, Algebra.subset_adjoin ⟨i1, rfl⟩⟩ = MvPolynomial.X i1 := by
      rw [AlgEquiv.symm_apply_eq, hX]
    have h3 : τ ⟨t1, Algebra.subset_adjoin ⟨i1, rfl⟩⟩ =
        hs.1.aevalEquiv (MvPolynomial.rename sw (MvPolynomial.X i1)) := by
      simp only [τ, RingEquiv.trans_apply, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv, h2,
        AlgEquiv.ofAlgHom_apply]
    rw [h3, MvPolynomial.rename_X, hX]
    simp [sw, i1, i2]
  refine ⟨σ, ?_⟩
  by_contra hall
  push Not at hall
  have hI : σ Complex.I = Complex.I ∨ σ Complex.I = -Complex.I := by
    have hsq : σ Complex.I * σ Complex.I = -1 := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    have : (σ Complex.I - Complex.I) * (σ Complex.I + Complex.I) = 0 := by
      ring_nf; rw [Complex.I_sq]; linear_combination hsq
    rcases mul_eq_zero.mp this with h | h
    · left; linear_combination h
    · right; linear_combination h
  have hz : ∀ z : ℂ, σ z = (z.re : ℂ) + (z.im : ℂ) * σ Complex.I := by
    intro z
    conv_lhs => rw [← Complex.re_add_im z]
    rw [map_add, map_mul, hall, hall]
  rcases hI with h | h
  · apply hne.1
    rw [← key, hz, h, Complex.re_add_im]
  · apply hne.2
    rw [← key, hz, h]
    apply Complex.ext <;> simp

lemma e9_rot_mem (t : ℝ) (ht : |t| ≤ 1) :
    (!![(t : ℂ), -((Real.sqrt (1 - t ^ 2) : ℝ) : ℂ); ((Real.sqrt (1 - t ^ 2) : ℝ) : ℂ), (t : ℂ)] :
      Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have h1 : 0 ≤ 1 - t ^ 2 := by
    have : t ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg t]
    linarith
  have hy : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1
  have hc : ((t : ℂ)) * t + ((Real.sqrt (1 - t ^ 2) : ℝ) : ℂ) * ((Real.sqrt (1 - t ^ 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    rw [show t * t + Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - t ^ 2) = 1 by nlinarith [hy]]
    simp
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.conj_ofReal] <;>
      first | ring1 | linear_combination hc | linear_combination -hc
  · simp [Matrix.det_fin_two]
    linear_combination hc

lemma e9_trace_map (σ : ℂ ≃+* ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (A.map σ).trace = σ A.trace := by
  simp [Matrix.trace_fin_two]

theorem e9_main : ∃ ρ : Matrix.specialUnitaryGroup (Fin 2) ℂ →* Matrix.SpecialLinearGroup (Fin 2) ℂ,
    Function.Injective ρ ∧
    ¬ ∃ P : GL (Fin 2) ℂ, ∀ g : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ((ρ g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        (P : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ) *
          ((P⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨σ, r, hr⟩ := e9_exists_aut
  have hdet : ∀ g : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ((g : Matrix (Fin 2) (Fin 2) ℂ).map σ).det = 1 := by
    intro g
    have h := ((Matrix.mem_specialUnitaryGroup_iff).mp g.2).2
    have := RingHom.map_det (σ : ℂ →+* ℂ) (g : Matrix (Fin 2) (Fin 2) ℂ)
    rw [h, map_one] at this
    exact this.symm
  let ρ : Matrix.specialUnitaryGroup (Fin 2) ℂ →* Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    { toFun := fun g => ⟨(g : Matrix (Fin 2) (Fin 2) ℂ).map σ, hdet g⟩
      map_one' := by
        apply Subtype.ext
        simp
      map_mul' := by
        intro g h
        apply Subtype.ext
        simp [Matrix.map_mul]
        rfl }
  refine ⟨ρ, ?_, ?_⟩
  · intro g h hgh
    have : (g : Matrix (Fin 2) (Fin 2) ℂ).map σ = (h : Matrix (Fin 2) (Fin 2) ℂ).map σ :=
      congrArg Subtype.val hgh
    exact Subtype.ext (Matrix.map_injective σ.injective this)
  · rintro ⟨P, hP⟩
    have hfix : ∀ t : ℝ, |t| ≤ 1 → σ (t : ℂ) = t := by
      intro t ht
      let g : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨_, e9_rot_mem t ht⟩
      have h := congrArg Matrix.trace (hP g)
      have hl : Matrix.trace ((ρ g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) = σ (2 * t) := by
        change ((g : Matrix (Fin 2) (Fin 2) ℂ).map σ).trace = _
        rw [e9_trace_map]
        congr 1
        simp [g, Matrix.trace_fin_two]; ring
      have hrr : Matrix.trace ((P : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ) *
          ((P⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) = 2 * t := by
        rw [Matrix.trace_mul_cycle]
        rw [show ((P⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * (P : Matrix (Fin 2) (Fin 2) ℂ) = 1
          from by rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]]
        rw [Matrix.one_mul]
        simp [g, Matrix.trace_fin_two]; ring
      rw [hl, hrr, map_mul, map_ofNat] at h
      have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
      exact mul_left_cancel₀ h2 h
    apply hr
    obtain ⟨n, hn⟩ := exists_nat_gt |r|
    have hnpos : (0 : ℝ) < n := lt_of_le_of_lt (abs_nonneg r) hn
    have hrt : |r / n| ≤ 1 := by
      rw [abs_div, abs_of_pos hnpos, div_le_one hnpos]; exact hn.le
    have e : (r : ℂ) = (n : ℂ) * ((r / n : ℝ) : ℂ) := by
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hnpos.ne'
      push_cast; field_simp
    rw [e, map_mul, map_natCast, hfix _ hrt]

theorem OMA.solution : type_of% @OMA.S_mo_283320.main :=
  e9_main
