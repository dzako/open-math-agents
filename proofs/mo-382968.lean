import OMAStatements.S_mo_382968

open CategoryTheory Pointwise RingTheory.Sequence

namespace OMA.MO382968Aux

abbrev Rg (p : ℕ) [Fact p.Prime] := MvPowerSeries (Fin 2) ℤ_[p]

variable {p : ℕ} [Fact p.Prime]

def ofFun (c : (Fin 2 →₀ ℕ) → ℤ_[p]) : Rg p := c

lemma coeff_ofFun (c : (Fin 2 →₀ ℕ) → ℤ_[p]) (m : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff m (ofFun c) = c m := rfl

instance instDomRg : IsDomain (Rg p) := NoZeroDivisors.to_isDomain _

lemma natCast_eq_C : ((p : ℕ) : Rg p) = MvPowerSeries.C (p : ℤ_[p]) := (map_natCast _ p).symm

lemma padic_p_ne_zero : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero

lemma p_dvd_iff (f : Rg p) :
    (p : Rg p) ∣ f ↔ ∀ m, (p : ℤ_[p]) ∣ MvPowerSeries.coeff m f := by
  constructor
  · rintro ⟨g, rfl⟩ m
    rw [natCast_eq_C, MvPowerSeries.coeff_C_mul]
    exact dvd_mul_right _ _
  · intro h
    choose c hc using h
    refine ⟨ofFun c, ?_⟩
    ext m
    rw [natCast_eq_C, MvPowerSeries.coeff_C_mul, coeff_ofFun]
    exact hc m

lemma map_eq_zero_iff (f : Rg p) :
    MvPowerSeries.map (PadicInt.toZMod (p := p)) f = 0 ↔ (p : Rg p) ∣ f := by
  rw [p_dvd_iff]
  constructor
  · intro h m
    have h1 := congrArg (MvPowerSeries.coeff m) h
    rw [MvPowerSeries.coeff_map, map_zero] at h1
    have hm : MvPowerSeries.coeff m f ∈ RingHom.ker (PadicInt.toZMod (p := p)) := h1
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hm
    exact hm
  · intro h
    ext m
    rw [MvPowerSeries.coeff_map, map_zero]
    have hm : MvPowerSeries.coeff m f ∈ Ideal.span {(p : ℤ_[p])} :=
      Ideal.mem_span_singleton.2 (h m)
    rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod] at hm
    exact hm

lemma p_dvd_mul {a f : Rg p} (h : (p : Rg p) ∣ a * f) : (p : Rg p) ∣ a ∨ (p : Rg p) ∣ f := by
  rw [← map_eq_zero_iff, ← map_eq_zero_iff]
  rw [← map_eq_zero_iff, map_mul] at h
  exact mul_eq_zero.1 h

lemma p_mem_max : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
  rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self _

lemma p_not_unit : ¬ IsUnit (p : Rg p) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, map_natCast]
  exact (IsLocalRing.mem_maximalIdeal _).1 p_mem_max

lemma p_ne_zero : (p : Rg p) ≠ 0 := by
  intro h
  have := congrArg MvPowerSeries.constantCoeff h
  rw [map_natCast, map_zero] at this
  exact padic_p_ne_zero this

lemma X_ne_zero (i : Fin 2) : (MvPowerSeries.X i : Rg p) ≠ 0 := by
  intro h
  have := congrArg (MvPowerSeries.coeff (Finsupp.single i 1)) h
  simp at this

lemma mem_max_of_cc {x : Rg p}
    (h : MvPowerSeries.constantCoeff x ∈ IsLocalRing.maximalIdeal ℤ_[p]) :
    x ∈ IsLocalRing.maximalIdeal (Rg p) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
  exact (IsLocalRing.mem_maximalIdeal _).1 h

lemma X_mem_max (i : Fin 2) : (MvPowerSeries.X i : Rg p) ∈ IsLocalRing.maximalIdeal (Rg p) :=
  mem_max_of_cc (by rw [MvPowerSeries.constantCoeff_X]; exact Ideal.zero_mem _)

lemma p_mem_maxR : (p : Rg p) ∈ IsLocalRing.maximalIdeal (Rg p) :=
  mem_max_of_cc (by rw [map_natCast]; exact p_mem_max)

lemma reg_domain {x : Rg p} (hx : x ≠ 0) : IsSMulRegular (Rg p) x :=
  fun a b h => mul_left_cancel₀ hx h

lemma mem_smul_top_iff (r x : Rg p) :
    x ∈ r • (⊤ : Submodule (Rg p) (Rg p)) ↔ r ∣ x := by
  rw [Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨b, -, rfl⟩; exact ⟨b, rfl⟩
  · rintro ⟨b, rfl⟩; exact ⟨b, trivial, rfl⟩

lemma X_dvd_X1_mul {f : Rg p} (h : MvPowerSeries.X 0 ∣ MvPowerSeries.X 1 * f) :
    MvPowerSeries.X 0 ∣ f := by
  rw [MvPowerSeries.X_dvd_iff] at h ⊢
  intro m hm
  have := h (Finsupp.single 1 1 + m) (by simp [hm])
  rw [MvPowerSeries.X, MvPowerSeries.coeff_add_monomial_mul, one_mul] at this
  exact this

lemma reg2 : IsSMulRegular (QuotSMulTop (MvPowerSeries.X 0 : Rg p) (Rg p)) (MvPowerSeries.X 1 : Rg p) := by
  refine (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).2 ?_
  intro f hf
  rw [mem_smul_top_iff] at hf ⊢
  exact X_dvd_X1_mul hf

lemma reg3 : IsSMulRegular (QuotSMulTop (MvPowerSeries.X 1 : Rg p)
    (QuotSMulTop (MvPowerSeries.X 0 : Rg p) (Rg p))) (p : Rg p) := by
  refine (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).2 ?_
  intro y hy
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [Submodule.mem_smul_pointwise_iff_exists] at hy ⊢
  obtain ⟨z, -, hz⟩ := hy
  obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
    mem_smul_top_iff, MvPowerSeries.X_dvd_iff] at hz
  refine ⟨Submodule.Quotient.mk
    (ofFun (fun n => MvPowerSeries.coeff (n + Finsupp.single 1 1) g)), trivial, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, mem_smul_top_iff,
    MvPowerSeries.X_dvd_iff]
  intro m hm0
  rw [map_sub, smul_eq_mul]
  by_cases hm1 : m 1 = 0
  · have h1 := hz m hm0
    rw [map_sub, smul_eq_mul, smul_eq_mul] at h1
    have hX : MvPowerSeries.coeff m (MvPowerSeries.X 1 * h) = 0 :=
      (MvPowerSeries.X_dvd_iff.1 (dvd_mul_right _ _)) m hm1
    have hX' : MvPowerSeries.coeff m (MvPowerSeries.X 1 *
        (ofFun (fun n => MvPowerSeries.coeff (n + Finsupp.single 1 1) g))) = 0 :=
      (MvPowerSeries.X_dvd_iff.1 (dvd_mul_right _ _)) m hm1
    rw [hX, zero_sub, neg_eq_zero, natCast_eq_C, MvPowerSeries.coeff_C_mul] at h1
    rw [hX', zero_sub, neg_eq_zero]
    exact (mul_eq_zero.1 h1).resolve_left padic_p_ne_zero
  · have hle : Finsupp.single (1 : Fin 2) 1 ≤ m := by
      rw [Finsupp.single_le_iff]; omega
    obtain ⟨k, rfl⟩ : ∃ k, m = Finsupp.single 1 1 + k :=
      ⟨m - Finsupp.single 1 1, (add_tsub_cancel_of_le hle).symm⟩
    rw [MvPowerSeries.X, MvPowerSeries.coeff_add_monomial_mul, one_mul, coeff_ofFun]
    exact sub_eq_zero.2 (congrArg (fun n => MvPowerSeries.coeff n g) (add_comm k _))

noncomputable abbrev J (p : ℕ) [Fact p.Prime] : Submodule (Rg p) (Rg p) :=
  Ideal.ofList [MvPowerSeries.X 0, MvPowerSeries.X 1, (p : Rg p)] • ⊤

lemma le_J : (p : Rg p) • (⊤ : Submodule (Rg p) (Rg p)) ≤ J p := by
  rw [← Submodule.ideal_span_singleton_smul]
  apply Submodule.smul_mono_left
  rw [Ideal.span_le]
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  exact Ideal.subset_span (by simp)

lemma regseq : IsWeaklyRegular (Rg p) [MvPowerSeries.X 0, MvPowerSeries.X 1, (p : Rg p)] := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
  exact ⟨reg_domain (X_ne_zero 0), reg2, reg3⟩

lemma memseq : ∀ r ∈ [MvPowerSeries.X 0, MvPowerSeries.X 1, (p : Rg p)],
    r ∈ IsLocalRing.maximalIdeal (Rg p) := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  exacts [X_mem_max 0, X_mem_max 1, p_mem_maxR]

theorem key : ∃ (A : ModuleCat.{0} (Rg p)), Module.Finite (Rg p) A ∧ Module.IsTorsion (Rg p) A ∧
    ¬ (∃ (w : A) (a b : Rg p), w ≠ 0 ∧ IsRelPrime a b ∧ a • w = 0 ∧ b • w = 0) ∧
    1 < projectiveDimension A := by
  let π := Submodule.factor (le_J (p := p))
  have hπ : Function.Surjective π := Submodule.factor_surjective _
  have hS := LinearMap.shortExact_shortComplexKer hπ
  refine ⟨ModuleCat.of (Rg p) (LinearMap.ker π), inferInstance, ?_, ?_, ?_⟩
  · intro w
    refine ⟨⟨(p : Rg p), mem_nonZeroDivisors_of_ne_zero p_ne_zero⟩, ?_⟩
    obtain ⟨w, hw⟩ := w
    apply Subtype.ext
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    show (p : Rg p) • (Submodule.Quotient.mk f :
      Rg p ⧸ ((p : Rg p) • (⊤ : Submodule (Rg p) (Rg p)))) = 0
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_pointwise_smul _ _ _ trivial
  · rintro ⟨w, a, b, hw0, hab, ha, hb⟩
    obtain ⟨w, hw⟩ := w
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    have hf : ¬ (p : Rg p) ∣ f := by
      intro hdiv
      apply hw0
      apply Subtype.ext
      show (Submodule.Quotient.mk f : Rg p ⧸ ((p : Rg p) • (⊤ : Submodule (Rg p) (Rg p)))) = 0
      rw [Submodule.Quotient.mk_eq_zero, mem_smul_top_iff]
      exact hdiv
    have hkey : ∀ c : Rg p, c • (⟨Submodule.Quotient.mk f, hw⟩ : LinearMap.ker π) = 0 →
        (p : Rg p) ∣ c := by
      intro c hc
      have hc' : c • (Submodule.Quotient.mk f :
          Rg p ⧸ ((p : Rg p) • (⊤ : Submodule (Rg p) (Rg p)))) = 0 := congrArg Subtype.val hc
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_smul_top_iff,
        smul_eq_mul] at hc'
      exact (p_dvd_mul hc').resolve_right hf
    exact p_not_unit (hab (hkey a ha) (hkey b hb))
  · have : Projective (ModuleCat.of (Rg p) (Rg p)) :=
      (IsProjective.iff_projective _).1 inferInstance
    have hR : projectiveDimension (ModuleCat.of (Rg p) (Rg p)) = 0 :=
      ModuleCat.projectiveDimension_eq_zero_of_projective _
    have h2 := ModuleCat.projectiveDimension_quotSMulTop_eq_succ_of_isSMulRegular
      (ModuleCat.of (Rg p) (Rg p)) (p : Rg p) (reg_domain p_ne_zero) p_mem_maxR
    rw [hR, zero_add] at h2
    have h3 := ModuleCat.projectiveDimension_quotient_eq_add_length_of_isWeaklyRegular
      (ModuleCat.of (Rg p) (Rg p)) _ regseq memseq
    rw [hR, zero_add] at h3
    have hX2 : HasProjectiveDimensionLT (LinearMap.shortComplexKer π).X₂ (2 + 1) := by
      rw [← projectiveDimension_lt_iff]
      refine lt_of_eq_of_lt h2 ?_
      norm_num
    have hnot : ¬ HasProjectiveDimensionLT (LinearMap.shortComplexKer π).X₁ 2 := by
      intro h1
      have h4 := hS.hasProjectiveDimensionLT_X₃ 2 h1 hX2
      rw [← projectiveDimension_lt_iff] at h4
      have h3' : projectiveDimension (LinearMap.shortComplexKer π).X₃ = (3 : ℕ) := h3
      rw [h3'] at h4
      exact absurd h4 (by norm_num)
    have h5 := (projectiveDimension_ge_iff _ 2).2 hnot
    exact lt_of_lt_of_le (by norm_num) h5

end OMA.MO382968Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_382968.main) := by
  intro h
  obtain ⟨A, hfin, htor, hno, hpd⟩ := OMA.MO382968Aux.key (p := 2)
  exact hno ((h 2 2 (by norm_num) A hfin htor).2 hpd)
