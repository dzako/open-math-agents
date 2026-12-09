import OMAStatements.S_mo_260038

open OMA.S_mo_260038 in
lemma maxIdeal_bot : IsLocalRing.maximalIdeal (Localization.AtPrime (⊥ : Ideal ℚ)) = ⊥ := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_bot]

lemma isAdicComplete_bot' {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] :
    IsAdicComplete (⊥ : Ideal R) M := by
  have key : ∀ n : ℕ, 1 ≤ n → ((⊥ : Ideal R) ^ n • ⊤ : Submodule R M) = ⊥ := by
    intro n hn
    rw [Ideal.bot_pow (by omega), Submodule.bot_smul]
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    have := hx 1
    rw [key 1 le_rfl, SModEq.bot] at this
    exact this
  · intro f hf
    refine ⟨f 1, fun n => ?_⟩
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
      exact SModEq.top
    · have := hf h
      rw [key 1 le_rfl, SModEq.bot] at this
      rw [key n h, SModEq.bot]
      exact this.symm

open OMA.S_mo_260038 in
noncomputable def eqv : Localization.AtPrime (⊥ : Ideal ℚ) ≃ₐ[Localization.AtPrime (⊥ : Ideal ℚ)]
    CompletedAtPrime (⊥ : Ideal ℚ) := by
  haveI : IsAdicComplete (IsLocalRing.maximalIdeal (Localization.AtPrime (⊥ : Ideal ℚ)))
      (Localization.AtPrime (⊥ : Ideal ℚ)) := by
    rw [maxIdeal_bot]; exact isAdicComplete_bot'
  exact AdicCompletion.ofAlgEquiv _

open OMA.S_mo_260038 in
instance instDom : IsDomain (CompletedAtPrime (⊥ : Ideal ℚ)) :=
  MulEquiv.isDomain (Localization.AtPrime (⊥ : Ideal ℚ)) (eqv.toRingEquiv.symm.toMulEquiv)

open OMA.S_mo_260038 in
lemma isUnit_of_ne (b : CompletedAtPrime (⊥ : Ideal ℚ)) (hb : b ≠ 0) : IsUnit b := by
  obtain ⟨c, rfl⟩ := eqv.surjective b
  have hc : c ≠ 0 := by rintro rfl; simp at hb
  have : c ∉ IsLocalRing.maximalIdeal (Localization.AtPrime (⊥ : Ideal ℚ)) := by
    rw [maxIdeal_bot]; simpa using hc
  exact (IsLocalRing.notMem_maximalIdeal.mp this).map eqv

open OMA.S_mo_260038 in
lemma subs : Subsingleton (FractionQuotient (⊥ : Ideal ℚ)) := by
  refine ⟨fun x y => ?_⟩
  suffices h : ∀ z : FractionQuotient (⊥ : Ideal ℚ), z = 0 by rw [h x, h y]
  intro z
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [Submodule.Quotient.mk_eq_zero]
  obtain ⟨⟨a, ⟨b, hb⟩⟩, rfl⟩ := IsLocalization.mk'_surjective
    (nonZeroDivisors (CompletedAtPrime (⊥ : Ideal ℚ))) w
  obtain ⟨u, hu⟩ := isUnit_of_ne b (nonZeroDivisors.ne_zero hb)
  refine ⟨a * ↑u⁻¹, ?_⟩
  show algebraMap _ _ (a * ↑u⁻¹) = _
  rw [eq_comm, IsLocalization.mk'_eq_iff_eq_mul, ← map_mul, mul_assoc]
  subst hu
  simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260038.main) := by
  intro h
  obtain ⟨_, i, hi, _⟩ := h ℚ ⊥
  have := subs
  have : i 1 = i 0 := Subsingleton.elim _ _
  exact one_ne_zero (hi this)
