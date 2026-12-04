import FormalConjectures.Wikipedia.InverseGalois

/-! Direct cyclotomic realization of any finite cyclic group `G` via Dirichlet's theorem
(`p ≡ 1 [MOD |G|]`) and the fixed field of the `|G|`-th power subgroup of `Gal(ℚ(ζ_p)/ℚ)`. -/

open IsCyclotomicExtension IntermediateField

theorem OMA.solution : type_of% @InverseGalois.inverse_galois_problem.variants.cyclic := by
  intro G _ _ _
  obtain ⟨p, hp, -, hmod⟩ := Nat.exists_prime_gt_modEq_one 0 (Nat.card_pos (α := G)).ne'
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero ((p : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  let K := CyclotomicField p ℚ
  have : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  have e := autEquivPow K (Polynomial.cyclotomic.irreducible_rat hp.pos)
  have := isGalois {p} ℚ K
  have := finiteDimensional {p} ℚ K
  have : IsCyclic (K ≃ₐ[ℚ] K) := isCyclic_of_surjective e.symm e.symm.surjective
  let _ := IsCyclic.commGroup (α := K ≃ₐ[ℚ] K)
  let H : Subgroup (K ≃ₐ[ℚ] K) := (powMonoidHom (Nat.card G)).range
  have : IsCyclic ((K ≃ₐ[ℚ] K) ⧸ H) :=
    isCyclic_of_surjective (QuotientGroup.mk' H) (QuotientGroup.mk'_surjective H)
  refine ⟨⟨⟨fixedField H, inferInstance, (fixedField H).algebra', inferInstance,
    (mulEquivOfCyclicCardEq ?_).trans (IsGalois.normalAutEquivQuotient H)⟩⟩⟩
  rw [← Subgroup.index_eq_card, IsCyclic.index_powMonoidHom_range, Nat.gcd_eq_right]
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card (α := (ZMod p)ˣ),
    ZMod.card_units_eq_totient, Nat.totient_prime hp]
  exact (Nat.modEq_iff_dvd' hp.one_le).mp hmod.symm
