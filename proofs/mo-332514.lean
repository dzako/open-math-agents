import OMAStatements.S_mo_332514

-- Credit: @Oceanswave

/-!
# Top exterior power action and base-change functoriality of `det` (MO 332514)

Given a basis `e : Module.Basis (Fin n) R M`, every `n`-fold alternating map `g` on `M` satisfies
`g = e.det.smulRight (g e)`. Applying this to `exteriorPower.ιMulti R n` and using
`e.det (f ∘ v) = LinearMap.det f * e.det v` proves that `exteriorPower.map n f` acts as scalar
multiplication by `LinearMap.det f`. Base-change functoriality of `GL_n.det` follows directly from
`Matrix.GeneralLinearGroup.map_det`.
-/

namespace OMA.P_mo_332514

lemma alternatingMap_eq_det_smul {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {n : ℕ} (e : Module.Basis (Fin n) R M)
    (g : M [⋀^Fin n]→ₗ[R] N) :
    g = e.det.smulRight (g e) := by
  refine Module.Basis.ext_alternating e fun i hi => ?_
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)
  change g (e ∘ σ) = e.det (e ∘ σ) • g e
  rw [g.map_perm e σ, e.det.map_perm e σ, Module.Basis.det_self]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h]
    simp
  · rw [h, Units.smul_def, Units.smul_def]
    simp

end OMA.P_mo_332514

theorem OMA.solution : type_of% @OMA.S_mo_332514.main := by
  intro R _ n M _ _ e
  refine ⟨?_, ?_⟩
  · intro f
    apply exteriorPower.linearMap_ext
    ext v
    have hι := OMA.P_mo_332514.alternatingMap_eq_det_smul e (exteriorPower.ιMulti R n)
    have hv1 : exteriorPower.ιMulti R n (f ∘ v) = e.det (f ∘ v) • exteriorPower.ιMulti R n e :=
      DFunLike.congr_fun hι (f ∘ v)
    have hv2 : exteriorPower.ιMulti R n v = e.det v • exteriorPower.ιMulti R n e :=
      DFunLike.congr_fun hι v
    simp only [exteriorPower.map_comp_ιMulti, AlternatingMap.compLinearMap_apply,
      LinearMap.compAlternatingMap_apply, LinearMap.smul_apply, LinearMap.id_apply]
    have hEq : exteriorPower.ιMulti R n (f ∘ v) = LinearMap.det f • exteriorPower.ιMulti R n v := by
      rw [hv1, hv2, Module.Basis.det_comp, mul_smul]
    exact congrArg _ hEq
  · intro S _ φ A
    exact Matrix.GeneralLinearGroup.map_det φ A
