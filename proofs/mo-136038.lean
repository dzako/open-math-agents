import OMAStatements.S_mo_136038
import Mathlib

open AlgebraicGeometry CategoryTheory Polynomial

namespace OMA.P136038

abbrev K := RatFunc (ZMod 2)

noncomputable abbrev pol : K[X] := X ^ 2 - C (RatFunc.X)

theorem not_sq (r : K) : r ^ 2 ≠ RatFunc.X := by
  intro h
  have h0 : r ≠ 0 := by
    rintro rfl
    exact RatFunc.X_ne_zero (by simpa using h.symm)
  have := congrArg RatFunc.intDegree h
  rw [pow_two, RatFunc.intDegree_mul h0 h0, RatFunc.intDegree_X] at this
  omega

theorem pol_natDegree : pol.natDegree = 2 := by
  unfold pol
  rw [natDegree_sub_C, natDegree_X_pow]

theorem irr : Irreducible pol := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [pol_natDegree]; decide
  · intro r hr
    simp only [IsRoot, pol, eval_sub, eval_pow, eval_X, eval_C] at hr
    exact not_sq r (sub_eq_zero.mp hr)

instance : Fact (Irreducible pol) := ⟨irr⟩

theorem pol_ne : pol ≠ 0 := irr.ne_zero

abbrev L := AdjoinRoot pol

noncomputable def pb : PowerBasis K L := AdjoinRoot.powerBasis pol_ne

instance : Module.Finite K L := pb.finite
instance : Module.Free K L := Module.Free.of_basis pb.basis

theorem finrank_L : Module.finrank K L = 2 := by
  rw [pb.finrank, pb, AdjoinRoot.powerBasis_dim, pol_natDegree]

theorem two_K : (2 : K) = 0 := by
  have : (2 : K) = algebraMap (ZMod 2) K 2 := (map_ofNat (algebraMap (ZMod 2) K) 2).symm
  rw [this, show (2 : ZMod 2) = 0 from rfl, map_zero]

theorem two_L : (2 : L) = 0 := by
  rw [← map_ofNat (algebraMap K L) 2, two_K, map_zero]

theorem root_sq : (AdjoinRoot.root pol) ^ 2 = algebraMap K L RatFunc.X := by
  have h := AdjoinRoot.eval₂_root pol
  simp only [pol, eval₂_sub, eval₂_X_pow, eval₂_C] at h
  rw [AdjoinRoot.algebraMap_eq]
  exact sub_eq_zero.mp h

theorem algHom_eq_id (ψ : L →ₐ[K] L) : ψ = AlgHom.id K L := by
  apply AdjoinRoot.algHom_ext
  set a := ψ (AdjoinRoot.root pol)
  set b := AdjoinRoot.root pol
  have h : a ^ 2 = b ^ 2 := by
    simp only [a, b]
    rw [← map_pow, root_sq, AlgHom.commutes]
  have h2 := two_L
  have : (a - b) ^ 2 = 0 := by linear_combination h + (b ^ 2 - a * b) * h2
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  simpa [sub_eq_zero] using this

end OMA.P136038

open OMA.P136038 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_136038.main) := by
  intro H
  let f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K L))
  have : IsFinite f := by
    rw [IsFinite.SpecMap_iff]; exact RingHom.finite_algebraMap.mpr inferInstance
  have : Flat f := by
    rw [Flat.SpecMap_iff]; exact RingHom.flat_algebraMap_iff.mpr inferInstance
  obtain ⟨σ, hσf, -, hne⟩ := H (Spec (CommRingCat.of L)) (Spec (CommRingCat.of K)) f (fun y => by
      have := Scheme.Hom.finrank_SpecMap_algebraMap K L y
      rw [Module.rankAtStalk_eq_finrank_of_free, finrank_L] at this
      exact this)
  apply hne
  obtain ⟨φ, rfl⟩ := Spec.map_surjective σ
  have hφ : CommRingCat.ofHom (algebraMap K L) ≫ φ = CommRingCat.ofHom (algebraMap K L) := by
    apply Spec.map_injective
    rw [Spec.map_comp]
    exact hσf
  let ψ : L →ₐ[K] L :=
    { φ.hom with
      commutes' := fun r => by
        have := congrArg (fun g => g.hom r) hφ
        simpa using this }
  have hψ := algHom_eq_id ψ
  have : φ = 𝟙 _ := by
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    have := DFunLike.congr_fun hψ x
    simpa [ψ] using this
  rw [this, Spec.map_id, Category.comp_id]
