import OMAStatements.S_mo_511454

open Bialgebra Algebra.TensorProduct MonoidAlgebra

namespace DisproofAux

abbrev G := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)

abbrev H := MonoidAlgebra ℂ G

noncomputable def swapStar (f : H) : H :=
  ⟨(f.coeff.mapRange (starRingEnd ℂ) (map_zero _)).equivMapDomain (Equiv.prodComm _ _)⟩

lemma swapStar_apply (f : H) (g : G) : (swapStar f).coeff g = star (f.coeff g.swap) := by
  simp [swapStar, Finsupp.equivMapDomain_apply]

lemma swapStar_single (g : G) (c : ℂ) : swapStar (single g c) = single g.swap (star c) := by
  ext x
  rw [swapStar_apply, coeff_single, coeff_single]
  by_cases h : x.swap = g
  · subst h
    simp
  · have h' : x ≠ g.swap := fun hx => h (by simp [hx])
    simp [h, h']

noncomputable def instStarRingH : StarRing H where
  star := swapStar
  star_involutive f := by
    ext g
    simp [swapStar_apply]
  star_mul f₁ f₂ := by
    have hzero : swapStar (0 : H) = 0 := by
      ext g
      simp [swapStar_apply]
    have hadd : ∀ u v : H, swapStar (u + v) = swapStar u + swapStar v := by
      intro u v
      ext g
      simp [swapStar_apply, coeff_add]
    induction f₁ using MonoidAlgebra.induction_linear with
    | zero => simp [hzero]
    | add a b ha hb => simp [add_mul, mul_add, hadd, ha, hb]
    | single g₁ c₁ =>
      induction f₂ using MonoidAlgebra.induction_linear with
      | zero => simp [hzero]
      | add a b ha hb => simp [mul_add, add_mul, hadd, ha, hb]
      | single g₂ c₂ =>
        rw [single_mul_single, swapStar_single, swapStar_single, swapStar_single, single_mul_single]
        congr 1
        · ext <;> simp [mul_comm]
        · exact star_mul c₁ c₂
  star_add f₁ f₂ := by
    ext g
    simp [swapStar_apply, coeff_add]

lemma instStarModuleH :
    let : StarRing H := instStarRingH
    StarModule ℂ H :=
  let : StarRing H := instStarRingH
  { star_smul := fun c f => by
      ext g
      change (swapStar (c • f)).coeff g = (star c • swapStar f).coeff g
      simp [swapStar_apply, coeff_smul] }

end DisproofAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511454.main) := by
  intro h
  let : StarRing DisproofAux.H := DisproofAux.instStarRingH
  let : StarModule ℂ DisproofAux.H := DisproofAux.instStarModuleH
  have hstar_apply : ∀ f : DisproofAux.H, star f = DisproofAux.swapStar f := fun _ => rfl
  have hKac : OMA.S_mo_511454.IsKacAlgebra DisproofAux.H := by
    refine ⟨?_, ?_⟩
    · exact Module.Finite.equiv
        ((MonoidAlgebra.coeffLinearEquiv ℂ).trans
          (Finsupp.linearEquivFunOnFinite ℂ ℂ DisproofAux.G)).symm
    · intro a
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy =>
        simp only [star_add, map_add] at hx hy ⊢
        rw [hx, hy]
      | single g c =>
        have hstar_single : star (MonoidAlgebra.single g c : DisproofAux.H) =
            MonoidAlgebra.single g.swap (star c) := by
          rw [hstar_apply, DisproofAux.swapStar_single]
        have h1 : star (MonoidAlgebra.single g (1 : ℂ) : DisproofAux.H) =
            MonoidAlgebra.single g.swap 1 := by
          rw [hstar_apply, DisproofAux.swapStar_single, star_one]
        rw [hstar_single]
        simp [Bialgebra.comulAlgHom_apply]
        change _ = star (MonoidAlgebra.single g 1 ⊗ₜ[ℂ] MonoidAlgebra.single g c)
        rw [TensorProduct.star_tmul, h1, hstar_single]
        rfl
  let φ : MonoidAlgebra ℂ (Multiplicative (ZMod 2)) →ₐ[ℂ] DisproofAux.H :=
    MonoidAlgebra.mapDomainAlgHom ℂ ℂ
      (MonoidHom.inl (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))
  let K : Subalgebra ℂ DisproofAux.H := φ.range
  have hCoideal : OMA.S_mo_511454.IsLeftCoidealSubalgebra K := by
    rintro k ⟨x, rfl⟩
    change Bialgebra.comulAlgHom ℂ DisproofAux.H (φ x) ∈
      Set.range (Algebra.TensorProduct.map (AlgHom.id ℂ DisproofAux.H) K.val)
    induction x using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy =>
      rcases hx with ⟨z₁, hz₁⟩
      rcases hy with ⟨z₂, hz₂⟩
      exact ⟨z₁ + z₂, by rw [map_add, hz₁, hz₂, map_add, map_add]⟩
    | single a c =>
      have hφ : φ (MonoidAlgebra.single a c) = MonoidAlgebra.single (a, 1) c := by
        simp [φ]
      rw [hφ]
      have hc : (MonoidAlgebra.single (a, (1 : Multiplicative (ZMod 2))) c : DisproofAux.H) =
          c • MonoidAlgebra.single (a, 1) 1 := by
        simp [MonoidAlgebra.smul_single]
      rw [hc, map_smul]
      refine ⟨c • (MonoidAlgebra.single (a, 1) 1 ⊗ₜ[ℂ]
        ⟨MonoidAlgebra.single (a, 1) 1, MonoidAlgebra.single a 1, by simp [φ]⟩), ?_⟩
      simp [Bialgebra.comulAlgHom_apply]
  let k : DisproofAux.H :=
    MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2), (1 : Multiplicative (ZMod 2))) 1
  have hk : k ∈ K := ⟨MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) 1, by simp [φ, k]⟩
  have hsk : star k ∈ K := h DisproofAux.H hKac K hCoideal k hk
  rcases hsk with ⟨y, hy⟩
  have hstar_k : star k =
      MonoidAlgebra.single ((1 : Multiplicative (ZMod 2)), Multiplicative.ofAdd (1 : ZMod 2)) 1 := by
    rw [hstar_apply, DisproofAux.swapStar_single, star_one]
    rfl
  have heval := congr_arg
    (fun f : DisproofAux.H =>
      f.coeff ((1 : Multiplicative (ZMod 2)), Multiplicative.ofAdd (1 : ZMod 2)))
    (hy.trans hstar_k)
  have hnotmem : ((1 : Multiplicative (ZMod 2)), Multiplicative.ofAdd (1 : ZMod 2)) ∉
      Set.range (MonoidHom.inl (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) := by
    rintro ⟨a, ha⟩
    have hb : (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd (1 : ZMod 2) :=
      congr_arg Prod.snd ha
    have h01 : (0 : ZMod 2) = 1 := Multiplicative.ofAdd.injective hb
    exact zero_ne_one h01
  have hzero : (φ.toRingHom y).coeff
      ((1 : Multiplicative (ZMod 2)), Multiplicative.ofAdd (1 : ZMod 2)) = 0 := by
    change (Finsupp.mapDomain (MonoidHom.inl (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))
      y.coeff) ((1 : Multiplicative (ZMod 2)), Multiplicative.ofAdd (1 : ZMod 2)) = 0
    exact Finsupp.mapDomain_of_notMem_range _ _ hnotmem
  rw [hzero] at heval
  simp [MonoidAlgebra.coeff_single] at heval
