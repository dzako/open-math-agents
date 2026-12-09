import OMAStatements.S_mo_506633
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #187310 by xor2k.

open CategoryTheory ModuleCat Matrix Module

namespace OMA.P506633

open OMA.S_mo_506633

variable {A : Type} [Ring A]

lemma key {P S T : ModuleCat.{0} A} (π : P ⟶ S) (hπ : IsEssentialEpi π) (hS : Simple S)
    (hT : Simple T) (f : P ⟶ T) (hf : f ≠ 0) :
    LinearMap.ker f.hom = LinearMap.ker π.hom := by
  haveI : IsSimpleModule A S := (simple_iff_isSimpleModule' S).1 hS
  haveI : IsSimpleModule A T := (simple_iff_isSimpleModule' T).1 hT
  have hsurj : Function.Surjective π.hom := (ModuleCat.epi_iff_surjective π).1 hπ.1
  have hf0 : LinearMap.ker f.hom ≠ ⊤ := by
    intro h
    apply hf
    ext x
    have := LinearMap.ker_eq_top.1 h
    simp [this]
  have hmap : Submodule.map π.hom (LinearMap.ker f.hom) = ⊥ := by
    rcases eq_bot_or_eq_top (Submodule.map π.hom (LinearMap.ker f.hom)) with h | h
    · exact h
    · exfalso
      apply hf0
      let g : ModuleCat.of A (LinearMap.ker f.hom) ⟶ P := ModuleCat.ofHom (LinearMap.ker f.hom).subtype
      have h1 : Epi (g ≫ π) := by
        rw [ModuleCat.epi_iff_surjective]
        intro s
        have : s ∈ Submodule.map π.hom (LinearMap.ker f.hom) := by rw [h]; trivial
        obtain ⟨x, hx, rfl⟩ := this
        exact ⟨⟨x, hx⟩, rfl⟩
      have h2 : Epi g := hπ.2 g h1
      rw [ModuleCat.epi_iff_surjective] at h2
      rw [eq_top_iff]
      intro x _
      obtain ⟨y, hy⟩ := h2 x
      rw [← hy]
      exact y.2
  have hle : LinearMap.ker f.hom ≤ LinearMap.ker π.hom := by
    intro x hx
    have := Submodule.mem_map_of_mem (f := π.hom) hx
    rw [hmap] at this
    simpa using this
  have hfsurj : Function.Surjective f.hom := by
    rcases eq_bot_or_eq_top (LinearMap.range f.hom) with h | h
    · exfalso; apply hf; ext x
      have : f.hom x ∈ LinearMap.range f.hom := ⟨x, rfl⟩
      rw [h] at this
      simpa using this
    · exact LinearMap.range_eq_top.1 h
  have hco := LinearMap.isCoatom_ker_of_surjective hfsurj
  have hne : LinearMap.ker π.hom ≠ ⊤ := by
    intro h
    have h0 := LinearMap.ker_eq_top.1 h
    have hss : Subsingleton S := ⟨fun a b => by
      obtain ⟨x, rfl⟩ := hsurj a
      obtain ⟨y, rfl⟩ := hsurj b
      simp [h0]⟩
    haveI : Nontrivial S := IsSimpleModule.nontrivial A S
    exact not_subsingleton S hss
  rcases (hco.le_iff).1 hle with h | h
  · exact absurd h hne
  · exact h.symm

lemma factor {P S T : ModuleCat.{0} A} (π : P ⟶ S) (hsurj : Function.Surjective π.hom) (f : P ⟶ T)
    (h : LinearMap.ker π.hom ≤ LinearMap.ker f.hom) : ∃ g : S ⟶ T, π ≫ g = f := by
  refine ⟨ModuleCat.ofHom ((LinearMap.ker π.hom).liftQ f.hom h ∘ₗ
    (π.hom.quotKerEquivOfSurjective hsurj).symm.toLinearMap), ?_⟩
  ext x
  have : (π.hom.quotKerEquivOfSurjective hsurj).symm (π.hom x) = Submodule.Quotient.mk x := by
    rw [LinearEquiv.symm_apply_eq]
    exact (LinearMap.quotKerEquivOfSurjective_apply_mk π.hom hsurj x).symm
  simp [this]

lemma iso_of_ker {P S T : ModuleCat.{0} A} (π : P ⟶ S) (f : P ⟶ T)
    (hπ : Function.Surjective π.hom) (hf : Function.Surjective f.hom)
    (h : LinearMap.ker f.hom = LinearMap.ker π.hom) : Nonempty (S ≅ T) := by
  let e1 := π.hom.quotKerEquivOfSurjective hπ
  let e2 := f.hom.quotKerEquivOfSurjective hf
  let e3 := Submodule.quotEquivOfEq _ _ h.symm
  exact ⟨(e1.symm.trans (e3.trans e2)).toModuleIso⟩


lemma finite_simple (K : Type) [Field K] [Algebra K A] [Module.Finite K A] (S : ModuleCat.{0} A)
    (hS : Simple S) : Module.Finite K S := by
  haveI : IsSimpleModule A S := (simple_iff_isSimpleModule' S).1 hS
  haveI : Nontrivial S := IsSimpleModule.nontrivial A S
  obtain ⟨m, hm⟩ := exists_ne (0 : S)
  have hspan : Submodule.span A {m} = ⊤ := by
    rcases eq_bot_or_eq_top (Submodule.span A {m}) with h | h
    · exfalso; apply hm
      have : m ∈ Submodule.span A {m} := Submodule.mem_span_singleton_self m
      rw [h] at this
      simpa using this
    · exact h
  let φ : A →ₗ[K] S := (LinearMap.toSpanSingleton A S m).restrictScalars K
  have hφ : Function.Surjective φ := by
    intro s
    have : s ∈ Submodule.span A {m} := by rw [hspan]; trivial
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 this
    exact ⟨a, rfl⟩
  exact Module.Finite.of_surjective φ hφ


lemma surj_of_ne {P T : ModuleCat.{0} A} (hT : Simple T) (f : P ⟶ T) (hf : f ≠ 0) :
    Function.Surjective f.hom := by
  haveI : IsSimpleModule A T := (simple_iff_isSimpleModule' T).1 hT
  rcases eq_bot_or_eq_top (LinearMap.range f.hom) with h | h
  · exfalso; apply hf; ext x
    have : f.hom x ∈ LinearMap.range f.hom := ⟨x, rfl⟩
    rw [h] at this
    simpa using this
  · exact LinearMap.range_eq_top.1 h

lemma off {P S T : ModuleCat.{0} A} (π : P ⟶ S) (hπ : IsEssentialEpi π) (hS : Simple S)
    (hT : Simple T) (hne : IsEmpty (S ≅ T)) : Subsingleton (P ⟶ T) := by
  refine subsingleton_of_forall_eq 0 fun f => ?_
  by_contra hf
  have hk := key π hπ hS hT f hf
  have hsπ : Function.Surjective π.hom := (ModuleCat.epi_iff_surjective π).1 hπ.1
  obtain ⟨e⟩ := iso_of_ker π f hsπ (surj_of_ne hT f hf) hk
  exact hne.false e

lemma diag_pos (K : Type) [Field K] [Algebra K A] [Module.Finite K A] {P S : ModuleCat.{0} A}
    (π : P ⟶ S) (hπ : IsEssentialEpi π) (hS : Simple S) : 0 < finrank K (P ⟶ S) := by
  haveI : IsSimpleModule A S := (simple_iff_isSimpleModule' S).1 hS
  haveI : Nontrivial S := IsSimpleModule.nontrivial A S
  haveI : Module.Finite K S := finite_simple K S hS
  have hsπ : Function.Surjective π.hom := (ModuleCat.epi_iff_surjective π).1 hπ.1
  let Ψ : (S ⟶ S) →ₗ[K] (S →ₗ[K] S) :=
    { toFun := fun g => g.hom.restrictScalars K
      map_add' := fun g h => by ext x; simp
      map_smul' := fun c g => by ext x; simp }
  have hΨ : Function.Injective Ψ := by
    intro g h hgh
    ext x
    exact LinearMap.congr_fun hgh x
  haveI : Module.Finite K (S ⟶ S) := Module.Finite.of_injective Ψ hΨ
  let Φ : (S ⟶ S) →ₗ[K] (P ⟶ S) := Linear.leftComp K S π
  have hΦ : Function.Surjective Φ := by
    intro f
    by_cases hf : f = 0
    · exact ⟨0, by simp [hf]⟩
    · have hk := key π hπ hS hS f hf
      obtain ⟨g, hg⟩ := factor π hsπ f hk.symm.le
      exact ⟨g, by simpa [Φ] using hg⟩
  haveI : Module.Finite K (P ⟶ S) := Module.Finite.of_surjective Φ hΦ
  haveI : Nontrivial (P ⟶ S) := ⟨⟨π, 0, by
    intro h
    obtain ⟨x, hx⟩ := exists_ne (0 : S)
    obtain ⟨y, rfl⟩ := hsπ x
    apply hx
    have : π.hom y = 0 := by rw [h]; rfl
    exact this⟩⟩
  exact Module.finrank_pos

end OMA.P506633

open OMA.P506633 OMA.S_mo_506633 in
theorem OMA.solution : type_of% @OMA.S_mo_506633.main := by
  intro K A _ _ _ _ hgd _ ι _ _ S P π hS hne hcomp hproj
  have hd : cartanMatrix (K := K) S P =
      Matrix.diagonal (fun i => (finrank K (P i ⟶ S i) : ℝ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [cartanMatrix]
    · haveI := off (π i) (hproj i).2 (hS i) (hS j) (hne hij)
      simp [cartanMatrix, Matrix.diagonal_apply_ne _ hij, Module.finrank_zero_of_subsingleton]
  rw [hd, Matrix.posDef_diagonal_iff]
  intro i
  exact Nat.cast_pos.2 (diag_pos K (π i) (hproj i).2 (hS i))
