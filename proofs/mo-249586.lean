import OMAStatements.S_mo_249586
import Mathlib

namespace OMA.P249586
open OMA.S_mo_249586

lemma comm_one {A : Type*} [CommGroup A] (a b : A) : a * b * a⁻¹ * b⁻¹ = 1 := by
  rw [mul_comm a b, mul_inv_cancel_right, mul_inv_cancel]

lemma lift_rel (g : ℕ) {A : Type*} [CommGroup A] (f : Generator g → A) :
    FreeGroup.lift f (surfaceRelator g) = 1 := by
  unfold surfaceRelator
  rw [map_list_prod, List.map_ofFn]
  apply List.prod_eq_one
  intro x hx
  rw [List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  simp only [Function.comp_apply, map_mul, map_inv, FreeGroup.lift_apply_of]
  exact comm_one _ _

lemma rel_ok (g : ℕ) {A : Type*} [CommGroup A] (f : Generator g → A) :
    ∀ r ∈ ({surfaceRelator g} : Set (FreeGroup (Generator g))), FreeGroup.lift f r = 1 := by
  intro r hr
  rw [Set.mem_singleton_iff] at hr
  rw [hr]; exact lift_rel g f

noncomputable def phiZ (g : ℕ) : SurfaceGroup g →* Multiplicative (Generator g → ℤ) :=
  PresentedGroup.toGroup (rel_ok g fun x => Multiplicative.ofAdd (Pi.single x 1))

noncomputable def phi2 (g : ℕ) : SurfaceGroup g →* Multiplicative (Generator g → ZMod 2) :=
  PresentedGroup.toGroup (rel_ok g fun x => Multiplicative.ofAdd (Pi.single x 1))

lemma phiZ_of (g : ℕ) (x : Generator g) :
    Multiplicative.toAdd (phiZ g (PresentedGroup.of x)) = Pi.single x 1 := by
  simp [phiZ, PresentedGroup.toGroup.of]

lemma phi2_of (g : ℕ) (x : Generator g) :
    Multiplicative.toAdd (phi2 g (PresentedGroup.of x)) = Pi.single x 1 := by
  simp [phi2, PresentedGroup.toGroup.of]

end OMA.P249586

open OMA.P249586 OMA.S_mo_249586 in
theorem OMA.solution : type_of% @OMA.S_mo_249586.main := by
  intro g hg
  let i0 : Fin g := ⟨0, by omega⟩
  let ga : Generator g := ((0 : Fin 2), i0)
  let gb : Generator g := ((1 : Fin 2), i0)
  have hab : gb ≠ ga := by simp [ga, gb]
  let x : ℕ → SurfaceGroup g := fun k => PresentedGroup.of ga * PresentedGroup.of gb ^ k
  have hx : ∀ k, Multiplicative.toAdd (phiZ g (x k)) = Pi.single ga 1 + k • Pi.single gb 1 := by
    intro k
    simp only [x, map_mul, map_pow, toAdd_mul, toAdd_pow, phiZ_of]
  constructor
  · refine Set.infinite_of_injective_forall_mem (f := x) ?_ ?_
    · intro k k' hkk
      have := congrArg (fun z => Multiplicative.toAdd (phiZ g z) gb) hkk
      simp only [hx, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hab,
        smul_eq_mul, mul_one, zero_add] at this
      simpa using this
    · intro k y n hn hy
      have := congrArg (fun z => Multiplicative.toAdd (phiZ g z) ga) hy
      simp only [hx, map_pow, toAdd_pow, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hab.symm, smul_eq_mul, mul_zero, add_zero] at this
      have hd : (n : ℤ) ∣ 1 := ⟨_, this.symm⟩
      have := Int.eq_one_of_dvd_one (by positivity) hd
      omega
  · constructor
    · refine ⟨fun i => PresentedGroup.of (finProdFinEquiv.symm i), ?_⟩
      have : Set.range (fun i : Fin (2 * g) => PresentedGroup.of (rels := {surfaceRelator g})
          (finProdFinEquiv.symm i)) = Set.range PresentedGroup.of := by
        ext z; constructor
        · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
        · rintro ⟨y, rfl⟩; exact ⟨finProdFinEquiv y, by simp⟩
      rw [this, PresentedGroup.closure_range_of]
    · rintro n ⟨f, hf⟩
      let S : Set (Generator g → ZMod 2) :=
        Set.range (fun i => Multiplicative.toAdd (phi2 g (f i)))
      have hspan : ∀ z : SurfaceGroup g, Multiplicative.toAdd (phi2 g z) ∈ Submodule.span (ZMod 2) S := by
        intro z
        have hz : z ∈ Subgroup.closure (Set.range f) := by rw [hf]; trivial
        induction hz using Subgroup.closure_induction with
        | mem z hz =>
          obtain ⟨i, rfl⟩ := hz
          exact Submodule.subset_span ⟨i, rfl⟩
        | one => simp
        | mul a b _ _ ha hb => simpa using Submodule.add_mem _ ha hb
        | inv a _ ha => simpa using Submodule.neg_mem _ ha
      have htop : Submodule.span (ZMod 2) S = ⊤ := by
        rw [eq_top_iff, ← (Pi.basisFun (ZMod 2) (Generator g)).span_eq, Submodule.span_le]
        rintro _ ⟨y, rfl⟩
        have := hspan (PresentedGroup.of y)
        rwa [phi2_of, ← Pi.basisFun_apply] at this
      have h1 := finrank_range_le_card (R := ZMod 2) (b := fun i => Multiplicative.toAdd (phi2 g (f i)))
      change Module.finrank (ZMod 2) (Submodule.span (ZMod 2) S) ≤ _ at h1
      rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at h1
      exact h1
