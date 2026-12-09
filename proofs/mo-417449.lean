import OMAStatements.S_mo_417449

-- Credit: @nithinlw

namespace OMA_mo_417449_proof

open IsLocalRing

private lemma comap_map_eq_of_fg {A : Type*} [CommRing A] [IsLocalRing A]
    (hH : ∀ J : Ideal A, J.FG → IsHausdorff (maximalIdeal A) (A ⧸ J))
    {J : Ideal A} (hJ : J.FG) :
    Ideal.comap (algebraMap A (AdicCompletion (maximalIdeal A) A))
      (Ideal.map (algebraMap A (AdicCompletion (maximalIdeal A) A)) J) = J := by
  set m := maximalIdeal A
  set φ := algebraMap A (AdicCompletion m A)
  apply le_antisymm _ Ideal.le_comap_map
  intro a ha
  rw [Ideal.mem_comap] at ha
  rcases hJ with ⟨S, rfl⟩
  rw [Ideal.map_span] at ha
  have ha' : φ a ∈ Ideal.span (φ '' (S : Set A)) := ha
  classical
  have ha'' : φ a ∈ Submodule.span (AdicCompletion m A) ((S.image φ : Finset (AdicCompletion m A)) : Set (AdicCompletion m A)) := by
    simpa [Finset.coe_image] using ha'
  rw [Submodule.mem_span_finset] at ha''
  rcases ha'' with ⟨c, hsum⟩
  -- For every n, evaluate at level n: `evalₐ m n : AdicCompletion m A →ₐ[A] A ⧸ (m ^ n)`
  have hmod : ∀ n : ℕ, Ideal.Quotient.mk (Ideal.span (S : Set A)) a ≡ 0 [SMOD (m ^ n • (⊤ : Submodule A (A ⧸ Ideal.span (S : Set A))))] := by
    intro n
    let ev : AdicCompletion m A →+* A ⧸ (m ^ n • (⊤ : Ideal A)) :=
      { toFun := fun x => x.val n
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hsurj : ∀ y : AdicCompletion m A, ∃ r : A, Ideal.Quotient.mk (m ^ n • (⊤ : Ideal A)) r = ev y :=
      fun y => Ideal.Quotient.mk_surjective (y.val n)
    choose r hr using fun y : AdicCompletion m A => hsurj (c y)
    -- Also choose s_y ∈ S for each y ∈ S.image φ
    have hpre : ∀ y ∈ S.image φ, ∃ s ∈ S, φ s = y := by
      intro y hy
      exact Finset.mem_image.mp hy
    -- Better: express sum directly over `S`? Actually `y ∈ S.image φ` gives `s` in `S`!
    let pickS : AdicCompletion m A → A := fun y =>
      if h : ∃ s ∈ S, φ s = y then Classical.choose h else 0
    have hpickS_mem : ∀ y ∈ S.image φ, pickS y ∈ S := by
      intro y hy
      have h : ∃ s ∈ S, φ s = y := Finset.mem_image.mp hy
      simp only [pickS, dif_pos h]
      exact (Classical.choose_spec h).1
    have hpickS_eq : ∀ y ∈ S.image φ, φ (pickS y) = y := by
      intro y hy
      have h : ∃ s ∈ S, φ s = y := Finset.mem_image.mp hy
      simp only [pickS, dif_pos h]
      exact (Classical.choose_spec h).2
    let b : A := ∑ y ∈ S.image φ, r y * pickS y
    have hbJ : b ∈ Ideal.span (S : Set A) := by
      refine Ideal.sum_mem _ fun y hy => ?_
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (hpickS_mem y hy))
    have hdiff : a - b ∈ m ^ n := by
      have hev_eq : ev (φ a) = ev (φ b) := by
        dsimp only [b]
        rw [← hsum.2, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun y hy => ?_
        change ev (c y * y) = ev (φ (r y * pickS y))
        rw [map_mul, map_mul, map_mul, hpickS_eq y hy, ← hr y]
        rfl
      have hmk : Ideal.Quotient.mk (m ^ n • (⊤ : Ideal A)) (a - b) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact hev_eq
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.smul_eq_mul, Ideal.mul_top] at hmk
      exact hmk
    rw [SModEq.zero]
    have hmk_eq : Ideal.Quotient.mk (Ideal.span (S : Set A)) a =
        (a - b) • (1 : A ⧸ Ideal.span (S : Set A)) := by
      rw [Algebra.smul_def, mul_one]
      change Ideal.Quotient.mk _ a = Ideal.Quotient.mk _ (a - b)
      rw [map_sub, (Ideal.Quotient.eq_zero_iff_mem).mpr hbJ, sub_zero]
    rw [hmk_eq]
    exact Submodule.smul_mem_smul hdiff Submodule.mem_top
  have : IsHausdorff m (A ⧸ Ideal.span (S : Set A)) := hH _ ⟨S, rfl⟩
  have hzero : Ideal.Quotient.mk (Ideal.span (S : Set A)) a = 0 :=
    IsHausdorff.haus' _ hmod
  exact Ideal.Quotient.eq_zero_iff_mem.mp hzero

private lemma main_proof :
    ∀ (A : Type*) [CommRing A] [IsLocalRing A],
      IsNoetherianRing (AdicCompletion (maximalIdeal A) A) →
        (IsNoetherianRing A ↔
          ∀ J : Ideal A, J.FG → IsHausdorff (maximalIdeal A) (A ⧸ J)) := by
  intro A _ _ hNoethHat
  constructor
  · intro hNoethA J _
    infer_instance
  · intro hH
    set m := maximalIdeal A
    set φ := algebraMap A (AdicCompletion m A)
    rw [isNoetherianRing_iff_ideal_fg]
    intro I
    have hfg_map : (Ideal.map φ I).FG := IsNoetherian.noetherian (Ideal.map φ I)
    rcases hfg_map with ⟨T, hT⟩
    -- Each `t ∈ T` lies in `Ideal.map φ I = Ideal.span (φ '' I)`, so is supported on a finite subset of `I`
    have hsub : ∀ t ∈ T, ∃ S : Finset A, (S : Set A) ⊆ (I : Set A) ∧
        t ∈ Ideal.map φ (Ideal.span (S : Set A)) := by
      intro t ht
      have ht' : t ∈ Ideal.map φ I := hT ▸ Ideal.subset_span ht
      rw [Ideal.map, Submodule.mem_span_set'] at ht'
      rcases ht' with ⟨k, c, g, hsum⟩
      classical
      have hg : ∀ i : Fin k, ∃ a ∈ I, φ a = g i := fun i => (g i).2
      choose a haI hφa using hg
      refine ⟨Finset.univ.image a, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i, _, rfl⟩
        exact haI i
      · rw [← hsum]
        refine Ideal.sum_mem _ fun i _ => ?_
        rw [smul_eq_mul]
        refine Ideal.mul_mem_left _ _ ?_
        rw [← hφa i]
        exact Ideal.mem_map_of_mem φ (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem a (Finset.mem_univ i))))
    classical
    choose S hSI htS using fun t : T => hsub t.1 t.2
    let S_all : Finset A := Finset.univ.biUnion S
    have hS_all_sub : (S_all : Set A) ⊆ (I : Set A) := by
      intro x hx
      rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hx) with ⟨t, _, hxt⟩
      exact hSI t hxt
    have hJle : Ideal.span (S_all : Set A) ≤ I := Ideal.span_le.mpr hS_all_sub
    have hmap_eq : Ideal.map φ I = Ideal.map φ (Ideal.span (S_all : Set A)) := by
      apply le_antisymm _ (Ideal.map_mono hJle)
      rw [← hT, Ideal.span_le]
      intro t ht
      have h1 : t ∈ Ideal.map φ (Ideal.span (S ⟨t, ht⟩ : Set A)) := htS ⟨t, ht⟩
      refine Ideal.map_mono (Ideal.span_mono ?_) h1
      intro x hx
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨⟨t, ht⟩, Finset.mem_univ _, hx⟩)
    have hIeq : I = Ideal.span (S_all : Set A) := by
      apply le_antisymm _ hJle
      intro a haI
      have hφa : φ a ∈ Ideal.map φ (Ideal.span (S_all : Set A)) :=
        hmap_eq ▸ Ideal.mem_map_of_mem φ haI
      have hcomap := comap_map_eq_of_fg hH ⟨S_all, rfl⟩
      rw [← hcomap]
      exact hφa
    exact ⟨S_all, hIeq.symm⟩

end OMA_mo_417449_proof

theorem OMA.solution : type_of% @OMA.S_mo_417449.main :=
  @OMA_mo_417449_proof.main_proof
