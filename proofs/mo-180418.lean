import OMAStatements.S_mo_180418

/-!
Proof for `mo-180418`: maximal inclusions of finite groups are indecomposable.

If `H ≤ G` is a coatom, then `H / H_G` is a coatom in `G / H_G` (since `H_G ≤ H`).
Any isomorphism of inclusions transfers coatoms to coatoms, and pulling back along
`G₁ × G₂ → (G₁ × G₂) / (H₁ × H₂)_{G₁ × G₂}` shows `H₁ × H₂` is a coatom in `G₁ × G₂`.
If neither `H₁` nor `H₂` were `⊤`, then `H₁ × H₂ < H₁ × ⊤ < ⊤`, a contradiction.
-/

namespace OMA_mo_180418

private lemma isCoatom_map_mk' {G : Type} [Group G] (H : Subgroup G) (hH : IsCoatom H) :
    IsCoatom (H.map (QuotientGroup.mk' H.normalCore)) := by
  let N := H.normalCore
  let π := QuotientGroup.mk' N
  have hNH : N ≤ H := Subgroup.normalCore_le H
  have hker : π.ker = N := QuotientGroup.ker_mk' N
  constructor
  · intro htop
    apply hH.1
    rw [eq_top_iff]
    intro g _
    have hmem : π g ∈ H.map π := by rw [htop]; trivial
    rcases Subgroup.mem_map.mp hmem with ⟨h, hh, heq⟩
    have hmul : h⁻¹ * g ∈ N := by
      rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, heq, inv_mul_cancel]
    have hmulH : h⁻¹ * g ∈ H := hNH hmul
    simpa [mul_inv_cancel_left] using H.mul_mem hh hmulH
  · intro K hK
    let K' := K.comap π
    have hHK' : H < K' := by
      refine lt_of_le_of_ne ?_ ?_
      · intro h hh
        exact hK.le (Subgroup.mem_map_of_mem π hh)
      · intro heq
        rcases SetLike.exists_of_lt hK with ⟨q, hqK, hqH⟩
        rcases QuotientGroup.mk'_surjective N q with ⟨g, rfl⟩
        have hgK' : g ∈ K' := hqK
        rw [← heq] at hgK'
        exact hqH (Subgroup.mem_map_of_mem π hgK')
    have hK'top : K' = ⊤ := hH.2 K' hHK'
    rw [eq_top_iff]
    intro q _
    rcases QuotientGroup.mk'_surjective N q with ⟨g, rfl⟩
    have hg : g ∈ K' := by rw [hK'top]; trivial
    exact hg

private lemma isCoatom_of_map_mk' {G : Type} [Group G] (C : Subgroup G)
    (hC : IsCoatom (C.map (QuotientGroup.mk' C.normalCore))) :
    IsCoatom C := by
  let N := C.normalCore
  let π := QuotientGroup.mk' N
  have hNC : N ≤ C := Subgroup.normalCore_le C
  have hker : π.ker = N := QuotientGroup.ker_mk' N
  constructor
  · intro htop
    apply hC.1
    rw [eq_top_iff]
    intro q _
    rcases QuotientGroup.mk'_surjective N q with ⟨g, rfl⟩
    exact Subgroup.mem_map_of_mem π (by rw [htop]; trivial)
  · intro K hK
    have hmap : C.map π < K.map π := by
      refine lt_of_le_of_ne (Subgroup.map_mono hK.le) ?_
      intro heq
      rcases SetLike.exists_of_lt hK with ⟨g, hgK, hgC⟩
      have hmem : π g ∈ C.map π := by
        rw [heq]
        exact Subgroup.mem_map_of_mem π hgK
      rcases Subgroup.mem_map.mp hmem with ⟨c, hc, hce⟩
      have hmul : c⁻¹ * g ∈ N := by
        rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, hce, inv_mul_cancel]
      exact hgC (by simpa [mul_inv_cancel_left] using C.mul_mem hc (hNC hmul))
    have hKtop : K.map π = ⊤ := hC.2 (K.map π) hmap
    rw [eq_top_iff]
    intro g _
    have hmem : π g ∈ K.map π := by rw [hKtop]; trivial
    rcases Subgroup.mem_map.mp hmem with ⟨k, hk, hke⟩
    have hmul : k⁻¹ * g ∈ N := by
      rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, hke, inv_mul_cancel]
    exact by simpa [mul_inv_cancel_left] using K.mul_mem hk (hK.le (hNC hmul))

private lemma isCoatom_map_mulEquiv {A B : Type} [Group A] [Group B] (φ : A ≃* B)
    {H : Subgroup A} (hH : IsCoatom H) :
    IsCoatom (H.map φ.toMonoidHom) := by
  constructor
  · intro htop
    apply hH.1
    rw [eq_top_iff]
    intro a _
    have hmem : φ a ∈ H.map φ.toMonoidHom := by rw [htop]; trivial
    rcases Subgroup.mem_map.mp hmem with ⟨h, hh, heq⟩
    rwa [← φ.injective heq]
  · intro K hK
    let K' := K.comap φ.toMonoidHom
    have hHK' : H < K' := by
      refine lt_of_le_of_ne ?_ ?_
      · intro h hh
        exact hK.le (Subgroup.mem_map_of_mem φ.toMonoidHom hh)
      · intro heq
        rcases SetLike.exists_of_lt hK with ⟨b, hbK, hbH⟩
        have hmem : φ.symm b ∈ K' := by simpa [K'] using hbK
        rw [← heq] at hmem
        exact hbH (by simpa using Subgroup.mem_map_of_mem φ.toMonoidHom hmem)
    have hK'top : K' = ⊤ := hH.2 K' hHK'
    rw [eq_top_iff]
    intro b _
    have hb : φ.symm b ∈ K' := by rw [hK'top]; trivial
    simpa [K'] using hb

end OMA_mo_180418

theorem OMA.solution : type_of% @OMA.S_mo_180418.main := by
  intro G _ _ H hH G₁ G₂ _ _ _ _ H₁ H₂ ⟨φ, hφ⟩
  have h1 := OMA_mo_180418.isCoatom_map_mk' H hH
  have h2 := OMA_mo_180418.isCoatom_map_mulEquiv φ h1
  rw [hφ] at h2
  have hprod : IsCoatom (H₁.prod H₂) := OMA_mo_180418.isCoatom_of_map_mk' (H₁.prod H₂) h2
  by_contra h
  push_neg at h
  rcases h with ⟨h1ne, h2ne⟩
  have hex1 : ∃ g₁ : G₁, g₁ ∉ H₁ := by
    by_contra hall
    push_neg at hall
    exact h1ne (eq_top_iff.mpr fun g _ => hall g)
  have hex2 : ∃ g₂ : G₂, g₂ ∉ H₂ := by
    by_contra hall
    push_neg at hall
    exact h2ne (eq_top_iff.mpr fun g _ => hall g)
  rcases hex1 with ⟨g₁, hg₁⟩
  rcases hex2 with ⟨g₂, hg₂⟩
  let K : Subgroup (G₁ × G₂) := H₁.prod ⊤
  have hlt : H₁.prod H₂ < K := by
    refine lt_of_le_of_ne (Subgroup.prod_mono le_rfl le_top) ?_
    intro heq
    have hmem : (1, g₂) ∈ H₁.prod H₂ := by
      rw [heq]
      exact ⟨H₁.one_mem, trivial⟩
    exact hg₂ hmem.2
  have hKtop : K = ⊤ := hprod.2 K hlt
  have hmem : (g₁, (1 : G₂)) ∈ K := by rw [hKtop]; trivial
  exact hg₁ hmem.1
