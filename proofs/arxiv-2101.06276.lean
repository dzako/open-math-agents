import OMAStatements.S_arxiv_2101_06276

open OMA.S_arxiv_2101_06276

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_06276.main := by
  intro K G V _ _ _ _ _ _ _ ρ g h
  let A : V →ₗ[K] V := ρ g - 1
  let B : V →ₗ[K] V := ρ h - 1
  let F : (V × V × V) →ₗ[K] (V × V × V × V) :=
    { toFun := fun p => (p.1 + p.2.1, p.1 + ρ g p.2.1, p.1 + p.2.2, p.1 + ρ h p.2.2)
      map_add' := fun ⟨u1, v1, w1⟩ ⟨u2, v2, w2⟩ => by
        simp only [Prod.mk_add_mk, map_add, Prod.mk.injEq]
        exact ⟨by abel, by abel, by abel, by abel⟩
      map_smul' := fun c ⟨u, v, w⟩ => by
        simp only [Prod.smul_mk, map_smul, RingHom.id_apply, smul_add] }
  have hrange : LinearMap.range F = Submodule.span K (rel ρ g h) := by
    apply le_antisymm
    · rintro _ ⟨⟨u, v, w⟩, rfl⟩
      have hu : (u, u, u, u) ∈ Submodule.span K (rel ρ g h) :=
        Submodule.subset_span ⟨u, Or.inl rfl⟩
      have hv : (v, ρ g v, (0 : V), (0 : V)) ∈ Submodule.span K (rel ρ g h) :=
        Submodule.subset_span ⟨v, Or.inr (Or.inl rfl)⟩
      have hw : ((0 : V), (0 : V), w, ρ h w) ∈ Submodule.span K (rel ρ g h) :=
        Submodule.subset_span ⟨w, Or.inr (Or.inr rfl)⟩
      have hsum := Submodule.add_mem _ (Submodule.add_mem _ hu hv) hw
      simpa [F, Prod.mk_add_mk] using hsum
    · rw [Submodule.span_le]
      rintro x ⟨v, rfl | rfl | rfl⟩
      · exact ⟨(v, 0, 0), by simp [F]⟩
      · exact ⟨(0, v, 0), by simp [F]⟩
      · exact ⟨(0, 0, v), by simp [F]⟩
  let eker : LinearMap.ker F ≃ₗ[K] ↥(LinearMap.ker A ⊓ LinearMap.ker B) :=
    { toFun := fun x => ⟨x.1.1, by
        have hx := x.2
        rw [LinearMap.mem_ker] at hx
        simp only [F, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero] at hx
        rcases hx with ⟨h1, h2, h3, h4⟩
        have hv : x.1.2.1 = -x.1.1 := eq_neg_of_add_eq_zero_right h1
        have hw : x.1.2.2 = -x.1.1 := eq_neg_of_add_eq_zero_right h3
        rw [hv, map_neg] at h2
        rw [hw, map_neg] at h4
        constructor
        · rw [SetLike.mem_coe, LinearMap.mem_ker]
          simp only [A, LinearMap.sub_apply, Module.End.one_apply]
          rw [← sub_eq_add_neg, sub_eq_zero] at h2
          rw [← h2, sub_self]
        · rw [SetLike.mem_coe, LinearMap.mem_ker]
          simp only [B, LinearMap.sub_apply, Module.End.one_apply]
          rw [← sub_eq_add_neg, sub_eq_zero] at h4
          rw [← h4, sub_self]⟩
      invFun := fun y => ⟨(y.1, -y.1, -y.1), by
        rw [LinearMap.mem_ker]
        have hyA : ρ g y.1 = y.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp y.2.1)
        have hyB : ρ h y.1 = y.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp y.2.2)
        simp [F, map_neg, hyA, hyB]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨⟨u, v, w⟩, hx⟩ => by
        rw [LinearMap.mem_ker] at hx
        simp only [F, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero] at hx
        ext
        · rfl
        · exact (eq_neg_of_add_eq_zero_right hx.1).symm
        · exact (eq_neg_of_add_eq_zero_right hx.2.2.1).symm
      right_inv := fun _ => rfl }
  have hker_dim : Module.finrank K (LinearMap.ker F) =
      Module.finrank K ↥(LinearMap.ker A ⊓ LinearMap.ker B) := eker.finrank_eq
  have hF_rn : Module.finrank K (LinearMap.range F) + Module.finrank K (LinearMap.ker F) =
      Module.finrank K (V × V × V) := LinearMap.finrank_range_add_finrank_ker F
  have hA_rn : Module.finrank K (LinearMap.range A) + Module.finrank K (LinearMap.ker A) =
      Module.finrank K V := LinearMap.finrank_range_add_finrank_ker A
  have hB_rn : Module.finrank K (LinearMap.range B) + Module.finrank K (LinearMap.ker B) =
      Module.finrank K V := LinearMap.finrank_range_add_finrank_ker B
  have hW_q : Module.finrank K ((V × V × V × V) ⧸ Submodule.span K (rel ρ g h)) +
      Module.finrank K (Submodule.span K (rel ρ g h)) = Module.finrank K (V × V × V × V) :=
    Submodule.finrank_quotient_add_finrank _
  have hA_q : Module.finrank K (V ⧸ LinearMap.range A) + Module.finrank K (LinearMap.range A) =
      Module.finrank K V := Submodule.finrank_quotient_add_finrank _
  have hB_q : Module.finrank K (V ⧸ LinearMap.range B) + Module.finrank K (LinearMap.range B) =
      Module.finrank K V := Submodule.finrank_quotient_add_finrank _
  have hAB_q : Module.finrank K (V ⧸ (LinearMap.ker A ⊔ LinearMap.ker B)) +
      Module.finrank K ↥(LinearMap.ker A ⊔ LinearMap.ker B) =
      Module.finrank K V := Submodule.finrank_quotient_add_finrank _
  have hsup_inf : Module.finrank K ↥(LinearMap.ker A ⊔ LinearMap.ker B) +
      Module.finrank K ↥(LinearMap.ker A ⊓ LinearMap.ker B) =
      Module.finrank K (LinearMap.ker A) + Module.finrank K (LinearMap.ker B) :=
    Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker A) (LinearMap.ker B)
  have hfin_eq : Module.finrank K ((V × V × V × V) ⧸ Submodule.span K (rel ρ g h)) =
      Module.finrank K ((V ⧸ LinearMap.range A) × (V ⧸ LinearMap.range B) ×
        (V ⧸ (LinearMap.ker A ⊔ LinearMap.ker B))) := by
    simp only [Module.finrank_prod] at hF_rn hW_q ⊢
    rw [hrange] at hF_rn
    omega
  exact ⟨LinearEquiv.ofFinrankEq _ _ hfin_eq⟩
