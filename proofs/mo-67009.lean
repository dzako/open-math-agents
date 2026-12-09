import OMAStatements.S_mo_67009
import Mathlib

namespace OMA.P_mo_67009

open OMA.S_mo_67009

section
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]

theorem heps (ρ : Representation k G V) (h : MonoidAlgebra k G) :
    MulOpposite.unop (endActionAlgHom ρ h) LinearMap.id =
      (MonoidAlgebra.lift k k G (1 : G →* k) h) • LinearMap.id := by
  induction h using MonoidAlgebra.induction_linear with
  | zero => simp
  | add h₁ h₂ ih₁ ih₂ => simp [map_add, add_smul, ih₁, ih₂]
  | single g c =>
    simp only [endActionAlgHom, MonoidAlgebra.lift_single, conjMonoidHom, MonoidHom.coe_mk,
      OneHom.coe_mk, MonoidHom.one_apply, MulOpposite.unop_smul, MulOpposite.unop_op,
      LinearMap.smul_apply, smul_eq_mul, mul_one]
    congr 1
    ext v
    simp [conjLinearMap]

theorem hlift (ρ : Representation k G V) (h₁ h₂ : MonoidAlgebra k G)
    (hh : (annEnd ρ).ringCon.mk' h₁ = (annEnd ρ).ringCon.mk' h₂) :
    endActionAlgHom ρ h₁ = endActionAlgHom ρ h₂ := by
  have hrel : (annEnd ρ).ringCon h₁ h₂ := Quotient.exact hh
  have hmem : h₁ - h₂ ∈ annEnd ρ := ((annEnd ρ).rel_iff h₁ h₂).mp hrel
  rw [annEnd, TwoSidedIdeal.mem_ker] at hmem
  exact sub_eq_zero.mp (by simpa [map_sub] using hmem)

theorem mem_annI (ρ : Representation k G V) (x : QuotAlg ρ) :
    x ∈ annI ρ ↔ ∀ h : MonoidAlgebra k G, (annEnd ρ).ringCon.mk' h = x →
      MulOpposite.unop (endActionAlgHom ρ h) LinearMap.id = 0 := by
  unfold annI
  simp only [TwoSidedIdeal.mem_mk']
  rfl

end

section
variable {k G : Type} [Field k] [Group G] [Fintype G]

noncomputable def eC (c : k) : MonoidAlgebra k G :=
  ∑ g : G, MonoidAlgebra.single g (c / (Fintype.card G : k))

theorem eC_add (a b : k) : (eC a : MonoidAlgebra k G) + eC b = eC (a + b) := by
  simp only [eC, ← Finset.sum_add_distrib, add_div, MonoidAlgebra.single_add]

theorem eC_zero : (eC 0 : MonoidAlgebra k G) = 0 := by
  simp [eC]

theorem eC_neg (a : k) : -(eC a : MonoidAlgebra k G) = eC (-a) := by
  simp only [eC, ← Finset.sum_neg_distrib, neg_div, MonoidAlgebra.single_neg]

theorem single_mul_eC (g : G) (r c : k) :
    MonoidAlgebra.single g r * (eC c : MonoidAlgebra k G) = eC (r * c) := by
  simp only [eC, Finset.mul_sum, MonoidAlgebra.single_mul_single]
  rw [show r * (c / (Fintype.card G : k)) = r * c / (Fintype.card G : k) from (mul_div_assoc _ _ _).symm]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun x => rfl)

theorem eC_mul_single (g : G) (r c : k) :
    (eC c : MonoidAlgebra k G) * MonoidAlgebra.single g r = eC (c * r) := by
  simp only [eC, Finset.sum_mul, MonoidAlgebra.single_mul_single]
  rw [show c / (Fintype.card G : k) * r = c * r / (Fintype.card G : k) from div_mul_eq_mul_div _ _ _]
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun x => rfl)

theorem mul_eC (h : MonoidAlgebra k G) (c : k) :
    h * (eC c : MonoidAlgebra k G) = eC (MonoidAlgebra.lift k k G (1 : G →* k) h * c) := by
  induction h using MonoidAlgebra.induction_linear with
  | zero => simp [eC_zero]
  | add h₁ h₂ ih₁ ih₂ => rw [add_mul, ih₁, ih₂, eC_add, map_add, add_mul]
  | single g r => rw [single_mul_eC, MonoidAlgebra.lift_single]; simp

theorem eC_mul (h : MonoidAlgebra k G) (c : k) :
    (eC c : MonoidAlgebra k G) * h = eC (c * MonoidAlgebra.lift k k G (1 : G →* k) h) := by
  induction h using MonoidAlgebra.induction_linear with
  | zero => simp [eC_zero]
  | add h₁ h₂ ih₁ ih₂ => rw [mul_add, ih₁, ih₂, eC_add, map_add, mul_add]
  | single g r => rw [eC_mul_single, MonoidAlgebra.lift_single]; simp

theorem eps_eC (hG : (Fintype.card G : k) ≠ 0) (c : k) :
    MonoidAlgebra.lift k k G (1 : G →* k) (eC c : MonoidAlgebra k G) = c := by
  simp only [eC, map_sum, MonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

end

section
variable {k G V : Type} [Field k] [Group G] [Fintype G] [AddCommGroup V] [Module k V]

noncomputable def Lid (ρ : Representation k G V) : TwoSidedIdeal (QuotAlg ρ) :=
  TwoSidedIdeal.mk' {x : QuotAlg ρ | ∃ c : k, (annEnd ρ).ringCon.mk' (eC c) = x}
    ⟨0, by rw [eC_zero, map_zero]⟩
    (by
      rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨a + b, by rw [← eC_add, map_add]⟩)
    (by
      rintro x ⟨a, rfl⟩
      exact ⟨-a, by rw [← eC_neg, map_neg]⟩)
    (by
      rintro x y ⟨a, rfl⟩
      obtain ⟨h, rfl⟩ := (annEnd ρ).ringCon.mk'_surjective x
      exact ⟨_, by rw [← map_mul, mul_eC]⟩)
    (by
      rintro x y ⟨a, rfl⟩
      obtain ⟨h, rfl⟩ := (annEnd ρ).ringCon.mk'_surjective y
      exact ⟨_, by rw [← map_mul, eC_mul]⟩)

theorem mem_Lid (ρ : Representation k G V) (x : QuotAlg ρ) :
    x ∈ Lid ρ ↔ ∃ c : k, (annEnd ρ).ringCon.mk' (eC c) = x := by
  unfold Lid
  rw [TwoSidedIdeal.mem_mk']
  rfl

theorem key_zero (ρ : Representation k G V) (c : k)
    (hc : c • (LinearMap.id : Module.End k V) = 0) :
    (annEnd ρ).ringCon.mk' (eC c : MonoidAlgebra k G) = 0 := by
  by_cases h0 : c = 0
  · rw [h0, eC_zero, map_zero]
  have hid : (LinearMap.id : Module.End k V) = 0 := (smul_eq_zero.mp hc).resolve_left h0
  have hs1 : Subsingleton (Module.End k V) := ⟨fun f g => by
    have hf : f = 0 := by
      ext v
      have := congrArg (fun T : Module.End k V => f (T v)) hid
      simpa using this
    have hg : g = 0 := by
      ext v
      have := congrArg (fun T : Module.End k V => g (T v)) hid
      simpa using this
    rw [hf, hg]⟩
  have hs2 : Subsingleton (Module.End k (Module.End k V)) :=
    ⟨fun F H => LinearMap.ext fun x => Subsingleton.elim _ _⟩
  have hs3 : Subsingleton (Module.End k (Module.End k V))ᵐᵒᵖ :=
    ⟨fun a b => MulOpposite.unop_injective (Subsingleton.elim _ _)⟩
  have hmem : (eC c : MonoidAlgebra k G) ∈ annEnd ρ := by
    rw [annEnd, TwoSidedIdeal.mem_ker]
    exact Subsingleton.elim _ _
  have hrel : (annEnd ρ).ringCon (eC c) 0 := ((annEnd ρ).rel_iff _ _).mpr (by simpa using hmem)
  rw [← map_zero (annEnd ρ).ringCon.mk']
  exact Quotient.sound hrel

end

end OMA.P_mo_67009

open OMA.S_mo_67009 OMA.P_mo_67009 in
theorem OMA.solution : type_of% @OMA.S_mo_67009.main := by
  intro k G V _ _ _ _ _ _ ρ hG
  refine ⟨Lid ρ, ?_, ?_⟩
  · rw [disjoint_iff, eq_bot_iff]
    intro x hx
    rw [TwoSidedIdeal.mem_inf] at hx
    obtain ⟨hL, hA⟩ := hx
    rw [mem_Lid] at hL
    obtain ⟨c, rfl⟩ := hL
    rw [mem_annI] at hA
    have h1 := hA (eC c) rfl
    rw [heps, eps_eC hG] at h1
    rw [TwoSidedIdeal.mem_bot]
    exact key_zero ρ c h1
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    obtain ⟨h, rfl⟩ := (annEnd ρ).ringCon.mk'_surjective x
    have hsplit : (annEnd ρ).ringCon.mk' h =
        (annEnd ρ).ringCon.mk' (eC (MonoidAlgebra.lift k k G (1 : G →* k) h)) +
        (annEnd ρ).ringCon.mk' (h - eC (MonoidAlgebra.lift k k G (1 : G →* k) h)) := by
      rw [← map_add, add_sub_cancel]
    rw [hsplit]
    refine TwoSidedIdeal.add_mem _ (TwoSidedIdeal.mem_sup_left ?_) (TwoSidedIdeal.mem_sup_right ?_)
    · rw [mem_Lid]
      exact ⟨_, rfl⟩
    · rw [mem_annI]
      intro h' hh'
      rw [hlift ρ _ _ hh', heps, map_sub, eps_eC hG, sub_self, zero_smul]
