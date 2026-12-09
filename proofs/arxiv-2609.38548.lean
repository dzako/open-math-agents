import OMAStatements.S_arxiv_2609_38548
import Mathlib

namespace OMA.P38548

open scoped TensorProduct

theorem step {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (A p q B : ∀ i, V i →ₗ[ℂ] V i)
    (hpq : ∀ i, p i + q i = LinearMap.id) (hB : ∀ i, B i ∘ₗ A i = q i)
    (x : ⨂[ℂ] j, V j)
    (hx : ∀ i, PiTensorProduct.map (Function.update (fun j => LinearMap.id) i (A i)) x = 0) :
    ∀ S : Finset ι,
      PiTensorProduct.map (fun j => if j ∈ S then p j else LinearMap.id) x = x := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, if_false]
    rw [PiTensorProduct.map_id]; rfl
  | insert i S hi ih =>
    set F : ∀ j, V j →ₗ[ℂ] V j := fun j => if j ∈ S then p j else LinearMap.id with hF
    have hFi : F i = LinearMap.id := by simp [hF, hi]
    have h1 : (fun j => if j ∈ insert i S then p j else LinearMap.id) =
        Function.update F i (p i) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, hF]
    have h2 : F = Function.update F i (p i + q i) := by
      rw [hpq i, ← hFi, Function.update_eq_self]
    have h3 : Function.update F i (q i) =
        fun j => Function.update F i (B i) j ∘ₗ
          Function.update (fun j => (LinearMap.id : V j →ₗ[ℂ] V j)) i (A i) j := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [hB]
      · simp [Function.update_of_ne hj]
    have h4 : PiTensorProduct.map (Function.update F i (q i)) x = 0 := by
      rw [h3, PiTensorProduct.map_comp, LinearMap.comp_apply, hx i, map_zero]
    have e : PiTensorProduct.map F x = PiTensorProduct.map (Function.update F i (p i)) x +
        PiTensorProduct.map (Function.update F i (q i)) x := by
      conv_lhs => rw [h2]
      rw [PiTensorProduct.map_update_add, LinearMap.add_apply]
    rw [h1]; rw [h4, add_zero] at e; rw [← e]; exact ih

end OMA.P38548

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_38548.main := by
  intro ι _ V _ _ A
  classical
  ext x
  rw [LinearMap.mem_ker]
  constructor
  · intro hx
    have hx' : ∀ i, PiTensorProduct.map
        (Function.update (fun j => (LinearMap.id : V j →ₗ[ℂ] V j)) i (A i)) x = 0 := by
      intro i
      have := congrFun hx i
      simpa [OMA.S_arxiv_2609_38548.coordinate] using this
    have hC : ∀ i, ∃ C : Submodule ℂ (V i), IsCompl (LinearMap.ker (A i)) C :=
      fun i => Submodule.exists_isCompl _
    choose C hC using hC
    have hinj : ∀ i, LinearMap.ker (A i ∘ₗ (C i).subtype) = ⊥ := by
      intro i
      rw [LinearMap.ker_eq_bot']
      intro c hc
      have hm : (c : V i) ∈ LinearMap.ker (A i) := hc
      have hm2 : (c : V i) ∈ (LinearMap.ker (A i) ⊓ C i) := ⟨hm, c.2⟩
      rw [(hC i).inf_eq_bot, Submodule.mem_bot] at hm2
      exact Subtype.ext hm2
    have hL : ∀ i, ∃ g : V i →ₗ[ℂ] C i, g ∘ₗ (A i ∘ₗ (C i).subtype) = LinearMap.id :=
      fun i => (A i ∘ₗ (C i).subtype).exists_leftInverse_of_injective (hinj i)
    choose g hg using hL
    let p : ∀ i, V i →ₗ[ℂ] V i := fun i => (LinearMap.ker (A i)).projection (C i) (hC i)
    let q : ∀ i, V i →ₗ[ℂ] V i := fun i => (C i).projection (LinearMap.ker (A i)) (hC i).symm
    let B : ∀ i, V i →ₗ[ℂ] V i := fun i => (C i).subtype ∘ₗ g i
    have hpq : ∀ i, p i + q i = LinearMap.id := fun i =>
      Submodule.projection_add_projection_eq_id (hC i)
    have hB : ∀ i, B i ∘ₗ A i = q i := by
      intro i
      ext v
      have hv := Submodule.projection_add_projection_eq_self (hC i) v
      have hpv : A i ((LinearMap.ker (A i)).projection (C i) (hC i) v) = 0 := by
        rw [← LinearMap.mem_ker]; exact Submodule.projection_apply_mem _ _
      have hqv : (C i).projection (LinearMap.ker (A i)) (hC i).symm v ∈ C i :=
        Submodule.projection_apply_mem _ _
      have e1 : A i v = A i ((C i).projection (LinearMap.ker (A i)) (hC i).symm v) := by
        conv_lhs => rw [← hv]
        rw [map_add, hpv, zero_add]
      have e2 := congrArg (fun f => (f ⟨_, hqv⟩ : C i)) (hg i)
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply] at e2
      simp only [B, q, LinearMap.comp_apply, Submodule.subtype_apply, e1, e2]
    have key := OMA.P38548.step A p q B hpq hB x hx' Finset.univ
    simp only [Finset.mem_univ, if_true] at key
    refine ⟨PiTensorProduct.map (fun i => (LinearMap.ker (A i)).projectionOnto (C i) (hC i)) x, ?_⟩
    rw [PiTensorProduct.mapIncl, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    exact key
  · rintro ⟨y, rfl⟩
    funext i
    simp only [LinearMap.pi_apply, Pi.zero_apply, OMA.S_arxiv_2609_38548.coordinate,
      PiTensorProduct.mapIncl]
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    have h0 : (fun j => Function.update (fun j => (LinearMap.id : V j →ₗ[ℂ] V j)) i (A i) j ∘ₗ
        (LinearMap.ker (A j)).subtype) =
        Function.update (fun j => Function.update (fun j => (LinearMap.id : V j →ₗ[ℂ] V j)) i
          (A i) j ∘ₗ (LinearMap.ker (A j)).subtype) i 0 := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self]
        ext v; simp
      · simp [Function.update_of_ne hj]
    rw [h0]
    have := (PiTensorProduct.mapMultilinear ℂ (fun j => LinearMap.ker (A j)) V).map_update_zero
      (fun j => Function.update (fun j => (LinearMap.id : V j →ₗ[ℂ] V j)) i (A i) j ∘ₗ
        (LinearMap.ker (A j)).subtype) i
    simp only [PiTensorProduct.mapMultilinear_apply] at this
    rw [this]; rfl
