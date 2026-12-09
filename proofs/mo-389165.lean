import OMAStatements.S_mo_389165
import Mathlib

open scoped ComplexOrder

namespace OMA.P389165

/-- The largest two-sided ideal on which the functional vanishes (as a set of conditions). -/
def vanI {A : Type*} [NonUnitalCStarAlgebra A] (φ : A →L[ℂ] ℂ) : Submodule ℂ A where
  carrier := {a | φ a = 0 ∧ (∀ x, φ (x * a) = 0) ∧ (∀ x, φ (a * x) = 0) ∧
    ∀ x y, φ (x * a * y) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨h1, h2, h3, h4⟩ ⟨k1, k2, k3, k4⟩
    refine ⟨by simp [h1, k1], fun x => by simp [mul_add, h2, k2],
      fun x => by simp [add_mul, h3, k3], fun x y => by simp [mul_add, add_mul, h4, k4]⟩
  smul_mem' := by
    rintro c a ⟨h1, h2, h3, h4⟩
    refine ⟨by simp [h1], fun x => by simp [mul_smul_comm, h2],
      fun x => by simp [smul_mul_assoc, h3],
      fun x y => by simp [mul_smul_comm, smul_mul_assoc, h4]⟩

theorem vanI_closed {A : Type*} [NonUnitalCStarAlgebra A] (φ : A →L[ℂ] ℂ) :
    IsClosed ((vanI φ : Submodule ℂ A) : Set A) := by
  have : ((vanI φ : Submodule ℂ A) : Set A) = {a | φ a = 0} ∩ (⋂ x, {a | φ (x * a) = 0}) ∩
      (⋂ x, {a | φ (a * x) = 0}) ∩ ⋂ x, ⋂ y, {a | φ (x * a * y) = 0} := by
    ext a
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩,
      fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
  rw [this]
  refine (((isClosed_eq φ.continuous continuous_const).inter
    (isClosed_iInter fun x => isClosed_eq (φ.continuous.comp (continuous_const_mul x))
      continuous_const)).inter
    (isClosed_iInter fun x => isClosed_eq (φ.continuous.comp (continuous_mul_const x))
      continuous_const)).inter
    (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq
      (φ.continuous.comp ((continuous_mul_const y).comp (continuous_const_mul x)))
      continuous_const)

end OMA.P389165

open OMA.P389165 in
theorem OMA.solution : type_of% @OMA.S_mo_389165.main := by
  intro A B _ _ q φ hq hφ htr
  obtain ⟨hq1, hq2, hq3⟩ := hq
  constructor
  · rintro ⟨ψ, -, hψ⟩ a x y
    have hz : q (a * (x * y - y * x)) = 0 := by
      rw [map_mul, map_sub, map_mul, map_mul, mul_comm (q x) (q y), sub_self, mul_zero]
    rw [← hψ, hz, map_zero]
  · intro h
    have hI : ∀ a, q a = 0 → φ a = 0 := by
      intro a ha
      refine ((hq3 a).mp ha (vanI φ) (vanI_closed φ) ?_ ?_ ?_).1
      · rintro x y ⟨h1, h2, h3, h4⟩
        refine ⟨h2 x, fun z => ?_, fun z => h4 x z, fun z w => ?_⟩
        · rw [← mul_assoc]; exact h2 (z * x)
        · rw [← mul_assoc z x y]; exact h4 (z * x) w
      · rintro x y ⟨h1, h2, h3, h4⟩
        refine ⟨h3 x, fun z => ?_, fun z => ?_, fun z w => ?_⟩
        · rw [← mul_assoc]; exact h4 z x
        · rw [mul_assoc]; exact h3 (x * z)
        · have e : z * (y * x) * w = z * y * (x * w) := by simp only [mul_assoc]
          rw [e]; exact h4 z (x * w)
      · intro x y
        refine ⟨?_, fun z => h z x y, fun z => ?_, fun z w => ?_⟩
        · rw [map_sub, htr x y, sub_self]
        · rw [htr]; exact h z x y
        · rw [htr, ← mul_assoc]; exact h (w * z) x y
    have hwd : ∀ a a', q a = q a' → φ a = φ a' := by
      intro a a' hh
      have := hI (a - a') (by rw [map_sub, hh, sub_self])
      rwa [map_sub, sub_eq_zero] at this
    choose L hL _ using fun b : B => hq2 b 1 one_pos
    let ψ0 : B →ₗ[ℂ] ℂ :=
      { toFun := fun b => φ (L b)
        map_add' := by
          intro b1 b2
          rw [← map_add]
          exact hwd _ _ (by rw [map_add, hL, hL, hL])
        map_smul' := by
          intro c b
          rw [RingHom.id_apply, ← map_smul]
          exact hwd _ _ (by rw [map_smul, hL, hL]) }
    have hψ0 : ∀ a, ψ0 (q a) = φ a := fun a => hwd _ _ (hL _)
    have hbound : ∀ b, ‖ψ0 b‖ ≤ 1 * ‖b‖ := by
      intro b
      rw [one_mul]
      apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨a, ha, han⟩ := hq2 b ε hε
      rw [← ha, hψ0]
      calc ‖φ a‖ ≤ ‖φ‖ * ‖a‖ := φ.le_opNorm a
        _ = ‖a‖ := by rw [hφ.1, one_mul]
        _ ≤ ‖q a‖ + ε := by rw [ha]; exact han
    let ψ : B →L[ℂ] ℂ := ψ0.mkContinuous 1 hbound
    have hψ : ∀ a, ψ (q a) = φ a := fun a => hψ0 a
    refine ⟨ψ, ⟨le_antisymm (ψ0.mkContinuous_norm_le zero_le_one hbound) ?_, ?_⟩, hψ⟩
    · rw [← hφ.1]
      refine φ.opNorm_le_bound (norm_nonneg ψ) (fun a => ?_)
      rw [← hψ a]
      exact (ψ.le_opNorm (q a)).trans
        (mul_le_mul_of_nonneg_left (hq1 a) (norm_nonneg ψ))
    · intro b
      have hb : star b * b = q (star (L b) * L b) := by rw [map_mul, map_star, hL]
      rw [hb, hψ]
      exact hφ.2 _
