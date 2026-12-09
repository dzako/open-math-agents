import OMAStatements.S_mo_266130
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_266130.main := by
  intro n hn
  refine ⟨(n : ℤ) • LinearMap.id, (Int.castRingHom (ZMod n)).toIntAlgHom.toLinearMap,
    inferInstance, ?_, ?_, ?_, ?_⟩
  · intro a b h
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] at h
    exact mul_left_cancel₀ (by omega) h
  · intro x
    simp only [AlgHom.toLinearMap_apply, RingHom.toIntAlgHom_apply, eq_intCast,
      LinearMap.mem_range, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩; exact ⟨k, rfl⟩
  · intro y
    exact ⟨y.cast, by simp⟩
  · intro hF
    have : NeZero n := ⟨by omega⟩
    have : Module.IsTorsionFree ℤ (ZMod n) := inferInstance
    have h1 : ((n : ℤ)) • (1 : ZMod n) = 0 := by simp
    rcases smul_eq_zero.mp h1 with h | h
    · omega
    · have : Fact (1 < n) := ⟨by omega⟩
      exact one_ne_zero h
