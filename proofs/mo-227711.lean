import OMAStatements.S_mo_227711
import Mathlib

namespace OMA.X_mo_227711
open OMA.S_mo_227711

theorem card_signs (n : ℕ) : (signs n).card = 2 ^ n := by
  simp [signs, Fintype.card_piFinset]

theorem entropy_of_injOn {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (h : Set.InjOn M.mulVec (signs n : Set (Fin n → ℤ))) : entropy M = n := by
  have hprob : ∀ y ∈ (signs n).image M.mulVec, prob M y = 1 / 2 ^ n := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    have : (signs n).filter (fun w => M.mulVec w = M.mulVec v) = {v} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hw, hwv⟩; exact h hw hv hwv
      · rintro rfl; exact ⟨hv, rfl⟩
    simp [prob, this]
  unfold entropy
  rw [Finset.sum_congr rfl (fun y hy => by rw [hprob y hy])]
  rw [Finset.sum_const, Finset.card_image_of_injOn h, card_signs, nsmul_eq_mul]
  rw [one_div, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  push_cast
  field_simp

theorem inj_of_det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (hM : M.det ≠ 0) :
    Function.Injective M.mulVec := by
  intro v w hvw
  have h0 : M.mulVec (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
  have h1 : (M.adjugate * M).mulVec (v - w) = 0 := by
    rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  have := (smul_eq_zero.mp h1).resolve_left hM
  exact sub_eq_zero.mp this

def M5 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 1, 1, -1, -1; 1, 1, -1, 1, -1; 1, -1, 1, 1, -1; 1, -1, -1, -1, 1; -1, 1, 1, 1, -1]

theorem M5_sign : IsSign M5 := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [M5]

theorem M5_det : M5.det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨![1, 1, 1, 1, 2], by decide, by decide⟩

theorem M5_inj : Set.InjOn M5.mulVec (signs 5 : Set (Fin 5 → ℤ)) := by
  intro v hv w hw h
  have hv' : ∀ i, v i = -1 ∨ v i = 1 := by
    intro i; have := Fintype.mem_piFinset.mp (Finset.mem_coe.mp hv) i; simpa using this
  have hw' : ∀ i, w i = -1 ∨ w i = 1 := by
    intro i; have := Fintype.mem_piFinset.mp (Finset.mem_coe.mp hw) i; simpa using this
  have e : ∀ k, M5.mulVec v k = M5.mulVec w k := fun k => congrFun h k
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  have e4 := e 4
  simp [M5, Matrix.mulVec, dotProduct, Fin.sum_univ_five] at e0 e1 e2 e3 e4
  have a0 := hv' 0; have a1 := hv' 1; have a2 := hv' 2; have a3 := hv' 3; have a4 := hv' 4
  have b0 := hw' 0; have b1 := hw' 1; have b2 := hw' 2; have b3 := hw' 3; have b4 := hw' 4
  funext i
  fin_cases i <;> simp <;> omega

end OMA.X_mo_227711

open OMA.X_mo_227711 in
theorem OMA.solution : type_of% @OMA.S_mo_227711.main :=
  ⟨fun n M _ hM => entropy_of_injOn M (fun v _ w _ h => inj_of_det M hM h),
   M5, M5_sign, M5_det, by rw [entropy_of_injOn M5 M5_inj]; norm_num⟩
