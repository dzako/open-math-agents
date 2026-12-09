import OMAStatements.S_mo_486625
import Mathlib

open Matrix

namespace SN486

abbrev Idx (l : ℕ) := Fin l → Fin 2

noncomputable def T {l : ℕ} (F : Fin l → Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Idx l) (Idx l) ℝ :=
  Matrix.of fun i j => ∏ k, F k (i k) (j k)

lemma T_mul {l : ℕ} (F G : Fin l → Matrix (Fin 2) (Fin 2) ℝ) :
    T F * T G = T (fun k => F k * G k) := by
  ext i j
  simp only [T, Matrix.mul_apply, Matrix.of_apply]
  have h : ∏ k, ∑ a, F k (i k) a * G k a (j k) =
      ∑ m : Idx l, ∏ k, (F k (i k) (m k) * G k (m k) (j k)) :=
    Fintype.prod_sum (fun k a => F k (i k) a * G k a (j k))
  rw [h]
  simp [Finset.prod_mul_distrib]

lemma T_transpose {l : ℕ} (F : Fin l → Matrix (Fin 2) (Fin 2) ℝ) :
    (T F)ᵀ = T (fun k => (F k)ᵀ) := by
  ext i j
  simp [T]

lemma T_one {l : ℕ} : T (fun _ : Fin l => (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [T]
  · have : ∃ k, i k ≠ j k := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    obtain ⟨k, hk⟩ := this
    simp only [T, Matrix.of_apply]
    rw [Matrix.one_apply_ne h]
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    simp [Matrix.one_apply_ne hk]

lemma T_smul {l : ℕ} (c : Fin l → ℝ) (F : Fin l → Matrix (Fin 2) (Fin 2) ℝ) :
    T (fun k => c k • F k) = (∏ k, c k) • T F := by
  ext i j
  simp [T, Finset.prod_mul_distrib]

lemma T_smul_one {l : ℕ} (c : Fin l → ℝ) :
    T (fun k => c k • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = (∏ k, c k) • (1 : Matrix (Idx l) (Idx l) ℝ) := by
  rw [T_smul, T_one]

def J2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

lemma J2_mul : J2 * J2 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [J2, Matrix.mul_apply, Fin.sum_univ_two]

lemma J2_transpose : J2ᵀ = -J2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [J2]

noncomputable def Fj {l : ℕ} : Fin l → Matrix (Fin 2) (Fin 2) ℝ :=
  fun k => if k.val < 3 then J2 else 1

noncomputable def Jt (l : ℕ) : Matrix (Idx l) (Idx l) ℝ := T (Fj (l := l))

lemma prod_sign {l : ℕ} (hl : 3 ≤ l) :
    ∏ k : Fin l, (if k.val < 3 then (-1 : ℝ) else 1) = -1 := by
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 3 := ⟨l - 3, by omega⟩
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
  have h3 : ∀ x : Fin n, ¬ ((x : ℕ) + 1 + 1 + 1 < 3) := by
    intro x; omega
  have h2 : 2 % (n + 3) = 2 := Nat.mod_eq_of_lt (by omega)
  simp [h2, h3]

lemma Jt_mul {l : ℕ} (hl : 3 ≤ l) : Jt l * Jt l = -1 := by
  unfold Jt
  rw [T_mul]
  have : (fun k : Fin l => Fj k * Fj k) =
      fun k => (if k.val < 3 then (-1 : ℝ) else 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    funext k
    unfold Fj
    split_ifs
    · rw [J2_mul]; simp
    · simp
  rw [this, T_smul_one, prod_sign hl]
  simp

lemma Jt_transpose {l : ℕ} (hl : 3 ≤ l) : (Jt l)ᵀ = -Jt l := by
  unfold Jt
  rw [T_transpose]
  have : (fun k : Fin l => (Fj k)ᵀ) =
      fun k => (if k.val < 3 then (-1 : ℝ) else 1) • Fj k := by
    funext k
    unfold Fj
    split_ifs
    · rw [J2_transpose]; simp
    · simp
  rw [this, T_smul, prod_sign hl]
  simp

noncomputable def R {l : ℕ} (t : ℝ) : Matrix (Idx l) (Idx l) ℝ :=
  Real.cos t • (1 : Matrix (Idx l) (Idx l) ℝ) + Real.sin t • Jt l

lemma R_mul_transpose {l : ℕ} (hl : 3 ≤ l) (t : ℝ) : R t * (R t)ᵀ = (1 : Matrix (Idx l) (Idx l) ℝ) := by
  have h1 := Jt_mul hl
  have h2 := Jt_transpose hl
  unfold R
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, h2, Matrix.transpose_one]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_neg, smul_neg, one_mul, mul_one,
    smul_smul, h1]
  have := Real.sin_sq_add_cos_sq t
  match_scalars <;> nlinarith

lemma det_one_of_path {n : Type*} [Fintype n] [DecidableEq n] (M : ℝ → Matrix n n ℝ)
    (hc : Continuous M) (ho : ∀ t, M t * (M t)ᵀ = 1) (h0 : M 0 = 1) (t : ℝ) : (M t).det = 1 := by
  have hp : Continuous fun s => (M s).det := hc.matrix_det
  have hsq : ∀ s, (M s).det * (M s).det = 1 := by
    intro s
    have := congrArg Matrix.det (ho s)
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  by_contra hne
  have hneg : (M t).det = -1 := by
    have := hsq t
    have : ((M t).det - 1) * ((M t).det + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (by linarith) hne
    · linarith
  have h00 : (M 0).det = 1 := by rw [h0]; simp
  have hmem : (0 : ℝ) ∈ Set.uIcc ((M 0).det) ((M t).det) := by
    rw [h00, hneg]; simp [Set.mem_uIcc]
  obtain ⟨s, _, hs⟩ := intermediate_value_uIcc (a := 0) (b := t) hp.continuousOn hmem
  have := hsq s
  simp only at hs
  rw [hs] at this
  norm_num at this


lemma comm_J2 {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    A * J2 = J2 * A := by
  have h := Matrix.mem_specialOrthogonalGroup_fin_two_iff.1 hA
  obtain ⟨h1, h2, _⟩ := h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J2, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

lemma T_comm_Jt {l : ℕ} (A : Fin l → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : ∀ k, A k ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) : T A * Jt l = Jt l * T A := by
  unfold Jt
  rw [T_mul, T_mul]
  congr 1
  funext k
  unfold Fj
  split_ifs
  · exact comm_J2 (hA k)
  · simp

lemma T_comm_R {l : ℕ} (A : Fin l → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : ∀ k, A k ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) (t : ℝ) :
    T A * R t = R t * T A := by
  unfold R
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, T_comm_Jt A hA]

lemma R_continuous {l : ℕ} : Continuous (R (l := l)) := by
  unfold R
  fun_prop

lemma R_zero {l : ℕ} : R (l := l) 0 = 1 := by
  simp [R]

lemma R_det {l : ℕ} (hl : 3 ≤ l) (t : ℝ) : (R (l := l) t).det = 1 :=
  det_one_of_path R R_continuous (R_mul_transpose hl) R_zero t

lemma R_mem {l : ℕ} (hl : 3 ≤ l) (t : ℝ) :
    R (l := l) t ∈ Matrix.specialOrthogonalGroup (Idx l) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  exact ⟨R_mul_transpose hl t, R_det hl t⟩

lemma R_not_T {l : ℕ} (hl : 3 ≤ l) (A : Fin l → Matrix (Fin 2) (Fin 2) ℝ) :
    R (l := l) (Real.pi / 4) ≠ T A := by
  intro hR
  set t := Real.pi / 4 with ht
  have hcos : Real.cos t ≠ 0 := by
    apply ne_of_gt; apply Real.cos_pos_of_mem_Ioo; constructor <;> linarith [Real.pi_pos]
  have hsin : Real.sin t ≠ 0 := by
    apply ne_of_gt; apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [Real.pi_pos]
  let k0 : Fin l := ⟨0, by omega⟩
  let k1 : Fin l := ⟨1, by omega⟩
  let z : Idx l := fun _ => 0
  let e0 : Idx l := fun k => if k.val = 0 then 1 else 0
  let e012 : Idx l := fun k => if k.val < 3 then 1 else 0
  have e1 : ∀ i j, R (l := l) t i j = Real.cos t * (1 : Matrix (Idx l) (Idx l) ℝ) i j + Real.sin t * Jt l i j := by
    intro i j; simp [R]
  have hzz : R (l := l) t z z = Real.cos t := by
    rw [e1]
    have : Jt l z z = 0 := by
      unfold Jt T
      simp only [Matrix.of_apply]
      apply Finset.prod_eq_zero (Finset.mem_univ k0)
      simp [Fj, J2, k0, z]
    simp [this]
  have hze0 : R (l := l) t z e0 = 0 := by
    rw [e1]
    have : Jt l z e0 = 0 := by
      unfold Jt T
      simp only [Matrix.of_apply]
      apply Finset.prod_eq_zero (Finset.mem_univ k1)
      simp [Fj, J2, k1, z, e0]
    have h2 : (1 : Matrix (Idx l) (Idx l) ℝ) z e0 = 0 := by
      apply Matrix.one_apply_ne
      intro h
      have := congrFun h k0
      simp [z, e0, k0] at this
    simp [this, h2]
  have hze012 : R (l := l) t z e012 ≠ 0 := by
    rw [e1]
    have h2 : (1 : Matrix (Idx l) (Idx l) ℝ) z e012 = 0 := by
      apply Matrix.one_apply_ne
      intro h
      have := congrFun h k0
      simp [z, e012, k0] at this
    have : Jt l z e012 ≠ 0 := by
      unfold Jt T
      simp only [Matrix.of_apply]
      rw [Finset.prod_ne_zero_iff]
      intro k _
      by_cases hk : k.val < 3
      · simp [Fj, J2, hk, z, e012]
      · have h3 : e012 k = 0 := by simp [e012, hk]
        have hz : z k = 0 := rfl
        show Fj k (z k) (e012 k) ≠ 0
        rw [h3, hz]
        simp [Fj, hk]
    rw [h2]
    simp [hsin, this]
  rw [hR] at hzz hze0 hze012
  simp only [T, Matrix.of_apply] at hzz hze0 hze012
  have hne : ∀ k, A k 0 0 ≠ 0 := by
    intro k hk
    apply hcos
    rw [← hzz]
    exact Finset.prod_eq_zero (Finset.mem_univ k) hk
  have h01 : A k0 0 1 = 0 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0)] at hze0
    have hrest : ∏ x ∈ Finset.univ.erase k0, A x (z x) (e0 x) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro k hk
      have hk0 : k.val ≠ 0 := by
        intro h; apply (Finset.mem_erase.1 hk).1; exact Fin.ext h
      simp [z, e0, hk0, hne k]
    have hfirst : A k0 (z k0) (e0 k0) = 0 := by
      rcases mul_eq_zero.1 hze0 with h | h
      · exact h
      · exact absurd h hrest
    simpa [z, e0, k0] using hfirst
  apply hze012
  rw [← hR] at *
  exact Finset.prod_eq_zero (Finset.mem_univ k0) (by simpa [z, e012, k0] using h01)


noncomputable def Rot (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

lemma Rot_mem (θ : ℝ) : Rot θ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  unfold Rot
  rw [Matrix.of_mem_specialOrthogonalGroup_fin_two_iff]
  refine ⟨rfl, by ring, ?_⟩
  nlinarith [Real.sin_sq_add_cos_sq θ]

lemma Rot_zero : Rot 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Rot]

lemma Rot_cont (a b : Fin 2) : Continuous fun θ => Rot θ a b := by
  fin_cases a <;> fin_cases b <;> simp [Rot] <;> fun_prop

lemma SO2_mul_transpose {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) : A * Aᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).1 (Matrix.mem_specialOrthogonalGroup_iff.1 hA).1

noncomputable def Aθ (l : ℕ) (θ : ℝ) : Fin l → Matrix (Fin 2) (Fin 2) ℝ :=
  fun k => if k.val = 0 then Rot θ else 1

lemma Aθ_mem (l : ℕ) (θ : ℝ) (k : Fin l) : Aθ l θ k ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  unfold Aθ
  split_ifs
  · exact Rot_mem θ
  · exact one_mem _

lemma Mθ_ortho {l : ℕ} (θ : ℝ) : T (Aθ l θ) * (T (Aθ l θ))ᵀ = 1 := by
  rw [T_transpose, T_mul]
  have : (fun k => Aθ l θ k * (Aθ l θ k)ᵀ) = fun _ : Fin l => (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    funext fun k => SO2_mul_transpose (Aθ_mem l θ k)
  rw [this, T_one]

lemma Mθ_cont {l : ℕ} : Continuous fun θ : ℝ => T (Aθ l θ) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [T, Matrix.of_apply]
  refine continuous_finset_prod _ fun k _ => ?_
  by_cases hk : k.val = 0
  · simp only [Aθ, hk, if_true]; exact Rot_cont _ _
  · simp only [Aθ, hk, if_false]; exact continuous_const

lemma Mθ_det {l : ℕ} (θ : ℝ) : (T (Aθ l θ)).det = 1 := by
  refine det_one_of_path (fun θ => T (Aθ l θ)) Mθ_cont Mθ_ortho ?_ θ
  have : Aθ l 0 = fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    funext k; simp [Aθ, Rot_zero]
  simp only [this, T_one]

lemma Mθ_mem {l : ℕ} (θ : ℝ) : T (Aθ l θ) ∈ Matrix.specialOrthogonalGroup (Idx l) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  exact ⟨Mθ_ortho θ, Mθ_det θ⟩

lemma not_normal_aux {l : ℕ} (hl : 3 ≤ l) (θ : ℝ) (hc : Real.cos θ ≠ 0) (hs : Real.sin θ ≠ 0)
    (σ : Equiv.Perm (Idx l))
    (hσz : σ (fun _ => 0) = fun _ => 0)
    (hσu : σ (fun k => if k.val = 1 then 1 else 0) = fun k => if k.val = 1 then 1 else 0)
    (hσw : σ (fun k => if k.val ≤ 1 then 1 else 0) = fun k => if k.val = 0 then 1 else 0)
    (B : Fin l → Matrix (Fin 2) (Fin 2) ℝ)
    (hB : ∀ a b : Idx l, T (Aθ l θ) (σ a) (σ b) = ∏ k, B k (a k) (b k)) : False := by
  let k0 : Fin l := ⟨0, by omega⟩
  let k1 : Fin l := ⟨1, by omega⟩
  let z : Idx l := fun _ => 0
  let u : Idx l := fun k => if k.val = 1 then 1 else 0
  let w : Idx l := fun k => if k.val ≤ 1 then 1 else 0
  let v : Idx l := fun k => if k.val = 0 then 1 else 0
  have hk01 : k0 ≠ k1 := by intro h; have := congrArg Fin.val h; simp [k0, k1] at this
  -- general form of entries of T (Aθ l θ) at (z, d)
  have key : ∀ d : Idx l, T (Aθ l θ) z d =
      Rot θ 0 (d k0) * ∏ k ∈ Finset.univ.erase k0, (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (d k) := by
    intro d
    simp only [T, Matrix.of_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0)]
    have hh : ∏ k ∈ Finset.univ.erase k0, Aθ l θ k (z k) (d k) =
        ∏ k ∈ Finset.univ.erase k0, (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (d k) := by
      apply Finset.prod_congr rfl
      intro k hk
      have hk0 : k.val ≠ 0 := by
        intro h; apply (Finset.mem_erase.1 hk).1; exact Fin.ext h
      simp [Aθ, hk0, z]
    rw [hh]
    simp [Aθ, k0, z]
  have hE1 : T (Aθ l θ) z z = Real.cos θ := by
    rw [key]
    have : ∏ k ∈ Finset.univ.erase k0, (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ((fun _ : Fin l => (0 : Fin 2)) k) = 1 := by
      apply Finset.prod_eq_one; intro k _; simp
    simp only [z] at this ⊢
    rw [this]; simp [Rot]
  have hE3 : T (Aθ l θ) z v = -Real.sin θ := by
    rw [key]
    have : ∏ k ∈ Finset.univ.erase k0, (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (v k) = 1 := by
      apply Finset.prod_eq_one
      intro k hk
      have hk0 : k.val ≠ 0 := by
        intro h; apply (Finset.mem_erase.1 hk).1; exact Fin.ext h
      have hv : v k = 0 := by simp [v, hk0]
      rw [hv]; simp
    rw [this]; simp [Rot, v, k0]
  have hE2 : T (Aθ l θ) z u = 0 := by
    simp only [T, Matrix.of_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ k1)
    have : k1.val ≠ 0 := by simp [k1]
    simp [Aθ, this, z, u, k1]
  -- translate to B
  have h1 : ∏ k, B k (z k) (z k) = Real.cos θ := by
    rw [← hB z z, hσz, hE1]
  have h2 : ∏ k, B k (z k) (u k) = 0 := by
    rw [← hB z u, hσz, hσu, hE2]
  have h3 : ∏ k, B k (z k) (w k) = -Real.sin θ := by
    rw [← hB z w, hσz, hσw, hE3]
  have hne : ∀ k, B k 0 0 ≠ 0 := by
    intro k hk
    apply hc
    rw [← h1]
    exact Finset.prod_eq_zero (Finset.mem_univ k) hk
  have h01 : B k1 0 1 = 0 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k1)] at h2
    have hrest : ∏ x ∈ Finset.univ.erase k1, B x (z x) (u x) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro k hk
      have hk1 : k.val ≠ 1 := by
        intro h; apply (Finset.mem_erase.1 hk).1; exact Fin.ext h
      simp [z, u, hk1, hne k]
    have hfirst : B k1 (z k1) (u k1) = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact h
      · exact absurd h hrest
    simpa [z, u, k1] using hfirst
  have : ∏ k, B k (z k) (w k) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ k1) (by simpa [z, w, k1] using h01)
  rw [this] at h3
  apply hs
  linarith

abbrev SOG (l : ℕ) := Matrix.specialOrthogonalGroup (Fin l → Fin 2) ℝ

lemma coe_inv_SOG {l : ℕ} (x : SOG l) :
    ((x⁻¹ : SOG l) : Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ) = (x : Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ)ᵀ := by
  show star (x : Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ) = _
  simp [Matrix.star_eq_conjTranspose]

lemma perm_conj_entry {l : ℕ} (σ : Equiv.Perm (Idx l)) (M : Matrix (Idx l) (Idx l) ℝ) (a b : Idx l) :
    (σ.permMatrix ℝ * M * (σ.permMatrix ℝ)ᵀ) a b = M (σ a) (σ b) := by
  rw [Matrix.transpose_permMatrix]
  simp [Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Finset.sum_ite_eq, Finset.sum_ite_eq', Equiv.Perm.inv_def, Equiv.symm_apply_eq]

lemma perm_orth {n : Type*} [Fintype n] [DecidableEq n] (σ : Equiv.Perm n) :
    σ.permMatrix ℝ * (σ.permMatrix ℝ)ᵀ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul]
  simp

lemma not_normal {l : ℕ} (hl : 3 ≤ l) :
    ∃ x g : SOG l, g ∈ OMA.S_mo_486625.tensorSO2Set l ∧
      x * g * x⁻¹ ∉ OMA.S_mo_486625.tensorSO2Set l := by
  have hc : Real.cos (Real.pi / 4) ≠ 0 := by
    apply ne_of_gt; apply Real.cos_pos_of_mem_Ioo; constructor <;> linarith [Real.pi_pos]
  have hs : Real.sin (Real.pi / 4) ≠ 0 := by
    apply ne_of_gt; apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [Real.pi_pos]
  let k0 : Fin l := ⟨0, by omega⟩
  let k1 : Fin l := ⟨1, by omega⟩
  let k2 : Fin l := ⟨2, by omega⟩
  let z : Idx l := fun _ => 0
  let u : Idx l := fun k => if k.val = 1 then 1 else 0
  let w : Idx l := fun k => if k.val ≤ 1 then 1 else 0
  let v : Idx l := fun k => if k.val = 0 then 1 else 0
  let m : Idx l := fun k => if k.val = 2 then 1 else 0
  have hzv : z ≠ v := by intro h; have := congrFun h k0; simp [z, v, k0] at this
  have hzm : z ≠ m := by intro h; have := congrFun h k2; simp [z, m, k2] at this
  have hzw : z ≠ w := by intro h; have := congrFun h k0; simp [z, w, k0] at this
  have huv : u ≠ v := by intro h; have := congrFun h k0; simp [u, v, k0] at this
  have hum : u ≠ m := by intro h; have := congrFun h k2; simp [u, m, k2] at this
  have huw : u ≠ w := by intro h; have := congrFun h k0; simp [u, w, k0] at this
  have hwm : w ≠ m := by intro h; have := congrFun h k0; simp [w, m, k0] at this
  have hvm : v ≠ m := by intro h; have := congrFun h k0; simp [v, m, k0] at this
  have hwv : w ≠ v := by intro h; have := congrFun h k1; simp [w, v, k1] at this
  let σ : Equiv.Perm (Idx l) := Equiv.swap w v * Equiv.swap v m
  have hσz : σ z = z := by
    show Equiv.swap w v (Equiv.swap v m z) = z
    rw [Equiv.swap_apply_of_ne_of_ne hzv hzm, Equiv.swap_apply_of_ne_of_ne hzw hzv]
  have hσu : σ u = u := by
    show Equiv.swap w v (Equiv.swap v m u) = u
    rw [Equiv.swap_apply_of_ne_of_ne huv hum, Equiv.swap_apply_of_ne_of_ne huw huv]
  have hσw : σ w = v := by
    show Equiv.swap w v (Equiv.swap v m w) = v
    rw [Equiv.swap_apply_of_ne_of_ne hwv hwm, Equiv.swap_apply_left]
  have hsign : Equiv.Perm.sign σ = 1 := by
    simp [σ, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hwv, Equiv.Perm.sign_swap hvm]
  have hxmem : σ.permMatrix ℝ ∈ Matrix.specialOrthogonalGroup (Idx l) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · exact perm_orth σ
    · simp [Matrix.det_permutation, hsign]
  let x : SOG l := ⟨σ.permMatrix ℝ, hxmem⟩
  let g : SOG l := ⟨T (Aθ l (Real.pi / 4)), Mθ_mem _⟩
  refine ⟨x, g, ⟨fun k => ⟨Aθ l (Real.pi / 4) k, Aθ_mem l _ k⟩, rfl⟩, ?_⟩
  rintro ⟨B, hB⟩
  refine not_normal_aux hl (Real.pi / 4) hc hs σ hσz hσu hσw (fun k => (B k : Matrix (Fin 2) (Fin 2) ℝ)) ?_
  intro a b
  have h1 := congrFun (congrFun hB a) b
  have hent : ((x * g * x⁻¹ : SOG l) : Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ) a b =
      T (Aθ l (Real.pi / 4)) (σ a) (σ b) := by
    have : ((x * g * x⁻¹ : SOG l) : Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ) =
        σ.permMatrix ℝ * T (Aθ l (Real.pi / 4)) * (σ.permMatrix ℝ)ᵀ := by
      simp only [Submonoid.coe_mul, coe_inv_SOG]
      rfl
    rw [this, perm_conj_entry]
  rw [hent] at h1
  simpa using h1

lemma cont_inv_SOG (l : ℕ) : Continuous (fun x : SOG l => x⁻¹) := by
  refine continuous_induced_rng.2 ?_
  have : (Subtype.val ∘ fun x : SOG l => x⁻¹) =
      fun x : SOG l => (x : Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ)ᵀ := funext coe_inv_SOG
  rw [this]
  exact continuous_subtype_val.matrix_transpose

noncomputable def Rso {l : ℕ} (hl : 3 ≤ l) (t : ℝ) : SOG l := ⟨R t, R_mem hl t⟩

end SN486

open SN486 OMA.S_mo_486625 in
theorem OMA.solution : type_of% @OMA.S_mo_486625.main := by
  intro l hl
  rintro ⟨H, hHc, hHtop, hmax, hcomp⟩
  have hGpre : IsPreconnected (tensorSO2Set l) := by
    rw [← hcomp]; exact isPreconnected_connectedComponentIn
  have hGH : tensorSO2Set l ⊆ (H : Set (SOG l)) := by
    rw [← hcomp]; exact connectedComponentIn_subset _ _
  have h1G : (1 : SOG l) ∈ tensorSO2Set l := by
    rw [← hcomp]; exact mem_connectedComponentIn (one_mem H)
  have hGcl : IsClosed (tensorSO2Set l) := by
    have h1 : IsPreconnected (closure (tensorSO2Set l)) := hGpre.closure
    have h2 : closure (tensorSO2Set l) ⊆ (H : Set _) := closure_minimal hGH hHc
    have h3 : (1 : SOG l) ∈ closure (tensorSO2Set l) := subset_closure h1G
    have h5 := h1.subset_connectedComponentIn h3 h2
    rw [hcomp] at h5
    exact closure_subset_iff_isClosed.1 h5
  let K : Subgroup (SOG l) :=
    { carrier := {x | ∀ g ∈ tensorSO2Set l,
        x * g * x⁻¹ ∈ tensorSO2Set l ∧ x⁻¹ * g * x ∈ tensorSO2Set l}
      mul_mem' := by
        intro a b ha hb g hg
        refine ⟨?_, ?_⟩
        · have h2 := (ha _ (hb g hg).1).1
          simpa [mul_assoc, _root_.mul_inv_rev] using h2
        · have h2 := (hb _ (ha g hg).2).2
          simpa [mul_assoc, _root_.mul_inv_rev] using h2
      one_mem' := by intro g hg; simpa using hg
      inv_mem' := by
        intro x hx g hg
        have := hx g hg
        exact ⟨by simpa using this.2, by simpa using this.1⟩ }
  have hKcl : IsClosed (K : Set (SOG l)) := by
    have : (K : Set (SOG l)) = ⋂ g ∈ tensorSO2Set l,
        ({x : SOG l | x * g * x⁻¹ ∈ tensorSO2Set l} ∩ {x : SOG l | x⁻¹ * g * x ∈ tensorSO2Set l}) := by
      ext x
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_setOf_eq]
      rfl
    rw [this]
    refine isClosed_biInter fun g _ => ?_
    refine IsClosed.inter ?_ ?_
    · exact hGcl.preimage ((continuous_id.mul continuous_const).mul (cont_inv_SOG l))
    · exact hGcl.preimage (((cont_inv_SOG l).mul continuous_const).mul continuous_id)
  have hconj : ∀ h ∈ H, ∀ g ∈ tensorSO2Set l, h * g * h⁻¹ ∈ tensorSO2Set l := by
    intro h hh g hg
    have hc : Continuous (fun y : SOG l => h * y * h⁻¹) :=
      (continuous_const.mul continuous_id).mul continuous_const
    have hpre : IsPreconnected ((fun y : SOG l => h * y * h⁻¹) '' tensorSO2Set l) :=
      hGpre.image _ hc.continuousOn
    have hsub : (fun y : SOG l => h * y * h⁻¹) '' tensorSO2Set l ⊆ (H : Set (SOG l)) := by
      rintro _ ⟨y, hy, rfl⟩
      exact H.mul_mem (H.mul_mem hh (hGH hy)) (H.inv_mem hh)
    have h1mem : (1 : SOG l) ∈ (fun y : SOG l => h * y * h⁻¹) '' tensorSO2Set l :=
      ⟨1, h1G, by simp⟩
    have := hpre.subset_connectedComponentIn h1mem hsub
    rw [hcomp] at this
    exact this ⟨g, hg, rfl⟩
  have hHK : H ≤ K := by
    intro h hh g hg
    exact ⟨hconj h hh g hg, by simpa using hconj h⁻¹ (H.inv_mem hh) g hg⟩
  rcases hmax K hKcl hHK with hKH | hKtop
  · have hR : ∀ t, Rso (by omega : 3 ≤ l) t ∈ H := by
      intro t
      rw [← hKH]
      intro g hg
      obtain ⟨A, hA⟩ := hg
      have hcomm : Rso (by omega : 3 ≤ l) t * g = g * Rso (by omega : 3 ≤ l) t := by
        apply Subtype.ext
        have := T_comm_R (fun k => (A k : Matrix (Fin 2) (Fin 2) ℝ)) (fun k => (A k).2) t
        simp only [Rso, Submonoid.coe_mul, hA]
        exact this.symm
      have e1 : Rso (by omega : 3 ≤ l) t * g * (Rso (by omega : 3 ≤ l) t)⁻¹ = g := by
        rw [hcomm]; simp
      have e2 : (Rso (by omega : 3 ≤ l) t)⁻¹ * g * Rso (by omega : 3 ≤ l) t = g := by
        rw [mul_assoc, ← hcomm, ← mul_assoc]
        simp
      refine ⟨?_, ?_⟩
      · rw [e1]; exact ⟨A, hA⟩
      · rw [e2]; exact ⟨A, hA⟩
    have hcont : Continuous (fun t => Rso (by omega : 3 ≤ l) t) :=
      Continuous.subtype_mk R_continuous _
    have hpre : IsPreconnected (Set.range (fun t => Rso (by omega : 3 ≤ l) t)) :=
      isPreconnected_range hcont
    have hsub : Set.range (fun t => Rso (by omega : 3 ≤ l) t) ⊆ (H : Set (SOG l)) := by
      rintro _ ⟨t, rfl⟩; exact hR t
    have h1mem : (1 : SOG l) ∈ Set.range (fun t => Rso (by omega : 3 ≤ l) t) :=
      ⟨0, Subtype.ext R_zero⟩
    have := hpre.subset_connectedComponentIn h1mem hsub
    rw [hcomp] at this
    obtain ⟨A, hA⟩ := this ⟨Real.pi / 4, rfl⟩
    exact R_not_T (by omega : 3 ≤ l) (fun k => (A k : Matrix (Fin 2) (Fin 2) ℝ)) hA
  · obtain ⟨x, g, hg, hn⟩ := not_normal (by omega : 3 ≤ l)
    have hx : x ∈ K := by rw [hKtop]; exact Subgroup.mem_top x
    exact hn (hx g hg).1
