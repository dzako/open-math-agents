import OMAStatements.S_mo_311111
import Mathlib

namespace OMA.P_mo_311111

open Quaternion

noncomputable section

abbrev H := Quaternion ℝ


def qi : H := ⟨0, 1, 0, 0⟩
def qj : H := ⟨0, 0, 1, 0⟩
def qk : H := ⟨0, 0, 0, 1⟩

lemma qi_re : qi.re = 0 := rfl
lemma qi_imI : qi.imI = 1 := rfl
lemma qi_imJ : qi.imJ = 0 := rfl
lemma qi_imK : qi.imK = 0 := rfl
lemma qj_re : qj.re = 0 := rfl
lemma qj_imI : qj.imI = 0 := rfl
lemma qj_imJ : qj.imJ = 1 := rfl
lemma qj_imK : qj.imK = 0 := rfl
lemma qk_re : qk.re = 0 := rfl
lemma qk_imI : qk.imI = 0 := rfl
lemma qk_imJ : qk.imJ = 0 := rfl
lemma qk_imK : qk.imK = 1 := rfl

/-- Pairs of orthonormal pure quaternions, written algebraically. -/
def FrameSet : Set (H × H) :=
  {p | p.1 * p.1 = -1 ∧ p.2 * p.2 = -1 ∧ p.1 * p.2 + p.2 * p.1 = 0}

abbrev S3 := Metric.sphere (0 : H) 1

lemma norm_S3 (q : S3) : ‖(q : H)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2

lemma normSq_S3 (q : S3) : normSq (q : H) = 1 := by
  rw [normSq_eq_norm_mul_self, norm_S3]; norm_num

lemma star_mul_S3 (q : S3) : star (q : H) * q = 1 := by
  rw [star_mul_self, normSq_S3]; simp

lemma mul_star_S3 (q : S3) : (q : H) * star (q : H) = 1 := by
  rw [self_mul_star, normSq_S3]; simp

lemma inv_S3 (q : S3) : ((q : H))⁻¹ = star (q : H) :=
  inv_eq_of_mul_eq_one_right (mul_star_S3 q)

lemma qj_sq : qj * qj = -1 := by ext <;> simp [qj_re, qj_imI, qj_imJ, qj_imK]
lemma qk_sq : qk * qk = -1 := by ext <;> simp [qk_re, qk_imI, qk_imJ, qk_imK]
lemma qjk : qj * qk + qk * qj = 0 := by ext <;> simp [qj_re, qj_imI, qj_imJ, qj_imK, qk_re, qk_imI, qk_imJ, qk_imK]

def rotFun (q : H) : H × H := (q * qj * star q, q * qk * star q)

lemma conj_sq (q x : H) (hq : star q * q = 1) (hx : x * x = -1) :
    q * x * star q * (q * x * star q) = -(q * star q) := by
  have e : q * x * star q * (q * x * star q) = q * (x * (star q * q) * x) * star q := by
    noncomm_ring
  rw [e, hq, mul_one, hx]; noncomm_ring

lemma conj_anti (q x y : H) (hq : star q * q = 1) (hxy : x * y + y * x = 0) :
    q * x * star q * (q * y * star q) + q * y * star q * (q * x * star q) = 0 := by
  have e : q * x * star q * (q * y * star q) + q * y * star q * (q * x * star q)
      = q * (x * (star q * q) * y + y * (star q * q) * x) * star q := by noncomm_ring
  rw [e, hq, mul_one, mul_one, hxy]; simp

lemma rotFun_mem (q : S3) : rotFun q ∈ FrameSet := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [rotFun]; rw [conj_sq _ _ (star_mul_S3 q) qj_sq, mul_star_S3]
  · simp only [rotFun]; rw [conj_sq _ _ (star_mul_S3 q) qk_sq, mul_star_S3]
  · simp only [rotFun]; exact conj_anti _ _ _ (star_mul_S3 q) qjk

def rot (q : S3) : FrameSet := ⟨rotFun q, rotFun_mem q⟩

lemma continuous_rot : Continuous rot := by
  apply Continuous.subtype_mk
  unfold rotFun
  have h1 : Continuous (fun q : S3 => (q : H)) := continuous_subtype_val
  have h2 : Continuous (fun q : S3 => star (q : H)) := continuous_star.comp h1
  exact ((h1.mul continuous_const).mul h2).prodMk ((h1.mul continuous_const).mul h2)

/-- The subgroup `{1, -1}`. -/
def G : Subgroup S3 where
  carrier := {x | (x : H) = 1 ∨ (x : H) = -1}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (ha | ha) (hb | hb) <;>
      simp only [Set.mem_ofPred_eq, Metric.unitSphere.coe_mul, ha, hb] <;> norm_num
  inv_mem' := by
    rintro a (ha | ha) <;> simp only [Set.mem_ofPred_eq, Metric.unitSphere.coe_inv, ha] <;> norm_num

lemma G_finite : (G : Set S3).Finite := by
  have h1 : (1 : H) ∈ Metric.sphere (0 : H) 1 := by simp
  have h2 : (-1 : H) ∈ Metric.sphere (0 : H) 1 := by simp
  apply Set.Finite.subset (Set.toFinite ({⟨1, h1⟩, ⟨-1, h2⟩} : Set S3))
  rintro x (hx | hx)
  · left; exact Subtype.ext hx
  · right; exact Subtype.ext hx

/-- A quaternion commuting with `j` and `k` is real. -/
lemma real_of_comm (p : H) (hj : p * qj = qj * p) (hk : p * qk = qk * p) :
    p = (p.re : H) := by
  have e1 := congrArg QuaternionAlgebra.imI hj
  have e2 := congrArg QuaternionAlgebra.imJ hj
  have e3 := congrArg QuaternionAlgebra.imK hj
  have e4 := congrArg QuaternionAlgebra.imI hk
  have e5 := congrArg QuaternionAlgebra.imJ hk
  have e6 := congrArg QuaternionAlgebra.imK hk
  simp [qj_re, qj_imI, qj_imJ, qj_imK, qk_re, qk_imI, qk_imJ, qk_imK] at e1 e2 e3 e4 e5 e6
  ext <;> simp <;> linarith

lemma rot_eq_iff {q₁ q₂ : S3} : rot q₁ = rot q₂ ↔ q₂ * q₁⁻¹ ∈ G := by
  constructor
  · intro h
    have h' := congrArg Subtype.val h
    simp only [rot, rotFun, Prod.mk.injEq] at h'
    obtain ⟨hj, hk⟩ := h'
    set p : H := star (q₁ : H) * q₂ with hp
    have s1 := star_mul_S3 q₁
    have s2 := star_mul_S3 q₂
    have m1 := mul_star_S3 q₁
    have pj : p * qj = qj * p := by
      have : star (q₁ : H) * ((q₁ : H) * qj * star (q₁ : H)) * q₂
          = star (q₁ : H) * ((q₂ : H) * qj * star (q₂ : H)) * q₂ := by rw [hj]
      have l : star (q₁ : H) * ((q₁ : H) * qj * star (q₁ : H)) * q₂
          = (star (q₁ : H) * q₁) * qj * (star (q₁ : H) * q₂) := by noncomm_ring
      have r : star (q₁ : H) * ((q₂ : H) * qj * star (q₂ : H)) * q₂
          = (star (q₁ : H) * q₂) * qj * (star (q₂ : H) * q₂) := by noncomm_ring
      rw [l, r, s1, s2, one_mul, mul_one] at this
      rw [hp]; exact this.symm
    have pk : p * qk = qk * p := by
      have : star (q₁ : H) * ((q₁ : H) * qk * star (q₁ : H)) * q₂
          = star (q₁ : H) * ((q₂ : H) * qk * star (q₂ : H)) * q₂ := by rw [hk]
      have l : star (q₁ : H) * ((q₁ : H) * qk * star (q₁ : H)) * q₂
          = (star (q₁ : H) * q₁) * qk * (star (q₁ : H) * q₂) := by noncomm_ring
      have r : star (q₁ : H) * ((q₂ : H) * qk * star (q₂ : H)) * q₂
          = (star (q₁ : H) * q₂) * qk * (star (q₂ : H) * q₂) := by noncomm_ring
      rw [l, r, s1, s2, one_mul, mul_one] at this
      rw [hp]; exact this.symm
    obtain ⟨a, preal⟩ : ∃ a : ℝ, p = (a : H) := ⟨p.re, real_of_comm p pj pk⟩
    have hn : normSq p = 1 := by
      rw [hp, normSq.map_mul, normSq_star, normSq_S3, normSq_S3]; norm_num
    rw [preal, normSq_coe] at hn
    have hpm : a = 1 ∨ a = -1 := by
      have : (a - 1) * (a + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    have key : ((q₂ * q₁⁻¹ : S3) : H) = (a : H) := by
      rw [Metric.unitSphere.coe_mul, Metric.unitSphere.coe_inv, inv_S3]
      have e : (q₂ : H) = q₁ * p := by
        rw [hp, ← mul_assoc, m1, one_mul]
      rw [e, preal, (coe_commutes a (q₁ : H)).symm, mul_assoc, m1, mul_one]
    show ((q₂ * q₁⁻¹ : S3) : H) = 1 ∨ ((q₂ * q₁⁻¹ : S3) : H) = -1
    rw [key]
    rcases hpm with h | h
    · left; rw [h]; simp
    · right; rw [h]; simp
  · intro h
    have e : (q₂ : H) = ((q₂ * q₁⁻¹ : S3) : H) * q₁ := by
      rw [Metric.unitSphere.coe_mul, Metric.unitSphere.coe_inv, mul_assoc,
        inv_mul_cancel₀ (ne_zero_of_mem_unit_sphere q₁), mul_one]
    apply Subtype.ext
    simp only [rot, rotFun]
    rcases h with h | h
    · rw [e, h, one_mul]
    · rw [e, h]; simp

/-- Conjugation taking one unit pure quaternion to another. -/
lemma half_turn (x y : H) (hx : x * x = -1) (hy : y * y = -1) (hne : y ≠ -x) :
    (1 - y * x) ≠ 0 ∧ (1 - y * x) * x = y * (1 - y * x) := by
  constructor
  · intro h
    have h1 : y * x = 1 := by
      have := sub_eq_zero.mp h; exact this.symm
    apply hne
    have : y * x * x = x := by rw [h1, one_mul]
    rw [mul_assoc, hx] at this
    have : -y = x := by simpa using this
    rw [← this, neg_neg]
  · have e1 : (1 - y * x) * x = x - y * (x * x) := by noncomm_ring
    have e2 : y * (1 - y * x) = y - (y * y) * x := by noncomm_ring
    rw [e1, e2, hx, hy]; noncomm_ring

lemma conj_inv_eq (p x y : H) (hp : p ≠ 0) (h : p * x = y * p) : p * x * p⁻¹ = y := by
  rw [h, mul_assoc, mul_inv_cancel₀ hp, mul_one]

lemma exists_conj (u v : H) (hu : u * u = -1) (hv : v * v = -1) (huv : u * v + v * u = 0) :
    ∃ p : H, p ≠ 0 ∧ p * qj = u * p ∧ p * qk = v * p := by
  -- step 1: p₁ * qj = u * p₁
  obtain ⟨p₁, hp₁, h₁⟩ : ∃ p₁ : H, p₁ ≠ 0 ∧ p₁ * qj = u * p₁ := by
    by_cases hc : u = -qj
    · refine ⟨qi, ?_, ?_⟩
      · intro h; have := congrArg QuaternionAlgebra.imI h; simp [qi_imI] at this
      · rw [hc]; ext <;> simp [qi_re, qi_imI, qi_imJ, qi_imK, qj_re, qj_imI, qj_imJ, qj_imK]
    · exact ⟨_, (half_turn qj u qj_sq hu hc).1, (half_turn qj u qj_sq hu hc).2⟩
  set w : H := p₁ * qk * p₁⁻¹ with hw
  have hu' : u = p₁ * qj * p₁⁻¹ := (conj_inv_eq p₁ qj u hp₁ h₁).symm
  have hww : w * w = -1 := by
    have e : w * w = p₁ * (qk * (p₁⁻¹ * p₁) * qk) * p₁⁻¹ := by rw [hw]; noncomm_ring
    rw [e, inv_mul_cancel₀ hp₁, mul_one, qk_sq]; simp [mul_inv_cancel₀ hp₁]
  have huw : u * w + w * u = 0 := by
    have e : u * w + w * u = p₁ * (qj * (p₁⁻¹ * p₁) * qk + qk * (p₁⁻¹ * p₁) * qj) * p₁⁻¹ := by
      rw [hw, hu']; noncomm_ring
    rw [e, inv_mul_cancel₀ hp₁, mul_one, mul_one, qjk]; simp
  have hp₁k : p₁ * qk = w * p₁ := by rw [hw, mul_assoc, inv_mul_cancel₀ hp₁, mul_one]
  -- step 2: p₂ fixes u and takes w to v
  obtain ⟨p₂, hp₂, h₂w, h₂u⟩ : ∃ p₂ : H, p₂ ≠ 0 ∧ p₂ * w = v * p₂ ∧ p₂ * u = u * p₂ := by
    by_cases hc : v = -w
    · refine ⟨u, ?_, ?_, rfl⟩
      · intro h; rw [h] at hu; simp at hu
      · rw [hc]; have := huw; rw [neg_mul]; exact eq_neg_of_add_eq_zero_left this
    · refine ⟨_, (half_turn w v hww hv hc).1, (half_turn w v hww hv hc).2, ?_⟩
      have e1 : (1 - v * w) * u = u - v * (w * u) := by noncomm_ring
      have e2 : u * (1 - v * w) = u - (u * v) * w := by noncomm_ring
      have hwu : w * u = -(u * w) := eq_neg_of_add_eq_zero_right huw
      have hvu : u * v = -(v * u) := eq_neg_of_add_eq_zero_left huv
      rw [e1, e2, hwu, hvu]; noncomm_ring
  refine ⟨p₂ * p₁, mul_ne_zero hp₂ hp₁, ?_, ?_⟩
  · rw [mul_assoc, h₁, ← mul_assoc, h₂u, mul_assoc]
  · rw [mul_assoc, hp₁k, ← mul_assoc, h₂w, mul_assoc]

lemma rot_surjective : Function.Surjective rot := by
  rintro ⟨⟨u, v⟩, hu, hv, huv⟩
  obtain ⟨p, hp, hpj, hpk⟩ := exists_conj u v hu hv huv
  have hnp : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  set c : ℝ := ‖p‖⁻¹ with hc
  have hc0 : c ≠ 0 := inv_ne_zero hnp
  have hmem : (c : H) * p ∈ Metric.sphere (0 : H) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_mul, norm_coe, hc, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hp)), inv_mul_cancel₀ hnp]
  refine ⟨⟨_, hmem⟩, ?_⟩
  have hinv : star ((c : H) * p) = ((c : H) * p)⁻¹ := (inv_S3 ⟨_, hmem⟩).symm
  have conj : ∀ x y : H, p * x = y * p → (c : H) * p * x * star ((c : H) * p) = y := by
    intro x y hxy
    rw [hinv, mul_inv_rev, ← conj_inv_eq p x y hp hxy]
    have hcH : (c : H) ≠ 0 := by
      intro h; apply hc0; have := congrArg QuaternionAlgebra.re h; simpa using this
    have hcc : (c : H) * (c : H)⁻¹ = 1 := mul_inv_cancel₀ hcH
    calc (c : H) * p * x * (p⁻¹ * (c : H)⁻¹) = (c : H) * (p * x * p⁻¹) * (c : H)⁻¹ := by
          noncomm_ring
      _ = (p * x * p⁻¹) * ((c : H) * (c : H)⁻¹) := by rw [coe_commutes]; noncomm_ring
      _ = p * x * p⁻¹ := by rw [hcc, mul_one]
  apply Subtype.ext
  simp only [rot, rotFun]
  rw [conj qj u hpj, conj qk v hpk]

lemma rot_isQuotientMap : Topology.IsQuotientMap rot :=
  Topology.IsQuotientMap.of_surjective_continuous rot_surjective continuous_rot

lemma rot_isCoveringMap : IsCoveringMap rot :=
  (rot_isQuotientMap.isQuotientCoveringMap_of_subgroup G G_finite.isDiscrete
    (fun {_ _} => rot_eq_iff)).isCoveringMap


/-! ## Frames from two independent pure quaternions -/

def fu (a : H) : H := (Real.sqrt (normSq a))⁻¹ • a
def fn (a b : H) : H := a * b - b * a
def fv (a b : H) : H :=
  (2 * Real.sqrt (normSq (fn a b) * normSq a))⁻¹ • (fn a b * a - a * fn a b)

lemma fn_re (a b : H) (ha : a.re = 0) (hb : b.re = 0) : (fn a b).re = 0 := by
  simp [fn, ha, hb]; ring

lemma fn_imI (a b : H) (ha : a.re = 0) (hb : b.re = 0) :
    (fn a b).imI = 2 * (a.imJ * b.imK - a.imK * b.imJ) := by
  simp [fn, ha, hb]; ring
lemma fn_imJ (a b : H) (ha : a.re = 0) (hb : b.re = 0) :
    (fn a b).imJ = 2 * (a.imK * b.imI - a.imI * b.imK) := by
  simp [fn, ha, hb]; ring
lemma fn_imK (a b : H) (ha : a.re = 0) (hb : b.re = 0) :
    (fn a b).imK = 2 * (a.imI * b.imJ - a.imJ * b.imI) := by
  simp [fn, ha, hb]; ring

lemma frame_mem (a b : H) (ha : a.re = 0) (hb : b.re = 0) (hA : normSq a ≠ 0)
    (hN : normSq (fn a b) ≠ 0) : (fu a, fv a b) ∈ FrameSet := by
  have hAe : normSq a = a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 := by
    rw [normSq_def', ha]; ring
  have hNe : normSq (fn a b)
      = (2 * (a.imJ * b.imK - a.imK * b.imJ)) ^ 2 + (2 * (a.imK * b.imI - a.imI * b.imK)) ^ 2
        + (2 * (a.imI * b.imJ - a.imJ * b.imI)) ^ 2 := by
    rw [normSq_def', fn_re a b ha hb, fn_imI a b ha hb, fn_imJ a b ha hb, fn_imK a b ha hb]; ring
  have hA0 : 0 < normSq a := lt_of_le_of_ne normSq_nonneg (Ne.symm hA)
  have hN0 : 0 < normSq (fn a b) := lt_of_le_of_ne normSq_nonneg (Ne.symm hN)
  set c := (Real.sqrt (normSq a))⁻¹ with hc
  have hcA : c ^ 2 * (a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2) = 1 := by
    rw [← hAe, hc, inv_pow, Real.sq_sqrt hA0.le, inv_mul_cancel₀ hA]
  set d := (2 * Real.sqrt (normSq (fn a b) * normSq a))⁻¹ with hd
  have hdNA : d ^ 2 * (4 * ((2 * (a.imJ * b.imK - a.imK * b.imJ)) ^ 2
        + (2 * (a.imK * b.imI - a.imI * b.imK)) ^ 2
        + (2 * (a.imI * b.imJ - a.imJ * b.imI)) ^ 2) * (a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2)) = 1 := by
    rw [← hAe, ← hNe, hd, inv_pow, mul_pow, Real.sq_sqrt (mul_pos hN0 hA0).le]
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · show fu a * fu a = -1
    rw [fu, ← hc]
    ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one, smul_eq_mul, ha] <;>
      first | ring1 | linear_combination (-1 : ℝ) * hcA
  · show fv a b * fv a b = -1
    rw [fv, ← hd]
    ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one, smul_eq_mul, fn, ha, hb] <;>
      first | ring1 | linear_combination (-1 : ℝ) * hdNA
  · show fu a * fv a b + fv a b * fu a = 0
    rw [fu, fv, ← hc, ← hd]
    ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, smul_eq_mul, Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero, fn, ha, hb] <;> ring1

lemma continuous_frame {X : Type*} [TopologicalSpace X] {a b : X → H} (ha : Continuous a)
    (hb : Continuous b) (hA : ∀ x, normSq (a x) ≠ 0) (hN : ∀ x, normSq (fn (a x) (b x)) ≠ 0) :
    Continuous (fun x => (fu (a x), fv (a x) (b x))) := by
  have cA : Continuous (fun x => normSq (a x)) := continuous_normSq.comp ha
  have cn : Continuous (fun x => fn (a x) (b x)) := by
    unfold fn; exact (ha.mul hb).sub (hb.mul ha)
  have cN : Continuous (fun x => normSq (fn (a x) (b x))) := continuous_normSq.comp cn
  have pA : ∀ x, 0 < normSq (a x) := fun x => lt_of_le_of_ne normSq_nonneg (Ne.symm (hA x))
  have pN : ∀ x, 0 < normSq (fn (a x) (b x)) :=
    fun x => lt_of_le_of_ne normSq_nonneg (Ne.symm (hN x))
  refine Continuous.prodMk ?_ ?_
  · unfold fu
    exact ((Real.continuous_sqrt.comp cA).inv₀
      (fun x => Real.sqrt_ne_zero'.mpr (pA x))).smul ha
  · unfold fv
    have cw : Continuous (fun x => fn (a x) (b x) * a x - a x * fn (a x) (b x)) :=
      (cn.mul ha).sub (ha.mul cn)
    have cs : Continuous (fun x => (2 * Real.sqrt (normSq (fn (a x) (b x)) * normSq (a x)))⁻¹) := by
      refine (continuous_const.mul (Real.continuous_sqrt.comp (cN.mul cA))).inv₀ (fun x => ?_)
      have : 0 < Real.sqrt (normSq (fn (a x) (b x)) * normSq (a x)) :=
        Real.sqrt_pos.mpr (mul_pos (pN x) (pA x))
      exact mul_ne_zero two_ne_zero this.ne'
    exact cs.smul cw

/-! ## Columns of a linear map `ℂ → ℝ × ℂ` as pure quaternions -/

def ι (p : ℝ × ℂ) : H := p.1 • qi + p.2.re • qj + p.2.im • qk

lemma ι_re (p : ℝ × ℂ) : (ι p).re = 0 := by simp [ι, Quaternion.re_smul, qi_re, qj_re, qk_re]
lemma ι_imI (p : ℝ × ℂ) : (ι p).imI = p.1 := by simp [ι, qi_imI, qj_imI, qk_imI]
lemma ι_imJ (p : ℝ × ℂ) : (ι p).imJ = p.2.re := by simp [ι, qi_imJ, qj_imJ, qk_imJ]
lemma ι_imK (p : ℝ × ℂ) : (ι p).imK = p.2.im := by simp [ι, qi_imK, qj_imK, qk_imK]

lemma continuous_ι : Continuous ι := by
  unfold ι
  have h1 : Continuous (fun p : ℝ × ℂ => p.2.re) := Complex.continuous_re.comp continuous_snd
  have h2 : Continuous (fun p : ℝ × ℂ => p.2.im) := Complex.continuous_im.comp continuous_snd
  exact ((continuous_fst.smul continuous_const).add (h1.smul continuous_const)).add
    (h2.smul continuous_const)

lemma cols_ok (M : ℂ →L[ℝ] ℝ × ℂ) (hM : Function.Injective M) :
    normSq (ι (M 1)) ≠ 0 ∧ normSq (fn (ι (M 1)) (ι (M Complex.I))) ≠ 0 := by
  set p := M 1 with hp
  set q := M Complex.I with hq
  have hA : normSq (ι p) ≠ 0 := by
    intro h
    rw [normSq_eq_zero] at h
    have e1 := congrArg QuaternionAlgebra.imI h
    have e2 := congrArg QuaternionAlgebra.imJ h
    have e3 := congrArg QuaternionAlgebra.imK h
    simp only [ι_imI, ι_imJ, ι_imK, Quaternion.imI_zero, Quaternion.imJ_zero,
      Quaternion.imK_zero] at e1 e2 e3
    have : M 1 = M 0 := by
      rw [map_zero, ← hp]; exact Prod.ext e1 (Complex.ext e2 e3)
    exact one_ne_zero (hM this)
  refine ⟨hA, ?_⟩
  intro h
  rw [normSq_eq_zero] at h
  have e1 := congrArg QuaternionAlgebra.imI h
  have e2 := congrArg QuaternionAlgebra.imJ h
  have e3 := congrArg QuaternionAlgebra.imK h
  rw [fn_imI _ _ (ι_re _) (ι_re _)] at e1
  rw [fn_imJ _ _ (ι_re _) (ι_re _)] at e2
  rw [fn_imK _ _ (ι_re _) (ι_re _)] at e3
  simp only [ι_imI, ι_imJ, ι_imK, Quaternion.imI_zero, Quaternion.imJ_zero,
    Quaternion.imK_zero] at e1 e2 e3
  have hA' : p.1 ^ 2 + p.2.re ^ 2 + p.2.im ^ 2 ≠ 0 := by
    intro h0; apply hA
    rw [normSq_def']; simp only [ι_re, ι_imI, ι_imJ, ι_imK]
    linear_combination h0
  set A := p.1 ^ 2 + p.2.re ^ 2 + p.2.im ^ 2 with hAd
  set β := p.1 * q.1 + p.2.re * q.2.re + p.2.im * q.2.im with hβ
  have hv : (⟨-β, A⟩ : ℂ) = (-β) • (1 : ℂ) + A • Complex.I := by
    apply Complex.ext <;> simp
  have hMv : M ⟨-β, A⟩ = 0 := by
    rw [hv, map_add, map_smul, map_smul, ← hp, ← hq]
    refine Prod.ext ?_ (Complex.ext ?_ ?_)
    · have : ((-β) • p + A • q).1 = -β * p.1 + A * q.1 := by simp
      rw [this, Prod.fst_zero, hAd, hβ]
      linear_combination (-p.2.re / 2) * e3 + (p.2.im / 2) * e2
    · have : ((-β) • p + A • q).2.re = -β * p.2.re + A * q.2.re := by simp
      rw [this, Prod.snd_zero, Complex.zero_re, hAd, hβ]
      linear_combination (p.1 / 2) * e3 - (p.2.im / 2) * e1
    · have : ((-β) • p + A • q).2.im = -β * p.2.im + A * q.2.im := by simp
      rw [this, Prod.snd_zero, Complex.zero_im, hAd, hβ]
      linear_combination (-p.1 / 2) * e2 + (p.2.re / 2) * e1
  have : (⟨-β, A⟩ : ℂ) = 0 := hM (by rw [hMv, map_zero])
  exact hA' (congrArg Complex.im this)


/-! ## The map `f` and its derivative -/

def ζ (z : ℂ) : ℂ := (Real.sin z.re : ℂ) + (Real.sin z.im : ℂ) * Complex.I

def fF (z : ℂ) : ℝ × ℂ := (0, ζ z * ζ z)

def Dζ (z v : ℂ) : ℂ :=
  ((Real.cos z.re * v.re : ℝ) : ℂ) + ((Real.cos z.im * v.im : ℝ) : ℂ) * Complex.I

lemma hasFDerivAt_ζ (z : ℂ) : ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt ζ L z ∧ ∀ v, L v = Dζ z v := by
  have h1 : HasFDerivAt (fun w : ℂ => Real.sin w.re) (Real.cos z.re • Complex.reCLM) z :=
    (Real.hasDerivAt_sin z.re).comp_hasFDerivAt z Complex.reCLM.hasFDerivAt
  have h2 : HasFDerivAt (fun w : ℂ => Real.sin w.im) (Real.cos z.im • Complex.imCLM) z :=
    (Real.hasDerivAt_sin z.im).comp_hasFDerivAt z Complex.imCLM.hasFDerivAt
  have h1' := Complex.ofRealCLM.hasFDerivAt.comp z h1
  have h2' := (Complex.ofRealCLM.hasFDerivAt.comp z h2).mul_const Complex.I
  refine ⟨_, h1'.add h2', fun v => ?_⟩
  simp [Dζ] <;> ring

lemma fderiv_fF (z v : ℂ) : fderiv ℝ fF z v = (0, 2 * ζ z * Dζ z v) := by
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_ζ z
  have h : HasFDerivAt fF ((0 : ℂ →L[ℝ] ℝ).prod (ζ z • L + ζ z • L)) z :=
    (hasFDerivAt_const (0 : ℝ) z).prodMk (hL.mul hL)
  rw [h.fderiv]
  refine Prod.ext ?_ ?_
  · simp
  · simp [hLv] <;> ring

lemma contDiff_ζ : ContDiff ℝ 1 ζ := by
  unfold ζ
  have h1 : ContDiff ℝ 1 (fun w : ℂ => Real.sin w.re) :=
    Real.contDiff_sin.comp Complex.reCLM.contDiff
  have h2 : ContDiff ℝ 1 (fun w : ℂ => Real.sin w.im) :=
    Real.contDiff_sin.comp Complex.imCLM.contDiff
  exact (Complex.ofRealCLM.contDiff.comp h1).add
    ((Complex.ofRealCLM.contDiff.comp h2).mul contDiff_const)

lemma contDiff_fF : ContDiff ℝ 1 fF := contDiff_const.prodMk (contDiff_ζ.mul contDiff_ζ)

lemma fF_periodic :
    Function.Periodic fF ((2 * Real.pi : ℝ) : ℂ) ∧
      Function.Periodic fF ((2 * Real.pi : ℝ) • Complex.I) := by
  constructor
  · intro z; simp [fF, ζ, Real.sin_add_two_pi]
  · intro z; simp [fF, ζ, Real.sin_add_two_pi]

/-! ## Elementary estimates near `0` -/

lemma sin_close {x : ℝ} (hx : |x| ≤ 1 / 10) : |Real.sin x - x| ≤ |x| / 100 := by
  have hb := Real.sin_bound (le_trans hx (by norm_num))
  have ha := abs_nonneg x
  have ha2 : |x| ^ 2 ≤ 1 / 100 := by nlinarith
  have ha3 : |x| ^ 3 ≤ |x| / 100 := by nlinarith
  have ha4 : |x| ^ 4 ≤ |x| / 1000 := by nlinarith
  have ha5 : |x| ^ 5 ≤ |x| / 10000 := by nlinarith
  calc |Real.sin x - x| ≤ |Real.sin x - (x - x ^ 3 / 6)| + |(x - x ^ 3 / 6) - x| :=
        abs_sub_le _ _ _
    _ ≤ |x| ^ 5 / 100 + |x| ^ 3 / 6 := by
        refine add_le_add hb (le_of_eq ?_)
        rw [show (x - x ^ 3 / 6) - x = -(x ^ 3 / 6) by ring, abs_neg, abs_div, abs_pow]
        norm_num
    _ ≤ |x| / 100 := by nlinarith

lemma cos_close {x : ℝ} (hx : |x| ≤ 1 / 10) : 1 - 1 / 200 ≤ Real.cos x ∧ Real.cos x ≤ 1 := by
  refine ⟨?_, Real.cos_le_one x⟩
  have h := Real.one_sub_sq_div_two_le_cos (x := x)
  have : x ^ 2 ≤ 1 / 100 := by
    have := sq_abs x; nlinarith [abs_nonneg x]
  linarith

lemma sq_norm_c (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

lemma norm_le_of_sq {w : ℂ} {B : ℝ} (hB : 0 ≤ B) (h : w.re ^ 2 + w.im ^ 2 ≤ B ^ 2) : ‖w‖ ≤ B := by
  have := sq_norm_c w
  nlinarith [norm_nonneg w]

lemma le_norm_of_sq {w : ℂ} {B : ℝ} (hB : 0 ≤ B) (h : B ^ 2 ≤ w.re ^ 2 + w.im ^ 2) : B ≤ ‖w‖ := by
  have := sq_norm_c w
  nlinarith [norm_nonneg w]

/-- Setting on the small circle. -/
structure OnCircle (z : ℂ) : Prop where
  re_le : |z.re| ≤ 1 / 10
  im_le : |z.im| ≤ 1 / 10
  sq : z.re ^ 2 + z.im ^ 2 = 1 / 100

lemma norm_z {z : ℂ} (hz : OnCircle z) : ‖z‖ = 1 / 10 := by
  have := sq_norm_c z
  rw [hz.sq] at this
  nlinarith [norm_nonneg z]

lemma ζ_re (z : ℂ) : (ζ z).re = Real.sin z.re := by
  simp only [ζ, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im]; ring
lemma ζ_im (z : ℂ) : (ζ z).im = Real.sin z.im := by
  simp only [ζ, Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_im]; ring
lemma Dζ_re (z v : ℂ) : (Dζ z v).re = Real.cos z.re * v.re := by
  simp only [Dζ, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im]; ring
lemma Dζ_im (z v : ℂ) : (Dζ z v).im = Real.cos z.im * v.im := by
  simp only [Dζ, Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_im]; ring

lemma norm_ζ_ge {z : ℂ} (hz : OnCircle z) : 1 / 15 ≤ ‖ζ z‖ := by
  apply le_norm_of_sq (by norm_num)
  rw [ζ_re, ζ_im]
  have h1 := sin_close hz.re_le
  have h2 := sin_close hz.im_le
  obtain ⟨e1a, e1b⟩ := abs_le.mp h1
  obtain ⟨e2a, e2b⟩ := abs_le.mp h2
  have a1 := sq_abs z.re
  have a2 := sq_abs z.im
  have b1 := abs_nonneg z.re
  have b2 := abs_nonneg z.im
  -- |sin x| ≥ (99/100)|x|
  have s1 : (99 / 100 * |z.re|) ^ 2 ≤ Real.sin z.re ^ 2 := by
    rcases le_total 0 z.re with h | h
    · rw [abs_of_nonneg h] at e1a e1b ⊢; nlinarith
    · rw [abs_of_nonpos h] at e1a e1b ⊢; nlinarith
  have s2 : (99 / 100 * |z.im|) ^ 2 ≤ Real.sin z.im ^ 2 := by
    rcases le_total 0 z.im with h | h
    · rw [abs_of_nonneg h] at e2a e2b ⊢; nlinarith
    · rw [abs_of_nonpos h] at e2a e2b ⊢; nlinarith
  have := hz.sq
  nlinarith

lemma norm_Dζ_ge {z : ℂ} (hz : OnCircle z) (v : ℂ) : 3 / 4 * ‖v‖ ≤ ‖Dζ z v‖ := by
  apply le_norm_of_sq (by positivity)
  rw [Dζ_re, Dζ_im, mul_pow, sq_norm_c]
  obtain ⟨c1a, c1b⟩ := cos_close hz.re_le
  obtain ⟨c2a, c2b⟩ := cos_close hz.im_le
  have q1 : (3 / 4) ^ 2 ≤ Real.cos z.re ^ 2 := by nlinarith
  have q2 : (3 / 4) ^ 2 ≤ Real.cos z.im ^ 2 := by nlinarith
  nlinarith [sq_nonneg v.re, sq_nonneg v.im]

lemma norm_Dζ_le {z : ℂ} (hz : OnCircle z) (v : ℂ) : ‖Dζ z v‖ ≤ ‖v‖ := by
  apply norm_le_of_sq (norm_nonneg v)
  rw [Dζ_re, Dζ_im, sq_norm_c]
  obtain ⟨c1a, c1b⟩ := cos_close hz.re_le
  obtain ⟨c2a, c2b⟩ := cos_close hz.im_le
  have q1 : Real.cos z.re ^ 2 ≤ 1 := by nlinarith
  have q2 : Real.cos z.im ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg v.re, sq_nonneg v.im]

lemma norm_Dζ_sub_le {z : ℂ} (hz : OnCircle z) (v : ℂ) : ‖Dζ z v - v‖ ≤ ‖v‖ / 200 := by
  apply norm_le_of_sq (by positivity)
  simp only [Complex.sub_re, Complex.sub_im, Dζ_re, Dζ_im]
  obtain ⟨c1a, c1b⟩ := cos_close hz.re_le
  obtain ⟨c2a, c2b⟩ := cos_close hz.im_le
  have q1 : (Real.cos z.re - 1) ^ 2 ≤ (1 / 200) ^ 2 := by nlinarith
  have q2 : (Real.cos z.im - 1) ^ 2 ≤ (1 / 200) ^ 2 := by nlinarith
  have e : (‖v‖ / 200) ^ 2 = (1 / 200) ^ 2 * (v.re ^ 2 + v.im ^ 2) := by rw [← sq_norm_c]; ring
  rw [e]
  have r1 : (Real.cos z.re * v.re - v.re) ^ 2 = (Real.cos z.re - 1) ^ 2 * v.re ^ 2 := by ring
  have r2 : (Real.cos z.im * v.im - v.im) ^ 2 = (Real.cos z.im - 1) ^ 2 * v.im ^ 2 := by ring
  rw [r1, r2]
  nlinarith [sq_nonneg v.re, sq_nonneg v.im]

lemma norm_ζ_sub_le {z : ℂ} (hz : OnCircle z) : ‖ζ z - z‖ ≤ 1 / 500 := by
  refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
  simp only [Complex.sub_re, Complex.sub_im, ζ_re, ζ_im]
  have h1 := sin_close hz.re_le
  have h2 := sin_close hz.im_le
  have := hz.re_le
  have := hz.im_le
  linarith

lemma df_lower {z : ℂ} (hz : OnCircle z) (v : ℂ) : ‖v‖ / 10 ≤ ‖fderiv ℝ fF z v‖ := by
  rw [fderiv_fF, Prod.norm_def]
  refine le_trans ?_ (le_max_right _ _)
  show ‖v‖ / 10 ≤ ‖2 * ζ z * Dζ z v‖
  rw [norm_mul, norm_mul]
  have h1 := norm_ζ_ge hz
  have h2 := norm_Dζ_ge hz v
  have h3 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h3]
  have := norm_nonneg v
  nlinarith

lemma phase3_ne {z : ℂ} (hz : OnCircle z) (v : ℂ) (hv : v ≠ 0) (t : ℝ) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : z * v + ((1 - t : ℝ) : ℂ) * (ζ z * Dζ z v - z * v) ≠ 0 := by
  intro h
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h' : z * v = -(((1 - t : ℝ) : ℂ) * (ζ z * Dζ z v - z * v)) := eq_neg_of_add_eq_zero_left h
  have e : ‖z * v‖ = ‖((1 - t : ℝ) : ℂ) * (ζ z * Dζ z v - z * v)‖ :=
    (congrArg norm h').trans (norm_neg _)
  rw [norm_mul, norm_z hz, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t)] at e
  have key : ‖ζ z * Dζ z v - z * v‖ ≤ ‖v‖ / 400 := by
    have s : ζ z * Dζ z v - z * v = (ζ z - z) * Dζ z v + z * (Dζ z v - v) := by ring
    rw [s]
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_mul, norm_mul, norm_z hz]
    have a1 := norm_ζ_sub_le hz
    have a2 := norm_Dζ_le hz v
    have a3 := norm_Dζ_sub_le hz v
    have a4 := norm_nonneg (ζ z - z)
    have a5 := norm_nonneg (Dζ z v)
    nlinarith
  have : (1 - t) * ‖ζ z * Dζ z v - z * v‖ ≤ ‖v‖ / 400 := by
    have := norm_nonneg (ζ z * Dζ z v - z * v)
    nlinarith
  nlinarith


/-! ## The generator loop does not bound a disc -/

open unitInterval

def Qt (θ : ℝ) : H := (Real.cos (Real.pi * θ) : H) + Real.sin (Real.pi * θ) • qi

lemma Qt_re (θ : ℝ) : (Qt θ).re = Real.cos (Real.pi * θ) := by
  simp [Qt, Quaternion.re_smul, qi_re]
lemma Qt_imI (θ : ℝ) : (Qt θ).imI = Real.sin (Real.pi * θ) := by
  simp [Qt, qi_imI]
lemma Qt_imJ (θ : ℝ) : (Qt θ).imJ = 0 := by
  simp [Qt, qi_imJ]
lemma Qt_imK (θ : ℝ) : (Qt θ).imK = 0 := by
  simp [Qt, qi_imK]

lemma Qt_normSq (θ : ℝ) : normSq (Qt θ) = 1 := by
  rw [normSq_def', Qt_re, Qt_imI, Qt_imJ, Qt_imK]
  linear_combination Real.cos_sq_add_sin_sq (Real.pi * θ)

lemma Qt_mem (θ : ℝ) : Qt θ ∈ Metric.sphere (0 : H) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have h := Qt_normSq θ
  rw [normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg (Qt θ)]

def QtS (θ : ℝ) : S3 := ⟨Qt θ, Qt_mem θ⟩

lemma continuous_QtS : Continuous QtS := by
  apply Continuous.subtype_mk
  unfold Qt
  exact (continuous_coe.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).smul continuous_const)

lemma Qt_zero : Qt 0 = 1 := by
  ext <;> simp [Qt_re, Qt_imI, Qt_imJ, Qt_imK]
lemma Qt_one : Qt 1 = -1 := by
  ext <;> simp [Qt_re, Qt_imI, Qt_imJ, Qt_imK]

lemma QtS_zero : QtS 0 = 1 := Subtype.ext Qt_zero

lemma no_null (Hh : C(I × I, FrameSet)) (h0 : ∀ θ, Hh (0, θ) = Hh (0, 0))
    (hper : ∀ s, Hh (s, 0) = Hh (s, 1))
    (h1 : ∀ θ : I, (Hh (1, θ) : H × H) = rotFun (Qt θ)) : False := by
  have cov := rot_isCoveringMap
  obtain ⟨e0, he0⟩ := rot_surjective (Hh (0, 0))
  have H0 : ∀ θ : I, Hh (0, θ) = rot ((ContinuousMap.const I e0) θ) := by
    intro θ; rw [h0 θ, ← he0]; rfl
  set Ht := cov.liftHomotopy Hh (ContinuousMap.const I e0) H0 with hHt
  have hl : ∀ x, rot (Ht x) = Hh x := fun x => congrFun (cov.liftHomotopy_lifts Hh _ H0) x
  have hz : ∀ θ, Ht (0, θ) = e0 := fun θ => cov.liftHomotopy_zero Hh _ H0 θ
  have edge : (fun s : I => Ht (s, 0)) = (fun s : I => Ht (s, 1)) := by
    refine cov.eq_of_comp_eq (Ht.continuous.comp (continuous_id.prodMk continuous_const))
      (Ht.continuous.comp (continuous_id.prodMk continuous_const)) ?_ 0 ?_
    · funext s; simp only [Function.comp_apply, hl, hper s]
    · simp only [hz]
  have e10 : Ht (1, 0) = Ht (1, 1) := congrFun edge 1
  set sg := Ht (1, 0) with hsg
  have hsgG : (sg : H) = 1 ∨ (sg : H) = -1 := by
    have hr : rot 1 = rot sg := by
      apply Subtype.ext
      rw [hsg, hl, h1 0]
      show rotFun 1 = rotFun (Qt 0)
      rw [Qt_zero]
    have hm : sg * 1⁻¹ ∈ G := rot_eq_iff.mp hr
    have hm' : ((sg * 1⁻¹ : S3) : H) = 1 ∨ ((sg * 1⁻¹ : S3) : H) = -1 := hm
    simpa using hm'
  set Lm : I → S3 := fun θ => sg * QtS θ with hLm
  have Lm_cont : Continuous Lm :=
    continuous_const.mul (continuous_QtS.comp continuous_subtype_val)
  have Lm_lift : ∀ θ, rot (Lm θ) = Hh (1, θ) := by
    intro θ
    apply Subtype.ext
    rw [h1 θ]
    have hrr : rot (QtS θ) = rot (sg * QtS θ) := by
      apply rot_eq_iff.mpr
      show (((sg * QtS θ) * (QtS θ)⁻¹ : S3) : H) = 1 ∨
        (((sg * QtS θ) * (QtS θ)⁻¹ : S3) : H) = -1
      rw [mul_inv_cancel_right]; exact hsgG
    show ((rot (sg * QtS θ)) : H × H) = rotFun (Qt θ)
    rw [← hrr]
    rfl
  have path_eq : (fun θ : I => Ht (1, θ)) = Lm := by
    refine cov.eq_of_comp_eq (Ht.continuous.comp (continuous_const.prodMk continuous_id))
      Lm_cont ?_ 0 ?_
    · funext θ; simp only [Function.comp_apply, hl, Lm_lift]
    · show Ht (1, 0) = sg * QtS 0
      rw [QtS_zero, mul_one]
  have e11 : Ht (1, 1) = Lm 1 := congrFun path_eq 1
  have hfin : ((Lm 1 : S3) : H) = (sg : H) := by rw [← e11, ← e10]
  have hq1 : ((Lm 1 : S3) : H) = (sg : H) * -1 := by
    show (sg : H) * Qt 1 = (sg : H) * -1
    rw [Qt_one]
  rw [hq1] at hfin
  have hs0 : (sg : H) = 0 := by
    have : (sg : H) + sg = 0 := by
      calc (sg : H) + sg = sg - sg * -1 := by noncomm_ring
        _ = 0 := by rw [hfin]; noncomm_ring
    have h2 : (2 : ℝ) • (sg : H) = 0 := by rw [two_smul]; exact this
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  exact ne_zero_of_mem_unit_sphere sg hs0

/-! ## The homotopy -/

def t1 (s : ℝ) : ℝ := min (3 * s) 1
def t2 (s : ℝ) : ℝ := max 0 (min (3 * s - 1) 1)
def t3 (s : ℝ) : ℝ := max 0 (min (3 * s - 2) 1)

def eθ (θ : ℝ) : ℂ := Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I)
def zc (θ : ℝ) : ℂ := ((1 / 10 : ℝ) : ℂ) * (eθ θ * eθ θ)

lemma eθ_re (θ : ℝ) : (eθ θ).re = Real.cos (Real.pi * θ) := Complex.exp_ofReal_mul_I_re _
lemma eθ_im (θ : ℝ) : (eθ θ).im = Real.sin (Real.pi * θ) := Complex.exp_ofReal_mul_I_im _

lemma zc_re (θ : ℝ) :
    (zc θ).re = (Real.cos (Real.pi * θ) ^ 2 - Real.sin (Real.pi * θ) ^ 2) / 10 := by
  simp only [zc, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, eθ_re, eθ_im]
  ring
lemma zc_im (θ : ℝ) :
    (zc θ).im = (2 * Real.sin (Real.pi * θ) * Real.cos (Real.pi * θ)) / 10 := by
  simp only [zc, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, eθ_re, eθ_im]
  ring

lemma zc_sq (θ : ℝ) : (zc θ).re ^ 2 + (zc θ).im ^ 2 = 1 / 100 := by
  rw [zc_re, zc_im]
  have h := Real.sin_sq_add_cos_sq (Real.pi * θ)
  have e : ((Real.cos (Real.pi * θ) ^ 2 - Real.sin (Real.pi * θ) ^ 2) / 10) ^ 2
      + (2 * Real.sin (Real.pi * θ) * Real.cos (Real.pi * θ) / 10) ^ 2
      = (Real.sin (Real.pi * θ) ^ 2 + Real.cos (Real.pi * θ) ^ 2) ^ 2 / 100 := by ring
  rw [e, h]; norm_num

lemma onCircle_zc (θ : ℝ) : OnCircle (zc θ) := by
  have h := zc_sq θ
  refine ⟨?_, ?_, h⟩
  · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (zc θ).im, sq_nonneg ((zc θ).re + 1 / 10),
      sq_nonneg ((zc θ).re - 1 / 10)]
  · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (zc θ).re, sq_nonneg ((zc θ).im + 1 / 10),
      sq_nonneg ((zc θ).im - 1 / 10)]

lemma zc_zero_one : zc 0 = zc 1 := by
  simp only [zc, eθ]
  have h0 : Complex.exp (((Real.pi * 0 : ℝ) : ℂ) * Complex.I) = 1 := by simp
  have h1 : Complex.exp (((Real.pi * 1 : ℝ) : ℂ) * Complex.I) = -1 := by
    rw [mul_one]; exact Complex.exp_pi_mul_I
  rw [h0, h1]; ring

lemma rotFun_Qt (θ : ℝ) : rotFun (Qt θ)
    = ((⟨0, 0, 10 * (zc θ).re, 10 * (zc θ).im⟩ : H),
       (⟨0, 0, -(10 * (zc θ).im), 10 * (zc θ).re⟩ : H)) := by
  rw [zc_re, zc_im]
  refine Prod.ext ?_ ?_
  · ext <;> simp [rotFun, Qt_re, Qt_imI, Qt_imJ, Qt_imK, qj_re, qj_imI, qj_imJ, qj_imK] <;> ring
  · ext <;> simp [rotFun, Qt_re, Qt_imI, Qt_imJ, Qt_imK, qk_re, qk_imI, qk_imJ, qk_imK] <;> ring

def Aop (z : ℂ) : ℂ →L[ℝ] ℝ × ℂ :=
  (ContinuousLinearMap.inr ℝ ℝ ℂ).comp (ContinuousLinearMap.mul ℝ ℂ (2 * z))

lemma Aop_apply (z v : ℂ) : Aop z v = (0, 2 * z * v) := by simp [Aop]

def frameOf (M : ℂ →L[ℝ] ℝ × ℂ) : H × H :=
  (fu (ι (M 1)), fv (ι (M 1)) (ι (M Complex.I)))

lemma frame_circle (z : ℂ) (hz : z.re ^ 2 + z.im ^ 2 = 1 / 100) :
    frameOf (Aop z)
      = ((⟨0, 0, 10 * z.re, 10 * z.im⟩ : H), (⟨0, 0, -(10 * z.im), 10 * z.re⟩ : H)) := by
  set a := ι (Aop z 1) with ha
  set b := ι (Aop z Complex.I) with hb
  have a0 : a.re = 0 := ι_re _
  have a1 : a.imI = 0 := by rw [ha, ι_imI, Aop_apply]
  have a2 : a.imJ = 2 * z.re := by rw [ha, ι_imJ, Aop_apply]; simp
  have a3 : a.imK = 2 * z.im := by rw [ha, ι_imK, Aop_apply]; simp
  have b0 : b.re = 0 := ι_re _
  have b1 : b.imI = 0 := by rw [hb, ι_imI, Aop_apply]
  have b2 : b.imJ = -(2 * z.im) := by rw [hb, ι_imJ, Aop_apply]; simp
  have b3 : b.imK = 2 * z.re := by rw [hb, ι_imK, Aop_apply]; simp
  have hA : normSq a = (1 / 5) ^ 2 := by
    rw [normSq_def', a0, a1, a2, a3]; linear_combination 4 * hz
  have hN : normSq (fn a b) * normSq a = (2 / 125) ^ 2 := by
    rw [hA, normSq_def', fn_re a b a0 b0, fn_imI a b a0 b0, fn_imJ a b a0 b0, fn_imK a b a0 b0,
      a1, a2, a3, b1, b2, b3]
    linear_combination (64 / 25 * (z.re ^ 2 + z.im ^ 2 + 1 / 100)) * hz
  have sA : Real.sqrt (normSq a) = 1 / 5 := by rw [hA]; exact Real.sqrt_sq (by norm_num)
  have sN : Real.sqrt (normSq (fn a b) * normSq a) = 2 / 125 := by
    rw [hN]; exact Real.sqrt_sq (by norm_num)
  show (fu a, fv a b) = _
  rw [fu, fv, sA, sN]
  refine Prod.ext ?_ ?_
  · ext <;> simp [Quaternion.re_smul, a0, a1, a2, a3] <;> ring
  · ext <;> simp [fn, Quaternion.re_smul, a0, a1, a2, a3, b0, b1, b2, b3] <;>
      first | ring1 | linear_combination (-1000 * z.im) * hz | linear_combination (1000 * z.re) * hz

def Mop (g : ℂ → ℝ × ℂ) (s θ : ℝ) : ℂ →L[ℝ] ℝ × ℂ :=
  fderiv ℝ g (((t1 s : ℝ) : ℂ) * zc θ)
    + t2 s • (fderiv ℝ fF (zc θ) - fderiv ℝ g (zc θ))
    + t3 s • (Aop (zc θ) - fderiv ℝ fF (zc θ))

lemma Mop_apply (g : ℂ → ℝ × ℂ) (s θ : ℝ) (v : ℂ) : Mop g s θ v =
    fderiv ℝ g (((t1 s : ℝ) : ℂ) * zc θ) v
      + t2 s • (fderiv ℝ fF (zc θ) v - fderiv ℝ g (zc θ) v)
      + t3 s • (Aop (zc θ) v - fderiv ℝ fF (zc θ) v) := by
  simp only [Mop, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply]

lemma t1_zero : t1 0 = 0 := by unfold t1; rw [mul_zero]; exact min_eq_left zero_le_one
lemma t2_zero : t2 0 = 0 := by unfold t2; exact max_eq_left (min_le_of_left_le (by norm_num))
lemma t3_zero : t3 0 = 0 := by unfold t3; exact max_eq_left (min_le_of_left_le (by norm_num))
lemma t1_one : t1 1 = 1 := by unfold t1; exact min_eq_right (by norm_num)
lemma t2_one : t2 1 = 1 := by
  unfold t2; rw [min_eq_right (by norm_num)]; exact max_eq_right (by norm_num)
lemma t3_one : t3 1 = 1 := by
  unfold t3; rw [min_eq_right (by norm_num)]; exact max_eq_right (by norm_num)

lemma Mop_zero (g : ℂ → ℝ × ℂ) (θ : ℝ) : Mop g 0 θ = fderiv ℝ g 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [Mop_apply, t1_zero, t2_zero, t3_zero]
  simp

lemma Mop_one (g : ℂ → ℝ × ℂ) (θ : ℝ) : Mop g 1 θ = Aop (zc θ) := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [Mop_apply, t1_one, t2_one, t3_one]
  simp only [Complex.ofReal_one, one_mul, one_smul]
  abel

lemma Mop_inj (g : ℂ → ℝ × ℂ) (hginj : ∀ z, Function.Injective (fderiv ℝ g z))
    (hcl : ∀ z, ‖fderiv ℝ g z - fderiv ℝ fF z‖ < 1 / 10) (s : ℝ) (hs0 : 0 ≤ s) (θ : ℝ) :
    Function.Injective (Mop g s θ) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hv0
  have hz : OnCircle (zc θ) := onCircle_zc θ
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  rw [Mop_apply] at hv
  rcases le_or_gt s (1 / 3) with h1 | h1
  · have e2 : t2 s = 0 := by
      unfold t2; exact max_eq_left (min_le_of_left_le (by linarith))
    have e3 : t3 s = 0 := by
      unfold t3; exact max_eq_left (min_le_of_left_le (by linarith))
    rw [e2, e3, zero_smul, zero_smul, add_zero, add_zero] at hv
    exact hv0 ((injective_iff_map_eq_zero _).mp (hginj _) v hv)
  rcases le_or_gt s (2 / 3) with h2 | h2
  · have e1 : t1 s = 1 := by unfold t1; exact min_eq_right (by linarith)
    have e3 : t3 s = 0 := by
      unfold t3; exact max_eq_left (min_le_of_left_le (by linarith))
    have b0 : 0 ≤ t2 s := le_max_left _ _
    have b1 : t2 s ≤ 1 := max_le (by norm_num) (min_le_right _ _)
    rw [e1, e3, zero_smul, add_zero, Complex.ofReal_one, one_mul] at hv
    set z := zc θ
    have key : fderiv ℝ fF z v = (1 - t2 s) • (fderiv ℝ fF z v - fderiv ℝ g z v) := by
      have : fderiv ℝ fF z v - (1 - t2 s) • (fderiv ℝ fF z v - fderiv ℝ g z v)
          = fderiv ℝ g z v + t2 s • (fderiv ℝ fF z v - fderiv ℝ g z v) := by module
      rw [hv] at this; exact sub_eq_zero.mp this
    have n1 : ‖fderiv ℝ fF z v‖ ≤ ‖fderiv ℝ g z - fderiv ℝ fF z‖ * ‖v‖ := by
      rw [key, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      calc (1 - t2 s) * ‖fderiv ℝ fF z v - fderiv ℝ g z v‖
          ≤ 1 * ‖fderiv ℝ fF z v - fderiv ℝ g z v‖ := by
            nlinarith [norm_nonneg (fderiv ℝ fF z v - fderiv ℝ g z v)]
        _ = ‖(fderiv ℝ g z - fderiv ℝ fF z) v‖ := by
            rw [one_mul, ContinuousLinearMap.sub_apply, norm_sub_rev]
        _ ≤ _ := ContinuousLinearMap.le_opNorm _ _
    have n2 := hcl z
    have n3 := df_lower hz v
    nlinarith [norm_nonneg (fderiv ℝ g z - fderiv ℝ fF z)]
  · have e1 : t1 s = 1 := by unfold t1; exact min_eq_right (by linarith)
    have e2 : t2 s = 1 := by
      unfold t2; rw [min_eq_right (by linarith)]; exact max_eq_right (by norm_num)
    have b0 : 0 ≤ t3 s := le_max_left _ _
    have b1 : t3 s ≤ 1 := max_le (by norm_num) (min_le_right _ _)
    rw [e1, e2, one_smul, Complex.ofReal_one, one_mul, fderiv_fF, Aop_apply] at hv
    have h2 := congrArg Prod.snd hv
    simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, Prod.snd_zero, Complex.real_smul] at h2
    apply phase3_ne hz v hv0 (t3 s) b0 b1
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination (1 / 2 : ℂ) * h2

lemma continuous_Mop {g : ℂ → ℝ × ℂ} (hg : ContDiff ℝ 1 g) {X : Type*} [TopologicalSpace X]
    {s θ : X → ℝ} (hs : Continuous s) (hθ : Continuous θ) :
    Continuous (fun x => Mop g (s x) (θ x)) := by
  have cg := hg.continuous_fderiv one_ne_zero
  have cf := contDiff_fF.continuous_fderiv one_ne_zero
  have ct1 : Continuous t1 := by
    unfold t1; exact (continuous_const.mul continuous_id).min continuous_const
  have ct2 : Continuous t2 := by
    unfold t2
    exact continuous_const.max (((continuous_const.mul continuous_id).sub continuous_const).min
      continuous_const)
  have ct3 : Continuous t3 := by
    unfold t3
    exact continuous_const.max (((continuous_const.mul continuous_id).sub continuous_const).min
      continuous_const)
  have czc : Continuous zc := by
    unfold zc eθ
    have : Continuous (fun θ : ℝ => Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
    exact continuous_const.mul (this.mul this)
  have cA : Continuous Aop := by
    unfold Aop
    exact continuous_const.clm_comp
      ((ContinuousLinearMap.mul ℝ ℂ).continuous.comp (continuous_const.mul continuous_id))
  have cz2 : Continuous (fun x => zc (θ x)) := czc.comp hθ
  have cw : Continuous (fun x => ((t1 (s x) : ℝ) : ℂ) * zc (θ x)) :=
    (Complex.continuous_ofReal.comp (ct1.comp hs)).mul cz2
  unfold Mop
  exact ((cg.comp cw).add ((ct2.comp hs).smul
    ((cf.comp cz2).sub (cg.comp cz2)))).add
    ((ct3.comp hs).smul ((cA.comp cz2).sub (cf.comp cz2)))

def frameVal (g : ℂ → ℝ × ℂ) (s θ : ℝ) : H × H := frameOf (Mop g s θ)

lemma frameVal_mem (g : ℂ → ℝ × ℂ) (hginj : ∀ z, Function.Injective (fderiv ℝ g z))
    (hcl : ∀ z, ‖fderiv ℝ g z - fderiv ℝ fF z‖ < 1 / 10) (s : ℝ) (hs : 0 ≤ s) (θ : ℝ) :
    frameVal g s θ ∈ FrameSet := by
  have hi := Mop_inj g hginj hcl s hs θ
  show (fu (ι (Mop g s θ 1)), fv (ι (Mop g s θ 1)) (ι (Mop g s θ Complex.I))) ∈ FrameSet
  exact frame_mem _ _ (ι_re _) (ι_re _) (cols_ok _ hi).1 (cols_ok _ hi).2

lemma continuous_frameVal (g : ℂ → ℝ × ℂ) (hg : ContDiff ℝ 1 g)
    (hginj : ∀ z, Function.Injective (fderiv ℝ g z))
    (hcl : ∀ z, ‖fderiv ℝ g z - fderiv ℝ fF z‖ < 1 / 10) :
    Continuous (fun x : I × I => frameVal g x.1 x.2) := by
  have cM : Continuous (fun x : I × I => Mop g x.1 x.2) :=
    continuous_Mop hg (s := fun x : I × I => (x.1 : ℝ)) (θ := fun x : I × I => (x.2 : ℝ))
      (continuous_subtype_val.comp continuous_fst) (continuous_subtype_val.comp continuous_snd)
  have ca : Continuous (fun x : I × I => ι (Mop g x.1 x.2 1)) :=
    continuous_ι.comp (cM.clm_apply continuous_const)
  have cb : Continuous (fun x : I × I => ι (Mop g x.1 x.2 Complex.I)) :=
    continuous_ι.comp (cM.clm_apply continuous_const)
  have hi : ∀ x : I × I, Function.Injective (Mop g x.1 x.2) :=
    fun x => Mop_inj g hginj hcl x.1 (Set.mem_Icc.mp x.1.2).1 x.2
  exact continuous_frame ca cb (fun x => (cols_ok _ (hi x)).1) (fun x => (cols_ok _ (hi x)).2)

def HhF (g : ℂ → ℝ × ℂ) (hg : ContDiff ℝ 1 g) (hginj : ∀ z, Function.Injective (fderiv ℝ g z))
    (hcl : ∀ z, ‖fderiv ℝ g z - fderiv ℝ fF z‖ < 1 / 10) : C(I × I, FrameSet) :=
  ⟨fun x => ⟨frameVal g x.1 x.2, frameVal_mem g hginj hcl x.1 (Set.mem_Icc.mp x.1.2).1 x.2⟩,
    (continuous_frameVal g hg hginj hcl).subtype_mk _⟩

lemma HhF_apply (g : ℂ → ℝ × ℂ) (hg : ContDiff ℝ 1 g)
    (hginj : ∀ z, Function.Injective (fderiv ℝ g z))
    (hcl : ∀ z, ‖fderiv ℝ g z - fderiv ℝ fF z‖ < 1 / 10) (x : I × I) :
    (HhF g hg hginj hcl x : H × H) = frameVal g x.1 x.2 := rfl

theorem main_contra (g : ℂ → ℝ × ℂ) (hg : ContDiff ℝ 1 g)
    (hginj : ∀ z, Function.Injective (fderiv ℝ g z))
    (hcl : ∀ z, ‖fderiv ℝ g z - fderiv ℝ fF z‖ < 1 / 10) : False := by
  apply no_null (HhF g hg hginj hcl)
  · intro θ
    apply Subtype.ext
    rw [HhF_apply, HhF_apply]
    show frameOf (Mop g 0 θ) = frameOf (Mop g 0 0)
    rw [Mop_zero, Mop_zero]
  · intro s
    apply Subtype.ext
    rw [HhF_apply, HhF_apply]
    show frameOf (Mop g s 0) = frameOf (Mop g s 1)
    simp only [Mop, zc_zero_one]
  · intro θ
    rw [HhF_apply]
    show frameOf (Mop g 1 θ) = rotFun (Qt θ)
    rw [Mop_one, frame_circle _ (zc_sq θ), rotFun_Qt]

end

end OMA.P_mo_311111

open OMA.P_mo_311111 in
theorem OMA.solution : type_of% @OMA.S_mo_311111.main := by
  intro hall
  obtain ⟨g, -, hg, hginj, hclose⟩ :=
    hall fF fF_periodic contDiff_fF (1 / 10) (by norm_num)
  exact main_contra g hg hginj (fun z => (hclose z).2)
