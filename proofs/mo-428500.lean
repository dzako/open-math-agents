import OMAStatements.S_mo_428500
import Mathlib

namespace OMA.P428500
open OMA.S_mo_428500 Matrix

variable {q : ℂ} {n : ℕ}

lemma mem_spec (X : Mat n) (μ : ℂ) (v : Fin n → ℂ) (hv : v ≠ 0) (hX : X *ᵥ v = μ • v) :
    μ ∈ spectrum ℂ X := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨v, hv, ?_⟩
  rw [sub_mulVec, hX, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, sub_self]

lemma Xd (x : Rep q n) : x.b * x.c * x.d = q ^ 2 • (x.d * (x.b * x.c)) := by
  rw [mul_assoc, x.cd, mul_smul_comm, ← mul_assoc, x.bd, smul_mul_assoc, smul_smul, mul_assoc,
    pow_two]

lemma isUnit_a (x : Rep q n) (hq : ∀ k : ℕ, q ^ (2 * k + 2) ≠ 1)
    (hinj : Function.Injective (fun k : ℕ => q ^ (2 * k))) : IsUnit x.a := by
  set X := x.b * x.c with hXdef
  have hXd : X * x.d = q ^ 2 • (x.d * X) := Xd x
  have h1X : IsUnit (1 - X) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hXv : X *ᵥ v = v := by
      rw [sub_mulVec, one_mulVec, sub_eq_zero] at hv0; exact hv0.symm
    have key : ∀ k : ℕ, (x.d ^ k) *ᵥ v ≠ 0 ∧
        X *ᵥ ((x.d ^ k) *ᵥ v) = q ^ (2 * k) • ((x.d ^ k) *ᵥ v) := by
      intro k
      induction k with
      | zero => simp [hv, hXv]
      | succ k ih =>
        obtain ⟨hw0, hXw⟩ := ih
        set w := (x.d ^ k) *ᵥ v
        have hsplit : (x.d ^ (k + 1)) *ᵥ v = x.d *ᵥ w := by
          rw [pow_succ', ← mulVec_mulVec]
        rw [hsplit]
        constructor
        · intro hz
          have : x.a *ᵥ (x.d *ᵥ w) = (1 - q ^ (2 * k + 2)) • w := by
            rw [mulVec_mulVec, x.ad, sub_mulVec, one_mulVec, smul_mulVec, ← hXdef, hXw,
              smul_smul, sub_smul, one_smul]
            ring_nf
          rw [hz, mulVec_zero] at this
          exact smul_ne_zero (sub_ne_zero.2 (hq k).symm) hw0 this.symm
        · rw [mulVec_mulVec, hXd, smul_mulVec, ← mulVec_mulVec, hXw, mulVec_smul, smul_smul]
          congr 1
          ring
    have hinf : (spectrum ℂ X).Infinite :=
      Set.infinite_of_injective_forall_mem hinj
        (fun k => mem_spec X _ _ (key k).1 (key k).2)
    exact hinf (Matrix.finite_spectrum X)
  have hda : IsUnit (x.d * x.a) := by rw [x.da]; exact h1X
  rw [Matrix.isUnit_iff_isUnit_det] at hda ⊢
  rw [Matrix.det_mul] at hda
  exact isUnit_of_mul_isUnit_right hda

lemma Rep.ext' (x y : Rep q n) (ha : x.a = y.a) (hd : x.d = y.d) (hb : x.b = y.b)
    (hc : x.c = y.c) : x = y := by
  cases x; cases y; simp only at ha hd hb hc; subst ha hd hb hc; rfl

lemma Data.ext' (x y : Data q n) (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; simp only at ha hb hc; subst ha hb hc; rfl

noncomputable def toD (hq : ∀ k : ℕ, q ^ (2 * k + 2) ≠ 1)
    (hinj : Function.Injective (fun k : ℕ => q ^ (2 * k))) (x : Rep q n) : Data q n where
  a := (isUnit_a x hq hinj).unit
  b := x.b
  c := x.c
  bc := x.bc
  ab := x.ab
  ac := x.ac

lemma comm_inv (D : Data q n) (y : Mat n) (hy : (D.a : Mat n) * y = q • (y * D.a)) :
    y * ↑D.a⁻¹ = q • (↑D.a⁻¹ * y) := by
  have h := congrArg (fun z => (↑D.a⁻¹ : Mat n) * z * ↑D.a⁻¹) hy
  simp only [← mul_assoc, Units.inv_mul, one_mul, smul_mul_assoc, mul_smul_comm] at h
  rw [mul_assoc, Units.mul_inv, mul_one] at h
  exact h

lemma aX (D : Data q n) : (D.a : Mat n) * (D.b * D.c) = q ^ 2 • (D.b * D.c * D.a) := by
  rw [← mul_assoc, D.ab, smul_mul_assoc, mul_assoc, D.ac, mul_smul_comm, smul_smul, pow_two,
    mul_assoc]

noncomputable def ofD (D : Data q n) : Rep q n where
  a := D.a
  d := (1 - D.b * D.c) * ↑D.a⁻¹
  b := D.b
  c := D.c
  bc := D.bc
  ab := D.ab
  ac := D.ac
  bd := by
    have hbX : D.b * (1 - D.b * D.c) = (1 - D.b * D.c) * D.b := by
      rw [mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, mul_assoc D.b D.c D.b, ← D.bc,
        mul_assoc]
    rw [← mul_assoc, hbX, mul_assoc, comm_inv D D.b D.ab, mul_smul_comm, mul_assoc]
  cd := by
    have hcX : D.c * (1 - D.b * D.c) = (1 - D.b * D.c) * D.c := by
      rw [mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, ← D.bc, mul_assoc]
    rw [← mul_assoc, hcX, mul_assoc, comm_inv D D.c D.ac, mul_smul_comm, mul_assoc]
  da := by rw [mul_assoc, Units.inv_mul, mul_one]
  ad := by
    rw [← mul_assoc, mul_sub, mul_one, aX, sub_mul, Units.mul_inv, smul_mul_assoc, mul_assoc,
      Units.mul_inv, mul_one]

end OMA.P428500

open OMA.S_mo_428500 OMA.P428500 in
theorem OMA.solution : type_of% @OMA.S_mo_428500.main := by
  intro r hr0 hr1 n q
  have hr2pos : 0 < r ^ 2 := by have : r ≠ 0 := abs_pos.1 hr0; positivity
  have hr2lt : r ^ 2 < 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg r]
  have hqk : ∀ k : ℕ, q ^ (2 * k) = (((r ^ 2) ^ k : ℝ) : ℂ) := by
    intro k; simp [q, pow_mul]
  have hq : ∀ k : ℕ, q ^ (2 * k + 2) ≠ 1 := by
    intro k
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, hqk]
    intro h
    have h' : (r ^ 2) ^ (k + 1) = 1 := by exact_mod_cast h
    have : (r ^ 2) ^ (k + 1) < 1 := pow_lt_one₀ hr2pos.le hr2lt (by omega)
    linarith
  have hinj : Function.Injective (fun k : ℕ => q ^ (2 * k)) := by
    intro k l h
    simp only [hqk] at h
    exact pow_right_injective₀ hr2pos hr2lt.ne (Complex.ofReal_injective h)
  have hda : ∀ x : Rep q n, ∀ d', d' * x.a = 1 - x.b * x.c → d' = x.d := by
    intro x d' h
    exact ((isUnit_a x hq hinj).mul_left_inj).1 (h.trans x.da.symm)
  let e : Rep q n ≃ Data q n :=
    { toFun := toD hq hinj
      invFun := ofD
      left_inv := by
        intro x
        refine Rep.ext' _ _ rfl ?_ rfl rfl
        apply hda
        show (1 - x.b * x.c) * ↑(isUnit_a x hq hinj).unit⁻¹ * x.a = _
        rw [mul_assoc]
        have : (↑(isUnit_a x hq hinj).unit⁻¹ : Mat n) * x.a = 1 :=
          (isUnit_a x hq hinj).val_inv_mul
        rw [this, mul_one]
      right_inv := by
        intro D
        refine Data.ext' _ _ ?_ rfl rfl
        ext1; rfl }
  refine ⟨e, fun x => ⟨rfl, rfl, rfl⟩, ?_⟩
  intro x y
  constructor
  · rintro ⟨s, h1, h2, h3, h4⟩
    exact ⟨s, h1, h3, h4⟩
  · rintro ⟨s, h1, h3, h4⟩
    refine ⟨s, h1, ?_, h3, h4⟩
    change (s : Mat n) * x.a = y.a * s at h1
    change (s : Mat n) * x.b = y.b * s at h3
    change (s : Mat n) * x.c = y.c * s at h4
    apply ((isUnit_a x hq hinj).mul_left_inj).1
    rw [mul_assoc, x.da, mul_assoc, h1, ← mul_assoc, y.da, mul_sub, sub_mul, mul_one, one_mul,
      ← mul_assoc, h3, mul_assoc, h4, mul_assoc]
