import OMAStatements.S_mo_381228
import Mathlib

namespace OMA.D381228

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem intg (p : ℕ) : Integrable (fun x : ℝ => x ^ p) (gaussianReal 0 1) := by
  have h : MemLp (id : ℝ → ℝ) (p : ℝ≥0∞) (gaussianReal 0 1) := by
    have := memLp_id_gaussianReal (μ := 0) (v := 1) (p : NNReal)
    simpa using this
  refine (h.integrable_norm_pow' ).mono' ?_ ?_
  · exact (continuous_pow p).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by simp [norm_pow]

noncomputable def Mo (j : ℕ) : ℝ := ∫ x, x ^ (2 * j) ∂(gaussianReal 0 1)

theorem Mo_formula (j : ℕ) : Mo j = (√(2 * Real.pi))⁻¹ * 2 *
    ((1 / 2 : ℝ) ^ (-(((2 * j : ℕ) : ℝ) + 1) / 2) * (1 / 2) *
      Real.Gamma ((((2 * j : ℕ) : ℝ) + 1) / 2)) := by
  unfold Mo
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [gaussianPDFReal, smul_eq_mul, sub_zero, NNReal.coe_one, mul_one]
  set f : ℝ → ℝ := fun t => t ^ (((2 * j : ℕ) : ℝ)) * Real.exp (-(1 / 2) * t ^ (2 : ℝ)) with hf
  have h1 : (fun x : ℝ => (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * x ^ (2 * j)) =
      fun x => (√(2 * Real.pi))⁻¹ * f |x| := by
    funext x
    rw [hf]
    simp only
    rw [Real.rpow_natCast, Real.rpow_two, sq_abs, pow_abs,
      abs_of_nonneg ((even_two_mul j).pow_nonneg x)]
    ring_nf
  rw [h1, integral_const_mul, integral_comp_abs (f := f), hf,
    integral_rpow_mul_exp_neg_mul_rpow (by norm_num)
    (by have := (Nat.cast_nonneg (2 * j) : (0:ℝ) ≤ _); linarith) (by norm_num)]
  ring

theorem Mo_succ (j : ℕ) : Mo (j + 1) = (2 * j + 1) * Mo j := by
  rw [Mo_formula, Mo_formula]
  have hG : Real.Gamma ((((2 * (j + 1) : ℕ) : ℝ) + 1) / 2) =
      ((2 * j + 1) / 2) * Real.Gamma ((((2 * j : ℕ) : ℝ) + 1) / 2) := by
    rw [show (((2 * (j + 1) : ℕ) : ℝ) + 1) / 2 = (((2 * j : ℕ) : ℝ) + 1) / 2 + 1 by push_cast; ring]
    rw [Real.Gamma_add_one (by positivity)]
    push_cast; ring
  have hP : (1 / 2 : ℝ) ^ (-(((2 * (j + 1) : ℕ) : ℝ) + 1) / 2) =
      2 * (1 / 2 : ℝ) ^ (-(((2 * j : ℕ) : ℝ) + 1) / 2) := by
    rw [show -(((2 * (j + 1) : ℕ) : ℝ) + 1) / 2 = (-(((2 * j : ℕ) : ℝ) + 1) / 2) + (-1) by push_cast; ring,
      Real.rpow_add (by norm_num), Real.rpow_neg_one]
    norm_num
    ring
  rw [hG, hP]
  ring

theorem Mo_zero : Mo 0 = 1 := by simp [Mo]

theorem Mo_nonneg (j : ℕ) : 0 ≤ Mo j :=
  integral_nonneg fun x => (even_two_mul j).pow_nonneg x

theorem Mo_one : Mo 1 = 1 := by rw [Mo_succ, Mo_zero]; norm_num

theorem Mo_two : Mo 2 = 3 := by rw [Mo_succ, Mo_one]; norm_num


section multi
variable (m : ℕ)

noncomputable abbrev μm : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ : Fin (m + 1) => gaussianReal 0 1

theorem prod_one {β : Type*} [CommMonoid β] (i : Fin (m + 1)) (F : Fin (m + 1) → β)
    (h : ∀ j, j ≠ i → F j = 1) : ∏ j, F j = F i := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finset.prod_eq_one, mul_one]
  intro j hj
  exact h j (Finset.ne_of_mem_erase hj)

theorem prod_two {β : Type*} [CommMonoid β] (i l : Fin (m + 1)) (hil : i ≠ l) (F : Fin (m + 1) → β)
    (h : ∀ j, j ≠ i → j ≠ l → F j = 1) : ∏ j, F j = F i * F l := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hil.symm, Finset.mem_univ l⟩),
    Finset.prod_eq_one, mul_one]
  intro j hj
  exact h j (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj)

theorem coord1 (i : Fin (m + 1)) (p : ℕ) :
    Integrable (fun ω : Fin (m + 1) → ℝ => ω i ^ p) (μm m) ∧
    ∫ ω, ω i ^ p ∂(μm m) = ∫ x, x ^ p ∂(gaussianReal 0 1) := by
  classical
  let f : Fin (m + 1) → ℝ → ℝ := fun j x => if j = i then x ^ p else 1
  have hf : ∀ j, Integrable (f j) (gaussianReal 0 1) := by
    intro j; by_cases hj : j = i
    · simp only [f, hj, if_true]; exact intg p
    · simp only [f, hj, if_false]; exact integrable_const _
  have heq : (fun ω : Fin (m + 1) → ℝ => ω i ^ p) = fun ω => ∏ j, f j (ω j) := by
    funext ω
    rw [prod_one m i (fun j => f j (ω j)) (fun j hj => by simp [f, hj])]
    simp [f]
  rw [heq]
  refine ⟨Integrable.fintype_prod hf, ?_⟩
  rw [integral_fintype_prod_eq_prod, prod_one m i _ (fun j hj => by simp [f, hj])]
  simp [f]

theorem coord2 (i l : Fin (m + 1)) (hil : i ≠ l) (p q : ℕ) :
    Integrable (fun ω : Fin (m + 1) → ℝ => ω i ^ p * ω l ^ q) (μm m) ∧
    ∫ ω, ω i ^ p * ω l ^ q ∂(μm m) =
      (∫ x, x ^ p ∂(gaussianReal 0 1)) * ∫ x, x ^ q ∂(gaussianReal 0 1) := by
  classical
  let f : Fin (m + 1) → ℝ → ℝ := fun j x => if j = i then x ^ p else if j = l then x ^ q else 1
  have hf : ∀ j, Integrable (f j) (gaussianReal 0 1) := by
    intro j
    by_cases hj : j = i
    · simp only [f, hj, if_true]; exact intg p
    · by_cases hj' : j = l
      · rw [hj']; simp only [f, if_neg (Ne.symm hil), if_pos rfl]; exact intg q
      · simp only [f, hj, hj', if_false]; exact integrable_const _
  have heq : (fun ω : Fin (m + 1) → ℝ => ω i ^ p * ω l ^ q) = fun ω => ∏ j, f j (ω j) := by
    funext ω
    rw [prod_two m i l hil (fun j => f j (ω j)) (fun j hj hj' => by simp [f, hj, hj'])]
    simp [f, hil.symm]
  rw [heq]
  refine ⟨Integrable.fintype_prod hf, ?_⟩
  rw [integral_fintype_prod_eq_prod,
    prod_two m i l hil _ (fun j hj hj' => by simp [f, hj, hj'])]
  simp [f, hil.symm]

theorem pair (i l : Fin (m + 1)) :
    Integrable (fun ω : Fin (m + 1) → ℝ => ω i ^ 2 * ω l ^ 2) (μm m) ∧
    ∫ ω, ω i ^ 2 * ω l ^ 2 ∂(μm m) = if i = l then 3 else 1 := by
  by_cases h : i = l
  · subst h
    have e : (fun ω : Fin (m + 1) → ℝ => ω i ^ 2 * ω i ^ 2) = fun ω => ω i ^ (2 * 2) := by
      funext ω; ring
    rw [e]
    obtain ⟨h1, h2⟩ := coord1 m i (2 * 2)
    refine ⟨h1, ?_⟩
    rw [h2, if_pos rfl]
    exact Mo_two
  · obtain ⟨h1, h2⟩ := coord2 m i l h 2 2
    refine ⟨h1, ?_⟩
    rw [h2, if_neg h]
    have := Mo_one
    unfold Mo at this
    simp only [mul_one] at this
    rw [this, one_mul]

end multi

section quad
variable (m : ℕ)

noncomputable def lam (i : Fin (m + 1)) : ℝ := if i = 0 then 1 else -1 / m

noncomputable def amat : Fin (m + 1) → Fin (m + 1) → ℝ := fun i j => if i = j then lam m i else 0

theorem Q_eq (ω : Fin (m + 1) → ℝ) :
    ∑ i, ∑ j, amat m i j * ω i * ω j = ∑ i, lam m i * ω i ^ 2 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [amat, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

theorem sum_lam (hm : m ≠ 0) : ∑ i, lam m i = 0 := by
  rw [Fin.sum_univ_succ]
  simp only [lam, Fin.succ_ne_zero, if_false, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem sum_lam_sq (hm : m ≠ 0) : ∑ i, lam m i ^ 2 = 1 + 1 / m := by
  rw [Fin.sum_univ_succ]
  simp only [lam, Fin.succ_ne_zero, if_false, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem EQ2 (hm : m ≠ 0) :
    ∫ ω, |∑ i, lam m i * ω i ^ 2| ^ 2 ∂(μm m) = 2 + 2 / m := by
  have e : (fun ω : Fin (m + 1) → ℝ => |∑ i, lam m i * ω i ^ 2| ^ 2) =
      fun ω => ∑ i, ∑ l, lam m i * lam m l * (ω i ^ 2 * ω l ^ 2) := by
    funext ω
    rw [sq_abs, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [e, integral_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun l _ => (pair m i l).1.const_mul _))]
  have e2 : ∀ i, ∫ ω, ∑ l, lam m i * lam m l * (ω i ^ 2 * ω l ^ 2) ∂(μm m) =
      ∑ l, lam m i * lam m l * (if i = l then 3 else 1) := by
    intro i
    rw [integral_finsetSum _ (fun l _ => (pair m i l).1.const_mul _)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_const_mul, (pair m i l).2]
  simp_rw [e2]
  have e3 : ∀ i l : Fin (m + 1), lam m i * lam m l * (if i = l then (3 : ℝ) else 1) =
      lam m i * lam m l + (if i = l then 2 * lam m i ^ 2 else 0) := by
    intro i l
    by_cases h : i = l
    · subst h; simp; ring
    · simp [h]
  simp_rw [e3, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    ← Finset.sum_mul_sum, ← Finset.mul_sum, sum_lam m hm, sum_lam_sq m hm]
  ring

end quad

theorem tangent (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    x ^ (2 * k + 2) - (2 * k + 2) * x ^ (2 * k + 1) * y ≤ (x - y) ^ (2 * k + 2) := by
  by_cases hxy : y ≤ x
  · rcases eq_or_lt_of_le hx with h0 | hpos
    · subst h0
      have : y = 0 := le_antisymm hxy hy
      subst this
      simp
    · have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(y / x) by
        have : y / x ≤ 1 := (div_le_one hpos).mpr hxy
        linarith) (2 * k + 2)
      have := mul_le_mul_of_nonneg_left hb (pow_nonneg hx (2 * k + 2))
      have eL : x ^ (2 * k + 2) * (1 + ((2 * k + 2 : ℕ) : ℝ) * -(y / x)) =
          x ^ (2 * k + 2) - (2 * k + 2) * x ^ (2 * k + 1) * y := by
        rw [pow_succ]; push_cast; field_simp; ring
      have eR : x ^ (2 * k + 2) * (1 + -(y / x)) ^ (2 * k + 2) = (x - y) ^ (2 * k + 2) := by
        rw [← mul_pow]; congr 1; field_simp; ring
      rw [eL, eR] at this
      exact this
  · push Not at hxy
    have h1 : x ^ (2 * k + 2) - (2 * k + 2) * x ^ (2 * k + 1) * y =
        x ^ (2 * k + 1) * (x - (2 * k + 2) * y) := by ring
    have h2 : x - (2 * k + 2) * y ≤ 0 := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    have h3 : 0 ≤ (x - y) ^ (2 * k + 2) := by
      rw [show 2 * k + 2 = 2 * (k + 1) by ring]; exact (even_two_mul _).pow_nonneg _
    rw [h1]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hx _) h2) h3

section low
variable (m : ℕ)

theorem Q_split (ω : Fin (m + 1) → ℝ) :
    ∑ i, lam m i * ω i ^ 2 = ω 0 ^ 2 - ∑ j : Fin m, (1 / (m : ℝ)) * ω j.succ ^ 2 := by
  rw [Fin.sum_univ_succ]
  simp only [lam, Fin.succ_ne_zero, if_false, if_true, one_mul]
  rw [Finset.sum_congr rfl (fun j _ => show (-1 / (m : ℝ)) * ω j.succ ^ 2 =
    -((1 / (m : ℝ)) * ω j.succ ^ 2) by ring), Finset.sum_neg_distrib]
  ring

theorem intQ (hm : m ≠ 0) (n : ℕ) :
    Integrable (fun ω : Fin (m + 1) → ℝ => |∑ i, lam m i * ω i ^ 2| ^ (n + 1)) (μm m) := by
  have hg : Integrable (fun ω : Fin (m + 1) → ℝ =>
      ((m + 1 : ℕ) : ℝ) ^ n * ∑ i, ω i ^ (2 * (n + 1))) (μm m) :=
    (integrable_finsetSum _ fun i _ => (coord1 m i _).1).const_mul _
  refine hg.mono' ((by fun_prop : Continuous fun ω : Fin (m + 1) → ℝ =>
    |∑ i, lam m i * ω i ^ 2| ^ (n + 1)).aestronglyMeasurable) (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_pow, abs_abs]
  have hlam : ∀ i, |lam m i| ≤ 1 := by
    intro i
    unfold lam
    split_ifs
    · simp
    · have : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
      rw [abs_div, abs_neg, abs_one, Nat.abs_cast]
      exact (div_le_one (by linarith)).mpr this
  have h1 : |∑ i, lam m i * ω i ^ 2| ≤ ∑ i, ω i ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (sq_nonneg (ω i))]
    exact mul_le_of_le_one_left (sq_nonneg _) (hlam i)
  have h2 := pow_sum_le_card_mul_sum_pow (s := Finset.univ)
    (f := fun i => ω i ^ 2) (fun i _ => sq_nonneg _) n
  simp only [Finset.card_univ, Fintype.card_fin] at h2
  calc |∑ i, lam m i * ω i ^ 2| ^ (n + 1) ≤ (∑ i, ω i ^ 2) ^ (n + 1) :=
        pow_le_pow_left₀ (abs_nonneg _) h1 _
    _ ≤ _ := h2
    _ = _ := by
        push_cast
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← pow_mul]

theorem lower (hm : m ≠ 0) (k : ℕ) :
    (2 * k + 1) * Mo (2 * k + 1) ≤
      ∫ ω, |∑ i, lam m i * ω i ^ 2| ^ (2 * (k + 1)) ∂(μm m) := by
  set L : (Fin (m + 1) → ℝ) → ℝ := fun ω => ω 0 ^ (2 * (2 * k + 2)) -
    ∑ j : Fin m, ((2 * k + 2) * (1 / (m : ℝ))) * (ω 0 ^ (2 * (2 * k + 1)) * ω j.succ ^ 2) with hL
  have hpt : ∀ ω, L ω ≤ |∑ i, lam m i * ω i ^ 2| ^ (2 * (k + 1)) := by
    intro ω
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, (show Even (2 * k + 2) from ⟨k + 1, by ring⟩).pow_abs,
      Q_split]
    have hY : 0 ≤ ∑ j : Fin m, (1 / (m : ℝ)) * ω j.succ ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (sq_nonneg _)
    refine le_trans (le_of_eq ?_) (tangent (ω 0 ^ 2) _ (sq_nonneg _) hY k)
    simp only [hL, Finset.mul_sum, ← pow_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hLi : Integrable L (μm m) := by
    refine (coord1 m 0 _).1.sub (integrable_finsetSum _ fun j _ => ?_)
    exact (coord2 m 0 j.succ (Fin.succ_ne_zero j).symm _ _).1.const_mul _
  have hLv : ∫ ω, L ω ∂(μm m) = Mo (2 * k + 2) - (2 * k + 2) * Mo (2 * k + 1) := by
    rw [hL, integral_sub (coord1 m 0 _).1 (integrable_finsetSum _ fun j _ =>
      (coord2 m 0 j.succ (Fin.succ_ne_zero j).symm _ _).1.const_mul _),
      integral_finsetSum _ fun j _ =>
      (coord2 m 0 j.succ (Fin.succ_ne_zero j).symm _ _).1.const_mul _, (coord1 m 0 _).2]
    have hj : ∀ j : Fin m, ∫ ω, ((2 * k + 2) * (1 / (m : ℝ))) *
        (ω 0 ^ (2 * (2 * k + 1)) * ω j.succ ^ 2) ∂(μm m) =
        ((2 * k + 2) * (1 / (m : ℝ))) * Mo (2 * k + 1) := by
      intro j
      rw [integral_const_mul, (coord2 m 0 j.succ (Fin.succ_ne_zero j).symm _ _).2]
      have h1 := Mo_one
      unfold Mo at h1 ⊢
      simp only [mul_one] at h1
      rw [h1, mul_one]
    simp_rw [hj]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold Mo
    have : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    field_simp
  have hmono := integral_mono hLi (intQ m hm (2 * k + 1)) (fun ω => by
    have := hpt ω
    rwa [show 2 * (k + 1) = 2 * k + 1 + 1 by ring] at this)
  rw [hLv] at hmono
  have hs : Mo (2 * k + 2) = (2 * ((2 * k + 1 : ℕ) : ℝ) + 1) * Mo (2 * k + 1) := Mo_succ _
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
  push_cast at hs
  linarith

end low

section growth

theorem Mo_ge_one (j : ℕ) : 1 ≤ Mo j := by
  induction j with
  | zero => rw [Mo_zero]
  | succ j ih =>
    rw [Mo_succ]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith

theorem exp_bound (k : ℕ) :
    (((k + 1 + 1 : ℕ) : ℝ)) ^ (2 * (k + 1)) ≤ 7.3891 * (((k + 1 : ℕ) : ℝ)) ^ (2 * (k + 1)) := by
  set K : ℝ := ((k + 1 : ℕ) : ℝ) with hK
  have hKpos : 0 < K := by rw [hK]; positivity
  have hcast : (((k + 1 + 1 : ℕ) : ℝ)) = K + 1 := by rw [hK]; push_cast; ring
  rw [hcast]
  have h1 : K + 1 ≤ K * Real.exp (1 / K) := by
    have := Real.add_one_le_exp (1 / K)
    have e : K + 1 = K * (1 / K + 1) := by field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left this hKpos.le
  have h2 := pow_le_pow_left₀ (by positivity) h1 (2 * (k + 1))
  have h3 : (K * Real.exp (1 / K)) ^ (2 * (k + 1)) = K ^ (2 * (k + 1)) * Real.exp 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    rw [hK]; push_cast; field_simp
  have h4 : Real.exp 2 < 7.3891 := by
    have := Real.exp_one_lt_d9
    have e : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    have h0 : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  rw [h3] at h2
  have : 0 ≤ K ^ (2 * (k + 1)) := by positivity
  nlinarith

noncomputable def β : ℝ := 2 + 2 / 100

noncomputable def uu (k : ℕ) : ℝ := (2 * k + 1) * Mo (2 * k + 1)

noncomputable def vv (k : ℕ) : ℝ := (((k + 1 : ℕ) : ℝ)) ^ (2 * (k + 1)) * β ^ (k + 1)

theorem vv_pos (k : ℕ) : 0 < vv k := by
  unfold vv β; positivity

theorem uu_pos (k : ℕ) : 0 < uu k := by
  unfold uu; have := Mo_ge_one (2 * k + 1); positivity

theorem step (k : ℕ) (hk : 99 ≤ k) : (21 / 20 : ℝ) * uu k * vv (k + 1) ≤ uu (k + 1) * vv k := by
  have hM := Mo_ge_one (2 * k + 1)
  have hs : Mo (2 * (k + 1) + 1) = (4 * k + 5) * (4 * k + 3) * Mo (2 * k + 1) := by
    rw [show 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 by ring, Mo_succ, Mo_succ]
    push_cast; ring
  have hE := exp_bound k
  set K : ℝ := ((k + 1 : ℕ) : ℝ) with hK
  set P : ℝ := K ^ (2 * (k + 1)) with hP
  have hKk : K = k + 1 := by rw [hK]; push_cast; ring
  have hk' : (99 : ℝ) ≤ k := by exact_mod_cast hk
  have hv1 : vv (k + 1) = (((k + 1 + 1 : ℕ) : ℝ)) ^ (2 * (k + 1)) * (K + 1) ^ 2 * β ^ (k + 1) * β := by
    unfold vv
    rw [show 2 * (k + 1 + 1) = 2 * (k + 1) + 2 by ring, pow_add, pow_succ β (k + 1)]
    have : (((k + 1 + 1 : ℕ) : ℝ)) = K + 1 := by rw [hKk]; push_cast; ring
    rw [this]; ring
  have hv0 : vv k = P * β ^ (k + 1) := rfl
  have hu1 : uu (k + 1) = (2 * k + 3) * ((4 * k + 5) * (4 * k + 3)) * Mo (2 * k + 1) := by
    unfold uu; rw [hs]; push_cast; ring
  have hu0 : uu k = (2 * k + 1) * Mo (2 * k + 1) := rfl
  rw [hv1, hv0, hu1, hu0]
  have hB : 0 < β ^ (k + 1) := by unfold β; positivity
  have hPpos : 0 < P := by rw [hP]; positivity
  have hpoly : (21 / 20 : ℝ) * (2 * k + 1) * (7.3891 * (K + 1) ^ 2 * β) ≤
      (2 * k + 3) * ((4 * k + 5) * (4 * k + 3)) := by
    rw [hKk]; unfold β; nlinarith
  have hA : 0 ≤ (21 / 20 : ℝ) * (2 * k + 1) * Mo (2 * k + 1) * ((K + 1) ^ 2 * β ^ (k + 1) * β) := by
    unfold β; positivity
  calc (21 / 20 : ℝ) * ((2 * k + 1) * Mo (2 * k + 1)) *
        ((((k + 1 + 1 : ℕ) : ℝ)) ^ (2 * (k + 1)) * (K + 1) ^ 2 * β ^ (k + 1) * β)
      = ((21 / 20 : ℝ) * (2 * k + 1) * Mo (2 * k + 1) * ((K + 1) ^ 2 * β ^ (k + 1) * β)) *
          (((k + 1 + 1 : ℕ) : ℝ)) ^ (2 * (k + 1)) := by ring
    _ ≤ ((21 / 20 : ℝ) * (2 * k + 1) * Mo (2 * k + 1) * ((K + 1) ^ 2 * β ^ (k + 1) * β)) *
          (7.3891 * P) := mul_le_mul_of_nonneg_left hE hA
    _ = ((21 / 20 : ℝ) * (2 * k + 1) * (7.3891 * (K + 1) ^ 2 * β)) *
          (Mo (2 * k + 1) * P * β ^ (k + 1)) := by ring
    _ ≤ ((2 * k + 3) * ((4 * k + 5) * (4 * k + 3))) * (Mo (2 * k + 1) * P * β ^ (k + 1)) :=
        mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ = _ := by ring

theorem iter (j : ℕ) : (21 / 20 : ℝ) ^ j * uu 99 * vv (99 + j) ≤ uu (99 + j) * vv 99 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hs := step (99 + j) (by omega)
    have h1 := vv_pos (99 + j)
    have h2 := vv_pos (99 + j + 1)
    have h3 := vv_pos 99
    have h4 := uu_pos 99
    rw [show 99 + (j + 1) = 99 + j + 1 by ring]
    have key : ((21 / 20 : ℝ) ^ (j + 1) * uu 99 * vv (99 + j + 1)) * vv (99 + j) ≤
        (uu (99 + j + 1) * vv 99) * vv (99 + j) := by
      calc ((21 / 20 : ℝ) ^ (j + 1) * uu 99 * vv (99 + j + 1)) * vv (99 + j)
          = (21 / 20) * vv (99 + j + 1) * ((21 / 20 : ℝ) ^ j * uu 99 * vv (99 + j)) := by ring
        _ ≤ (21 / 20) * vv (99 + j + 1) * (uu (99 + j) * vv 99) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = ((21 / 20) * uu (99 + j) * vv (99 + j + 1)) * vv 99 := by ring
        _ ≤ (uu (99 + j + 1) * vv (99 + j)) * vv 99 := mul_le_mul_of_nonneg_right hs h3.le
        _ = _ := by ring
    exact le_of_mul_le_mul_right key h1

end growth

end OMA.D381228

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381228.main) := by
  rintro ⟨C, hC⟩
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (C * OMA.D381228.vv 99 / OMA.D381228.uu 99)
    (by norm_num : (1 : ℝ) < 21 / 20)
  set k := 99 + j with hk
  have hit := OMA.D381228.iter j
  have hu := OMA.D381228.uu_pos 99
  have hv := OMA.D381228.vv_pos 99
  have hvk := OMA.D381228.vv_pos k
  have hbig : C * OMA.D381228.vv k < OMA.D381228.uu k := by
    have h1 : C * OMA.D381228.vv 99 < (21 / 20 : ℝ) ^ j * OMA.D381228.uu 99 := by
      rwa [div_lt_iff₀ hu] at hj
    have h2 : C * OMA.D381228.vv 99 * OMA.D381228.vv k <
        (21 / 20 : ℝ) ^ j * OMA.D381228.uu 99 * OMA.D381228.vv k :=
      mul_lt_mul_of_pos_right h1 hvk
    have h3 : C * OMA.D381228.vv k * OMA.D381228.vv 99 < OMA.D381228.uu k * OMA.D381228.vv 99 := by
      nlinarith
    exact lt_of_mul_lt_mul_right h3 hv.le
  have h := hC (100 + 1) (k + 1) (OMA.D381228.amat 100)
  simp only [OMA.D381228.Q_eq] at h
  rw [OMA.D381228.EQ2 100 (by norm_num)] at h
  have hl := OMA.D381228.lower 100 (by norm_num) k
  have : OMA.D381228.uu k ≤ C * OMA.D381228.vv k := by
    unfold OMA.D381228.uu OMA.D381228.vv OMA.D381228.β
    have e : (2 : ℝ) + 2 / ((100 : ℕ) : ℝ) = 2 + 2 / 100 := by norm_num
    rw [e] at h
    calc (2 * (k : ℝ) + 1) * OMA.D381228.Mo (2 * k + 1) ≤ _ := hl
      _ ≤ _ := h
      _ = _ := by ring
  linarith
