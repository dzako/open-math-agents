import OMAStatements.S_mo_396911
import Mathlib

namespace MO396911P

open Finset

def sg (β : Bool) : ℝ := if β then 1 else -1

lemma sg_sq (β : Bool) : sg β ^ 2 = 1 := by cases β <;> simp [sg]

noncomputable def yy (m : ℕ) (b : Bool) (s : Fin m → Bool) (i : Bool × Fin m) : ℝ :=
  if b = i.1 then sg (s i.2) else 0

lemma inner_eq {m : ℕ} (v : Bool × Fin m → ℝ) (b : Bool) (s : Fin m → Bool) :
    ∑ i, v i * yy m b s i = ∑ j, v (b, j) * sg (s j) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  cases b <;> simp [yy]

lemma sum_sq_split {m : ℕ} (v : Bool × Fin m → ℝ) :
    ∑ i, v i ^ 2 = ∑ j, v (true, j) ^ 2 + ∑ j, v (false, j) ^ 2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]

lemma sum_exp {m : ℕ} (a : Fin m → ℝ) :
    ∑ s : Fin m → Bool, Real.exp (∑ j, a j * sg (s j)) =
      ∏ j, (Real.exp (a j) + Real.exp (-a j)) := by
  have h : ∀ j, Real.exp (a j) + Real.exp (-a j) = ∑ β : Bool, Real.exp (a j * sg β) := by
    intro j
    rw [Fintype.sum_bool]
    simp [sg]
  simp_rw [h]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro s _
  rw [Real.exp_sum]

lemma two_cosh_le (x : ℝ) : Real.exp x + Real.exp (-x) ≤ 2 * Real.exp (x ^ 2 / 2) := by
  have := Real.cosh_le_exp_half_sq x
  rw [Real.cosh_eq] at this
  linarith

lemma block_bound {m : ℕ} (a : Fin m → ℝ) :
    ∑ s : Fin m → Bool, Real.exp (∑ j, a j * sg (s j)) ≤
      2 ^ m * Real.exp ((∑ j, a j ^ 2) / 2) := by
  rw [sum_exp]
  calc ∏ j, (Real.exp (a j) + Real.exp (-a j))
      ≤ ∏ j, (2 * Real.exp (a j ^ 2 / 2)) :=
        Finset.prod_le_prod (fun j _ => by positivity) (fun j _ => two_cosh_le (a j))
    _ = 2 ^ m * Real.exp ((∑ j, a j ^ 2) / 2) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.exp_sum, Finset.sum_div]

lemma card_fun (m : ℕ) : (Fintype.card (Fin m → Bool) : ℝ) = 2 ^ m := by
  simp [Fintype.card_fun]

lemma sum_const' {m : ℕ} (c : ℝ) : ∑ _s : Fin m → Bool, c = 2 ^ m * c := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_fun]

lemma mean_const {m : ℕ} (c : ℝ) : OMA.S_mo_396911.mean (m := m) (fun _ _ => c) = c := by
  unfold OMA.S_mo_396911.mean
  simp only [sum_const']
  field_simp
  ring

lemma sum_sg (m : ℕ) (j : Fin m) : ∑ s : Fin m → Bool, sg (s j) = 0 := by
  let e : (Fin m → Bool) ≃ (Fin m → Bool) :=
    ⟨fun s i => !s i, fun s i => !s i, fun s => by funext i; simp, fun s => by funext i; simp⟩
  have h : ∑ s : Fin m → Bool, sg (s j) = ∑ s : Fin m → Bool, -sg (s j) := by
    apply Fintype.sum_equiv e
    intro s
    show sg (s j) = -sg (!s j)
    cases s j <;> simp [sg]
  rw [Finset.sum_neg_distrib] at h
  linarith

end MO396911P

open MO396911P in
theorem OMA.solution : type_of% @OMA.S_mo_396911.main := by
  intro K hK
  set m : ℕ := Nat.ceil (4 * K ^ 2) + 1 with hm
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hmK : 4 * K ^ 2 ≤ (m : ℝ) := by
    have := Nat.le_ceil (4 * K ^ 2)
    rw [hm]; push_cast; linarith
  refine ⟨m, hm0, yy m, fun i => if i.1 = false then 1 / Real.sqrt m else 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs
    · positivity
    · exact le_refl 0
  · rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Bool.true_eq_false, if_false, if_true, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_add, div_pow, one_pow,
      Real.sq_sqrt hmR.le]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · rintro ⟨c, j⟩
    unfold OMA.S_mo_396911.mean
    cases c <;> simp [yy, sum_sg]
  · intro b s
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    cases b <;> simp [yy, sg_sq]
  · intro v t
    unfold OMA.S_mo_396911.mean
    simp_rw [inner_eq]
    have hb : ∀ b : Bool, ∑ s : Fin m → Bool, Real.exp (t * ∑ j, v (b, j) * sg (s j)) ≤
        2 ^ m * Real.exp (t ^ 2 * (∑ i, v i ^ 2) / 2) := by
      intro b
      have hre : ∀ s : Fin m → Bool, t * ∑ j, v (b, j) * sg (s j) =
          ∑ j, (t * v (b, j)) * sg (s j) := by
        intro s; rw [Finset.mul_sum]; congr 1; funext j; ring
      simp_rw [hre]
      refine (block_bound (fun j => t * v (b, j))).trans ?_
      gcongr
      have hsplit := sum_sq_split v
      have h1 : ∑ j, (t * v (b, j)) ^ 2 = t ^ 2 * ∑ j, v (b, j) ^ 2 := by
        rw [Finset.mul_sum]; congr 1; funext j; ring
      have h2 : ∑ j, v (b, j) ^ 2 ≤ ∑ i, v i ^ 2 := by
        rw [hsplit]
        have := Finset.sum_nonneg (fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) =>
          sq_nonneg (v (true, j)))
        have := Finset.sum_nonneg (fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) =>
          sq_nonneg (v (false, j)))
        cases b <;> linarith
      rw [h1]
      have := mul_le_mul_of_nonneg_left h2 (sq_nonneg t)
      linarith
    have := add_le_add (hb false) (hb true)
    rw [div_le_iff₀ (by positivity)]
    linarith
  · have hmean : ∀ i : Bool × Fin m,
        OMA.S_mo_396911.mean (fun b s => yy m b s i ^ 2) = 1 / 2 := by
      rintro ⟨c, j⟩
      unfold OMA.S_mo_396911.mean
      cases c <;> simp [yy, sg_sq, sum_const'] <;> field_simp <;> ring
    simp_rw [hmean]
    have hval : ∀ (b : Bool) (s : Fin m → Bool),
        |∑ i, (if i.1 = false then 1 / Real.sqrt m else 0) * (yy m b s i ^ 2 - 1 / 2)| / K =
          Real.sqrt m / 2 / K := by
      intro b s
      congr 1
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have hs : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hmR).ne'
      have hsq' : (m : ℝ) * (1 / Real.sqrt m) = Real.sqrt m := by
        rw [mul_one_div, div_eq_iff hs, Real.mul_self_sqrt hmR.le]
      have e0 : ∀ j : Fin m, (if ((true, j) : Bool × Fin m).1 = false then 1 / Real.sqrt m else 0) *
          (yy m b s (true, j) ^ 2 - 1 / 2) = 0 := by
        intro j; simp
      have e1 : ∀ j : Fin m, (if ((false, j) : Bool × Fin m).1 = false then 1 / Real.sqrt m else 0) *
          (yy m b s (false, j) ^ 2 - 1 / 2) =
            1 / Real.sqrt m * ((if b = false then (1 : ℝ) else 0) - 1 / 2) := by
        intro j; cases b <;> simp [yy, sg_sq]
      rw [Finset.sum_congr rfl (fun j _ => e0 j), Finset.sum_congr rfl (fun j _ => e1 j),
        Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      cases b
      · have h' : (m : ℝ) * (1 / Real.sqrt m * ((if false = false then (1 : ℝ) else 0) - 1 / 2)) =
            Real.sqrt m / 2 := by
          rw [if_pos rfl, ← mul_assoc, hsq']; ring
        rw [h', abs_of_pos (by positivity)]
      · have h' : (m : ℝ) * (1 / Real.sqrt m * ((if true = false then (1 : ℝ) else 0) - 1 / 2)) =
            -(Real.sqrt m / 2) := by
          rw [if_neg (by decide), ← mul_assoc, hsq']; ring
        rw [h', abs_neg, abs_of_pos (by positivity)]
    simp_rw [hval]
    rw [mean_const]
    have hsK : 2 * K ≤ Real.sqrt m := by
      rw [show 2 * K = Real.sqrt ((2 * K) ^ 2) by rw [Real.sqrt_sq (by linarith)]]
      apply Real.sqrt_le_sqrt
      nlinarith
    have h1 : 1 ≤ Real.sqrt m / 2 / K := by
      rw [div_div, le_div_iff₀ (by linarith)]
      linarith
    have h2 := Real.exp_le_exp.mpr h1
    have h3 := Real.exp_one_gt_d9
    linarith
