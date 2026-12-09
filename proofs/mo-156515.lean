import OMAStatements.S_mo_156515
import Mathlib

namespace MO156515Aux

open OMA.S_mo_156515

theorem least_one (p q : ℝ) (hq : 0 < q) (h : 6 * q ≤ 5 * p) :
    IsLeast (Set.range (fun t => p * edgeCost (1 - t) + q * edgeCost t)) (q * (11 / 10)) := by
  constructor
  · exact ⟨1, by norm_num [edgeCost]⟩
  · rintro _ ⟨t, rfl⟩
    simp only [edgeCost]
    have hp : 0 ≤ p := by linarith
    have h1 : t ≤ |t| := le_abs_self t
    have h3 : 1 - t ≤ |1 - t| := le_abs_self (1 - t)
    have h2 : 0 ≤ |1 - t| := abs_nonneg _
    have e1 := mul_le_mul_of_nonneg_left h1 hq.le
    have e2 := mul_nonneg hq.le (sq_nonneg (t - 1))
    have e3 := mul_nonneg hp (sq_nonneg (1 - t))
    rcases le_total 0 (1 - t) with ht | ht
    · have e4 := mul_le_mul_of_nonneg_left h3 hp
      have e5 := mul_nonneg (sub_nonneg.2 h) ht
      nlinarith
    · have e4 := mul_nonneg hp h2
      have e5 := mul_nonneg hq.le (neg_nonneg.2 ht)
      nlinarith

theorem least_zero (p q : ℝ) (hp : 0 < p) (h : 6 * p ≤ 5 * q) :
    IsLeast (Set.range (fun t => p * edgeCost (1 - t) + q * edgeCost t)) (p * (11 / 10)) := by
  constructor
  · exact ⟨0, by norm_num [edgeCost]⟩
  · rintro _ ⟨t, rfl⟩
    simp only [edgeCost]
    have hq : 0 ≤ q := by linarith
    have h1 : -t ≤ |t| := neg_le_abs t
    have h3 : 1 - t ≤ |1 - t| := le_abs_self (1 - t)
    have h2 : 0 ≤ |t| := abs_nonneg _
    have e1 := mul_le_mul_of_nonneg_left h3 hp.le
    have e2 := mul_nonneg hp.le (sq_nonneg t)
    have e3 := mul_nonneg hq (sq_nonneg t)
    rcases le_total 0 t with ht | ht
    · have e4 := mul_le_mul_of_nonneg_left (le_abs_self t) hq
      have e5 := mul_nonneg (sub_nonneg.2 h) ht
      nlinarith
    · have e4 := mul_nonneg hq h2
      have e5 := mul_nonneg hp.le (neg_nonneg.2 ht)
      have e6 := mul_nonneg hq (sq_nonneg t)
      nlinarith

end MO156515Aux

open MO156515Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_156515.main) := by
  intro H
  have := H 10 1 1 20 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    ⟨(1 + 1) * (11 / 10), 1 * (11 / 10), 1 * (11 / 10),
      ⟨least_one 10 (1 + 1) (by norm_num) (by norm_num),
        least_zero 1 (10 + 1) (by norm_num) (by norm_num),
        least_one (10 + 1) 1 (by norm_num) (by norm_num)⟩,
      ⟨least_one 20 (1 + 1) (by norm_num) (by norm_num),
        least_zero 1 (20 + 1) (by norm_num) (by norm_num),
        least_one (20 + 1) 1 (by norm_num) (by norm_num)⟩⟩
  have h := congrArg Prod.fst this
  norm_num at h
