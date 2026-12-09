import OMAStatements.S_mo_370511
import Mathlib

open Finset PowerSeries
open scoped ArithmeticFunction.Moebius

namespace OMA.S_mo_370511_pf

open OMA.S_mo_370511

theorem split_congr {f f' g g' : ℕ → ℚ} {k : ℕ} (hf : ∀ s ≤ k, f s = f' s)
    (hg : ∀ s ≤ k, g s = g' s) : split f g k = split f' g' k := by
  unfold split
  refine sum_congr rfl fun s hs => ?_
  rw [mem_range] at hs
  rw [hf s (by omega), hg (k - s) (by omega)]

theorem labels_mul (F G : Series) (k : ℕ) :
    labels (F * G) k = split (labels F) (labels G) k := by
  unfold labels split
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [mem_range] at hs
  have h := Nat.choose_mul_factorial_mul_factorial (show s ≤ k by omega)
  rw [← h]
  push_cast
  ring

theorem labels_one (k : ℕ) : labels 1 k = if k = 0 then 1 else 0 := by
  unfold labels
  rw [coeff_one]
  split_ifs with h
  · subst h; simp
  · simp

theorem labels_pow (F : Series) : ∀ j k, labels (F ^ j) k = lists (labels F) j k
  | 0, k => by rw [pow_zero, labels_one]; rfl
  | j + 1, k => by
    rw [pow_succ, labels_mul]
    show split (labels (F ^ j)) (labels F) k = split (lists (labels F) j) (labels F) k
    congr 1
    funext r
    exact labels_pow F j r

theorem labels_sum {ι : Type} (s : Finset ι) (F : ι → Series) (k : ℕ) :
    labels (∑ i ∈ s, F i) k = ∑ i ∈ s, labels (F i) k := by
  unfold labels
  rw [map_sum, mul_sum]

theorem labels_gap (e : ℚ) : labels (gap e) = firstBlock e := by
  funext r
  unfold labels gap firstBlock
  rw [map_sub, coeff_one, coeff_mk]
  have hf : (r.factorial : ℚ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  split_ifs with h
  · subst h; simp
  · field_simp
    ring

theorem labels_removeT_gap (e : ℚ) : labels (removeT (gap e)) = distinguished e := by
  funext r
  unfold labels removeT gap distinguished
  rw [coeff_mk, map_sub, coeff_one, coeff_mk, if_neg (by omega), Nat.factorial_succ]
  have hf : (r.factorial : ℚ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  push_cast
  field_simp
  ring

theorem labels_polylog (m : ℤ) (z : Series) (r : ℕ) :
    labels (polylogFactor m z) r =
      ∑ j ∈ range (r + 1), lists (labels z) j r / ((j + 1 : ℕ) : ℚ) ^ m := by
  unfold polylogFactor
  rw [show labels (PowerSeries.mk fun k => ∑ j ∈ range (k + 1), coeff k (z ^ j) / ((j + 1 : ℕ) : ℚ) ^ m) r
      = (r.factorial : ℚ) * ∑ j ∈ range (r + 1), coeff r (z ^ j) / ((j + 1 : ℕ) : ℚ) ^ m by
    unfold labels; rw [coeff_mk]]
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← labels_pow, labels, mul_div_assoc]

theorem cc_gap (e : ℚ) : constantCoeff (gap e) = 0 := by
  unfold gap
  rw [map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply, coeff_mk]
  simp

theorem coeff_pow_of_lt {z : Series} (hz : constantCoeff z = 0) {j r : ℕ} (hr : r < j) :
    coeff r (z ^ j) = 0 := by
  have h1 : (X : Series) ∣ z := X_dvd_iff.mpr hz
  have h2 : (X : Series) ^ j ∣ z ^ j := pow_dvd_pow_of_dvd h1 j
  exact (X_pow_dvd_iff.mp h2) r hr

theorem lists_gap_zero (e : ℚ) {j r : ℕ} (hr : r < j) : lists (firstBlock e) j r = 0 := by
  rw [← labels_gap, ← labels_pow, labels, coeff_pow_of_lt (cc_gap e) hr, mul_zero]

noncomputable def G (d : ℚ) : Series := PowerSeries.mk fun r => correctionBlock d r / r.factorial

theorem labels_G (d : ℚ) : labels (G d) = correctionBlock d := by
  funext r
  unfold labels G
  rw [coeff_mk]
  have hf : (r.factorial : ℚ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  field_simp

theorem cc_G (d : ℚ) : constantCoeff (G d) = 0 := by
  unfold G
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
  simp [correctionBlock]

theorem removeT_gap_eq (d : ℚ) : removeT (gap d) = PowerSeries.C d * (1 - G d) := by
  ext r
  unfold removeT gap G
  rw [coeff_mk, map_sub, coeff_one, coeff_mk, if_neg (by omega), coeff_C_mul, map_sub, coeff_one,
    coeff_mk]
  have hf : (r.factorial : ℚ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  unfold correctionBlock
  split_ifs with h
  · subst h; simp
  · rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring

theorem inv_trunc (d : ℚ) (hd : d ≠ 0) (k r : ℕ) (hr : r ≤ k) :
    labels (removeT (gap d))⁻¹ r =
      (∑ h ∈ range (k + 1), lists (correctionBlock d) h r) / d := by
  set H : Series := (1 - G d)⁻¹ with hH
  have hc : constantCoeff (1 - G d) ≠ 0 := by rw [map_sub, cc_G, map_one]; norm_num
  have hH1 : (1 - G d) * H = 1 := PowerSeries.mul_inv_cancel _ hc
  have hinv : (removeT (gap d))⁻¹ = PowerSeries.C d⁻¹ * H := by
    have hc2 : constantCoeff (removeT (gap d)) ≠ 0 := by
      rw [removeT_gap_eq, map_mul, constantCoeff_C, map_sub, cc_G, map_one]; simpa using hd
    rw [eq_comm, PowerSeries.eq_inv_iff_mul_eq_one hc2, removeT_gap_eq]
    calc PowerSeries.C d⁻¹ * H * (PowerSeries.C d * (1 - G d))
        = PowerSeries.C (d⁻¹ * d) * ((1 - G d) * H) := by rw [map_mul]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hd, map_one, hH1, one_mul]
  have hgeom : H - ∑ h ∈ range (k + 1), (G d) ^ h = H * (G d) ^ (k + 1) := by
    have := mul_neg_geom_sum (G d) (k + 1)
    calc H - ∑ h ∈ range (k + 1), (G d) ^ h
        = H - H * ((1 - G d) * ∑ h ∈ range (k + 1), (G d) ^ h) := by
          rw [← mul_assoc, mul_comm H, hH1, one_mul]
      _ = H * (G d) ^ (k + 1) := by rw [this]; ring
  have hcoeff : coeff r H = coeff r (∑ h ∈ range (k + 1), (G d) ^ h) := by
    have h0 : coeff r (H * (G d) ^ (k + 1)) = 0 := by
      have h1 : (X : Series) ^ (k + 1) ∣ H * (G d) ^ (k + 1) :=
        Dvd.dvd.mul_left (pow_dvd_pow_of_dvd (X_dvd_iff.mpr (cc_G d)) _) _
      exact (X_pow_dvd_iff.mp h1) r (by omega)
    rw [← hgeom, map_sub] at h0
    exact sub_eq_zero.mp h0
  rw [hinv]
  unfold labels
  rw [coeff_C_mul, hcoeff, map_sum, mul_sum, mul_sum, sum_div]
  refine sum_congr rfl fun h _ => ?_
  rw [← labels_G, ← labels_pow, labels]
  field_simp

theorem divisor_eq (m : ℤ) (e d : ℚ) (hd : d ≠ 0) (k : ℕ) :
    labels (divisorSeries m e d) k = countOne m e d k := by
  unfold divisorSeries countOne
  rw [labels_mul]
  refine split_congr (fun s hs => ?_) (fun s hs => inv_trunc d hd k s hs)
  rw [labels_mul]
  refine split_congr (fun r _ => by rw [labels_removeT_gap]) (fun r hr => ?_)
  rw [labels_polylog, labels_gap]
  apply sum_subset (fun x hx => by simp only [mem_range] at hx ⊢; omega)
  intro j hj hj'
  rw [mem_range] at hj hj'
  rw [lists_gap_zero e (by omega), zero_div]

end OMA.S_mo_370511_pf

open Finset PowerSeries OMA.S_mo_370511 OMA.S_mo_370511_pf in
open scoped ArithmeticFunction.Moebius in
theorem OMA.solution : type_of% @OMA.S_mo_370511.main := by
  intro m n k hn
  unfold generatingSeries
  rw [labels_sum]
  refine sum_congr rfl fun d hd => ?_
  have hd0 : (d : ℚ) ≠ 0 := by
    have := Nat.pos_of_mem_divisors hd
    exact_mod_cast this.ne'
  exact divisor_eq m _ _ hd0 k
