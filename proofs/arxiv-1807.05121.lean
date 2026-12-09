import OMAStatements.S_arxiv_1807_05121
import Mathlib

open OMA.S_arxiv_1807_05121

private lemma choose_shift_down (m j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) :
    (j : ℚ) * (m.choose j : ℚ) = (m : ℚ) * ((m - 1).choose (j - 1) : ℚ) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
  obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
  have h := Nat.add_one_mul_choose_eq m' j'
  have hq : ((m' + 1 : ℕ) : ℚ) * (m'.choose j' : ℚ) =
      ((m' + 1).choose (j' + 1) : ℚ) * ((j' + 1 : ℕ) : ℚ) := by exact_mod_cast h
  linarith

private lemma choose_top_shift (m j : ℕ) (hjm : j < m) :
    ((m : ℚ) - (j : ℚ)) * (m.choose j : ℚ) = (m : ℚ) * ((m - 1).choose j : ℚ) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial hjm.le
  have h2 := Nat.choose_mul_factorial_mul_factorial (show j ≤ m - 1 by omega)
  have hm_eq : m - 1 + 1 = m := by omega
  have hmj_eq : (m - 1 - j) + 1 = m - j := by omega
  have hfac1 : m.factorial = m * (m - 1).factorial := by
    conv_lhs => rw [← hm_eq, Nat.factorial_succ]
    rw [hm_eq]
  have hfac2 : (m - j).factorial = (m - j) * (m - 1 - j).factorial := by
    conv_lhs => rw [← hmj_eq, Nat.factorial_succ]
    rw [hmj_eq]
  have hnat : (m - j) * m.choose j * (j.factorial * (m - 1 - j).factorial) =
      m * (m - 1).choose j * (j.factorial * (m - 1 - j).factorial) := by
    calc (m - j) * m.choose j * (j.factorial * (m - 1 - j).factorial)
        = m.choose j * j.factorial * ((m - j) * (m - 1 - j).factorial) := by ring
      _ = m.choose j * j.factorial * (m - j).factorial := by rw [hfac2]
      _ = m.factorial := h1
      _ = m * (m - 1).factorial := hfac1
      _ = m * ((m - 1).choose j * j.factorial * (m - 1 - j).factorial) := by rw [← h2]
      _ = m * (m - 1).choose j * (j.factorial * (m - 1 - j).factorial) := by ring
  have hpos : 0 < j.factorial * (m - 1 - j).factorial := by positivity
  have hnat' := Nat.eq_of_mul_eq_mul_right hpos hnat
  have hq : (((m - j : ℕ) : ℚ)) * (m.choose j : ℚ) = (m : ℚ) * ((m - 1).choose j : ℚ) := by
    exact_mod_cast hnat'
  rwa [Nat.cast_sub hjm.le] at hq

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_05121.main := by
  intro k i hi hik
  have hk1 : (k : ℚ) - 1 ≠ 0 := by
    have : (4 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 4 ≤ k)
    linarith
  have hk0 : (k : ℚ) ≠ 0 := by
    have : (4 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 4 ≤ k)
    linarith
  have hi1 : (i : ℚ) + 1 ≠ 0 := by positivity
  have hki1 : (k : ℚ) - (i : ℚ) - 1 ≠ 0 := by
    have : (i : ℚ) + 3 ≤ (k : ℚ) := by exact_mod_cast hik
    linarith
  constructor
  · unfold betaSchreyer rankN
    have h1 := choose_shift_down k (i + 1) (by omega) (by omega)
    have h2 := choose_shift_down (k - 1) i hi (by omega)
    rw [Nat.add_sub_cancel] at h1
    rw [show k - 1 - 1 = k - 2 by omega] at h2
    have hk_sub1 : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hk_sub1] at h2
    push_cast at h1
    have hcomb : (i : ℚ) * ((i : ℚ) + 1) * (k.choose (i + 1) : ℚ) =
        (k : ℚ) * ((k : ℚ) - 1) * ((k - 2).choose (i - 1) : ℚ) := by
      linear_combination (i : ℚ) * h1 + (k : ℚ) * h2
    field_simp
    linear_combination ((k : ℚ) - 2 - (i : ℚ)) * hcomb
  · unfold coeffA rankN
    have h1 := choose_top_shift (k - 2) (i - 1) (by omega)
    have h2 := choose_top_shift (k - 3) (i - 1) (by omega)
    rw [show k - 2 - 1 = k - 3 by omega] at h1
    rw [show k - 3 - 1 = k - 4 by omega] at h2
    have hk2 : ((k - 2 : ℕ) : ℚ) = (k : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hk3 : ((k - 3 : ℕ) : ℚ) = (k : ℚ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hi_sub : ((i - 1 : ℕ) : ℚ) = (i : ℚ) - 1 := by rw [Nat.cast_sub hi]; norm_num
    rw [hk2, hi_sub] at h1
    rw [hk3, hi_sub] at h2
    have hcomb : ((k : ℚ) - (i : ℚ) - 1) * ((k : ℚ) - 2 - (i : ℚ)) * ((k - 2).choose (i - 1) : ℚ) =
        ((k : ℚ) - 2) * ((k : ℚ) - 3) * ((k - 4).choose (i - 1) : ℚ) := by
      linear_combination ((k : ℚ) - 2 - (i : ℚ)) * h1 + ((k : ℚ) - 2) * h2
    field_simp
    linear_combination -((k - 4).choose (i - 1) : ℚ) * hcomb
