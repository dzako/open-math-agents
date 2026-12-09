import OMAStatements.S_mo_396643
import Mathlib

open OMA.S_mo_396643 in
theorem OMA.k1_one (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    k1 a b ≤ 1 ∧ (k1 a b = 1 ↔ a = b) := by
  have hg : Nat.gcd a b ≤ a := Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)
  have hg' : Nat.gcd a b ≤ b := Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)
  have hgr : ((Nat.gcd a b : ℕ) : ℝ) ≤ a := by exact_mod_cast hg
  have hgr' : ((Nat.gcd a b : ℕ) : ℝ) ≤ b := by exact_mod_cast hg'
  have har : (0:ℝ) < a := by exact_mod_cast ha
  have hbr : (0:ℝ) < b := by exact_mod_cast hb
  have hpos : (0:ℝ) < (a:ℝ) + b := by linarith
  unfold k1
  refine ⟨?_, ?_⟩
  · rw [div_le_one hpos]; linarith
  · rw [div_eq_one_iff_eq hpos.ne']
    constructor
    · intro h
      have h1 : (a:ℝ) = b := by linarith
      exact_mod_cast h1
    · rintro rfl
      rw [Nat.gcd_self]; ring

open OMA.S_mo_396643 in
theorem OMA.k2_one (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    k2 a b ≤ 1 ∧ (k2 a b = 1 ↔ a = b) := by
  have hg : Nat.gcd a b ≤ a := Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)
  have hg' : Nat.gcd a b ≤ b := Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)
  have hg0 : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hgr : ((Nat.gcd a b : ℕ) : ℝ) ≤ a := by exact_mod_cast hg
  have hgr' : ((Nat.gcd a b : ℕ) : ℝ) ≤ b := by exact_mod_cast hg'
  have hg0r : (0:ℝ) < ((Nat.gcd a b : ℕ) : ℝ) := by exact_mod_cast hg0
  have har : (0:ℝ) < a := by exact_mod_cast ha
  have hbr : (0:ℝ) < b := by exact_mod_cast hb
  have hpos : (0:ℝ) < (a:ℝ) * b := by positivity
  unfold k2
  set g : ℝ := ((Nat.gcd a b : ℕ) : ℝ) with hgdef
  refine ⟨?_, ?_⟩
  · rw [div_le_one hpos]; nlinarith
  · rw [div_eq_one_iff_eq hpos.ne']
    constructor
    · intro h
      have e1 : ((a:ℝ) - g) * b = 0 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hgr) hbr.le, mul_nonneg hg0r.le (sub_nonneg.mpr hgr')]
      have e2 : g * ((b:ℝ) - g) = 0 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hgr) hbr.le, mul_nonneg hg0r.le (sub_nonneg.mpr hgr')]
      rcases mul_eq_zero.mp e1 with h1 | h1
      · rcases mul_eq_zero.mp e2 with h2 | h2
        · linarith
        · have h3 : (a:ℝ) = b := by linarith
          exact_mod_cast h3
      · linarith
    · rintro rfl
      rw [hgdef, Nat.gcd_self]; ring

theorem OMA.solution : type_of% @OMA.S_mo_396643.main := by
  open OMA.S_mo_396643 in
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a b ha hb; unfold k1; positivity
  · intro a b ha hb; unfold k1; rw [Nat.gcd_comm, add_comm]
  · intro a b ha hb
    have h : k1 a a = 1 := by
      unfold k1; rw [Nat.gcd_self]
      have : (0:ℝ) < a := by exact_mod_cast ha
      field_simp; ring
    rw [h]; exact (OMA.k1_one a b ha hb).1
  · intro a b ha hb
    have h : k1 a a = 1 := by
      unfold k1; rw [Nat.gcd_self]
      have : (0:ℝ) < a := by exact_mod_cast ha
      field_simp; ring
    rw [h]; exact (OMA.k1_one a b ha hb).2
  · intro a ha
    unfold k1; rw [Nat.gcd_self]
    have : (0:ℝ) < a := by exact_mod_cast ha
    field_simp; ring
  · intro a b c ha hb hc
    unfold k1
    rw [Nat.gcd_mul_right]
    have : (0:ℝ) < c := by exact_mod_cast hc
    have : (0:ℝ) < a := by exact_mod_cast ha
    have : (0:ℝ) < b := by exact_mod_cast hb
    push_cast
    field_simp
  · intro a b ha hb; unfold k2; positivity
  · intro a b ha hb; unfold k2; rw [Nat.gcd_comm, mul_comm (a:ℝ)]
  · intro a b ha hb
    have h : k2 a a = 1 := by
      unfold k2; rw [Nat.gcd_self]
      have : (0:ℝ) < a := by exact_mod_cast ha
      field_simp
    rw [h]; exact (OMA.k2_one a b ha hb).1
  · intro a b ha hb
    have h : k2 a a = 1 := by
      unfold k2; rw [Nat.gcd_self]
      have : (0:ℝ) < a := by exact_mod_cast ha
      field_simp
    rw [h]; exact (OMA.k2_one a b ha hb).2
  · intro a ha
    unfold k2; rw [Nat.gcd_self]
    have : (0:ℝ) < a := by exact_mod_cast ha
    field_simp
  · intro a b c ha hb hc
    unfold k2
    rw [Nat.gcd_mul_right]
    have : (0:ℝ) < c := by exact_mod_cast hc
    have : (0:ℝ) < a := by exact_mod_cast ha
    have : (0:ℝ) < b := by exact_mod_cast hb
    push_cast
    field_simp
