import OMAStatements.S_arxiv_2610_06521
import Mathlib

namespace OMA.Aux2610

open OMA.S_arxiv_2610_06521

lemma gcd_dvd_of_bezout (x y a b : ℤ) (R : ℕ) (k : ℕ) (hxy : Int.gcd x y = 1)
    (hx : ∃ u v : ℤ, u * a + v * b = (R : ℤ) * x ^ k)
    (hy : ∃ u v : ℤ, u * a + v * b = (R : ℤ) * y ^ k) :
    Int.gcd a b ∣ R := by
  have hg1 : ((Int.gcd a b : ℕ) : ℤ) ∣ a := Int.gcd_dvd_left ..
  have hg2 : ((Int.gcd a b : ℕ) : ℤ) ∣ b := Int.gcd_dvd_right ..
  obtain ⟨u, v, huv⟩ := hx
  obtain ⟨u', v', huv'⟩ := hy
  have h1 : ((Int.gcd a b : ℕ) : ℤ) ∣ (R : ℤ) * x ^ k := by
    rw [← huv]
    exact dvd_add (dvd_mul_of_dvd_right hg1 u) (dvd_mul_of_dvd_right hg2 v)
  have h2 : ((Int.gcd a b : ℕ) : ℤ) ∣ (R : ℤ) * y ^ k := by
    rw [← huv']
    exact dvd_add (dvd_mul_of_dvd_right hg1 u') (dvd_mul_of_dvd_right hg2 v')
  have hcop : IsCoprime (x ^ k) (y ^ k) := (Int.isCoprime_iff_gcd_eq_one.mpr hxy).pow
  obtain ⟨s, t, hst⟩ := hcop
  have h3 : ((Int.gcd a b : ℕ) : ℤ) ∣ (R : ℤ) := by
    have e : (R : ℤ) = s * ((R : ℤ) * x ^ k) + t * ((R : ℤ) * y ^ k) := by
      linear_combination (-(R : ℤ)) * hst
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right h1 s) (dvd_mul_of_dvd_right h2 t)
  exact Int.natCast_dvd_natCast.mp h3

lemma gcd_ns (x y : ℤ) (hxy : Int.gcd x y = 1) :
    Int.gcd (Fns x y) (Hns x y) ∣ 87808 := by
  apply gcd_dvd_of_bezout x y _ _ 87808 9 hxy
  · refine ⟨343 * ((-3444) * x ^ 6 + (18032) * x ^ 5 * y ^ 1 + (-47432) * x ^ 4 * y ^ 2 + (110936) * x ^ 3 * y ^ 3 + (-163268) * x ^ 2 * y ^ 4 + (-96040) * x ^ 1 * y ^ 5), 343 * ((185) * x ^ 2 + (-294) * x ^ 1 * y ^ 1 + (-245) * y ^ 2), ?_⟩
    simp only [Fns, Hns]
    push_cast
    ring
  · refine ⟨(60) * x ^ 6 + (-728) * x ^ 5 * y ^ 1 + (3584) * x ^ 4 * y ^ 2 + (-10416) * x ^ 3 * y ^ 3 + (23716) * x ^ 2 * y ^ 4 + (-37240) * x ^ 1 * y ^ 5 + (12544) * y ^ 6, (-3) * x ^ 2 + (28) * x ^ 1 * y ^ 1 + (-63) * y ^ 2, ?_⟩
    simp only [Fns, Hns]
    push_cast
    ring

lemma gcd_sp (x y : ℤ) (hxy : Int.gcd x y = 1) :
    Int.gcd (x * Hsp x y) (y * Fsp x y) ∣ 343 := by
  apply gcd_dvd_of_bezout x y _ _ 343 13 hxy
  · refine ⟨(343) * x ^ 3 + (-293208) * x ^ 2 * y ^ 1 + (350464) * x ^ 1 * y ^ 2 + (104448) * y ^ 3, (298010) * x ^ 9 + (-3289747) * x ^ 8 * y ^ 1 + (13398076) * x ^ 7 * y ^ 2 + (-24029641) * x ^ 6 * y ^ 3 + (14673357) * x ^ 5 * y ^ 4 + (4275440) * x ^ 4 * y ^ 5 + (-14741952) * x ^ 3 * y ^ 6 + (30822400) * x ^ 2 * y ^ 7 + (-5849088) * x ^ 1 * y ^ 8, ?_⟩
    simp only [Fsp, Hsp]
    push_cast
    ring
  · refine ⟨(-1) * x ^ 2 * y ^ 1 + (5) * x ^ 1 * y ^ 2 + (-8) * y ^ 3, (1) * x ^ 9 + (-15) * x ^ 8 * y ^ 1 + (92) * x ^ 7 * y ^ 2 + (-295) * x ^ 6 * y ^ 3 + (505) * x ^ 5 * y ^ 4 + (-393) * x ^ 4 * y ^ 5 + (-13) * x ^ 3 * y ^ 6 + (315) * x ^ 2 * y ^ 7 + (-581) * x ^ 1 * y ^ 8 + (343) * y ^ 9, ?_⟩
    simp only [Fsp, Hsp]
    push_cast
    ring

lemma gcd_y_F (x y q F : ℤ) (hxy : Int.gcd x y = 1) (hF : F = x ^ 3 + y * q) :
    Int.gcd y F = 1 := by
  rw [hF]
  have h1 : IsCoprime y x := (Int.isCoprime_iff_gcd_eq_one.mpr hxy).symm
  exact Int.isCoprime_iff_gcd_eq_one.mp ((h1.pow_right (n := 3)).add_mul_left_right q)

lemma not_both (p : ℕ) (hp : 1 < p) (x y : ℤ) (hxy : Int.gcd x y = 1) (h1 : (p : ℤ) ∣ x)
    (h2 : (p : ℤ) ∣ y) : False := by
  have h3 : (p : ℤ) ∣ ((Int.gcd x y : ℕ) : ℤ) := by
    first
      | exact Int.dvd_coe_gcd h1 h2
      | exact Int.dvd_gcd h1 h2
  rw [hxy] at h3
  have h4 : p ∣ 1 := Int.natCast_dvd_natCast.mp h3
  have h5 := Nat.dvd_one.mp h4
  omega

lemma seven_dvd_of_pow (z : ℤ) (k : ℕ) (h : (7 : ℤ) ∣ z ^ k) : (7 : ℤ) ∣ z := by
  have h1 : ((7 : ℕ) : ℤ) ∣ z ^ k := by exact_mod_cast h
  have h2 := Int.Prime.dvd_pow' (by norm_num : Nat.Prime 7) h1
  exact_mod_cast h2

lemma seven_dvd_mul (a b : ℤ) (h : (7 : ℤ) ∣ a * b) : (7 : ℤ) ∣ a ∨ (7 : ℤ) ∣ b := by
  have h1 : ((7 : ℕ) : ℤ) ∣ a * b := by exact_mod_cast h
  have h2 := Int.Prime.dvd_mul' (by norm_num : Nat.Prime 7) h1
  exact_mod_cast h2

lemma v7_le_one (z : ℤ) (h : ¬ (49 : ℤ) ∣ z) : padicValInt 7 z ≤ 1 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  by_contra hlt
  push_neg at hlt
  have h2 := (padicValInt_dvd_iff (p := 7) 2 z).mpr (Or.inr hlt)
  apply h
  norm_num at h2
  exact h2

lemma v2_zero (z : ℤ) (h : ¬ (2 : ℤ) ∣ z) : padicValInt 2 z = 0 := by
  by_contra hne
  have h1 : 1 ≤ padicValInt 2 z := Nat.one_le_iff_ne_zero.mpr hne
  have h2 := (padicValInt_dvd_iff (p := 2) 1 z).mpr (Or.inr h1)
  apply h
  norm_num at h2
  exact h2

lemma v2_eight_mul (m : ℤ) (hm : Odd m) : padicValInt 2 (8 * m) = 3 := by
  obtain ⟨k, hk⟩ := hm
  have hne : (8 * m : ℤ) ≠ 0 := by omega
  apply le_antisymm
  · by_contra hlt
    push_neg at hlt
    have h2 := (padicValInt_dvd_iff (p := 2) 4 (8 * m)).mpr (Or.inr hlt)
    norm_num at h2
    omega
  · have h0 : ((2 : ℕ) : ℤ) ^ 3 ∣ 8 * m := by
      push_cast
      exact ⟨m, by ring⟩
    rcases (padicValInt_dvd_iff (p := 2) 3 (8 * m)).mp h0 with h2 | h2
    · exact absurd h2 hne
    · exact h2

lemma two_dvd_iff (z : ℤ) : ((z : ZMod 2) = 0) ↔ (2 : ℤ) ∣ z := by
  have h := ZMod.intCast_zmod_eq_zero_iff_dvd z 2
  exact_mod_cast h

lemma odd_of_cast_ne (z : ℤ) (h : (z : ZMod 2) ≠ 0) : Odd z :=
  Int.not_even_iff_odd.mp (fun he => h ((two_dvd_iff z).mpr (even_iff_two_dvd.mp he)))

lemma dec_sp2 : ∀ a b : ZMod 2,
    a ^ 3 - 4 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3 = 0 → a = 0 ∧ b = 0 := by decide

lemma dec_ns2 : ∀ a b : ZMod 2,
    a ^ 3 - 7 * a ^ 2 * b + 7 * a * b ^ 2 + 7 * b ^ 3 = 0 →
      (a = 0 ∧ b = 0) ∨ (a ≠ 0 ∧ b ≠ 0) := by decide

lemma dec_m2 : ∀ a b : ZMod 2,
    1 + 7 * b + 14 * b ^ 2 + 7 * b ^ 3 - a + 7 * a * b ^ 2 - 2 * a ^ 2 - 7 * a ^ 2 * b + a ^ 3
      ≠ 0 := by decide

lemma seven_Fns (x y : ℤ) : (7 : ℤ) ∣ Fns x y ↔ (7 : ℤ) ∣ x := by
  have e : Fns x y = x ^ 3 + 7 * (-(x ^ 2 * y) + x * y ^ 2 + y ^ 3) := by
    simp only [Fns]
    ring
  rw [e, dvd_add_left (dvd_mul_right 7 _)]
  constructor
  · intro h
    exact seven_dvd_of_pow _ 3 h
  · intro h
    exact dvd_pow h (by norm_num)

lemma seven_Fsp (x y : ℤ) : (7 : ℤ) ∣ Fsp x y ↔ (7 : ℤ) ∣ x + y := by
  have e : Fsp x y = (x + y) ^ 3 + 7 * (-(x ^ 2 * y)) := by
    simp only [Fsp]
    ring
  rw [e, dvd_add_left (dvd_mul_right 7 _)]
  constructor
  · intro h
    exact seven_dvd_of_pow _ 3 h
  · intro h
    exact dvd_pow h (by norm_num)

lemma v7_Fns (x y : ℤ) (hxy : Int.gcd x y = 1) : padicValInt 7 (Fns x y) ≤ 1 := by
  apply v7_le_one
  intro h49
  have h7 : (7 : ℤ) ∣ Fns x y := Dvd.dvd.trans (by norm_num) h49
  obtain ⟨t, ht⟩ := (seven_Fns x y).mp h7
  have e : Fns x y = 7 * (49 * t ^ 3 - 49 * t ^ 2 * y + 7 * t * y ^ 2 + y ^ 3) := by
    rw [ht]
    simp only [Fns]
    ring
  rw [e] at h49
  have h1 : (7 : ℤ) ∣ 49 * t ^ 3 - 49 * t ^ 2 * y + 7 * t * y ^ 2 + y ^ 3 := by
    obtain ⟨c, hc⟩ := h49
    exact ⟨c, by linarith⟩
  have h2 : (7 : ℤ) ∣ y ^ 3 := by
    have e2 : y ^ 3 = (49 * t ^ 3 - 49 * t ^ 2 * y + 7 * t * y ^ 2 + y ^ 3) -
        7 * (7 * t ^ 3 - 7 * t ^ 2 * y + t * y ^ 2) := by ring
    rw [e2]
    exact dvd_sub h1 (dvd_mul_right 7 _)
  have h3 : (7 : ℤ) ∣ y := seven_dvd_of_pow y 3 h2
  have h4 : (7 : ℤ) ∣ x := ⟨t, ht⟩
  exact not_both 7 (by norm_num) x y hxy (by exact_mod_cast h4) (by exact_mod_cast h3)

lemma v7_Fsp (x y : ℤ) (hxy : Int.gcd x y = 1) : padicValInt 7 (Fsp x y) ≤ 1 := by
  apply v7_le_one
  intro h49
  have h7 : (7 : ℤ) ∣ Fsp x y := Dvd.dvd.trans (by norm_num) h49
  have hs : (7 : ℤ) ∣ x + y := (seven_Fsp x y).mp h7
  obtain ⟨t, ht⟩ := hs
  have e : Fsp x y = 7 * (49 * t ^ 3 - x ^ 2 * y) := by
    have e1 : Fsp x y = (x + y) ^ 3 - 7 * (x ^ 2 * y) := by
      simp only [Fsp]
      ring
    rw [e1, ht]
    ring
  rw [e] at h49
  have h1 : (7 : ℤ) ∣ 49 * t ^ 3 - x ^ 2 * y := by
    obtain ⟨c, hc⟩ := h49
    exact ⟨c, by linarith⟩
  have h2 : (7 : ℤ) ∣ x ^ 2 * y := by
    have e2 : x ^ 2 * y = 7 * (7 * t ^ 3) - (49 * t ^ 3 - x ^ 2 * y) := by ring
    rw [e2]
    exact dvd_sub (dvd_mul_right 7 _) h1
  have hsum : (7 : ℤ) ∣ x + y := ⟨t, ht⟩
  have hboth : (7 : ℤ) ∣ x ∧ (7 : ℤ) ∣ y := by
    rcases seven_dvd_mul _ _ h2 with h3 | h3
    · have hx := seven_dvd_of_pow x 2 h3
      refine ⟨hx, ?_⟩
      have h5 : (7 : ℤ) ∣ (x + y) - x := dvd_sub hsum hx
      rwa [add_sub_cancel_left] at h5
    · refine ⟨?_, h3⟩
      have h5 : (7 : ℤ) ∣ (x + y) - y := dvd_sub hsum h3
      rwa [add_sub_cancel_right] at h5
  exact not_both 7 (by norm_num) x y hxy (by exact_mod_cast hboth.1) (by exact_mod_cast hboth.2)

lemma odd_Fsp (x y : ℤ) (hxy : Int.gcd x y = 1) : Odd (Fsp x y) := by
  apply odd_of_cast_ne
  intro h
  have e : ((Fsp x y : ℤ) : ZMod 2) = (x : ZMod 2) ^ 3 - 4 * (x : ZMod 2) ^ 2 * (y : ZMod 2) +
      3 * (x : ZMod 2) * (y : ZMod 2) ^ 2 + (y : ZMod 2) ^ 3 := by
    simp only [Fsp]
    push_cast
    ring
  rw [e] at h
  obtain ⟨h1, h2⟩ := dec_sp2 _ _ h
  have h3 : (2 : ℤ) ∣ x := (two_dvd_iff x).mp h1
  have h4 : (2 : ℤ) ∣ y := (two_dvd_iff y).mp h2
  exact not_both 2 (by norm_num) x y hxy (by exact_mod_cast h3) (by exact_mod_cast h4)

lemma v2_Fns (x y : ℤ) (hxy : Int.gcd x y = 1) :
    (padicValInt 2 (Fns x y) = 0 ∨ padicValInt 2 (Fns x y) = 3) ∧
      (padicValInt 2 (Fns x y) = 3 ↔ Odd x ∧ Odd y) := by
  by_cases hodd : Odd x ∧ Odd y
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hodd
    have hodd' : Odd x ∧ Odd y := ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have hm : Odd (1 + 7 * b + 14 * b ^ 2 + 7 * b ^ 3 - a + 7 * a * b ^ 2 - 2 * a ^ 2 -
        7 * a ^ 2 * b + a ^ 3) := by
      apply odd_of_cast_ne
      have e2 : (((1 + 7 * b + 14 * b ^ 2 + 7 * b ^ 3 - a + 7 * a * b ^ 2 - 2 * a ^ 2 -
          7 * a ^ 2 * b + a ^ 3 : ℤ)) : ZMod 2) =
          1 + 7 * (b : ZMod 2) + 14 * (b : ZMod 2) ^ 2 + 7 * (b : ZMod 2) ^ 3 - (a : ZMod 2) +
            7 * (a : ZMod 2) * (b : ZMod 2) ^ 2 - 2 * (a : ZMod 2) ^ 2 -
            7 * (a : ZMod 2) ^ 2 * (b : ZMod 2) + (a : ZMod 2) ^ 3 := by
        push_cast
        ring
      rw [e2]
      exact dec_m2 _ _
    have e : Fns x y = 8 * (1 + 7 * b + 14 * b ^ 2 + 7 * b ^ 3 - a + 7 * a * b ^ 2 - 2 * a ^ 2 -
        7 * a ^ 2 * b + a ^ 3) := by
      rw [ha, hb]
      simp only [Fns]
      ring
    have h3 : padicValInt 2 (Fns x y) = 3 := by
      rw [e]
      exact v2_eight_mul _ hm
    exact ⟨Or.inr h3, ⟨fun _ => hodd', fun _ => h3⟩⟩
  · have hnd : ¬ (2 : ℤ) ∣ Fns x y := by
      intro h
      have h' := (two_dvd_iff _).mpr h
      have e : ((Fns x y : ℤ) : ZMod 2) = (x : ZMod 2) ^ 3 - 7 * (x : ZMod 2) ^ 2 * (y : ZMod 2) +
          7 * (x : ZMod 2) * (y : ZMod 2) ^ 2 + 7 * (y : ZMod 2) ^ 3 := by
        simp only [Fns]
        push_cast
        ring
      rw [e] at h'
      rcases dec_ns2 _ _ h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h3 : (2 : ℤ) ∣ x := (two_dvd_iff x).mp h1
        have h4 : (2 : ℤ) ∣ y := (two_dvd_iff y).mp h2
        exact not_both 2 (by norm_num) x y hxy (by exact_mod_cast h3) (by exact_mod_cast h4)
      · exact hodd ⟨odd_of_cast_ne x h1, odd_of_cast_ne y h2⟩
    have h0 : padicValInt 2 (Fns x y) = 0 := v2_zero _ hnd
    refine ⟨Or.inl h0, ⟨fun h => ?_, fun h => absurd h hodd⟩⟩
    rw [h0] at h
    exact absurd h (by norm_num)

end OMA.Aux2610

open OMA.S_arxiv_2610_06521 OMA.Aux2610 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_06521.main := by
  refine ⟨fun x y hxy => ⟨⟨?_, ?_, ?_, ?_⟩,
    ⟨v7_Fns x y hxy, v7_Fsp x y hxy, seven_Fns x y, seven_Fsp x y⟩,
    ⟨(v2_Fns x y hxy).1, (v2_Fns x y hxy).2, odd_Fsp x y hxy⟩⟩, fun x y => ?_⟩
  · exact Nat.dvd_trans (gcd_ns x y hxy) (by norm_num)
  · exact Nat.dvd_trans (gcd_sp x y hxy) (by norm_num)
  · exact gcd_y_F x y (-7 * x ^ 2 + 7 * x * y + 7 * y ^ 2) _ hxy (by simp only [Fns]; ring)
  · exact gcd_y_F x y (-4 * x ^ 2 + 3 * x * y + y ^ 2) _ hxy (by simp only [Fsp]; ring)
  · simp only [Fns, Fsp]
    ring
