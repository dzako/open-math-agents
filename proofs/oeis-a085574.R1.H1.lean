import OMAReductions.R_oeis_a085574_R1

namespace OMA.P_oeis_a085574_R1_H1

open OMA.S_oeis_a085574

private def digitsFast : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, m => if m = 0 then [] else (m % 10) :: digitsFast fuel (m / 10)

private lemma digitsFast_eq_digits : ∀ fuel m, m < 10 ^ fuel → digitsFast fuel m = Nat.digits 10 m
  | 0, m, hlt => by
    have hm : m = 0 := by simp at hlt; omega
    subst hm; rfl
  | fuel + 1, m, hlt => by
    unfold digitsFast
    by_cases hm : m = 0
    · subst hm; simp
    · rw [if_neg hm, Nat.digits_def' (by omega) (by omega)]
      congr 1
      apply digitsFast_eq_digits
      have : 10 ^ (fuel + 1) = 10 * 10 ^ fuel := by rw [pow_succ']
      omega

private def isNotPal12 (m : ℕ) : Bool :=
  let ds := digitsFast 12 m
  decide (ds.reverse ≠ ds)

private def checkRange (lo : ℕ) : Bool :=
  (List.range 100).all fun d =>
    let n := lo + d
    decide (n ≤ 108) || decide (5000 < n) ||
      let m := n * (n + 1) * (n + 2)
      isNotPal12 m && isNotPal12 (m + 1)

set_option maxRecDepth 8000 in
private lemma chk100 : checkRange 100 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk200 : checkRange 200 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk300 : checkRange 300 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk400 : checkRange 400 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk500 : checkRange 500 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk600 : checkRange 600 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk700 : checkRange 700 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk800 : checkRange 800 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk900 : checkRange 900 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk1000 : checkRange 1000 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk1100 : checkRange 1100 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk1200 : checkRange 1200 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk1300 : checkRange 1300 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk1400 : checkRange 1400 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk1500 : checkRange 1500 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk1600 : checkRange 1600 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk1700 : checkRange 1700 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk1800 : checkRange 1800 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk1900 : checkRange 1900 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk2000 : checkRange 2000 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk2100 : checkRange 2100 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk2200 : checkRange 2200 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk2300 : checkRange 2300 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk2400 : checkRange 2400 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk2500 : checkRange 2500 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk2600 : checkRange 2600 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk2700 : checkRange 2700 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk2800 : checkRange 2800 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk2900 : checkRange 2900 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk3000 : checkRange 3000 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk3100 : checkRange 3100 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk3200 : checkRange 3200 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk3300 : checkRange 3300 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk3400 : checkRange 3400 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk3500 : checkRange 3500 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk3600 : checkRange 3600 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk3700 : checkRange 3700 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk3800 : checkRange 3800 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk3900 : checkRange 3900 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk4000 : checkRange 4000 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk4100 : checkRange 4100 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk4200 : checkRange 4200 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk4300 : checkRange 4300 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk4400 : checkRange 4400 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk4500 : checkRange 4500 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk4600 : checkRange 4600 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk4700 : checkRange 4700 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk4800 : checkRange 4800 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk4900 : checkRange 4900 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk5000 : checkRange 5000 = true := by rfl

private lemma pal_999999999999 : IsPalindrome 999999999999 := by
  unfold IsPalindrome
  have h : digitsFast 12 999999999999 = Nat.digits 10 999999999999 :=
    digitsFast_eq_digits 12 999999999999 (by decide)
  rw [← h]
  decide

private lemma solve_from_range {lo n : ℕ}
    (hlo : lo ≤ n) (hhi : n < lo + 100) (h108 : 108 < n) (hle : n ≤ 5000)
    (hchk : checkRange lo = true) :
    1 < a n := by
  unfold checkRange at hchk
  rw [List.all_eq_true] at hchk
  have h := hchk (n - lo) (List.mem_range.mpr (by omega))
  have heq : lo + (n - lo) = n := by omega
  simp only [heq, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h_le | h_gt) | hok
  · omega
  · omega
  · simp only [Bool.and_eq_true, isNotPal12, decide_eq_true_eq] at hok
    obtain ⟨hnp0, hnp1⟩ := hok
    have hm_lt : n * (n + 1) * (n + 2) + 1 < 10 ^ 12 := by
      have h1 : n * (n + 1) ≤ 5000 * 5001 := Nat.mul_le_mul hle (by omega)
      have h2 : n * (n + 1) * (n + 2) ≤ 5000 * 5001 * 5002 := Nat.mul_le_mul h1 (by omega)
      omega
    have hdig0 : digitsFast 12 (n * (n + 1) * (n + 2)) = Nat.digits 10 (n * (n + 1) * (n + 2)) :=
      digitsFast_eq_digits 12 _ (by omega)
    have hdig1 : digitsFast 12 (n * (n + 1) * (n + 2) + 1) = Nat.digits 10 (n * (n + 1) * (n + 2) + 1) :=
      digitsFast_eq_digits 12 _ hm_lt
    rw [hdig0] at hnp0
    rw [hdig1] at hnp1
    have hne : ({k : ℕ | IsPalindrome (n * (n + 1) * (n + 2) + k)}).Nonempty := by
      refine ⟨999999999999 - n * (n + 1) * (n + 2), ?_⟩
      show IsPalindrome (n * (n + 1) * (n + 2) + (999999999999 - n * (n + 1) * (n + 2)))
      have hsum : n * (n + 1) * (n + 2) + (999999999999 - n * (n + 1) * (n + 2)) = 999999999999 := by omega
      rw [hsum]
      exact pal_999999999999
    have hmem : a n ∈ {k : ℕ | IsPalindrome (n * (n + 1) * (n + 2) + k)} := Nat.sInf_mem hne
    show 1 < a n
    by_contra hle1
    have h01 : a n = 0 ∨ a n = 1 := by omega
    rcases h01 with h0 | h1
    · rw [h0, Nat.add_zero] at hmem; exact hnp0 hmem
    · rw [h1] at hmem; exact hnp1 hmem

end OMA.P_oeis_a085574_R1_H1

theorem OMA.solution : OMA.R_oeis_a085574_R1.H1 := by
  intro n h108 hle
  by_cases h_2600 : n < 2600
  ·
    by_cases h_1300 : n < 1300
    ·
      by_cases h_700 : n < 700
      ·
        by_cases h_400 : n < 400
        ·
          by_cases h_200 : n < 200
          ·
            exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk100
          ·
            by_cases h_300 : n < 300
            ·
              exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk200
            ·
              exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk300
        ·
          by_cases h_500 : n < 500
          ·
            exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk400
          ·
            by_cases h_600 : n < 600
            ·
              exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk500
            ·
              exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk600
      ·
        by_cases h_1000 : n < 1000
        ·
          by_cases h_800 : n < 800
          ·
            exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk700
          ·
            by_cases h_900 : n < 900
            ·
              exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk800
            ·
              exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk900
        ·
          by_cases h_1100 : n < 1100
          ·
            exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk1000
          ·
            by_cases h_1200 : n < 1200
            ·
              exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk1100
            ·
              exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk1200
    ·
      by_cases h_1900 : n < 1900
      ·
        by_cases h_1600 : n < 1600
        ·
          by_cases h_1400 : n < 1400
          ·
            exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk1300
          ·
            by_cases h_1500 : n < 1500
            ·
              exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk1400
            ·
              exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk1500
        ·
          by_cases h_1700 : n < 1700
          ·
            exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk1600
          ·
            by_cases h_1800 : n < 1800
            ·
              exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk1700
            ·
              exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk1800
      ·
        by_cases h_2200 : n < 2200
        ·
          by_cases h_2000 : n < 2000
          ·
            exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk1900
          ·
            by_cases h_2100 : n < 2100
            ·
              exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk2000
            ·
              exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk2100
        ·
          by_cases h_2400 : n < 2400
          ·
            by_cases h_2300 : n < 2300
            ·
              exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk2200
            ·
              exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk2300
          ·
            by_cases h_2500 : n < 2500
            ·
              exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk2400
            ·
              exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk2500
  ·
    by_cases h_3800 : n < 3800
    ·
      by_cases h_3200 : n < 3200
      ·
        by_cases h_2900 : n < 2900
        ·
          by_cases h_2700 : n < 2700
          ·
            exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk2600
          ·
            by_cases h_2800 : n < 2800
            ·
              exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk2700
            ·
              exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk2800
        ·
          by_cases h_3000 : n < 3000
          ·
            exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk2900
          ·
            by_cases h_3100 : n < 3100
            ·
              exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk3000
            ·
              exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk3100
      ·
        by_cases h_3500 : n < 3500
        ·
          by_cases h_3300 : n < 3300
          ·
            exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk3200
          ·
            by_cases h_3400 : n < 3400
            ·
              exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk3300
            ·
              exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk3400
        ·
          by_cases h_3600 : n < 3600
          ·
            exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk3500
          ·
            by_cases h_3700 : n < 3700
            ·
              exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk3600
            ·
              exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk3700
    ·
      by_cases h_4400 : n < 4400
      ·
        by_cases h_4100 : n < 4100
        ·
          by_cases h_3900 : n < 3900
          ·
            exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk3800
          ·
            by_cases h_4000 : n < 4000
            ·
              exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk3900
            ·
              exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk4000
        ·
          by_cases h_4200 : n < 4200
          ·
            exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk4100
          ·
            by_cases h_4300 : n < 4300
            ·
              exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk4200
            ·
              exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk4300
      ·
        by_cases h_4700 : n < 4700
        ·
          by_cases h_4500 : n < 4500
          ·
            exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk4400
          ·
            by_cases h_4600 : n < 4600
            ·
              exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk4500
            ·
              exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk4600
        ·
          by_cases h_4900 : n < 4900
          ·
            by_cases h_4800 : n < 4800
            ·
              exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk4700
            ·
              exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk4800
          ·
            by_cases h_5000 : n < 5000
            ·
              exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk4900
            ·
              exact OMA.P_oeis_a085574_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a085574_R1_H1.chk5000
