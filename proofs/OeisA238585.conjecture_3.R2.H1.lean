import OMAReductions.R_OeisA238585_conjecture_3_R2
import Mathlib.Tactic

private def smallP23 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

private lemma smallP23_iff (m : ℕ) (hm : m ≤ 23) : smallP23.contains m = true ↔ m.Prime := by
  have : ∀ x : Fin 24, smallP23.contains x.1 = true ↔ x.1.Prime := by decide
  exact this ⟨m, by omega⟩

private def isP541 (m : ℕ) : Bool :=
  if m ≤ 23 then smallP23.contains m else smallP23.all (fun q => m % q != 0)

private lemma isP541_iff (m : ℕ) (hm : m ≤ 542) : isP541 m = true ↔ m.Prime := by
  unfold isP541
  split_ifs with hle
  · exact smallP23_iff m hle
  · simp only [List.all_eq_true, bne_iff_ne, ne_eq]
    constructor
    · intro h; by_contra hnp
      have hmin_p : m.minFac.Prime := Nat.minFac_prime (by omega)
      have hmin_sq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
      have hmin_le : m.minFac ≤ 23 := by nlinarith
      have hmem : m.minFac ∈ smallP23 := by simpa [List.contains_eq_mem] using (smallP23_iff m.minFac hmin_le).mpr hmin_p
      exact h m.minFac hmem (Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd m))
    · intro hp q hqm hmod
      have hqle : q ≤ 23 := by
        have : ∀ x ∈ smallP23, x ≤ 23 := by decide
        exact this q hqm
      have hqp : q.Prime := (smallP23_iff q hqle).mp (by simpa [List.contains_eq_mem] using hqm)
      rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1
      · have := hqp.two_le; omega
      · omega

private def countStep (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => countStep start k + if isP541 (start + k) then 1 else 0

private lemma count_add (start : ℕ) :
    ∀ k : ℕ, start + k ≤ 542 → Nat.count Nat.Prime (start + k) = Nat.count Nat.Prime start + countStep start k
  | 0, _ => by simp [countStep]
  | k + 1, hle => by
    rw [show start + (k + 1) = (start + k) + 1 by omega, Nat.count_succ, count_add start k (by omega), countStep]
    have hiff := isP541_iff (start + k) (by omega)
    by_cases hp : (start + k).Prime
    · simp only [hp, if_true, hiff.mpr hp]; omega
    · have hf : isP541 (start + k) = false := by
        cases hc : isP541 (start + k)
        · rfl
        · exact absurd (hiff.mp hc) hp
      simp only [hp, if_false, hf, Bool.false_eq_true]; omega

private lemma cnt_0 : Nat.count Nat.Prime 0 = 0 := rfl
private lemma cnt_50 : Nat.count Nat.Prime 50 = 15 := by rw [show 50 = 0 + 50 from rfl, count_add 0 50 (by omega), cnt_0, show countStep 0 50 = 15 from rfl]
private lemma cnt_100 : Nat.count Nat.Prime 100 = 25 := by rw [show 100 = 50 + 50 from rfl, count_add 50 50 (by omega), cnt_50, show countStep 50 50 = 10 from rfl]
private lemma cnt_150 : Nat.count Nat.Prime 150 = 35 := by rw [show 150 = 100 + 50 from rfl, count_add 100 50 (by omega), cnt_100, show countStep 100 50 = 10 from rfl]
private lemma cnt_200 : Nat.count Nat.Prime 200 = 46 := by rw [show 200 = 150 + 50 from rfl, count_add 150 50 (by omega), cnt_150, show countStep 150 50 = 11 from rfl]
private lemma cnt_250 : Nat.count Nat.Prime 250 = 53 := by rw [show 250 = 200 + 50 from rfl, count_add 200 50 (by omega), cnt_200, show countStep 200 50 = 7 from rfl]
private lemma cnt_300 : Nat.count Nat.Prime 300 = 62 := by rw [show 300 = 250 + 50 from rfl, count_add 250 50 (by omega), cnt_250, show countStep 250 50 = 9 from rfl]
private lemma cnt_350 : Nat.count Nat.Prime 350 = 70 := by rw [show 350 = 300 + 50 from rfl, count_add 300 50 (by omega), cnt_300, show countStep 300 50 = 8 from rfl]
private lemma cnt_400 : Nat.count Nat.Prime 400 = 78 := by rw [show 400 = 350 + 50 from rfl, count_add 350 50 (by omega), cnt_350, show countStep 350 50 = 8 from rfl]
private lemma cnt_450 : Nat.count Nat.Prime 450 = 87 := by rw [show 450 = 400 + 50 from rfl, count_add 400 50 (by omega), cnt_400, show countStep 400 50 = 9 from rfl]
private lemma cnt_500 : Nat.count Nat.Prime 500 = 95 := by rw [show 500 = 450 + 50 from rfl, count_add 450 50 (by omega), cnt_450, show countStep 450 50 = 8 from rfl]

private lemma nth_0 : Nat.nth Nat.Prime 0 = 2 := by
  have hc : Nat.count Nat.Prime 2 = 0 := by rw [show 2 = 0 + 2 from rfl, count_add 0 2 (by omega), cnt_0, show countStep 0 2 = 0 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_1 : Nat.nth Nat.Prime 1 = 3 := by
  have hc : Nat.count Nat.Prime 3 = 1 := by rw [show 3 = 0 + 3 from rfl, count_add 0 3 (by omega), cnt_0, show countStep 0 3 = 1 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_2 : Nat.nth Nat.Prime 2 = 5 := by
  have hc : Nat.count Nat.Prime 5 = 2 := by rw [show 5 = 0 + 5 from rfl, count_add 0 5 (by omega), cnt_0, show countStep 0 5 = 2 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_3 : Nat.nth Nat.Prime 3 = 7 := by
  have hc : Nat.count Nat.Prime 7 = 3 := by rw [show 7 = 0 + 7 from rfl, count_add 0 7 (by omega), cnt_0, show countStep 0 7 = 3 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_4 : Nat.nth Nat.Prime 4 = 11 := by
  have hc : Nat.count Nat.Prime 11 = 4 := by rw [show 11 = 0 + 11 from rfl, count_add 0 11 (by omega), cnt_0, show countStep 0 11 = 4 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_5 : Nat.nth Nat.Prime 5 = 13 := by
  have hc : Nat.count Nat.Prime 13 = 5 := by rw [show 13 = 0 + 13 from rfl, count_add 0 13 (by omega), cnt_0, show countStep 0 13 = 5 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_6 : Nat.nth Nat.Prime 6 = 17 := by
  have hc : Nat.count Nat.Prime 17 = 6 := by rw [show 17 = 0 + 17 from rfl, count_add 0 17 (by omega), cnt_0, show countStep 0 17 = 6 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_7 : Nat.nth Nat.Prime 7 = 19 := by
  have hc : Nat.count Nat.Prime 19 = 7 := by rw [show 19 = 0 + 19 from rfl, count_add 0 19 (by omega), cnt_0, show countStep 0 19 = 7 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_8 : Nat.nth Nat.Prime 8 = 23 := by
  have hc : Nat.count Nat.Prime 23 = 8 := by rw [show 23 = 0 + 23 from rfl, count_add 0 23 (by omega), cnt_0, show countStep 0 23 = 8 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_9 : Nat.nth Nat.Prime 9 = 29 := by
  have hc : Nat.count Nat.Prime 29 = 9 := by rw [show 29 = 0 + 29 from rfl, count_add 0 29 (by omega), cnt_0, show countStep 0 29 = 9 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_10 : Nat.nth Nat.Prime 10 = 31 := by
  have hc : Nat.count Nat.Prime 31 = 10 := by rw [show 31 = 0 + 31 from rfl, count_add 0 31 (by omega), cnt_0, show countStep 0 31 = 10 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_11 : Nat.nth Nat.Prime 11 = 37 := by
  have hc : Nat.count Nat.Prime 37 = 11 := by rw [show 37 = 0 + 37 from rfl, count_add 0 37 (by omega), cnt_0, show countStep 0 37 = 11 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_12 : Nat.nth Nat.Prime 12 = 41 := by
  have hc : Nat.count Nat.Prime 41 = 12 := by rw [show 41 = 0 + 41 from rfl, count_add 0 41 (by omega), cnt_0, show countStep 0 41 = 12 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_13 : Nat.nth Nat.Prime 13 = 43 := by
  have hc : Nat.count Nat.Prime 43 = 13 := by rw [show 43 = 0 + 43 from rfl, count_add 0 43 (by omega), cnt_0, show countStep 0 43 = 13 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_14 : Nat.nth Nat.Prime 14 = 47 := by
  have hc : Nat.count Nat.Prime 47 = 14 := by rw [show 47 = 0 + 47 from rfl, count_add 0 47 (by omega), cnt_0, show countStep 0 47 = 14 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_15 : Nat.nth Nat.Prime 15 = 53 := by
  have hc : Nat.count Nat.Prime 53 = 15 := by rw [show 53 = 50 + 3 from rfl, count_add 50 3 (by omega), cnt_50, show countStep 50 3 = 0 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_16 : Nat.nth Nat.Prime 16 = 59 := by
  have hc : Nat.count Nat.Prime 59 = 16 := by rw [show 59 = 50 + 9 from rfl, count_add 50 9 (by omega), cnt_50, show countStep 50 9 = 1 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_17 : Nat.nth Nat.Prime 17 = 61 := by
  have hc : Nat.count Nat.Prime 61 = 17 := by rw [show 61 = 50 + 11 from rfl, count_add 50 11 (by omega), cnt_50, show countStep 50 11 = 2 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_18 : Nat.nth Nat.Prime 18 = 67 := by
  have hc : Nat.count Nat.Prime 67 = 18 := by rw [show 67 = 50 + 17 from rfl, count_add 50 17 (by omega), cnt_50, show countStep 50 17 = 3 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_19 : Nat.nth Nat.Prime 19 = 71 := by
  have hc : Nat.count Nat.Prime 71 = 19 := by rw [show 71 = 50 + 21 from rfl, count_add 50 21 (by omega), cnt_50, show countStep 50 21 = 4 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_20 : Nat.nth Nat.Prime 20 = 73 := by
  have hc : Nat.count Nat.Prime 73 = 20 := by rw [show 73 = 50 + 23 from rfl, count_add 50 23 (by omega), cnt_50, show countStep 50 23 = 5 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_21 : Nat.nth Nat.Prime 21 = 79 := by
  have hc : Nat.count Nat.Prime 79 = 21 := by rw [show 79 = 50 + 29 from rfl, count_add 50 29 (by omega), cnt_50, show countStep 50 29 = 6 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_22 : Nat.nth Nat.Prime 22 = 83 := by
  have hc : Nat.count Nat.Prime 83 = 22 := by rw [show 83 = 50 + 33 from rfl, count_add 50 33 (by omega), cnt_50, show countStep 50 33 = 7 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_23 : Nat.nth Nat.Prime 23 = 89 := by
  have hc : Nat.count Nat.Prime 89 = 23 := by rw [show 89 = 50 + 39 from rfl, count_add 50 39 (by omega), cnt_50, show countStep 50 39 = 8 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_24 : Nat.nth Nat.Prime 24 = 97 := by
  have hc : Nat.count Nat.Prime 97 = 24 := by rw [show 97 = 50 + 47 from rfl, count_add 50 47 (by omega), cnt_50, show countStep 50 47 = 9 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_25 : Nat.nth Nat.Prime 25 = 101 := by
  have hc : Nat.count Nat.Prime 101 = 25 := by rw [show 101 = 100 + 1 from rfl, count_add 100 1 (by omega), cnt_100, show countStep 100 1 = 0 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_26 : Nat.nth Nat.Prime 26 = 103 := by
  have hc : Nat.count Nat.Prime 103 = 26 := by rw [show 103 = 100 + 3 from rfl, count_add 100 3 (by omega), cnt_100, show countStep 100 3 = 1 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_27 : Nat.nth Nat.Prime 27 = 107 := by
  have hc : Nat.count Nat.Prime 107 = 27 := by rw [show 107 = 100 + 7 from rfl, count_add 100 7 (by omega), cnt_100, show countStep 100 7 = 2 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_28 : Nat.nth Nat.Prime 28 = 109 := by
  have hc : Nat.count Nat.Prime 109 = 28 := by rw [show 109 = 100 + 9 from rfl, count_add 100 9 (by omega), cnt_100, show countStep 100 9 = 3 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_29 : Nat.nth Nat.Prime 29 = 113 := by
  have hc : Nat.count Nat.Prime 113 = 29 := by rw [show 113 = 100 + 13 from rfl, count_add 100 13 (by omega), cnt_100, show countStep 100 13 = 4 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_30 : Nat.nth Nat.Prime 30 = 127 := by
  have hc : Nat.count Nat.Prime 127 = 30 := by rw [show 127 = 100 + 27 from rfl, count_add 100 27 (by omega), cnt_100, show countStep 100 27 = 5 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_31 : Nat.nth Nat.Prime 31 = 131 := by
  have hc : Nat.count Nat.Prime 131 = 31 := by rw [show 131 = 100 + 31 from rfl, count_add 100 31 (by omega), cnt_100, show countStep 100 31 = 6 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_32 : Nat.nth Nat.Prime 32 = 137 := by
  have hc : Nat.count Nat.Prime 137 = 32 := by rw [show 137 = 100 + 37 from rfl, count_add 100 37 (by omega), cnt_100, show countStep 100 37 = 7 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_33 : Nat.nth Nat.Prime 33 = 139 := by
  have hc : Nat.count Nat.Prime 139 = 33 := by rw [show 139 = 100 + 39 from rfl, count_add 100 39 (by omega), cnt_100, show countStep 100 39 = 8 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_34 : Nat.nth Nat.Prime 34 = 149 := by
  have hc : Nat.count Nat.Prime 149 = 34 := by rw [show 149 = 100 + 49 from rfl, count_add 100 49 (by omega), cnt_100, show countStep 100 49 = 9 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_35 : Nat.nth Nat.Prime 35 = 151 := by
  have hc : Nat.count Nat.Prime 151 = 35 := by rw [show 151 = 150 + 1 from rfl, count_add 150 1 (by omega), cnt_150, show countStep 150 1 = 0 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_36 : Nat.nth Nat.Prime 36 = 157 := by
  have hc : Nat.count Nat.Prime 157 = 36 := by rw [show 157 = 150 + 7 from rfl, count_add 150 7 (by omega), cnt_150, show countStep 150 7 = 1 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_37 : Nat.nth Nat.Prime 37 = 163 := by
  have hc : Nat.count Nat.Prime 163 = 37 := by rw [show 163 = 150 + 13 from rfl, count_add 150 13 (by omega), cnt_150, show countStep 150 13 = 2 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_38 : Nat.nth Nat.Prime 38 = 167 := by
  have hc : Nat.count Nat.Prime 167 = 38 := by rw [show 167 = 150 + 17 from rfl, count_add 150 17 (by omega), cnt_150, show countStep 150 17 = 3 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_39 : Nat.nth Nat.Prime 39 = 173 := by
  have hc : Nat.count Nat.Prime 173 = 39 := by rw [show 173 = 150 + 23 from rfl, count_add 150 23 (by omega), cnt_150, show countStep 150 23 = 4 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_40 : Nat.nth Nat.Prime 40 = 179 := by
  have hc : Nat.count Nat.Prime 179 = 40 := by rw [show 179 = 150 + 29 from rfl, count_add 150 29 (by omega), cnt_150, show countStep 150 29 = 5 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_41 : Nat.nth Nat.Prime 41 = 181 := by
  have hc : Nat.count Nat.Prime 181 = 41 := by rw [show 181 = 150 + 31 from rfl, count_add 150 31 (by omega), cnt_150, show countStep 150 31 = 6 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_42 : Nat.nth Nat.Prime 42 = 191 := by
  have hc : Nat.count Nat.Prime 191 = 42 := by rw [show 191 = 150 + 41 from rfl, count_add 150 41 (by omega), cnt_150, show countStep 150 41 = 7 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_43 : Nat.nth Nat.Prime 43 = 193 := by
  have hc : Nat.count Nat.Prime 193 = 43 := by rw [show 193 = 150 + 43 from rfl, count_add 150 43 (by omega), cnt_150, show countStep 150 43 = 8 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_44 : Nat.nth Nat.Prime 44 = 197 := by
  have hc : Nat.count Nat.Prime 197 = 44 := by rw [show 197 = 150 + 47 from rfl, count_add 150 47 (by omega), cnt_150, show countStep 150 47 = 9 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_45 : Nat.nth Nat.Prime 45 = 199 := by
  have hc : Nat.count Nat.Prime 199 = 45 := by rw [show 199 = 150 + 49 from rfl, count_add 150 49 (by omega), cnt_150, show countStep 150 49 = 10 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_46 : Nat.nth Nat.Prime 46 = 211 := by
  have hc : Nat.count Nat.Prime 211 = 46 := by rw [show 211 = 200 + 11 from rfl, count_add 200 11 (by omega), cnt_200, show countStep 200 11 = 0 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_47 : Nat.nth Nat.Prime 47 = 223 := by
  have hc : Nat.count Nat.Prime 223 = 47 := by rw [show 223 = 200 + 23 from rfl, count_add 200 23 (by omega), cnt_200, show countStep 200 23 = 1 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_48 : Nat.nth Nat.Prime 48 = 227 := by
  have hc : Nat.count Nat.Prime 227 = 48 := by rw [show 227 = 200 + 27 from rfl, count_add 200 27 (by omega), cnt_200, show countStep 200 27 = 2 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_49 : Nat.nth Nat.Prime 49 = 229 := by
  have hc : Nat.count Nat.Prime 229 = 49 := by rw [show 229 = 200 + 29 from rfl, count_add 200 29 (by omega), cnt_200, show countStep 200 29 = 3 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_50 : Nat.nth Nat.Prime 50 = 233 := by
  have hc : Nat.count Nat.Prime 233 = 50 := by rw [show 233 = 200 + 33 from rfl, count_add 200 33 (by omega), cnt_200, show countStep 200 33 = 4 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_51 : Nat.nth Nat.Prime 51 = 239 := by
  have hc : Nat.count Nat.Prime 239 = 51 := by rw [show 239 = 200 + 39 from rfl, count_add 200 39 (by omega), cnt_200, show countStep 200 39 = 5 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_52 : Nat.nth Nat.Prime 52 = 241 := by
  have hc : Nat.count Nat.Prime 241 = 52 := by rw [show 241 = 200 + 41 from rfl, count_add 200 41 (by omega), cnt_200, show countStep 200 41 = 6 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_53 : Nat.nth Nat.Prime 53 = 251 := by
  have hc : Nat.count Nat.Prime 251 = 53 := by rw [show 251 = 250 + 1 from rfl, count_add 250 1 (by omega), cnt_250, show countStep 250 1 = 0 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_54 : Nat.nth Nat.Prime 54 = 257 := by
  have hc : Nat.count Nat.Prime 257 = 54 := by rw [show 257 = 250 + 7 from rfl, count_add 250 7 (by omega), cnt_250, show countStep 250 7 = 1 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_55 : Nat.nth Nat.Prime 55 = 263 := by
  have hc : Nat.count Nat.Prime 263 = 55 := by rw [show 263 = 250 + 13 from rfl, count_add 250 13 (by omega), cnt_250, show countStep 250 13 = 2 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_56 : Nat.nth Nat.Prime 56 = 269 := by
  have hc : Nat.count Nat.Prime 269 = 56 := by rw [show 269 = 250 + 19 from rfl, count_add 250 19 (by omega), cnt_250, show countStep 250 19 = 3 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_57 : Nat.nth Nat.Prime 57 = 271 := by
  have hc : Nat.count Nat.Prime 271 = 57 := by rw [show 271 = 250 + 21 from rfl, count_add 250 21 (by omega), cnt_250, show countStep 250 21 = 4 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_58 : Nat.nth Nat.Prime 58 = 277 := by
  have hc : Nat.count Nat.Prime 277 = 58 := by rw [show 277 = 250 + 27 from rfl, count_add 250 27 (by omega), cnt_250, show countStep 250 27 = 5 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_59 : Nat.nth Nat.Prime 59 = 281 := by
  have hc : Nat.count Nat.Prime 281 = 59 := by rw [show 281 = 250 + 31 from rfl, count_add 250 31 (by omega), cnt_250, show countStep 250 31 = 6 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_60 : Nat.nth Nat.Prime 60 = 283 := by
  have hc : Nat.count Nat.Prime 283 = 60 := by rw [show 283 = 250 + 33 from rfl, count_add 250 33 (by omega), cnt_250, show countStep 250 33 = 7 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_61 : Nat.nth Nat.Prime 61 = 293 := by
  have hc : Nat.count Nat.Prime 293 = 61 := by rw [show 293 = 250 + 43 from rfl, count_add 250 43 (by omega), cnt_250, show countStep 250 43 = 8 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_62 : Nat.nth Nat.Prime 62 = 307 := by
  have hc : Nat.count Nat.Prime 307 = 62 := by rw [show 307 = 300 + 7 from rfl, count_add 300 7 (by omega), cnt_300, show countStep 300 7 = 0 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_63 : Nat.nth Nat.Prime 63 = 311 := by
  have hc : Nat.count Nat.Prime 311 = 63 := by rw [show 311 = 300 + 11 from rfl, count_add 300 11 (by omega), cnt_300, show countStep 300 11 = 1 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_64 : Nat.nth Nat.Prime 64 = 313 := by
  have hc : Nat.count Nat.Prime 313 = 64 := by rw [show 313 = 300 + 13 from rfl, count_add 300 13 (by omega), cnt_300, show countStep 300 13 = 2 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_65 : Nat.nth Nat.Prime 65 = 317 := by
  have hc : Nat.count Nat.Prime 317 = 65 := by rw [show 317 = 300 + 17 from rfl, count_add 300 17 (by omega), cnt_300, show countStep 300 17 = 3 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_66 : Nat.nth Nat.Prime 66 = 331 := by
  have hc : Nat.count Nat.Prime 331 = 66 := by rw [show 331 = 300 + 31 from rfl, count_add 300 31 (by omega), cnt_300, show countStep 300 31 = 4 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_67 : Nat.nth Nat.Prime 67 = 337 := by
  have hc : Nat.count Nat.Prime 337 = 67 := by rw [show 337 = 300 + 37 from rfl, count_add 300 37 (by omega), cnt_300, show countStep 300 37 = 5 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_68 : Nat.nth Nat.Prime 68 = 347 := by
  have hc : Nat.count Nat.Prime 347 = 68 := by rw [show 347 = 300 + 47 from rfl, count_add 300 47 (by omega), cnt_300, show countStep 300 47 = 6 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_69 : Nat.nth Nat.Prime 69 = 349 := by
  have hc : Nat.count Nat.Prime 349 = 69 := by rw [show 349 = 300 + 49 from rfl, count_add 300 49 (by omega), cnt_300, show countStep 300 49 = 7 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_70 : Nat.nth Nat.Prime 70 = 353 := by
  have hc : Nat.count Nat.Prime 353 = 70 := by rw [show 353 = 350 + 3 from rfl, count_add 350 3 (by omega), cnt_350, show countStep 350 3 = 0 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_71 : Nat.nth Nat.Prime 71 = 359 := by
  have hc : Nat.count Nat.Prime 359 = 71 := by rw [show 359 = 350 + 9 from rfl, count_add 350 9 (by omega), cnt_350, show countStep 350 9 = 1 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_72 : Nat.nth Nat.Prime 72 = 367 := by
  have hc : Nat.count Nat.Prime 367 = 72 := by rw [show 367 = 350 + 17 from rfl, count_add 350 17 (by omega), cnt_350, show countStep 350 17 = 2 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_73 : Nat.nth Nat.Prime 73 = 373 := by
  have hc : Nat.count Nat.Prime 373 = 73 := by rw [show 373 = 350 + 23 from rfl, count_add 350 23 (by omega), cnt_350, show countStep 350 23 = 3 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_74 : Nat.nth Nat.Prime 74 = 379 := by
  have hc : Nat.count Nat.Prime 379 = 74 := by rw [show 379 = 350 + 29 from rfl, count_add 350 29 (by omega), cnt_350, show countStep 350 29 = 4 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_75 : Nat.nth Nat.Prime 75 = 383 := by
  have hc : Nat.count Nat.Prime 383 = 75 := by rw [show 383 = 350 + 33 from rfl, count_add 350 33 (by omega), cnt_350, show countStep 350 33 = 5 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_76 : Nat.nth Nat.Prime 76 = 389 := by
  have hc : Nat.count Nat.Prime 389 = 76 := by rw [show 389 = 350 + 39 from rfl, count_add 350 39 (by omega), cnt_350, show countStep 350 39 = 6 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_77 : Nat.nth Nat.Prime 77 = 397 := by
  have hc : Nat.count Nat.Prime 397 = 77 := by rw [show 397 = 350 + 47 from rfl, count_add 350 47 (by omega), cnt_350, show countStep 350 47 = 7 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_78 : Nat.nth Nat.Prime 78 = 401 := by
  have hc : Nat.count Nat.Prime 401 = 78 := by rw [show 401 = 400 + 1 from rfl, count_add 400 1 (by omega), cnt_400, show countStep 400 1 = 0 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_79 : Nat.nth Nat.Prime 79 = 409 := by
  have hc : Nat.count Nat.Prime 409 = 79 := by rw [show 409 = 400 + 9 from rfl, count_add 400 9 (by omega), cnt_400, show countStep 400 9 = 1 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_80 : Nat.nth Nat.Prime 80 = 419 := by
  have hc : Nat.count Nat.Prime 419 = 80 := by rw [show 419 = 400 + 19 from rfl, count_add 400 19 (by omega), cnt_400, show countStep 400 19 = 2 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_81 : Nat.nth Nat.Prime 81 = 421 := by
  have hc : Nat.count Nat.Prime 421 = 81 := by rw [show 421 = 400 + 21 from rfl, count_add 400 21 (by omega), cnt_400, show countStep 400 21 = 3 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_82 : Nat.nth Nat.Prime 82 = 431 := by
  have hc : Nat.count Nat.Prime 431 = 82 := by rw [show 431 = 400 + 31 from rfl, count_add 400 31 (by omega), cnt_400, show countStep 400 31 = 4 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_83 : Nat.nth Nat.Prime 83 = 433 := by
  have hc : Nat.count Nat.Prime 433 = 83 := by rw [show 433 = 400 + 33 from rfl, count_add 400 33 (by omega), cnt_400, show countStep 400 33 = 5 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_84 : Nat.nth Nat.Prime 84 = 439 := by
  have hc : Nat.count Nat.Prime 439 = 84 := by rw [show 439 = 400 + 39 from rfl, count_add 400 39 (by omega), cnt_400, show countStep 400 39 = 6 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_85 : Nat.nth Nat.Prime 85 = 443 := by
  have hc : Nat.count Nat.Prime 443 = 85 := by rw [show 443 = 400 + 43 from rfl, count_add 400 43 (by omega), cnt_400, show countStep 400 43 = 7 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_86 : Nat.nth Nat.Prime 86 = 449 := by
  have hc : Nat.count Nat.Prime 449 = 86 := by rw [show 449 = 400 + 49 from rfl, count_add 400 49 (by omega), cnt_400, show countStep 400 49 = 8 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_87 : Nat.nth Nat.Prime 87 = 457 := by
  have hc : Nat.count Nat.Prime 457 = 87 := by rw [show 457 = 450 + 7 from rfl, count_add 450 7 (by omega), cnt_450, show countStep 450 7 = 0 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_88 : Nat.nth Nat.Prime 88 = 461 := by
  have hc : Nat.count Nat.Prime 461 = 88 := by rw [show 461 = 450 + 11 from rfl, count_add 450 11 (by omega), cnt_450, show countStep 450 11 = 1 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_89 : Nat.nth Nat.Prime 89 = 463 := by
  have hc : Nat.count Nat.Prime 463 = 89 := by rw [show 463 = 450 + 13 from rfl, count_add 450 13 (by omega), cnt_450, show countStep 450 13 = 2 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_90 : Nat.nth Nat.Prime 90 = 467 := by
  have hc : Nat.count Nat.Prime 467 = 90 := by rw [show 467 = 450 + 17 from rfl, count_add 450 17 (by omega), cnt_450, show countStep 450 17 = 3 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_91 : Nat.nth Nat.Prime 91 = 479 := by
  have hc : Nat.count Nat.Prime 479 = 91 := by rw [show 479 = 450 + 29 from rfl, count_add 450 29 (by omega), cnt_450, show countStep 450 29 = 4 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_92 : Nat.nth Nat.Prime 92 = 487 := by
  have hc : Nat.count Nat.Prime 487 = 92 := by rw [show 487 = 450 + 37 from rfl, count_add 450 37 (by omega), cnt_450, show countStep 450 37 = 5 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_93 : Nat.nth Nat.Prime 93 = 491 := by
  have hc : Nat.count Nat.Prime 491 = 93 := by rw [show 491 = 450 + 41 from rfl, count_add 450 41 (by omega), cnt_450, show countStep 450 41 = 6 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_94 : Nat.nth Nat.Prime 94 = 499 := by
  have hc : Nat.count Nat.Prime 499 = 94 := by rw [show 499 = 450 + 49 from rfl, count_add 450 49 (by omega), cnt_450, show countStep 450 49 = 7 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_95 : Nat.nth Nat.Prime 95 = 503 := by
  have hc : Nat.count Nat.Prime 503 = 95 := by rw [show 503 = 500 + 3 from rfl, count_add 500 3 (by omega), cnt_500, show countStep 500 3 = 0 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_96 : Nat.nth Nat.Prime 96 = 509 := by
  have hc : Nat.count Nat.Prime 509 = 96 := by rw [show 509 = 500 + 9 from rfl, count_add 500 9 (by omega), cnt_500, show countStep 500 9 = 1 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_97 : Nat.nth Nat.Prime 97 = 521 := by
  have hc : Nat.count Nat.Prime 521 = 97 := by rw [show 521 = 500 + 21 from rfl, count_add 500 21 (by omega), cnt_500, show countStep 500 21 = 2 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_98 : Nat.nth Nat.Prime 98 = 523 := by
  have hc : Nat.count Nat.Prime 523 = 98 := by rw [show 523 = 500 + 23 from rfl, count_add 500 23 (by omega), cnt_500, show countStep 500 23 = 3 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)
private lemma nth_99 : Nat.nth Nat.Prime 99 = 541 := by
  have hc : Nat.count Nat.Prime 541 = 99 := by rw [show 541 = 500 + 41 from rfl, count_add 500 41 (by omega), cnt_500, show countStep 500 41 = 4 from rfl]
  rw [← hc]; exact Nat.nth_count (by norm_num)

theorem OMA.solution : OMA.R_OeisA238585_conjecture_3_R2.H1 := by
  intro n h3 h100 h9
  interval_cases n
  · exact ⟨2, by omega, by norm_num, by rw [nth_2, nth_1]; norm_num⟩
  · exact ⟨2, by omega, by norm_num, by rw [nth_3, nth_1]; norm_num⟩
  · exact ⟨3, by omega, by norm_num, by rw [nth_4, nth_2]; norm_num⟩
  · exact ⟨2, by omega, by norm_num, by rw [nth_5, nth_1]; norm_num⟩
  · exact ⟨2, by omega, by norm_num, by rw [nth_6, nth_1]; norm_num⟩
  · exact ⟨5, by omega, by norm_num, by rw [nth_7, nth_4]; norm_num⟩
  · exact absurd rfl h9
  · exact ⟨3, by omega, by norm_num, by rw [nth_9, nth_2]; norm_num⟩
  · exact ⟨3, by omega, by norm_num, by rw [nth_10, nth_2]; norm_num⟩
  · exact ⟨2, by omega, by norm_num, by rw [nth_11, nth_1]; norm_num⟩
  · exact ⟨3, by omega, by norm_num, by rw [nth_12, nth_2]; norm_num⟩
  · exact ⟨5, by omega, by norm_num, by rw [nth_13, nth_4]; norm_num⟩
  · exact ⟨2, by omega, by norm_num, by rw [nth_14, nth_1]; norm_num⟩
  · exact ⟨5, by omega, by norm_num, by rw [nth_15, nth_4]; norm_num⟩
  · exact ⟨5, by omega, by norm_num, by rw [nth_16, nth_4]; norm_num⟩
  · exact ⟨5, by omega, by norm_num, by rw [nth_17, nth_4]; norm_num⟩
  · exact ⟨2, by omega, by norm_num, by rw [nth_18, nth_1]; norm_num⟩
  · exact ⟨7, by omega, by norm_num, by rw [nth_19, nth_6]; norm_num⟩
  · exact ⟨2, by omega, by norm_num, by rw [nth_20, nth_1]; norm_num⟩
  · exact ⟨3, by omega, by norm_num, by rw [nth_21, nth_2]; norm_num⟩
  · exact ⟨11, by omega, by norm_num, by rw [nth_22, nth_10]; norm_num⟩
  · exact ⟨3, by omega, by norm_num, by rw [nth_23, nth_2]; norm_num⟩
  · exact ⟨2, by omega, by norm_num, by rw [nth_24, nth_1]; norm_num⟩
  · exact ⟨5, by omega, by norm_num, by rw [nth_25, nth_4]; norm_num⟩
  · exact ⟨2, by omega, by norm_num, by rw [nth_26, nth_1]; norm_num⟩
  · exact ⟨5, by omega, by norm_num, by rw [nth_27, nth_4]; norm_num⟩
  · exact ⟨3, by omega, by norm_num, by rw [nth_28, nth_2]; norm_num⟩
  · exact ⟨11, by omega, by norm_num, by rw [nth_29, nth_10]; norm_num⟩
  · exact ⟨5, by omega, by norm_num, by rw [nth_30, nth_4]; norm_num⟩
  · exact ⟨7, by omega, by norm_num, by rw [nth_31, nth_6]; norm_num⟩
  · exact ⟨2, by omega, by norm_num, by rw [nth_32, nth_1]; norm_num⟩
  · exact ⟨5, by omega, by norm_num, by rw [nth_33, nth_4]; norm_num⟩
  · exact ⟨13, by omega, by norm_num, by rw [nth_34, nth_12]; norm_num⟩
  · exact ⟨3, by omega, by norm_num, by rw [nth_35, nth_2]; norm_num⟩
  · exact ⟨5, by omega, by norm_num, by rw [nth_36, nth_4]; norm_num⟩
  · exact ⟨2, by omega, by norm_num, by rw [nth_37, nth_1]; norm_num⟩
  · exact ⟨2, by omega, by norm_num, by rw [nth_38, nth_1]; norm_num⟩
  · exact ⟨5, by omega, by norm_num, by rw [nth_39, nth_4]; norm_num⟩
  · exact ⟨3, by omega, by norm_num, by rw [nth_40, nth_2]; norm_num⟩
  · exact ⟨13, by omega, by norm_num, by rw [nth_41, nth_12]; norm_num⟩
  · exact ⟨3, by omega, by norm_num, by rw [nth_42, nth_2]; norm_num⟩
  · exact ⟨2, by omega, by norm_num, by rw [nth_43, nth_1]; norm_num⟩
  · exact ⟨11, by omega, by norm_num, by rw [nth_44, nth_10]; norm_num⟩
  · exact ⟨7, by omega, by norm_num, by rw [nth_45, nth_6]; norm_num⟩
  · exact ⟨3, by omega, by norm_num, by rw [nth_46, nth_2]; norm_num⟩
  · exact ⟨13, by omega, by norm_num, by rw [nth_47, nth_12]; norm_num⟩
  · exact ⟨13, by omega, by norm_num, by rw [nth_48, nth_12]; norm_num⟩
  · exact ⟨3, by omega, by norm_num, by rw [nth_49, nth_2]; norm_num⟩
  · exact ⟨2, by omega, by norm_num, by rw [nth_50, nth_1]; norm_num⟩
  · exact ⟨5, by omega, by norm_num, by rw [nth_51, nth_4]; norm_num⟩
  · exact ⟨7, by omega, by norm_num, by rw [nth_52, nth_6]; norm_num⟩
  · exact ⟨11, by omega, by norm_num, by rw [nth_53, nth_10]; norm_num⟩
  · exact ⟨11, by omega, by norm_num, by rw [nth_54, nth_10]; norm_num⟩
  · exact ⟨13, by omega, by norm_num, by rw [nth_55, nth_12]; norm_num⟩
  · exact ⟨5, by omega, by norm_num, by rw [nth_56, nth_4]; norm_num⟩
  · exact ⟨13, by omega, by norm_num, by rw [nth_57, nth_12]; norm_num⟩
  · exact ⟨2, by omega, by norm_num, by rw [nth_58, nth_1]; norm_num⟩
  · exact ⟨3, by omega, by norm_num, by rw [nth_59, nth_2]; norm_num⟩
  · exact ⟨11, by omega, by norm_num, by rw [nth_60, nth_10]; norm_num⟩
  · exact ⟨2, by omega, by norm_num, by rw [nth_61, nth_1]; norm_num⟩
  · exact ⟨2, by omega, by norm_num, by rw [nth_62, nth_1]; norm_num⟩
  · exact ⟨3, by omega, by norm_num, by rw [nth_63, nth_2]; norm_num⟩
  · exact ⟨2, by omega, by norm_num, by rw [nth_64, nth_1]; norm_num⟩
  · exact ⟨2, by omega, by norm_num, by rw [nth_65, nth_1]; norm_num⟩
  · exact ⟨5, by omega, by norm_num, by rw [nth_66, nth_4]; norm_num⟩
  · exact ⟨17, by omega, by norm_num, by rw [nth_67, nth_16]; norm_num⟩
  · exact ⟨2, by omega, by norm_num, by rw [nth_68, nth_1]; norm_num⟩
  · exact ⟨11, by omega, by norm_num, by rw [nth_69, nth_10]; norm_num⟩
  · exact ⟨11, by omega, by norm_num, by rw [nth_70, nth_10]; norm_num⟩
  · exact ⟨5, by omega, by norm_num, by rw [nth_71, nth_4]; norm_num⟩
  · exact ⟨5, by omega, by norm_num, by rw [nth_72, nth_4]; norm_num⟩
  · exact ⟨2, by omega, by norm_num, by rw [nth_73, nth_1]; norm_num⟩
  · exact ⟨11, by omega, by norm_num, by rw [nth_74, nth_10]; norm_num⟩
  · exact ⟨17, by omega, by norm_num, by rw [nth_75, nth_16]; norm_num⟩
  · exact ⟨3, by omega, by norm_num, by rw [nth_76, nth_2]; norm_num⟩
  · exact ⟨13, by omega, by norm_num, by rw [nth_77, nth_12]; norm_num⟩
  · exact ⟨3, by omega, by norm_num, by rw [nth_78, nth_2]; norm_num⟩
  · exact ⟨5, by omega, by norm_num, by rw [nth_79, nth_4]; norm_num⟩
  · exact ⟨11, by omega, by norm_num, by rw [nth_80, nth_10]; norm_num⟩
  · exact ⟨3, by omega, by norm_num, by rw [nth_81, nth_2]; norm_num⟩
  · exact ⟨13, by omega, by norm_num, by rw [nth_82, nth_12]; norm_num⟩
  · exact ⟨11, by omega, by norm_num, by rw [nth_83, nth_10]; norm_num⟩
  · exact ⟨3, by omega, by norm_num, by rw [nth_84, nth_2]; norm_num⟩
  · exact ⟨23, by omega, by norm_num, by rw [nth_85, nth_22]; norm_num⟩
  · exact ⟨5, by omega, by norm_num, by rw [nth_86, nth_4]; norm_num⟩
  · exact ⟨23, by omega, by norm_num, by rw [nth_87, nth_22]; norm_num⟩
  · exact ⟨7, by omega, by norm_num, by rw [nth_88, nth_6]; norm_num⟩
  · exact ⟨2, by omega, by norm_num, by rw [nth_89, nth_1]; norm_num⟩
  · exact ⟨11, by omega, by norm_num, by rw [nth_90, nth_10]; norm_num⟩
  · exact ⟨11, by omega, by norm_num, by rw [nth_91, nth_10]; norm_num⟩
  · exact ⟨2, by omega, by norm_num, by rw [nth_92, nth_1]; norm_num⟩
  · exact ⟨7, by omega, by norm_num, by rw [nth_93, nth_6]; norm_num⟩
  · exact ⟨3, by omega, by norm_num, by rw [nth_94, nth_2]; norm_num⟩
  · exact ⟨2, by omega, by norm_num, by rw [nth_95, nth_1]; norm_num⟩
  · exact ⟨19, by omega, by norm_num, by rw [nth_96, nth_18]; norm_num⟩
  · exact ⟨11, by omega, by norm_num, by rw [nth_97, nth_10]; norm_num⟩
  · exact ⟨5, by omega, by norm_num, by rw [nth_98, nth_4]; norm_num⟩
  · exact ⟨43, by omega, by norm_num, by rw [nth_99, nth_42]; norm_num⟩
