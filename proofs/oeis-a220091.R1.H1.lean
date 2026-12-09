-- Credit: @Qwer2077
import OMAReductions.R_oeis_a220091_R1


private def isPrimeB (m : ℕ) : Bool :=
  decide (2 ≤ m) && (List.range (Nat.sqrt m + 1)).all (fun d => decide (d < 2) || decide (m % d ≠ 0))

private lemma isPrimeB_sound {m : ℕ} (h : isPrimeB m = true) : m.Prime := by
  unfold isPrimeB at h
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨hm2, hall⟩
  refine ⟨by rw [Nat.isUnit_iff]; omega, fun a b hab => ?_⟩
  by_cases ha : a ≤ 1
  · left
    rw [Nat.isUnit_iff]
    have ha0 : a ≠ 0 := by intro h0; subst h0; simp at hab; omega
    omega
  · by_cases hb : b ≤ 1
    · right
      rw [Nat.isUnit_iff]
      have hb0 : b ≠ 0 := by intro h0; subst h0; simp at hab; omega
      omega
    · exfalso
      have hmin : min a b ≤ Nat.sqrt m := by
        rw [Nat.le_sqrt]
        by_cases hle : a ≤ b
        · rw [min_eq_left hle]
          calc a * a ≤ a * b := Nat.mul_le_mul_left a hle
            _ = m := hab.symm
        · rw [min_eq_right (Nat.le_of_not_le hle)]
          calc b * b ≤ a * b := Nat.mul_le_mul_right b (Nat.le_of_not_le hle)
            _ = m := hab.symm
      have hmem : min a b ∈ List.range (Nat.sqrt m + 1) := List.mem_range.mpr (by omega)
      have hc := hall (min a b) hmem
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
      have hge2 : ¬ min a b < 2 := by omega
      have hndiv := hc.resolve_left hge2
      have hdiv : min a b ∣ m := by
        rw [hab]
        by_cases hle : a ≤ b
        · rw [min_eq_left hle]; exact dvd_mul_right a b
        · rw [min_eq_right (Nat.le_of_not_le hle)]; exact dvd_mul_left b a
      exact hndiv (Nat.mod_eq_zero_of_dvd hdiv)

private def witQ : ℕ → ℕ
  | 0 => 17
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 397
  | 5 => 593
  | 6 => 23
  | 7 => 3
  | 8 => 5
  | 9 => 7
  | 10 => 3
  | 11 => 3
  | 12 => 5
  | 13 => 3
  | 14 => 5
  | 15 => 7
  | 16 => 313
  | 17 => 3
  | 18 => 5
  | 19 => 7
  | 20 => 17
  | 21 => 23
  | 22 => 3
  | 23 => 5
  | 24 => 7
  | 25 => 3
  | 26 => 5
  | 27 => 7
  | 28 => 3
  | 29 => 5
  | 30 => 7
  | 31 => 373
  | 32 => 17
  | 33 => 47
  | 34 => 397
  | 35 => 17
  | 36 => 103
  | 37 => 907
  | 38 => 23
  | 39 => 47
  | 40 => 3
  | 41 => 5
  | 42 => 7
  | 43 => 103
  | 44 => 47
  | 45 => 107
  | 46 => 103
  | 47 => 3
  | 48 => 5
  | 49 => 7
  | 50 => 3
  | 51 => 5
  | 52 => 3
  | 53 => 5
  | 54 => 7
  | 55 => 313
  | 56 => 3
  | 57 => 5
  | 58 => 7
  | 59 => 17
  | 60 => 23
  | 61 => 103
  | 62 => 3
  | 63 => 5
  | 64 => 7
  | 65 => 107
  | 66 => 23
  | 67 => 103
  | 68 => 137
  | 69 => 17
  | 70 => 283
  | 71 => 3
  | 72 => 5
  | 73 => 7
  | 74 => 47
  | 75 => 103
  | 76 => 3
  | 77 => 3
  | 78 => 5
  | 79 => 7
  | 80 => 107
  | 81 => 23
  | 82 => 3
  | 83 => 3
  | 84 => 5
  | 85 => 3
  | 86 => 5
  | 87 => 7
  | 88 => 3
  | 89 => 5
  | 90 => 7
  | 91 => 373
  | 92 => 17
  | 93 => 23
  | 94 => 577
  | 95 => 17
  | 96 => 313
  | 97 => 103
  | 98 => 3
  | 99 => 5
  | 100 => 7
  | _ => 0

private def checkOne (i : ℕ) : Bool :=
  let n := 8070 + 2 * i
  let q := witQ i
  let p := n - q
  isPrimeB p && isPrimeB q && decide (q < p) && isPrimeB (6 * q - 1) && isPrimeB (6 * q + 1) && decide (n = p + q)

private lemma checkAll : (List.range 101).all checkOne = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a220091_R1.H1 := by
  intro n hle hcond
  rcases hcond with ⟨heven, hge⟩ | ⟨_, hge⟩
  · rcases heven with ⟨m, rfl⟩
    have hm_ge : 4035 ≤ m := by omega
    have hm_le : m ≤ 4135 := by omega
    set i := m - 4035
    have hi : i ∈ List.range 101 := List.mem_range.mpr (by omega)
    have hc : checkOne i = true := (List.all_eq_true.mp checkAll) i hi
    unfold checkOne at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hn_eq : m + m = 8070 + 2 * i := by omega
    have hmod : (m + m) % 2 = 0 := by omega
    refine ⟨8070 + 2 * i - witQ i, witQ i,
      isPrimeB_sound hc.1.1.1.1.1, isPrimeB_sound hc.1.1.1.1.2, hc.1.1.1.2,
      isPrimeB_sound hc.1.1.2, isPrimeB_sound hc.1.2, ?_⟩
    rw [hmod]
    omega
  · omega

