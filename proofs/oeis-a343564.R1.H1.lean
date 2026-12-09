-- Credit: @Qwer2077
import OMAReductions.R_oeis_a343564_R1

open OMA.S_oeis_a343564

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

private lemma isPrimeB_of_prime {m : ℕ} (hm : m.Prime) : isPrimeB m = true := by
  unfold isPrimeB
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hm.two_le, fun d hd => ?_⟩
  rw [List.mem_range] at hd
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  by_cases h2 : d < 2
  · exact Or.inl h2
  · right
    intro hmod
    have hdvd : d ∣ m := Nat.dvd_of_mod_eq_zero hmod
    rcases hm.eq_one_or_self_of_dvd d hdvd with rfl | rfl
    · omega
    · have hle : d ≤ Nat.sqrt d := by omega
      have hsq : d * d ≤ d := (Nat.mul_le_mul hle hle).trans (Nat.sqrt_le d)
      have h2d : 2 * d ≤ d * d := Nat.mul_le_mul_right d hm.two_le
      omega

private lemma isPrimeB_iff {m : ℕ} : isPrimeB m = true ↔ m.Prime :=
  ⟨isPrimeB_sound, isPrimeB_of_prime⟩

private def aB (n : ℕ) : ℕ :=
  (((List.range (2 * n)).filter (fun p => isPrimeB p && isPrimeB (2 * n - p))).map (fun p => (2 * n) % p)).sum

private lemma aB_eq_a (n : ℕ) : aB n = a n := by
  unfold aB a
  let l := (List.range (2 * n)).filter (fun p => isPrimeB p && isPrimeB (2 * n - p))
  have hset : (Finset.range (2 * n)).filter (fun p => p.Prime ∧ (2 * n - p).Prime) = l.toFinset := by
    ext p
    simp only [l, List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      isPrimeB_iff, Finset.mem_filter, Finset.mem_range]
  have hnd : l.Nodup := List.nodup_range.filter _
  have hsum : ∑ p ∈ l.toFinset, (2 * n) % p = (l.map (fun p => (2 * n) % p)).sum :=
    List.sum_toFinset (fun p => (2 * n) % p) hnd
  rw [hset, hsum]

private def inSmall (n : ℕ) : Bool :=
  decide (n = 1) || decide (n = 2) || decide (n = 3) || decide (n = 5) ||
    decide (n = 7) || decide (n = 11) || decide (n = 19) || decide (n = 31)

private def checkOne (n : ℕ) : Bool :=
  decide (n = 0) || (decide (aB n ≤ n) == inSmall n)

private lemma checkAll : (List.range 121).all checkOne = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a343564_R1.H1 := by
  intro n hle hge
  have hmem : n ∈ List.range 121 := List.mem_range.mpr (by omega)
  have hc : checkOne n = true := (List.all_eq_true.mp checkAll) n hmem
  unfold checkOne at hc
  have h0f : decide (n = 0) = false := decide_eq_false (by omega)
  rw [h0f] at hc
  simp only [Bool.false_or, beq_iff_eq] at hc
  rw [← aB_eq_a]
  constructor
  · intro hle'
    have ht : decide (aB n ≤ n) = true := decide_eq_true hle'
    rw [ht] at hc
    have hs := hc.symm
    unfold inSmall at hs
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hs with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> simp
  · intro hmemS
    have hs : inSmall n = true := by
      unfold inSmall
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmemS
      rcases hmemS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs] at hc
    exact of_decide_eq_true hc
