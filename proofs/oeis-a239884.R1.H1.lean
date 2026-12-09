import OMAReductions.R_oeis_a239884_R1

private def primesLeB : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]

private lemma primesLeB_iff (m : ℕ) (hm : m ≤ 30) : primesLeB.contains m = true ↔ m.Prime := by
  have : ∀ x : Fin 31, primesLeB.contains x.1 = true ↔ x.1.Prime := by decide
  exact this ⟨m, by omega⟩

private def isPrimeFast (n : ℕ) : Bool :=
  if n ≤ 30 then primesLeB.contains n else primesLeB.all (fun q => n % q != 0)

private lemma isPrimeFast_iff (n : ℕ) (hn : n ≤ 910) : isPrimeFast n = true ↔ n.Prime := by
  unfold isPrimeFast
  split_ifs with hle
  · exact primesLeB_iff n hle
  · simp only [List.all_eq_true, bne_iff_ne, ne_eq]
    constructor
    · intro h
      by_contra hnp
      have hmin_p : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hmin_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hmin_le : n.minFac ≤ 30 := by
        by_contra hgt; have h31 : 31 ≤ n.minFac := by omega
        have : 31 ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left h31 2; omega
      have hmem : n.minFac ∈ primesLeB := by
        simpa [List.contains_eq_mem] using (primesLeB_iff n.minFac hmin_le).mpr hmin_p
      exact h n.minFac hmem (Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd n))
    · intro hp q hqm hmod
      have hqle : q ≤ 30 := by
        have : ∀ x ∈ primesLeB, x ≤ 30 := by decide
        exact this q hqm
      have hqp : q.Prime := (primesLeB_iff q hqle).mp (by simpa [List.contains_eq_mem] using hqm)
      rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1
      · have := hqp.two_le; omega
      · omega

private def countChunk (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => countChunk start k + if isPrimeFast (start + k + 1) then 1 else 0

private lemma primeCounting_add (start : ℕ) :
    ∀ k : ℕ, start + k ≤ 910 → Nat.primeCounting (start + k) = Nat.primeCounting start + countChunk start k
  | 0, _ => by simp [countChunk]
  | k + 1, hle => by
    rw [show start + (k + 1) = (start + k) + 1 by omega]
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
    rw [show Nat.count Nat.Prime (start + k + 1) = Nat.primeCounting (start + k) from rfl]
    rw [primeCounting_add start k (by omega)]
    rw [countChunk]
    have hiff := isPrimeFast_iff (start + k + 1) (by omega)
    by_cases hp : (start + k + 1).Prime
    · simp only [hp, if_true, hiff.mpr hp]; omega
    · have hf : isPrimeFast (start + k + 1) = false := by
        cases hc : isPrimeFast (start + k + 1)
        · rfl
        · exact absurd (hiff.mp hc) hp
      simp only [hp, if_false, hf, Bool.false_eq_true]; omega

private lemma pi_0 : Nat.primeCounting 0 = 0 := by decide
private lemma pi_50 : Nat.primeCounting 50 = 15 := by
  rw [show 50 = 0 + 50 from rfl, primeCounting_add 0 50 (by omega), pi_0, show countChunk 0 50 = 15 from rfl]
private lemma pi_100 : Nat.primeCounting 100 = 25 := by
  rw [show 100 = 50 + 50 from rfl, primeCounting_add 50 50 (by omega), pi_50, show countChunk 50 50 = 10 from rfl]
private lemma pi_150 : Nat.primeCounting 150 = 35 := by
  rw [show 150 = 100 + 50 from rfl, primeCounting_add 100 50 (by omega), pi_100, show countChunk 100 50 = 10 from rfl]
private lemma pi_200 : Nat.primeCounting 200 = 46 := by
  rw [show 200 = 150 + 50 from rfl, primeCounting_add 150 50 (by omega), pi_150, show countChunk 150 50 = 11 from rfl]
private lemma pi_250 : Nat.primeCounting 250 = 53 := by
  rw [show 250 = 200 + 50 from rfl, primeCounting_add 200 50 (by omega), pi_200, show countChunk 200 50 = 7 from rfl]
private lemma pi_300 : Nat.primeCounting 300 = 62 := by
  rw [show 300 = 250 + 50 from rfl, primeCounting_add 250 50 (by omega), pi_250, show countChunk 250 50 = 9 from rfl]
private lemma pi_350 : Nat.primeCounting 350 = 70 := by
  rw [show 350 = 300 + 50 from rfl, primeCounting_add 300 50 (by omega), pi_300, show countChunk 300 50 = 8 from rfl]
private lemma pi_400 : Nat.primeCounting 400 = 78 := by
  rw [show 400 = 350 + 50 from rfl, primeCounting_add 350 50 (by omega), pi_350, show countChunk 350 50 = 8 from rfl]
private lemma pi_450 : Nat.primeCounting 450 = 87 := by
  rw [show 450 = 400 + 50 from rfl, primeCounting_add 400 50 (by omega), pi_400, show countChunk 400 50 = 9 from rfl]
private lemma pi_500 : Nat.primeCounting 500 = 95 := by
  rw [show 500 = 450 + 50 from rfl, primeCounting_add 450 50 (by omega), pi_450, show countChunk 450 50 = 8 from rfl]
private lemma pi_550 : Nat.primeCounting 550 = 101 := by
  rw [show 550 = 500 + 50 from rfl, primeCounting_add 500 50 (by omega), pi_500, show countChunk 500 50 = 6 from rfl]
private lemma pi_600 : Nat.primeCounting 600 = 109 := by
  rw [show 600 = 550 + 50 from rfl, primeCounting_add 550 50 (by omega), pi_550, show countChunk 550 50 = 8 from rfl]
private lemma pi_650 : Nat.primeCounting 650 = 118 := by
  rw [show 650 = 600 + 50 from rfl, primeCounting_add 600 50 (by omega), pi_600, show countChunk 600 50 = 9 from rfl]
private lemma pi_700 : Nat.primeCounting 700 = 125 := by
  rw [show 700 = 650 + 50 from rfl, primeCounting_add 650 50 (by omega), pi_650, show countChunk 650 50 = 7 from rfl]
private lemma pi_750 : Nat.primeCounting 750 = 132 := by
  rw [show 750 = 700 + 50 from rfl, primeCounting_add 700 50 (by omega), pi_700, show countChunk 700 50 = 7 from rfl]
private lemma pi_800 : Nat.primeCounting 800 = 139 := by
  rw [show 800 = 750 + 50 from rfl, primeCounting_add 750 50 (by omega), pi_750, show countChunk 750 50 = 7 from rfl]
private lemma pi_850 : Nat.primeCounting 850 = 146 := by
  rw [show 850 = 800 + 50 from rfl, primeCounting_add 800 50 (by omega), pi_800, show countChunk 800 50 = 7 from rfl]
private lemma pi_900 : Nat.primeCounting 900 = 154 := by
  rw [show 900 = 850 + 50 from rfl, primeCounting_add 850 50 (by omega), pi_850, show countChunk 850 50 = 8 from rfl]

theorem OMA.solution : OMA.R_oeis_a239884_R1.H1 := by
  intro n hle h1
  match n, hle, h1 with
  | 0, _, h => omega
  | 1, _, _ =>
    refine ⟨1, by omega, by omega, 0, ?_⟩
    have h1 : Nat.primeCounting (1 * 1) = 0 := by
      rw [show 1 * 1 = 0 + 1 from rfl, primeCounting_add 0 1 (by omega), pi_0, show countChunk 0 1 = 0 from rfl]
    rw [h1, show 0 = 0 + 0 from rfl, primeCounting_add 0 0 (by omega), pi_0, show countChunk 0 0 = 0 from rfl]
  | 2, _, _ =>
    refine ⟨1, by omega, by omega, 0, ?_⟩
    have h1 : Nat.primeCounting (1 * 2) = 1 := by
      rw [show 1 * 2 = 0 + 2 from rfl, primeCounting_add 0 2 (by omega), pi_0, show countChunk 0 2 = 1 from rfl]
    rw [h1, show 1 = 0 + 1 from rfl, primeCounting_add 0 1 (by omega), pi_0, show countChunk 0 1 = 0 from rfl]
  | 3, _, _ =>
    refine ⟨1, by omega, by omega, 1, ?_⟩
    have h1 : Nat.primeCounting (1 * 3) = 2 := by
      rw [show 1 * 3 = 0 + 3 from rfl, primeCounting_add 0 3 (by omega), pi_0, show countChunk 0 3 = 2 from rfl]
    rw [h1, show 2 = 0 + 2 from rfl, primeCounting_add 0 2 (by omega), pi_0, show countChunk 0 2 = 1 from rfl]
  | 4, _, _ =>
    refine ⟨1, by omega, by omega, 1, ?_⟩
    have h1 : Nat.primeCounting (1 * 4) = 2 := by
      rw [show 1 * 4 = 0 + 4 from rfl, primeCounting_add 0 4 (by omega), pi_0, show countChunk 0 4 = 2 from rfl]
    rw [h1, show 2 = 0 + 2 from rfl, primeCounting_add 0 2 (by omega), pi_0, show countChunk 0 2 = 1 from rfl]
  | 5, _, _ =>
    refine ⟨4, by omega, by omega, 2, ?_⟩
    have h1 : Nat.primeCounting (4 * 5) = 8 := by
      rw [show 4 * 5 = 0 + 20 from rfl, primeCounting_add 0 20 (by omega), pi_0, show countChunk 0 20 = 8 from rfl]
    rw [h1, show 8 = 0 + 8 from rfl, primeCounting_add 0 8 (by omega), pi_0, show countChunk 0 8 = 4 from rfl]
  | 6, _, _ =>
    refine ⟨3, by omega, by omega, 2, ?_⟩
    have h1 : Nat.primeCounting (3 * 6) = 7 := by
      rw [show 3 * 6 = 0 + 18 from rfl, primeCounting_add 0 18 (by omega), pi_0, show countChunk 0 18 = 7 from rfl]
    rw [h1, show 7 = 0 + 7 from rfl, primeCounting_add 0 7 (by omega), pi_0, show countChunk 0 7 = 4 from rfl]
  | 7, _, _ =>
    refine ⟨3, by omega, by omega, 2, ?_⟩
    have h1 : Nat.primeCounting (3 * 7) = 8 := by
      rw [show 3 * 7 = 0 + 21 from rfl, primeCounting_add 0 21 (by omega), pi_0, show countChunk 0 21 = 8 from rfl]
    rw [h1, show 8 = 0 + 8 from rfl, primeCounting_add 0 8 (by omega), pi_0, show countChunk 0 8 = 4 from rfl]
  | 8, _, _ =>
    refine ⟨3, by omega, by omega, 2, ?_⟩
    have h1 : Nat.primeCounting (3 * 8) = 9 := by
      rw [show 3 * 8 = 0 + 24 from rfl, primeCounting_add 0 24 (by omega), pi_0, show countChunk 0 24 = 9 from rfl]
    rw [h1, show 9 = 0 + 9 from rfl, primeCounting_add 0 9 (by omega), pi_0, show countChunk 0 9 = 4 from rfl]
  | 9, _, _ =>
    refine ⟨2, by omega, by omega, 2, ?_⟩
    have h1 : Nat.primeCounting (2 * 9) = 7 := by
      rw [show 2 * 9 = 0 + 18 from rfl, primeCounting_add 0 18 (by omega), pi_0, show countChunk 0 18 = 7 from rfl]
    rw [h1, show 7 = 0 + 7 from rfl, primeCounting_add 0 7 (by omega), pi_0, show countChunk 0 7 = 4 from rfl]
  | 10, _, _ =>
    refine ⟨2, by omega, by omega, 2, ?_⟩
    have h1 : Nat.primeCounting (2 * 10) = 8 := by
      rw [show 2 * 10 = 0 + 20 from rfl, primeCounting_add 0 20 (by omega), pi_0, show countChunk 0 20 = 8 from rfl]
    rw [h1, show 8 = 0 + 8 from rfl, primeCounting_add 0 8 (by omega), pi_0, show countChunk 0 8 = 4 from rfl]
  | 11, _, _ =>
    refine ⟨2, by omega, by omega, 2, ?_⟩
    have h1 : Nat.primeCounting (2 * 11) = 8 := by
      rw [show 2 * 11 = 0 + 22 from rfl, primeCounting_add 0 22 (by omega), pi_0, show countChunk 0 22 = 8 from rfl]
    rw [h1, show 8 = 0 + 8 from rfl, primeCounting_add 0 8 (by omega), pi_0, show countChunk 0 8 = 4 from rfl]
  | 12, _, _ =>
    refine ⟨2, by omega, by omega, 2, ?_⟩
    have h1 : Nat.primeCounting (2 * 12) = 9 := by
      rw [show 2 * 12 = 0 + 24 from rfl, primeCounting_add 0 24 (by omega), pi_0, show countChunk 0 24 = 9 from rfl]
    rw [h1, show 9 = 0 + 9 from rfl, primeCounting_add 0 9 (by omega), pi_0, show countChunk 0 9 = 4 from rfl]
  | 13, _, _ =>
    refine ⟨2, by omega, by omega, 2, ?_⟩
    have h1 : Nat.primeCounting (2 * 13) = 9 := by
      rw [show 2 * 13 = 0 + 26 from rfl, primeCounting_add 0 26 (by omega), pi_0, show countChunk 0 26 = 9 from rfl]
    rw [h1, show 9 = 0 + 9 from rfl, primeCounting_add 0 9 (by omega), pi_0, show countChunk 0 9 = 4 from rfl]
  | 14, _, _ =>
    refine ⟨2, by omega, by omega, 2, ?_⟩
    have h1 : Nat.primeCounting (2 * 14) = 9 := by
      rw [show 2 * 14 = 0 + 28 from rfl, primeCounting_add 0 28 (by omega), pi_0, show countChunk 0 28 = 9 from rfl]
    rw [h1, show 9 = 0 + 9 from rfl, primeCounting_add 0 9 (by omega), pi_0, show countChunk 0 9 = 4 from rfl]
  | 15, _, _ =>
    refine ⟨2, by omega, by omega, 2, ?_⟩
    have h1 : Nat.primeCounting (2 * 15) = 10 := by
      rw [show 2 * 15 = 0 + 30 from rfl, primeCounting_add 0 30 (by omega), pi_0, show countChunk 0 30 = 10 from rfl]
    rw [h1, show 10 = 0 + 10 from rfl, primeCounting_add 0 10 (by omega), pi_0, show countChunk 0 10 = 4 from rfl]
  | 16, _, _ =>
    refine ⟨6, by omega, by omega, 3, ?_⟩
    have h1 : Nat.primeCounting (6 * 16) = 24 := by
      rw [show 6 * 16 = 50 + 46 from rfl, primeCounting_add 50 46 (by omega), pi_50, show countChunk 50 46 = 9 from rfl]
    rw [h1, show 24 = 0 + 24 from rfl, primeCounting_add 0 24 (by omega), pi_0, show countChunk 0 24 = 9 from rfl]
  | 17, _, _ =>
    refine ⟨1, by omega, by omega, 2, ?_⟩
    have h1 : Nat.primeCounting (1 * 17) = 7 := by
      rw [show 1 * 17 = 0 + 17 from rfl, primeCounting_add 0 17 (by omega), pi_0, show countChunk 0 17 = 7 from rfl]
    rw [h1, show 7 = 0 + 7 from rfl, primeCounting_add 0 7 (by omega), pi_0, show countChunk 0 7 = 4 from rfl]
  | 18, _, _ =>
    refine ⟨1, by omega, by omega, 2, ?_⟩
    have h1 : Nat.primeCounting (1 * 18) = 7 := by
      rw [show 1 * 18 = 0 + 18 from rfl, primeCounting_add 0 18 (by omega), pi_0, show countChunk 0 18 = 7 from rfl]
    rw [h1, show 7 = 0 + 7 from rfl, primeCounting_add 0 7 (by omega), pi_0, show countChunk 0 7 = 4 from rfl]
  | 19, _, _ =>
    refine ⟨1, by omega, by omega, 2, ?_⟩
    have h1 : Nat.primeCounting (1 * 19) = 8 := by
      rw [show 1 * 19 = 0 + 19 from rfl, primeCounting_add 0 19 (by omega), pi_0, show countChunk 0 19 = 8 from rfl]
    rw [h1, show 8 = 0 + 8 from rfl, primeCounting_add 0 8 (by omega), pi_0, show countChunk 0 8 = 4 from rfl]
  | 20, _, _ =>
    refine ⟨1, by omega, by omega, 2, ?_⟩
    have h1 : Nat.primeCounting (1 * 20) = 8 := by
      rw [show 1 * 20 = 0 + 20 from rfl, primeCounting_add 0 20 (by omega), pi_0, show countChunk 0 20 = 8 from rfl]
    rw [h1, show 8 = 0 + 8 from rfl, primeCounting_add 0 8 (by omega), pi_0, show countChunk 0 8 = 4 from rfl]
  | 21, _, _ =>
    refine ⟨1, by omega, by omega, 2, ?_⟩
    have h1 : Nat.primeCounting (1 * 21) = 8 := by
      rw [show 1 * 21 = 0 + 21 from rfl, primeCounting_add 0 21 (by omega), pi_0, show countChunk 0 21 = 8 from rfl]
    rw [h1, show 8 = 0 + 8 from rfl, primeCounting_add 0 8 (by omega), pi_0, show countChunk 0 8 = 4 from rfl]
  | 22, _, _ =>
    refine ⟨1, by omega, by omega, 2, ?_⟩
    have h1 : Nat.primeCounting (1 * 22) = 8 := by
      rw [show 1 * 22 = 0 + 22 from rfl, primeCounting_add 0 22 (by omega), pi_0, show countChunk 0 22 = 8 from rfl]
    rw [h1, show 8 = 0 + 8 from rfl, primeCounting_add 0 8 (by omega), pi_0, show countChunk 0 8 = 4 from rfl]
  | 23, _, _ =>
    refine ⟨1, by omega, by omega, 2, ?_⟩
    have h1 : Nat.primeCounting (1 * 23) = 9 := by
      rw [show 1 * 23 = 0 + 23 from rfl, primeCounting_add 0 23 (by omega), pi_0, show countChunk 0 23 = 9 from rfl]
    rw [h1, show 9 = 0 + 9 from rfl, primeCounting_add 0 9 (by omega), pi_0, show countChunk 0 9 = 4 from rfl]
  | 24, _, _ =>
    refine ⟨1, by omega, by omega, 2, ?_⟩
    have h1 : Nat.primeCounting (1 * 24) = 9 := by
      rw [show 1 * 24 = 0 + 24 from rfl, primeCounting_add 0 24 (by omega), pi_0, show countChunk 0 24 = 9 from rfl]
    rw [h1, show 9 = 0 + 9 from rfl, primeCounting_add 0 9 (by omega), pi_0, show countChunk 0 9 = 4 from rfl]
  | 25, _, _ =>
    refine ⟨1, by omega, by omega, 2, ?_⟩
    have h1 : Nat.primeCounting (1 * 25) = 9 := by
      rw [show 1 * 25 = 0 + 25 from rfl, primeCounting_add 0 25 (by omega), pi_0, show countChunk 0 25 = 9 from rfl]
    rw [h1, show 9 = 0 + 9 from rfl, primeCounting_add 0 9 (by omega), pi_0, show countChunk 0 9 = 4 from rfl]
  | 26, _, _ =>
    refine ⟨1, by omega, by omega, 2, ?_⟩
    have h1 : Nat.primeCounting (1 * 26) = 9 := by
      rw [show 1 * 26 = 0 + 26 from rfl, primeCounting_add 0 26 (by omega), pi_0, show countChunk 0 26 = 9 from rfl]
    rw [h1, show 9 = 0 + 9 from rfl, primeCounting_add 0 9 (by omega), pi_0, show countChunk 0 9 = 4 from rfl]
  | 27, _, _ =>
    refine ⟨1, by omega, by omega, 2, ?_⟩
    have h1 : Nat.primeCounting (1 * 27) = 9 := by
      rw [show 1 * 27 = 0 + 27 from rfl, primeCounting_add 0 27 (by omega), pi_0, show countChunk 0 27 = 9 from rfl]
    rw [h1, show 9 = 0 + 9 from rfl, primeCounting_add 0 9 (by omega), pi_0, show countChunk 0 9 = 4 from rfl]
  | 28, _, _ =>
    refine ⟨1, by omega, by omega, 2, ?_⟩
    have h1 : Nat.primeCounting (1 * 28) = 9 := by
      rw [show 1 * 28 = 0 + 28 from rfl, primeCounting_add 0 28 (by omega), pi_0, show countChunk 0 28 = 9 from rfl]
    rw [h1, show 9 = 0 + 9 from rfl, primeCounting_add 0 9 (by omega), pi_0, show countChunk 0 9 = 4 from rfl]
  | 29, _, _ =>
    refine ⟨1, by omega, by omega, 2, ?_⟩
    have h1 : Nat.primeCounting (1 * 29) = 10 := by
      rw [show 1 * 29 = 0 + 29 from rfl, primeCounting_add 0 29 (by omega), pi_0, show countChunk 0 29 = 10 from rfl]
    rw [h1, show 10 = 0 + 10 from rfl, primeCounting_add 0 10 (by omega), pi_0, show countChunk 0 10 = 4 from rfl]
  | 30, _, _ =>
    refine ⟨1, by omega, by omega, 2, ?_⟩
    have h1 : Nat.primeCounting (1 * 30) = 10 := by
      rw [show 1 * 30 = 0 + 30 from rfl, primeCounting_add 0 30 (by omega), pi_0, show countChunk 0 30 = 10 from rfl]
    rw [h1, show 10 = 0 + 10 from rfl, primeCounting_add 0 10 (by omega), pi_0, show countChunk 0 10 = 4 from rfl]
  | 31, _, _ =>
    refine ⟨3, by omega, by omega, 3, ?_⟩
    have h1 : Nat.primeCounting (3 * 31) = 24 := by
      rw [show 3 * 31 = 50 + 43 from rfl, primeCounting_add 50 43 (by omega), pi_50, show countChunk 50 43 = 9 from rfl]
    rw [h1, show 24 = 0 + 24 from rfl, primeCounting_add 0 24 (by omega), pi_0, show countChunk 0 24 = 9 from rfl]
  | 32, _, _ =>
    refine ⟨3, by omega, by omega, 3, ?_⟩
    have h1 : Nat.primeCounting (3 * 32) = 24 := by
      rw [show 3 * 32 = 50 + 46 from rfl, primeCounting_add 50 46 (by omega), pi_50, show countChunk 50 46 = 9 from rfl]
    rw [h1, show 24 = 0 + 24 from rfl, primeCounting_add 0 24 (by omega), pi_0, show countChunk 0 24 = 9 from rfl]
  | 33, _, _ =>
    refine ⟨3, by omega, by omega, 3, ?_⟩
    have h1 : Nat.primeCounting (3 * 33) = 25 := by
      rw [show 3 * 33 = 50 + 49 from rfl, primeCounting_add 50 49 (by omega), pi_50, show countChunk 50 49 = 10 from rfl]
    rw [h1, show 25 = 0 + 25 from rfl, primeCounting_add 0 25 (by omega), pi_0, show countChunk 0 25 = 9 from rfl]
  | 34, _, _ =>
    refine ⟨3, by omega, by omega, 3, ?_⟩
    have h1 : Nat.primeCounting (3 * 34) = 26 := by
      rw [show 3 * 34 = 100 + 2 from rfl, primeCounting_add 100 2 (by omega), pi_100, show countChunk 100 2 = 1 from rfl]
    rw [h1, show 26 = 0 + 26 from rfl, primeCounting_add 0 26 (by omega), pi_0, show countChunk 0 26 = 9 from rfl]
  | 35, _, _ =>
    refine ⟨3, by omega, by omega, 3, ?_⟩
    have h1 : Nat.primeCounting (3 * 35) = 27 := by
      rw [show 3 * 35 = 100 + 5 from rfl, primeCounting_add 100 5 (by omega), pi_100, show countChunk 100 5 = 2 from rfl]
    rw [h1, show 27 = 0 + 27 from rfl, primeCounting_add 0 27 (by omega), pi_0, show countChunk 0 27 = 9 from rfl]
  | 36, _, _ =>
    refine ⟨3, by omega, by omega, 3, ?_⟩
    have h1 : Nat.primeCounting (3 * 36) = 28 := by
      rw [show 3 * 36 = 100 + 8 from rfl, primeCounting_add 100 8 (by omega), pi_100, show countChunk 100 8 = 3 from rfl]
    rw [h1, show 28 = 0 + 28 from rfl, primeCounting_add 0 28 (by omega), pi_0, show countChunk 0 28 = 9 from rfl]
  | 37, _, _ =>
    refine ⟨7, by omega, by omega, 4, ?_⟩
    have h1 : Nat.primeCounting (7 * 37) = 55 := by
      rw [show 7 * 37 = 250 + 9 from rfl, primeCounting_add 250 9 (by omega), pi_250, show countChunk 250 9 = 2 from rfl]
    rw [h1, show 55 = 50 + 5 from rfl, primeCounting_add 50 5 (by omega), pi_50, show countChunk 50 5 = 1 from rfl]
  | 38, _, _ =>
    refine ⟨7, by omega, by omega, 4, ?_⟩
    have h1 : Nat.primeCounting (7 * 38) = 56 := by
      rw [show 7 * 38 = 250 + 16 from rfl, primeCounting_add 250 16 (by omega), pi_250, show countChunk 250 16 = 3 from rfl]
    rw [h1, show 56 = 50 + 6 from rfl, primeCounting_add 50 6 (by omega), pi_50, show countChunk 50 6 = 1 from rfl]
  | 39, _, _ =>
    refine ⟨7, by omega, by omega, 4, ?_⟩
    have h1 : Nat.primeCounting (7 * 39) = 58 := by
      rw [show 7 * 39 = 250 + 23 from rfl, primeCounting_add 250 23 (by omega), pi_250, show countChunk 250 23 = 5 from rfl]
    rw [h1, show 58 = 50 + 8 from rfl, primeCounting_add 50 8 (by omega), pi_50, show countChunk 50 8 = 1 from rfl]
  | 40, _, _ =>
    refine ⟨13, by omega, by omega, 5, ?_⟩
    have h1 : Nat.primeCounting (13 * 40) = 97 := by
      rw [show 13 * 40 = 500 + 20 from rfl, primeCounting_add 500 20 (by omega), pi_500, show countChunk 500 20 = 2 from rfl]
    rw [h1, show 97 = 50 + 47 from rfl, primeCounting_add 50 47 (by omega), pi_50, show countChunk 50 47 = 10 from rfl]
  | 41, _, _ =>
    refine ⟨6, by omega, by omega, 4, ?_⟩
    have h1 : Nat.primeCounting (6 * 41) = 53 := by
      rw [show 6 * 41 = 200 + 46 from rfl, primeCounting_add 200 46 (by omega), pi_200, show countChunk 200 46 = 7 from rfl]
    rw [h1, show 53 = 50 + 3 from rfl, primeCounting_add 50 3 (by omega), pi_50, show countChunk 50 3 = 1 from rfl]
  | 42, _, _ =>
    refine ⟨2, by omega, by omega, 3, ?_⟩
    have h1 : Nat.primeCounting (2 * 42) = 23 := by
      rw [show 2 * 42 = 50 + 34 from rfl, primeCounting_add 50 34 (by omega), pi_50, show countChunk 50 34 = 8 from rfl]
    rw [h1, show 23 = 0 + 23 from rfl, primeCounting_add 0 23 (by omega), pi_0, show countChunk 0 23 = 9 from rfl]
  | 43, _, _ =>
    refine ⟨2, by omega, by omega, 3, ?_⟩
    have h1 : Nat.primeCounting (2 * 43) = 23 := by
      rw [show 2 * 43 = 50 + 36 from rfl, primeCounting_add 50 36 (by omega), pi_50, show countChunk 50 36 = 8 from rfl]
    rw [h1, show 23 = 0 + 23 from rfl, primeCounting_add 0 23 (by omega), pi_0, show countChunk 0 23 = 9 from rfl]
  | 44, _, _ =>
    refine ⟨2, by omega, by omega, 3, ?_⟩
    have h1 : Nat.primeCounting (2 * 44) = 23 := by
      rw [show 2 * 44 = 50 + 38 from rfl, primeCounting_add 50 38 (by omega), pi_50, show countChunk 50 38 = 8 from rfl]
    rw [h1, show 23 = 0 + 23 from rfl, primeCounting_add 0 23 (by omega), pi_0, show countChunk 0 23 = 9 from rfl]
  | 45, _, _ =>
    refine ⟨2, by omega, by omega, 3, ?_⟩
    have h1 : Nat.primeCounting (2 * 45) = 24 := by
      rw [show 2 * 45 = 50 + 40 from rfl, primeCounting_add 50 40 (by omega), pi_50, show countChunk 50 40 = 9 from rfl]
    rw [h1, show 24 = 0 + 24 from rfl, primeCounting_add 0 24 (by omega), pi_0, show countChunk 0 24 = 9 from rfl]
  | 46, _, _ =>
    refine ⟨2, by omega, by omega, 3, ?_⟩
    have h1 : Nat.primeCounting (2 * 46) = 24 := by
      rw [show 2 * 46 = 50 + 42 from rfl, primeCounting_add 50 42 (by omega), pi_50, show countChunk 50 42 = 9 from rfl]
    rw [h1, show 24 = 0 + 24 from rfl, primeCounting_add 0 24 (by omega), pi_0, show countChunk 0 24 = 9 from rfl]
  | 47, _, _ =>
    refine ⟨2, by omega, by omega, 3, ?_⟩
    have h1 : Nat.primeCounting (2 * 47) = 24 := by
      rw [show 2 * 47 = 50 + 44 from rfl, primeCounting_add 50 44 (by omega), pi_50, show countChunk 50 44 = 9 from rfl]
    rw [h1, show 24 = 0 + 24 from rfl, primeCounting_add 0 24 (by omega), pi_0, show countChunk 0 24 = 9 from rfl]
  | 48, _, _ =>
    refine ⟨2, by omega, by omega, 3, ?_⟩
    have h1 : Nat.primeCounting (2 * 48) = 24 := by
      rw [show 2 * 48 = 50 + 46 from rfl, primeCounting_add 50 46 (by omega), pi_50, show countChunk 50 46 = 9 from rfl]
    rw [h1, show 24 = 0 + 24 from rfl, primeCounting_add 0 24 (by omega), pi_0, show countChunk 0 24 = 9 from rfl]
  | 49, _, _ =>
    refine ⟨2, by omega, by omega, 3, ?_⟩
    have h1 : Nat.primeCounting (2 * 49) = 25 := by
      rw [show 2 * 49 = 50 + 48 from rfl, primeCounting_add 50 48 (by omega), pi_50, show countChunk 50 48 = 10 from rfl]
    rw [h1, show 25 = 0 + 25 from rfl, primeCounting_add 0 25 (by omega), pi_0, show countChunk 0 25 = 9 from rfl]
  | 50, _, _ =>
    refine ⟨2, by omega, by omega, 3, ?_⟩
    have h1 : Nat.primeCounting (2 * 50) = 25 := by
      rw [show 2 * 50 = 100 + 0 from rfl, primeCounting_add 100 0 (by omega), pi_100, show countChunk 100 0 = 0 from rfl]
    rw [h1, show 25 = 0 + 25 from rfl, primeCounting_add 0 25 (by omega), pi_0, show countChunk 0 25 = 9 from rfl]
  | 51, _, _ =>
    refine ⟨2, by omega, by omega, 3, ?_⟩
    have h1 : Nat.primeCounting (2 * 51) = 26 := by
      rw [show 2 * 51 = 100 + 2 from rfl, primeCounting_add 100 2 (by omega), pi_100, show countChunk 100 2 = 1 from rfl]
    rw [h1, show 26 = 0 + 26 from rfl, primeCounting_add 0 26 (by omega), pi_0, show countChunk 0 26 = 9 from rfl]
  | 52, _, _ =>
    refine ⟨2, by omega, by omega, 3, ?_⟩
    have h1 : Nat.primeCounting (2 * 52) = 27 := by
      rw [show 2 * 52 = 100 + 4 from rfl, primeCounting_add 100 4 (by omega), pi_100, show countChunk 100 4 = 2 from rfl]
    rw [h1, show 27 = 0 + 27 from rfl, primeCounting_add 0 27 (by omega), pi_0, show countChunk 0 27 = 9 from rfl]
  | 53, _, _ =>
    refine ⟨2, by omega, by omega, 3, ?_⟩
    have h1 : Nat.primeCounting (2 * 53) = 27 := by
      rw [show 2 * 53 = 100 + 6 from rfl, primeCounting_add 100 6 (by omega), pi_100, show countChunk 100 6 = 2 from rfl]
    rw [h1, show 27 = 0 + 27 from rfl, primeCounting_add 0 27 (by omega), pi_0, show countChunk 0 27 = 9 from rfl]
  | 54, _, _ =>
    refine ⟨2, by omega, by omega, 3, ?_⟩
    have h1 : Nat.primeCounting (2 * 54) = 28 := by
      rw [show 2 * 54 = 100 + 8 from rfl, primeCounting_add 100 8 (by omega), pi_100, show countChunk 100 8 = 3 from rfl]
    rw [h1, show 28 = 0 + 28 from rfl, primeCounting_add 0 28 (by omega), pi_0, show countChunk 0 28 = 9 from rfl]
  | 55, _, _ =>
    refine ⟨5, by omega, by omega, 4, ?_⟩
    have h1 : Nat.primeCounting (5 * 55) = 58 := by
      rw [show 5 * 55 = 250 + 25 from rfl, primeCounting_add 250 25 (by omega), pi_250, show countChunk 250 25 = 5 from rfl]
    rw [h1, show 58 = 50 + 8 from rfl, primeCounting_add 50 8 (by omega), pi_50, show countChunk 50 8 = 1 from rfl]
  | 56, _, _ =>
    refine ⟨16, by omega, by omega, 6, ?_⟩
    have h1 : Nat.primeCounting (16 * 56) = 154 := by
      rw [show 16 * 56 = 850 + 46 from rfl, primeCounting_add 850 46 (by omega), pi_850, show countChunk 850 46 = 8 from rfl]
    rw [h1, show 154 = 150 + 4 from rfl, primeCounting_add 150 4 (by omega), pi_150, show countChunk 150 4 = 1 from rfl]
  | 57, _, _ =>
    refine ⟨9, by omega, by omega, 5, ?_⟩
    have h1 : Nat.primeCounting (9 * 57) = 97 := by
      rw [show 9 * 57 = 500 + 13 from rfl, primeCounting_add 500 13 (by omega), pi_500, show countChunk 500 13 = 2 from rfl]
    rw [h1, show 97 = 50 + 47 from rfl, primeCounting_add 50 47 (by omega), pi_50, show countChunk 50 47 = 10 from rfl]
  | 58, _, _ =>
    refine ⟨9, by omega, by omega, 5, ?_⟩
    have h1 : Nat.primeCounting (9 * 58) = 98 := by
      rw [show 9 * 58 = 500 + 22 from rfl, primeCounting_add 500 22 (by omega), pi_500, show countChunk 500 22 = 3 from rfl]
    rw [h1, show 98 = 50 + 48 from rfl, primeCounting_add 50 48 (by omega), pi_50, show countChunk 50 48 = 10 from rfl]
  | 59, _, _ =>
    refine ⟨9, by omega, by omega, 5, ?_⟩
    have h1 : Nat.primeCounting (9 * 59) = 99 := by
      rw [show 9 * 59 = 500 + 31 from rfl, primeCounting_add 500 31 (by omega), pi_500, show countChunk 500 31 = 4 from rfl]
    rw [h1, show 99 = 50 + 49 from rfl, primeCounting_add 50 49 (by omega), pi_50, show countChunk 50 49 = 10 from rfl]
  | 60, _, _ =>
    refine ⟨9, by omega, by omega, 5, ?_⟩
    have h1 : Nat.primeCounting (9 * 60) = 99 := by
      rw [show 9 * 60 = 500 + 40 from rfl, primeCounting_add 500 40 (by omega), pi_500, show countChunk 500 40 = 4 from rfl]
    rw [h1, show 99 = 50 + 49 from rfl, primeCounting_add 50 49 (by omega), pi_50, show countChunk 50 49 = 10 from rfl]
  | 61, _, _ =>
    refine ⟨4, by omega, by omega, 4, ?_⟩
    have h1 : Nat.primeCounting (4 * 61) = 53 := by
      rw [show 4 * 61 = 200 + 44 from rfl, primeCounting_add 200 44 (by omega), pi_200, show countChunk 200 44 = 7 from rfl]
    rw [h1, show 53 = 50 + 3 from rfl, primeCounting_add 50 3 (by omega), pi_50, show countChunk 50 3 = 1 from rfl]
  | 62, _, _ =>
    refine ⟨4, by omega, by omega, 4, ?_⟩
    have h1 : Nat.primeCounting (4 * 62) = 53 := by
      rw [show 4 * 62 = 200 + 48 from rfl, primeCounting_add 200 48 (by omega), pi_200, show countChunk 200 48 = 7 from rfl]
    rw [h1, show 53 = 50 + 3 from rfl, primeCounting_add 50 3 (by omega), pi_50, show countChunk 50 3 = 1 from rfl]
  | 63, _, _ =>
    refine ⟨4, by omega, by omega, 4, ?_⟩
    have h1 : Nat.primeCounting (4 * 63) = 54 := by
      rw [show 4 * 63 = 250 + 2 from rfl, primeCounting_add 250 2 (by omega), pi_250, show countChunk 250 2 = 1 from rfl]
    rw [h1, show 54 = 50 + 4 from rfl, primeCounting_add 50 4 (by omega), pi_50, show countChunk 50 4 = 1 from rfl]
  | 64, _, _ =>
    refine ⟨4, by omega, by omega, 4, ?_⟩
    have h1 : Nat.primeCounting (4 * 64) = 54 := by
      rw [show 4 * 64 = 250 + 6 from rfl, primeCounting_add 250 6 (by omega), pi_250, show countChunk 250 6 = 1 from rfl]
    rw [h1, show 54 = 50 + 4 from rfl, primeCounting_add 50 4 (by omega), pi_50, show countChunk 50 4 = 1 from rfl]
  | 65, _, _ =>
    refine ⟨4, by omega, by omega, 4, ?_⟩
    have h1 : Nat.primeCounting (4 * 65) = 55 := by
      rw [show 4 * 65 = 250 + 10 from rfl, primeCounting_add 250 10 (by omega), pi_250, show countChunk 250 10 = 2 from rfl]
    rw [h1, show 55 = 50 + 5 from rfl, primeCounting_add 50 5 (by omega), pi_50, show countChunk 50 5 = 1 from rfl]
  | 66, _, _ =>
    refine ⟨4, by omega, by omega, 4, ?_⟩
    have h1 : Nat.primeCounting (4 * 66) = 56 := by
      rw [show 4 * 66 = 250 + 14 from rfl, primeCounting_add 250 14 (by omega), pi_250, show countChunk 250 14 = 3 from rfl]
    rw [h1, show 56 = 50 + 6 from rfl, primeCounting_add 50 6 (by omega), pi_50, show countChunk 50 6 = 1 from rfl]
  | 67, _, _ =>
    refine ⟨4, by omega, by omega, 4, ?_⟩
    have h1 : Nat.primeCounting (4 * 67) = 56 := by
      rw [show 4 * 67 = 250 + 18 from rfl, primeCounting_add 250 18 (by omega), pi_250, show countChunk 250 18 = 3 from rfl]
    rw [h1, show 56 = 50 + 6 from rfl, primeCounting_add 50 6 (by omega), pi_50, show countChunk 50 6 = 1 from rfl]
  | 68, _, _ =>
    refine ⟨4, by omega, by omega, 4, ?_⟩
    have h1 : Nat.primeCounting (4 * 68) = 58 := by
      rw [show 4 * 68 = 250 + 22 from rfl, primeCounting_add 250 22 (by omega), pi_250, show countChunk 250 22 = 5 from rfl]
    rw [h1, show 58 = 50 + 8 from rfl, primeCounting_add 50 8 (by omega), pi_50, show countChunk 50 8 = 1 from rfl]
  | 69, _, _ =>
    refine ⟨4, by omega, by omega, 4, ?_⟩
    have h1 : Nat.primeCounting (4 * 69) = 58 := by
      rw [show 4 * 69 = 250 + 26 from rfl, primeCounting_add 250 26 (by omega), pi_250, show countChunk 250 26 = 5 from rfl]
    rw [h1, show 58 = 50 + 8 from rfl, primeCounting_add 50 8 (by omega), pi_50, show countChunk 50 8 = 1 from rfl]
  | 70, _, _ =>
    refine ⟨13, by omega, by omega, 6, ?_⟩
    have h1 : Nat.primeCounting (13 * 70) = 155 := by
      rw [show 13 * 70 = 900 + 10 from rfl, primeCounting_add 900 10 (by omega), pi_900, show countChunk 900 10 = 1 from rfl]
    rw [h1, show 155 = 150 + 5 from rfl, primeCounting_add 150 5 (by omega), pi_150, show countChunk 150 5 = 1 from rfl]
  | _ + 71, h, _ => omega
