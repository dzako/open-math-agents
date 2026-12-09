import OMAReductions.R_oeis_a242802_R1

open OMA.S_oeis_a242802

private def noDivFrom (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 => if n < d * d then true else if n % d == 0 then false else noDivFrom n (d + 1) fuel

private def isPrimeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDivFrom n 2 60

private lemma noDivFrom_sound (n : ℕ) :
    ∀ fuel d, noDivFrom n d fuel = true → ∀ k, d ≤ k → k < d + fuel → k * k ≤ n → n % k ≠ 0 := by
  intro fuel
  induction fuel with
  | zero => intro d _ k hk1 hk2; omega
  | succ fuel ih =>
    intro d h k hk1 hk2 hsq
    unfold noDivFrom at h
    split at h
    · nlinarith
    · split at h
      · simp at h
      · rename_i hlt hndiv
        rcases eq_or_lt_of_le hk1 with rfl | hgt
        · simpa using hndiv
        · exact ih (d + 1) h k (by omega) (by omega) hsq

private lemma isPrimeB_sound {n : ℕ} (hn : n < 3600) (h : isPrimeB n = true) : Nat.Prime n := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
  have hn2 : 2 ≤ n := h.1
  by_contra hnp
  have hm := Nat.minFac_dvd n
  have hsq : Nat.minFac n * Nat.minFac n ≤ n := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    rwa [sq] at this
  have h2 : 2 ≤ n.minFac := (Nat.minFac_prime (n := n) (by omega)).two_le
  have hlt : Nat.minFac n < 2 + 60 := by nlinarith
  exact noDivFrom_sound n 60 2 h.2 (Nat.minFac n) h2 hlt hsq (Nat.mod_eq_zero_of_dvd hm)

private lemma isPrimeB_iff {n : ℕ} (hn : n < 3600) : isPrimeB n = true ↔ Nat.Prime n := by
  refine ⟨isPrimeB_sound hn, fun hp => ?_⟩
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hp.two_le, ?_⟩
  suffices ∀ fuel d, 2 ≤ d → noDivFrom n d fuel = true from this 60 2 le_rfl
  intro fuel
  induction fuel with
  | zero => intro d _; rfl
  | succ fuel ih =>
    intro d hd
    unfold noDivFrom
    split
    · rfl
    · rename_i hge
      have hnd : ¬ (n % d == 0) := by
        simp only [beq_iff_eq]
        intro h0
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero h0
        rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | rfl
        · omega
        · nlinarith
      simp only [hnd]
      exact ih (d + 1) (by omega)

/-- Walk `0..809` once, accumulating `(count_of_primes_below_p, p)` for each prime `p`. -/
private def countPrimesUpTo : ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _, acc => acc
  | n + 1, c, acc =>
    let cur := 810 - (n + 1)
    if isPrimeB cur then countPrimesUpTo n (c + 1) ((c + 1, cur) :: acc)
    else countPrimesUpTo n c acc

private lemma countPrimesUpTo_spec :
    ∀ n c acc,
      (∀ x ∈ acc, Nat.Prime x.2 ∧ Nat.count Nat.Prime x.2 + 1 = x.1) →
      c = Nat.count Nat.Prime (810 - n) →
      n ≤ 810 →
      ∀ x ∈ countPrimesUpTo n c acc, Nat.Prime x.2 ∧ Nat.count Nat.Prime x.2 + 1 = x.1 := by
  intro n
  induction n with
  | zero => intro c acc hacc _ _; exact hacc
  | succ n ih =>
    intro c acc hacc hc hn
    unfold countPrimesUpTo
    dsimp only
    have hcur_lt : 810 - (n + 1) < 3600 := by omega
    have hnext : 810 - n = (810 - (n + 1)) + 1 := by omega
    split
    · rename_i hp
      have hprime : Nat.Prime (810 - (n + 1)) := isPrimeB_sound hcur_lt hp
      apply ih (c + 1) ((c + 1, 810 - (n + 1)) :: acc)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hprime, by dsimp; omega⟩
        · exact hacc x hx
      · rw [hnext, Nat.count_succ, if_pos hprime, hc]
      · omega
    · rename_i hnp
      have hnotp : ¬ Nat.Prime (810 - (n + 1)) := fun hp => hnp ((isPrimeB_iff hcur_lt).mpr hp)
      apply ih c acc hacc
      · rw [hnext, Nat.count_succ, if_neg hnotp, hc]; simp
      · omega

private def goodTriples : List (ℕ × ℕ × ℕ) :=
  [(2, 3, 2), (3, 5, 2), (4, 7, 2), (6, 13, 11), (7, 17, 5), (10, 29, 3), (11, 31, 17),
   (13, 41, 19), (17, 59, 7), (18, 61, 17), (21, 73, 7), (31, 127, 41), (37, 157, 17),
   (40, 173, 13), (41, 179, 131), (46, 199, 13), (48, 223, 79), (49, 227, 139),
   (52, 239, 23), (53, 241, 191), (58, 271, 257), (60, 281, 89), (64, 311, 277),
   (66, 317, 293), (70, 349, 5), (71, 353, 179), (72, 359, 5), (73, 367, 181),
   (75, 379, 283), (81, 419, 269), (85, 439, 31), (92, 479, 151), (93, 487, 199),
   (96, 503, 131), (100, 541, 211), (102, 557, 71), (109, 599, 11), (117, 643, 11),
   (119, 653, 439), (127, 709, 67), (136, 769, 311), (137, 773, 79), (140, 809, 757)]

private def primeTable : List (ℕ × ℕ) := countPrimesUpTo 810 0 []

private def checkTriples : Bool :=
  goodTriples.all fun t =>
    decide (1 ≤ t.1) && decide (t.2.2 < t.2.1) && decide (t.2.2 < 3600) &&
    decide ((t.1 * t.2.2) % t.2.1 = 1) && isPrimeB t.2.2 &&
    primeTable.contains (t.1, t.2.1)

private lemma checkTriples_ok : checkTriples = true := by decide +kernel

private lemma goodTriples_sound {k pk q : ℕ} (hmem : (k, pk, q) ∈ goodTriples) : InA242754 k := by
  have hall := List.all_eq_true.mp checkTriples_ok (k, pk, q) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hall
  obtain ⟨⟨⟨⟨⟨hk1, hqlt⟩, hq3600⟩, hmod⟩, hqprime⟩, htbl⟩ := hall
  have hspec := countPrimesUpTo_spec 810 0 [] (by simp) (by simp) le_rfl (k, pk) htbl
  have hnth : nthPrime k = pk := by
    unfold nthPrime
    have hspec2 : Nat.count Nat.Prime pk + 1 = k := hspec.2
    have hcnt : Nat.count Nat.Prime pk = k - 1 := by omega
    rw [← hcnt, Nat.nth_count hspec.1]
  exact ⟨hk1, q, isPrimeB_sound hq3600 hqprime, hnth ▸ hqlt, hnth ▸ hmod⟩

private def goodKs : List ℕ := goodTriples.map Prod.fst

private def checkRange : ℕ → Bool
  | 0 => true
  | m + 1 =>
    let n := m + 4
    goodKs.any (fun k => decide (k < n) && isPrimeB (n - k)) && checkRange m

private lemma checkRange_ok : checkRange 2997 = true := by decide +kernel

private lemma checkRange_sound : ∀ m n, checkRange m = true → 3 < n → n < m + 4 →
    ∃ k ∈ goodKs, k < n ∧ isPrimeB (n - k) = true := by
  intro m
  induction m with
  | zero => intro n _ h1 h2; omega
  | succ m ih =>
    intro n h h1 h2
    unfold checkRange at h
    simp only [Bool.and_eq_true] at h
    by_cases htop : n = m + 4
    · subst htop
      obtain ⟨k, hk, hcond⟩ := List.any_eq_true.mp h.1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨k, hk, hcond.1, hcond.2⟩
    · exact ih n h.2 h1 (by omega)

theorem OMA.solution : OMA.R_oeis_a242802_R1.H1 := by
  intro n h1 h2
  obtain ⟨k, hk, hkn, hp⟩ := checkRange_sound 2997 n checkRange_ok h1 (by omega)
  obtain ⟨⟨k', pk, q⟩, hmem, rfl⟩ := List.mem_map.mp hk
  have hin := goodTriples_sound hmem
  have hk'pos : 1 ≤ k' := hin.1
  refine ⟨n - k', isPrimeB_sound (by omega) hp, by omega, ?_⟩
  have hsub : n - (n - k') = k' := by omega
  rw [hsub]
  exact hin
