import OMAReductions.R_oeis_a037020_R1_H2_R1

/-! A list of the smaller prime summands certifies the even interval 1002–1500. -/

private def trial (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n < 1600) &&
    (List.range 40).all (fun d => decide (d < 2 ∨ n ≤ d ∨ n % d ≠ 0))

private theorem trial_prime {n : ℕ} (h : trial n = true) : n.Prime := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1.1, ?_⟩
  intro d hd hu hdn
  have hs : n.sqrt < 40 := Nat.sqrt_lt.mpr h.1.2
  have hh := h.2 d (lt_of_le_of_lt hu hs)
  have hlt := Nat.sqrt_lt_self h.1.1
  have hz := Nat.mod_eq_zero_of_dvd hdn
  omega

private def checkPairs : ℕ → List ℕ → Bool
  | _, [] => true
  | n, p :: ps =>
    (trial p && trial (n-p) && decide (p < n-p)) && checkPairs (n+2) ps

private theorem soundPairs (ps : List ℕ) (n : ℕ) (h : checkPairs n ps = true) :
    ∀ i : ℕ, i < ps.length → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n+2*i = p+q := by
  induction ps generalizing n with
  | nil => simp
  | cons p ps ih =>
    simp only [checkPairs, Bool.and_eq_true, decide_eq_true_eq] at h
    intro i hi
    cases i with
    | zero => exact ⟨p, n-p, trial_prime h.1.1.1, trial_prime h.1.1.2, h.1.2.ne, by have := h.1.2; omega⟩
    | succ j =>
      obtain ⟨a,b,ha,hb,hab,hs⟩ := ih (n+2) h.2 j (by simpa using hi)
      exact ⟨a,b,ha,hb,hab,by omega⟩

private theorem chunk0 (n : ℕ) (lo : 1000 < n) (hi : n ≤ 1050) (h : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p + q := by
  let ps : List ℕ := [5, 7, 23, 11, 13, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 7, 17, 11]
  have hc : checkPairs 1002 ps = true := by decide +kernel
  have hl : ps.length = 25 := by decide
  obtain ⟨k, hk⟩ := h
  have hr := soundPairs ps 1002 hc (k - 501) (by omega)
  rwa [show 1002 + 2 * (k - 501) = n by omega] at hr

private theorem chunk1 (n : ℕ) (lo : 1050 < n) (hi : n ≤ 1100) (h : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p + q := by
  let ps : List ℕ := [3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 23, 17, 19, 3, 5, 3, 3, 5, 3]
  have hc : checkPairs 1052 ps = true := by decide +kernel
  have hl : ps.length = 25 := by decide
  obtain ⟨k, hk⟩ := h
  have hr := soundPairs ps 1052 hc (k - 526) (by omega)
  rwa [show 1052 + 2 * (k - 526) = n by omega] at hr

private theorem chunk2 (n : ℕ) (lo : 1100 < n) (hi : n ≤ 1150) (h : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p + q := by
  let ps : List ℕ := [5, 7, 3, 5, 7, 3, 5, 7, 31, 3, 5, 7, 3, 5, 7, 3, 5, 7, 29, 11, 13, 41, 17, 19, 41]
  have hc : checkPairs 1102 ps = true := by decide +kernel
  have hl : ps.length = 25 := by decide
  obtain ⟨k, hk⟩ := h
  have hr := soundPairs ps 1102 hc (k - 551) (by omega)
  rwa [show 1102 + 2 * (k - 551) = n by omega] at hr

private theorem chunk3 (n : ℕ) (lo : 1150 < n) (hi : n ≤ 1200) (h : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p + q := by
  let ps : List ℕ := [23, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 3, 5, 7, 17, 11, 3, 5, 7, 3, 5, 7, 3, 5, 7]
  have hc : checkPairs 1152 ps = true := by decide +kernel
  have hl : ps.length = 25 := by decide
  obtain ⟨k, hk⟩ := h
  have hr := soundPairs ps 1152 hc (k - 576) (by omega)
  rwa [show 1152 + 2 * (k - 576) = n by omega] at hr

private theorem chunk4 (n : ℕ) (lo : 1200 < n) (hi : n ≤ 1250) (h : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p + q := by
  let ps : List ℕ := [31, 3, 5, 7, 17, 11, 13, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13]
  have hc : checkPairs 1202 ps = true := by decide +kernel
  have hl : ps.length = 25 := by decide
  obtain ⟨k, hk⟩ := h
  have hr := soundPairs ps 1202 hc (k - 601) (by omega)
  rwa [show 1202 + 2 * (k - 601) = n by omega] at hr

private theorem chunk5 (n : ℕ) (lo : 1250 < n) (hi : n ≤ 1300) (h : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p + q := by
  let ps : List ℕ := [3, 5, 7, 29, 11, 3, 5, 7, 19, 11, 13, 37, 17, 19, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3]
  have hc : checkPairs 1252 ps = true := by decide +kernel
  have hl : ps.length = 25 := by decide
  obtain ⟨k, hk⟩ := h
  have hr := soundPairs ps 1252 hc (k - 626) (by omega)
  rwa [show 1252 + 2 * (k - 626) = n by omega] at hr

private theorem chunk6 (n : ℕ) (lo : 1300 < n) (hi : n ≤ 1350) (h : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p + q := by
  let ps : List ℕ := [5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 23, 17, 19, 29, 23]
  have hc : checkPairs 1302 ps = true := by decide +kernel
  have hl : ps.length = 25 := by decide
  obtain ⟨k, hk⟩ := h
  have hr := soundPairs ps 1302 hc (k - 651) (by omega)
  rwa [show 1302 + 2 * (k - 651) = n by omega] at hr

private theorem chunk7 (n : ℕ) (lo : 1350 < n) (hi : n ≤ 1400) (h : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p + q := by
  let ps : List ℕ := [31, 47, 29, 31, 41, 41, 3, 5, 7, 3, 5, 7, 3, 5, 7, 61, 3, 5, 7, 17, 11, 13, 23, 17, 19]
  have hc : checkPairs 1352 ps = true := by decide +kernel
  have hl : ps.length = 25 := by decide
  obtain ⟨k, hk⟩ := h
  have hr := soundPairs ps 1352 hc (k - 676) (by omega)
  rwa [show 1352 + 2 * (k - 676) = n by omega] at hr

private theorem chunk8 (n : ℕ) (lo : 1400 < n) (hi : n ≤ 1450) (h : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p + q := by
  let ps : List ℕ := [3, 5, 7, 41, 11, 3, 5, 7, 19, 11, 13, 43, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3]
  have hc : checkPairs 1402 ps = true := by decide +kernel
  have hl : ps.length = 25 := by decide
  obtain ⟨k, hk⟩ := h
  have hr := soundPairs ps 1402 hc (k - 701) (by omega)
  rwa [show 1402 + 2 * (k - 701) = n by omega] at hr

private theorem chunk9 (n : ℕ) (lo : 1450 < n) (hi : n ≤ 1500) (h : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p + q := by
  let ps : List ℕ := [5, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 3, 5, 7, 29, 11, 3, 3, 5, 3, 3, 5, 3, 5, 7]
  have hc : checkPairs 1452 ps = true := by decide +kernel
  have hl : ps.length = 25 := by decide
  obtain ⟨k, hk⟩ := h
  have hr := soundPairs ps 1452 hc (k - 726) (by omega)
  rwa [show 1452 + 2 * (k - 726) = n by omega] at hr

private theorem distinct_pairs_1500 (n : ℕ) (lo : 1000 < n) (hi : n ≤ 1500) (h : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p + q := by
  by_cases h0 : n ≤ 1050
  · exact chunk0 n (by omega) h0 h
  by_cases h1 : n ≤ 1100
  · exact chunk1 n (by omega) h1 h
  by_cases h2 : n ≤ 1150
  · exact chunk2 n (by omega) h2 h
  by_cases h3 : n ≤ 1200
  · exact chunk3 n (by omega) h3 h
  by_cases h4 : n ≤ 1250
  · exact chunk4 n (by omega) h4 h
  by_cases h5 : n ≤ 1300
  · exact chunk5 n (by omega) h5 h
  by_cases h6 : n ≤ 1350
  · exact chunk6 n (by omega) h6 h
  by_cases h7 : n ≤ 1400
  · exact chunk7 n (by omega) h7 h
  by_cases h8 : n ≤ 1450
  · exact chunk8 n (by omega) h8 h
  exact chunk9 n (by omega) hi h

theorem OMA.solution : OMA.R_oeis_a037020_R1_H2_R1.H1 := by
  intro n lo hi h
  exact distinct_pairs_1500 n lo (by omega) h
