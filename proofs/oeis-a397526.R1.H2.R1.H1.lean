import OMAReductions.R_oeis_a397526_R1_H2_R1

private def divisors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359]

private def P : ℕ := 33145029365917644537041586451002838777754047982048976093256545773949681076083753038263261851007891975336318712022358509317861766127318306017798990
private def test (x : ℕ) := if x < 366 then decide x.Prime else x.gcd P == 1
private theorem covers : ∀ i : Fin 366, i.val.Prime → i.val ∣ P := by decide +kernel
private theorem factors : ∀ d ∈ divisors, 0 < d ∧ d < 366 := by decide +kernel
private theorem primeprod (x : ℕ) (hp : x.Prime) (hx : 366 ≤ x) (l : List ℕ)
    (hl : ∀ d ∈ l, 0 < d ∧ d < 366) : ¬ x ∣ l.prod := by
  induction l with
  | nil => simpa using hp.not_dvd_one
  | cons d l ih =>
    rw [List.prod_cons, hp.dvd_mul]; rintro (h|h)
    · have h' := Nat.le_of_dvd (hl d (by simp)).1 h
      have := (hl d (by simp)).2; omega
    · exact ih (fun a ha => hl a (by simp [ha])) h
private theorem correct {x : ℕ} (hx : x < 133000) : test x = true ↔ x.Prime := by
  unfold test; split
  · simp
  next hlarge =>
    simp only [beq_iff_eq]; constructor
    · intro hg; by_contra hn
      have hb := Nat.minFac_sq_le_self (by omega : 0 < x) hn
      have hf : x.minFac < 366 := by
        by_contra! w
        have W := Nat.mul_self_le_mul_self w
        nlinarith
      have hp := Nat.minFac_prime (by omega : x ≠ 1)
      have hd := Nat.dvd_gcd x.minFac_dvd (covers ⟨_,hf⟩ hp)
      rw [hg] at hd; exact hp.not_dvd_one hd
    · intro hp; apply hp.coprime_iff_not_dvd.mpr
      have hP : P = divisors.prod := by decide +kernel
      rw [hP]; exact primeprod x hp (by omega) divisors factors

private def okp (x : ℕ) := decide (x<133000) && test x
private lemma ok_prime {x : ℕ} (h : okp x = true) : x.Prime := by
  simp only [okp,Bool.and_eq_true,decide_eq_true_eq] at h
  exact (correct h.1).mp h.2

private def good : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | k, (p,q) :: rest => (okp p && okp q && decide (6*k=p+q) && okp (2*p+1) && okp (4*q+1)) && good (k+1) rest

private theorem realize (rows : List (ℕ × ℕ)) (k n : ℕ) (h : good k rows = true)
    (lo : k ≤ n) (hi : n < k + rows.length) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6*n=p+q ∧ (2*p+1).Prime ∧ (4*q+1).Prime := by
  induction rows generalizing k with
  | nil => simp at hi; omega
  | cons pair tail ih =>
    rcases pair with ⟨p,q⟩
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hn : n = k
    · subst n; obtain ⟨⟨⟨⟨hp,hq⟩,hs⟩,hp2⟩,hq4⟩ := h.1
      exact ⟨p,q,ok_prime hp, ok_prime hq, hs, ok_prime hp2, ok_prime hq4⟩
    · apply ih (k+1) h.2 (by omega)
      simp only [List.length_cons] at hi
      omega

private def row201 : List (ℕ × ℕ) := [(83,1123), (83,1129), (89,1129), (131,1093), (191,1039), (113,1123), (113,1129), (251,997), (131,1123), (131,1129)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block201 (n : ℕ) (a : 201 ≤ n) (b : n < 211) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6*n=p+q ∧ (2*p+1).Prime ∧ (4*q+1).Prime :=
  realize row201 201 n (by decide) a b

private def row211 : List (ℕ × ℕ) := [(173,1093), (179,1093), (191,1087), (191,1093), (251,1039), (173,1123), (5,1297), (11,1297), (191,1123), (23,1297)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block211 (n : ℕ) (a : 211 ≤ n) (b : n < 221) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6*n=p+q ∧ (2*p+1).Prime ∧ (4*q+1).Prime :=
  realize row211 211 n (by decide) a b

private def row221 : List (ℕ × ℕ) := [(29,1297), (5,1327), (11,1327), (251,1093), (23,1327), (29,1327), (233,1129), (41,1327), (251,1123), (53,1327)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block221 (n : ℕ) (a : 221 ≤ n) (b : n < 231) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6*n=p+q ∧ (2*p+1).Prime ∧ (4*q+1).Prime :=
  realize row221 221 n (by decide) a b

private def row231 : List (ℕ × ℕ) := [(89,1297), (359,1033), (359,1039), (281,1123), (83,1327), (89,1327), (293,1129), (5,1423), (5,1429), (11,1429)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block231 (n : ℕ) (a : 231 ≤ n) (b : n < 241) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6*n=p+q ∧ (2*p+1).Prime ∧ (4*q+1).Prime :=
  realize row231 231 n (by decide) a b

private def row241 : List (ℕ × ℕ) := [(23,1423), (23,1429), (5,1453), (11,1453), (41,1429), (23,1453), (29,1453), (191,1297), (41,1453), (173,1327)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block241 (n : ℕ) (a : 241 ≤ n) (b : n < 251) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6*n=p+q ∧ (2*p+1).Prime ∧ (4*q+1).Prime :=
  realize row241 241 n (by decide) a b

private def row251 : List (ℕ × ℕ) := [(53,1453), (83,1429), (89,1429), (431,1093), (233,1297), (83,1453), (89,1453), (5,1543), (5,1549), (11,1549)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block251 (n : ℕ) (a : 251 ≤ n) (b : n < 261) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6*n=p+q ∧ (2*p+1).Prime ∧ (4*q+1).Prime :=
  realize row251 251 n (by decide) a b

private def row261 : List (ℕ × ℕ) := [(23,1543), (5,1567), (11,1567), (5,1579), (11,1579), (29,1567), (5,1597), (11,1597), (191,1423), (23,1597)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block261 (n : ℕ) (a : 261 ≤ n) (b : n < 271) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6*n=p+q ∧ (2*p+1).Prime ∧ (4*q+1).Prime :=
  realize row261 261 n (by decide) a b

private def row271 : List (ℕ × ℕ) := [(29,1597), (53,1579), (41,1597), (191,1453), (53,1597), (89,1567), (83,1579), (5,1663), (11,1663), (83,1597)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block271 (n : ℕ) (a : 271 ≤ n) (b : n < 281) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6*n=p+q ∧ (2*p+1).Prime ∧ (4*q+1).Prime :=
  realize row271 271 n (by decide) a b

private def row281 : List (ℕ × ℕ) := [(23,1663), (29,1663), (131,1567), (41,1663), (113,1597), (53,1663), (173,1549), (131,1597), (191,1543), (173,1567)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block281 (n : ℕ) (a : 281 ≤ n) (b : n < 291) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6*n=p+q ∧ (2*p+1).Prime ∧ (4*q+1).Prime :=
  realize row281 281 n (by decide) a b

private def row291 : List (ℕ × ℕ) := [(83,1663), (89,1663), (5,1753), (11,1753), (173,1597), (23,1753), (5,1777), (11,1777), (41,1753), (23,1777)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block291 (n : ℕ) (a : 291 ≤ n) (b : n < 301) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6*n=p+q ∧ (2*p+1).Prime ∧ (4*q+1).Prime :=
  realize row291 291 n (by decide) a b

private def row301 : List (ℕ × ℕ) := [(29,1777), (233,1579), (41,1777), (281,1543), (53,1777), (83,1753), (89,1753), (251,1597), (191,1663), (83,1777)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block301 (n : ℕ) (a : 301 ≤ n) (b : n < 311) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6*n=p+q ∧ (2*p+1).Prime ∧ (4*q+1).Prime :=
  realize row301 301 n (by decide) a b

private def row311 : List (ℕ × ℕ) := [(89,1777), (293,1579), (281,1597), (5,1879), (11,1879), (233,1663), (23,1879), (29,1879), (251,1663), (41,1879)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block311 (n : ℕ) (a : 311 ≤ n) (b : n < 321) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6*n=p+q ∧ (2*p+1).Prime ∧ (4*q+1).Prime :=
  realize row311 311 n (by decide) a b

private def row321 : List (ℕ × ℕ) := [(173,1753), (53,1879), (359,1579), (191,1753), (173,1777), (179,1777), (83,1879), (89,1879), (431,1543), (431,1549)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block321 (n : ℕ) (a : 321 ≤ n) (b : n < 331) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6*n=p+q ∧ (2*p+1).Prime ∧ (4*q+1).Prime :=
  realize row321 321 n (by decide) a b

private def row331 : List (ℕ × ℕ) := [(233,1753), (5,1987), (11,1987), (251,1753), (23,1987), (29,1987), (5,2017), (11,2017), (5,2029), (11,2029)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block331 (n : ℕ) (a : 331 ≤ n) (b : n < 341) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6*n=p+q ∧ (2*p+1).Prime ∧ (4*q+1).Prime :=
  realize row331 331 n (by decide) a b

private def row341 : List (ℕ × ℕ) := [(29,2017), (23,2029), (29,2029), (641,1423), (41,2029), (89,1987), (53,2029), (491,1597), (431,1663), (83,2017)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block341 (n : ℕ) (a : 341 ≤ n) (b : n < 351) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6*n=p+q ∧ (2*p+1).Prime ∧ (4*q+1).Prime :=
  realize row341 341 n (by decide) a b

theorem OMA.solution : OMA.R_oeis_a397526_R1_H2_R1.H1 := by
  intro n hn hmax _
  by_cases h201 : n < 211
  · exact block201 n (by omega) h201
  by_cases h211 : n < 221
  · exact block211 n (by omega) h211
  by_cases h221 : n < 231
  · exact block221 n (by omega) h221
  by_cases h231 : n < 241
  · exact block231 n (by omega) h231
  by_cases h241 : n < 251
  · exact block241 n (by omega) h241
  by_cases h251 : n < 261
  · exact block251 n (by omega) h251
  by_cases h261 : n < 271
  · exact block261 n (by omega) h261
  by_cases h271 : n < 281
  · exact block271 n (by omega) h271
  by_cases h281 : n < 291
  · exact block281 n (by omega) h281
  by_cases h291 : n < 301
  · exact block291 n (by omega) h291
  by_cases h301 : n < 311
  · exact block301 n (by omega) h301
  by_cases h311 : n < 321
  · exact block311 n (by omega) h311
  by_cases h321 : n < 331
  · exact block321 n (by omega) h321
  by_cases h331 : n < 341
  · exact block331 n (by omega) h331
  exact block341 n (by omega) (by omega)
