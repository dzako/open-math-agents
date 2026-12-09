import OMAReductions.R_oeis_a167790_R1


private def fastFactorial : ℕ := 3596379714198470286834416093499120610424229900364391224532834449464040783173935174009415272283222955223703033232540907358531407540899533434163257513319184607607402499823560677509804153294961606478012389110401148755537449719910858439685442381212267367508832541753883534531653060385340915471634661479246446949097582635514844038750987379668075215585951377596267971630212139285504807418194311057366183537046483105030633863414686936046207508616686161000763406743662136416455126811352512485084100602711080219097247341068212548553722875862281634518471998655668658761328903776844580061656971084756558292024720566147385382134827594709958141623698104207949437137853540324977567769828994477969673207518254707548645448840492125372064727040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def quickPrime (x : ℕ) : Bool :=
  if x < 382 then decide x.Prime else Nat.gcd x fastFactorial == 1

private def countBlock (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => countBlock lo n + (quickPrime (lo + n)).toNat

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fastFactorial_eq : fastFactorial = Nat.factorial 381 := by decide

private theorem quickPrime_eq (x : ℕ) (hx : x ≤ 145267) :
    quickPrime x = decide x.Prime := by
  unfold quickPrime
  split
  · rfl
  next hlarge =>
    rw [fastFactorial_eq]
    by_cases hp : x.Prime
    · have hnot : ¬ x ∣ Nat.factorial 381 :=
        fun hd => hlarge (by have := hp.dvd_factorial.mp hd; omega)
      have hc := hp.coprime_iff_not_dvd.mpr hnot
      simp [hp, show Nat.gcd x (Nat.factorial 381) = 1 from hc]
    · have hxpos : 0 < x := by omega
      have hmin := Nat.minFac_sq_le_self hxpos hp
      have hle : x.minFac ≤ 381 := by
        by_contra! h
        have hsq : 382 ^ 2 ≤ x.minFac ^ 2 := Nat.pow_le_pow_left h 2
        omega
      have hprime := Nat.minFac_prime (show x ≠ 1 by omega)
      have hdvd := Nat.dvd_factorial hprime.pos hle
      have hne : Nat.gcd x (Nat.factorial 381) ≠ 1 := by
        intro he
        have hd := Nat.dvd_gcd (Nat.minFac_dvd x) hdvd
        rw [he] at hd
        have h1 := Nat.dvd_one.mp hd
        exact hprime.ne_one h1
      simp [hp, hne]

private theorem countBlock_eq (lo len : ℕ) (h : lo + len ≤ 145268) :
    Nat.primeCounting' (lo + len) = Nat.primeCounting' lo + countBlock lo len := by
  induction len with
  | zero => simp [countBlock]
  | succ len ih =>
    have hbound : lo + len ≤ 145267 := by omega
    rw [Nat.add_succ, Nat.primeCounting', Nat.count_succ]
    change Nat.primeCounting' (lo + len) + (if Nat.Prime (lo + len) then 1 else 0) = _
    rw [ih (by omega), countBlock, quickPrime_eq _ hbound, Nat.add_assoc]
    by_cases hp : Nat.Prime (lo + len) <;> simp [hp, Nat.primeCounting']

private theorem step {lo hi a b : ℕ}
    (prev : Nat.primeCounting' lo = a)
    (check : lo ≤ hi ∧ hi ≤ 145268 ∧ a + countBlock lo (hi - lo) = b) :
    Nat.primeCounting' hi = b := by
  obtain ⟨hle, hhi, hv⟩ := check
  have he : lo + (hi - lo) = hi := by omega
  have h := countBlock_eq lo (hi - lo) (by omega)
  rw [he, prev, hv] at h
  exact h

open OMA.S_oeis_a167790

private def sumBlock (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumBlock lo n + if quickPrime (lo + n) then lo + n else 0

private noncomputable def primeSum (bound : ℕ) : ℕ :=
  ∑ x ∈ Finset.range bound, if x.Prime then x else 0

private theorem sumBlock_eq (lo len : ℕ) (h : lo + len ≤ 145268) :
    primeSum (lo + len) = primeSum lo + sumBlock lo len := by
  induction len with
  | zero => simp [sumBlock]
  | succ len ih =>
    have hbound : lo + len ≤ 145267 := by omega
    rw [Nat.add_succ, primeSum, Finset.sum_range_succ]
    change primeSum (lo + len) + (if (lo + len).Prime then lo + len else 0) = _
    rw [ih (by omega), sumBlock, quickPrime_eq _ hbound, Nat.add_assoc]
    by_cases hp : (lo + len).Prime <;> simp [hp]

private theorem sumStep {lo hi a b : ℕ}
    (prev : primeSum lo = a)
    (check : lo ≤ hi ∧ hi ≤ 145268 ∧ a + sumBlock lo (hi - lo) = b) :
    primeSum hi = b := by
  obtain ⟨hle, hhi, hv⟩ := check
  have he : lo + (hi - lo) = hi := by omega
  have h := sumBlock_eq lo (hi - lo) (by omega)
  rw [he, prev, hv] at h
  exact h

private theorem prefix_eq_sum (bound : ℕ) :
    primePrefixSum (Nat.primeCounting' bound) = primeSum bound := by
  induction bound with
  | zero => simp [primePrefixSum, primeSum, Nat.primeCounting', Nat.count_zero]
  | succ m ih =>
    have hcount : Nat.primeCounting' (m + 1) =
        Nat.primeCounting' m + (if m.Prime then 1 else 0) := Nat.count_succ Nat.Prime m
    rw [hcount, primeSum, Finset.sum_range_succ]
    change _ = primeSum m + (if m.Prime then m else 0)
    by_cases hp : m.Prime
    · simp only [hp, if_true]
      unfold primePrefixSum at ih ⊢
      rw [Finset.sum_range_succ, ih]
      have hnth : Nat.nth Nat.Prime (Nat.primeCounting' m) = m := Nat.nth_count hp
      simpa [prime] using congrArg (primeSum m + ·) hnth
    · simp [hp, ih]

private theorem checkedWitness (n k : ℕ) {q c bound ck s : ℕ}
    (hn : Nat.primeCounting' q = c) (hk : Nat.primeCounting' bound = ck)
    (hs : primeSum bound = s)
    (check : 1 ≤ k ∧ q ≤ 145267 ∧ quickPrime q = true ∧ c = n - 1 ∧ ck = k ∧
      q ∣ s ∧ q < s) :
    ∃ k : ℕ, 1 ≤ k ∧ prime n ∣ primePrefixSum k ∧ prime n < primePrefixSum k := by
  obtain ⟨hkpos, hq, hp, hc, hck, hd, hlt⟩ := check
  rw [quickPrime_eq _ hq] at hp
  have hnth : Nat.nth Nat.Prime (Nat.primeCounting' q) = q :=
    Nat.nth_count (of_decide_eq_true hp : q.Prime)
  rw [hn, hc] at hnth
  have hp' : prime n = q := hnth
  have hs' := prefix_eq_sum bound
  rw [hk, hck, hs] at hs'
  exact ⟨k, hkpos, by simpa only [hp', hs'] using hd, by simpa only [hp', hs'] using hlt⟩

private theorem c0 : Nat.primeCounting' 0 = 0 := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2 : Nat.primeCounting' 2 = 0 :=
  step c0 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3 : Nat.primeCounting' 3 = 1 :=
  step c2 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c5 : Nat.primeCounting' 5 = 2 :=
  step c3 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c6 : Nat.primeCounting' 6 = 3 :=
  step c5 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c7 : Nat.primeCounting' 7 = 3 :=
  step c6 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c11 : Nat.primeCounting' 11 = 4 :=
  step c7 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c12 : Nat.primeCounting' 12 = 5 :=
  step c11 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c13 : Nat.primeCounting' 13 = 5 :=
  step c12 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c17 : Nat.primeCounting' 17 = 6 :=
  step c13 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c18 : Nat.primeCounting' 18 = 7 :=
  step c17 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c19 : Nat.primeCounting' 19 = 7 :=
  step c18 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c20 : Nat.primeCounting' 20 = 8 :=
  step c19 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c23 : Nat.primeCounting' 23 = 8 :=
  step c20 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c29 : Nat.primeCounting' 29 = 9 :=
  step c23 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c30 : Nat.primeCounting' 30 = 10 :=
  step c29 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c31 : Nat.primeCounting' 31 = 10 :=
  step c30 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c37 : Nat.primeCounting' 37 = 11 :=
  step c31 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c41 : Nat.primeCounting' 41 = 12 :=
  step c37 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c42 : Nat.primeCounting' 42 = 13 :=
  step c41 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c43 : Nat.primeCounting' 43 = 13 :=
  step c42 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c47 : Nat.primeCounting' 47 = 14 :=
  step c43 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c48 : Nat.primeCounting' 48 = 15 :=
  step c47 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c53 : Nat.primeCounting' 53 = 15 :=
  step c48 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c54 : Nat.primeCounting' 54 = 16 :=
  step c53 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c59 : Nat.primeCounting' 59 = 16 :=
  step c54 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c61 : Nat.primeCounting' 61 = 17 :=
  step c59 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c62 : Nat.primeCounting' 62 = 18 :=
  step c61 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c67 : Nat.primeCounting' 67 = 18 :=
  step c62 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c68 : Nat.primeCounting' 68 = 19 :=
  step c67 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c71 : Nat.primeCounting' 71 = 19 :=
  step c68 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c73 : Nat.primeCounting' 73 = 20 :=
  step c71 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c74 : Nat.primeCounting' 74 = 21 :=
  step c73 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c79 : Nat.primeCounting' 79 = 21 :=
  step c74 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c80 : Nat.primeCounting' 80 = 22 :=
  step c79 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c83 : Nat.primeCounting' 83 = 22 :=
  step c80 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c84 : Nat.primeCounting' 84 = 23 :=
  step c83 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c89 : Nat.primeCounting' 89 = 23 :=
  step c84 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c90 : Nat.primeCounting' 90 = 24 :=
  step c89 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c97 : Nat.primeCounting' 97 = 24 :=
  step c90 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c98 : Nat.primeCounting' 98 = 25 :=
  step c97 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c101 : Nat.primeCounting' 101 = 25 :=
  step c98 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c103 : Nat.primeCounting' 103 = 26 :=
  step c101 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c104 : Nat.primeCounting' 104 = 27 :=
  step c103 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c107 : Nat.primeCounting' 107 = 27 :=
  step c104 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c108 : Nat.primeCounting' 108 = 28 :=
  step c107 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c109 : Nat.primeCounting' 109 = 28 :=
  step c108 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c110 : Nat.primeCounting' 110 = 29 :=
  step c109 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c113 : Nat.primeCounting' 113 = 29 :=
  step c110 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c114 : Nat.primeCounting' 114 = 30 :=
  step c113 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c127 : Nat.primeCounting' 127 = 30 :=
  step c114 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c131 : Nat.primeCounting' 131 = 31 :=
  step c127 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c132 : Nat.primeCounting' 132 = 32 :=
  step c131 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c137 : Nat.primeCounting' 137 = 32 :=
  step c132 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c139 : Nat.primeCounting' 139 = 33 :=
  step c137 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c140 : Nat.primeCounting' 140 = 34 :=
  step c139 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c149 : Nat.primeCounting' 149 = 34 :=
  step c140 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c150 : Nat.primeCounting' 150 = 35 :=
  step c149 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c151 : Nat.primeCounting' 151 = 35 :=
  step c150 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c152 : Nat.primeCounting' 152 = 36 :=
  step c151 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c157 : Nat.primeCounting' 157 = 36 :=
  step c152 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c163 : Nat.primeCounting' 163 = 37 :=
  step c157 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c164 : Nat.primeCounting' 164 = 38 :=
  step c163 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c167 : Nat.primeCounting' 167 = 38 :=
  step c164 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c168 : Nat.primeCounting' 168 = 39 :=
  step c167 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c173 : Nat.primeCounting' 173 = 39 :=
  step c168 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c179 : Nat.primeCounting' 179 = 40 :=
  step c173 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c181 : Nat.primeCounting' 181 = 41 :=
  step c179 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c182 : Nat.primeCounting' 182 = 42 :=
  step c181 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c191 : Nat.primeCounting' 191 = 42 :=
  step c182 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c193 : Nat.primeCounting' 193 = 43 :=
  step c191 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c194 : Nat.primeCounting' 194 = 44 :=
  step c193 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c197 : Nat.primeCounting' 197 = 44 :=
  step c194 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c199 : Nat.primeCounting' 199 = 45 :=
  step c197 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c200 : Nat.primeCounting' 200 = 46 :=
  step c199 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c211 : Nat.primeCounting' 211 = 46 :=
  step c200 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c212 : Nat.primeCounting' 212 = 47 :=
  step c211 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c223 : Nat.primeCounting' 223 = 47 :=
  step c212 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c227 : Nat.primeCounting' 227 = 48 :=
  step c223 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c228 : Nat.primeCounting' 228 = 49 :=
  step c227 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c229 : Nat.primeCounting' 229 = 49 :=
  step c228 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c233 : Nat.primeCounting' 233 = 50 :=
  step c229 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c239 : Nat.primeCounting' 239 = 51 :=
  step c233 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c241 : Nat.primeCounting' 241 = 52 :=
  step c239 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c250 : Nat.primeCounting' 250 = 53 :=
  step c241 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c251 : Nat.primeCounting' 251 = 53 :=
  step c250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c252 : Nat.primeCounting' 252 = 54 :=
  step c251 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c257 : Nat.primeCounting' 257 = 54 :=
  step c252 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c258 : Nat.primeCounting' 258 = 55 :=
  step c257 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c263 : Nat.primeCounting' 263 = 55 :=
  step c258 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c269 : Nat.primeCounting' 269 = 56 :=
  step c263 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c270 : Nat.primeCounting' 270 = 57 :=
  step c269 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c271 : Nat.primeCounting' 271 = 57 :=
  step c270 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c272 : Nat.primeCounting' 272 = 58 :=
  step c271 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c277 : Nat.primeCounting' 277 = 58 :=
  step c272 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c281 : Nat.primeCounting' 281 = 59 :=
  step c277 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c283 : Nat.primeCounting' 283 = 60 :=
  step c281 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c284 : Nat.primeCounting' 284 = 61 :=
  step c283 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c293 : Nat.primeCounting' 293 = 61 :=
  step c284 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c294 : Nat.primeCounting' 294 = 62 :=
  step c293 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c307 : Nat.primeCounting' 307 = 62 :=
  step c294 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c308 : Nat.primeCounting' 308 = 63 :=
  step c307 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c311 : Nat.primeCounting' 311 = 63 :=
  step c308 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c313 : Nat.primeCounting' 313 = 64 :=
  step c311 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c317 : Nat.primeCounting' 317 = 65 :=
  step c313 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c331 : Nat.primeCounting' 331 = 66 :=
  step c317 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c332 : Nat.primeCounting' 332 = 67 :=
  step c331 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c337 : Nat.primeCounting' 337 = 67 :=
  step c332 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c347 : Nat.primeCounting' 347 = 68 :=
  step c337 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c348 : Nat.primeCounting' 348 = 69 :=
  step c347 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c349 : Nat.primeCounting' 349 = 69 :=
  step c348 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c350 : Nat.primeCounting' 350 = 70 :=
  step c349 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c353 : Nat.primeCounting' 353 = 70 :=
  step c350 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c354 : Nat.primeCounting' 354 = 71 :=
  step c353 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c359 : Nat.primeCounting' 359 = 71 :=
  step c354 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c360 : Nat.primeCounting' 360 = 72 :=
  step c359 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c367 : Nat.primeCounting' 367 = 72 :=
  step c360 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c373 : Nat.primeCounting' 373 = 73 :=
  step c367 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c379 : Nat.primeCounting' 379 = 74 :=
  step c373 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c383 : Nat.primeCounting' 383 = 75 :=
  step c379 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c384 : Nat.primeCounting' 384 = 76 :=
  step c383 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c389 : Nat.primeCounting' 389 = 76 :=
  step c384 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c397 : Nat.primeCounting' 397 = 77 :=
  step c389 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c398 : Nat.primeCounting' 398 = 78 :=
  step c397 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c401 : Nat.primeCounting' 401 = 78 :=
  step c398 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c409 : Nat.primeCounting' 409 = 79 :=
  step c401 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c419 : Nat.primeCounting' 419 = 80 :=
  step c409 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c421 : Nat.primeCounting' 421 = 81 :=
  step c419 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c431 : Nat.primeCounting' 431 = 82 :=
  step c421 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c432 : Nat.primeCounting' 432 = 83 :=
  step c431 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c433 : Nat.primeCounting' 433 = 83 :=
  step c432 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c439 : Nat.primeCounting' 439 = 84 :=
  step c433 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c440 : Nat.primeCounting' 440 = 85 :=
  step c439 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c443 : Nat.primeCounting' 443 = 85 :=
  step c440 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c444 : Nat.primeCounting' 444 = 86 :=
  step c443 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c449 : Nat.primeCounting' 449 = 86 :=
  step c444 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c457 : Nat.primeCounting' 457 = 87 :=
  step c449 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c461 : Nat.primeCounting' 461 = 88 :=
  step c457 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c462 : Nat.primeCounting' 462 = 89 :=
  step c461 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c463 : Nat.primeCounting' 463 = 89 :=
  step c462 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c464 : Nat.primeCounting' 464 = 90 :=
  step c463 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c467 : Nat.primeCounting' 467 = 90 :=
  step c464 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c479 : Nat.primeCounting' 479 = 91 :=
  step c467 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c487 : Nat.primeCounting' 487 = 92 :=
  step c479 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c491 : Nat.primeCounting' 491 = 93 :=
  step c487 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c492 : Nat.primeCounting' 492 = 94 :=
  step c491 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c499 : Nat.primeCounting' 499 = 94 :=
  step c492 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c500 : Nat.primeCounting' 500 = 95 :=
  step c499 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c503 : Nat.primeCounting' 503 = 95 :=
  step c500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c509 : Nat.primeCounting' 509 = 96 :=
  step c503 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c510 : Nat.primeCounting' 510 = 97 :=
  step c509 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c521 : Nat.primeCounting' 521 = 97 :=
  step c510 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c523 : Nat.primeCounting' 523 = 98 :=
  step c521 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c524 : Nat.primeCounting' 524 = 99 :=
  step c523 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c541 : Nat.primeCounting' 541 = 99 :=
  step c524 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c547 : Nat.primeCounting' 547 = 100 :=
  step c541 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c557 : Nat.primeCounting' 557 = 101 :=
  step c547 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c563 : Nat.primeCounting' 563 = 102 :=
  step c557 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c569 : Nat.primeCounting' 569 = 103 :=
  step c563 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c571 : Nat.primeCounting' 571 = 104 :=
  step c569 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c572 : Nat.primeCounting' 572 = 105 :=
  step c571 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c577 : Nat.primeCounting' 577 = 105 :=
  step c572 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c587 : Nat.primeCounting' 587 = 106 :=
  step c577 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c588 : Nat.primeCounting' 588 = 107 :=
  step c587 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c593 : Nat.primeCounting' 593 = 107 :=
  step c588 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c599 : Nat.primeCounting' 599 = 108 :=
  step c593 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c600 : Nat.primeCounting' 600 = 109 :=
  step c599 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c601 : Nat.primeCounting' 601 = 109 :=
  step c600 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c607 : Nat.primeCounting' 607 = 110 :=
  step c601 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c613 : Nat.primeCounting' 613 = 111 :=
  step c607 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c617 : Nat.primeCounting' 617 = 112 :=
  step c613 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c619 : Nat.primeCounting' 619 = 113 :=
  step c617 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c631 : Nat.primeCounting' 631 = 114 :=
  step c619 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c641 : Nat.primeCounting' 641 = 115 :=
  step c631 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c642 : Nat.primeCounting' 642 = 116 :=
  step c641 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c643 : Nat.primeCounting' 643 = 116 :=
  step c642 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c644 : Nat.primeCounting' 644 = 117 :=
  step c643 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c647 : Nat.primeCounting' 647 = 117 :=
  step c644 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c653 : Nat.primeCounting' 653 = 118 :=
  step c647 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c659 : Nat.primeCounting' 659 = 119 :=
  step c653 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c660 : Nat.primeCounting' 660 = 120 :=
  step c659 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c661 : Nat.primeCounting' 661 = 120 :=
  step c660 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c673 : Nat.primeCounting' 673 = 121 :=
  step c661 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c677 : Nat.primeCounting' 677 = 122 :=
  step c673 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c683 : Nat.primeCounting' 683 = 123 :=
  step c677 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c691 : Nat.primeCounting' 691 = 124 :=
  step c683 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c692 : Nat.primeCounting' 692 = 125 :=
  step c691 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c701 : Nat.primeCounting' 701 = 125 :=
  step c692 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c702 : Nat.primeCounting' 702 = 126 :=
  step c701 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c709 : Nat.primeCounting' 709 = 126 :=
  step c702 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c719 : Nat.primeCounting' 719 = 127 :=
  step c709 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c727 : Nat.primeCounting' 727 = 128 :=
  step c719 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c728 : Nat.primeCounting' 728 = 129 :=
  step c727 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c733 : Nat.primeCounting' 733 = 129 :=
  step c728 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c739 : Nat.primeCounting' 739 = 130 :=
  step c733 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c743 : Nat.primeCounting' 743 = 131 :=
  step c739 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c750 : Nat.primeCounting' 750 = 132 :=
  step c743 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c751 : Nat.primeCounting' 751 = 132 :=
  step c750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c757 : Nat.primeCounting' 757 = 133 :=
  step c751 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c758 : Nat.primeCounting' 758 = 134 :=
  step c757 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c761 : Nat.primeCounting' 761 = 134 :=
  step c758 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c769 : Nat.primeCounting' 769 = 135 :=
  step c761 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c773 : Nat.primeCounting' 773 = 136 :=
  step c769 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c787 : Nat.primeCounting' 787 = 137 :=
  step c773 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c797 : Nat.primeCounting' 797 = 138 :=
  step c787 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c798 : Nat.primeCounting' 798 = 139 :=
  step c797 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c809 : Nat.primeCounting' 809 = 139 :=
  step c798 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c810 : Nat.primeCounting' 810 = 140 :=
  step c809 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c811 : Nat.primeCounting' 811 = 140 :=
  step c810 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c821 : Nat.primeCounting' 821 = 141 :=
  step c811 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c822 : Nat.primeCounting' 822 = 142 :=
  step c821 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c823 : Nat.primeCounting' 823 = 142 :=
  step c822 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c824 : Nat.primeCounting' 824 = 143 :=
  step c823 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c827 : Nat.primeCounting' 827 = 143 :=
  step c824 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c828 : Nat.primeCounting' 828 = 144 :=
  step c827 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c829 : Nat.primeCounting' 829 = 144 :=
  step c828 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c830 : Nat.primeCounting' 830 = 145 :=
  step c829 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c839 : Nat.primeCounting' 839 = 145 :=
  step c830 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c853 : Nat.primeCounting' 853 = 146 :=
  step c839 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c857 : Nat.primeCounting' 857 = 147 :=
  step c853 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c859 : Nat.primeCounting' 859 = 148 :=
  step c857 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c863 : Nat.primeCounting' 863 = 149 :=
  step c859 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c877 : Nat.primeCounting' 877 = 150 :=
  step c863 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c878 : Nat.primeCounting' 878 = 151 :=
  step c877 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c881 : Nat.primeCounting' 881 = 151 :=
  step c878 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c883 : Nat.primeCounting' 883 = 152 :=
  step c881 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c887 : Nat.primeCounting' 887 = 153 :=
  step c883 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c907 : Nat.primeCounting' 907 = 154 :=
  step c887 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c911 : Nat.primeCounting' 911 = 155 :=
  step c907 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c919 : Nat.primeCounting' 919 = 156 :=
  step c911 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c929 : Nat.primeCounting' 929 = 157 :=
  step c919 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c937 : Nat.primeCounting' 937 = 158 :=
  step c929 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c941 : Nat.primeCounting' 941 = 159 :=
  step c937 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c942 : Nat.primeCounting' 942 = 160 :=
  step c941 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c947 : Nat.primeCounting' 947 = 160 :=
  step c942 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c948 : Nat.primeCounting' 948 = 161 :=
  step c947 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c953 : Nat.primeCounting' 953 = 161 :=
  step c948 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c967 : Nat.primeCounting' 967 = 162 :=
  step c953 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c971 : Nat.primeCounting' 971 = 163 :=
  step c967 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c972 : Nat.primeCounting' 972 = 164 :=
  step c971 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c977 : Nat.primeCounting' 977 = 164 :=
  step c972 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c983 : Nat.primeCounting' 983 = 165 :=
  step c977 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c984 : Nat.primeCounting' 984 = 166 :=
  step c983 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c991 : Nat.primeCounting' 991 = 166 :=
  step c984 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c992 : Nat.primeCounting' 992 = 167 :=
  step c991 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c997 : Nat.primeCounting' 997 = 167 :=
  step c992 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c998 : Nat.primeCounting' 998 = 168 :=
  step c997 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1000 : Nat.primeCounting' 1000 = 168 :=
  step c998 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1009 : Nat.primeCounting' 1009 = 168 :=
  step c1000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1010 : Nat.primeCounting' 1010 = 169 :=
  step c1009 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1013 : Nat.primeCounting' 1013 = 169 :=
  step c1010 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1019 : Nat.primeCounting' 1019 = 170 :=
  step c1013 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1020 : Nat.primeCounting' 1020 = 171 :=
  step c1019 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1021 : Nat.primeCounting' 1021 = 171 :=
  step c1020 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1031 : Nat.primeCounting' 1031 = 172 :=
  step c1021 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1032 : Nat.primeCounting' 1032 = 173 :=
  step c1031 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1033 : Nat.primeCounting' 1033 = 173 :=
  step c1032 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1034 : Nat.primeCounting' 1034 = 174 :=
  step c1033 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1039 : Nat.primeCounting' 1039 = 174 :=
  step c1034 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1040 : Nat.primeCounting' 1040 = 175 :=
  step c1039 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1049 : Nat.primeCounting' 1049 = 175 :=
  step c1040 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1051 : Nat.primeCounting' 1051 = 176 :=
  step c1049 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1052 : Nat.primeCounting' 1052 = 177 :=
  step c1051 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1061 : Nat.primeCounting' 1061 = 177 :=
  step c1052 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1063 : Nat.primeCounting' 1063 = 178 :=
  step c1061 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1069 : Nat.primeCounting' 1069 = 179 :=
  step c1063 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1070 : Nat.primeCounting' 1070 = 180 :=
  step c1069 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1087 : Nat.primeCounting' 1087 = 180 :=
  step c1070 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1088 : Nat.primeCounting' 1088 = 181 :=
  step c1087 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1091 : Nat.primeCounting' 1091 = 181 :=
  step c1088 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1093 : Nat.primeCounting' 1093 = 182 :=
  step c1091 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1097 : Nat.primeCounting' 1097 = 183 :=
  step c1093 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1098 : Nat.primeCounting' 1098 = 184 :=
  step c1097 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1103 : Nat.primeCounting' 1103 = 184 :=
  step c1098 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1109 : Nat.primeCounting' 1109 = 185 :=
  step c1103 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1110 : Nat.primeCounting' 1110 = 186 :=
  step c1109 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1117 : Nat.primeCounting' 1117 = 186 :=
  step c1110 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1118 : Nat.primeCounting' 1118 = 187 :=
  step c1117 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1123 : Nat.primeCounting' 1123 = 187 :=
  step c1118 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1129 : Nat.primeCounting' 1129 = 188 :=
  step c1123 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1130 : Nat.primeCounting' 1130 = 189 :=
  step c1129 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1151 : Nat.primeCounting' 1151 = 189 :=
  step c1130 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1153 : Nat.primeCounting' 1153 = 190 :=
  step c1151 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1163 : Nat.primeCounting' 1163 = 191 :=
  step c1153 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1171 : Nat.primeCounting' 1171 = 192 :=
  step c1163 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1181 : Nat.primeCounting' 1181 = 193 :=
  step c1171 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1182 : Nat.primeCounting' 1182 = 194 :=
  step c1181 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1187 : Nat.primeCounting' 1187 = 194 :=
  step c1182 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1188 : Nat.primeCounting' 1188 = 195 :=
  step c1187 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1193 : Nat.primeCounting' 1193 = 195 :=
  step c1188 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1194 : Nat.primeCounting' 1194 = 196 :=
  step c1193 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1201 : Nat.primeCounting' 1201 = 196 :=
  step c1194 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1213 : Nat.primeCounting' 1213 = 197 :=
  step c1201 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1217 : Nat.primeCounting' 1217 = 198 :=
  step c1213 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1218 : Nat.primeCounting' 1218 = 199 :=
  step c1217 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1223 : Nat.primeCounting' 1223 = 199 :=
  step c1218 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1224 : Nat.primeCounting' 1224 = 200 :=
  step c1223 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1229 : Nat.primeCounting' 1229 = 200 :=
  step c1224 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1230 : Nat.primeCounting' 1230 = 201 :=
  step c1229 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1231 : Nat.primeCounting' 1231 = 201 :=
  step c1230 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1232 : Nat.primeCounting' 1232 = 202 :=
  step c1231 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1237 : Nat.primeCounting' 1237 = 202 :=
  step c1232 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1238 : Nat.primeCounting' 1238 = 203 :=
  step c1237 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1249 : Nat.primeCounting' 1249 = 203 :=
  step c1238 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1250 : Nat.primeCounting' 1250 = 204 :=
  step c1249 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1259 : Nat.primeCounting' 1259 = 204 :=
  step c1250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1260 : Nat.primeCounting' 1260 = 205 :=
  step c1259 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1277 : Nat.primeCounting' 1277 = 205 :=
  step c1260 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1279 : Nat.primeCounting' 1279 = 206 :=
  step c1277 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1280 : Nat.primeCounting' 1280 = 207 :=
  step c1279 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1283 : Nat.primeCounting' 1283 = 207 :=
  step c1280 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1289 : Nat.primeCounting' 1289 = 208 :=
  step c1283 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1290 : Nat.primeCounting' 1290 = 209 :=
  step c1289 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1291 : Nat.primeCounting' 1291 = 209 :=
  step c1290 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1292 : Nat.primeCounting' 1292 = 210 :=
  step c1291 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1297 : Nat.primeCounting' 1297 = 210 :=
  step c1292 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1301 : Nat.primeCounting' 1301 = 211 :=
  step c1297 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1302 : Nat.primeCounting' 1302 = 212 :=
  step c1301 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1303 : Nat.primeCounting' 1303 = 212 :=
  step c1302 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1304 : Nat.primeCounting' 1304 = 213 :=
  step c1303 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1307 : Nat.primeCounting' 1307 = 213 :=
  step c1304 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1319 : Nat.primeCounting' 1319 = 214 :=
  step c1307 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1321 : Nat.primeCounting' 1321 = 215 :=
  step c1319 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1327 : Nat.primeCounting' 1327 = 216 :=
  step c1321 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1361 : Nat.primeCounting' 1361 = 217 :=
  step c1327 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1362 : Nat.primeCounting' 1362 = 218 :=
  step c1361 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1367 : Nat.primeCounting' 1367 = 218 :=
  step c1362 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1373 : Nat.primeCounting' 1373 = 219 :=
  step c1367 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1381 : Nat.primeCounting' 1381 = 220 :=
  step c1373 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1382 : Nat.primeCounting' 1382 = 221 :=
  step c1381 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1399 : Nat.primeCounting' 1399 = 221 :=
  step c1382 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1409 : Nat.primeCounting' 1409 = 222 :=
  step c1399 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1423 : Nat.primeCounting' 1423 = 223 :=
  step c1409 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1427 : Nat.primeCounting' 1427 = 224 :=
  step c1423 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1429 : Nat.primeCounting' 1429 = 225 :=
  step c1427 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1433 : Nat.primeCounting' 1433 = 226 :=
  step c1429 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1439 : Nat.primeCounting' 1439 = 227 :=
  step c1433 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1447 : Nat.primeCounting' 1447 = 228 :=
  step c1439 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1448 : Nat.primeCounting' 1448 = 229 :=
  step c1447 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1451 : Nat.primeCounting' 1451 = 229 :=
  step c1448 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1453 : Nat.primeCounting' 1453 = 230 :=
  step c1451 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1454 : Nat.primeCounting' 1454 = 231 :=
  step c1453 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1459 : Nat.primeCounting' 1459 = 231 :=
  step c1454 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1471 : Nat.primeCounting' 1471 = 232 :=
  step c1459 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1481 : Nat.primeCounting' 1481 = 233 :=
  step c1471 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1482 : Nat.primeCounting' 1482 = 234 :=
  step c1481 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1483 : Nat.primeCounting' 1483 = 234 :=
  step c1482 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1487 : Nat.primeCounting' 1487 = 235 :=
  step c1483 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1489 : Nat.primeCounting' 1489 = 236 :=
  step c1487 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1490 : Nat.primeCounting' 1490 = 237 :=
  step c1489 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1493 : Nat.primeCounting' 1493 = 237 :=
  step c1490 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1499 : Nat.primeCounting' 1499 = 238 :=
  step c1493 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1500 : Nat.primeCounting' 1500 = 239 :=
  step c1499 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1511 : Nat.primeCounting' 1511 = 239 :=
  step c1500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1512 : Nat.primeCounting' 1512 = 240 :=
  step c1511 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1523 : Nat.primeCounting' 1523 = 240 :=
  step c1512 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1531 : Nat.primeCounting' 1531 = 241 :=
  step c1523 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1543 : Nat.primeCounting' 1543 = 242 :=
  step c1531 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1549 : Nat.primeCounting' 1549 = 243 :=
  step c1543 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1553 : Nat.primeCounting' 1553 = 244 :=
  step c1549 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1559 : Nat.primeCounting' 1559 = 245 :=
  step c1553 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1567 : Nat.primeCounting' 1567 = 246 :=
  step c1559 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1571 : Nat.primeCounting' 1571 = 247 :=
  step c1567 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1579 : Nat.primeCounting' 1579 = 248 :=
  step c1571 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1583 : Nat.primeCounting' 1583 = 249 :=
  step c1579 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1597 : Nat.primeCounting' 1597 = 250 :=
  step c1583 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1598 : Nat.primeCounting' 1598 = 251 :=
  step c1597 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1601 : Nat.primeCounting' 1601 = 251 :=
  step c1598 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1602 : Nat.primeCounting' 1602 = 252 :=
  step c1601 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1607 : Nat.primeCounting' 1607 = 252 :=
  step c1602 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1609 : Nat.primeCounting' 1609 = 253 :=
  step c1607 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1613 : Nat.primeCounting' 1613 = 254 :=
  step c1609 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1619 : Nat.primeCounting' 1619 = 255 :=
  step c1613 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1621 : Nat.primeCounting' 1621 = 256 :=
  step c1619 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1627 : Nat.primeCounting' 1627 = 257 :=
  step c1621 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1628 : Nat.primeCounting' 1628 = 258 :=
  step c1627 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1637 : Nat.primeCounting' 1637 = 258 :=
  step c1628 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1638 : Nat.primeCounting' 1638 = 259 :=
  step c1637 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1657 : Nat.primeCounting' 1657 = 259 :=
  step c1638 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1658 : Nat.primeCounting' 1658 = 260 :=
  step c1657 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1663 : Nat.primeCounting' 1663 = 260 :=
  step c1658 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1667 : Nat.primeCounting' 1667 = 261 :=
  step c1663 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1668 : Nat.primeCounting' 1668 = 262 :=
  step c1667 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1669 : Nat.primeCounting' 1669 = 262 :=
  step c1668 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1693 : Nat.primeCounting' 1693 = 263 :=
  step c1669 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1694 : Nat.primeCounting' 1694 = 264 :=
  step c1693 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1697 : Nat.primeCounting' 1697 = 264 :=
  step c1694 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1699 : Nat.primeCounting' 1699 = 265 :=
  step c1697 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1700 : Nat.primeCounting' 1700 = 266 :=
  step c1699 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1709 : Nat.primeCounting' 1709 = 266 :=
  step c1700 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1710 : Nat.primeCounting' 1710 = 267 :=
  step c1709 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1721 : Nat.primeCounting' 1721 = 267 :=
  step c1710 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1722 : Nat.primeCounting' 1722 = 268 :=
  step c1721 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1723 : Nat.primeCounting' 1723 = 268 :=
  step c1722 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1733 : Nat.primeCounting' 1733 = 269 :=
  step c1723 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1741 : Nat.primeCounting' 1741 = 270 :=
  step c1733 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1742 : Nat.primeCounting' 1742 = 271 :=
  step c1741 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1747 : Nat.primeCounting' 1747 = 271 :=
  step c1742 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1748 : Nat.primeCounting' 1748 = 272 :=
  step c1747 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1750 : Nat.primeCounting' 1750 = 272 :=
  step c1748 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1753 : Nat.primeCounting' 1753 = 272 :=
  step c1750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1754 : Nat.primeCounting' 1754 = 273 :=
  step c1753 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1759 : Nat.primeCounting' 1759 = 273 :=
  step c1754 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1777 : Nat.primeCounting' 1777 = 274 :=
  step c1759 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1783 : Nat.primeCounting' 1783 = 275 :=
  step c1777 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1787 : Nat.primeCounting' 1787 = 276 :=
  step c1783 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1789 : Nat.primeCounting' 1789 = 277 :=
  step c1787 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1790 : Nat.primeCounting' 1790 = 278 :=
  step c1789 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1801 : Nat.primeCounting' 1801 = 278 :=
  step c1790 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1811 : Nat.primeCounting' 1811 = 279 :=
  step c1801 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1812 : Nat.primeCounting' 1812 = 280 :=
  step c1811 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1823 : Nat.primeCounting' 1823 = 280 :=
  step c1812 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1831 : Nat.primeCounting' 1831 = 281 :=
  step c1823 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1847 : Nat.primeCounting' 1847 = 282 :=
  step c1831 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1861 : Nat.primeCounting' 1861 = 283 :=
  step c1847 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1867 : Nat.primeCounting' 1867 = 284 :=
  step c1861 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1871 : Nat.primeCounting' 1871 = 285 :=
  step c1867 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1873 : Nat.primeCounting' 1873 = 286 :=
  step c1871 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1874 : Nat.primeCounting' 1874 = 287 :=
  step c1873 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1877 : Nat.primeCounting' 1877 = 287 :=
  step c1874 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1879 : Nat.primeCounting' 1879 = 288 :=
  step c1877 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1880 : Nat.primeCounting' 1880 = 289 :=
  step c1879 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1889 : Nat.primeCounting' 1889 = 289 :=
  step c1880 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1890 : Nat.primeCounting' 1890 = 290 :=
  step c1889 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1901 : Nat.primeCounting' 1901 = 290 :=
  step c1890 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1907 : Nat.primeCounting' 1907 = 291 :=
  step c1901 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1908 : Nat.primeCounting' 1908 = 292 :=
  step c1907 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1913 : Nat.primeCounting' 1913 = 292 :=
  step c1908 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1914 : Nat.primeCounting' 1914 = 293 :=
  step c1913 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1931 : Nat.primeCounting' 1931 = 293 :=
  step c1914 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1933 : Nat.primeCounting' 1933 = 294 :=
  step c1931 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1934 : Nat.primeCounting' 1934 = 295 :=
  step c1933 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1949 : Nat.primeCounting' 1949 = 295 :=
  step c1934 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1951 : Nat.primeCounting' 1951 = 296 :=
  step c1949 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1973 : Nat.primeCounting' 1973 = 297 :=
  step c1951 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1979 : Nat.primeCounting' 1979 = 298 :=
  step c1973 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1987 : Nat.primeCounting' 1987 = 299 :=
  step c1979 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1993 : Nat.primeCounting' 1993 = 300 :=
  step c1987 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1994 : Nat.primeCounting' 1994 = 301 :=
  step c1993 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1997 : Nat.primeCounting' 1997 = 301 :=
  step c1994 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1999 : Nat.primeCounting' 1999 = 302 :=
  step c1997 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2000 : Nat.primeCounting' 2000 = 303 :=
  step c1999 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2003 : Nat.primeCounting' 2003 = 303 :=
  step c2000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2011 : Nat.primeCounting' 2011 = 304 :=
  step c2003 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2017 : Nat.primeCounting' 2017 = 305 :=
  step c2011 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2027 : Nat.primeCounting' 2027 = 306 :=
  step c2017 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2028 : Nat.primeCounting' 2028 = 307 :=
  step c2027 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2029 : Nat.primeCounting' 2029 = 307 :=
  step c2028 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2039 : Nat.primeCounting' 2039 = 308 :=
  step c2029 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2053 : Nat.primeCounting' 2053 = 309 :=
  step c2039 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2054 : Nat.primeCounting' 2054 = 310 :=
  step c2053 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2063 : Nat.primeCounting' 2063 = 310 :=
  step c2054 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2069 : Nat.primeCounting' 2069 = 311 :=
  step c2063 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2070 : Nat.primeCounting' 2070 = 312 :=
  step c2069 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2081 : Nat.primeCounting' 2081 = 312 :=
  step c2070 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2083 : Nat.primeCounting' 2083 = 313 :=
  step c2081 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2087 : Nat.primeCounting' 2087 = 314 :=
  step c2083 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2089 : Nat.primeCounting' 2089 = 315 :=
  step c2087 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2090 : Nat.primeCounting' 2090 = 316 :=
  step c2089 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2099 : Nat.primeCounting' 2099 = 316 :=
  step c2090 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2111 : Nat.primeCounting' 2111 = 317 :=
  step c2099 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2113 : Nat.primeCounting' 2113 = 318 :=
  step c2111 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2129 : Nat.primeCounting' 2129 = 319 :=
  step c2113 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2130 : Nat.primeCounting' 2130 = 320 :=
  step c2129 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2131 : Nat.primeCounting' 2131 = 320 :=
  step c2130 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2137 : Nat.primeCounting' 2137 = 321 :=
  step c2131 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2138 : Nat.primeCounting' 2138 = 322 :=
  step c2137 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2141 : Nat.primeCounting' 2141 = 322 :=
  step c2138 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2142 : Nat.primeCounting' 2142 = 323 :=
  step c2141 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2143 : Nat.primeCounting' 2143 = 323 :=
  step c2142 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2153 : Nat.primeCounting' 2153 = 324 :=
  step c2143 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2154 : Nat.primeCounting' 2154 = 325 :=
  step c2153 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2161 : Nat.primeCounting' 2161 = 325 :=
  step c2154 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2179 : Nat.primeCounting' 2179 = 326 :=
  step c2161 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2180 : Nat.primeCounting' 2180 = 327 :=
  step c2179 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2203 : Nat.primeCounting' 2203 = 327 :=
  step c2180 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2207 : Nat.primeCounting' 2207 = 328 :=
  step c2203 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2213 : Nat.primeCounting' 2213 = 329 :=
  step c2207 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2221 : Nat.primeCounting' 2221 = 330 :=
  step c2213 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2237 : Nat.primeCounting' 2237 = 331 :=
  step c2221 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2239 : Nat.primeCounting' 2239 = 332 :=
  step c2237 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2243 : Nat.primeCounting' 2243 = 333 :=
  step c2239 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2250 : Nat.primeCounting' 2250 = 334 :=
  step c2243 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2251 : Nat.primeCounting' 2251 = 334 :=
  step c2250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2267 : Nat.primeCounting' 2267 = 335 :=
  step c2251 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2268 : Nat.primeCounting' 2268 = 336 :=
  step c2267 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2269 : Nat.primeCounting' 2269 = 336 :=
  step c2268 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2273 : Nat.primeCounting' 2273 = 337 :=
  step c2269 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2281 : Nat.primeCounting' 2281 = 338 :=
  step c2273 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2287 : Nat.primeCounting' 2287 = 339 :=
  step c2281 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2293 : Nat.primeCounting' 2293 = 340 :=
  step c2287 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2297 : Nat.primeCounting' 2297 = 341 :=
  step c2293 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2309 : Nat.primeCounting' 2309 = 342 :=
  step c2297 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2311 : Nat.primeCounting' 2311 = 343 :=
  step c2309 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2333 : Nat.primeCounting' 2333 = 344 :=
  step c2311 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2339 : Nat.primeCounting' 2339 = 345 :=
  step c2333 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2340 : Nat.primeCounting' 2340 = 346 :=
  step c2339 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2341 : Nat.primeCounting' 2341 = 346 :=
  step c2340 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2347 : Nat.primeCounting' 2347 = 347 :=
  step c2341 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2351 : Nat.primeCounting' 2351 = 348 :=
  step c2347 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2357 : Nat.primeCounting' 2357 = 349 :=
  step c2351 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2371 : Nat.primeCounting' 2371 = 350 :=
  step c2357 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2377 : Nat.primeCounting' 2377 = 351 :=
  step c2371 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2381 : Nat.primeCounting' 2381 = 352 :=
  step c2377 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2383 : Nat.primeCounting' 2383 = 353 :=
  step c2381 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2384 : Nat.primeCounting' 2384 = 354 :=
  step c2383 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2389 : Nat.primeCounting' 2389 = 354 :=
  step c2384 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2393 : Nat.primeCounting' 2393 = 355 :=
  step c2389 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2399 : Nat.primeCounting' 2399 = 356 :=
  step c2393 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2400 : Nat.primeCounting' 2400 = 357 :=
  step c2399 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2411 : Nat.primeCounting' 2411 = 357 :=
  step c2400 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2417 : Nat.primeCounting' 2417 = 358 :=
  step c2411 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2423 : Nat.primeCounting' 2423 = 359 :=
  step c2417 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2437 : Nat.primeCounting' 2437 = 360 :=
  step c2423 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2441 : Nat.primeCounting' 2441 = 361 :=
  step c2437 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2447 : Nat.primeCounting' 2447 = 362 :=
  step c2441 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2459 : Nat.primeCounting' 2459 = 363 :=
  step c2447 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2467 : Nat.primeCounting' 2467 = 364 :=
  step c2459 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2473 : Nat.primeCounting' 2473 = 365 :=
  step c2467 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2477 : Nat.primeCounting' 2477 = 366 :=
  step c2473 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2500 : Nat.primeCounting' 2500 = 367 :=
  step c2477 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2503 : Nat.primeCounting' 2503 = 367 :=
  step c2500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2521 : Nat.primeCounting' 2521 = 368 :=
  step c2503 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2531 : Nat.primeCounting' 2531 = 369 :=
  step c2521 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2539 : Nat.primeCounting' 2539 = 370 :=
  step c2531 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2543 : Nat.primeCounting' 2543 = 371 :=
  step c2539 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2544 : Nat.primeCounting' 2544 = 372 :=
  step c2543 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2549 : Nat.primeCounting' 2549 = 372 :=
  step c2544 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2550 : Nat.primeCounting' 2550 = 373 :=
  step c2549 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2551 : Nat.primeCounting' 2551 = 373 :=
  step c2550 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2557 : Nat.primeCounting' 2557 = 374 :=
  step c2551 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2579 : Nat.primeCounting' 2579 = 375 :=
  step c2557 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2580 : Nat.primeCounting' 2580 = 376 :=
  step c2579 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2591 : Nat.primeCounting' 2591 = 376 :=
  step c2580 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2593 : Nat.primeCounting' 2593 = 377 :=
  step c2591 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2609 : Nat.primeCounting' 2609 = 378 :=
  step c2593 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2617 : Nat.primeCounting' 2617 = 379 :=
  step c2609 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2621 : Nat.primeCounting' 2621 = 380 :=
  step c2617 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2633 : Nat.primeCounting' 2633 = 381 :=
  step c2621 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2647 : Nat.primeCounting' 2647 = 382 :=
  step c2633 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2657 : Nat.primeCounting' 2657 = 383 :=
  step c2647 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2658 : Nat.primeCounting' 2658 = 384 :=
  step c2657 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2659 : Nat.primeCounting' 2659 = 384 :=
  step c2658 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2663 : Nat.primeCounting' 2663 = 385 :=
  step c2659 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2664 : Nat.primeCounting' 2664 = 386 :=
  step c2663 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2671 : Nat.primeCounting' 2671 = 386 :=
  step c2664 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2677 : Nat.primeCounting' 2677 = 387 :=
  step c2671 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2683 : Nat.primeCounting' 2683 = 388 :=
  step c2677 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2684 : Nat.primeCounting' 2684 = 389 :=
  step c2683 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2687 : Nat.primeCounting' 2687 = 389 :=
  step c2684 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2689 : Nat.primeCounting' 2689 = 390 :=
  step c2687 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2693 : Nat.primeCounting' 2693 = 391 :=
  step c2689 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2699 : Nat.primeCounting' 2699 = 392 :=
  step c2693 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2707 : Nat.primeCounting' 2707 = 393 :=
  step c2699 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2711 : Nat.primeCounting' 2711 = 394 :=
  step c2707 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2713 : Nat.primeCounting' 2713 = 395 :=
  step c2711 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2719 : Nat.primeCounting' 2719 = 396 :=
  step c2713 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2729 : Nat.primeCounting' 2729 = 397 :=
  step c2719 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2731 : Nat.primeCounting' 2731 = 398 :=
  step c2729 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2741 : Nat.primeCounting' 2741 = 399 :=
  step c2731 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2749 : Nat.primeCounting' 2749 = 400 :=
  step c2741 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2750 : Nat.primeCounting' 2750 = 401 :=
  step c2749 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2753 : Nat.primeCounting' 2753 = 401 :=
  step c2750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2754 : Nat.primeCounting' 2754 = 402 :=
  step c2753 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2767 : Nat.primeCounting' 2767 = 402 :=
  step c2754 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2768 : Nat.primeCounting' 2768 = 403 :=
  step c2767 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2777 : Nat.primeCounting' 2777 = 403 :=
  step c2768 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2789 : Nat.primeCounting' 2789 = 404 :=
  step c2777 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2791 : Nat.primeCounting' 2791 = 405 :=
  step c2789 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2797 : Nat.primeCounting' 2797 = 406 :=
  step c2791 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2798 : Nat.primeCounting' 2798 = 407 :=
  step c2797 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2801 : Nat.primeCounting' 2801 = 407 :=
  step c2798 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2803 : Nat.primeCounting' 2803 = 408 :=
  step c2801 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2819 : Nat.primeCounting' 2819 = 409 :=
  step c2803 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2820 : Nat.primeCounting' 2820 = 410 :=
  step c2819 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2833 : Nat.primeCounting' 2833 = 410 :=
  step c2820 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2837 : Nat.primeCounting' 2837 = 411 :=
  step c2833 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2843 : Nat.primeCounting' 2843 = 412 :=
  step c2837 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2851 : Nat.primeCounting' 2851 = 413 :=
  step c2843 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2857 : Nat.primeCounting' 2857 = 414 :=
  step c2851 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2861 : Nat.primeCounting' 2861 = 415 :=
  step c2857 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2879 : Nat.primeCounting' 2879 = 416 :=
  step c2861 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2887 : Nat.primeCounting' 2887 = 417 :=
  step c2879 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2897 : Nat.primeCounting' 2897 = 418 :=
  step c2887 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2903 : Nat.primeCounting' 2903 = 419 :=
  step c2897 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2909 : Nat.primeCounting' 2909 = 420 :=
  step c2903 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2917 : Nat.primeCounting' 2917 = 421 :=
  step c2909 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2918 : Nat.primeCounting' 2918 = 422 :=
  step c2917 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2927 : Nat.primeCounting' 2927 = 422 :=
  step c2918 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2939 : Nat.primeCounting' 2939 = 423 :=
  step c2927 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2940 : Nat.primeCounting' 2940 = 424 :=
  step c2939 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2953 : Nat.primeCounting' 2953 = 424 :=
  step c2940 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2957 : Nat.primeCounting' 2957 = 425 :=
  step c2953 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2963 : Nat.primeCounting' 2963 = 426 :=
  step c2957 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2969 : Nat.primeCounting' 2969 = 427 :=
  step c2963 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2971 : Nat.primeCounting' 2971 = 428 :=
  step c2969 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2999 : Nat.primeCounting' 2999 = 429 :=
  step c2971 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3000 : Nat.primeCounting' 3000 = 430 :=
  step c2999 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3001 : Nat.primeCounting' 3001 = 430 :=
  step c3000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3002 : Nat.primeCounting' 3002 = 431 :=
  step c3001 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3011 : Nat.primeCounting' 3011 = 431 :=
  step c3002 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3019 : Nat.primeCounting' 3019 = 432 :=
  step c3011 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3023 : Nat.primeCounting' 3023 = 433 :=
  step c3019 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3037 : Nat.primeCounting' 3037 = 434 :=
  step c3023 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3041 : Nat.primeCounting' 3041 = 435 :=
  step c3037 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3049 : Nat.primeCounting' 3049 = 436 :=
  step c3041 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3061 : Nat.primeCounting' 3061 = 437 :=
  step c3049 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3067 : Nat.primeCounting' 3067 = 438 :=
  step c3061 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3079 : Nat.primeCounting' 3079 = 439 :=
  step c3067 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3083 : Nat.primeCounting' 3083 = 440 :=
  step c3079 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3089 : Nat.primeCounting' 3089 = 441 :=
  step c3083 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3109 : Nat.primeCounting' 3109 = 442 :=
  step c3089 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3119 : Nat.primeCounting' 3119 = 443 :=
  step c3109 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3121 : Nat.primeCounting' 3121 = 444 :=
  step c3119 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3122 : Nat.primeCounting' 3122 = 445 :=
  step c3121 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3137 : Nat.primeCounting' 3137 = 445 :=
  step c3122 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3163 : Nat.primeCounting' 3163 = 446 :=
  step c3137 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3167 : Nat.primeCounting' 3167 = 447 :=
  step c3163 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3168 : Nat.primeCounting' 3168 = 448 :=
  step c3167 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3169 : Nat.primeCounting' 3169 = 448 :=
  step c3168 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3181 : Nat.primeCounting' 3181 = 449 :=
  step c3169 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3187 : Nat.primeCounting' 3187 = 450 :=
  step c3181 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3188 : Nat.primeCounting' 3188 = 451 :=
  step c3187 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3191 : Nat.primeCounting' 3191 = 451 :=
  step c3188 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3203 : Nat.primeCounting' 3203 = 452 :=
  step c3191 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3209 : Nat.primeCounting' 3209 = 453 :=
  step c3203 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3210 : Nat.primeCounting' 3210 = 454 :=
  step c3209 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3217 : Nat.primeCounting' 3217 = 454 :=
  step c3210 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3218 : Nat.primeCounting' 3218 = 455 :=
  step c3217 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3221 : Nat.primeCounting' 3221 = 455 :=
  step c3218 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3229 : Nat.primeCounting' 3229 = 456 :=
  step c3221 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3250 : Nat.primeCounting' 3250 = 457 :=
  step c3229 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3251 : Nat.primeCounting' 3251 = 457 :=
  step c3250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3253 : Nat.primeCounting' 3253 = 458 :=
  step c3251 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3257 : Nat.primeCounting' 3257 = 459 :=
  step c3253 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3259 : Nat.primeCounting' 3259 = 460 :=
  step c3257 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3271 : Nat.primeCounting' 3271 = 461 :=
  step c3259 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3299 : Nat.primeCounting' 3299 = 462 :=
  step c3271 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3300 : Nat.primeCounting' 3300 = 463 :=
  step c3299 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3301 : Nat.primeCounting' 3301 = 463 :=
  step c3300 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3307 : Nat.primeCounting' 3307 = 464 :=
  step c3301 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3313 : Nat.primeCounting' 3313 = 465 :=
  step c3307 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3314 : Nat.primeCounting' 3314 = 466 :=
  step c3313 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3319 : Nat.primeCounting' 3319 = 466 :=
  step c3314 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3323 : Nat.primeCounting' 3323 = 467 :=
  step c3319 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3329 : Nat.primeCounting' 3329 = 468 :=
  step c3323 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3331 : Nat.primeCounting' 3331 = 469 :=
  step c3329 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3343 : Nat.primeCounting' 3343 = 470 :=
  step c3331 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3347 : Nat.primeCounting' 3347 = 471 :=
  step c3343 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3348 : Nat.primeCounting' 3348 = 472 :=
  step c3347 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3359 : Nat.primeCounting' 3359 = 472 :=
  step c3348 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3360 : Nat.primeCounting' 3360 = 473 :=
  step c3359 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3361 : Nat.primeCounting' 3361 = 473 :=
  step c3360 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3362 : Nat.primeCounting' 3362 = 474 :=
  step c3361 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3371 : Nat.primeCounting' 3371 = 474 :=
  step c3362 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3373 : Nat.primeCounting' 3373 = 475 :=
  step c3371 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3389 : Nat.primeCounting' 3389 = 476 :=
  step c3373 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3391 : Nat.primeCounting' 3391 = 477 :=
  step c3389 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3407 : Nat.primeCounting' 3407 = 478 :=
  step c3391 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3413 : Nat.primeCounting' 3413 = 479 :=
  step c3407 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3433 : Nat.primeCounting' 3433 = 480 :=
  step c3413 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3449 : Nat.primeCounting' 3449 = 481 :=
  step c3433 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3450 : Nat.primeCounting' 3450 = 482 :=
  step c3449 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3457 : Nat.primeCounting' 3457 = 482 :=
  step c3450 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3461 : Nat.primeCounting' 3461 = 483 :=
  step c3457 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3463 : Nat.primeCounting' 3463 = 484 :=
  step c3461 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3467 : Nat.primeCounting' 3467 = 485 :=
  step c3463 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3469 : Nat.primeCounting' 3469 = 486 :=
  step c3467 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3491 : Nat.primeCounting' 3491 = 487 :=
  step c3469 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3499 : Nat.primeCounting' 3499 = 488 :=
  step c3491 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3500 : Nat.primeCounting' 3500 = 489 :=
  step c3499 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3511 : Nat.primeCounting' 3511 = 489 :=
  step c3500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3517 : Nat.primeCounting' 3517 = 490 :=
  step c3511 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3527 : Nat.primeCounting' 3527 = 491 :=
  step c3517 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3529 : Nat.primeCounting' 3529 = 492 :=
  step c3527 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3533 : Nat.primeCounting' 3533 = 493 :=
  step c3529 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3539 : Nat.primeCounting' 3539 = 494 :=
  step c3533 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3541 : Nat.primeCounting' 3541 = 495 :=
  step c3539 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3542 : Nat.primeCounting' 3542 = 496 :=
  step c3541 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3547 : Nat.primeCounting' 3547 = 496 :=
  step c3542 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3548 : Nat.primeCounting' 3548 = 497 :=
  step c3547 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3557 : Nat.primeCounting' 3557 = 497 :=
  step c3548 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3559 : Nat.primeCounting' 3559 = 498 :=
  step c3557 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3571 : Nat.primeCounting' 3571 = 499 :=
  step c3559 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3572 : Nat.primeCounting' 3572 = 500 :=
  step c3571 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3582 : Nat.primeCounting' 3582 = 501 :=
  step c3572 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3614 : Nat.primeCounting' 3614 = 505 :=
  step c3582 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3644 : Nat.primeCounting' 3644 = 510 :=
  step c3614 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3660 : Nat.primeCounting' 3660 = 511 :=
  step c3644 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3710 : Nat.primeCounting' 3710 = 518 :=
  step c3660 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3720 : Nat.primeCounting' 3720 = 519 :=
  step c3710 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3734 : Nat.primeCounting' 3734 = 521 :=
  step c3720 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3750 : Nat.primeCounting' 3750 = 522 :=
  step c3734 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3798 : Nat.primeCounting' 3798 = 528 :=
  step c3750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3908 : Nat.primeCounting' 3908 = 540 :=
  step c3798 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3930 : Nat.primeCounting' 3930 = 545 :=
  step c3908 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3990 : Nat.primeCounting' 3990 = 550 :=
  step c3930 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c4000 : Nat.primeCounting' 4000 = 550 :=
  step c3990 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c4020 : Nat.primeCounting' 4020 = 555 :=
  step c4000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c4028 : Nat.primeCounting' 4028 = 557 :=
  step c4020 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c4052 : Nat.primeCounting' 4052 = 559 :=
  step c4028 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c4094 : Nat.primeCounting' 4094 = 564 :=
  step c4052 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c4202 : Nat.primeCounting' 4202 = 575 :=
  step c4094 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c4250 : Nat.primeCounting' 4250 = 582 :=
  step c4202 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c4298 : Nat.primeCounting' 4298 = 590 :=
  step c4250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c4350 : Nat.primeCounting' 4350 = 594 :=
  step c4298 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c4500 : Nat.primeCounting' 4500 = 610 :=
  step c4350 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c4508 : Nat.primeCounting' 4508 = 611 :=
  step c4500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c4520 : Nat.primeCounting' 4520 = 614 :=
  step c4508 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c4664 : Nat.primeCounting' 4664 = 631 :=
  step c4520 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c4722 : Nat.primeCounting' 4722 = 636 :=
  step c4664 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c4750 : Nat.primeCounting' 4750 = 639 :=
  step c4722 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c4814 : Nat.primeCounting' 4814 = 648 :=
  step c4750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c4862 : Nat.primeCounting' 4862 = 651 :=
  step c4814 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c4904 : Nat.primeCounting' 4904 = 655 :=
  step c4862 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c4952 : Nat.primeCounting' 4952 = 662 :=
  step c4904 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c4958 : Nat.primeCounting' 4958 = 663 :=
  step c4952 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c4988 : Nat.primeCounting' 4988 = 667 :=
  step c4958 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c5000 : Nat.primeCounting' 5000 = 669 :=
  step c4988 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c5022 : Nat.primeCounting' 5022 = 673 :=
  step c5000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c5190 : Nat.primeCounting' 5190 = 691 :=
  step c5022 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c5232 : Nat.primeCounting' 5232 = 695 :=
  step c5190 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c5250 : Nat.primeCounting' 5250 = 697 :=
  step c5232 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c5348 : Nat.primeCounting' 5348 = 707 :=
  step c5250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c5408 : Nat.primeCounting' 5408 = 713 :=
  step c5348 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c5438 : Nat.primeCounting' 5438 = 718 :=
  step c5408 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c5500 : Nat.primeCounting' 5500 = 725 :=
  step c5438 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c5652 : Nat.primeCounting' 5652 = 743 :=
  step c5500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c5738 : Nat.primeCounting' 5738 = 754 :=
  step c5652 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c5744 : Nat.primeCounting' 5744 = 756 :=
  step c5738 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c5750 : Nat.primeCounting' 5750 = 757 :=
  step c5744 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c5802 : Nat.primeCounting' 5802 = 761 :=
  step c5750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c5882 : Nat.primeCounting' 5882 = 775 :=
  step c5802 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c5982 : Nat.primeCounting' 5982 = 782 :=
  step c5882 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c6000 : Nat.primeCounting' 6000 = 783 :=
  step c5982 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c6068 : Nat.primeCounting' 6068 = 791 :=
  step c6000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c6092 : Nat.primeCounting' 6092 = 795 :=
  step c6068 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c6144 : Nat.primeCounting' 6144 = 801 :=
  step c6092 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c6198 : Nat.primeCounting' 6198 = 805 :=
  step c6144 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c6218 : Nat.primeCounting' 6218 = 809 :=
  step c6198 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c6250 : Nat.primeCounting' 6250 = 812 :=
  step c6218 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c6258 : Nat.primeCounting' 6258 = 813 :=
  step c6250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c6318 : Nat.primeCounting' 6318 = 822 :=
  step c6258 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c6380 : Nat.primeCounting' 6380 = 832 :=
  step c6318 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c6500 : Nat.primeCounting' 6500 = 842 :=
  step c6380 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c6522 : Nat.primeCounting' 6522 = 843 :=
  step c6500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c6552 : Nat.primeCounting' 6552 = 846 :=
  step c6522 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c6600 : Nat.primeCounting' 6600 = 853 :=
  step c6552 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c6680 : Nat.primeCounting' 6680 = 861 :=
  step c6600 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c6692 : Nat.primeCounting' 6692 = 863 :=
  step c6680 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c6750 : Nat.primeCounting' 6750 = 869 :=
  step c6692 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c6842 : Nat.primeCounting' 6842 = 881 :=
  step c6750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c6884 : Nat.primeCounting' 6884 = 886 :=
  step c6842 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c6984 : Nat.primeCounting' 6984 = 898 :=
  step c6884 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c7000 : Nat.primeCounting' 7000 = 900 :=
  step c6984 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c7014 : Nat.primeCounting' 7014 = 902 :=
  step c7000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c7128 : Nat.primeCounting' 7128 = 913 :=
  step c7014 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c7250 : Nat.primeCounting' 7250 = 927 :=
  step c7128 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c7370 : Nat.primeCounting' 7370 = 938 :=
  step c7250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c7412 : Nat.primeCounting' 7412 = 940 :=
  step c7370 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c7482 : Nat.primeCounting' 7482 = 947 :=
  step c7412 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c7500 : Nat.primeCounting' 7500 = 950 :=
  step c7482 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c7640 : Nat.primeCounting' 7640 = 969 :=
  step c7500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c7704 : Nat.primeCounting' 7704 = 978 :=
  step c7640 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c7750 : Nat.primeCounting' 7750 = 982 :=
  step c7704 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c7790 : Nat.primeCounting' 7790 = 986 :=
  step c7750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c7794 : Nat.primeCounting' 7794 = 987 :=
  step c7790 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c7878 : Nat.primeCounting' 7878 = 995 :=
  step c7794 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c7902 : Nat.primeCounting' 7902 = 998 :=
  step c7878 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c7938 : Nat.primeCounting' 7938 = 1003 :=
  step c7902 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c8000 : Nat.primeCounting' 8000 = 1007 :=
  step c7938 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c8082 : Nat.primeCounting' 8082 = 1015 :=
  step c8000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c8148 : Nat.primeCounting' 8148 = 1023 :=
  step c8082 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c8222 : Nat.primeCounting' 8222 = 1031 :=
  step c8148 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c8234 : Nat.primeCounting' 8234 = 1033 :=
  step c8222 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c8250 : Nat.primeCounting' 8250 = 1035 :=
  step c8234 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c8292 : Nat.primeCounting' 8292 = 1040 :=
  step c8250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c8312 : Nat.primeCounting' 8312 = 1043 :=
  step c8292 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c8364 : Nat.primeCounting' 8364 = 1047 :=
  step c8312 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c8388 : Nat.primeCounting' 8388 = 1050 :=
  step c8364 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c8444 : Nat.primeCounting' 8444 = 1056 :=
  step c8388 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c8500 : Nat.primeCounting' 8500 = 1059 :=
  step c8444 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c8528 : Nat.primeCounting' 8528 = 1063 :=
  step c8500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c8564 : Nat.primeCounting' 8564 = 1067 :=
  step c8528 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c8748 : Nat.primeCounting' 8748 = 1091 :=
  step c8564 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c8750 : Nat.primeCounting' 8750 = 1091 :=
  step c8748 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c9000 : Nat.primeCounting' 9000 = 1117 :=
  step c8750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c9014 : Nat.primeCounting' 9014 = 1121 :=
  step c9000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c9068 : Nat.primeCounting' 9068 = 1127 :=
  step c9014 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c9152 : Nat.primeCounting' 9152 = 1134 :=
  step c9068 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c9250 : Nat.primeCounting' 9250 = 1146 :=
  step c9152 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c9312 : Nat.primeCounting' 9312 = 1152 :=
  step c9250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c9342 : Nat.primeCounting' 9342 = 1156 :=
  step c9312 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c9372 : Nat.primeCounting' 9372 = 1159 :=
  step c9342 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c9392 : Nat.primeCounting' 9392 = 1161 :=
  step c9372 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c9404 : Nat.primeCounting' 9404 = 1163 :=
  step c9392 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c9420 : Nat.primeCounting' 9420 = 1165 :=
  step c9404 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c9500 : Nat.primeCounting' 9500 = 1177 :=
  step c9420 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c9614 : Nat.primeCounting' 9614 = 1186 :=
  step c9500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c9740 : Nat.primeCounting' 9740 = 1201 :=
  step c9614 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c9750 : Nat.primeCounting' 9750 = 1203 :=
  step c9740 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c9818 : Nat.primeCounting' 9818 = 1211 :=
  step c9750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c9834 : Nat.primeCounting' 9834 = 1213 :=
  step c9818 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c10000 : Nat.primeCounting' 10000 = 1229 :=
  step c9834 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c10070 : Nat.primeCounting' 10070 = 1236 :=
  step c10000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c10142 : Nat.primeCounting' 10142 = 1245 :=
  step c10070 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c10250 : Nat.primeCounting' 10250 = 1256 :=
  step c10142 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c10260 : Nat.primeCounting' 10260 = 1258 :=
  step c10250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c10338 : Nat.primeCounting' 10338 = 1269 :=
  step c10260 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c10500 : Nat.primeCounting' 10500 = 1284 :=
  step c10338 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c10502 : Nat.primeCounting' 10502 = 1285 :=
  step c10500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c10568 : Nat.primeCounting' 10568 = 1290 :=
  step c10502 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c10614 : Nat.primeCounting' 10614 = 1295 :=
  step c10568 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c10668 : Nat.primeCounting' 10668 = 1302 :=
  step c10614 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c10750 : Nat.primeCounting' 10750 = 1310 :=
  step c10668 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c10772 : Nat.primeCounting' 10772 = 1312 :=
  step c10750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c10800 : Nat.primeCounting' 10800 = 1315 :=
  step c10772 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c11000 : Nat.primeCounting' 11000 = 1335 :=
  step c10800 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c11058 : Nat.primeCounting' 11058 = 1339 :=
  step c11000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c11070 : Nat.primeCounting' 11070 = 1341 :=
  step c11058 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c11250 : Nat.primeCounting' 11250 = 1359 :=
  step c11070 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c11252 : Nat.primeCounting' 11252 = 1360 :=
  step c11250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c11384 : Nat.primeCounting' 11384 = 1374 :=
  step c11252 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c11412 : Nat.primeCounting' 11412 = 1377 :=
  step c11384 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c11500 : Nat.primeCounting' 11500 = 1387 :=
  step c11412 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c11550 : Nat.primeCounting' 11550 = 1391 :=
  step c11500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c11750 : Nat.primeCounting' 11750 = 1409 :=
  step c11550 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c11780 : Nat.primeCounting' 11780 = 1411 :=
  step c11750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c11904 : Nat.primeCounting' 11904 = 1426 :=
  step c11780 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c11924 : Nat.primeCounting' 11924 = 1428 :=
  step c11904 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c11940 : Nat.primeCounting' 11940 = 1431 :=
  step c11924 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c12000 : Nat.primeCounting' 12000 = 1438 :=
  step c11940 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c12044 : Nat.primeCounting' 12044 = 1443 :=
  step c12000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c12250 : Nat.primeCounting' 12250 = 1463 :=
  step c12044 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c12302 : Nat.primeCounting' 12302 = 1471 :=
  step c12250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c12348 : Nat.primeCounting' 12348 = 1475 :=
  step c12302 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c12410 : Nat.primeCounting' 12410 = 1481 :=
  step c12348 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c12422 : Nat.primeCounting' 12422 = 1483 :=
  step c12410 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c12434 : Nat.primeCounting' 12434 = 1484 :=
  step c12422 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c12500 : Nat.primeCounting' 12500 = 1492 :=
  step c12434 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c12504 : Nat.primeCounting' 12504 = 1493 :=
  step c12500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c12548 : Nat.primeCounting' 12548 = 1499 :=
  step c12504 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c12672 : Nat.primeCounting' 12672 = 1514 :=
  step c12548 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c12698 : Nat.primeCounting' 12698 = 1516 :=
  step c12672 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c12714 : Nat.primeCounting' 12714 = 1518 :=
  step c12698 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c12750 : Nat.primeCounting' 12750 = 1521 :=
  step c12714 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c12810 : Nat.primeCounting' 12810 = 1527 :=
  step c12750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c12968 : Nat.primeCounting' 12968 = 1544 :=
  step c12810 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c13000 : Nat.primeCounting' 13000 = 1547 :=
  step c12968 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c13034 : Nat.primeCounting' 13034 = 1552 :=
  step c13000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c13050 : Nat.primeCounting' 13050 = 1555 :=
  step c13034 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c13164 : Nat.primeCounting' 13164 = 1566 :=
  step c13050 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c13250 : Nat.primeCounting' 13250 = 1575 :=
  step c13164 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c13314 : Nat.primeCounting' 13314 = 1581 :=
  step c13250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c13500 : Nat.primeCounting' 13500 = 1600 :=
  step c13314 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c13670 : Nat.primeCounting' 13670 = 1614 :=
  step c13500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c13750 : Nat.primeCounting' 13750 = 1625 :=
  step c13670 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c14000 : Nat.primeCounting' 14000 = 1652 :=
  step c13750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c14010 : Nat.primeCounting' 14010 = 1653 :=
  step c14000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c14244 : Nat.primeCounting' 14244 = 1673 :=
  step c14010 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c14250 : Nat.primeCounting' 14250 = 1674 :=
  step c14244 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c14304 : Nat.primeCounting' 14304 = 1678 :=
  step c14250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c14500 : Nat.primeCounting' 14500 = 1698 :=
  step c14304 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c14732 : Nat.primeCounting' 14732 = 1724 :=
  step c14500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c14750 : Nat.primeCounting' 14750 = 1727 :=
  step c14732 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c15000 : Nat.primeCounting' 15000 = 1754 :=
  step c14750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c15078 : Nat.primeCounting' 15078 = 1761 :=
  step c15000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c15250 : Nat.primeCounting' 15250 = 1779 :=
  step c15078 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c15332 : Nat.primeCounting' 15332 = 1792 :=
  step c15250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c15500 : Nat.primeCounting' 15500 = 1810 :=
  step c15332 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c15512 : Nat.primeCounting' 15512 = 1811 :=
  step c15500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c15602 : Nat.primeCounting' 15602 = 1819 :=
  step c15512 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c15648 : Nat.primeCounting' 15648 = 1825 :=
  step c15602 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c15650 : Nat.primeCounting' 15650 = 1826 :=
  step c15648 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c15750 : Nat.primeCounting' 15750 = 1837 :=
  step c15650 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c16000 : Nat.primeCounting' 16000 = 1862 :=
  step c15750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c16140 : Nat.primeCounting' 16140 = 1878 :=
  step c16000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c16250 : Nat.primeCounting' 16250 = 1888 :=
  step c16140 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c16362 : Nat.primeCounting' 16362 = 1897 :=
  step c16250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c16448 : Nat.primeCounting' 16448 = 1906 :=
  step c16362 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c16452 : Nat.primeCounting' 16452 = 1907 :=
  step c16448 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c16500 : Nat.primeCounting' 16500 = 1912 :=
  step c16452 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c16562 : Nat.primeCounting' 16562 = 1917 :=
  step c16500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c16650 : Nat.primeCounting' 16650 = 1925 :=
  step c16562 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c16662 : Nat.primeCounting' 16662 = 1928 :=
  step c16650 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c16750 : Nat.primeCounting' 16750 = 1936 :=
  step c16662 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c16832 : Nat.primeCounting' 16832 = 1943 :=
  step c16750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c16938 : Nat.primeCounting' 16938 = 1954 :=
  step c16832 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c17000 : Nat.primeCounting' 17000 = 1960 :=
  step c16938 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c17108 : Nat.primeCounting' 17108 = 1972 :=
  step c17000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c17240 : Nat.primeCounting' 17240 = 1985 :=
  step c17108 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c17250 : Nat.primeCounting' 17250 = 1985 :=
  step c17240 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c17468 : Nat.primeCounting' 17468 = 2008 :=
  step c17250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c17490 : Nat.primeCounting' 17490 = 2012 :=
  step c17468 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c17500 : Nat.primeCounting' 17500 = 2014 :=
  step c17490 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c17714 : Nat.primeCounting' 17714 = 2034 :=
  step c17500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c17750 : Nat.primeCounting' 17750 = 2038 :=
  step c17714 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c17808 : Nat.primeCounting' 17808 = 2043 :=
  step c17750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c17940 : Nat.primeCounting' 17940 = 2057 :=
  step c17808 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c18000 : Nat.primeCounting' 18000 = 2064 :=
  step c17940 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c18044 : Nat.primeCounting' 18044 = 2067 :=
  step c18000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c18128 : Nat.primeCounting' 18128 = 2077 :=
  step c18044 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c18250 : Nat.primeCounting' 18250 = 2090 :=
  step c18128 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c18458 : Nat.primeCounting' 18458 = 2115 :=
  step c18250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c18500 : Nat.primeCounting' 18500 = 2118 :=
  step c18458 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c18618 : Nat.primeCounting' 18618 = 2129 :=
  step c18500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c18750 : Nat.primeCounting' 18750 = 2140 :=
  step c18618 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c18900 : Nat.primeCounting' 18900 = 2150 :=
  step c18750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c18914 : Nat.primeCounting' 18914 = 2152 :=
  step c18900 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c19000 : Nat.primeCounting' 19000 = 2158 :=
  step c18914 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c19088 : Nat.primeCounting' 19088 = 2169 :=
  step c19000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c19214 : Nat.primeCounting' 19214 = 2179 :=
  step c19088 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c19250 : Nat.primeCounting' 19250 = 2183 :=
  step c19214 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c19302 : Nat.primeCounting' 19302 = 2188 :=
  step c19250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c19404 : Nat.primeCounting' 19404 = 2197 :=
  step c19302 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c19500 : Nat.primeCounting' 19500 = 2212 :=
  step c19404 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c19610 : Nat.primeCounting' 19610 = 2225 :=
  step c19500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c19750 : Nat.primeCounting' 19750 = 2234 :=
  step c19610 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c19854 : Nat.primeCounting' 19854 = 2246 :=
  step c19750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c20000 : Nat.primeCounting' 20000 = 2262 :=
  step c19854 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c20250 : Nat.primeCounting' 20250 = 2289 :=
  step c20000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c20270 : Nat.primeCounting' 20270 = 2291 :=
  step c20250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c20354 : Nat.primeCounting' 20354 = 2299 :=
  step c20270 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c20358 : Nat.primeCounting' 20358 = 2300 :=
  step c20354 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c20394 : Nat.primeCounting' 20394 = 2304 :=
  step c20358 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c20500 : Nat.primeCounting' 20500 = 2313 :=
  step c20394 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c20550 : Nat.primeCounting' 20550 = 2319 :=
  step c20500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c20682 : Nat.primeCounting' 20682 = 2329 :=
  step c20550 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c20720 : Nat.primeCounting' 20720 = 2333 :=
  step c20682 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c20750 : Nat.primeCounting' 20750 = 2337 :=
  step c20720 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c21000 : Nat.primeCounting' 21000 = 2360 :=
  step c20750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c21012 : Nat.primeCounting' 21012 = 2362 :=
  step c21000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c21024 : Nat.primeCounting' 21024 = 2366 :=
  step c21012 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c21032 : Nat.primeCounting' 21032 = 2367 :=
  step c21024 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c21180 : Nat.primeCounting' 21180 = 2381 :=
  step c21032 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c21250 : Nat.primeCounting' 21250 = 2388 :=
  step c21180 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c21284 : Nat.primeCounting' 21284 = 2391 :=
  step c21250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c21500 : Nat.primeCounting' 21500 = 2412 :=
  step c21284 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c21564 : Nat.primeCounting' 21564 = 2420 :=
  step c21500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c21750 : Nat.primeCounting' 21750 = 2439 :=
  step c21564 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c21768 : Nat.primeCounting' 21768 = 2442 :=
  step c21750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c21800 : Nat.primeCounting' 21800 = 2445 :=
  step c21768 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c21962 : Nat.primeCounting' 21962 = 2461 :=
  step c21800 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c22000 : Nat.primeCounting' 22000 = 2464 :=
  step c21962 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c22112 : Nat.primeCounting' 22112 = 2479 :=
  step c22000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c22134 : Nat.primeCounting' 22134 = 2482 :=
  step c22112 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c22250 : Nat.primeCounting' 22250 = 2491 :=
  step c22134 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c22500 : Nat.primeCounting' 22500 = 2515 :=
  step c22250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c22640 : Nat.primeCounting' 22640 = 2529 :=
  step c22500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c22750 : Nat.primeCounting' 22750 = 2542 :=
  step c22640 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c22752 : Nat.primeCounting' 22752 = 2543 :=
  step c22750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c23000 : Nat.primeCounting' 23000 = 2564 :=
  step c22752 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c23030 : Nat.primeCounting' 23030 = 2570 :=
  step c23000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c23118 : Nat.primeCounting' 23118 = 2581 :=
  step c23030 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c23132 : Nat.primeCounting' 23132 = 2582 :=
  step c23118 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c23168 : Nat.primeCounting' 23168 = 2585 :=
  step c23132 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c23228 : Nat.primeCounting' 23228 = 2592 :=
  step c23168 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c23250 : Nat.primeCounting' 23250 = 2592 :=
  step c23228 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c23500 : Nat.primeCounting' 23500 = 2613 :=
  step c23250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c23670 : Nat.primeCounting' 23670 = 2633 :=
  step c23500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c23750 : Nat.primeCounting' 23750 = 2641 :=
  step c23670 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c23912 : Nat.primeCounting' 23912 = 2661 :=
  step c23750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c24000 : Nat.primeCounting' 24000 = 2668 :=
  step c23912 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c24250 : Nat.primeCounting' 24250 = 2698 :=
  step c24000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c24330 : Nat.primeCounting' 24330 = 2702 :=
  step c24250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c24414 : Nat.primeCounting' 24414 = 2710 :=
  step c24330 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c24470 : Nat.primeCounting' 24470 = 2715 :=
  step c24414 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c24500 : Nat.primeCounting' 24500 = 2718 :=
  step c24470 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c24684 : Nat.primeCounting' 24684 = 2733 :=
  step c24500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c24750 : Nat.primeCounting' 24750 = 2738 :=
  step c24684 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c25000 : Nat.primeCounting' 25000 = 2762 :=
  step c24750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c25118 : Nat.primeCounting' 25118 = 2772 :=
  step c25000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c25154 : Nat.primeCounting' 25154 = 2776 :=
  step c25118 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c25250 : Nat.primeCounting' 25250 = 2786 :=
  step c25154 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c25448 : Nat.primeCounting' 25448 = 2805 :=
  step c25250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c25454 : Nat.primeCounting' 25454 = 2806 :=
  step c25448 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c25500 : Nat.primeCounting' 25500 = 2810 :=
  step c25454 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c25602 : Nat.primeCounting' 25602 = 2819 :=
  step c25500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c25658 : Nat.primeCounting' 25658 = 2826 :=
  step c25602 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c25750 : Nat.primeCounting' 25750 = 2835 :=
  step c25658 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c26000 : Nat.primeCounting' 26000 = 2860 :=
  step c25750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c26042 : Nat.primeCounting' 26042 = 2865 :=
  step c26000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c26108 : Nat.primeCounting' 26108 = 2869 :=
  step c26042 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c26250 : Nat.primeCounting' 26250 = 2884 :=
  step c26108 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c26450 : Nat.primeCounting' 26450 = 2906 :=
  step c26250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c26500 : Nat.primeCounting' 26500 = 2910 :=
  step c26450 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c26634 : Nat.primeCounting' 26634 = 2920 :=
  step c26500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c26750 : Nat.primeCounting' 26750 = 2936 :=
  step c26634 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c26778 : Nat.primeCounting' 26778 = 2938 :=
  step c26750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c26988 : Nat.primeCounting' 26988 = 2960 :=
  step c26778 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c27000 : Nat.primeCounting' 27000 = 2961 :=
  step c26988 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c27240 : Nat.primeCounting' 27240 = 2981 :=
  step c27000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c27250 : Nat.primeCounting' 27250 = 2982 :=
  step c27240 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c27408 : Nat.primeCounting' 27408 = 2995 :=
  step c27250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c27500 : Nat.primeCounting' 27500 = 3004 :=
  step c27408 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c27750 : Nat.primeCounting' 27750 = 3027 :=
  step c27500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c27794 : Nat.primeCounting' 27794 = 3034 :=
  step c27750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c28000 : Nat.primeCounting' 28000 = 3055 :=
  step c27794 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c28028 : Nat.primeCounting' 28028 = 3058 :=
  step c28000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c28182 : Nat.primeCounting' 28182 = 3072 :=
  step c28028 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c28230 : Nat.primeCounting' 28230 = 3077 :=
  step c28182 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c28250 : Nat.primeCounting' 28250 = 3077 :=
  step c28230 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c28412 : Nat.primeCounting' 28412 = 3092 :=
  step c28250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c28440 : Nat.primeCounting' 28440 = 3095 :=
  step c28412 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c28500 : Nat.primeCounting' 28500 = 3100 :=
  step c28440 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c28750 : Nat.primeCounting' 28750 = 3130 :=
  step c28500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c28808 : Nat.primeCounting' 28808 = 3137 :=
  step c28750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c29000 : Nat.primeCounting' 29000 = 3153 :=
  step c28808 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c29148 : Nat.primeCounting' 29148 = 3168 :=
  step c29000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c29210 : Nat.primeCounting' 29210 = 3176 :=
  step c29148 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c29222 : Nat.primeCounting' 29222 = 3177 :=
  step c29210 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c29250 : Nat.primeCounting' 29250 = 3179 :=
  step c29222 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c29474 : Nat.primeCounting' 29474 = 3202 :=
  step c29250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c29500 : Nat.primeCounting' 29500 = 3203 :=
  step c29474 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c29684 : Nat.primeCounting' 29684 = 3221 :=
  step c29500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c29750 : Nat.primeCounting' 29750 = 3224 :=
  step c29684 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c30000 : Nat.primeCounting' 30000 = 3245 :=
  step c29750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c30048 : Nat.primeCounting' 30048 = 3249 :=
  step c30000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c30250 : Nat.primeCounting' 30250 = 3270 :=
  step c30048 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c30500 : Nat.primeCounting' 30500 = 3293 :=
  step c30250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c30750 : Nat.primeCounting' 30750 = 3315 :=
  step c30500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c30854 : Nat.primeCounting' 30854 = 3327 :=
  step c30750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c31000 : Nat.primeCounting' 31000 = 3340 :=
  step c30854 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c31152 : Nat.primeCounting' 31152 = 3355 :=
  step c31000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c31250 : Nat.primeCounting' 31250 = 3368 :=
  step c31152 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c31268 : Nat.primeCounting' 31268 = 3371 :=
  step c31250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c31500 : Nat.primeCounting' 31500 = 3389 :=
  step c31268 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c31568 : Nat.primeCounting' 31568 = 3397 :=
  step c31500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c31602 : Nat.primeCounting' 31602 = 3400 :=
  step c31568 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c31750 : Nat.primeCounting' 31750 = 3414 :=
  step c31602 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c32000 : Nat.primeCounting' 32000 = 3432 :=
  step c31750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c32084 : Nat.primeCounting' 32084 = 3443 :=
  step c32000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c32250 : Nat.primeCounting' 32250 = 3458 :=
  step c32084 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c32354 : Nat.primeCounting' 32354 = 3470 :=
  step c32250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c32370 : Nat.primeCounting' 32370 = 3473 :=
  step c32354 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c32500 : Nat.primeCounting' 32500 = 3487 :=
  step c32370 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c32604 : Nat.primeCounting' 32604 = 3499 :=
  step c32500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c32750 : Nat.primeCounting' 32750 = 3512 :=
  step c32604 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c32790 : Nat.primeCounting' 32790 = 3516 :=
  step c32750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c33000 : Nat.primeCounting' 33000 = 3538 :=
  step c32790 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c33250 : Nat.primeCounting' 33250 = 3562 :=
  step c33000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c33462 : Nat.primeCounting' 33462 = 3582 :=
  step c33250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c33470 : Nat.primeCounting' 33470 = 3583 :=
  step c33462 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c33500 : Nat.primeCounting' 33500 = 3586 :=
  step c33470 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c33564 : Nat.primeCounting' 33564 = 3592 :=
  step c33500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c33614 : Nat.primeCounting' 33614 = 3600 :=
  step c33564 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c33740 : Nat.primeCounting' 33740 = 3612 :=
  step c33614 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c33750 : Nat.primeCounting' 33750 = 3613 :=
  step c33740 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c34000 : Nat.primeCounting' 34000 = 3638 :=
  step c33750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c34250 : Nat.primeCounting' 34250 = 3657 :=
  step c34000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c34314 : Nat.primeCounting' 34314 = 3667 :=
  step c34250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c34500 : Nat.primeCounting' 34500 = 3685 :=
  step c34314 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c34750 : Nat.primeCounting' 34750 = 3711 :=
  step c34500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c35000 : Nat.primeCounting' 35000 = 3732 :=
  step c34750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c35250 : Nat.primeCounting' 35250 = 3754 :=
  step c35000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c35500 : Nat.primeCounting' 35500 = 3778 :=
  step c35250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c35750 : Nat.primeCounting' 35750 = 3798 :=
  step c35500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c35870 : Nat.primeCounting' 35870 = 3811 :=
  step c35750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c35924 : Nat.primeCounting' 35924 = 3816 :=
  step c35870 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c36000 : Nat.primeCounting' 36000 = 3824 :=
  step c35924 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c36008 : Nat.primeCounting' 36008 = 3825 :=
  step c36000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c36250 : Nat.primeCounting' 36250 = 3846 :=
  step c36008 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c36500 : Nat.primeCounting' 36500 = 3870 :=
  step c36250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c36750 : Nat.primeCounting' 36750 = 3896 :=
  step c36500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c36900 : Nat.primeCounting' 36900 = 3912 :=
  step c36750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c37000 : Nat.primeCounting' 37000 = 3923 :=
  step c36900 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c37202 : Nat.primeCounting' 37202 = 3942 :=
  step c37000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c37250 : Nat.primeCounting' 37250 = 3945 :=
  step c37202 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c37500 : Nat.primeCounting' 37500 = 3968 :=
  step c37250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c37508 : Nat.primeCounting' 37508 = 3970 :=
  step c37500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c37750 : Nat.primeCounting' 37750 = 3995 :=
  step c37508 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c38000 : Nat.primeCounting' 38000 = 4017 :=
  step c37750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c38250 : Nat.primeCounting' 38250 = 4037 :=
  step c38000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c38500 : Nat.primeCounting' 38500 = 4058 :=
  step c38250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c38750 : Nat.primeCounting' 38750 = 4085 :=
  step c38500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c39000 : Nat.primeCounting' 39000 = 4107 :=
  step c38750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c39192 : Nat.primeCounting' 39192 = 4126 :=
  step c39000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c39250 : Nat.primeCounting' 39250 = 4134 :=
  step c39192 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c39410 : Nat.primeCounting' 39410 = 4149 :=
  step c39250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c39500 : Nat.primeCounting' 39500 = 4155 :=
  step c39410 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c39750 : Nat.primeCounting' 39750 = 4178 :=
  step c39500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c40000 : Nat.primeCounting' 40000 = 4203 :=
  step c39750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c40094 : Nat.primeCounting' 40094 = 4211 :=
  step c40000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c40250 : Nat.primeCounting' 40250 = 4227 :=
  step c40094 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c40500 : Nat.primeCounting' 40500 = 4246 :=
  step c40250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c40750 : Nat.primeCounting' 40750 = 4265 :=
  step c40500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c40824 : Nat.primeCounting' 40824 = 4274 :=
  step c40750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c41000 : Nat.primeCounting' 41000 = 4291 :=
  step c40824 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c41078 : Nat.primeCounting' 41078 = 4299 :=
  step c41000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c41162 : Nat.primeCounting' 41162 = 4307 :=
  step c41078 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c41250 : Nat.primeCounting' 41250 = 4319 :=
  step c41162 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c41342 : Nat.primeCounting' 41342 = 4326 :=
  step c41250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c41500 : Nat.primeCounting' 41500 = 4339 :=
  step c41342 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c41750 : Nat.primeCounting' 41750 = 4365 :=
  step c41500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c41912 : Nat.primeCounting' 41912 = 4382 :=
  step c41750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c42000 : Nat.primeCounting' 42000 = 4392 :=
  step c41912 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c42188 : Nat.primeCounting' 42188 = 4410 :=
  step c42000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c42250 : Nat.primeCounting' 42250 = 4417 :=
  step c42188 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c42408 : Nat.primeCounting' 42408 = 4434 :=
  step c42250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c42500 : Nat.primeCounting' 42500 = 4447 :=
  step c42408 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c42644 : Nat.primeCounting' 42644 = 4457 :=
  step c42500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c42750 : Nat.primeCounting' 42750 = 4470 :=
  step c42644 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c43000 : Nat.primeCounting' 43000 = 4494 :=
  step c42750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c43250 : Nat.primeCounting' 43250 = 4514 :=
  step c43000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c43500 : Nat.primeCounting' 43500 = 4534 :=
  step c43250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c43750 : Nat.primeCounting' 43750 = 4555 :=
  step c43500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c43892 : Nat.primeCounting' 43892 = 4568 :=
  step c43750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c43992 : Nat.primeCounting' 43992 = 4578 :=
  step c43892 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c44000 : Nat.primeCounting' 44000 = 4579 :=
  step c43992 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c44250 : Nat.primeCounting' 44250 = 4604 :=
  step c44000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c44270 : Nat.primeCounting' 44270 = 4608 :=
  step c44250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c44500 : Nat.primeCounting' 44500 = 4624 :=
  step c44270 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c44520 : Nat.primeCounting' 44520 = 4627 :=
  step c44500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c44750 : Nat.primeCounting' 44750 = 4650 :=
  step c44520 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c45000 : Nat.primeCounting' 45000 = 4675 :=
  step c44750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c45128 : Nat.primeCounting' 45128 = 4684 :=
  step c45000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c45250 : Nat.primeCounting' 45250 = 4694 :=
  step c45128 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c45344 : Nat.primeCounting' 45344 = 4706 :=
  step c45250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c45434 : Nat.primeCounting' 45434 = 4713 :=
  step c45344 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c45500 : Nat.primeCounting' 45500 = 4717 :=
  step c45434 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c45590 : Nat.primeCounting' 45590 = 4726 :=
  step c45500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c45750 : Nat.primeCounting' 45750 = 4738 :=
  step c45590 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c46000 : Nat.primeCounting' 46000 = 4761 :=
  step c45750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c46250 : Nat.primeCounting' 46250 = 4783 :=
  step c46000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c46500 : Nat.primeCounting' 46500 = 4806 :=
  step c46250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c46750 : Nat.primeCounting' 46750 = 4830 :=
  step c46500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c47000 : Nat.primeCounting' 47000 = 4851 :=
  step c46750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c47250 : Nat.primeCounting' 47250 = 4871 :=
  step c47000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c47500 : Nat.primeCounting' 47500 = 4895 :=
  step c47250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c47750 : Nat.primeCounting' 47750 = 4923 :=
  step c47500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c48000 : Nat.primeCounting' 48000 = 4946 :=
  step c47750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c48250 : Nat.primeCounting' 48250 = 4966 :=
  step c48000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c48464 : Nat.primeCounting' 48464 = 4984 :=
  step c48250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c48500 : Nat.primeCounting' 48500 = 4990 :=
  step c48464 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c48750 : Nat.primeCounting' 48750 = 5010 :=
  step c48500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c49000 : Nat.primeCounting' 49000 = 5035 :=
  step c48750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c49250 : Nat.primeCounting' 49250 = 5061 :=
  step c49000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c49500 : Nat.primeCounting' 49500 = 5086 :=
  step c49250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c49750 : Nat.primeCounting' 49750 = 5109 :=
  step c49500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c49958 : Nat.primeCounting' 49958 = 5130 :=
  step c49750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c50000 : Nat.primeCounting' 50000 = 5133 :=
  step c49958 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c50250 : Nat.primeCounting' 50250 = 5157 :=
  step c50000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c50500 : Nat.primeCounting' 50500 = 5179 :=
  step c50250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c50750 : Nat.primeCounting' 50750 = 5199 :=
  step c50500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c51000 : Nat.primeCounting' 51000 = 5222 :=
  step c50750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c51204 : Nat.primeCounting' 51204 = 5240 :=
  step c51000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c51250 : Nat.primeCounting' 51250 = 5244 :=
  step c51204 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c51500 : Nat.primeCounting' 51500 = 5270 :=
  step c51250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c51680 : Nat.primeCounting' 51680 = 5289 :=
  step c51500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c51750 : Nat.primeCounting' 51750 = 5295 :=
  step c51680 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c51972 : Nat.primeCounting' 51972 = 5316 :=
  step c51750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c52000 : Nat.primeCounting' 52000 = 5319 :=
  step c51972 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c52104 : Nat.primeCounting' 52104 = 5328 :=
  step c52000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c52182 : Nat.primeCounting' 52182 = 5335 :=
  step c52104 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c52238 : Nat.primeCounting' 52238 = 5340 :=
  step c52182 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c52250 : Nat.primeCounting' 52250 = 5341 :=
  step c52238 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c52500 : Nat.primeCounting' 52500 = 5359 :=
  step c52250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c52750 : Nat.primeCounting' 52750 = 5385 :=
  step c52500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c52904 : Nat.primeCounting' 52904 = 5399 :=
  step c52750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c53000 : Nat.primeCounting' 53000 = 5408 :=
  step c52904 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c53250 : Nat.primeCounting' 53250 = 5432 :=
  step c53000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c53500 : Nat.primeCounting' 53500 = 5452 :=
  step c53250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c53750 : Nat.primeCounting' 53750 = 5476 :=
  step c53500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c54000 : Nat.primeCounting' 54000 = 5500 :=
  step c53750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c54250 : Nat.primeCounting' 54250 = 5518 :=
  step c54000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c54288 : Nat.primeCounting' 54288 = 5522 :=
  step c54250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c54500 : Nat.primeCounting' 54500 = 5545 :=
  step c54288 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c54750 : Nat.primeCounting' 54750 = 5569 :=
  step c54500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c55000 : Nat.primeCounting' 55000 = 5590 :=
  step c54750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c55250 : Nat.primeCounting' 55250 = 5614 :=
  step c55000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c55500 : Nat.primeCounting' 55500 = 5632 :=
  step c55250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c55750 : Nat.primeCounting' 55750 = 5657 :=
  step c55500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c56000 : Nat.primeCounting' 56000 = 5683 :=
  step c55750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c56250 : Nat.primeCounting' 56250 = 5706 :=
  step c56000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c56500 : Nat.primeCounting' 56500 = 5728 :=
  step c56250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c56750 : Nat.primeCounting' 56750 = 5754 :=
  step c56500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c56822 : Nat.primeCounting' 56822 = 5762 :=
  step c56750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c57000 : Nat.primeCounting' 57000 = 5782 :=
  step c56822 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c57204 : Nat.primeCounting' 57204 = 5802 :=
  step c57000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c57250 : Nat.primeCounting' 57250 = 5805 :=
  step c57204 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c57500 : Nat.primeCounting' 57500 = 5827 :=
  step c57250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c57750 : Nat.primeCounting' 57750 = 5850 :=
  step c57500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c58000 : Nat.primeCounting' 58000 = 5873 :=
  step c57750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c58250 : Nat.primeCounting' 58250 = 5901 :=
  step c58000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c58500 : Nat.primeCounting' 58500 = 5922 :=
  step c58250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c58750 : Nat.primeCounting' 58750 = 5943 :=
  step c58500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c59000 : Nat.primeCounting' 59000 = 5963 :=
  step c58750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c59250 : Nat.primeCounting' 59250 = 5992 :=
  step c59000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c59500 : Nat.primeCounting' 59500 = 6016 :=
  step c59250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c59750 : Nat.primeCounting' 59750 = 6040 :=
  step c59500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c60000 : Nat.primeCounting' 60000 = 6057 :=
  step c59750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c60250 : Nat.primeCounting' 60250 = 6079 :=
  step c60000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c60344 : Nat.primeCounting' 60344 = 6089 :=
  step c60250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c60500 : Nat.primeCounting' 60500 = 6100 :=
  step c60344 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c60750 : Nat.primeCounting' 60750 = 6123 :=
  step c60500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c61000 : Nat.primeCounting' 61000 = 6145 :=
  step c60750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c61250 : Nat.primeCounting' 61250 = 6163 :=
  step c61000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c61500 : Nat.primeCounting' 61500 = 6186 :=
  step c61250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c61750 : Nat.primeCounting' 61750 = 6212 :=
  step c61500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c61934 : Nat.primeCounting' 61934 = 6225 :=
  step c61750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c62000 : Nat.primeCounting' 62000 = 6232 :=
  step c61934 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c62250 : Nat.primeCounting' 62250 = 6256 :=
  step c62000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c62500 : Nat.primeCounting' 62500 = 6275 :=
  step c62250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c62750 : Nat.primeCounting' 62750 = 6297 :=
  step c62500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c63000 : Nat.primeCounting' 63000 = 6320 :=
  step c62750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c63250 : Nat.primeCounting' 63250 = 6338 :=
  step c63000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c63500 : Nat.primeCounting' 63500 = 6365 :=
  step c63250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c63720 : Nat.primeCounting' 63720 = 6390 :=
  step c63500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c63750 : Nat.primeCounting' 63750 = 6393 :=
  step c63720 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c64000 : Nat.primeCounting' 64000 = 6413 :=
  step c63750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c64250 : Nat.primeCounting' 64250 = 6434 :=
  step c64000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c64500 : Nat.primeCounting' 64500 = 6453 :=
  step c64250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c64750 : Nat.primeCounting' 64750 = 6473 :=
  step c64500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c65000 : Nat.primeCounting' 65000 = 6493 :=
  step c64750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c65250 : Nat.primeCounting' 65250 = 6518 :=
  step c65000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c65500 : Nat.primeCounting' 65500 = 6540 :=
  step c65250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c65750 : Nat.primeCounting' 65750 = 6569 :=
  step c65500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c66000 : Nat.primeCounting' 66000 = 6591 :=
  step c65750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c66250 : Nat.primeCounting' 66250 = 6610 :=
  step c66000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c66500 : Nat.primeCounting' 66500 = 6630 :=
  step c66250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c66750 : Nat.primeCounting' 66750 = 6653 :=
  step c66500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c67000 : Nat.primeCounting' 67000 = 6675 :=
  step c66750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c67250 : Nat.primeCounting' 67250 = 6701 :=
  step c67000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c67500 : Nat.primeCounting' 67500 = 6725 :=
  step c67250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c67750 : Nat.primeCounting' 67750 = 6746 :=
  step c67500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c68000 : Nat.primeCounting' 68000 = 6774 :=
  step c67750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c68210 : Nat.primeCounting' 68210 = 6789 :=
  step c68000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c68250 : Nat.primeCounting' 68250 = 6793 :=
  step c68210 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c68500 : Nat.primeCounting' 68500 = 6811 :=
  step c68250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c68750 : Nat.primeCounting' 68750 = 6834 :=
  step c68500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c68814 : Nat.primeCounting' 68814 = 6839 :=
  step c68750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c69000 : Nat.primeCounting' 69000 = 6854 :=
  step c68814 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c69250 : Nat.primeCounting' 69250 = 6877 :=
  step c69000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c69500 : Nat.primeCounting' 69500 = 6902 :=
  step c69250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c69750 : Nat.primeCounting' 69750 = 6914 :=
  step c69500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c70000 : Nat.primeCounting' 70000 = 6935 :=
  step c69750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c70250 : Nat.primeCounting' 70250 = 6964 :=
  step c70000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c70500 : Nat.primeCounting' 70500 = 6985 :=
  step c70250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c70750 : Nat.primeCounting' 70750 = 7006 :=
  step c70500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c71000 : Nat.primeCounting' 71000 = 7033 :=
  step c70750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c71250 : Nat.primeCounting' 71250 = 7053 :=
  step c71000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c71318 : Nat.primeCounting' 71318 = 7059 :=
  step c71250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c71500 : Nat.primeCounting' 71500 = 7082 :=
  step c71318 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c71750 : Nat.primeCounting' 71750 = 7102 :=
  step c71500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c72000 : Nat.primeCounting' 72000 = 7128 :=
  step c71750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c72250 : Nat.primeCounting' 72250 = 7150 :=
  step c72000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c72500 : Nat.primeCounting' 72500 = 7172 :=
  step c72250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c72750 : Nat.primeCounting' 72750 = 7195 :=
  step c72500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c73000 : Nat.primeCounting' 73000 = 7218 :=
  step c72750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c73250 : Nat.primeCounting' 73250 = 7236 :=
  step c73000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c73310 : Nat.primeCounting' 73310 = 7241 :=
  step c73250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c73500 : Nat.primeCounting' 73500 = 7257 :=
  step c73310 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c73750 : Nat.primeCounting' 73750 = 7281 :=
  step c73500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c74000 : Nat.primeCounting' 74000 = 7301 :=
  step c73750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c74250 : Nat.primeCounting' 74250 = 7325 :=
  step c74000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c74500 : Nat.primeCounting' 74500 = 7347 :=
  step c74250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c74750 : Nat.primeCounting' 74750 = 7371 :=
  step c74500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c75000 : Nat.primeCounting' 75000 = 7393 :=
  step c74750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c75250 : Nat.primeCounting' 75250 = 7415 :=
  step c75000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c75500 : Nat.primeCounting' 75500 = 7435 :=
  step c75250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c75750 : Nat.primeCounting' 75750 = 7463 :=
  step c75500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c76000 : Nat.primeCounting' 76000 = 7484 :=
  step c75750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c76250 : Nat.primeCounting' 76250 = 7504 :=
  step c76000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c76500 : Nat.primeCounting' 76500 = 7525 :=
  step c76250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c76750 : Nat.primeCounting' 76750 = 7545 :=
  step c76500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c77000 : Nat.primeCounting' 77000 = 7567 :=
  step c76750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c77238 : Nat.primeCounting' 77238 = 7586 :=
  step c77000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c77250 : Nat.primeCounting' 77250 = 7589 :=
  step c77238 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c77500 : Nat.primeCounting' 77500 = 7613 :=
  step c77250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c77750 : Nat.primeCounting' 77750 = 7643 :=
  step c77500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c78000 : Nat.primeCounting' 78000 = 7662 :=
  step c77750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c78250 : Nat.primeCounting' 78250 = 7684 :=
  step c78000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c78500 : Nat.primeCounting' 78500 = 7702 :=
  step c78250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c78750 : Nat.primeCounting' 78750 = 7724 :=
  step c78500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c79000 : Nat.primeCounting' 79000 = 7746 :=
  step c78750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c79140 : Nat.primeCounting' 79140 = 7755 :=
  step c79000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c79250 : Nat.primeCounting' 79250 = 7766 :=
  step c79140 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c79500 : Nat.primeCounting' 79500 = 7789 :=
  step c79250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c79750 : Nat.primeCounting' 79750 = 7810 :=
  step c79500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c80000 : Nat.primeCounting' 80000 = 7837 :=
  step c79750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c80250 : Nat.primeCounting' 80250 = 7858 :=
  step c80000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c80500 : Nat.primeCounting' 80500 = 7879 :=
  step c80250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c80750 : Nat.primeCounting' 80750 = 7903 :=
  step c80500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c81000 : Nat.primeCounting' 81000 = 7925 :=
  step c80750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c81084 : Nat.primeCounting' 81084 = 7938 :=
  step c81000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c81250 : Nat.primeCounting' 81250 = 7952 :=
  step c81084 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c81500 : Nat.primeCounting' 81500 = 7970 :=
  step c81250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c81750 : Nat.primeCounting' 81750 = 7996 :=
  step c81500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c82000 : Nat.primeCounting' 82000 = 8017 :=
  step c81750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c82250 : Nat.primeCounting' 82250 = 8044 :=
  step c82000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c82500 : Nat.primeCounting' 82500 = 8065 :=
  step c82250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c82750 : Nat.primeCounting' 82750 = 8086 :=
  step c82500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c83000 : Nat.primeCounting' 83000 = 8106 :=
  step c82750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c83250 : Nat.primeCounting' 83250 = 8128 :=
  step c83000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c83500 : Nat.primeCounting' 83500 = 8152 :=
  step c83250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c83750 : Nat.primeCounting' 83750 = 8171 :=
  step c83500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c84000 : Nat.primeCounting' 84000 = 8190 :=
  step c83750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c84250 : Nat.primeCounting' 84250 = 8214 :=
  step c84000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c84500 : Nat.primeCounting' 84500 = 8237 :=
  step c84250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c84750 : Nat.primeCounting' 84750 = 8258 :=
  step c84500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c85000 : Nat.primeCounting' 85000 = 8277 :=
  step c84750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c85250 : Nat.primeCounting' 85250 = 8302 :=
  step c85000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c85500 : Nat.primeCounting' 85500 = 8321 :=
  step c85250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c85750 : Nat.primeCounting' 85750 = 8344 :=
  step c85500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c86000 : Nat.primeCounting' 86000 = 8362 :=
  step c85750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c86162 : Nat.primeCounting' 86162 = 8376 :=
  step c86000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c86250 : Nat.primeCounting' 86250 = 8385 :=
  step c86162 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c86500 : Nat.primeCounting' 86500 = 8411 :=
  step c86250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c86750 : Nat.primeCounting' 86750 = 8430 :=
  step c86500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c87000 : Nat.primeCounting' 87000 = 8450 :=
  step c86750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c87250 : Nat.primeCounting' 87250 = 8470 :=
  step c87000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c87500 : Nat.primeCounting' 87500 = 8492 :=
  step c87250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c87750 : Nat.primeCounting' 87750 = 8522 :=
  step c87500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c88000 : Nat.primeCounting' 88000 = 8543 :=
  step c87750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c88212 : Nat.primeCounting' 88212 = 8556 :=
  step c88000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c88250 : Nat.primeCounting' 88250 = 8559 :=
  step c88212 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c88500 : Nat.primeCounting' 88500 = 8577 :=
  step c88250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c88750 : Nat.primeCounting' 88750 = 8595 :=
  step c88500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c89000 : Nat.primeCounting' 89000 = 8619 :=
  step c88750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c89250 : Nat.primeCounting' 89250 = 8644 :=
  step c89000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c89500 : Nat.primeCounting' 89500 = 8665 :=
  step c89250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c89750 : Nat.primeCounting' 89750 = 8688 :=
  step c89500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c90000 : Nat.primeCounting' 90000 = 8713 :=
  step c89750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c90250 : Nat.primeCounting' 90250 = 8741 :=
  step c90000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c90500 : Nat.primeCounting' 90500 = 8761 :=
  step c90250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c90750 : Nat.primeCounting' 90750 = 8782 :=
  step c90500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c91000 : Nat.primeCounting' 91000 = 8802 :=
  step c90750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c91250 : Nat.primeCounting' 91250 = 8825 :=
  step c91000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c91500 : Nat.primeCounting' 91500 = 8848 :=
  step c91250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c91750 : Nat.primeCounting' 91750 = 8864 :=
  step c91500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c92000 : Nat.primeCounting' 92000 = 8887 :=
  step c91750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c92250 : Nat.primeCounting' 92250 = 8910 :=
  step c92000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c92500 : Nat.primeCounting' 92500 = 8935 :=
  step c92250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c92750 : Nat.primeCounting' 92750 = 8959 :=
  step c92500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c93000 : Nat.primeCounting' 93000 = 8984 :=
  step c92750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c93250 : Nat.primeCounting' 93250 = 9005 :=
  step c93000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c93500 : Nat.primeCounting' 93500 = 9030 :=
  step c93250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c93750 : Nat.primeCounting' 93750 = 9047 :=
  step c93500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c94000 : Nat.primeCounting' 94000 = 9070 :=
  step c93750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c94250 : Nat.primeCounting' 94250 = 9089 :=
  step c94000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c94500 : Nat.primeCounting' 94500 = 9113 :=
  step c94250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c94750 : Nat.primeCounting' 94750 = 9135 :=
  step c94500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c95000 : Nat.primeCounting' 95000 = 9157 :=
  step c94750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c95250 : Nat.primeCounting' 95250 = 9182 :=
  step c95000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c95500 : Nat.primeCounting' 95500 = 9206 :=
  step c95250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c95750 : Nat.primeCounting' 95750 = 9229 :=
  step c95500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c96000 : Nat.primeCounting' 96000 = 9252 :=
  step c95750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c96250 : Nat.primeCounting' 96250 = 9271 :=
  step c96000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c96500 : Nat.primeCounting' 96500 = 9295 :=
  step c96250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c96750 : Nat.primeCounting' 96750 = 9313 :=
  step c96500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c97000 : Nat.primeCounting' 97000 = 9336 :=
  step c96750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c97250 : Nat.primeCounting' 97250 = 9356 :=
  step c97000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c97500 : Nat.primeCounting' 97500 = 9375 :=
  step c97250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c97750 : Nat.primeCounting' 97750 = 9395 :=
  step c97500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c98000 : Nat.primeCounting' 98000 = 9418 :=
  step c97750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c98250 : Nat.primeCounting' 98250 = 9434 :=
  step c98000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c98500 : Nat.primeCounting' 98500 = 9459 :=
  step c98250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c98750 : Nat.primeCounting' 98750 = 9480 :=
  step c98500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c99000 : Nat.primeCounting' 99000 = 9505 :=
  step c98750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c99250 : Nat.primeCounting' 99250 = 9527 :=
  step c99000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c99500 : Nat.primeCounting' 99500 = 9547 :=
  step c99250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c99750 : Nat.primeCounting' 99750 = 9570 :=
  step c99500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c100000 : Nat.primeCounting' 100000 = 9592 :=
  step c99750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c100250 : Nat.primeCounting' 100250 = 9610 :=
  step c100000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c100500 : Nat.primeCounting' 100500 = 9632 :=
  step c100250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c100748 : Nat.primeCounting' 100748 = 9654 :=
  step c100500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c100750 : Nat.primeCounting' 100750 = 9654 :=
  step c100748 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c101000 : Nat.primeCounting' 101000 = 9673 :=
  step c100750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c101250 : Nat.primeCounting' 101250 = 9696 :=
  step c101000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c101500 : Nat.primeCounting' 101500 = 9719 :=
  step c101250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c101750 : Nat.primeCounting' 101750 = 9745 :=
  step c101500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c102000 : Nat.primeCounting' 102000 = 9766 :=
  step c101750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c102250 : Nat.primeCounting' 102250 = 9793 :=
  step c102000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c102500 : Nat.primeCounting' 102500 = 9814 :=
  step c102250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c102750 : Nat.primeCounting' 102750 = 9834 :=
  step c102500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c103000 : Nat.primeCounting' 103000 = 9853 :=
  step c102750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c103250 : Nat.primeCounting' 103250 = 9872 :=
  step c103000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c103500 : Nat.primeCounting' 103500 = 9890 :=
  step c103250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c103750 : Nat.primeCounting' 103750 = 9911 :=
  step c103500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c104000 : Nat.primeCounting' 104000 = 9933 :=
  step c103750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c104250 : Nat.primeCounting' 104250 = 9957 :=
  step c104000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c104500 : Nat.primeCounting' 104500 = 9976 :=
  step c104250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c104750 : Nat.primeCounting' 104750 = 10001 :=
  step c104500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c105000 : Nat.primeCounting' 105000 = 10024 :=
  step c104750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c105250 : Nat.primeCounting' 105250 = 10040 :=
  step c105000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c105500 : Nat.primeCounting' 105500 = 10064 :=
  step c105250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c105750 : Nat.primeCounting' 105750 = 10086 :=
  step c105500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c106000 : Nat.primeCounting' 106000 = 10106 :=
  step c105750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c106250 : Nat.primeCounting' 106250 = 10125 :=
  step c106000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c106500 : Nat.primeCounting' 106500 = 10151 :=
  step c106250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c106750 : Nat.primeCounting' 106750 = 10174 :=
  step c106500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c107000 : Nat.primeCounting' 107000 = 10198 :=
  step c106750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c107250 : Nat.primeCounting' 107250 = 10218 :=
  step c107000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c107500 : Nat.primeCounting' 107500 = 10234 :=
  step c107250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c107750 : Nat.primeCounting' 107750 = 10253 :=
  step c107500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c108000 : Nat.primeCounting' 108000 = 10274 :=
  step c107750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c108250 : Nat.primeCounting' 108250 = 10299 :=
  step c108000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c108500 : Nat.primeCounting' 108500 = 10319 :=
  step c108250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c108750 : Nat.primeCounting' 108750 = 10337 :=
  step c108500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c109000 : Nat.primeCounting' 109000 = 10365 :=
  step c108750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c109250 : Nat.primeCounting' 109250 = 10386 :=
  step c109000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c109500 : Nat.primeCounting' 109500 = 10409 :=
  step c109250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c109750 : Nat.primeCounting' 109750 = 10430 :=
  step c109500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c110000 : Nat.primeCounting' 110000 = 10453 :=
  step c109750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c110250 : Nat.primeCounting' 110250 = 10468 :=
  step c110000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c110500 : Nat.primeCounting' 110500 = 10487 :=
  step c110250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c110750 : Nat.primeCounting' 110750 = 10512 :=
  step c110500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c111000 : Nat.primeCounting' 111000 = 10536 :=
  step c110750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c111250 : Nat.primeCounting' 111250 = 10555 :=
  step c111000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c111500 : Nat.primeCounting' 111500 = 10576 :=
  step c111250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c111750 : Nat.primeCounting' 111750 = 10595 :=
  step c111500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c112000 : Nat.primeCounting' 112000 = 10620 :=
  step c111750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c112250 : Nat.primeCounting' 112250 = 10643 :=
  step c112000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c112500 : Nat.primeCounting' 112500 = 10662 :=
  step c112250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c112750 : Nat.primeCounting' 112750 = 10680 :=
  step c112500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c113000 : Nat.primeCounting' 113000 = 10701 :=
  step c112750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c113250 : Nat.primeCounting' 113250 = 10733 :=
  step c113000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c113500 : Nat.primeCounting' 113500 = 10750 :=
  step c113250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c113750 : Nat.primeCounting' 113750 = 10767 :=
  step c113500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c114000 : Nat.primeCounting' 114000 = 10789 :=
  step c113750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c114218 : Nat.primeCounting' 114218 = 10809 :=
  step c114000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c114250 : Nat.primeCounting' 114250 = 10811 :=
  step c114218 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c114500 : Nat.primeCounting' 114500 = 10830 :=
  step c114250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c114750 : Nat.primeCounting' 114750 = 10851 :=
  step c114500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c115000 : Nat.primeCounting' 115000 = 10871 :=
  step c114750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c115250 : Nat.primeCounting' 115250 = 10893 :=
  step c115000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c115500 : Nat.primeCounting' 115500 = 10913 :=
  step c115250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c115750 : Nat.primeCounting' 115750 = 10933 :=
  step c115500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c116000 : Nat.primeCounting' 116000 = 10964 :=
  step c115750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c116250 : Nat.primeCounting' 116250 = 10983 :=
  step c116000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c116500 : Nat.primeCounting' 116500 = 11004 :=
  step c116250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c116750 : Nat.primeCounting' 116750 = 11023 :=
  step c116500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c117000 : Nat.primeCounting' 117000 = 11045 :=
  step c116750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c117250 : Nat.primeCounting' 117250 = 11066 :=
  step c117000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c117500 : Nat.primeCounting' 117500 = 11086 :=
  step c117250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c117750 : Nat.primeCounting' 117750 = 11108 :=
  step c117500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c118000 : Nat.primeCounting' 118000 = 11135 :=
  step c117750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c118250 : Nat.primeCounting' 118250 = 11154 :=
  step c118000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c118500 : Nat.primeCounting' 118500 = 11174 :=
  step c118250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c118750 : Nat.primeCounting' 118750 = 11194 :=
  step c118500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c119000 : Nat.primeCounting' 119000 = 11214 :=
  step c118750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c119250 : Nat.primeCounting' 119250 = 11237 :=
  step c119000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c119500 : Nat.primeCounting' 119500 = 11252 :=
  step c119250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c119750 : Nat.primeCounting' 119750 = 11277 :=
  step c119500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c120000 : Nat.primeCounting' 120000 = 11301 :=
  step c119750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c120250 : Nat.primeCounting' 120250 = 11323 :=
  step c120000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c120500 : Nat.primeCounting' 120500 = 11339 :=
  step c120250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c120750 : Nat.primeCounting' 120750 = 11364 :=
  step c120500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c121000 : Nat.primeCounting' 121000 = 11389 :=
  step c120750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c121250 : Nat.primeCounting' 121250 = 11408 :=
  step c121000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c121500 : Nat.primeCounting' 121500 = 11434 :=
  step c121250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c121750 : Nat.primeCounting' 121750 = 11457 :=
  step c121500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c122000 : Nat.primeCounting' 122000 = 11475 :=
  step c121750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c122250 : Nat.primeCounting' 122250 = 11499 :=
  step c122000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c122500 : Nat.primeCounting' 122500 = 11522 :=
  step c122250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c122744 : Nat.primeCounting' 122744 = 11542 :=
  step c122500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c122750 : Nat.primeCounting' 122750 = 11542 :=
  step c122744 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c123000 : Nat.primeCounting' 123000 = 11563 :=
  step c122750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c123250 : Nat.primeCounting' 123250 = 11583 :=
  step c123000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c123500 : Nat.primeCounting' 123500 = 11606 :=
  step c123250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c123750 : Nat.primeCounting' 123750 = 11630 :=
  step c123500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c124000 : Nat.primeCounting' 124000 = 11651 :=
  step c123750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c124250 : Nat.primeCounting' 124250 = 11671 :=
  step c124000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c124500 : Nat.primeCounting' 124500 = 11693 :=
  step c124250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c124750 : Nat.primeCounting' 124750 = 11712 :=
  step c124500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c125000 : Nat.primeCounting' 125000 = 11734 :=
  step c124750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c125250 : Nat.primeCounting' 125250 = 11756 :=
  step c125000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c125500 : Nat.primeCounting' 125500 = 11776 :=
  step c125250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c125750 : Nat.primeCounting' 125750 = 11800 :=
  step c125500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c126000 : Nat.primeCounting' 126000 = 11818 :=
  step c125750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c126250 : Nat.primeCounting' 126250 = 11843 :=
  step c126000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c126500 : Nat.primeCounting' 126500 = 11865 :=
  step c126250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c126750 : Nat.primeCounting' 126750 = 11884 :=
  step c126500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c127000 : Nat.primeCounting' 127000 = 11901 :=
  step c126750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c127250 : Nat.primeCounting' 127250 = 11920 :=
  step c127000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c127500 : Nat.primeCounting' 127500 = 11940 :=
  step c127250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c127750 : Nat.primeCounting' 127750 = 11968 :=
  step c127500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c128000 : Nat.primeCounting' 128000 = 11987 :=
  step c127750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c128250 : Nat.primeCounting' 128250 = 12006 :=
  step c128000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c128500 : Nat.primeCounting' 128500 = 12032 :=
  step c128250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c128750 : Nat.primeCounting' 128750 = 12053 :=
  step c128500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c129000 : Nat.primeCounting' 129000 = 12076 :=
  step c128750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c129250 : Nat.primeCounting' 129250 = 12097 :=
  step c129000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c129500 : Nat.primeCounting' 129500 = 12120 :=
  step c129250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c129582 : Nat.primeCounting' 129582 = 12128 :=
  step c129500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c129750 : Nat.primeCounting' 129750 = 12142 :=
  step c129582 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c130000 : Nat.primeCounting' 130000 = 12159 :=
  step c129750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c130250 : Nat.primeCounting' 130250 = 12180 :=
  step c130000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c130500 : Nat.primeCounting' 130500 = 12205 :=
  step c130250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c130750 : Nat.primeCounting' 130750 = 12227 :=
  step c130500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c131000 : Nat.primeCounting' 131000 = 12244 :=
  step c130750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c131250 : Nat.primeCounting' 131250 = 12263 :=
  step c131000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c131500 : Nat.primeCounting' 131500 = 12285 :=
  step c131250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c131750 : Nat.primeCounting' 131750 = 12306 :=
  step c131500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c132000 : Nat.primeCounting' 132000 = 12327 :=
  step c131750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c132250 : Nat.primeCounting' 132250 = 12346 :=
  step c132000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c132500 : Nat.primeCounting' 132500 = 12367 :=
  step c132250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c132750 : Nat.primeCounting' 132750 = 12393 :=
  step c132500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c133000 : Nat.primeCounting' 133000 = 12414 :=
  step c132750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c133250 : Nat.primeCounting' 133250 = 12434 :=
  step c133000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c133500 : Nat.primeCounting' 133500 = 12458 :=
  step c133250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c133750 : Nat.primeCounting' 133750 = 12478 :=
  step c133500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c134000 : Nat.primeCounting' 134000 = 12496 :=
  step c133750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c134250 : Nat.primeCounting' 134250 = 12517 :=
  step c134000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c134500 : Nat.primeCounting' 134500 = 12539 :=
  step c134250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c134750 : Nat.primeCounting' 134750 = 12557 :=
  step c134500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c135000 : Nat.primeCounting' 135000 = 12576 :=
  step c134750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c135250 : Nat.primeCounting' 135250 = 12597 :=
  step c135000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c135500 : Nat.primeCounting' 135500 = 12623 :=
  step c135250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c135750 : Nat.primeCounting' 135750 = 12648 :=
  step c135500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c136000 : Nat.primeCounting' 136000 = 12665 :=
  step c135750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c136250 : Nat.primeCounting' 136250 = 12686 :=
  step c136000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c136500 : Nat.primeCounting' 136500 = 12713 :=
  step c136250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c136750 : Nat.primeCounting' 136750 = 12737 :=
  step c136500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c137000 : Nat.primeCounting' 137000 = 12761 :=
  step c136750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c137250 : Nat.primeCounting' 137250 = 12779 :=
  step c137000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c137500 : Nat.primeCounting' 137500 = 12802 :=
  step c137250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c137750 : Nat.primeCounting' 137750 = 12821 :=
  step c137500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c138000 : Nat.primeCounting' 138000 = 12841 :=
  step c137750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c138250 : Nat.primeCounting' 138250 = 12863 :=
  step c138000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c138500 : Nat.primeCounting' 138500 = 12885 :=
  step c138250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c138518 : Nat.primeCounting' 138518 = 12887 :=
  step c138500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c138750 : Nat.primeCounting' 138750 = 12907 :=
  step c138518 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c139000 : Nat.primeCounting' 139000 = 12926 :=
  step c138750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c139250 : Nat.primeCounting' 139250 = 12941 :=
  step c139000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c139500 : Nat.primeCounting' 139500 = 12967 :=
  step c139250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c139750 : Nat.primeCounting' 139750 = 12988 :=
  step c139500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c140000 : Nat.primeCounting' 140000 = 13010 :=
  step c139750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c140250 : Nat.primeCounting' 140250 = 13029 :=
  step c140000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c140500 : Nat.primeCounting' 140500 = 13051 :=
  step c140250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c140750 : Nat.primeCounting' 140750 = 13075 :=
  step c140500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c141000 : Nat.primeCounting' 141000 = 13097 :=
  step c140750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c141250 : Nat.primeCounting' 141250 = 13117 :=
  step c141000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c141500 : Nat.primeCounting' 141500 = 13138 :=
  step c141250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c141750 : Nat.primeCounting' 141750 = 13162 :=
  step c141500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c142000 : Nat.primeCounting' 142000 = 13184 :=
  step c141750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c142250 : Nat.primeCounting' 142250 = 13208 :=
  step c142000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c142500 : Nat.primeCounting' 142500 = 13222 :=
  step c142250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c142750 : Nat.primeCounting' 142750 = 13243 :=
  step c142500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c143000 : Nat.primeCounting' 143000 = 13266 :=
  step c142750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c143250 : Nat.primeCounting' 143250 = 13280 :=
  step c143000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c143500 : Nat.primeCounting' 143500 = 13299 :=
  step c143250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c143750 : Nat.primeCounting' 143750 = 13324 :=
  step c143500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c144000 : Nat.primeCounting' 144000 = 13343 :=
  step c143750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c144250 : Nat.primeCounting' 144250 = 13360 :=
  step c144000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c144500 : Nat.primeCounting' 144500 = 13382 :=
  step c144250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c144750 : Nat.primeCounting' 144750 = 13401 :=
  step c144500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c145000 : Nat.primeCounting' 145000 = 13422 :=
  step c144750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c145250 : Nat.primeCounting' 145250 = 13440 :=
  step c145000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c145268 : Nat.primeCounting' 145268 = 13443 :=
  step c145250 (by decide)
private theorem s0 : primeSum 0 = 0 := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s6 : primeSum 6 = 10 :=
  sumStep s0 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s12 : primeSum 12 = 28 :=
  sumStep s6 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s18 : primeSum 18 = 58 :=
  sumStep s12 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s20 : primeSum 20 = 77 :=
  sumStep s18 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s30 : primeSum 30 = 129 :=
  sumStep s20 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s42 : primeSum 42 = 238 :=
  sumStep s30 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s48 : primeSum 48 = 328 :=
  sumStep s42 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s54 : primeSum 54 = 381 :=
  sumStep s48 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s62 : primeSum 62 = 501 :=
  sumStep s54 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s68 : primeSum 68 = 568 :=
  sumStep s62 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s74 : primeSum 74 = 712 :=
  sumStep s68 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s80 : primeSum 80 = 791 :=
  sumStep s74 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s84 : primeSum 84 = 874 :=
  sumStep s80 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s90 : primeSum 90 = 963 :=
  sumStep s84 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s98 : primeSum 98 = 1060 :=
  sumStep s90 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s104 : primeSum 104 = 1264 :=
  sumStep s98 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s108 : primeSum 108 = 1371 :=
  sumStep s104 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s110 : primeSum 110 = 1480 :=
  sumStep s108 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s114 : primeSum 114 = 1593 :=
  sumStep s110 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s132 : primeSum 132 = 1851 :=
  sumStep s114 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s140 : primeSum 140 = 2127 :=
  sumStep s132 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s150 : primeSum 150 = 2276 :=
  sumStep s140 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s152 : primeSum 152 = 2427 :=
  sumStep s150 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s164 : primeSum 164 = 2747 :=
  sumStep s152 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s168 : primeSum 168 = 2914 :=
  sumStep s164 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s182 : primeSum 182 = 3447 :=
  sumStep s168 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s194 : primeSum 194 = 3831 :=
  sumStep s182 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s200 : primeSum 200 = 4227 :=
  sumStep s194 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s212 : primeSum 212 = 4438 :=
  sumStep s200 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s228 : primeSum 228 = 4888 :=
  sumStep s212 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s250 : primeSum 250 = 5830 :=
  sumStep s228 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s252 : primeSum 252 = 6081 :=
  sumStep s250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s258 : primeSum 258 = 6338 :=
  sumStep s252 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s270 : primeSum 270 = 6870 :=
  sumStep s258 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s272 : primeSum 272 = 7141 :=
  sumStep s270 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s284 : primeSum 284 = 7982 :=
  sumStep s272 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s294 : primeSum 294 = 8275 :=
  sumStep s284 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s308 : primeSum 308 = 8582 :=
  sumStep s294 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s332 : primeSum 332 = 9854 :=
  sumStep s308 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s348 : primeSum 348 = 10538 :=
  sumStep s332 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s350 : primeSum 350 = 10887 :=
  sumStep s348 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s354 : primeSum 354 = 11240 :=
  sumStep s350 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s360 : primeSum 360 = 11599 :=
  sumStep s354 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s384 : primeSum 384 = 13101 :=
  sumStep s360 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s398 : primeSum 398 = 13887 :=
  sumStep s384 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s432 : primeSum 432 = 15968 :=
  sumStep s398 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s440 : primeSum 440 = 16840 :=
  sumStep s432 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s444 : primeSum 444 = 17283 :=
  sumStep s440 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s462 : primeSum 462 = 18650 :=
  sumStep s444 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s464 : primeSum 464 = 19113 :=
  sumStep s462 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s492 : primeSum 492 = 21037 :=
  sumStep s464 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s500 : primeSum 500 = 21536 :=
  sumStep s492 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s510 : primeSum 510 = 22548 :=
  sumStep s500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s524 : primeSum 524 = 23592 :=
  sumStep s510 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s572 : primeSum 572 = 26940 :=
  sumStep s524 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s588 : primeSum 588 = 28104 :=
  sumStep s572 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s600 : primeSum 600 = 29296 :=
  sumStep s588 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s642 : primeSum 642 = 33625 :=
  sumStep s600 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s644 : primeSum 644 = 34268 :=
  sumStep s642 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s660 : primeSum 660 = 36227 :=
  sumStep s644 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s692 : primeSum 692 = 39612 :=
  sumStep s660 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s702 : primeSum 702 = 40313 :=
  sumStep s692 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s728 : primeSum 728 = 42468 :=
  sumStep s702 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s750 : primeSum 750 = 44683 :=
  sumStep s728 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s758 : primeSum 758 = 46191 :=
  sumStep s750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s798 : primeSum 798 = 50078 :=
  sumStep s758 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s810 : primeSum 810 = 50887 :=
  sumStep s798 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s822 : primeSum 822 = 52519 :=
  sumStep s810 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s824 : primeSum 824 = 53342 :=
  sumStep s822 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s828 : primeSum 828 = 54169 :=
  sumStep s824 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s830 : primeSum 830 = 54998 :=
  sumStep s828 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s878 : primeSum 878 = 60146 :=
  sumStep s830 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s942 : primeSum 942 = 68341 :=
  sumStep s878 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s948 : primeSum 948 = 69288 :=
  sumStep s942 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s972 : primeSum 972 = 72179 :=
  sumStep s948 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s984 : primeSum 984 = 74139 :=
  sumStep s972 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s992 : primeSum 992 = 75130 :=
  sumStep s984 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s998 : primeSum 998 = 76127 :=
  sumStep s992 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1000 : primeSum 1000 = 76127 :=
  sumStep s998 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1010 : primeSum 1010 = 77136 :=
  sumStep s1000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1020 : primeSum 1020 = 79168 :=
  sumStep s1010 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1032 : primeSum 1032 = 81220 :=
  sumStep s1020 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1034 : primeSum 1034 = 82253 :=
  sumStep s1032 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1040 : primeSum 1040 = 83292 :=
  sumStep s1034 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1052 : primeSum 1052 = 85392 :=
  sumStep s1040 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1070 : primeSum 1070 = 88585 :=
  sumStep s1052 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1088 : primeSum 1088 = 89672 :=
  sumStep s1070 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1098 : primeSum 1098 = 92953 :=
  sumStep s1088 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1110 : primeSum 1110 = 95165 :=
  sumStep s1098 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1118 : primeSum 1118 = 96282 :=
  sumStep s1110 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1130 : primeSum 1130 = 98534 :=
  sumStep s1118 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1182 : primeSum 1182 = 104353 :=
  sumStep s1130 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1188 : primeSum 1188 = 105540 :=
  sumStep s1182 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1194 : primeSum 1194 = 106733 :=
  sumStep s1188 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1218 : primeSum 1218 = 110364 :=
  sumStep s1194 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1224 : primeSum 1224 = 111587 :=
  sumStep s1218 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1230 : primeSum 1230 = 112816 :=
  sumStep s1224 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1232 : primeSum 1232 = 114047 :=
  sumStep s1230 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1238 : primeSum 1238 = 115284 :=
  sumStep s1232 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1250 : primeSum 1250 = 116533 :=
  sumStep s1238 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1260 : primeSum 1260 = 117792 :=
  sumStep s1250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1280 : primeSum 1280 = 120348 :=
  sumStep s1260 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1290 : primeSum 1290 = 122920 :=
  sumStep s1280 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1292 : primeSum 1292 = 124211 :=
  sumStep s1290 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1302 : primeSum 1302 = 126809 :=
  sumStep s1292 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1304 : primeSum 1304 = 128112 :=
  sumStep s1302 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1362 : primeSum 1362 = 134747 :=
  sumStep s1304 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1382 : primeSum 1382 = 138868 :=
  sumStep s1362 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1448 : primeSum 1448 = 150274 :=
  sumStep s1382 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1454 : primeSum 1454 = 153178 :=
  sumStep s1448 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1482 : primeSum 1482 = 157589 :=
  sumStep s1454 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1490 : primeSum 1490 = 162048 :=
  sumStep s1482 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1500 : primeSum 1500 = 165040 :=
  sumStep s1490 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1512 : primeSum 1512 = 166551 :=
  sumStep s1500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1598 : primeSum 1598 = 183706 :=
  sumStep s1512 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1602 : primeSum 1602 = 185307 :=
  sumStep s1598 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1628 : primeSum 1628 = 195003 :=
  sumStep s1602 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1638 : primeSum 1638 = 196640 :=
  sumStep s1628 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1658 : primeSum 1658 = 198297 :=
  sumStep s1638 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1668 : primeSum 1668 = 201627 :=
  sumStep s1658 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1694 : primeSum 1694 = 204989 :=
  sumStep s1668 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1700 : primeSum 1700 = 208385 :=
  sumStep s1694 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1710 : primeSum 1710 = 210094 :=
  sumStep s1700 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1722 : primeSum 1722 = 211815 :=
  sumStep s1710 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1742 : primeSum 1742 = 217012 :=
  sumStep s1722 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1748 : primeSum 1748 = 218759 :=
  sumStep s1742 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1750 : primeSum 1750 = 218759 :=
  sumStep s1748 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1754 : primeSum 1754 = 220512 :=
  sumStep s1750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1790 : primeSum 1790 = 229407 :=
  sumStep s1754 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1812 : primeSum 1812 = 233019 :=
  sumStep s1790 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1874 : primeSum 1874 = 245992 :=
  sumStep s1812 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1880 : primeSum 1880 = 249748 :=
  sumStep s1874 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1890 : primeSum 1890 = 251637 :=
  sumStep s1880 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1908 : primeSum 1908 = 255445 :=
  sumStep s1890 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1914 : primeSum 1914 = 257358 :=
  sumStep s1908 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1934 : primeSum 1934 = 261222 :=
  sumStep s1914 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s1994 : primeSum 1994 = 273054 :=
  sumStep s1934 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s2000 : primeSum 2000 = 277050 :=
  sumStep s1994 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s2028 : primeSum 2028 = 285108 :=
  sumStep s2000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s2054 : primeSum 2054 = 291229 :=
  sumStep s2028 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s2070 : primeSum 2070 = 295361 :=
  sumStep s2054 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s2090 : primeSum 2090 = 303701 :=
  sumStep s2070 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s2130 : primeSum 2130 = 312153 :=
  sumStep s2090 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s2138 : primeSum 2138 = 316421 :=
  sumStep s2130 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s2142 : primeSum 2142 = 318562 :=
  sumStep s2138 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s2154 : primeSum 2154 = 322858 :=
  sumStep s2142 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s2180 : primeSum 2180 = 327198 :=
  sumStep s2154 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s2250 : primeSum 2250 = 342761 :=
  sumStep s2180 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s2268 : primeSum 2268 = 347279 :=
  sumStep s2250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s2340 : primeSum 2340 = 370271 :=
  sumStep s2268 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s2384 : primeSum 2384 = 389179 :=
  sumStep s2340 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s2400 : primeSum 2400 = 396360 :=
  sumStep s2384 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s2500 : primeSum 2500 = 420812 :=
  sumStep s2400 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s2544 : primeSum 2544 = 433449 :=
  sumStep s2500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s2550 : primeSum 2550 = 435998 :=
  sumStep s2544 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s2580 : primeSum 2580 = 443685 :=
  sumStep s2550 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s2658 : primeSum 2658 = 464653 :=
  sumStep s2580 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s2664 : primeSum 2664 = 469975 :=
  sumStep s2658 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s2684 : primeSum 2684 = 478006 :=
  sumStep s2664 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s2750 : primeSum 2750 = 510574 :=
  sumStep s2684 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s2754 : primeSum 2754 = 513327 :=
  sumStep s2750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s2768 : primeSum 2768 = 516094 :=
  sumStep s2754 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s2798 : primeSum 2798 = 527248 :=
  sumStep s2768 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s2820 : primeSum 2820 = 535671 :=
  sumStep s2798 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s2918 : primeSum 2918 = 570145 :=
  sumStep s2820 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s2940 : primeSum 2940 = 576011 :=
  sumStep s2918 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s3000 : primeSum 3000 = 593823 :=
  sumStep s2940 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s3002 : primeSum 3002 = 596824 :=
  sumStep s3000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s3122 : primeSum 3122 = 639732 :=
  sumStep s3002 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s3168 : primeSum 3168 = 649199 :=
  sumStep s3122 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s3188 : primeSum 3188 = 658736 :=
  sumStep s3168 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s3210 : primeSum 3210 = 668339 :=
  sumStep s3188 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s3218 : primeSum 3218 = 671556 :=
  sumStep s3210 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s3250 : primeSum 3250 = 678006 :=
  sumStep s3218 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s3300 : primeSum 3300 = 697596 :=
  sumStep s3250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s3314 : primeSum 3314 = 707517 :=
  sumStep s3300 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s3348 : primeSum 3348 = 727509 :=
  sumStep s3314 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s3360 : primeSum 3360 = 730868 :=
  sumStep s3348 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s3362 : primeSum 3362 = 734229 :=
  sumStep s3360 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s3450 : primeSum 3450 = 761455 :=
  sumStep s3362 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s3500 : primeSum 3500 = 785762 :=
  sumStep s3450 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s3542 : primeSum 3542 = 810459 :=
  sumStep s3500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s3548 : primeSum 3548 = 814006 :=
  sumStep s3542 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s3572 : primeSum 3572 = 824693 :=
  sumStep s3548 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s3582 : primeSum 3582 = 828274 :=
  sumStep s3572 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s3614 : primeSum 3614 = 842670 :=
  sumStep s3582 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s3644 : primeSum 3644 = 860821 :=
  sumStep s3614 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s3660 : primeSum 3660 = 864480 :=
  sumStep s3644 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s3710 : primeSum 3710 = 890299 :=
  sumStep s3660 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s3720 : primeSum 3720 = 894018 :=
  sumStep s3710 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s3734 : primeSum 3734 = 901478 :=
  sumStep s3720 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s3750 : primeSum 3750 = 905217 :=
  sumStep s3734 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s3798 : primeSum 3798 = 927883 :=
  sumStep s3750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s3908 : primeSum 3908 = 974131 :=
  sumStep s3798 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s3930 : primeSum 3930 = 993730 :=
  sumStep s3908 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s3990 : primeSum 3990 = 1013507 :=
  sumStep s3930 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s4000 : primeSum 4000 = 1013507 :=
  sumStep s3990 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s4020 : primeSum 4020 = 1033550 :=
  sumStep s4000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s4028 : primeSum 4028 = 1041598 :=
  sumStep s4020 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s4052 : primeSum 4052 = 1049698 :=
  sumStep s4028 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s4094 : primeSum 4094 = 1070091 :=
  sumStep s4052 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s4202 : primeSum 4202 = 1115676 :=
  sumStep s4094 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s4250 : primeSum 4250 = 1145267 :=
  sumStep s4202 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s4298 : primeSum 4298 = 1179453 :=
  sumStep s4250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s4350 : primeSum 4350 = 1196805 :=
  sumStep s4298 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s4500 : primeSum 4500 = 1267655 :=
  sumStep s4350 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s4508 : primeSum 4508 = 1272162 :=
  sumStep s4500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s4520 : primeSum 4520 = 1285711 :=
  sumStep s4508 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s4664 : primeSum 4664 = 1363992 :=
  sumStep s4520 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s4722 : primeSum 4722 = 1387459 :=
  sumStep s4664 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s4750 : primeSum 4750 = 1401644 :=
  sumStep s4722 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s4814 : primeSum 4814 = 1444719 :=
  sumStep s4750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s4862 : primeSum 4862 = 1459228 :=
  sumStep s4814 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s4904 : primeSum 4904 = 1478768 :=
  sumStep s4862 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s4952 : primeSum 4952 = 1513291 :=
  sumStep s4904 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s4958 : primeSum 4958 = 1518248 :=
  sumStep s4952 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s4988 : primeSum 4988 = 1538144 :=
  sumStep s4958 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s5000 : primeSum 5000 = 1548136 :=
  sumStep s4988 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s5022 : primeSum 5022 = 1568180 :=
  sumStep s5000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s5190 : primeSum 5190 = 1660142 :=
  sumStep s5022 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s5232 : primeSum 5232 = 1681006 :=
  sumStep s5190 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s5250 : primeSum 5250 = 1691476 :=
  sumStep s5232 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s5348 : primeSum 5348 = 1744482 :=
  sumStep s5250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s5408 : primeSum 5408 = 1776800 :=
  sumStep s5348 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s5438 : primeSum 5438 = 1803917 :=
  sumStep s5408 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s5500 : primeSum 5500 = 1842160 :=
  sumStep s5438 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s5652 : primeSum 5652 = 1942404 :=
  sumStep s5500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s5738 : primeSum 5738 = 2004973 :=
  sumStep s5652 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s5744 : primeSum 5744 = 2016457 :=
  sumStep s5738 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s5750 : primeSum 5750 = 2022206 :=
  sumStep s5744 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s5802 : primeSum 5802 = 2045360 :=
  sumStep s5750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s5882 : primeSum 5882 = 2127224 :=
  sumStep s5802 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s5982 : primeSum 5982 = 2168747 :=
  sumStep s5882 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s6000 : primeSum 6000 = 2174734 :=
  sumStep s5982 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s6068 : primeSum 6068 = 2223028 :=
  sumStep s6000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s6092 : primeSum 6092 = 2247360 :=
  sumStep s6068 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s6144 : primeSum 6144 = 2284102 :=
  sumStep s6092 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s6198 : primeSum 6198 = 2308786 :=
  sumStep s6144 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s6218 : primeSum 6218 = 2333616 :=
  sumStep s6198 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s6250 : primeSum 6250 = 2352313 :=
  sumStep s6218 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s6258 : primeSum 6258 = 2358570 :=
  sumStep s6250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s6318 : primeSum 6318 = 2415165 :=
  sumStep s6258 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s6380 : primeSum 6380 = 2478689 :=
  sumStep s6318 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s6500 : primeSum 6500 = 2543137 :=
  sumStep s6380 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s6522 : primeSum 6522 = 2549658 :=
  sumStep s6500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s6552 : primeSum 6552 = 2569285 :=
  sumStep s6522 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s6600 : primeSum 6600 = 2615298 :=
  sumStep s6552 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s6680 : primeSum 6680 = 2668486 :=
  sumStep s6600 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s6692 : primeSum 6692 = 2681866 :=
  sumStep s6680 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s6750 : primeSum 6750 = 2722168 :=
  sumStep s6692 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s6842 : primeSum 6842 = 2803792 :=
  sumStep s6750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s6884 : primeSum 6884 = 2838135 :=
  sumStep s6842 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s6984 : primeSum 6984 = 2921483 :=
  sumStep s6884 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s7000 : primeSum 7000 = 2935471 :=
  sumStep s6984 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s7014 : primeSum 7014 = 2949485 :=
  sumStep s7000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s7128 : primeSum 7128 = 3027278 :=
  sumStep s7014 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s7250 : primeSum 7250 = 3128080 :=
  sumStep s7128 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s7370 : primeSum 7370 = 3208583 :=
  sumStep s7250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s7412 : primeSum 7412 = 3223387 :=
  sumStep s7370 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s7482 : primeSum 7482 = 3275562 :=
  sumStep s7412 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s7500 : primeSum 7500 = 3298037 :=
  sumStep s7482 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s7640 : primeSum 7640 = 3441790 :=
  sumStep s7500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s7704 : primeSum 7704 = 3510885 :=
  sumStep s7640 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s7750 : primeSum 7750 = 3541793 :=
  sumStep s7704 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s7790 : primeSum 7790 = 3572851 :=
  sumStep s7750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s7794 : primeSum 7794 = 3580644 :=
  sumStep s7790 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s7878 : primeSum 7878 = 3643424 :=
  sumStep s7794 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s7902 : primeSum 7902 = 3667087 :=
  sumStep s7878 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s7938 : primeSum 7938 = 3706710 :=
  sumStep s7902 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s8000 : primeSum 8000 = 3738566 :=
  sumStep s7938 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s8082 : primeSum 8082 = 3802904 :=
  sumStep s8000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s8148 : primeSum 8148 = 3867772 :=
  sumStep s8082 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s8222 : primeSum 8222 = 3933290 :=
  sumStep s8148 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s8234 : primeSum 8234 = 3949754 :=
  sumStep s8222 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s8250 : primeSum 8250 = 3966234 :=
  sumStep s8234 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s8292 : primeSum 8292 = 4007617 :=
  sumStep s8250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s8312 : primeSum 8312 = 4032518 :=
  sumStep s8292 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s8364 : primeSum 8364 = 4065880 :=
  sumStep s8312 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s8388 : primeSum 8388 = 4091013 :=
  sumStep s8364 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s8444 : primeSum 8444 = 4141547 :=
  sumStep s8388 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s8500 : primeSum 8500 = 4166922 :=
  sumStep s8444 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s8528 : primeSum 8528 = 4200984 :=
  sumStep s8500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s8564 : primeSum 8564 = 4235166 :=
  sumStep s8528 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s8748 : primeSum 8748 = 4443158 :=
  sumStep s8564 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s8750 : primeSum 8750 = 4443158 :=
  sumStep s8748 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s9000 : primeSum 9000 = 4673790 :=
  sumStep s8750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s9014 : primeSum 9014 = 4709822 :=
  sumStep s9000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s9068 : primeSum 9068 = 4764110 :=
  sumStep s9014 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s9152 : primeSum 9152 = 4827961 :=
  sumStep s9068 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s9250 : primeSum 9250 = 4938359 :=
  sumStep s9152 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s9312 : primeSum 9312 = 4994061 :=
  sumStep s9250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s9342 : primeSum 9342 = 5031381 :=
  sumStep s9312 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s9372 : primeSum 9372 = 5059444 :=
  sumStep s9342 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s9392 : primeSum 9392 = 5078212 :=
  sumStep s9372 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s9404 : primeSum 9404 = 5097012 :=
  sumStep s9392 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s9420 : primeSum 9420 = 5115844 :=
  sumStep s9404 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s9500 : primeSum 9500 = 5229336 :=
  sumStep s9420 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s9614 : primeSum 9614 = 5315339 :=
  sumStep s9500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s9740 : primeSum 9740 = 5460448 :=
  sumStep s9614 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s9750 : primeSum 9750 = 5479940 :=
  sumStep s9740 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s9818 : primeSum 9818 = 5558266 :=
  sumStep s9750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s9834 : primeSum 9834 = 5577928 :=
  sumStep s9818 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s10000 : primeSum 10000 = 5736396 :=
  sumStep s9834 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s10070 : primeSum 10070 = 5806685 :=
  sumStep s10000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s10142 : primeSum 10142 = 5897674 :=
  sumStep s10070 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s10250 : primeSum 10250 = 6009791 :=
  sumStep s10142 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s10260 : primeSum 10260 = 6030303 :=
  sumStep s10250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s10338 : primeSum 10338 = 6143642 :=
  sumStep s10260 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s10500 : primeSum 10500 = 6300085 :=
  sumStep s10338 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s10502 : primeSum 10502 = 6310586 :=
  sumStep s10500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s10568 : primeSum 10568 = 6363285 :=
  sumStep s10502 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s10614 : primeSum 10614 = 6416292 :=
  sumStep s10568 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s10668 : primeSum 10668 = 6490827 :=
  sumStep s10614 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s10750 : primeSum 10750 = 6576549 :=
  sumStep s10668 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s10772 : primeSum 10772 = 6598073 :=
  sumStep s10750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s10800 : primeSum 10800 = 6630442 :=
  sumStep s10772 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s11000 : primeSum 11000 = 6848586 :=
  sumStep s10800 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s11058 : primeSum 11058 = 6892720 :=
  sumStep s11000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s11070 : primeSum 11070 = 6914848 :=
  sumStep s11058 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s11250 : primeSum 11250 = 7115544 :=
  sumStep s11070 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s11252 : primeSum 11252 = 7126795 :=
  sumStep s11250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s11384 : primeSum 11384 = 7285185 :=
  sumStep s11252 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s11412 : primeSum 11412 = 7319388 :=
  sumStep s11384 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s11500 : primeSum 11500 = 7434036 :=
  sumStep s11412 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s11550 : primeSum 11550 = 7480134 :=
  sumStep s11500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s11750 : primeSum 11750 = 7689926 :=
  sumStep s11550 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s11780 : primeSum 11780 = 7713482 :=
  sumStep s11750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s11904 : primeSum 11904 = 7891043 :=
  sumStep s11780 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s11924 : primeSum 11924 = 7914875 :=
  sumStep s11904 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s11940 : primeSum 11940 = 7950674 :=
  sumStep s11924 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s12000 : primeSum 12000 = 8034435 :=
  sumStep s11940 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s12044 : primeSum 12044 = 8094574 :=
  sumStep s12000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s12250 : primeSum 12250 = 8337504 :=
  sumStep s12044 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s12302 : primeSum 12302 = 8435688 :=
  sumStep s12250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s12348 : primeSum 12348 = 8485030 :=
  sumStep s12302 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s12410 : primeSum 12410 = 8559360 :=
  sumStep s12348 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s12422 : primeSum 12422 = 8584194 :=
  sumStep s12410 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s12434 : primeSum 12434 = 8596627 :=
  sumStep s12422 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s12500 : primeSum 12500 = 8696399 :=
  sumStep s12434 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s12504 : primeSum 12504 = 8708902 :=
  sumStep s12500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s12548 : primeSum 12548 = 8784084 :=
  sumStep s12504 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s12672 : primeSum 12672 = 8973307 :=
  sumStep s12548 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s12698 : primeSum 12698 = 8998693 :=
  sumStep s12672 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s12714 : primeSum 12714 = 9024109 :=
  sumStep s12698 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s12750 : primeSum 12750 = 9062312 :=
  sumStep s12714 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s12810 : primeSum 12810 = 9139012 :=
  sumStep s12750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s12968 : primeSum 12968 = 9358257 :=
  sumStep s12810 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s13000 : primeSum 13000 = 9397192 :=
  sumStep s12968 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s13034 : primeSum 13034 = 9462245 :=
  sumStep s13000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s13050 : primeSum 13050 = 9501374 :=
  sumStep s13034 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s13164 : primeSum 13164 = 9645709 :=
  sumStep s13050 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s13250 : primeSum 13250 = 9764582 :=
  sumStep s13164 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s13314 : primeSum 13314 = 9844318 :=
  sumStep s13250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s13500 : primeSum 13500 = 10099189 :=
  sumStep s13314 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s13670 : primeSum 13670 = 10289457 :=
  sumStep s13500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s13750 : primeSum 13750 = 10440178 :=
  sumStep s13670 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s14000 : primeSum 14000 = 10814591 :=
  sumStep s13750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s14010 : primeSum 14010 = 10828600 :=
  sumStep s14000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s14244 : primeSum 14244 = 11111032 :=
  sumStep s14010 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s14250 : primeSum 14250 = 11125281 :=
  sumStep s14244 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s14304 : primeSum 14304 = 11182409 :=
  sumStep s14250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s14500 : primeSum 14500 = 11470467 :=
  sumStep s14304 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s14732 : primeSum 14732 = 11850461 :=
  sumStep s14500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s14750 : primeSum 14750 = 11894686 :=
  sumStep s14732 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s15000 : primeSum 15000 = 12295969 :=
  sumStep s14750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s15078 : primeSum 15078 = 12401294 :=
  sumStep s15000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s15250 : primeSum 15250 = 12674184 :=
  sumStep s15078 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s15332 : primeSum 15332 = 12872997 :=
  sumStep s15250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s15500 : primeSum 15500 = 13150555 :=
  sumStep s15332 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s15512 : primeSum 15512 = 13166066 :=
  sumStep s15500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s15602 : primeSum 15602 = 13290578 :=
  sumStep s15512 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s15648 : primeSum 15648 = 13384364 :=
  sumStep s15602 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s15650 : primeSum 15650 = 13400013 :=
  sumStep s15648 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s15750 : primeSum 15750 = 13572790 :=
  sumStep s15650 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s16000 : primeSum 16000 = 13969505 :=
  sumStep s15750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s16140 : primeSum 16140 = 14226691 :=
  sumStep s16000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s16250 : primeSum 16250 = 14388733 :=
  sumStep s16140 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s16362 : primeSum 16362 = 14535528 :=
  sumStep s16250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s16448 : primeSum 16448 = 14683197 :=
  sumStep s16362 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s16452 : primeSum 16452 = 14699648 :=
  sumStep s16448 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s16500 : primeSum 16500 = 14782039 :=
  sumStep s16452 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s16562 : primeSum 16562 = 14864748 :=
  sumStep s16500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s16650 : primeSum 16650 = 14997630 :=
  sumStep s16562 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s16662 : primeSum 16662 = 15047599 :=
  sumStep s16650 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s16750 : primeSum 16750 = 15181275 :=
  sumStep s16662 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s16832 : primeSum 16832 = 15298878 :=
  sumStep s16750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s16938 : primeSum 16938 = 15484763 :=
  sumStep s16832 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s17000 : primeSum 17000 = 15586609 :=
  sumStep s16938 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s17108 : primeSum 17108 = 15791247 :=
  sumStep s17000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s17240 : primeSum 17240 = 16014602 :=
  sumStep s17108 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s17250 : primeSum 17250 = 16014602 :=
  sumStep s17240 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s17468 : primeSum 17468 = 16414047 :=
  sumStep s17250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s17490 : primeSum 17490 = 16483967 :=
  sumStep s17468 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s17500 : primeSum 17500 = 16518955 :=
  sumStep s17490 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s17714 : primeSum 17714 = 16871199 :=
  sumStep s17500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s17750 : primeSum 17750 = 16942161 :=
  sumStep s17714 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s17808 : primeSum 17808 = 17031092 :=
  sumStep s17750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s17940 : primeSum 17940 = 17281516 :=
  sumStep s17808 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s18000 : primeSum 18000 = 17407337 :=
  sumStep s17940 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s18044 : primeSum 18044 = 17461434 :=
  sumStep s18000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s18128 : primeSum 18128 = 17642280 :=
  sumStep s18044 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s18250 : primeSum 18250 = 17878689 :=
  sumStep s18128 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s18458 : primeSum 18458 = 18337528 :=
  sumStep s18250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s18500 : primeSum 18500 = 18392963 :=
  sumStep s18458 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s18618 : primeSum 18618 = 18597040 :=
  sumStep s18500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s18750 : primeSum 18750 = 18802735 :=
  sumStep s18618 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s18900 : primeSum 18900 = 18990911 :=
  sumStep s18750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s18914 : primeSum 18914 = 19028735 :=
  sumStep s18900 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s19000 : primeSum 19000 = 19142429 :=
  sumStep s18914 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s19088 : primeSum 19088 = 19351960 :=
  sumStep s19000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s19214 : primeSum 19214 = 19543676 :=
  sumStep s19088 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s19250 : primeSum 19250 = 19620612 :=
  sumStep s19214 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s19302 : primeSum 19302 = 19717001 :=
  sumStep s19250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s19404 : primeSum 19404 = 19891276 :=
  sumStep s19302 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s19500 : primeSum 19500 = 20183023 :=
  sumStep s19404 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s19610 : primeSum 19610 = 20437298 :=
  sumStep s19500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s19750 : primeSum 19750 = 20614615 :=
  sumStep s19610 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s19854 : primeSum 19854 = 20852181 :=
  sumStep s19750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s20000 : primeSum 20000 = 21171191 :=
  sumStep s19854 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s20250 : primeSum 20250 = 21714552 :=
  sumStep s20000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s20270 : primeSum 20270 = 21755082 :=
  sumStep s20250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s20354 : primeSum 20354 = 21917690 :=
  sumStep s20270 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s20358 : primeSum 20358 = 21938047 :=
  sumStep s20354 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s20394 : primeSum 20394 = 22019557 :=
  sumStep s20358 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s20500 : primeSum 20500 = 22203528 :=
  sumStep s20394 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s20550 : primeSum 20550 = 22326690 :=
  sumStep s20500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s20682 : primeSum 20682 = 22532858 :=
  sumStep s20550 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s20720 : primeSum 20720 = 22615694 :=
  sumStep s20682 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s20750 : primeSum 20750 = 22698664 :=
  sumStep s20720 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s21000 : primeSum 21000 = 23178791 :=
  sumStep s20750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s21012 : primeSum 21012 = 23220803 :=
  sumStep s21000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s21024 : primeSum 21024 = 23304875 :=
  sumStep s21012 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s21032 : primeSum 21032 = 23325906 :=
  sumStep s21024 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s21180 : primeSum 21180 = 23621610 :=
  sumStep s21032 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s21250 : primeSum 21250 = 23770087 :=
  sumStep s21180 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s21284 : primeSum 21284 = 23833916 :=
  sumStep s21250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s21500 : primeSum 21500 = 24283381 :=
  sumStep s21284 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s21564 : primeSum 21564 = 24455653 :=
  sumStep s21500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s21750 : primeSum 21750 = 24866946 :=
  sumStep s21564 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s21768 : primeSum 21768 = 24932221 :=
  sumStep s21750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s21800 : primeSum 21800 = 24997580 :=
  sumStep s21768 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s21962 : primeSum 21962 = 25347600 :=
  sumStep s21800 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s22000 : primeSum 22000 = 25413565 :=
  sumStep s21962 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s22112 : primeSum 22112 = 25744452 :=
  sumStep s22000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s22134 : primeSum 22134 = 25810837 :=
  sumStep s22112 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s22250 : primeSum 22250 = 26010482 :=
  sumStep s22134 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s22500 : primeSum 22500 = 26547238 :=
  sumStep s22250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s22640 : primeSum 22640 = 26863254 :=
  sumStep s22500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s22750 : primeSum 22750 = 27158337 :=
  sumStep s22640 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s22752 : primeSum 22752 = 27181088 :=
  sumStep s22750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s23000 : primeSum 23000 = 27661459 :=
  sumStep s22752 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s23030 : primeSum 23030 = 27799567 :=
  sumStep s23000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s23118 : primeSum 23118 = 28053334 :=
  sumStep s23030 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s23132 : primeSum 23132 = 28076465 :=
  sumStep s23118 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s23168 : primeSum 23168 = 28145934 :=
  sumStep s23132 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s23228 : primeSum 23228 = 28308333 :=
  sumStep s23168 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s23250 : primeSum 23250 = 28308333 :=
  sumStep s23228 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s23500 : primeSum 23500 = 28798864 :=
  sumStep s23250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s23670 : primeSum 23670 = 29270606 :=
  sumStep s23500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s23750 : primeSum 23750 = 29460280 :=
  sumStep s23670 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s23912 : primeSum 23912 = 29937024 :=
  sumStep s23750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s24000 : primeSum 24000 = 30104749 :=
  sumStep s23912 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s24250 : primeSum 24250 = 30828241 :=
  sumStep s24000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s24330 : primeSum 24330 = 30925419 :=
  sumStep s24250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s24414 : primeSum 24414 = 31120449 :=
  sumStep s24330 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s24470 : primeSum 24470 = 31242640 :=
  sumStep s24414 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s24500 : primeSum 24500 = 31316093 :=
  sumStep s24470 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s24684 : primeSum 24684 = 31684996 :=
  sumStep s24500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s24750 : primeSum 24750 = 31808575 :=
  sumStep s24684 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s25000 : primeSum 25000 = 32405717 :=
  sumStep s24750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s25118 : primeSum 25118 = 32656373 :=
  sumStep s25000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s25154 : primeSum 25154 = 32756921 :=
  sumStep s25118 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s25250 : primeSum 25250 = 33008971 :=
  sumStep s25154 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s25448 : primeSum 25448 = 33490674 :=
  sumStep s25250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s25454 : primeSum 25454 = 33516127 :=
  sumStep s25448 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s25500 : primeSum 25500 = 33617987 :=
  sumStep s25454 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s25602 : primeSum 25602 = 33848078 :=
  sumStep s25500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s25658 : primeSum 25658 = 34027483 :=
  sumStep s25602 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s25750 : primeSum 25750 = 34258836 :=
  sumStep s25658 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s26000 : primeSum 26000 = 34905885 :=
  sumStep s25750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s26042 : primeSum 26042 = 35035996 :=
  sumStep s26000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s26108 : primeSum 26108 = 35140338 :=
  sumStep s26042 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s26250 : primeSum 26250 = 35532981 :=
  sumStep s26108 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s26450 : primeSum 26450 = 36112717 :=
  sumStep s26250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s26500 : primeSum 26500 = 36218641 :=
  sumStep s26450 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s26634 : primeSum 26634 = 36484333 :=
  sumStep s26500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s26750 : primeSum 26750 = 36911495 :=
  sumStep s26634 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s26778 : primeSum 26778 = 36965031 :=
  sumStep s26750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s26988 : primeSum 26988 = 37556567 :=
  sumStep s26778 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s27000 : primeSum 27000 = 37583560 :=
  sumStep s26988 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s27240 : primeSum 27240 = 38125696 :=
  sumStep s27000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s27250 : primeSum 27250 = 38152937 :=
  sumStep s27240 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s27408 : primeSum 27408 = 38508058 :=
  sumStep s27250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s27500 : primeSum 27500 = 38755115 :=
  sumStep s27408 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s27750 : primeSum 27750 = 39390786 :=
  sumStep s27500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s27794 : primeSum 27794 = 39585203 :=
  sumStep s27750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s28000 : primeSum 28000 = 40170984 :=
  sumStep s27794 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s28028 : primeSum 28028 = 40255031 :=
  sumStep s28000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s28182 : primeSum 28182 = 40648441 :=
  sumStep s28028 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s28230 : primeSum 28230 = 40789484 :=
  sumStep s28182 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s28250 : primeSum 28250 = 40789484 :=
  sumStep s28230 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s28412 : primeSum 28412 = 41214547 :=
  sumStep s28250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s28440 : primeSum 28440 = 41299848 :=
  sumStep s28412 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s28500 : primeSum 28500 = 41442227 :=
  sumStep s28440 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s28750 : primeSum 28750 = 42300801 :=
  sumStep s28500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s28808 : primeSum 28808 = 42502224 :=
  sumStep s28750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s29000 : primeSum 29000 = 42964490 :=
  sumStep s28808 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s29148 : primeSum 29148 = 43400587 :=
  sumStep s29000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s29210 : primeSum 29210 = 43634067 :=
  sumStep s29148 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s29222 : primeSum 29222 = 43663288 :=
  sumStep s29210 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s29250 : primeSum 29250 = 43721762 :=
  sumStep s29222 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s29474 : primeSum 29474 = 44397217 :=
  sumStep s29250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s29500 : primeSum 29500 = 44426700 :=
  sumStep s29474 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s29684 : primeSum 29684 = 44959472 :=
  sumStep s29500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s29750 : primeSum 29750 = 45048653 :=
  sumStep s29684 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s30000 : primeSum 30000 = 45675864 :=
  sumStep s29750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s30048 : primeSum 30048 = 45795964 :=
  sumStep s30000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s30250 : primeSum 30250 = 46428997 :=
  sumStep s30048 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s30500 : primeSum 30500 = 47127566 :=
  sumStep s30250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s30750 : primeSum 30750 = 47801304 :=
  sumStep s30500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s30854 : primeSum 30854 = 48171020 :=
  sumStep s30750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s31000 : primeSum 31000 = 48572993 :=
  sumStep s30854 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s31152 : primeSum 31152 = 49039212 :=
  sumStep s31000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s31250 : primeSum 31250 = 49444853 :=
  sumStep s31152 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s31268 : primeSum 31268 = 49538632 :=
  sumStep s31250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s31500 : primeSum 31500 = 50103344 :=
  sumStep s31268 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s31568 : primeSum 31568 = 50355614 :=
  sumStep s31500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s31602 : primeSum 31602 = 50450371 :=
  sumStep s31568 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s31750 : primeSum 31750 = 50893911 :=
  sumStep s31602 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s32000 : primeSum 32000 = 51467585 :=
  sumStep s31750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s32084 : primeSum 32084 = 51820112 :=
  sumStep s32000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s32250 : primeSum 32250 = 52302601 :=
  sumStep s32084 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s32354 : primeSum 32354 = 52690243 :=
  sumStep s32250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s32370 : primeSum 32370 = 52787334 :=
  sumStep s32354 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s32500 : primeSum 32500 = 53241358 :=
  sumStep s32370 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s32604 : primeSum 32604 = 53632004 :=
  sumStep s32500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s32750 : primeSum 32750 = 54056763 :=
  sumStep s32604 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s32790 : primeSum 32790 = 54187885 :=
  sumStep s32750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s33000 : primeSum 33000 = 54911797 :=
  sumStep s32790 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s33250 : primeSum 33250 = 55706753 :=
  sumStep s33000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s33462 : primeSum 33462 = 56374007 :=
  sumStep s33250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s33470 : primeSum 33470 = 56407476 :=
  sumStep s33462 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s33500 : primeSum 33500 = 56507935 :=
  sumStep s33470 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s33564 : primeSum 33564 = 56709131 :=
  sumStep s33500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s33614 : primeSum 33614 = 56977847 :=
  sumStep s33564 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s33740 : primeSum 33740 = 57381815 :=
  sumStep s33614 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s33750 : primeSum 33750 = 57415564 :=
  sumStep s33740 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s34000 : primeSum 34000 = 58262037 :=
  sumStep s33750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s34250 : primeSum 34250 = 58910486 :=
  sumStep s34000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s34314 : primeSum 34314 = 59253296 :=
  sumStep s34250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s34500 : primeSum 34500 = 59872666 :=
  sumStep s34314 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s34750 : primeSum 34750 = 60772894 :=
  sumStep s34500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s35000 : primeSum 35000 = 61505113 :=
  sumStep s34750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s35250 : primeSum 35250 = 62277633 :=
  sumStep s35000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s35500 : primeSum 35500 = 63126301 :=
  sumStep s35250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s35750 : primeSum 35750 = 63838207 :=
  sumStep s35500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s35870 : primeSum 35870 = 64303790 :=
  sumStep s35750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s35924 : primeSum 35924 = 64483299 :=
  sumStep s35870 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s36000 : primeSum 36000 = 64771067 :=
  sumStep s35924 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s36008 : primeSum 36008 = 64807074 :=
  sumStep s36000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s36250 : primeSum 36250 = 65565603 :=
  sumStep s36008 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s36500 : primeSum 36500 = 66438595 :=
  sumStep s36250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s36750 : primeSum 36750 = 67390947 :=
  sumStep s36500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s36900 : primeSum 36900 = 67980107 :=
  sumStep s36750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s37000 : primeSum 37000 = 68386462 :=
  sumStep s36900 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s37202 : primeSum 37202 = 69091387 :=
  sumStep s37000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s37250 : primeSum 37250 = 69203070 :=
  sumStep s37202 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s37500 : primeSum 37500 = 70062673 :=
  sumStep s37250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s37508 : primeSum 37508 = 70137681 :=
  sumStep s37500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s37750 : primeSum 37750 = 71077920 :=
  sumStep s37508 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s38000 : primeSum 38000 = 71911548 :=
  sumStep s37750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s38250 : primeSum 38250 = 72674424 :=
  sumStep s38000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s38500 : primeSum 38500 = 73479947 :=
  sumStep s38250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s38750 : primeSum 38750 = 74523458 :=
  sumStep s38500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s39000 : primeSum 39000 = 75378888 :=
  sumStep s38750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s39192 : primeSum 39192 = 76121893 :=
  sumStep s39000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s39250 : primeSum 39250 = 76435687 :=
  sumStep s39192 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s39410 : primeSum 39410 = 77025828 :=
  sumStep s39250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s39500 : primeSum 39500 = 77262540 :=
  sumStep s39410 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s39750 : primeSum 39750 = 78173885 :=
  sumStep s39500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s40000 : primeSum 40000 = 79170666 :=
  sumStep s39750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s40094 : primeSum 40094 = 79491038 :=
  sumStep s40000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s40250 : primeSum 40250 = 80133744 :=
  sumStep s40094 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s40500 : primeSum 40500 = 80901249 :=
  sumStep s40250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s40750 : primeSum 40750 = 81672834 :=
  sumStep s40500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s40824 : primeSum 40824 = 82039921 :=
  sumStep s40750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s41000 : primeSum 41000 = 82735244 :=
  sumStep s40824 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s41078 : primeSum 41078 = 83063566 :=
  sumStep s41000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s41162 : primeSum 41162 = 83392602 :=
  sumStep s41078 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s41250 : primeSum 41250 = 83887102 :=
  sumStep s41162 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s41342 : primeSum 41342 = 84176145 :=
  sumStep s41250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s41500 : primeSum 41500 = 84714566 :=
  sumStep s41342 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s41750 : primeSum 41750 = 85796534 :=
  sumStep s41500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s41912 : primeSum 41912 = 86507801 :=
  sumStep s41750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s42000 : primeSum 42000 = 86927417 :=
  sumStep s41912 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s42188 : primeSum 42188 = 87685153 :=
  sumStep s42000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s42250 : primeSum 42250 = 87980662 :=
  sumStep s42188 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s42408 : primeSum 42408 = 88700431 :=
  sumStep s42250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s42500 : primeSum 42500 = 89252402 :=
  sumStep s42408 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s42644 : primeSum 42644 = 89678202 :=
  sumStep s42500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s42750 : primeSum 42750 = 90233303 :=
  sumStep s42644 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s43000 : primeSum 43000 = 91262257 :=
  sumStep s42750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s43250 : primeSum 43250 = 92124549 :=
  sumStep s43000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s43500 : primeSum 43500 = 92992183 :=
  sumStep s43250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s43750 : primeSum 43750 = 93908260 :=
  sumStep s43500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s43892 : primeSum 43892 = 94477783 :=
  sumStep s43750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s43992 : primeSum 43992 = 94917367 :=
  sumStep s43892 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s44000 : primeSum 44000 = 94961364 :=
  sumStep s43992 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s44250 : primeSum 44250 = 96064351 :=
  sumStep s44000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s44270 : primeSum 44270 = 96241407 :=
  sumStep s44250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s44500 : primeSum 44500 = 96951555 :=
  sumStep s44270 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s44520 : primeSum 44520 = 97085082 :=
  sumStep s44500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s44750 : primeSum 44750 = 98111545 :=
  sumStep s44520 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s45000 : primeSum 45000 = 99233400 :=
  sumStep s44750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s45128 : primeSum 45128 = 99639061 :=
  sumStep s45000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s45250 : primeSum 45250 = 100090857 :=
  sumStep s45128 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s45344 : primeSum 45344 = 100634535 :=
  sumStep s45250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s45434 : primeSum 45434 = 100952338 :=
  sumStep s45344 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s45500 : primeSum 45500 = 101134246 :=
  sumStep s45434 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s45590 : primeSum 45590 = 101544201 :=
  sumStep s45500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s45750 : primeSum 45750 = 102092193 :=
  sumStep s45590 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s46000 : primeSum 46000 = 103147080 :=
  sumStep s45750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s46250 : primeSum 46250 = 104161928 :=
  sumStep s46000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s46500 : primeSum 46500 = 105228655 :=
  sumStep s46250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s46750 : primeSum 46750 = 106347709 :=
  sumStep s46500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s47000 : primeSum 47000 = 107331718 :=
  sumStep s46750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s47250 : primeSum 47250 = 108274196 :=
  sumStep s47000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s47500 : primeSum 47500 = 109410926 :=
  sumStep s47250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s47750 : primeSum 47750 = 110744386 :=
  sumStep s47500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s48000 : primeSum 48000 = 111845643 :=
  sumStep s47750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s48250 : primeSum 48250 = 112808267 :=
  sumStep s48000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s48464 : primeSum 48464 = 113678761 :=
  sumStep s48250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s48500 : primeSum 48500 = 113969669 :=
  sumStep s48464 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s48750 : primeSum 48750 = 114941951 :=
  sumStep s48500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s49000 : primeSum 49000 = 116163238 :=
  sumStep s48750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s49250 : primeSum 49250 = 117440240 :=
  sumStep s49000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s49500 : primeSum 49500 = 118674729 :=
  sumStep s49250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s49750 : primeSum 49750 = 119816258 :=
  sumStep s49500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s49958 : primeSum 49958 = 120863325 :=
  sumStep s49750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s50000 : primeSum 50000 = 121013308 :=
  sumStep s49958 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s50250 : primeSum 50250 = 122216098 :=
  sumStep s50000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s50500 : primeSum 50500 = 123324086 :=
  sumStep s50250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s50750 : primeSum 50750 = 124336212 :=
  sumStep s50500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s51000 : primeSum 51000 = 125506385 :=
  sumStep s50750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s51204 : primeSum 51204 = 126426477 :=
  sumStep s51000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s51250 : primeSum 51250 = 126631403 :=
  sumStep s51204 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s51500 : primeSum 51500 = 127967477 :=
  sumStep s51250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s51680 : primeSum 51680 = 128947678 :=
  sumStep s51500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s51750 : primeSum 51750 = 129257954 :=
  sumStep s51680 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s51972 : primeSum 51972 = 130347043 :=
  sumStep s51750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s52000 : primeSum 52000 = 130502984 :=
  sumStep s51972 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s52104 : primeSum 52104 = 130971469 :=
  sumStep s52000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s52182 : primeSum 52182 = 131336538 :=
  sumStep s52104 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s52238 : primeSum 52238 = 131597571 :=
  sumStep s52182 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s52250 : primeSum 52250 = 131649820 :=
  sumStep s52238 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s52500 : primeSum 52500 = 132592196 :=
  sumStep s52250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s52750 : primeSum 52750 = 133960334 :=
  sumStep s52500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s52904 : primeSum 52904 = 134700092 :=
  sumStep s52750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s53000 : primeSum 53000 = 135176739 :=
  sumStep s52904 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s53250 : primeSum 53250 = 136451823 :=
  sumStep s53000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s53500 : primeSum 53500 = 137519095 :=
  sumStep s53250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s53750 : primeSum 53750 = 138805993 :=
  sumStep s53500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s54000 : primeSum 54000 = 140098957 :=
  sumStep s53750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s54250 : primeSum 54250 = 141072867 :=
  sumStep s54000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s54288 : primeSum 54288 = 141289951 :=
  sumStep s54250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s54500 : primeSum 54500 = 142541104 :=
  sumStep s54288 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s54750 : primeSum 54750 = 143851772 :=
  sumStep s54500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s55000 : primeSum 55000 = 145004095 :=
  sumStep s54750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s55250 : primeSum 55250 = 146327211 :=
  sumStep s55000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s55500 : primeSum 55500 = 147323965 :=
  sumStep s55250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s55750 : primeSum 55750 = 148714732 :=
  sumStep s55500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s56000 : primeSum 56000 = 150167384 :=
  sumStep s55750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s56250 : primeSum 56250 = 151458361 :=
  sumStep s56000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s56500 : primeSum 56500 = 152698951 :=
  sumStep s56250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s56750 : primeSum 56750 = 154171047 :=
  sumStep s56500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s56822 : primeSum 56822 = 154625399 :=
  sumStep s56750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s57000 : primeSum 57000 = 155763849 :=
  sumStep s56822 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s57204 : primeSum 57204 = 156906259 :=
  sumStep s57000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s57250 : primeSum 57250 = 157077944 :=
  sumStep s57204 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s57500 : primeSum 57500 = 158339874 :=
  sumStep s57250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s57750 : primeSum 57750 = 159665549 :=
  sumStep s57500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s58000 : primeSum 58000 = 160996416 :=
  sumStep s57750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s58250 : primeSum 58250 = 162624232 :=
  sumStep s58000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s58500 : primeSum 58500 = 163850445 :=
  sumStep s58250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s58750 : primeSum 58750 = 165081740 :=
  sumStep s58500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s59000 : primeSum 59000 = 166259552 :=
  sumStep s58750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s59250 : primeSum 59250 = 167974163 :=
  sumStep s59000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s59500 : primeSum 59500 = 169399581 :=
  sumStep s59250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s59750 : primeSum 59750 = 170830867 :=
  sumStep s59500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s60000 : primeSum 60000 = 171848738 :=
  sumStep s59750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s60250 : primeSum 60250 = 173171220 :=
  sumStep s60000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s60344 : primeSum 60344 = 173774168 :=
  sumStep s60250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s60500 : primeSum 60500 = 174438853 :=
  sumStep s60344 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s60750 : primeSum 60750 = 175833468 :=
  sumStep s60500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s61000 : primeSum 61000 = 177172496 :=
  sumStep s60750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s61250 : primeSum 61250 = 178272432 :=
  sumStep s61000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s61500 : primeSum 61500 = 179684179 :=
  sumStep s61250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s61750 : primeSum 61750 = 181286313 :=
  sumStep s61500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s61934 : primeSum 61934 = 182090294 :=
  sumStep s61750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s62000 : primeSum 62000 = 182524109 :=
  sumStep s61934 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s62250 : primeSum 62250 = 184015011 :=
  sumStep s62000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s62500 : primeSum 62500 = 185200322 :=
  sumStep s62250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s62750 : primeSum 62750 = 186577982 :=
  sumStep s62500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s63000 : primeSum 63000 = 188024357 :=
  sumStep s62750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s63250 : primeSum 63250 = 189160689 :=
  sumStep s63000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s63500 : primeSum 63500 = 190872150 :=
  sumStep s63250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s63720 : primeSum 63720 = 192462749 :=
  sumStep s63500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s63750 : primeSum 63750 = 192653956 :=
  sumStep s63720 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s64000 : primeSum 64000 = 193931124 :=
  sumStep s63750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s64250 : primeSum 64250 = 195277683 :=
  sumStep s64000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s64500 : primeSum 64500 = 196500902 :=
  sumStep s64250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s64750 : primeSum 64750 = 197793522 :=
  sumStep s64500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s65000 : primeSum 65000 = 199091012 :=
  sumStep s64750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s65250 : primeSum 65250 = 200718889 :=
  sumStep s65000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s65500 : primeSum 65500 = 202157047 :=
  sumStep s65250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s65750 : primeSum 65750 = 204060246 :=
  sumStep s65500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s66000 : primeSum 66000 = 205509662 :=
  sumStep s65750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s66250 : primeSum 66250 = 206765915 :=
  sumStep s66000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s66500 : primeSum 66500 = 208093733 :=
  sumStep s66250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s66750 : primeSum 66750 = 209626120 :=
  sumStep s66500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s67000 : primeSum 67000 = 211097430 :=
  sumStep s66750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s67250 : primeSum 67250 = 212842856 :=
  sumStep s67000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s67500 : primeSum 67500 = 214460316 :=
  sumStep s67250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s67750 : primeSum 67750 = 215880229 :=
  sumStep s67500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s68000 : primeSum 68000 = 217780619 :=
  sumStep s67750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s68210 : primeSum 68210 = 218802312 :=
  sumStep s68000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s68250 : primeSum 68250 = 219075210 :=
  sumStep s68210 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s68500 : primeSum 68500 = 220306370 :=
  sumStep s68250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s68750 : primeSum 68750 = 221884919 :=
  sumStep s68500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s68814 : primeSum 68814 = 222228838 :=
  sumStep s68750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s69000 : primeSum 69000 = 223262347 :=
  sumStep s68814 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s69250 : primeSum 69250 = 224852324 :=
  sumStep s69000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s69500 : primeSum 69500 = 226587355 :=
  sumStep s69250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s69750 : primeSum 69750 = 227423231 :=
  sumStep s69500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s70000 : primeSum 70000 = 228890418 :=
  sumStep s69750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s70250 : primeSum 70250 = 230924245 :=
  sumStep s70000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s70500 : primeSum 70500 = 232402364 :=
  sumStep s70250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s70750 : primeSum 70750 = 233885245 :=
  sumStep s70500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s71000 : primeSum 71000 = 235799430 :=
  sumStep s70750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s71250 : primeSum 71250 = 237222110 :=
  sumStep s71000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s71318 : primeSum 71318 = 237649788 :=
  sumStep s71250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s71500 : primeSum 71500 = 239291965 :=
  sumStep s71318 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s71750 : primeSum 71750 = 240724551 :=
  sumStep s71500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s72000 : primeSum 72000 = 242593661 :=
  sumStep s71750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s72250 : primeSum 72250 = 244180417 :=
  sumStep s72000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s72500 : primeSum 72500 = 245772525 :=
  sumStep s72250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s72750 : primeSum 72750 = 247443286 :=
  sumStep s72500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s73000 : primeSum 73000 = 249119835 :=
  sumStep s72750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s73250 : primeSum 73250 = 250435661 :=
  sumStep s73000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s73310 : primeSum 73310 = 250802100 :=
  sumStep s73250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s73500 : primeSum 73500 = 251976582 :=
  sumStep s73310 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s73750 : primeSum 73750 = 253743494 :=
  sumStep s73500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s74000 : primeSum 74000 = 255220950 :=
  sumStep s73750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s74250 : primeSum 74250 = 257000090 :=
  sumStep s74000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s74500 : primeSum 74500 = 258636214 :=
  sumStep s74250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s74750 : primeSum 74750 = 260427190 :=
  sumStep s74500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s75000 : primeSum 75000 = 262074102 :=
  sumStep s74750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s75250 : primeSum 75250 = 263727000 :=
  sumStep s75000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s75500 : primeSum 75500 = 265234166 :=
  sumStep s75250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s75750 : primeSum 75750 = 267351476 :=
  sumStep s75500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s76000 : primeSum 76000 = 268945061 :=
  sumStep s75750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s76250 : primeSum 76250 = 270467609 :=
  sumStep s76000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s76500 : primeSum 76500 = 272071518 :=
  sumStep s76250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s76750 : primeSum 76750 = 273603720 :=
  sumStep s76500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s77000 : primeSum 77000 = 275294696 :=
  sumStep s76750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s77238 : primeSum 77238 = 276759811 :=
  sumStep s77000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s77250 : primeSum 77250 = 276991542 :=
  sumStep s77238 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s77500 : primeSum 77500 = 278848458 :=
  sumStep s77250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s77750 : primeSum 77750 = 281177250 :=
  sumStep s77500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s78000 : primeSum 78000 = 282656929 :=
  sumStep s77750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s78250 : primeSum 78250 = 284375839 :=
  sumStep s78000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s78500 : primeSum 78500 = 285786583 :=
  sumStep s78250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s78750 : primeSum 78750 = 287516087 :=
  sumStep s78500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s79000 : primeSum 79000 = 289251187 :=
  sumStep s78750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s79140 : primeSum 79140 = 289962936 :=
  sumStep s79000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s79250 : primeSum 79250 = 290834009 :=
  sumStep s79140 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s79500 : primeSum 79500 = 292659462 :=
  sumStep s79250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s79750 : primeSum 79750 = 294331495 :=
  sumStep s79500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s80000 : primeSum 80000 = 296488208 :=
  sumStep s79750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s80250 : primeSum 80250 = 298171323 :=
  sumStep s80000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s80500 : primeSum 80500 = 299859094 :=
  sumStep s80250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s80750 : primeSum 80750 = 301794508 :=
  sumStep s80500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s81000 : primeSum 81000 = 303573528 :=
  sumStep s80750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s81084 : primeSum 81084 = 304627043 :=
  sumStep s81000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s81250 : primeSum 81250 = 305763459 :=
  sumStep s81084 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s81500 : primeSum 81500 = 307227991 :=
  sumStep s81250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s81750 : primeSum 81750 = 309350239 :=
  sumStep s81500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s82000 : primeSum 82000 = 311069772 :=
  sumStep s81750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s82250 : primeSum 82250 = 313287159 :=
  sumStep s82000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s82500 : primeSum 82500 = 315017370 :=
  sumStep s82250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s82750 : primeSum 82750 = 316752317 :=
  sumStep s82500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s83000 : primeSum 83000 = 318409423 :=
  sumStep s82750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s83250 : primeSum 83250 = 320238273 :=
  sumStep s83000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s83500 : primeSum 83500 = 322239469 :=
  sumStep s83250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s83750 : primeSum 83750 = 323828460 :=
  sumStep s83500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s84000 : primeSum 84000 = 325422087 :=
  sumStep s83750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s84250 : primeSum 84250 = 327441433 :=
  sumStep s84000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s84500 : primeSum 84500 = 329382460 :=
  sumStep s84250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s84750 : primeSum 84750 = 331159631 :=
  sumStep s84500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s85000 : primeSum 85000 = 332772280 :=
  sumStep s84750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s85250 : primeSum 85250 = 334900593 :=
  sumStep s85000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s85500 : primeSum 85500 = 336522916 :=
  sumStep s85250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s85750 : primeSum 85750 = 338492203 :=
  sumStep s85500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s86000 : primeSum 86000 = 340037759 :=
  sumStep s85750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s86162 : primeSum 86162 = 341242985 :=
  sumStep s86000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s86250 : primeSum 86250 = 342018856 :=
  sumStep s86162 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s86500 : primeSum 86500 = 344264384 :=
  sumStep s86250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s86750 : primeSum 86750 = 345910113 :=
  sumStep s86500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s87000 : primeSum 87000 = 347647689 :=
  sumStep s86750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s87250 : primeSum 87250 = 349390079 :=
  sumStep s87000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s87500 : primeSum 87500 = 351312001 :=
  sumStep s87250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s87750 : primeSum 87750 = 353940589 :=
  sumStep s87500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s88000 : primeSum 88000 = 355786074 :=
  sumStep s87750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s88212 : primeSum 88212 = 356931185 :=
  sumStep s88000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s88250 : primeSum 88250 = 357195886 :=
  sumStep s88212 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s88500 : primeSum 88500 = 358786752 :=
  sumStep s88250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s88750 : primeSum 88750 = 360382292 :=
  sumStep s88500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s89000 : primeSum 89000 = 362515058 :=
  sumStep s88750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s89250 : primeSum 89250 = 364742929 :=
  sumStep s89000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s89500 : primeSum 89500 = 366619848 :=
  sumStep s89250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s89750 : primeSum 89750 = 368680593 :=
  sumStep s89500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s90000 : primeSum 90000 = 370927314 :=
  sumStep s89750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s90250 : primeSum 90250 = 373450582 :=
  sumStep s90000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s90500 : primeSum 90500 = 375258240 :=
  sumStep s90250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s90750 : primeSum 90750 = 377161351 :=
  sumStep s90500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s91000 : primeSum 91000 = 378979097 :=
  sumStep s90750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s91250 : primeSum 91250 = 381075330 :=
  sumStep s91000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s91500 : primeSum 91500 = 383177155 :=
  sumStep s91250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s91750 : primeSum 91750 = 384643035 :=
  sumStep s91500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s92000 : primeSum 92000 = 386756084 :=
  sumStep s91750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s92250 : primeSum 92250 = 388875315 :=
  sumStep s92000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s92500 : primeSum 92500 = 391184828 :=
  sumStep s92250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s92750 : primeSum 92750 = 393408070 :=
  sumStep s92500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s93000 : primeSum 93000 = 395729697 :=
  sumStep s92750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s93250 : primeSum 93250 = 397685416 :=
  sumStep s93000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s93500 : primeSum 93500 = 400019681 :=
  sumStep s93250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s93750 : primeSum 93750 = 401611068 :=
  sumStep s93500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s94000 : primeSum 94000 = 403770589 :=
  sumStep s93750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s94250 : primeSum 94250 = 405558772 :=
  sumStep s94000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s94500 : primeSum 94500 = 407823694 :=
  sumStep s94250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s94750 : primeSum 94750 = 409905194 :=
  sumStep s94500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s95000 : primeSum 95000 = 411992290 :=
  sumStep s94750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s95250 : primeSum 95250 = 414370477 :=
  sumStep s95000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s95500 : primeSum 95500 = 416659447 :=
  sumStep s95250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s95750 : primeSum 95750 = 418858938 :=
  sumStep s95500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s96000 : primeSum 96000 = 421064171 :=
  sumStep s95750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s96250 : primeSum 96250 = 422890590 :=
  sumStep s96000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s96500 : primeSum 96500 = 425203782 :=
  sumStep s96250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s96750 : primeSum 96750 = 426943292 :=
  sumStep s96500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s97000 : primeSum 97000 = 429171261 :=
  sumStep s96750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s97250 : primeSum 97250 = 431113689 :=
  sumStep s97000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s97500 : primeSum 97500 = 432963982 :=
  sumStep s97250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s97750 : primeSum 97750 = 434915966 :=
  sumStep s97500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s98000 : primeSum 98000 = 437167073 :=
  sumStep s97750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s98250 : primeSum 98250 = 438736879 :=
  sumStep s98000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s98500 : primeSum 98500 = 441196340 :=
  sumStep s98250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s98750 : primeSum 98750 = 443267623 :=
  sumStep s98500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s99000 : primeSum 99000 = 445739914 :=
  sumStep s98750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s99250 : primeSum 99250 = 447920574 :=
  sumStep s99000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s99500 : primeSum 99500 = 449907956 :=
  sumStep s99250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s99750 : primeSum 99750 = 452199419 :=
  sumStep s99500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s100000 : primeSum 100000 = 454396537 :=
  sumStep s99750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s100250 : primeSum 100250 = 456198813 :=
  sumStep s100000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s100500 : primeSum 100500 = 458407033 :=
  sumStep s100250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s100748 : primeSum 100748 = 460620537 :=
  sumStep s100500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s100750 : primeSum 100750 = 460620537 :=
  sumStep s100748 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s101000 : primeSum 101000 = 462537338 :=
  sumStep s100750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s101250 : primeSum 101250 = 464863249 :=
  sumStep s101000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s101500 : primeSum 101500 = 467194778 :=
  sumStep s101250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s101750 : primeSum 101750 = 469837026 :=
  sumStep s101500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s102000 : primeSum 102000 = 471976663 :=
  sumStep s101750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s102250 : primeSum 102250 = 474733912 :=
  sumStep s102000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s102500 : primeSum 102500 = 476883749 :=
  sumStep s102250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s102750 : primeSum 102750 = 478935805 :=
  sumStep s102500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s103000 : primeSum 103000 = 480890244 :=
  sumStep s102750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s103250 : primeSum 103250 = 482849409 :=
  sumStep s103000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s103500 : primeSum 103500 = 484710339 :=
  sumStep s103250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s103750 : primeSum 103750 = 486886278 :=
  sumStep s103500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s104000 : primeSum 104000 = 489172062 :=
  sumStep s103750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s104250 : primeSum 104250 = 491671070 :=
  sumStep s104000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s104500 : primeSum 104500 = 493654267 :=
  sumStep s104250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s104750 : primeSum 104750 = 496270154 :=
  sumStep s104500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s105000 : primeSum 105000 = 498682193 :=
  sumStep s104750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s105250 : primeSum 105250 = 500364303 :=
  sumStep s105000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s105500 : primeSum 105500 = 502893043 :=
  sumStep s105250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s105750 : primeSum 105750 = 505216439 :=
  sumStep s105500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s106000 : primeSum 106000 = 507334189 :=
  sumStep s105750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s106250 : primeSum 106250 = 509350776 :=
  sumStep s106000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s106500 : primeSum 106500 = 512116152 :=
  sumStep s106250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s106750 : primeSum 106750 = 514568909 :=
  sumStep s106500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s107000 : primeSum 107000 = 517133805 :=
  sumStep s106750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s107250 : primeSum 107250 = 519276285 :=
  sumStep s107000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s107500 : primeSum 107500 = 520994043 :=
  sumStep s107250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s107750 : primeSum 107750 = 523039310 :=
  sumStep s107500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s108000 : primeSum 108000 = 525304729 :=
  sumStep s107750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s108250 : primeSum 108250 = 528007948 :=
  sumStep s108000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s108500 : primeSum 108500 = 530175508 :=
  sumStep s108250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s108750 : primeSum 108750 = 532130518 :=
  sumStep s108500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s109000 : primeSum 109000 = 535179150 :=
  sumStep s108750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s109250 : primeSum 109250 = 537470717 :=
  sumStep s109000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s109500 : primeSum 109500 = 539986344 :=
  sumStep s109250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s109750 : primeSum 109750 = 542288091 :=
  sumStep s109500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s110000 : primeSum 110000 = 544815056 :=
  sumStep s109750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s110250 : primeSum 110250 = 546466743 :=
  sumStep s110000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s110500 : primeSum 110500 = 548563656 :=
  sumStep s110250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s110750 : primeSum 110750 = 551328861 :=
  sumStep s110500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s111000 : primeSum 111000 = 553990095 :=
  sumStep s110750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s111250 : primeSum 111250 = 556101524 :=
  sumStep s111000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s111500 : primeSum 111500 = 558440503 :=
  sumStep s111250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s111750 : primeSum 111750 = 560561328 :=
  sumStep s111500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s112000 : primeSum 112000 = 563357919 :=
  sumStep s111750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s112250 : primeSum 112250 = 565937266 :=
  sumStep s112000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s112500 : primeSum 112500 = 568071815 :=
  sumStep s112250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s112750 : primeSum 112750 = 570098725 :=
  sumStep s112500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s113000 : primeSum 113000 = 572469138 :=
  sumStep s112750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s113250 : primeSum 113250 = 576088930 :=
  sumStep s113000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s113500 : primeSum 113500 = 578016467 :=
  sumStep s113250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s113750 : primeSum 113750 = 579948142 :=
  sumStep s113500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s114000 : primeSum 114000 = 582453370 :=
  sumStep s113750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s114218 : primeSum 114218 = 584735638 :=
  sumStep s114000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s114250 : primeSum 114250 = 584964088 :=
  sumStep s114218 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s114500 : primeSum 114500 = 587137199 :=
  sumStep s114250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s114750 : primeSum 114750 = 589544658 :=
  sumStep s114500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s115000 : primeSum 115000 = 591841734 :=
  sumStep s114750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s115250 : primeSum 115250 = 594374422 :=
  sumStep s115000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s115500 : primeSum 115500 = 596681722 :=
  sumStep s115250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s115750 : primeSum 115750 = 598994154 :=
  sumStep s115500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s116000 : primeSum 116000 = 602585611 :=
  sumStep s115750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s116250 : primeSum 116250 = 604792082 :=
  sumStep s116000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s116500 : primeSum 116500 = 607236039 :=
  sumStep s116250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s116750 : primeSum 116750 = 609452068 :=
  sumStep s116500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s117000 : primeSum 117000 = 612023694 :=
  sumStep s116750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s117250 : primeSum 117250 = 614483397 :=
  sumStep s117000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s117500 : primeSum 117500 = 616830737 :=
  sumStep s117250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s117750 : primeSum 117750 = 619418441 :=
  sumStep s117500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s118000 : primeSum 118000 = 622600894 :=
  sumStep s117750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s118250 : primeSum 118250 = 624845455 :=
  sumStep s118000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s118500 : primeSum 118500 = 627213055 :=
  sumStep s118250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s118750 : primeSum 118750 = 629585869 :=
  sumStep s118500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s119000 : primeSum 119000 = 631963201 :=
  sumStep s118750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s119250 : primeSum 119250 = 634703124 :=
  sumStep s119000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s119500 : primeSum 119500 = 636493515 :=
  sumStep s119250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s119750 : primeSum 119750 = 639484232 :=
  sumStep s119500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s120000 : primeSum 120000 = 642361192 :=
  sumStep s119750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s120250 : primeSum 120250 = 645003964 :=
  sumStep s120000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s120500 : primeSum 120500 = 646929802 :=
  sumStep s120250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s120750 : primeSum 120750 = 649945653 :=
  sumStep s120500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s121000 : primeSum 121000 = 652967586 :=
  sumStep s120750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s121250 : primeSum 121250 = 655268467 :=
  sumStep s121000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s121500 : primeSum 121500 = 658424009 :=
  sumStep s121250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s121750 : primeSum 121750 = 661220990 :=
  sumStep s121500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s122000 : primeSum 122000 = 663415182 :=
  sumStep s121750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s122250 : primeSum 122250 = 666345890 :=
  sumStep s122000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s122500 : primeSum 122500 = 669160451 :=
  sumStep s122250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s122744 : primeSum 122744 = 671612701 :=
  sumStep s122500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s122750 : primeSum 122750 = 671612701 :=
  sumStep s122744 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s123000 : primeSum 123000 = 674192956 :=
  sumStep s122750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s123250 : primeSum 123250 = 676655332 :=
  sumStep s123000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s123500 : primeSum 123500 = 679493351 :=
  sumStep s123250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s123750 : primeSum 123750 = 682460507 :=
  sumStep s123500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s124000 : primeSum 124000 = 685062128 :=
  sumStep s123750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s124250 : primeSum 124250 = 687545084 :=
  sumStep s124000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s124500 : primeSum 124500 = 690281436 :=
  sumStep s124250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s124750 : primeSum 124750 = 692649437 :=
  sumStep s124500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s125000 : primeSum 125000 = 695396285 :=
  sumStep s124750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s125250 : primeSum 125250 = 698149223 :=
  sumStep s125000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s125500 : primeSum 125500 = 700656635 :=
  sumStep s125250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s125750 : primeSum 125750 = 703671989 :=
  sumStep s125500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s126000 : primeSum 126000 = 705937655 :=
  sumStep s125750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s126250 : primeSum 126250 = 709090516 :=
  sumStep s126000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s126500 : primeSum 126500 = 711871224 :=
  sumStep s126250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s126750 : primeSum 126750 = 714277437 :=
  sumStep s126500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s127000 : primeSum 127000 = 716434188 :=
  sumStep s126750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s127250 : primeSum 127250 = 718849887 :=
  sumStep s127000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s127500 : primeSum 127500 = 721397191 :=
  sumStep s127250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s127750 : primeSum 127750 = 724971239 :=
  sumStep s127500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s128000 : primeSum 128000 = 727400896 :=
  sumStep s127750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s128250 : primeSum 128250 = 729835627 :=
  sumStep s128000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s128500 : primeSum 128500 = 733173621 :=
  sumStep s128250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s128750 : primeSum 128750 = 735874790 :=
  sumStep s128500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s129000 : primeSum 129000 = 738839421 :=
  sumStep s128750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s129250 : primeSum 129250 = 741550980 :=
  sumStep s129000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s129500 : primeSum 129500 = 744526839 :=
  sumStep s129250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s129582 : primeSum 129582 = 745563127 :=
  sumStep s129500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s129750 : primeSum 129750 = 747378363 :=
  sumStep s129582 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s130000 : primeSum 130000 = 749586246 :=
  sumStep s129750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s130250 : primeSum 130250 = 752318679 :=
  sumStep s130000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s130500 : primeSum 130500 = 755578018 :=
  sumStep s130250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s130750 : primeSum 130750 = 758451602 :=
  sumStep s130500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s131000 : primeSum 131000 = 760676415 :=
  sumStep s130750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s131250 : primeSum 131250 = 763167726 :=
  sumStep s131000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s131500 : primeSum 131500 = 766058118 :=
  sumStep s131250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s131750 : primeSum 131750 = 768822469 :=
  sumStep s131500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s132000 : primeSum 132000 = 771591728 :=
  sumStep s131750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s132250 : primeSum 132250 = 774102235 :=
  sumStep s132000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s132500 : primeSum 132500 = 776881994 :=
  sumStep s132250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s132750 : primeSum 132750 = 780330388 :=
  sumStep s132500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s133000 : primeSum 133000 = 783120857 :=
  sumStep s132750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s133250 : primeSum 133250 = 785783273 :=
  sumStep s133000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s133500 : primeSum 133500 = 788983991 :=
  sumStep s133250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s133750 : primeSum 133750 = 791656797 :=
  sumStep s133500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s134000 : primeSum 134000 = 794066799 :=
  sumStep s133750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s134250 : primeSum 134250 = 796883548 :=
  sumStep s134000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s134500 : primeSum 134500 = 799839420 :=
  sumStep s134250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s134750 : primeSum 134750 = 802262728 :=
  sumStep s134500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s135000 : primeSum 135000 = 804825421 :=
  sumStep s134750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s135250 : primeSum 135250 = 807662938 :=
  sumStep s135000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s135500 : primeSum 135500 = 811182840 :=
  sumStep s135250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s135750 : primeSum 135750 = 814573741 :=
  sumStep s135500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s136000 : primeSum 136000 = 816883570 :=
  sumStep s135750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s136250 : primeSum 136250 = 819742307 :=
  sumStep s136000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s136500 : primeSum 136500 = 823424510 :=
  sumStep s136250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s136750 : primeSum 136750 = 826703244 :=
  sumStep s136500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s137000 : primeSum 137000 = 829988604 :=
  sumStep s136750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s137250 : primeSum 137250 = 832457312 :=
  sumStep s137000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s137500 : primeSum 137500 = 835617069 :=
  sumStep s137250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s137750 : primeSum 137750 = 838232078 :=
  sumStep s137500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s138000 : primeSum 138000 = 840989836 :=
  sumStep s137750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s138250 : primeSum 138250 = 844028830 :=
  sumStep s138000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s138500 : primeSum 138500 = 847073316 :=
  sumStep s138250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s138518 : primeSum 138518 = 847350344 :=
  sumStep s138500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s138750 : primeSum 138750 = 850122888 :=
  sumStep s138518 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s139000 : primeSum 139000 = 852761507 :=
  sumStep s138750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s139250 : primeSum 139250 = 854848458 :=
  sumStep s139000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s139500 : primeSum 139500 = 858472180 :=
  sumStep s139250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s139750 : primeSum 139750 = 861404529 :=
  sumStep s139500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s140000 : primeSum 140000 = 864482121 :=
  sumStep s139750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s140250 : primeSum 140250 = 867144960 :=
  sumStep s140000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s140500 : primeSum 140500 = 870233248 :=
  sumStep s140250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s140750 : primeSum 140750 = 873608362 :=
  sumStep s140500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s141000 : primeSum 141000 = 876707384 :=
  sumStep s140750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s141250 : primeSum 141250 = 879530192 :=
  sumStep s141000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s141500 : primeSum 141500 = 882498895 :=
  sumStep s141250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s141750 : primeSum 141750 = 885898091 :=
  sumStep s141500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s142000 : primeSum 142000 = 889019183 :=
  sumStep s141750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s142250 : primeSum 142250 = 892430263 :=
  sumStep s142000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s142500 : primeSum 142500 = 894423581 :=
  sumStep s142250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s142750 : primeSum 142750 = 897418276 :=
  sumStep s142500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s143000 : primeSum 143000 = 900704491 :=
  sumStep s142750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s143250 : primeSum 143250 = 902708573 :=
  sumStep s143000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s143500 : primeSum 143500 = 905432672 :=
  sumStep s143250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s143750 : primeSum 143750 = 909022927 :=
  sumStep s143500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s144000 : primeSum 144000 = 911756596 :=
  sumStep s143750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s144250 : primeSum 144250 = 914206871 :=
  sumStep s144000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s144500 : primeSum 144500 = 917383099 :=
  sumStep s144250 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s144750 : primeSum 144750 = 920130998 :=
  sumStep s144500 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s145000 : primeSum 145000 = 923173175 :=
  sumStep s144750 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s145250 : primeSum 145250 = 925785057 :=
  sumStep s145000 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem s145268 : primeSum 145268 = 926220836 :=
  sumStep s145250 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block1 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 25) :
    ∃ k : ℕ, 1 ≤ k ∧ prime n ∣ primePrefixSum k ∧ prime n < primePrefixSum k := by
  interval_cases n
  · exact checkedWitness 1 3 c2 c6 s6 (by decide)
  · exact checkedWitness 2 10 c3 c30 s30 (by decide)
  · exact checkedWitness 3 3 c5 c6 s6 (by decide)
  · exact checkedWitness 4 5 c7 c12 s12 (by decide)
  · exact checkedWitness 5 8 c11 c20 s20 (by decide)
  · exact checkedWitness 6 49 c13 c228 s228 (by decide)
  · exact checkedWitness 7 13 c17 c42 s42 (by decide)
  · exact checkedWitness 8 23 c19 c84 s84 (by decide)
  · exact checkedWitness 9 23 c23 c84 s84 (by decide)
  · exact checkedWitness 10 7 c29 c18 s18 (by decide)
  · exact checkedWitness 11 39 c31 c168 s168 (by decide)
  · exact checkedWitness 12 29 c37 c110 s110 (by decide)
  · exact checkedWitness 13 15 c41 c48 s48 (by decide)
  · exact checkedWitness 14 10 c43 c30 s30 (by decide)
  · exact checkedWitness 15 39 c47 c168 s168 (by decide)
  · exact checkedWitness 16 25 c53 c98 s98 (by decide)
  · exact checkedWitness 17 30 c59 c114 s114 (by decide)
  · exact checkedWitness 18 151 c61 c878 s878 (by decide)
  · exact checkedWitness 19 38 c67 c164 s164 (by decide)
  · exact checkedWitness 20 19 c71 c68 s68 (by decide)
  · exact checkedWitness 21 139 c73 c798 s798 (by decide)
  · exact checkedWitness 22 27 c79 c104 s104 (by decide)
  · exact checkedWitness 23 174 c83 c1034 s1034 (by decide)
  · exact checkedWitness 24 21 c89 c74 s74 (by decide)
  · exact checkedWitness 25 287 c97 c1874 s1874 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block26 (n : ℕ) (hl : 26 ≤ n) (hu : n ≤ 50) :
    ∃ k : ℕ, 1 ≤ k ∧ prime n ∣ primePrefixSum k ∧ prime n < primePrefixSum k := by
  interval_cases n
  · exact checkedWitness 26 422 c101 c2918 s2918 (by decide)
  · exact checkedWitness 27 240 c103 c1512 s1512 (by decide)
  · exact checkedWitness 28 24 c107 c90 s90 (by decide)
  · exact checkedWitness 29 94 c109 c492 s492 (by decide)
  · exact checkedWitness 30 22 c113 c80 s80 (by decide)
  · exact checkedWitness 31 16 c127 c54 s54 (by decide)
  · exact checkedWitness 32 173 c131 c1032 s1032 (by decide)
  · exact checkedWitness 33 861 c137 c6680 s6680 (by decide)
  · exact checkedWitness 34 231 c139 c1454 s1454 (by decide)
  · exact checkedWitness 35 143 c149 c824 s824 (by decide)
  · exact checkedWitness 36 140 c151 c810 s810 (by decide)
  · exact checkedWitness 37 213 c157 c1304 s1304 (by decide)
  · exact checkedWitness 38 902 c163 c7014 s7014 (by decide)
  · exact checkedWitness 39 18 c167 c62 s62 (by decide)
  · exact checkedWitness 40 134 c173 c758 s758 (by decide)
  · exact checkedWitness 41 143 c179 c824 s824 (by decide)
  · exact checkedWitness 42 310 c181 c2054 s2054 (by decide)
  · exact checkedWitness 43 70 c191 c350 s350 (by decide)
  · exact checkedWitness 44 58 c193 c272 s272 (by decide)
  · exact checkedWitness 45 295 c197 c1934 s1934 (by decide)
  · exact checkedWitness 46 550 c199 c3990 s3990 (by decide)
  · exact checkedWitness 47 237 c211 c1490 s1490 (by decide)
  · exact checkedWitness 48 210 c223 c1292 s1292 (by decide)
  · exact checkedWitness 49 229 c227 c1448 s1448 (by decide)
  · exact checkedWitness 50 57 c229 c270 s270 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block51 (n : ℕ) (hl : 51 ≤ n) (hu : n ≤ 75) :
    ∃ k : ℕ, 1 ≤ k ∧ prime n ∣ primePrefixSum k ∧ prime n < primePrefixSum k := by
  interval_cases n
  · exact checkedWitness 51 221 c233 c1382 s1382 (by decide)
  · exact checkedWitness 52 271 c239 c1742 s1742 (by decide)
  · exact checkedWitness 53 194 c241 c1182 s1182 (by decide)
  · exact checkedWitness 54 540 c251 c3908 s3908 (by decide)
  · exact checkedWitness 55 145 c257 c830 s830 (by decide)
  · exact checkedWitness 56 718 c263 c5438 s5438 (by decide)
  · exact checkedWitness 57 116 c269 c642 s642 (by decide)
  · exact checkedWitness 58 184 c271 c1098 s1098 (by decide)
  · exact checkedWitness 59 90 c277 c464 s464 (by decide)
  · exact checkedWitness 60 71 c281 c354 s354 (by decide)
  · exact checkedWitness 61 168 c283 c998 s998 (by decide)
  · exact checkedWitness 62 455 c293 c3218 s3218 (by decide)
  · exact checkedWitness 63 61 c307 c284 s284 (by decide)
  · exact checkedWitness 64 454 c311 c3210 s3210 (by decide)
  · exact checkedWitness 65 196 c313 c1194 s1194 (by decide)
  · exact checkedWitness 66 47 c317 c212 s212 (by decide)
  · exact checkedWitness 67 62 c331 c294 s294 (by decide)
  · exact checkedWitness 68 140 c337 c810 s810 (by decide)
  · exact checkedWitness 69 590 c347 c4298 s4298 (by decide)
  · exact checkedWitness 70 518 c349 c3710 s3710 (by decide)
  · exact checkedWitness 71 631 c353 c4664 s4664 (by decide)
  · exact checkedWitness 72 264 c359 c1694 s1694 (by decide)
  · exact checkedWitness 73 357 c367 c2400 s2400 (by decide)
  · exact checkedWitness 74 89 c373 c462 s462 (by decide)
  · exact checkedWitness 75 67 c379 c332 s332 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block76 (n : ℕ) (hl : 76 ≤ n) (hu : n ≤ 100) :
    ∃ k : ℕ, 1 ≤ k ∧ prime n ∣ primePrefixSum k ∧ prime n < primePrefixSum k := by
  interval_cases n
  · exact checkedWitness 76 42 c383 c182 s182 (by decide)
  · exact checkedWitness 77 1091 c389 c8748 s8748 (by decide)
  · exact checkedWitness 78 76 c397 c384 s384 (by decide)
  · exact checkedWitness 79 881 c401 c6842 s6842 (by decide)
  · exact checkedWitness 80 205 c409 c1260 s1260 (by decide)
  · exact checkedWitness 81 1152 c419 c9312 s9312 (by decide)
  · exact checkedWitness 82 85 c421 c440 s440 (by decide)
  · exact checkedWitness 83 886 c431 c6884 s6884 (by decide)
  · exact checkedWitness 84 194 c433 c1182 s1182 (by decide)
  · exact checkedWitness 85 209 c439 c1290 s1290 (by decide)
  · exact checkedWitness 86 126 c443 c702 s702 (by decide)
  · exact checkedWitness 87 105 c449 c572 s572 (by decide)
  · exact checkedWitness 88 28 c457 c108 s108 (by decide)
  · exact checkedWitness 89 258 c461 c1628 s1628 (by decide)
  · exact checkedWitness 90 550 c463 c3990 s3990 (by decide)
  · exact checkedWitness 91 969 c467 c7640 s7640 (by decide)
  · exact checkedWitness 92 69 c479 c348 s348 (by decide)
  · exact checkedWitness 93 947 c487 c7482 s7482 (by decide)
  · exact checkedWitness 94 782 c491 c5982 s5982 (by decide)
  · exact checkedWitness 95 83 c499 c432 s432 (by decide)
  · exact checkedWitness 96 1269 c503 c10338 s10338 (by decide)
  · exact checkedWitness 97 1475 c509 c12348 s12348 (by decide)
  · exact checkedWitness 98 262 c521 c1668 s1668 (by decide)
  · exact checkedWitness 99 268 c523 c1722 s1722 (by decide)
  · exact checkedWitness 100 199 c541 c1218 s1218 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block101 (n : ℕ) (hl : 101 ≤ n) (hu : n ≤ 125) :
    ∃ k : ℕ, 1 ≤ k ∧ prime n ∣ primePrefixSum k ∧ prime n < primePrefixSum k := by
  interval_cases n
  · exact checkedWitness 101 1050 c547 c8388 s8388 (by decide)
  · exact checkedWitness 102 210 c557 c1292 s1292 (by decide)
  · exact checkedWitness 103 1302 c563 c10668 s10668 (by decide)
  · exact checkedWitness 104 35 c569 c150 s150 (by decide)
  · exact checkedWitness 105 264 c571 c1694 s1694 (by decide)
  · exact checkedWitness 106 1566 c577 c13164 s13164 (by decide)
  · exact checkedWitness 107 266 c587 c1700 s1700 (by decide)
  · exact checkedWitness 108 177 c593 c1052 s1052 (by decide)
  · exact checkedWitness 109 445 c599 c3122 s3122 (by decide)
  · exact checkedWitness 110 651 c601 c4862 s4862 (by decide)
  · exact checkedWitness 111 651 c607 c4862 s4862 (by decide)
  · exact checkedWitness 112 63 c613 c308 s308 (by decide)
  · exact checkedWitness 113 32 c617 c132 s132 (by decide)
  · exact checkedWitness 114 466 c619 c3314 s3314 (by decide)
  · exact checkedWitness 115 175 c631 c1040 s1040 (by decide)
  · exact checkedWitness 116 201 c641 c1230 s1230 (by decide)
  · exact checkedWitness 117 2529 c643 c22640 s22640 (by decide)
  · exact checkedWitness 118 3092 c647 c28412 s28412 (by decide)
  · exact checkedWitness 119 1159 c653 c9372 s9372 (by decide)
  · exact checkedWitness 120 117 c659 c644 s644 (by decide)
  · exact checkedWitness 121 1258 c661 c10260 s10260 (by decide)
  · exact checkedWitness 122 95 c673 c500 s500 (by decide)
  · exact checkedWitness 123 667 c677 c4988 s4988 (by decide)
  · exact checkedWitness 124 167 c683 c992 s992 (by decide)
  · exact checkedWitness 125 761 c691 c5802 s5802 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block126 (n : ℕ) (hl : 126 ≤ n) (hu : n ≤ 150) :
    ∃ k : ℕ, 1 ≤ k ∧ prime n ∣ primePrefixSum k ∧ prime n < primePrefixSum k := by
  interval_cases n
  · exact checkedWitness 126 1040 c701 c8292 s8292 (by decide)
  · exact checkedWitness 127 34 c709 c140 s140 (by decide)
  · exact checkedWitness 128 500 c719 c3572 s3572 (by decide)
  · exact checkedWitness 129 293 c727 c1914 s1914 (by decide)
  · exact checkedWitness 130 212 c733 c1302 s1302 (by decide)
  · exact checkedWitness 131 203 c739 c1238 s1238 (by decide)
  · exact checkedWitness 132 1481 c743 c12410 s12410 (by decide)
  · exact checkedWitness 133 160 c751 c942 s942 (by decide)
  · exact checkedWitness 134 1056 c757 c8444 s8444 (by decide)
  · exact checkedWitness 135 2482 c761 c22134 s22134 (by decide)
  · exact checkedWitness 136 1341 c769 c11070 s11070 (by decide)
  · exact checkedWitness 137 272 c773 c1748 s1748 (by decide)
  · exact checkedWitness 138 373 c787 c2550 s2550 (by decide)
  · exact checkedWitness 139 809 c797 c6218 s6218 (by decide)
  · exact checkedWitness 140 36 c809 c152 s152 (by decide)
  · exact checkedWitness 141 164 c811 c972 s972 (by decide)
  · exact checkedWitness 142 346 c821 c2340 s2340 (by decide)
  · exact checkedWitness 143 86 c823 c444 s444 (by decide)
  · exact checkedWitness 144 389 c827 c2684 s2684 (by decide)
  · exact checkedWitness 145 1499 c829 c12548 s12548 (by decide)
  · exact checkedWitness 146 200 c839 c1224 s1224 (by decide)
  · exact checkedWitness 147 853 c853 c6600 s6600 (by decide)
  · exact checkedWitness 148 1792 c857 c15332 s15332 (by decide)
  · exact checkedWitness 149 559 c859 c4052 s4052 (by decide)
  · exact checkedWitness 150 472 c863 c3348 s3348 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block151 (n : ℕ) (hl : 151 ≤ n) (hu : n ≤ 175) :
    ∃ k : ℕ, 1 ≤ k ∧ prime n ∣ primePrefixSum k ∧ prime n < primePrefixSum k := by
  interval_cases n
  · exact checkedWitness 151 863 c877 c6692 s6692 (by decide)
  · exact checkedWitness 152 673 c881 c5022 s5022 (by decide)
  · exact checkedWitness 153 1499 c883 c12548 s12548 (by decide)
  · exact checkedWitness 154 1678 c887 c14304 s14304 (by decide)
  · exact checkedWitness 155 1134 c907 c9152 s9152 (by decide)
  · exact checkedWitness 156 2581 c911 c23118 s23118 (by decide)
  · exact checkedWitness 157 1819 c919 c15602 s15602 (by decide)
  · exact checkedWitness 158 1003 c929 c7938 s7938 (by decide)
  · exact checkedWitness 159 3077 c937 c28230 s28230 (by decide)
  · exact checkedWitness 160 521 c941 c3734 s3734 (by decide)
  · exact checkedWitness 161 805 c947 c6198 s6198 (by decide)
  · exact checkedWitness 162 463 c953 c3300 s3300 (by decide)
  · exact checkedWitness 163 1431 c967 c11940 s11940 (by decide)
  · exact checkedWitness 164 2582 c971 c23132 s23132 (by decide)
  · exact checkedWitness 165 1552 c977 c13034 s13034 (by decide)
  · exact checkedWitness 166 99 c983 c524 s524 (by decide)
  · exact checkedWitness 167 174 c991 c1034 s1034 (by decide)
  · exact checkedWitness 168 2366 c997 c21024 s21024 (by decide)
  · exact checkedWitness 169 4211 c1009 c40094 s40094 (by decide)
  · exact checkedWitness 170 986 c1013 c7790 s7790 (by decide)
  · exact checkedWitness 171 181 c1019 c1088 s1088 (by decide)
  · exact checkedWitness 172 5802 c1021 c57204 s57204 (by decide)
  · exact checkedWitness 173 743 c1031 c5652 s5652 (by decide)
  · exact checkedWitness 174 307 c1033 c2028 s2028 (by decide)
  · exact checkedWitness 175 2067 c1039 c18044 s18044 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block176 (n : ℕ) (hl : 176 ≤ n) (hu : n ≤ 200) :
    ∃ k : ℕ, 1 ≤ k ∧ prime n ∣ primePrefixSum k ∧ prime n < primePrefixSum k := by
  interval_cases n
  · exact checkedWitness 176 354 c1049 c2384 s2384 (by decide)
  · exact checkedWitness 177 775 c1051 c5882 s5882 (by decide)
  · exact checkedWitness 178 218 c1061 c1362 s1362 (by decide)
  · exact checkedWitness 179 407 c1063 c2798 s2798 (by decide)
  · exact checkedWitness 180 323 c1069 c2142 s2142 (by decide)
  · exact checkedWitness 181 292 c1087 c1908 s1908 (by decide)
  · exact checkedWitness 182 2115 c1091 c18458 s18458 (by decide)
  · exact checkedWitness 183 424 c1093 c2940 s2940 (by decide)
  · exact checkedWitness 184 663 c1097 c4958 s4958 (by decide)
  · exact checkedWitness 185 1161 c1103 c9392 s9392 (by decide)
  · exact checkedWitness 186 497 c1109 c3548 s3548 (by decide)
  · exact checkedWitness 187 1047 c1117 c8364 s8364 (by decide)
  · exact checkedWitness 188 410 c1123 c2820 s2820 (by decide)
  · exact checkedWitness 189 316 c1129 c2090 s2090 (by decide)
  · exact checkedWitness 190 1015 c1151 c8082 s8082 (by decide)
  · exact checkedWitness 191 978 c1153 c7704 s7704 (by decide)
  · exact checkedWitness 192 636 c1163 c4722 s4722 (by decide)
  · exact checkedWitness 193 107 c1171 c588 s588 (by decide)
  · exact checkedWitness 194 1443 c1181 c12044 s12044 (by decide)
  · exact checkedWitness 195 1928 c1187 c16662 s16662 (by decide)
  · exact checkedWitness 196 636 c1193 c4722 s4722 (by decide)
  · exact checkedWitness 197 564 c1201 c4094 s4094 (by decide)
  · exact checkedWitness 198 3473 c1213 c32370 s32370 (by decide)
  · exact checkedWitness 199 3667 c1217 c34314 s34314 (by decide)
  · exact checkedWitness 200 431 c1223 c3002 s3002 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block201 (n : ℕ) (hl : 201 ≤ n) (hu : n ≤ 225) :
    ∃ k : ℕ, 1 ≤ k ∧ prime n ∣ primePrefixSum k ∧ prime n < primePrefixSum k := by
  interval_cases n
  · exact checkedWitness 201 259 c1229 c1638 s1638 (by decide)
  · exact checkedWitness 202 402 c1231 c2754 s2754 (by decide)
  · exact checkedWitness 203 171 c1237 c1020 s1020 (by decide)
  · exact checkedWitness 204 2291 c1249 c20270 s20270 (by decide)
  · exact checkedWitness 205 528 c1259 c3798 s3798 (by decide)
  · exact checkedWitness 206 44 c1277 c194 s194 (by decide)
  · exact checkedWitness 207 691 c1279 c5190 s5190 (by decide)
  · exact checkedWitness 208 1201 c1283 c9740 s9740 (by decide)
  · exact checkedWitness 209 1917 c1289 c16562 s16562 (by decide)
  · exact checkedWitness 210 336 c1291 c2268 s2268 (by decide)
  · exact checkedWitness 211 1471 c1297 c12302 s12302 (by decide)
  · exact checkedWitness 212 448 c1301 c3168 s3168 (by decide)
  · exact checkedWitness 213 987 c1303 c7794 s7794 (by decide)
  · exact checkedWitness 214 1033 c1307 c8234 s8234 (by decide)
  · exact checkedWitness 215 1211 c1319 c9818 s9818 (by decide)
  · exact checkedWitness 216 1360 c1321 c11252 s11252 (by decide)
  · exact checkedWitness 217 1954 c1327 c16938 s16938 (by decide)
  · exact checkedWitness 218 1031 c1361 c8222 s8222 (by decide)
  · exact checkedWitness 219 519 c1367 c3720 s3720 (by decide)
  · exact checkedWitness 220 3582 c1373 c33462 s33462 (by decide)
  · exact checkedWitness 221 614 c1381 c4520 s4520 (by decide)
  · exact checkedWitness 222 4608 c1399 c44270 s44270 (by decide)
  · exact checkedWitness 223 46 c1409 c200 s200 (by decide)
  · exact checkedWitness 224 611 c1423 c4508 s4508 (by decide)
  · exact checkedWitness 225 695 c1427 c5232 s5232 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block226 (n : ℕ) (hl : 226 ≤ n) (hu : n ≤ 250) :
    ∃ k : ℕ, 1 ≤ k ∧ prime n ∣ primePrefixSum k ∧ prime n < primePrefixSum k := by
  interval_cases n
  · exact checkedWitness 226 648 c1429 c4814 s4814 (by decide)
  · exact checkedWitness 227 501 c1433 c3582 s3582 (by decide)
  · exact checkedWitness 228 267 c1439 c1710 s1710 (by decide)
  · exact checkedWitness 229 1484 c1447 c12434 s12434 (by decide)
  · exact checkedWitness 230 1493 c1451 c12504 s12504 (by decide)
  · exact checkedWitness 231 1312 c1453 c10772 s10772 (by decide)
  · exact checkedWitness 232 7241 c1459 c73310 s73310 (by decide)
  · exact checkedWitness 233 754 c1471 c5738 s5738 (by decide)
  · exact checkedWitness 234 325 c1481 c2154 s2154 (by decide)
  · exact checkedWitness 235 1426 c1483 c11904 s11904 (by decide)
  · exact checkedWitness 236 2733 c1487 c24684 s24684 (by decide)
  · exact checkedWitness 237 2906 c1489 c26450 s26450 (by decide)
  · exact checkedWitness 238 940 c1493 c7412 s7412 (by decide)
  · exact checkedWitness 239 1544 c1499 c12968 s12968 (by decide)
  · exact checkedWitness 240 430 c1511 c3000 s3000 (by decide)
  · exact checkedWitness 241 280 c1523 c1812 s1812 (by decide)
  · exact checkedWitness 242 832 c1531 c6380 s6380 (by decide)
  · exact checkedWitness 243 78 c1543 c398 s398 (by decide)
  · exact checkedWitness 244 1761 c1549 c15078 s15078 (by decide)
  · exact checkedWitness 245 320 c1553 c2130 s2130 (by decide)
  · exact checkedWitness 246 2772 c1559 c25118 s25118 (by decide)
  · exact checkedWitness 247 5335 c1567 c52182 s52182 (by decide)
  · exact checkedWitness 248 2776 c1571 c25154 s25154 (by decide)
  · exact checkedWitness 249 1163 c1579 c9404 s9404 (by decide)
  · exact checkedWitness 250 2995 c1583 c27408 s27408 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block251 (n : ℕ) (hl : 251 ≤ n) (hu : n ≤ 275) :
    ∃ k : ℕ, 1 ≤ k ∧ prime n ∣ primePrefixSum k ∧ prime n < primePrefixSum k := by
  interval_cases n
  · exact checkedWitness 251 3072 c1597 c28182 s28182 (by decide)
  · exact checkedWitness 252 2299 c1601 c20354 s20354 (by decide)
  · exact checkedWitness 253 169 c1607 c1010 s1010 (by decide)
  · exact checkedWitness 254 310 c1609 c2054 s2054 (by decide)
  · exact checkedWitness 255 1290 c1613 c10568 s10568 (by decide)
  · exact checkedWitness 256 384 c1619 c2658 s2658 (by decide)
  · exact checkedWitness 257 846 c1621 c6552 s6552 (by decide)
  · exact checkedWitness 258 278 c1627 c1790 s1790 (by decide)
  · exact checkedWitness 259 1186 c1637 c9614 s9614 (by decide)
  · exact checkedWitness 260 72 c1657 c360 s360 (by decide)
  · exact checkedWitness 261 3612 c1663 c33740 s33740 (by decide)
  · exact checkedWitness 262 1475 c1667 c12348 s12348 (by decide)
  · exact checkedWitness 263 1374 c1669 c11384 s11384 (by decide)
  · exact checkedWitness 264 843 c1693 c6522 s6522 (by decide)
  · exact checkedWitness 265 2043 c1697 c17808 s17808 (by decide)
  · exact checkedWitness 266 1826 c1699 c15650 s15650 (by decide)
  · exact checkedWitness 267 386 c1709 c2664 s2664 (by decide)
  · exact checkedWitness 268 2179 c1721 c19214 s19214 (by decide)
  · exact checkedWitness 269 5340 c1723 c52238 s52238 (by decide)
  · exact checkedWitness 270 2300 c1733 c20358 s20358 (by decide)
  · exact checkedWitness 271 707 c1741 c5348 s5348 (by decide)
  · exact checkedWitness 272 4434 c1747 c42408 s42408 (by decide)
  · exact checkedWitness 273 2826 c1753 c25658 s25658 (by decide)
  · exact checkedWitness 274 195 c1759 c1188 s1188 (by decide)
  · exact checkedWitness 275 1825 c1777 c15648 s15648 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block276 (n : ℕ) (hl : 276 ≤ n) (hu : n ≤ 300) :
    ∃ k : ℕ, 1 ≤ k ∧ prime n ∣ primePrefixSum k ∧ prime n < primePrefixSum k := by
  interval_cases n
  · exact checkedWitness 276 187 c1783 c1118 s1118 (by decide)
  · exact checkedWitness 277 791 c1787 c6068 s6068 (by decide)
  · exact checkedWitness 278 3034 c1789 c27794 s27794 (by decide)
  · exact checkedWitness 279 511 c1801 c3660 s3660 (by decide)
  · exact checkedWitness 280 142 c1811 c822 s822 (by decide)
  · exact checkedWitness 281 575 c1823 c4202 s4202 (by decide)
  · exact checkedWitness 282 109 c1831 c600 s600 (by decide)
  · exact checkedWitness 283 303 c1847 c2000 s2000 (by decide)
  · exact checkedWitness 284 2077 c1861 c18128 s18128 (by decide)
  · exact checkedWitness 285 1653 c1867 c14010 s14010 (by decide)
  · exact checkedWitness 286 913 c1871 c7128 s7128 (by decide)
  · exact checkedWitness 287 4627 c1873 c44520 s44520 (by decide)
  · exact checkedWitness 288 1555 c1877 c13050 s13050 (by decide)
  · exact checkedWitness 289 97 c1879 c510 s510 (by decide)
  · exact checkedWitness 290 1906 c1889 c16448 s16448 (by decide)
  · exact checkedWitness 291 166 c1901 c984 s984 (by decide)
  · exact checkedWitness 292 3176 c1907 c29210 s29210 (by decide)
  · exact checkedWitness 293 5289 c1913 c51680 s51680 (by decide)
  · exact checkedWitness 294 2869 c1931 c26108 s26108 (by decide)
  · exact checkedWitness 295 202 c1933 c1232 s1232 (by decide)
  · exact checkedWitness 296 1245 c1949 c10142 s10142 (by decide)
  · exact checkedWitness 297 1391 c1951 c11550 s11550 (by decide)
  · exact checkedWitness 298 662 c1973 c4952 s4952 (by decide)
  · exact checkedWitness 299 998 c1979 c7902 s7902 (by decide)
  · exact checkedWitness 300 2188 c1987 c19302 s19302 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block301 (n : ℕ) (hl : 301 ≤ n) (hu : n ≤ 325) :
    ∃ k : ℕ, 1 ≤ k ∧ prime n ∣ primePrefixSum k ∧ prime n < primePrefixSum k := by
  interval_cases n
  · exact checkedWitness 301 2329 c1993 c20682 s20682 (by decide)
  · exact checkedWitness 302 2225 c1997 c19610 s19610 (by decide)
  · exact checkedWitness 303 2661 c1999 c23912 s23912 (by decide)
  · exact checkedWitness 304 260 c2003 c1658 s1658 (by decide)
  · exact checkedWitness 305 1067 c2011 c8564 s8564 (by decide)
  · exact checkedWitness 306 3137 c2017 c28808 s28808 (by decide)
  · exact checkedWitness 307 54 c2027 c252 s252 (by decide)
  · exact checkedWitness 308 2805 c2029 c25448 s25448 (by decide)
  · exact checkedWitness 309 2938 c2039 c26778 s26778 (by decide)
  · exact checkedWitness 310 473 c2053 c3360 s3360 (by decide)
  · exact checkedWitness 311 239 c2063 c1500 s1500 (by decide)
  · exact checkedWitness 312 2367 c2069 c21032 s21032 (by decide)
  · exact checkedWitness 313 1544 c2081 c12968 s12968 (by decide)
  · exact checkedWitness 314 3221 c2083 c29684 s29684 (by decide)
  · exact checkedWitness 315 2543 c2087 c22752 s22752 (by decide)
  · exact checkedWitness 316 4726 c2089 c45590 s45590 (by decide)
  · exact checkedWitness 317 3443 c2099 c32084 s32084 (by decide)
  · exact checkedWitness 318 801 c2111 c6144 s6144 (by decide)
  · exact checkedWitness 319 3516 c2113 c32790 s32790 (by decide)
  · exact checkedWitness 320 1614 c2129 c13670 s13670 (by decide)
  · exact checkedWitness 321 120 c2131 c660 s660 (by decide)
  · exact checkedWitness 322 3912 c2137 c36900 s36900 (by decide)
  · exact checkedWitness 323 1581 c2141 c13314 s13314 (by decide)
  · exact checkedWitness 324 1315 c2143 c10800 s10800 (by decide)
  · exact checkedWitness 325 289 c2153 c1880 s1880 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block326 (n : ℕ) (hl : 326 ≤ n) (hu : n ≤ 350) :
    ∃ k : ℕ, 1 ≤ k ∧ prime n ∣ primePrefixSum k ∧ prime n < primePrefixSum k := by
  interval_cases n
  · exact checkedWitness 326 1063 c2161 c8528 s8528 (by decide)
  · exact checkedWitness 327 1878 c2179 c16140 s16140 (by decide)
  · exact checkedWitness 328 3249 c2203 c30048 s30048 (by decide)
  · exact checkedWitness 329 3177 c2207 c29222 s29222 (by decide)
  · exact checkedWitness 330 5240 c2213 c51204 s51204 (by decide)
  · exact checkedWitness 331 713 c2221 c5408 s5408 (by decide)
  · exact checkedWitness 332 2585 c2237 c23168 s23168 (by decide)
  · exact checkedWitness 333 2197 c2239 c19404 s19404 (by decide)
  · exact checkedWitness 334 756 c2243 c5744 s5744 (by decide)
  · exact checkedWitness 335 4326 c2251 c41342 s41342 (by decide)
  · exact checkedWitness 336 290 c2267 c1890 s1890 (by decide)
  · exact checkedWitness 337 1985 c2269 c17240 s17240 (by decide)
  · exact checkedWitness 338 482 c2273 c3450 s3450 (by decide)
  · exact checkedWitness 339 3168 c2281 c29148 s29148 (by decide)
  · exact checkedWitness 340 2034 c2287 c17714 s17714 (by decide)
  · exact checkedWitness 341 1121 c2293 c9014 s9014 (by decide)
  · exact checkedWitness 342 273 c2297 c1754 s1754 (by decide)
  · exact checkedWitness 343 496 c2309 c3542 s3542 (by decide)
  · exact checkedWitness 344 545 c2311 c3930 s3930 (by decide)
  · exact checkedWitness 345 5316 c2333 c51972 s51972 (by decide)
  · exact checkedWitness 346 4684 c2339 c45128 s45128 (by decide)
  · exact checkedWitness 347 795 c2341 c6092 s6092 (by decide)
  · exact checkedWitness 348 2461 c2347 c21962 s21962 (by decide)
  · exact checkedWitness 349 7755 c2351 c79140 s79140 (by decide)
  · exact checkedWitness 350 1483 c2357 c12422 s12422 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block351 (n : ℕ) (hl : 351 ≤ n) (hu : n ≤ 375) :
    ∃ k : ℕ, 1 ≤ k ∧ prime n ∣ primePrefixSum k ∧ prime n < primePrefixSum k := by
  interval_cases n
  · exact checkedWitness 351 327 c2371 c2180 s2180 (by decide)
  · exact checkedWitness 352 4410 c2377 c42188 s42188 (by decide)
  · exact checkedWitness 353 4299 c2381 c41078 s41078 (by decide)
  · exact checkedWitness 354 2057 c2383 c17940 s17940 (by decide)
  · exact checkedWitness 355 4568 c2389 c43892 s43892 (by decide)
  · exact checkedWitness 356 2319 c2393 c20550 s20550 (by decide)
  · exact checkedWitness 357 2445 c2399 c21800 s21800 (by decide)
  · exact checkedWitness 358 3592 c2411 c33564 s33564 (by decide)
  · exact checkedWitness 359 4984 c2417 c48464 s48464 (by decide)
  · exact checkedWitness 360 2337 c2423 c20750 s20750 (by decide)
  · exact checkedWitness 361 3942 c2437 c37202 s37202 (by decide)
  · exact checkedWitness 362 312 c2441 c2070 s2070 (by decide)
  · exact checkedWitness 363 3912 c2447 c36900 s36900 (by decide)
  · exact checkedWitness 364 2034 c2459 c17714 s17714 (by decide)
  · exact checkedWitness 365 1285 c2467 c10502 s10502 (by decide)
  · exact checkedWitness 366 1023 c2473 c8148 s8148 (by decide)
  · exact checkedWitness 367 3499 c2477 c32604 s32604 (by decide)
  · exact checkedWitness 368 2981 c2503 c27240 s27240 (by decide)
  · exact checkedWitness 369 2479 c2521 c22112 s22112 (by decide)
  · exact checkedWitness 370 180 c2531 c1070 s1070 (by decide)
  · exact checkedWitness 371 1411 c2539 c11780 s11780 (by decide)
  · exact checkedWitness 372 3355 c2543 c31152 s31152 (by decide)
  · exact checkedWitness 373 1043 c2549 c8312 s8312 (by decide)
  · exact checkedWitness 374 518 c2551 c3710 s3710 (by decide)
  · exact checkedWitness 375 9654 c2557 c100748 s100748 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block376 (n : ℕ) (hl : 376 ≤ n) (hu : n ≤ 400) :
    ∃ k : ℕ, 1 ≤ k ∧ prime n ∣ primePrefixSum k ∧ prime n < primePrefixSum k := by
  interval_cases n
  · exact checkedWitness 376 3600 c2579 c33614 s33614 (by decide)
  · exact checkedWitness 377 1906 c2591 c16448 s16448 (by decide)
  · exact checkedWitness 378 189 c2593 c1130 s1130 (by decide)
  · exact checkedWitness 379 2150 c2609 c18900 s18900 (by decide)
  · exact checkedWitness 380 2960 c2617 c26988 s26988 (by decide)
  · exact checkedWitness 381 4274 c2621 c40824 s40824 (by decide)
  · exact checkedWitness 382 2391 c2633 c21284 s21284 (by decide)
  · exact checkedWitness 383 2008 c2647 c17468 s17468 (by decide)
  · exact checkedWitness 384 4307 c2657 c41162 s41162 (by decide)
  · exact checkedWitness 385 322 c2659 c2138 s2138 (by decide)
  · exact checkedWitness 386 2702 c2663 c24330 s24330 (by decide)
  · exact checkedWitness 387 234 c2671 c1482 s1482 (by decide)
  · exact checkedWitness 388 301 c2677 c1994 s1994 (by decide)
  · exact checkedWitness 389 2592 c2683 c23228 s23228 (by decide)
  · exact checkedWitness 390 1377 c2687 c11412 s11412 (by decide)
  · exact checkedWitness 391 376 c2689 c2580 s2580 (by decide)
  · exact checkedWitness 392 3095 c2693 c28440 s28440 (by decide)
  · exact checkedWitness 393 5522 c2699 c54288 s54288 (by decide)
  · exact checkedWitness 394 3397 c2707 c31568 s31568 (by decide)
  · exact checkedWitness 395 813 c2711 c6258 s6258 (by decide)
  · exact checkedWitness 396 1213 c2713 c9834 s9834 (by decide)
  · exact checkedWitness 397 186 c2719 c1110 s1110 (by decide)
  · exact checkedWitness 398 822 c2729 c6318 s6318 (by decide)
  · exact checkedWitness 399 2715 c2731 c24470 s24470 (by decide)
  · exact checkedWitness 400 3470 c2741 c32354 s32354 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block401 (n : ℕ) (hl : 401 ≤ n) (hu : n ≤ 425) :
    ∃ k : ℕ, 1 ≤ k ∧ prime n ∣ primePrefixSum k ∧ prime n < primePrefixSum k := by
  interval_cases n
  · exact checkedWitness 401 2362 c2749 c21012 s21012 (by decide)
  · exact checkedWitness 402 1428 c2753 c11924 s11924 (by decide)
  · exact checkedWitness 403 2710 c2767 c24414 s24414 (by decide)
  · exact checkedWitness 404 995 c2777 c7878 s7878 (by decide)
  · exact checkedWitness 405 1724 c2789 c14732 s14732 (by decide)
  · exact checkedWitness 406 1897 c2791 c16362 s16362 (by decide)
  · exact checkedWitness 407 6225 c2797 c61934 s61934 (by decide)
  · exact checkedWitness 408 1907 c2801 c16452 s16452 (by decide)
  · exact checkedWitness 409 7586 c2803 c77238 s77238 (by decide)
  · exact checkedWitness 410 1127 c2819 c9068 s9068 (by decide)
  · exact checkedWitness 411 372 c2833 c2544 s2544 (by decide)
  · exact checkedWitness 412 3400 c2837 c31602 s31602 (by decide)
  · exact checkedWitness 413 2806 c2843 c25454 s25454 (by decide)
  · exact checkedWitness 414 144 c2851 c828 s828 (by decide)
  · exact checkedWitness 415 6089 c2857 c60344 s60344 (by decide)
  · exact checkedWitness 416 3583 c2861 c33470 s33470 (by decide)
  · exact checkedWitness 417 510 c2879 c3644 s3644 (by decide)
  · exact checkedWitness 418 161 c2887 c948 s948 (by decide)
  · exact checkedWitness 419 2169 c2897 c19088 s19088 (by decide)
  · exact checkedWitness 420 2291 c2903 c20270 s20270 (by decide)
  · exact checkedWitness 421 2865 c2909 c26042 s26042 (by decide)
  · exact checkedWitness 422 2012 c2917 c17490 s17490 (by decide)
  · exact checkedWitness 423 3058 c2927 c28028 s28028 (by decide)
  · exact checkedWitness 424 1972 c2939 c17108 s17108 (by decide)
  · exact checkedWitness 425 555 c2953 c4020 s4020 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block426 (n : ℕ) (hl : 426 ≤ n) (hu : n ≤ 450) :
    ∃ k : ℕ, 1 ≤ k ∧ prime n ∣ primePrefixSum k ∧ prime n < primePrefixSum k := by
  interval_cases n
  · exact checkedWitness 426 3816 c2957 c35924 s35924 (by decide)
  · exact checkedWitness 427 251 c2963 c1598 s1598 (by decide)
  · exact checkedWitness 428 2420 c2969 c21564 s21564 (by decide)
  · exact checkedWitness 429 1339 c2971 c11058 s11058 (by decide)
  · exact checkedWitness 430 4713 c2999 c45434 s45434 (by decide)
  · exact checkedWitness 431 1493 c3001 c12504 s12504 (by decide)
  · exact checkedWitness 432 1156 c3011 c9342 s9342 (by decide)
  · exact checkedWitness 433 2129 c3019 c18618 s18618 (by decide)
  · exact checkedWitness 434 3825 c3023 c36008 s36008 (by decide)
  · exact checkedWitness 435 2633 c3037 c23670 s23670 (by decide)
  · exact checkedWitness 436 1258 c3041 c10260 s10260 (by decide)
  · exact checkedWitness 437 8556 c3049 c88212 s88212 (by decide)
  · exact checkedWitness 438 1943 c3061 c16832 s16832 (by decide)
  · exact checkedWitness 439 1925 c3067 c16650 s16650 (by decide)
  · exact checkedWitness 440 5399 c3079 c52904 s52904 (by decide)
  · exact checkedWitness 441 2442 c3083 c21768 s21768 (by decide)
  · exact checkedWitness 442 6839 c3089 c68814 s68814 (by decide)
  · exact checkedWitness 443 403 c3109 c2768 s2768 (by decide)
  · exact checkedWitness 444 4706 c3119 c45344 s45344 (by decide)
  · exact checkedWitness 445 505 c3121 c3614 s3614 (by decide)
  · exact checkedWitness 446 2381 c3137 c21180 s21180 (by decide)
  · exact checkedWitness 447 3811 c3163 c35870 s35870 (by decide)
  · exact checkedWitness 448 451 c3167 c3188 s3188 (by decide)
  · exact checkedWitness 449 55 c3169 c258 s258 (by decide)
  · exact checkedWitness 450 3202 c3181 c29474 s29474 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block451 (n : ℕ) (hl : 451 ≤ n) (hu : n ≤ 475) :
    ∃ k : ℕ, 1 ≤ k ∧ prime n ∣ primePrefixSum k ∧ prime n < primePrefixSum k := by
  interval_cases n
  · exact checkedWitness 451 655 c3187 c4904 s4904 (by decide)
  · exact checkedWitness 452 1811 c3191 c15512 s15512 (by decide)
  · exact checkedWitness 453 7059 c3203 c71318 s71318 (by decide)
  · exact checkedWitness 454 2570 c3209 c23030 s23030 (by decide)
  · exact checkedWitness 455 1236 c3217 c10070 s10070 (by decide)
  · exact checkedWitness 456 4126 c3221 c39192 s39192 (by decide)
  · exact checkedWitness 457 5328 c3229 c52104 s52104 (by decide)
  · exact checkedWitness 458 252 c3251 c1602 s1602 (by decide)
  · exact checkedWitness 459 2304 c3253 c20394 s20394 (by decide)
  · exact checkedWitness 460 12128 c3257 c129582 s129582 (by decide)
  · exact checkedWitness 461 13443 c3259 c145268 s145268 (by decide)
  · exact checkedWitness 462 1165 c3271 c9420 s9420 (by decide)
  · exact checkedWitness 463 1673 c3299 c14244 s14244 (by decide)
  · exact checkedWitness 464 125 c3301 c692 s692 (by decide)
  · exact checkedWitness 465 5762 c3307 c56822 s56822 (by decide)
  · exact checkedWitness 466 3327 c3313 c30854 s30854 (by decide)
  · exact checkedWitness 467 8376 c3319 c86162 s86162 (by decide)
  · exact checkedWitness 468 2819 c3323 c25602 s25602 (by decide)
  · exact checkedWitness 469 12887 c3329 c138518 s138518 (by decide)
  · exact checkedWitness 470 3371 c3331 c31268 s31268 (by decide)
  · exact checkedWitness 471 207 c3343 c1280 s1280 (by decide)
  · exact checkedWitness 472 1514 c3347 c12672 s12672 (by decide)
  · exact checkedWitness 473 2152 c3359 c18914 s18914 (by decide)
  · exact checkedWitness 474 4457 c3361 c42644 s42644 (by decide)
  · exact checkedWitness 475 2920 c3371 c26634 s26634 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block476 (n : ℕ) (hl : 476 ≤ n) (hu : n ≤ 500) :
    ∃ k : ℕ, 1 ≤ k ∧ prime n ∣ primePrefixSum k ∧ prime n < primePrefixSum k := by
  interval_cases n
  · exact checkedWitness 476 4149 c3373 c39410 s39410 (by decide)
  · exact checkedWitness 477 7938 c3389 c81084 s81084 (by decide)
  · exact checkedWitness 478 4382 c3391 c41912 s41912 (by decide)
  · exact checkedWitness 479 5130 c3407 c49958 s49958 (by decide)
  · exact checkedWitness 480 10809 c3413 c114218 s114218 (by decide)
  · exact checkedWitness 481 898 c3433 c6984 s6984 (by decide)
  · exact checkedWitness 482 557 c3449 c4028 s4028 (by decide)
  · exact checkedWitness 483 2333 c3457 c20720 s20720 (by decide)
  · exact checkedWitness 484 6390 c3461 c63720 s63720 (by decide)
  · exact checkedWitness 485 4578 c3463 c43992 s43992 (by decide)
  · exact checkedWitness 486 1527 c3467 c12810 s12810 (by decide)
  · exact checkedWitness 487 594 c3469 c4350 s4350 (by decide)
  · exact checkedWitness 488 3970 c3491 c37508 s37508 (by decide)
  · exact checkedWitness 489 938 c3499 c7370 s7370 (by decide)
  · exact checkedWitness 490 1516 c3511 c12698 s12698 (by decide)
  · exact checkedWitness 491 2592 c3517 c23228 s23228 (by decide)
  · exact checkedWitness 492 986 c3527 c7790 s7790 (by decide)
  · exact checkedWitness 493 1985 c3529 c17240 s17240 (by decide)
  · exact checkedWitness 494 11542 c3533 c122744 s122744 (by decide)
  · exact checkedWitness 495 129 c3539 c728 s728 (by decide)
  · exact checkedWitness 496 1295 c3541 c10614 s10614 (by decide)
  · exact checkedWitness 497 474 c3547 c3362 s3362 (by decide)
  · exact checkedWitness 498 1518 c3557 c12714 s12714 (by decide)
  · exact checkedWitness 499 2246 c3559 c19854 s19854 (by decide)
  · exact checkedWitness 500 6789 c3571 c68210 s68210 (by decide)

theorem OMA.solution : OMA.R_oeis_a167790_R1.H1 := by
  intro n hn hmax
  let b := (n - 1) / 25
  have hlo : 25 * b + 1 ≤ n := by dsimp [b]; omega
  have hhi : n ≤ 25 * b + 25 := by dsimp [b]; omega
  have hb : b < 20 := by dsimp [b]; omega
  clear_value b
  interval_cases b
  · exact block1 n (by omega) (by omega)
  · exact block26 n (by omega) (by omega)
  · exact block51 n (by omega) (by omega)
  · exact block76 n (by omega) (by omega)
  · exact block101 n (by omega) (by omega)
  · exact block126 n (by omega) (by omega)
  · exact block151 n (by omega) (by omega)
  · exact block176 n (by omega) (by omega)
  · exact block201 n (by omega) (by omega)
  · exact block226 n (by omega) (by omega)
  · exact block251 n (by omega) (by omega)
  · exact block276 n (by omega) (by omega)
  · exact block301 n (by omega) (by omega)
  · exact block326 n (by omega) (by omega)
  · exact block351 n (by omega) (by omega)
  · exact block376 n (by omega) (by omega)
  · exact block401 n (by omega) (by omega)
  · exact block426 n (by omega) (by omega)
  · exact block451 n (by omega) (by omega)
  · exact block476 n (by omega) (by omega)
