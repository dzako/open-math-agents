import OMAReductions.R_oeis_a291056_R1

open OMA.S_oeis_a291056

private def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if d * d > p then true
    else if p % d == 0 then false
    else noDiv p fuel (d + 1)

private lemma noDiv_true_sound (p : ℕ) :
    ∀ fuel d, noDiv p fuel d = true → p < (d + fuel) * (d + fuel) →
      ∀ k, d ≤ k → k * k ≤ p → ¬ k ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d _ hlt k hdk hkk; nlinarith
  | succ fuel ih =>
    intro d hnd hlt k hdk hkk hdvd
    simp only [noDiv] at hnd
    split_ifs at hnd with h1 h2
    · nlinarith
    · by_cases hkd : k = d
      · subst hkd
        simp only [beq_iff_eq] at h2
        exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) hnd (by ring_nf at hlt ⊢; omega) k (by omega) hkk hdvd

private lemma noDiv_false_sound (p : ℕ) :
    ∀ fuel d, 2 ≤ d → noDiv p fuel d = false → ∃ k, 2 ≤ k ∧ k * k ≤ p ∧ k ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d _ h; simp [noDiv] at h
  | succ fuel ih =>
    intro d hd hnd
    simp only [noDiv] at hnd
    split_ifs at hnd with h1 h2
    · exact ⟨d, hd, by omega, Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)⟩
    · exact ih (d + 1) (by omega) hnd

private lemma prime_of_noDiv {p : ℕ} (hp2 : 2 ≤ p) (hplt : p < 1024)
    (hnd : noDiv p 32 2 = true) : p.Prime := by
  by_contra hcomp
  have hp1 : p ≠ 1 := by omega
  have hr : p.minFac.Prime := Nat.minFac_prime hp1
  have hrd : p.minFac ∣ p := Nat.minFac_dvd p
  have hrsq : p.minFac * p.minFac ≤ p := by
    have := Nat.minFac_sq_le_self (by omega) hcomp
    nlinarith
  exact noDiv_true_sound p 32 2 hnd (by omega) p.minFac hr.two_le hrsq hrd

private lemma not_prime_of_noDiv_false {p : ℕ} (hnd : noDiv p 32 2 = false) : ¬ p.Prime := by
  intro hp
  obtain ⟨k, hk2, hksq, hkdvd⟩ := noDiv_false_sound p 32 2 (le_refl 2) hnd
  rcases hp.eq_one_or_self_of_dvd k hkdvd with h1 | hself
  · omega
  · nlinarith

private def checkNoPrimeBetween : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, cur =>
    if cur < 2 || !noDiv cur 32 2 then checkNoPrimeBetween fuel (cur + 1) else false

private lemma checkNoPrimeBetween_sound :
    ∀ fuel cur, checkNoPrimeBetween fuel cur = true →
      ∀ q, cur ≤ q → q < cur + fuel → ¬ q.Prime := by
  intro fuel
  induction fuel with
  | zero => intro cur _ q h1 h2; omega
  | succ fuel ih =>
    intro cur h q h1 h2
    simp only [checkNoPrimeBetween] at h
    split_ifs at h with hnp
    by_cases hq : q = cur
    · subst hq
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hnp
      rcases hnp with hlt2 | hnd
      · intro hp; have := hp.two_le; omega
      · exact not_prime_of_noDiv_false hnd
    · exact ih (cur + 1) h q (by omega) (by omega)

private def checkPrimeStep (prev p : ℕ) : Bool :=
  prev < p && p < 1024 && 2 ≤ p && noDiv p 32 2 &&
  checkNoPrimeBetween (p - prev - 1) (prev + 1)

private def checkPrimesList : ℕ → List ℕ → Bool
  | prev, [] => prev == 941
  | prev, [p1] => checkPrimeStep prev p1 && p1 == 941
  | prev, [p1, p2] => checkPrimeStep prev p1 && checkPrimeStep p1 p2 && p2 == 941
  | prev, [p1, p2, p3] => checkPrimeStep prev p1 && checkPrimeStep p1 p2 && checkPrimeStep p2 p3 && p3 == 941
  | prev, p1 :: p2 :: p3 :: p4 :: rest =>
    if checkPrimeStep prev p1 && checkPrimeStep p1 p2 &&
       checkPrimeStep p2 p3 && checkPrimeStep p3 p4 then
      checkPrimesList p4 rest
    else false

private def checkPrimesList1 : ℕ → List ℕ → Bool
  | prev, [] => prev == 941
  | prev, p :: rest => if checkPrimeStep prev p then checkPrimesList1 p rest else false

private lemma checkPrimesList_imp_1 :
    ∀ (l : List ℕ) (prev : ℕ), checkPrimesList prev l = true → checkPrimesList1 prev l = true
  | [], prev, h => by simpa [checkPrimesList, checkPrimesList1] using h
  | [p1], prev, h => by
      simp only [checkPrimesList, Bool.and_eq_true, beq_iff_eq] at h
      simp only [checkPrimesList1, h.1, ↓reduceIte, beq_iff_eq]; exact h.2
  | [p1, p2], prev, h => by
      simp only [checkPrimesList, Bool.and_eq_true, beq_iff_eq] at h
      simp only [checkPrimesList1, h.1.1, h.1.2, ↓reduceIte, beq_iff_eq]; exact h.2
  | [p1, p2, p3], prev, h => by
      simp only [checkPrimesList, Bool.and_eq_true, beq_iff_eq] at h
      simp only [checkPrimesList1, h.1.1.1, h.1.1.2, h.1.2, ↓reduceIte, beq_iff_eq]; exact h.2
  | p1 :: p2 :: p3 :: p4 :: rest, prev, h => by
      simp only [checkPrimesList] at h
      split_ifs at h with h4
      simp only [Bool.and_eq_true] at h4
      simp only [checkPrimesList1, h4.1.1.1, h4.1.1.2, h4.1.2, h4.2, ↓reduceIte]
      exact checkPrimesList_imp_1 rest p4 h
termination_by l => l.length

private def primes941 : List ℕ := [
  2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941
]

private theorem primes941_ok : checkPrimesList 0 primes941 = true := by rfl

private def divOut (p : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, m, e => (m, e)
  | fuel + 1, m, e => if m % p == 0 then divOut p fuel (m / p) (e + 1) else (m, e)

private lemma divOut_sound {p : ℕ} (hp : 2 ≤ p) :
    ∀ fuel m e, 0 < m → m < 2 ^ fuel →
      let res := divOut p fuel m e
      p ^ res.2 * res.1 = p ^ e * m ∧ ¬ p ∣ res.1 ∧ 0 < res.1 ∧ res.1 ≤ m := by
  intro fuel
  induction fuel with
  | zero => intro m _ hm hlt; omega
  | succ fuel ih =>
    intro m e hm hlt
    simp only [divOut]
    by_cases hmod : m % p = 0
    · simp only [beq_iff_eq, hmod, ↓reduceIte]
      have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero hmod
      have hdiv_pos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hdvd) (by omega)
      have hdiv_lt : m / p < 2 ^ fuel := by
        have h2 : 2 * (m / p) ≤ m := by
          have := Nat.mul_div_le m p; nlinarith
        rw [pow_succ'] at hlt; omega
      have hsub := ih (m / p) (e + 1) hdiv_pos hdiv_lt
      refine ⟨?_, hsub.2.1, hsub.2.2.1, le_trans hsub.2.2.2 (Nat.div_le_self m p)⟩
      rw [hsub.1, pow_succ, mul_assoc, Nat.mul_div_cancel' hdvd]
    · simp only [beq_iff_eq, hmod, ↓reduceIte]
      exact ⟨trivial, fun hdvd => hmod (Nat.mod_eq_zero_of_dvd hdvd), hm, le_refl m⟩

private def omegaStep (p m cnt : ℕ) (sqf : Bool) : ℕ × ℕ × Bool :=
  if m % p == 0 then
    let res := divOut p 20 m 0
    (res.1, cnt + res.2, sqf && (res.2 == 1))
  else (m, cnt, sqf)

private def omegaLoop1 : List ℕ → ℕ → ℕ → Bool → ℕ × Bool
  | [], m, cnt, sqf => (if m == 1 then cnt else cnt + 1, sqf)
  | p :: rest, m, cnt, sqf =>
    if p * p > m then (if m == 1 then cnt else cnt + 1, sqf)
    else
      let st := omegaStep p m cnt sqf
      omegaLoop1 rest st.1 st.2.1 st.2.2

private def omegaLoop : List ℕ → ℕ → ℕ → Bool → ℕ × Bool
  | [], m, cnt, sqf => (if m == 1 then cnt else cnt + 1, sqf)
  | [p1], m, cnt, sqf => omegaLoop1 [p1] m cnt sqf
  | [p1, p2], m, cnt, sqf => omegaLoop1 [p1, p2] m cnt sqf
  | [p1, p2, p3], m, cnt, sqf => omegaLoop1 [p1, p2, p3] m cnt sqf
  | p1 :: p2 :: p3 :: p4 :: rest, m, cnt, sqf =>
    if p1 * p1 > m then (if m == 1 then cnt else cnt + 1, sqf)
    else
      let s1 := omegaStep p1 m cnt sqf
      if p2 * p2 > s1.1 then (if s1.1 == 1 then s1.2.1 else s1.2.1 + 1, s1.2.2)
      else
        let s2 := omegaStep p2 s1.1 s1.2.1 s1.2.2
        if p3 * p3 > s2.1 then (if s2.1 == 1 then s2.2.1 else s2.2.1 + 1, s2.2.2)
        else
          let s3 := omegaStep p3 s2.1 s2.2.1 s2.2.2
          if p4 * p4 > s3.1 then (if s3.1 == 1 then s3.2.1 else s3.2.1 + 1, s3.2.2)
          else
            let s4 := omegaStep p4 s3.1 s3.2.1 s3.2.2
            omegaLoop rest s4.1 s4.2.1 s4.2.2

private lemma omegaLoop_eq_1 :
    ∀ (l : List ℕ) (m cnt : ℕ) (sqf : Bool),
      omegaLoop l m cnt sqf = omegaLoop1 l m cnt sqf
  | [], _, _, _ => rfl
  | [_], _, _, _ => rfl
  | [_, _], _, _, _ => rfl
  | [_, _, _], _, _, _ => rfl
  | p1 :: p2 :: p3 :: p4 :: rest, m, cnt, sqf => by
      simp only [omegaLoop, omegaLoop1]
      split_ifs <;> try rfl
      exact omegaLoop_eq_1 rest _ _ _
termination_by l => l.length

private def omegaSqf (m : ℕ) : ℕ × Bool := omegaLoop primes941 m 0 true

private lemma prime_or_one_of_no_small_prime {m bound : ℕ} (hm : 0 < m)
    (hb : m < bound * bound) (hno : ∀ q, q.Prime → q < bound → ¬ q ∣ m) :
    m = 1 ∨ m.Prime := by
  by_cases hm1 : m = 1
  · exact Or.inl hm1
  · right
    by_contra hcomp
    have hr : m.minFac.Prime := Nat.minFac_prime hm1
    have hrd : m.minFac ∣ m := Nat.minFac_dvd m
    have hrsq : m.minFac * m.minFac ≤ m := by
      have := Nat.minFac_sq_le_self (by omega) hcomp
      nlinarith
    exact hno m.minFac hr (by nlinarith) hrd

private lemma primeFactorsList_pow_len {p : ℕ} (hp : p.Prime) :
    ∀ e : ℕ, (Nat.primeFactorsList (p ^ e)).length = e
  | 0 => by simp
  | e + 1 => by
      rw [pow_succ]
      have hperm := Nat.perm_primeFactorsList_mul (pow_ne_zero e hp.ne_zero) hp.ne_zero
      rw [hperm.length_eq, List.length_append, primeFactorsList_pow_len hp e, Nat.primeFactorsList_prime hp]
      simp

private lemma omegaLoop1_sound :
    ∀ (l : List ℕ) (prev m cnt : ℕ) (sqf : Bool),
      checkPrimesList1 prev l = true →
      0 < m → m ≤ 885480 →
      (∀ q, q.Prime → q ≤ prev → ¬ q ∣ m) →
      let res := omegaLoop1 l m cnt sqf
      res.1 = cnt + (Nat.primeFactorsList m).length ∧
      (res.2 = true ↔ sqf = true ∧ Squarefree m) := by
  intro l
  induction l with
  | nil =>
    intro prev m cnt sqf hchk hm0 hmle hno
    simp only [checkPrimesList1, beq_iff_eq] at hchk
    subst hchk
    have hor : m = 1 ∨ m.Prime :=
      prime_or_one_of_no_small_prime (bound := 941) hm0 (by omega)
        (fun q hq hlt => hno q hq (by omega))
    simp only [omegaLoop1]
    rcases hor with rfl | hp
    · simp [Squarefree]
    · have hne1 : m ≠ 1 := hp.ne_one
      simp only [beq_iff_eq, hne1, ↓reduceIte, Nat.primeFactorsList_prime hp, List.length_singleton,
        hp.squarefree, and_true]
  | cons p rest ih =>
    intro prev m cnt sqf hchk hm0 hmle hno
    simp only [checkPrimesList1] at hchk
    split_ifs at hchk with hstep
    simp only [checkPrimeStep, Bool.and_eq_true, decide_eq_true_eq] at hstep
    rcases hstep with ⟨⟨⟨⟨hlt, plt⟩, hp2⟩, hpnd⟩, hmid⟩
    have hp : p.Prime := prime_of_noDiv hp2 plt hpnd
    simp only [omegaLoop1]
    by_cases hgt : p * p > m
    · simp only [hgt, ↓reduceIte]
      have hno_p : ∀ q, q.Prime → q < p → ¬ q ∣ m := by
        intro q hq hqp
        by_cases hqprev : q ≤ prev
        · exact hno q hq hqprev
        · exfalso
          exact checkNoPrimeBetween_sound (p - prev - 1) (prev + 1) hmid q (by omega) (by omega) hq
      have hor : m = 1 ∨ m.Prime := prime_or_one_of_no_small_prime hm0 hgt hno_p
      rcases hor with rfl | hpm
      · simp [Squarefree]
      · have hne1 : m ≠ 1 := hpm.ne_one
        simp only [beq_iff_eq, hne1, ↓reduceIte, Nat.primeFactorsList_prime hpm, List.length_singleton,
          hpm.squarefree, and_true]
    · simp only [hgt, ↓reduceIte]
      simp only [omegaStep]
      by_cases hmod : m % p = 0
      · simp only [beq_iff_eq, hmod, ↓reduceIte]
        have hdo := divOut_sound hp2 20 m 0 hm0 (by omega)
        set m' := (divOut p 20 m 0).1
        set e := (divOut p 20 m 0).2
        have hm_eq : p ^ e * m' = m := by simpa [m', e] using hdo.1
        have hndvd : ¬ p ∣ m' := hdo.2.1
        have hm'0 : 0 < m' := hdo.2.2.1
        have hm'le : m' ≤ 885480 := le_trans hdo.2.2.2 hmle
        have hno' : ∀ q, q.Prime → q ≤ p → ¬ q ∣ m' := by
          intro q hq hqp hqm'
          by_cases hqeq : q = p
          · subst hqeq; exact hndvd hqm'
          · by_cases hqprev : q ≤ prev
            · exact hno q hq hqprev (dvd_trans hqm' ⟨p ^ e, by rw [← hm_eq, mul_comm]⟩)
            · exact checkNoPrimeBetween_sound (p - prev - 1) (prev + 1) hmid q (by omega) (by omega) hq
        have hrec := ih p m' (cnt + e) (sqf && (e == 1)) hchk hm'0 hm'le hno'
        have hcop : Nat.Coprime (p ^ e) m' := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
        have he_pos : 1 ≤ e := by
          by_contra h0
          have he0 : e = 0 := by omega
          rw [he0, pow_zero, one_mul] at hm_eq
          rw [hm_eq] at hndvd
          exact hndvd (Nat.dvd_of_mod_eq_zero hmod)
        have hlen_pe : (Nat.primeFactorsList (p ^ e)).length = e := primeFactorsList_pow_len hp e
        have hlen_mul : (Nat.primeFactorsList m).length = e + (Nat.primeFactorsList m').length := by
          rw [← hm_eq]
          have hperm := Nat.perm_primeFactorsList_mul (pow_ne_zero e hp.ne_zero) hm'0.ne'
          rw [hperm.length_eq, List.length_append, hlen_pe]
        have hsqf_iff : Squarefree m ↔ e = 1 ∧ Squarefree m' := by
          rw [← hm_eq, Nat.squarefree_mul hcop]
          constructor
          · rintro ⟨hspe, hsm'⟩
            refine ⟨?_, hsm'⟩
            by_contra hne1
            have he2 : 2 ≤ e := by omega
            have hp2dvd : p * p ∣ p ^ e := by
              rw [← sq]
              exact pow_dvd_pow p he2
            exact hp.not_isUnit (hspe p hp2dvd)
          · rintro ⟨he1, hsm'⟩
            rw [he1, pow_one]
            exact ⟨hp.squarefree, hsm'⟩
        refine ⟨?_, ?_⟩
        · rw [hrec.1, hlen_mul]; omega
        · rw [hrec.2, Bool.and_eq_true, beq_iff_eq, hsqf_iff]; tauto
      · simp only [beq_iff_eq, hmod, ↓reduceIte]
        have hno' : ∀ q, q.Prime → q ≤ p → ¬ q ∣ m := by
          intro q hq hqp hqm
          by_cases hqeq : q = p
          · subst hqeq; exact hmod (Nat.mod_eq_zero_of_dvd hqm)
          · by_cases hqprev : q ≤ prev
            · exact hno q hq hqprev hqm
            · exact checkNoPrimeBetween_sound (p - prev - 1) (prev + 1) hmid q (by omega) (by omega) hq
        exact ih p m cnt sqf hchk hm0 hmle hno'

private lemma omegaSqf_sound {m : ℕ} (hm0 : 0 < m) (hmle : m ≤ 885480) :
    (omegaSqf m).1 = (Nat.primeFactorsList m).length ∧
    ((omegaSqf m).2 = true ↔ Squarefree m) := by
  have h := omegaLoop1_sound primes941 0 m 0 true (checkPrimesList_imp_1 primes941 0 primes941_ok) hm0 hmle
    (fun q hq hle => by have := hq.two_le; omega)
  simpa [omegaSqf, omegaLoop_eq_1] using h


private lemma pow_le_prod_of_all_ge {p : ℕ} :
    ∀ (l : List ℕ), (∀ q ∈ l, p ≤ q) → p ^ l.length ≤ l.prod
  | [], _ => by simp
  | q :: qs, hge => by
      simp only [List.length_cons, List.prod_cons, pow_succ']
      exact Nat.mul_le_mul (hge q (by simp)) (pow_le_prod_of_all_ge qs (fun x hx => hge x (by simp [hx])))

private lemma pow_le_of_all_ge {m p : ℕ} (hm : 0 < m)
    (hge : ∀ q ∈ m.primeFactorsList, p ≤ q) :
    p ^ m.primeFactorsList.length ≤ m := by
  exact le_trans (pow_le_prod_of_all_ge m.primeFactorsList hge) (Nat.prod_primeFactorsList hm.ne').le

private def checkLoop1 (r : ℕ) : List ℕ → ℕ → ℕ → Bool → Option Bool
  | [], m, cnt, sqf =>
    if m == 1 then (if cnt == r then some sqf else none)
    else if cnt + 1 == r then some sqf else none
  | p :: rest, m, cnt, sqf =>
    if cnt > r then none
    else if m == 1 then (if cnt == r then some sqf else none)
    else if cnt == r then none
    else if p ^ (r - cnt) > m then none
    else if p * p > m then (if cnt + 1 == r then some sqf else none)
    else
      let st := omegaStep p m cnt sqf
      checkLoop1 r rest st.1 st.2.1 st.2.2

private lemma checkLoop1_eq_omegaLoop1 (r : ℕ) :
    ∀ (l : List ℕ) (prev m cnt : ℕ) (sqf : Bool),
      checkPrimesList1 prev l = true →
      0 < m → m ≤ 885480 →
      (∀ q, q.Prime → q ≤ prev → ¬ q ∣ m) →
      checkLoop1 r l m cnt sqf =
        if (omegaLoop1 l m cnt sqf).1 == r then some (omegaLoop1 l m cnt sqf).2 else none := by
  intro l
  induction l with
  | nil =>
    intro prev m cnt sqf _ _ _ _
    simp only [checkLoop1, omegaLoop1]
    split_ifs <;> rfl
  | cons p rest ih =>
    intro prev m cnt sqf hchk hm0 hmle hno
    have hsound := omegaLoop1_sound (p :: rest) prev m cnt sqf hchk hm0 hmle hno
    simp only [checkPrimesList1] at hchk
    split_ifs at hchk with hstep
    simp only [checkPrimeStep, Bool.and_eq_true, decide_eq_true_eq] at hstep
    rcases hstep with ⟨⟨⟨⟨hlt, plt⟩, hp2⟩, hpnd⟩, hmid⟩
    have hp : p.Prime := prime_of_noDiv hp2 plt hpnd
    have hno_p : ∀ q, q.Prime → q < p → ¬ q ∣ m := by
      intro q hq hqp
      by_cases hqprev : q ≤ prev
      · exact hno q hq hqprev
      · exfalso
        exact checkNoPrimeBetween_sound (p - prev - 1) (prev + 1) hmid q (by omega) (by omega) hq
    simp only [checkLoop1]
    by_cases hgt_r : cnt > r
    · simp only [hgt_r, ↓reduceIte]
      have hne : (omegaLoop1 (p :: rest) m cnt sqf).1 ≠ r := by omega
      simp [hne]
    · simp only [hgt_r, ↓reduceIte]
      by_cases hm1 : m = 1
      · subst hm1
        have hlen0 : (Nat.primeFactorsList 1).length = 0 := by simp
        have h1 : (omegaLoop1 (p :: rest) 1 cnt sqf).1 = cnt := by rw [hsound.1, hlen0, add_zero]
        have h2 : (omegaLoop1 (p :: rest) 1 cnt sqf).2 = sqf := by
          have : (omegaLoop1 (p :: rest) 1 cnt sqf).2 = true ↔ sqf = true := by
            simpa [Squarefree] using hsound.2
          cases hsq : (omegaLoop1 (p :: rest) 1 cnt sqf).2 <;> cases sqf <;> simp_all
        simp [h1, h2]
      · simp only [beq_iff_eq, hm1, ↓reduceIte]
        have hlen_pos : 1 ≤ (Nat.primeFactorsList m).length := by
          have hmem : m.minFac ∈ m.primeFactorsList :=
            (Nat.mem_primeFactorsList hm0.ne').mpr ⟨Nat.minFac_prime hm1, Nat.minFac_dvd m⟩
          exact List.length_pos_of_mem hmem
        by_cases hcr : cnt = r
        · subst hcr
          have hne : (omegaLoop1 (p :: rest) m cnt sqf).1 ≠ cnt := by omega
          simp [hne]
        · simp only [hcr, ↓reduceIte]
          by_cases hpow : p ^ (r - cnt) > m
          · simp only [hpow, ↓reduceIte]
            have hge : ∀ q ∈ m.primeFactorsList, p ≤ q := by
              intro q hq
              obtain ⟨hqp, hqdvd⟩ := (Nat.mem_primeFactorsList hm0.ne').mp hq
              by_contra hltp
              exact hno_p q hqp (by omega) hqdvd
            have hple : p ^ m.primeFactorsList.length ≤ m := pow_le_of_all_ge hm0 hge
            have hlt_len : m.primeFactorsList.length < r - cnt := by
              by_contra! hge_len
              have h1 : p ^ (r - cnt) ≤ p ^ m.primeFactorsList.length :=
                Nat.pow_le_pow_right (by omega) hge_len
              omega
            have hne : (omegaLoop1 (p :: rest) m cnt sqf).1 ≠ r := by omega
            simp [hne]
          · simp only [hpow, ↓reduceIte]
            by_cases hpp : p * p > m
            · simp only [hpp, ↓reduceIte, omegaLoop1, beq_iff_eq, hm1]
            · simp only [hpp, ↓reduceIte, omegaLoop1]
              simp only [omegaStep]
              by_cases hmod : m % p = 0
              · simp only [beq_iff_eq, hmod, ↓reduceIte]
                have hdo := divOut_sound hp2 20 m 0 hm0 (by omega)
                set m' := (divOut p 20 m 0).1
                set e := (divOut p 20 m 0).2
                have hm_eq : p ^ e * m' = m := by simpa [m', e] using hdo.1
                have hno' : ∀ q, q.Prime → q ≤ p → ¬ q ∣ m' := by
                  intro q hq hqp hqm'
                  by_cases hqeq : q = p
                  · subst hqeq; exact hdo.2.1 hqm'
                  · exact hno_p q hq (by omega) (dvd_trans hqm' ⟨p ^ e, by rw [← hm_eq, mul_comm]⟩)
                simpa only [beq_iff_eq] using ih p m' (cnt + e) (sqf && (e == 1)) hchk hdo.2.2.1 (le_trans hdo.2.2.2 hmle) hno'
              · simp only [beq_iff_eq, hmod, ↓reduceIte]
                have hno' : ∀ q, q.Prime → q ≤ p → ¬ q ∣ m := by
                  intro q hq hqp hqm
                  by_cases hqeq : q = p
                  · subst hqeq; exact hmod (Nat.mod_eq_zero_of_dvd hqm)
                  · exact hno_p q hq (by omega) hqm
                simpa only [beq_iff_eq] using ih p m cnt sqf hchk hm0 hmle hno'

private def omegaCheck (r m : ℕ) : Option Bool := checkLoop1 r primes941 m 0 true

private lemma omegaCheck_eq (r : ℕ) {m : ℕ} (hm0 : 0 < m) (hmle : m ≤ 885480) :
    omegaCheck r m = if (omegaSqf m).1 == r then some (omegaSqf m).2 else none := by
  simp only [omegaCheck, omegaSqf, omegaLoop_eq_1]
  exact checkLoop1_eq_omegaLoop1 r primes941 0 m 0 true (checkPrimesList_imp_1 primes941 0 primes941_ok)
    hm0 hmle (fun q hq hle => by have := hq.two_le; omega)

private def scanOne (r cur acc : ℕ) : Option ℕ :=
  match omegaCheck r cur with
  | none => some acc
  | some true => none
  | some false => some (acc + 1)

private def scanInterval1 (r : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, acc => some acc
  | fuel + 1, cur, acc =>
    let res := omegaSqf cur
    if res.1 == r then
      if res.2 then none
      else scanInterval1 r fuel (cur + 1) (acc + 1)
    else scanInterval1 r fuel (cur + 1) acc

private def scanInterval (r : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, acc => some acc
  | 1, cur, acc => scanOne r cur acc
  | 2, cur, acc =>
    match scanOne r cur acc with
    | none => none
    | some a1 => scanOne r (cur + 1) a1
  | 3, cur, acc =>
    match scanOne r cur acc with
    | none => none
    | some a1 => match scanOne r (cur + 1) a1 with
      | none => none
      | some a2 => scanOne r (cur + 2) a2
  | fuel + 4, cur, acc =>
    match scanOne r cur acc with
    | none => none
    | some a1 => match scanOne r (cur + 1) a1 with
      | none => none
      | some a2 => match scanOne r (cur + 2) a2 with
        | none => none
        | some a3 => match scanOne r (cur + 3) a3 with
          | none => none
          | some a4 => scanInterval r fuel (cur + 4) a4

private lemma scanInterval1_succ (r fuel cur acc : ℕ) (h0 : 0 < cur) (hle : cur ≤ 885480) :
    scanInterval1 r (fuel + 1) cur acc =
      match scanOne r cur acc with
      | none => none
      | some a1 => scanInterval1 r fuel (cur + 1) a1 := by
  simp only [scanInterval1, scanOne, omegaCheck_eq r h0 hle]
  split_ifs with h1 h2
  · simp [h2]
  · simp [h2]
  · rfl

private lemma scanInterval_eq_1 (r : ℕ) :
    ∀ fuel cur acc, 0 < cur → cur + fuel ≤ 885481 →
      scanInterval r fuel cur acc = scanInterval1 r fuel cur acc
  | 0, _, _, _, _ => rfl
  | 1, cur, acc, h0, hle => by
      rw [scanInterval, scanInterval1_succ r 0 cur acc h0 (by omega)]; cases scanOne r cur acc <;> rfl
  | 2, cur, acc, h0, hle => by
      rw [scanInterval, scanInterval1_succ r 1 cur acc h0 (by omega)]
      cases scanOne r cur acc with
      | none => rfl
      | some a1 => dsimp only; rw [scanInterval1_succ r 0 (cur + 1) a1 (by omega) (by omega)]; cases scanOne r (cur + 1) a1 <;> rfl
  | 3, cur, acc, h0, hle => by
      rw [scanInterval, scanInterval1_succ r 2 cur acc h0 (by omega)]
      cases scanOne r cur acc with
      | none => rfl
      | some a1 =>
        dsimp only; rw [scanInterval1_succ r 1 (cur + 1) a1 (by omega) (by omega)]
        cases scanOne r (cur + 1) a1 with
        | none => rfl
        | some a2 => dsimp only; rw [scanInterval1_succ r 0 (cur + 2) a2 (by omega) (by omega)]; cases scanOne r (cur + 2) a2 <;> rfl
  | fuel + 4, cur, acc, h0, hle => by
      rw [scanInterval, scanInterval1_succ r (fuel + 3) cur acc h0 (by omega)]
      cases scanOne r cur acc with
      | none => rfl
      | some a1 =>
        dsimp only; rw [scanInterval1_succ r (fuel + 2) (cur + 1) a1 (by omega) (by omega)]
        cases scanOne r (cur + 1) a1 with
        | none => rfl
        | some a2 =>
          dsimp only; rw [scanInterval1_succ r (fuel + 1) (cur + 2) a2 (by omega) (by omega)]
          cases scanOne r (cur + 2) a2 with
          | none => rfl
          | some a3 =>
            dsimp only; rw [scanInterval1_succ r fuel (cur + 3) a3 (by omega) (by omega)]
            cases scanOne r (cur + 3) a3 with
            | none => rfl
            | some a4 => dsimp only; exact scanInterval_eq_1 r fuel (cur + 4) a4 (by omega) (by omega)
termination_by fuel => fuel

private lemma scanInterval1_sound (r : ℕ) :
    ∀ fuel cur acc out, 0 < cur → cur + fuel ≤ 885481 →
      scanInterval1 r fuel cur acc = some out →
      (∀ x, cur ≤ x → x < cur + fuel →
        (Nat.primeFactorsList x).length = r → ¬ Squarefree x) ∧
      out = acc + ((Finset.Ico cur (cur + fuel)).filter (fun x => (Nat.primeFactorsList x).length = r)).card := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur acc out _ _ h
    simp only [scanInterval1, Option.some.injEq] at h
    refine ⟨by intro x h1 h2; omega, by simp [h]⟩
  | succ fuel ih =>
    intro cur acc out hcur hle h
    simp only [scanInterval1] at h
    have hcur_le : cur ≤ 885480 := by omega
    have hs := omegaSqf_sound hcur hcur_le
    have hIco : Finset.Ico cur (cur + (fuel + 1)) = insert cur (Finset.Ico (cur + 1) (cur + 1 + fuel)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    by_cases heq : (omegaSqf cur).1 = r
    · simp only [beq_iff_eq, heq, ↓reduceIte] at h
      split_ifs at h with hsq
      · have hnsqf : ¬ Squarefree cur := fun hsf => hsq (hs.2.mpr hsf)
        have hrec := ih (cur + 1) (acc + 1) out (by omega) (by omega) h
        refine ⟨?_, ?_⟩
        · intro x h1 h2 hx
          by_cases hxc : x = cur
          · subst hxc; exact hnsqf
          · exact hrec.1 x (by omega) (by omega) hx
        · rw [hrec.2, hIco, Finset.filter_insert, if_pos (hs.1.symm.trans heq),
              Finset.card_insert_of_notMem (by simp)]
          omega
    · simp only [beq_iff_eq, heq, ↓reduceIte] at h
      have hrec := ih (cur + 1) acc out (by omega) (by omega) h
      refine ⟨?_, ?_⟩
      · intro x h1 h2 hx
        by_cases hxc : x = cur
        · subst hxc; exact absurd (hs.1.trans hx) heq
        · exact hrec.1 x (by omega) (by omega) hx
      · rw [hrec.2, hIco, Finset.filter_insert, if_neg (fun h' => heq (hs.1.trans h'))]

private lemma scanChunk {r a b acc out : ℕ} (ha : 0 < a) (hb : b ≤ 885481) (hab : a ≤ b)
    (h : scanInterval r (b - a) a acc = some out) :
    (∀ x, a ≤ x → x < b → (Nat.primeFactorsList x).length = r → ¬ Squarefree x) ∧
    out = acc + ((Finset.Ico a b).filter (fun x => (Nat.primeFactorsList x).length = r)).card := by
  have h1 := scanInterval1_sound r (b - a) a acc out ha (by omega) (by rwa [← scanInterval_eq_1 r (b - a) a acc ha (by omega)])
  have heq : a + (b - a) = b := by omega
  rwa [heq] at h1

private lemma scanFirst {r a b out : ℕ} (ha : 0 < a) (hb : b ≤ 885481) (hab : a ≤ b)
    (h : scanInterval r (b - a) a 0 = some out) :
    (∀ x, a ≤ x → x < b → (Nat.primeFactorsList x).length = r → ¬ Squarefree x) ∧
    out = ((Finset.Ico a b).filter (fun x => (Nat.primeFactorsList x).length = r)).card := by
  have h1 := scanChunk ha hb hab h
  rwa [zero_add] at h1

private lemma scan_join {r a b c ca cb : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : (∀ x, a ≤ x → x < b → (Nat.primeFactorsList x).length = r → ¬ Squarefree x) ∧
          ca = ((Finset.Ico a b).filter (fun x => (Nat.primeFactorsList x).length = r)).card)
    (h2 : (∀ x, b ≤ x → x < c → (Nat.primeFactorsList x).length = r → ¬ Squarefree x) ∧
          cb = ca + ((Finset.Ico b c).filter (fun x => (Nat.primeFactorsList x).length = r)).card) :
    (∀ x, a ≤ x → x < c → (Nat.primeFactorsList x).length = r → ¬ Squarefree x) ∧
    cb = ((Finset.Ico a c).filter (fun x => (Nat.primeFactorsList x).length = r)).card := by
  refine ⟨fun x hx1 hx2 hxr => ?_, ?_⟩
  · by_cases hxb : x < b
    · exact h1.1 x hx1 hxb hxr
    · exact h2.1 x (by omega) hx2 hxr
  · have hunion : Finset.Ico a c = Finset.Ico a b ∪ Finset.Ico b c := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hdisj : Disjoint ((Finset.Ico a b).filter (fun x => (Nat.primeFactorsList x).length = r))
                          ((Finset.Ico b c).filter (fun x => (Nat.primeFactorsList x).length = r)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_Ico] at hx1 hx2
      omega
    rw [h2.2, h1.2, hunion, Finset.filter_union, Finset.card_union_of_disjoint hdisj]

private lemma A076734_eq_imp {m k : ℕ} (hk : 1 ≤ k) (h : A076734 m = k) :
    m ≤ k ∧ Squarefree k ∧ (Nat.primeFactorsList k).length = (Nat.primeFactorsList m).length := by
  unfold A076734 at h
  have hne : {s : ℕ | m ≤ s ∧ Squarefree s ∧
      (Nat.primeFactorsList s).length = (Nat.primeFactorsList m).length}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Nat.sInf_empty] at h
    omega
  have hmem := Nat.sInf_mem hne
  rwa [h] at hmem

private lemma A077618_eq_of_scan {n p p1 k r m : ℕ} (hk1 : 1 ≤ k) (hkle : k ≤ 885480)
    (hpk : p < k) (hp1 : p1 = p + 1) (hm : m + 1 = n)
    (hk_chk : omegaSqf k = (r, true))
    (hp_chk : p = 0 ∨ omegaSqf p = (r, true))
    (hscan : (∀ x, p1 ≤ x → x < k → (Nat.primeFactorsList x).length = r → ¬ Squarefree x) ∧
      m = ((Finset.Ico p1 k).filter (fun x => (Nat.primeFactorsList x).length = r)).card) :
    A077618 k = n := by
  subst hp1
  have hks := omegaSqf_sound hk1 hkle
  have hkr : (Nat.primeFactorsList k).length = r := by rw [← hks.1, hk_chk]
  have hksqf : Squarefree k := hks.2.mp (by rw [hk_chk])
  have hset : {m : ℕ | 0 < m ∧ A076734 m = k} =
      ↑(insert k ((Finset.Ico (p + 1) k).filter (fun x => (Nat.primeFactorsList x).length = r))) := by
    ext m
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨hm0, hA⟩
      obtain ⟨hmk, _, hmr⟩ := A076734_eq_imp hk1 hA
      rw [hkr] at hmr
      by_cases hmeq : m = k
      · exact Or.inl hmeq
      · right
        refine ⟨⟨?_, by omega⟩, hmr.symm⟩
        rcases hp_chk with rfl | hp_ok
        · omega
        · by_contra hle
          have hmp : m ≤ p := by omega
          have hp0 : 0 < p := by omega
          have hps := omegaSqf_sound hp0 (by omega)
          have hpr : (Nat.primeFactorsList p).length = (Nat.primeFactorsList m).length := by
            rw [← hps.1, hp_ok, hmr]
          have hpsqf : Squarefree p := hps.2.mp (by rw [hp_ok])
          have hle_p : A076734 m ≤ p := Nat.sInf_le ⟨hmp, hpsqf, hpr⟩
          omega
    · rintro (hm_eq | ⟨⟨hm1, hm2⟩, hmr⟩)
      · subst hm_eq
        refine ⟨hk1, ?_⟩
        unfold A076734
        apply le_antisymm
        · exact Nat.sInf_le ⟨le_refl m, hksqf, rfl⟩
        · exact le_csInf ⟨m, le_refl m, hksqf, rfl⟩ (fun s hs => hs.1)
      · refine ⟨by omega, ?_⟩
        unfold A076734
        apply le_antisymm
        · exact Nat.sInf_le ⟨by omega, hksqf, by rw [hkr, hmr]⟩
        · refine le_csInf ⟨k, by omega, hksqf, by rw [hkr, hmr]⟩ (fun s hs => ?_)
          rcases hs with ⟨hms, hssqf, hsr⟩
          by_contra hlt
          exact hscan.1 s (by omega) (by omega) (by rw [hsr, hmr]) hssqf
  unfold A077618
  rw [hset, Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp)]
  omega

private theorem case_1 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 1 := by
  refine ⟨1, by omega, A077618_eq_of_scan (p := 0) (p1 := 1) (r := 0) (m := 0) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inl rfl) ?_⟩
  exact scanFirst (r := 0) (a := 1) (b := 1) (out := 0) (by omega) (by omega) (by omega) (by rfl)

private theorem case_2 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 2 := by
  refine ⟨6, by omega, A077618_eq_of_scan (p := 0) (p1 := 1) (r := 2) (m := 1) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inl rfl) ?_⟩
  have hj0 := scanFirst (r := 2) (a := 1) (b := 6) (out := 1) (by omega) (by omega) (by omega) (by rfl)
  exact hj0

private theorem case_3 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 3 := by
  refine ⟨78, by omega, A077618_eq_of_scan (p := 70) (p1 := 71) (r := 3) (m := 2) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 3) (a := 71) (b := 78) (out := 2) (by omega) (by omega) (by omega) (by rfl)
  exact hj0

private theorem case_4 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 4 := by
  refine ⟨102, by omega, A077618_eq_of_scan (p := 78) (p1 := 79) (r := 3) (m := 3) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 3) (a := 79) (b := 102) (out := 3) (by omega) (by omega) (by omega) (by rfl)
  exact hj0

private theorem case_5 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 5 := by
  refine ⟨130, by omega, A077618_eq_of_scan (p := 114) (p1 := 115) (r := 3) (m := 4) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 3) (a := 115) (b := 130) (out := 4) (by omega) (by omega) (by omega) (by rfl)
  exact hj0

private theorem case_6 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 6 := by
  refine ⟨66, by omega, A077618_eq_of_scan (p := 42) (p1 := 43) (r := 3) (m := 5) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 3) (a := 43) (b := 66) (out := 5) (by omega) (by omega) (by omega) (by rfl)
  exact hj0

private theorem case_7 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 7 := by
  refine ⟨30, by omega, A077618_eq_of_scan (p := 0) (p1 := 1) (r := 3) (m := 6) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inl rfl) ?_⟩
  have hj0 := scanFirst (r := 3) (a := 1) (b := 30) (out := 6) (by omega) (by omega) (by omega) (by rfl)
  exact hj0

private theorem case_8 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 8 := by
  refine ⟨510, by omega, A077618_eq_of_scan (p := 462) (p1 := 463) (r := 4) (m := 7) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 4) (a := 463) (b := 510) (out := 7) (by omega) (by omega) (by omega) (by rfl)
  exact hj0

private theorem case_9 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 9 := by
  refine ⟨1218, by omega, A077618_eq_of_scan (p := 1190) (p1 := 1191) (r := 4) (m := 8) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 4) (a := 1191) (b := 1218) (out := 8) (by omega) (by omega) (by omega) (by rfl)
  exact hj0

private theorem case_10 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 10 := by
  refine ⟨4002, by omega, A077618_eq_of_scan (p := 3930) (p1 := 3931) (r := 4) (m := 9) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 4) (a := 3931) (b := 4002) (out := 9) (by omega) (by omega) (by omega) (by rfl)
  exact hj0

private theorem case_11 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 11 := by
  refine ⟨4578, by omega, A077618_eq_of_scan (p := 4530) (p1 := 4531) (r := 4) (m := 10) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 4) (a := 4531) (b := 4578) (out := 10) (by omega) (by omega) (by omega) (by rfl)
  exact hj0

private theorem case_12 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 12 := by
  refine ⟨390, by omega, A077618_eq_of_scan (p := 330) (p1 := 331) (r := 4) (m := 11) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 4) (a := 331) (b := 390) (out := 11) (by omega) (by omega) (by omega) (by rfl)
  exact hj0

private theorem case_13 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 13 := by
  refine ⟨14326, by omega, A077618_eq_of_scan (p := 14245) (p1 := 14246) (r := 4) (m := 12) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 4) (a := 14246) (b := 14326) (out := 12) (by omega) (by omega) (by omega) (by rfl)
  exact hj0

private theorem case_14 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 14 := by
  refine ⟨14430, by omega, A077618_eq_of_scan (p := 14322) (p1 := 14323) (r := 5) (m := 13) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 5) (a := 14323) (b := 14423) (out := 12) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 5) (a := 14423) (b := 14430) (acc := 12) (out := 13) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 14323) (b := 14423) (c := 14430) (by omega) (by omega) hj0 hs1
  exact hj1

private theorem case_15 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 15 := by
  refine ⟨858, by omega, A077618_eq_of_scan (p := 798) (p1 := 799) (r := 4) (m := 14) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 4) (a := 799) (b := 858) (out := 14) (by omega) (by omega) (by omega) (by rfl)
  exact hj0

private theorem case_16 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 16 := by
  refine ⟨690, by omega, A077618_eq_of_scan (p := 570) (p1 := 571) (r := 4) (m := 15) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 4) (a := 571) (b := 671) (out := 13) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 4) (a := 671) (b := 690) (acc := 13) (out := 15) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 571) (b := 671) (c := 690) (by omega) (by omega) hj0 hs1
  exact hj1

private theorem case_17 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 17 := by
  refine ⟨330, by omega, A077618_eq_of_scan (p := 210) (p1 := 211) (r := 4) (m := 16) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 4) (a := 211) (b := 311) (out := 14) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 4) (a := 311) (b := 330) (acc := 14) (out := 16) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 211) (b := 311) (c := 330) (by omega) (by omega) hj0 hs1
  exact hj1

private theorem case_18 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 18 := by
  refine ⟨1722, by omega, A077618_eq_of_scan (p := 1610) (p1 := 1611) (r := 4) (m := 17) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 4) (a := 1611) (b := 1711) (out := 16) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 4) (a := 1711) (b := 1722) (acc := 16) (out := 17) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 1611) (b := 1711) (c := 1722) (by omega) (by omega) hj0 hs1
  exact hj1

private theorem case_19 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 19 := by
  refine ⟨5106, by omega, A077618_eq_of_scan (p := 5010) (p1 := 5011) (r := 4) (m := 18) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 4) (a := 5011) (b := 5106) (out := 18) (by omega) (by omega) (by omega) (by rfl)
  exact hj0

private theorem case_20 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 20 := by
  refine ⟨11310, by omega, A077618_eq_of_scan (p := 11130) (p1 := 11131) (r := 5) (m := 19) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 5) (a := 11131) (b := 11231) (out := 12) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 5) (a := 11231) (b := 11310) (acc := 12) (out := 19) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 11131) (b := 11231) (c := 11310) (by omega) (by omega) hj0 hs1
  exact hj1

private theorem case_21 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 21 := by
  refine ⟨1110, by omega, A077618_eq_of_scan (p := 966) (p1 := 967) (r := 4) (m := 20) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 4) (a := 967) (b := 1067) (out := 13) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 4) (a := 1067) (b := 1110) (acc := 13) (out := 20) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 967) (b := 1067) (c := 1110) (by omega) (by omega) hj0 hs1
  exact hj1

private theorem case_22 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 22 := by
  refine ⟨13090, by omega, A077618_eq_of_scan (p := 12810) (p1 := 12811) (r := 5) (m := 21) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 5) (a := 12811) (b := 12911) (out := 5) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 5) (a := 12911) (b := 13011) (acc := 5) (out := 17) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 12811) (b := 12911) (c := 13011) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 5) (a := 13011) (b := 13090) (acc := 17) (out := 21) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 12811) (b := 13011) (c := 13090) (by omega) (by omega) hj1 hs2
  exact hj2

private theorem case_23 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 23 := by
  refine ⟨3666, by omega, A077618_eq_of_scan (p := 3542) (p1 := 3543) (r := 4) (m := 22) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 4) (a := 3543) (b := 3643) (out := 18) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 4) (a := 3643) (b := 3666) (acc := 18) (out := 22) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 3543) (b := 3643) (c := 3666) (by omega) (by omega) hj0 hs1
  exact hj1

private theorem case_24 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 24 := by
  refine ⟨46662, by omega, A077618_eq_of_scan (p := 46398) (p1 := 46399) (r := 5) (m := 23) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 5) (a := 46399) (b := 46499) (out := 12) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 5) (a := 46499) (b := 46599) (acc := 12) (out := 20) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 46399) (b := 46499) (c := 46599) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 5) (a := 46599) (b := 46662) (acc := 20) (out := 23) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 46399) (b := 46599) (c := 46662) (by omega) (by omega) hj1 hs2
  exact hj2

private theorem case_25 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 25 := by
  refine ⟨10230, by omega, A077618_eq_of_scan (p := 10010) (p1 := 10011) (r := 5) (m := 24) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 5) (a := 10011) (b := 10111) (out := 13) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 5) (a := 10111) (b := 10211) (acc := 13) (out := 22) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 10011) (b := 10111) (c := 10211) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 5) (a := 10211) (b := 10230) (acc := 22) (out := 24) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 10011) (b := 10211) (c := 10230) (by omega) (by omega) hj1 hs2
  exact hj2

private theorem case_26 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 26 := by
  refine ⟨44574, by omega, A077618_eq_of_scan (p := 44330) (p1 := 44331) (r := 5) (m := 25) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 5) (a := 44331) (b := 44431) (out := 9) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 5) (a := 44431) (b := 44531) (acc := 9) (out := 19) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 44331) (b := 44431) (c := 44531) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 5) (a := 44531) (b := 44574) (acc := 19) (out := 25) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 44331) (b := 44531) (c := 44574) (by omega) (by omega) hj1 hs2
  exact hj2

private theorem case_27 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 27 := by
  refine ⟨210, by omega, A077618_eq_of_scan (p := 0) (p1 := 1) (r := 4) (m := 26) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inl rfl) ?_⟩
  have hj0 := scanFirst (r := 4) (a := 1) (b := 101) (out := 12) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 4) (a := 101) (b := 201) (acc := 12) (out := 25) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 1) (b := 101) (c := 201) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 4) (a := 201) (b := 210) (acc := 25) (out := 26) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 1) (b := 201) (c := 210) (by omega) (by omega) hj1 hs2
  exact hj2

private theorem case_28 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 28 := by
  refine ⟨9570, by omega, A077618_eq_of_scan (p := 9282) (p1 := 9283) (r := 5) (m := 27) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 5) (a := 9283) (b := 9383) (out := 10) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 5) (a := 9383) (b := 9483) (acc := 10) (out := 17) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 9283) (b := 9383) (c := 9483) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 5) (a := 9483) (b := 9570) (acc := 17) (out := 27) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 9283) (b := 9483) (c := 9570) (by omega) (by omega) hj1 hs2
  exact hj2

private theorem case_29 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 29 := by
  refine ⟨4290, by omega, A077618_eq_of_scan (p := 3990) (p1 := 3991) (r := 5) (m := 28) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 5) (a := 3991) (b := 4091) (out := 8) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 5) (a := 4091) (b := 4191) (acc := 8) (out := 18) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 3991) (b := 4091) (c := 4191) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 5) (a := 4191) (b := 4290) (acc := 18) (out := 28) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 3991) (b := 4191) (c := 4290) (by omega) (by omega) hj1 hs2
  exact hj2

private theorem case_30 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 30 := by
  refine ⟨32010, by omega, A077618_eq_of_scan (p := 31746) (p1 := 31747) (r := 5) (m := 29) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 5) (a := 31747) (b := 31847) (out := 16) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 5) (a := 31847) (b := 31947) (acc := 16) (out := 24) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 31747) (b := 31847) (c := 31947) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 5) (a := 31947) (b := 32010) (acc := 24) (out := 29) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 31747) (b := 31947) (c := 32010) (by omega) (by omega) hj1 hs2
  exact hj2

private theorem case_31 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 31 := by
  refine ⟨29946, by omega, A077618_eq_of_scan (p := 29670) (p1 := 29671) (r := 5) (m := 30) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 5) (a := 29671) (b := 29771) (out := 12) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 5) (a := 29771) (b := 29871) (acc := 12) (out := 21) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 29671) (b := 29771) (c := 29871) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 5) (a := 29871) (b := 29946) (acc := 21) (out := 30) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 29671) (b := 29871) (c := 29946) (by omega) (by omega) hj1 hs2
  exact hj2

private theorem case_32 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 32 := by
  refine ⟨30498, by omega, A077618_eq_of_scan (p := 30210) (p1 := 30211) (r := 5) (m := 31) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 5) (a := 30211) (b := 30311) (out := 16) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 5) (a := 30311) (b := 30411) (acc := 16) (out := 25) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 30211) (b := 30311) (c := 30411) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 5) (a := 30411) (b := 30498) (acc := 25) (out := 31) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 30211) (b := 30411) (c := 30498) (by omega) (by omega) hj1 hs2
  exact hj2

private theorem case_33 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 33 := by
  refine ⟨13398, by omega, A077618_eq_of_scan (p := 13110) (p1 := 13111) (r := 5) (m := 32) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 5) (a := 13111) (b := 13211) (out := 14) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 5) (a := 13211) (b := 13311) (acc := 14) (out := 24) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 13111) (b := 13211) (c := 13311) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 5) (a := 13311) (b := 13398) (acc := 24) (out := 32) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 13111) (b := 13311) (c := 13398) (by omega) (by omega) hj1 hs2
  exact hj2

private theorem case_34 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 34 := by
  refine ⟨9282, by omega, A077618_eq_of_scan (p := 9030) (p1 := 9031) (r := 5) (m := 33) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 5) (a := 9031) (b := 9131) (out := 13) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 5) (a := 9131) (b := 9231) (acc := 13) (out := 27) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 9031) (b := 9131) (c := 9231) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 5) (a := 9231) (b := 9282) (acc := 27) (out := 33) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 9031) (b := 9231) (c := 9282) (by omega) (by omega) hj1 hs2
  exact hj2

private theorem case_35 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 35 := by
  refine ⟨15810, by omega, A077618_eq_of_scan (p := 15510) (p1 := 15511) (r := 5) (m := 34) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 5) (a := 15511) (b := 15611) (out := 12) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 5) (a := 15611) (b := 15711) (acc := 12) (out := 25) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 15511) (b := 15611) (c := 15711) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 5) (a := 15711) (b := 15810) (acc := 25) (out := 34) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 15511) (b := 15711) (c := 15810) (by omega) (by omega) hj1 hs2
  exact hj2

private theorem case_36 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 36 := by
  refine ⟨11730, by omega, A077618_eq_of_scan (p := 11310) (p1 := 11311) (r := 5) (m := 35) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 5) (a := 11311) (b := 11411) (out := 11) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 5) (a := 11411) (b := 11511) (acc := 11) (out := 18) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 11311) (b := 11411) (c := 11511) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 5) (a := 11511) (b := 11611) (acc := 18) (out := 23) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 11311) (b := 11511) (c := 11611) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 5) (a := 11611) (b := 11711) (acc := 23) (out := 33) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 11311) (b := 11611) (c := 11711) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 5) (a := 11711) (b := 11730) (acc := 33) (out := 35) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 11311) (b := 11711) (c := 11730) (by omega) (by omega) hj3 hs4
  exact hj4

private theorem case_37 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 37 := by
  refine ⟨25194, by omega, A077618_eq_of_scan (p := 24882) (p1 := 24883) (r := 5) (m := 36) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 5) (a := 24883) (b := 24983) (out := 11) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 5) (a := 24983) (b := 25083) (acc := 11) (out := 24) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 24883) (b := 24983) (c := 25083) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 5) (a := 25083) (b := 25183) (acc := 24) (out := 34) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 24883) (b := 25083) (c := 25183) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 5) (a := 25183) (b := 25194) (acc := 34) (out := 36) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 24883) (b := 25183) (c := 25194) (by omega) (by omega) hj2 hs3
  exact hj3

private theorem case_38 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 38 := by
  refine ⟨12090, by omega, A077618_eq_of_scan (p := 11730) (p1 := 11731) (r := 5) (m := 37) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 5) (a := 11731) (b := 11831) (out := 12) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 5) (a := 11831) (b := 11931) (acc := 12) (out := 19) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 11731) (b := 11831) (c := 11931) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 5) (a := 11931) (b := 12031) (acc := 19) (out := 28) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 11731) (b := 11931) (c := 12031) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 5) (a := 12031) (b := 12090) (acc := 28) (out := 37) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 11731) (b := 12031) (c := 12090) (by omega) (by omega) hj2 hs3
  exact hj3

private theorem case_39 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 39 := by
  refine ⟨36890, by omega, A077618_eq_of_scan (p := 36582) (p1 := 36583) (r := 5) (m := 38) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 5) (a := 36583) (b := 36683) (out := 10) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 5) (a := 36683) (b := 36783) (acc := 10) (out := 24) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 36583) (b := 36683) (c := 36783) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 5) (a := 36783) (b := 36883) (acc := 24) (out := 38) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 36583) (b := 36783) (c := 36883) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 5) (a := 36883) (b := 36890) (acc := 38) (out := 38) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 36583) (b := 36883) (c := 36890) (by omega) (by omega) hj2 hs3
  exact hj3

private theorem case_40 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 40 := by
  refine ⟨103730, by omega, A077618_eq_of_scan (p := 103362) (p1 := 103363) (r := 5) (m := 39) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 5) (a := 103363) (b := 103463) (out := 11) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 5) (a := 103463) (b := 103563) (acc := 11) (out := 18) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 103363) (b := 103463) (c := 103563) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 5) (a := 103563) (b := 103663) (acc := 18) (out := 31) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 103363) (b := 103563) (c := 103663) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 5) (a := 103663) (b := 103730) (acc := 31) (out := 39) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 103363) (b := 103663) (c := 103730) (by omega) (by omega) hj2 hs3
  exact hj3

private theorem case_41 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 41 := by
  refine ⟨194370, by omega, A077618_eq_of_scan (p := 193830) (p1 := 193831) (r := 6) (m := 40) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 193831) (b := 193931) (out := 9) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 193931) (b := 194031) (acc := 9) (out := 17) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 193831) (b := 193931) (c := 194031) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 194031) (b := 194131) (acc := 17) (out := 24) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 193831) (b := 194031) (c := 194131) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 194131) (b := 194231) (acc := 24) (out := 30) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 193831) (b := 194131) (c := 194231) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 194231) (b := 194331) (acc := 30) (out := 34) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 193831) (b := 194231) (c := 194331) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 194331) (b := 194370) (acc := 34) (out := 40) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 193831) (b := 194331) (c := 194370) (by omega) (by omega) hj4 hs5
  exact hj5

private theorem case_42 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 42 := by
  refine ⟨239190, by omega, A077618_eq_of_scan (p := 238602) (p1 := 238603) (r := 6) (m := 41) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 238603) (b := 238703) (out := 8) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 238703) (b := 238803) (acc := 8) (out := 16) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 238603) (b := 238703) (c := 238803) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 238803) (b := 238903) (acc := 16) (out := 22) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 238603) (b := 238803) (c := 238903) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 238903) (b := 239003) (acc := 22) (out := 28) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 238603) (b := 238903) (c := 239003) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 239003) (b := 239103) (acc := 28) (out := 39) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 238603) (b := 239003) (c := 239103) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 239103) (b := 239190) (acc := 39) (out := 41) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 238603) (b := 239103) (c := 239190) (by omega) (by omega) hj4 hs5
  exact hj5

private theorem case_43 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 43 := by
  refine ⟨86430, by omega, A077618_eq_of_scan (p := 86086) (p1 := 86087) (r := 5) (m := 42) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 5) (a := 86087) (b := 86187) (out := 13) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 5) (a := 86187) (b := 86287) (acc := 13) (out := 25) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 86087) (b := 86187) (c := 86287) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 5) (a := 86287) (b := 86387) (acc := 25) (out := 37) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 86087) (b := 86287) (c := 86387) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 5) (a := 86387) (b := 86430) (acc := 37) (out := 42) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 86087) (b := 86387) (c := 86430) (by omega) (by omega) hj2 hs3
  exact hj3

private theorem case_44 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 44 := by
  refine ⟨79230, by omega, A077618_eq_of_scan (p := 78870) (p1 := 78871) (r := 5) (m := 43) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 5) (a := 78871) (b := 78971) (out := 13) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 5) (a := 78971) (b := 79071) (acc := 13) (out := 21) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 78871) (b := 78971) (c := 79071) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 5) (a := 79071) (b := 79171) (acc := 21) (out := 35) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 78871) (b := 79071) (c := 79171) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 5) (a := 79171) (b := 79230) (acc := 35) (out := 43) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 78871) (b := 79171) (c := 79230) (by omega) (by omega) hj2 hs3
  exact hj3

private theorem case_45 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 45 := by
  refine ⟨6006, by omega, A077618_eq_of_scan (p := 5610) (p1 := 5611) (r := 5) (m := 44) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 5) (a := 5611) (b := 5711) (out := 9) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 5) (a := 5711) (b := 5811) (acc := 9) (out := 23) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 5611) (b := 5711) (c := 5811) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 5) (a := 5811) (b := 5911) (acc := 23) (out := 33) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 5611) (b := 5811) (c := 5911) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 5) (a := 5911) (b := 6006) (acc := 33) (out := 44) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 5611) (b := 5911) (c := 6006) (by omega) (by omega) hj2 hs3
  exact hj3

private theorem case_46 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 46 := by
  refine ⟨359310, by omega, A077618_eq_of_scan (p := 358530) (p1 := 358531) (r := 6) (m := 45) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 358531) (b := 358631) (out := 9) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 358631) (b := 358731) (acc := 9) (out := 13) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 358531) (b := 358631) (c := 358731) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 358731) (b := 358831) (acc := 13) (out := 21) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 358531) (b := 358731) (c := 358831) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 358831) (b := 358931) (acc := 21) (out := 27) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 358531) (b := 358831) (c := 358931) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 358931) (b := 359031) (acc := 27) (out := 30) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 358531) (b := 358931) (c := 359031) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 359031) (b := 359131) (acc := 30) (out := 36) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 358531) (b := 359031) (c := 359131) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 359131) (b := 359231) (acc := 36) (out := 39) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 358531) (b := 359131) (c := 359231) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 359231) (b := 359310) (acc := 39) (out := 45) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 358531) (b := 359231) (c := 359310) (by omega) (by omega) hj6 hs7
  exact hj7

private theorem case_47 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 47 := by
  refine ⟨85470, by omega, A077618_eq_of_scan (p := 84630) (p1 := 84631) (r := 6) (m := 46) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 84631) (b := 84731) (out := 7) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 84731) (b := 84831) (acc := 7) (out := 12) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 84631) (b := 84731) (c := 84831) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 84831) (b := 84931) (acc := 12) (out := 18) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 84631) (b := 84831) (c := 84931) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 84931) (b := 85031) (acc := 18) (out := 25) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 84631) (b := 84931) (c := 85031) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 85031) (b := 85131) (acc := 25) (out := 32) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 84631) (b := 85031) (c := 85131) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 85131) (b := 85231) (acc := 32) (out := 36) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 84631) (b := 85131) (c := 85231) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 85231) (b := 85331) (acc := 36) (out := 42) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 84631) (b := 85231) (c := 85331) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 85331) (b := 85431) (acc := 42) (out := 44) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 84631) (b := 85331) (c := 85431) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 85431) (b := 85470) (acc := 44) (out := 46) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 84631) (b := 85431) (c := 85470) (by omega) (by omega) hj7 hs8
  exact hj8

private theorem case_48 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 48 := by
  refine ⟨2730, by omega, A077618_eq_of_scan (p := 2310) (p1 := 2311) (r := 5) (m := 47) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 5) (a := 2311) (b := 2411) (out := 10) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 5) (a := 2411) (b := 2511) (acc := 10) (out := 22) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 2311) (b := 2411) (c := 2511) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 5) (a := 2511) (b := 2611) (acc := 22) (out := 37) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 2311) (b := 2511) (c := 2611) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 5) (a := 2611) (b := 2711) (acc := 37) (out := 45) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 2311) (b := 2611) (c := 2711) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 5) (a := 2711) (b := 2730) (acc := 45) (out := 47) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 2311) (b := 2711) (c := 2730) (by omega) (by omega) hj3 hs4
  exact hj4

private theorem case_49 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 49 := by
  refine ⟨211470, by omega, A077618_eq_of_scan (p := 210630) (p1 := 210631) (r := 6) (m := 48) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 210631) (b := 210731) (out := 7) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 210731) (b := 210831) (acc := 7) (out := 17) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 210631) (b := 210731) (c := 210831) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 210831) (b := 210931) (acc := 17) (out := 19) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 210631) (b := 210831) (c := 210931) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 210931) (b := 211031) (acc := 19) (out := 23) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 210631) (b := 210931) (c := 211031) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 211031) (b := 211131) (acc := 23) (out := 30) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 210631) (b := 211031) (c := 211131) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 211131) (b := 211231) (acc := 30) (out := 35) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 210631) (b := 211131) (c := 211231) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 211231) (b := 211331) (acc := 35) (out := 39) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 210631) (b := 211231) (c := 211331) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 211331) (b := 211431) (acc := 39) (out := 47) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 210631) (b := 211331) (c := 211431) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 211431) (b := 211470) (acc := 47) (out := 48) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 210631) (b := 211431) (c := 211470) (by omega) (by omega) hj7 hs8
  exact hj8

private theorem case_50 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 50 := by
  refine ⟨182490, by omega, A077618_eq_of_scan (p := 181830) (p1 := 181831) (r := 6) (m := 49) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 181831) (b := 181931) (out := 10) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 181931) (b := 182031) (acc := 10) (out := 13) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 181831) (b := 181931) (c := 182031) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 182031) (b := 182131) (acc := 13) (out := 22) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 181831) (b := 182031) (c := 182131) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 182131) (b := 182231) (acc := 22) (out := 30) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 181831) (b := 182131) (c := 182231) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 182231) (b := 182331) (acc := 30) (out := 37) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 181831) (b := 182231) (c := 182331) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 182331) (b := 182431) (acc := 37) (out := 44) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 181831) (b := 182331) (c := 182431) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 182431) (b := 182490) (acc := 44) (out := 49) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 181831) (b := 182431) (c := 182490) (by omega) (by omega) hj5 hs6
  exact hj6

private theorem case_51 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 51 := by
  refine ⟨4830, by omega, A077618_eq_of_scan (p := 4290) (p1 := 4291) (r := 5) (m := 50) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 5) (a := 4291) (b := 4391) (out := 13) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 5) (a := 4391) (b := 4491) (acc := 13) (out := 21) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 4291) (b := 4391) (c := 4491) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 5) (a := 4491) (b := 4591) (acc := 21) (out := 31) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 4291) (b := 4491) (c := 4591) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 5) (a := 4591) (b := 4691) (acc := 31) (out := 37) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 4291) (b := 4591) (c := 4691) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 5) (a := 4691) (b := 4791) (acc := 37) (out := 48) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 4291) (b := 4691) (c := 4791) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 5) (a := 4791) (b := 4830) (acc := 48) (out := 50) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 4291) (b := 4791) (c := 4830) (by omega) (by omega) hj4 hs5
  exact hj5

private theorem case_52 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 52 := by
  refine ⟨255990, by omega, A077618_eq_of_scan (p := 255255) (p1 := 255256) (r := 6) (m := 51) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 255256) (b := 255356) (out := 9) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 255356) (b := 255456) (acc := 9) (out := 16) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 255256) (b := 255356) (c := 255456) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 255456) (b := 255556) (acc := 16) (out := 25) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 255256) (b := 255456) (c := 255556) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 255556) (b := 255656) (acc := 25) (out := 31) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 255256) (b := 255556) (c := 255656) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 255656) (b := 255756) (acc := 31) (out := 35) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 255256) (b := 255656) (c := 255756) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 255756) (b := 255856) (acc := 35) (out := 41) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 255256) (b := 255756) (c := 255856) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 255856) (b := 255956) (acc := 41) (out := 49) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 255256) (b := 255856) (c := 255956) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 255956) (b := 255990) (acc := 49) (out := 51) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 255256) (b := 255956) (c := 255990) (by omega) (by omega) hj6 hs7
  exact hj7

private theorem case_53 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 53 := by
  refine ⟨140910, by omega, A077618_eq_of_scan (p := 140070) (p1 := 140071) (r := 6) (m := 52) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 140071) (b := 140171) (out := 6) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 140171) (b := 140271) (acc := 6) (out := 11) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 140071) (b := 140171) (c := 140271) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 140271) (b := 140371) (acc := 11) (out := 18) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 140071) (b := 140271) (c := 140371) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 140371) (b := 140471) (acc := 18) (out := 22) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 140071) (b := 140371) (c := 140471) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 140471) (b := 140571) (acc := 22) (out := 35) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 140071) (b := 140471) (c := 140571) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 140571) (b := 140671) (acc := 35) (out := 38) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 140071) (b := 140571) (c := 140671) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 140671) (b := 140771) (acc := 38) (out := 44) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 140071) (b := 140671) (c := 140771) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 140771) (b := 140871) (acc := 44) (out := 51) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 140071) (b := 140771) (c := 140871) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 140871) (b := 140910) (acc := 51) (out := 52) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 140071) (b := 140871) (c := 140910) (by omega) (by omega) hj7 hs8
  exact hj8

private theorem case_54 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 54 := by
  refine ⟨67830, by omega, A077618_eq_of_scan (p := 66990) (p1 := 66991) (r := 6) (m := 53) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 66991) (b := 67091) (out := 6) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 67091) (b := 67191) (acc := 6) (out := 17) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 66991) (b := 67091) (c := 67191) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 67191) (b := 67291) (acc := 17) (out := 20) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 66991) (b := 67191) (c := 67291) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 67291) (b := 67391) (acc := 20) (out := 26) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 66991) (b := 67291) (c := 67391) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 67391) (b := 67491) (acc := 26) (out := 33) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 66991) (b := 67391) (c := 67491) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 67491) (b := 67591) (acc := 33) (out := 39) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 66991) (b := 67491) (c := 67591) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 67591) (b := 67691) (acc := 39) (out := 47) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 66991) (b := 67591) (c := 67691) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 67691) (b := 67791) (acc := 47) (out := 51) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 66991) (b := 67691) (c := 67791) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 67791) (b := 67830) (acc := 51) (out := 53) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 66991) (b := 67791) (c := 67830) (by omega) (by omega) hj7 hs8
  exact hj8

private theorem case_55 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 55 := by
  refine ⟨457710, by omega, A077618_eq_of_scan (p := 456918) (p1 := 456919) (r := 6) (m := 54) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 456919) (b := 457019) (out := 8) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 457019) (b := 457119) (acc := 8) (out := 15) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 456919) (b := 457019) (c := 457119) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 457119) (b := 457219) (acc := 15) (out := 21) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 456919) (b := 457119) (c := 457219) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 457219) (b := 457319) (acc := 21) (out := 29) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 456919) (b := 457219) (c := 457319) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 457319) (b := 457419) (acc := 29) (out := 34) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 456919) (b := 457319) (c := 457419) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 457419) (b := 457519) (acc := 34) (out := 40) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 456919) (b := 457419) (c := 457519) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 457519) (b := 457619) (acc := 40) (out := 47) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 456919) (b := 457519) (c := 457619) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 457619) (b := 457710) (acc := 47) (out := 54) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 456919) (b := 457619) (c := 457710) (by omega) (by omega) hj6 hs7
  exact hj7

private theorem case_56 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 56 := by
  refine ⟨311190, by omega, A077618_eq_of_scan (p := 310310) (p1 := 310311) (r := 6) (m := 55) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 310311) (b := 310411) (out := 7) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 310411) (b := 310511) (acc := 7) (out := 11) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 310311) (b := 310411) (c := 310511) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 310511) (b := 310611) (acc := 11) (out := 17) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 310311) (b := 310511) (c := 310611) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 310611) (b := 310711) (acc := 17) (out := 25) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 310311) (b := 310611) (c := 310711) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 310711) (b := 310811) (acc := 25) (out := 34) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 310311) (b := 310711) (c := 310811) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 310811) (b := 310911) (acc := 34) (out := 35) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 310311) (b := 310811) (c := 310911) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 310911) (b := 311011) (acc := 35) (out := 43) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 310311) (b := 310911) (c := 311011) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 311011) (b := 311111) (acc := 43) (out := 49) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 310311) (b := 311011) (c := 311111) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 311111) (b := 311190) (acc := 49) (out := 55) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 310311) (b := 311111) (c := 311190) (by omega) (by omega) hj7 hs8
  exact hj8

private theorem case_57 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 57 := by
  refine ⟨345030, by omega, A077618_eq_of_scan (p := 344190) (p1 := 344191) (r := 6) (m := 56) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 344191) (b := 344291) (out := 4) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 344291) (b := 344391) (acc := 4) (out := 11) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 344191) (b := 344291) (c := 344391) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 344391) (b := 344491) (acc := 11) (out := 20) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 344191) (b := 344391) (c := 344491) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 344491) (b := 344591) (acc := 20) (out := 25) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 344191) (b := 344491) (c := 344591) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 344591) (b := 344691) (acc := 25) (out := 36) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 344191) (b := 344591) (c := 344691) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 344691) (b := 344791) (acc := 36) (out := 42) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 344191) (b := 344691) (c := 344791) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 344791) (b := 344891) (acc := 42) (out := 48) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 344191) (b := 344791) (c := 344891) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 344891) (b := 344991) (acc := 48) (out := 53) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 344191) (b := 344891) (c := 344991) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 344991) (b := 345030) (acc := 53) (out := 56) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 344191) (b := 344991) (c := 345030) (by omega) (by omega) hj7 hs8
  exact hj8

private theorem case_58 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 58 := by
  refine ⟨163590, by omega, A077618_eq_of_scan (p := 162690) (p1 := 162691) (r := 6) (m := 57) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 162691) (b := 162791) (out := 7) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 162791) (b := 162891) (acc := 7) (out := 10) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 162691) (b := 162791) (c := 162891) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 162891) (b := 162991) (acc := 10) (out := 15) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 162691) (b := 162891) (c := 162991) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 162991) (b := 163091) (acc := 15) (out := 21) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 162691) (b := 162991) (c := 163091) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 163091) (b := 163191) (acc := 21) (out := 30) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 162691) (b := 163091) (c := 163191) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 163191) (b := 163291) (acc := 30) (out := 36) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 162691) (b := 163191) (c := 163291) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 163291) (b := 163391) (acc := 36) (out := 42) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 162691) (b := 163291) (c := 163391) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 163391) (b := 163491) (acc := 42) (out := 50) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 162691) (b := 163391) (c := 163491) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 163491) (b := 163590) (acc := 50) (out := 57) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 162691) (b := 163491) (c := 163590) (by omega) (by omega) hj7 hs8
  exact hj8

private theorem case_59 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 59 := by
  refine ⟨96690, by omega, A077618_eq_of_scan (p := 96222) (p1 := 96223) (r := 5) (m := 58) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 5) (a := 96223) (b := 96323) (out := 12) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 5) (a := 96323) (b := 96423) (acc := 12) (out := 25) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 96223) (b := 96323) (c := 96423) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 5) (a := 96423) (b := 96523) (acc := 25) (out := 37) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 96223) (b := 96423) (c := 96523) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 5) (a := 96523) (b := 96623) (acc := 37) (out := 50) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 96223) (b := 96523) (c := 96623) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 5) (a := 96623) (b := 96690) (acc := 50) (out := 58) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 96223) (b := 96623) (c := 96690) (by omega) (by omega) hj3 hs4
  exact hj4

private theorem case_60 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 60 := by
  refine ⟨11130, by omega, A077618_eq_of_scan (p := 10626) (p1 := 10627) (r := 5) (m := 59) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 5) (a := 10627) (b := 10727) (out := 13) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 5) (a := 10727) (b := 10827) (acc := 13) (out := 24) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 10627) (b := 10727) (c := 10827) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 5) (a := 10827) (b := 10927) (acc := 24) (out := 36) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 10627) (b := 10827) (c := 10927) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 5) (a := 10927) (b := 11027) (acc := 36) (out := 46) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 10627) (b := 10927) (c := 11027) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 5) (a := 11027) (b := 11127) (acc := 46) (out := 58) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 10627) (b := 11027) (c := 11127) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 5) (a := 11127) (b := 11130) (acc := 58) (out := 59) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 10627) (b := 11127) (c := 11130) (by omega) (by omega) hj4 hs5
  exact hj5

private theorem case_61 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 61 := by
  refine ⟨132990, by omega, A077618_eq_of_scan (p := 132090) (p1 := 132091) (r := 6) (m := 60) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 132091) (b := 132191) (out := 8) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 132191) (b := 132291) (acc := 8) (out := 16) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 132091) (b := 132191) (c := 132291) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 132291) (b := 132391) (acc := 16) (out := 20) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 132091) (b := 132291) (c := 132391) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 132391) (b := 132491) (acc := 20) (out := 27) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 132091) (b := 132391) (c := 132491) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 132491) (b := 132591) (acc := 27) (out := 32) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 132091) (b := 132491) (c := 132591) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 132591) (b := 132691) (acc := 32) (out := 37) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 132091) (b := 132591) (c := 132691) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 132691) (b := 132791) (acc := 37) (out := 42) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 132091) (b := 132691) (c := 132791) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 132791) (b := 132891) (acc := 42) (out := 48) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 132091) (b := 132791) (c := 132891) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 132891) (b := 132990) (acc := 48) (out := 60) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 132091) (b := 132891) (c := 132990) (by omega) (by omega) hj7 hs8
  exact hj8

private theorem case_62 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 62 := by
  refine ⟨102102, by omega, A077618_eq_of_scan (p := 101010) (p1 := 101011) (r := 6) (m := 61) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 101011) (b := 101111) (out := 3) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 101111) (b := 101211) (acc := 3) (out := 11) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 101011) (b := 101111) (c := 101211) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 101211) (b := 101311) (acc := 11) (out := 17) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 101011) (b := 101211) (c := 101311) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 101311) (b := 101411) (acc := 17) (out := 26) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 101011) (b := 101311) (c := 101411) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 101411) (b := 101511) (acc := 26) (out := 34) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 101011) (b := 101411) (c := 101511) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 101511) (b := 101611) (acc := 34) (out := 36) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 101011) (b := 101511) (c := 101611) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 101611) (b := 101711) (acc := 36) (out := 41) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 101011) (b := 101611) (c := 101711) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 101711) (b := 101811) (acc := 41) (out := 48) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 101011) (b := 101711) (c := 101811) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 101811) (b := 101911) (acc := 48) (out := 52) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 101011) (b := 101811) (c := 101911) (by omega) (by omega) hj7 hs8
  have hs9 := scanChunk (r := 6) (a := 101911) (b := 102011) (acc := 52) (out := 60) (by omega) (by omega) (by omega) (by rfl)
  have hj9 := scan_join (a := 101011) (b := 101911) (c := 102011) (by omega) (by omega) hj8 hs9
  have hs10 := scanChunk (r := 6) (a := 102011) (b := 102102) (acc := 60) (out := 61) (by omega) (by omega) (by omega) (by rfl)
  have hj10 := scan_join (a := 101011) (b := 102011) (c := 102102) (by omega) (by omega) hj9 hs10
  exact hj10

private theorem case_63 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 63 := by
  refine ⟨153510, by omega, A077618_eq_of_scan (p := 152490) (p1 := 152491) (r := 6) (m := 62) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 152491) (b := 152591) (out := 4) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 152591) (b := 152691) (acc := 4) (out := 10) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 152491) (b := 152591) (c := 152691) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 152691) (b := 152791) (acc := 10) (out := 15) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 152491) (b := 152691) (c := 152791) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 152791) (b := 152891) (acc := 15) (out := 18) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 152491) (b := 152791) (c := 152891) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 152891) (b := 152991) (acc := 18) (out := 27) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 152491) (b := 152891) (c := 152991) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 152991) (b := 153091) (acc := 27) (out := 35) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 152491) (b := 152991) (c := 153091) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 153091) (b := 153191) (acc := 35) (out := 43) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 152491) (b := 153091) (c := 153191) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 153191) (b := 153291) (acc := 43) (out := 50) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 152491) (b := 153191) (c := 153291) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 153291) (b := 153391) (acc := 50) (out := 55) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 152491) (b := 153291) (c := 153391) (by omega) (by omega) hj7 hs8
  have hs9 := scanChunk (r := 6) (a := 153391) (b := 153491) (acc := 55) (out := 60) (by omega) (by omega) (by omega) (by rfl)
  have hj9 := scan_join (a := 152491) (b := 153391) (c := 153491) (by omega) (by omega) hj8 hs9
  have hs10 := scanChunk (r := 6) (a := 153491) (b := 153510) (acc := 60) (out := 62) (by omega) (by omega) (by omega) (by rfl)
  have hj10 := scan_join (a := 152491) (b := 153491) (c := 153510) (by omega) (by omega) hj9 hs10
  exact hj10

private theorem case_64 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 64 := by
  refine ⟨18330, by omega, A077618_eq_of_scan (p := 17710) (p1 := 17711) (r := 5) (m := 63) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 5) (a := 17711) (b := 17811) (out := 13) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 5) (a := 17811) (b := 17911) (acc := 13) (out := 23) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 17711) (b := 17811) (c := 17911) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 5) (a := 17911) (b := 18011) (acc := 23) (out := 30) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 17711) (b := 17911) (c := 18011) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 5) (a := 18011) (b := 18111) (acc := 30) (out := 43) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 17711) (b := 18011) (c := 18111) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 5) (a := 18111) (b := 18211) (acc := 43) (out := 54) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 17711) (b := 18111) (c := 18211) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 5) (a := 18211) (b := 18311) (acc := 54) (out := 59) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 17711) (b := 18211) (c := 18311) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 5) (a := 18311) (b := 18330) (acc := 59) (out := 63) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 17711) (b := 18311) (c := 18330) (by omega) (by omega) hj5 hs6
  exact hj6

private theorem case_65 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 65 := by
  refine ⟨247170, by omega, A077618_eq_of_scan (p := 246246) (p1 := 246247) (r := 6) (m := 64) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 246247) (b := 246347) (out := 6) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 246347) (b := 246447) (acc := 6) (out := 13) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 246247) (b := 246347) (c := 246447) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 246447) (b := 246547) (acc := 13) (out := 22) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 246247) (b := 246447) (c := 246547) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 246547) (b := 246647) (acc := 22) (out := 25) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 246247) (b := 246547) (c := 246647) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 246647) (b := 246747) (acc := 25) (out := 33) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 246247) (b := 246647) (c := 246747) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 246747) (b := 246847) (acc := 33) (out := 38) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 246247) (b := 246747) (c := 246847) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 246847) (b := 246947) (acc := 38) (out := 46) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 246247) (b := 246847) (c := 246947) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 246947) (b := 247047) (acc := 46) (out := 52) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 246247) (b := 246947) (c := 247047) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 247047) (b := 247147) (acc := 52) (out := 61) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 246247) (b := 247047) (c := 247147) (by omega) (by omega) hj7 hs8
  have hs9 := scanChunk (r := 6) (a := 247147) (b := 247170) (acc := 61) (out := 64) (by omega) (by omega) (by omega) (by rfl)
  have hj9 := scan_join (a := 246247) (b := 247147) (c := 247170) (by omega) (by omega) hj8 hs9
  exact hj9

private theorem case_66 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 66 := by
  refine ⟨313170, by omega, A077618_eq_of_scan (p := 312018) (p1 := 312019) (r := 6) (m := 65) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 312019) (b := 312119) (out := 4) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 312119) (b := 312219) (acc := 4) (out := 6) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 312019) (b := 312119) (c := 312219) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 312219) (b := 312319) (acc := 6) (out := 11) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 312019) (b := 312219) (c := 312319) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 312319) (b := 312419) (acc := 11) (out := 15) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 312019) (b := 312319) (c := 312419) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 312419) (b := 312519) (acc := 15) (out := 22) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 312019) (b := 312419) (c := 312519) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 312519) (b := 312619) (acc := 22) (out := 35) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 312019) (b := 312519) (c := 312619) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 312619) (b := 312719) (acc := 35) (out := 39) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 312019) (b := 312619) (c := 312719) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 312719) (b := 312819) (acc := 39) (out := 46) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 312019) (b := 312719) (c := 312819) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 312819) (b := 312919) (acc := 46) (out := 52) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 312019) (b := 312819) (c := 312919) (by omega) (by omega) hj7 hs8
  have hs9 := scanChunk (r := 6) (a := 312919) (b := 313019) (acc := 52) (out := 57) (by omega) (by omega) (by omega) (by rfl)
  have hj9 := scan_join (a := 312019) (b := 312919) (c := 313019) (by omega) (by omega) hj8 hs9
  have hs10 := scanChunk (r := 6) (a := 313019) (b := 313119) (acc := 57) (out := 61) (by omega) (by omega) (by omega) (by rfl)
  have hj10 := scan_join (a := 312019) (b := 313019) (c := 313119) (by omega) (by omega) hj9 hs10
  have hs11 := scanChunk (r := 6) (a := 313119) (b := 313170) (acc := 61) (out := 65) (by omega) (by omega) (by omega) (by rfl)
  have hj11 := scan_join (a := 312019) (b := 313119) (c := 313170) (by omega) (by omega) hj10 hs11
  exact hj11

private theorem case_67 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 67 := by
  refine ⟨323610, by omega, A077618_eq_of_scan (p := 322770) (p1 := 322771) (r := 6) (m := 66) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 322771) (b := 322871) (out := 7) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 322871) (b := 322971) (acc := 7) (out := 12) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 322771) (b := 322871) (c := 322971) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 322971) (b := 323071) (acc := 12) (out := 20) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 322771) (b := 322971) (c := 323071) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 323071) (b := 323171) (acc := 20) (out := 29) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 322771) (b := 323071) (c := 323171) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 323171) (b := 323271) (acc := 29) (out := 37) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 322771) (b := 323171) (c := 323271) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 323271) (b := 323371) (acc := 37) (out := 48) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 322771) (b := 323271) (c := 323371) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 323371) (b := 323471) (acc := 48) (out := 55) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 322771) (b := 323371) (c := 323471) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 323471) (b := 323571) (acc := 55) (out := 63) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 322771) (b := 323471) (c := 323571) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 323571) (b := 323610) (acc := 63) (out := 66) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 322771) (b := 323571) (c := 323610) (by omega) (by omega) hj7 hs8
  exact hj8

private theorem case_68 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 68 := by
  refine ⟨249690, by omega, A077618_eq_of_scan (p := 248710) (p1 := 248711) (r := 6) (m := 67) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 248711) (b := 248811) (out := 10) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 248811) (b := 248911) (acc := 10) (out := 15) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 248711) (b := 248811) (c := 248911) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 248911) (b := 249011) (acc := 15) (out := 19) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 248711) (b := 248911) (c := 249011) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 249011) (b := 249111) (acc := 19) (out := 26) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 248711) (b := 249011) (c := 249111) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 249111) (b := 249211) (acc := 26) (out := 33) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 248711) (b := 249111) (c := 249211) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 249211) (b := 249311) (acc := 33) (out := 37) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 248711) (b := 249211) (c := 249311) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 249311) (b := 249411) (acc := 37) (out := 44) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 248711) (b := 249311) (c := 249411) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 249411) (b := 249511) (acc := 44) (out := 50) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 248711) (b := 249411) (c := 249511) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 249511) (b := 249611) (acc := 50) (out := 59) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 248711) (b := 249511) (c := 249611) (by omega) (by omega) hj7 hs8
  have hs9 := scanChunk (r := 6) (a := 249611) (b := 249690) (acc := 59) (out := 67) (by omega) (by omega) (by omega) (by rfl)
  have hj9 := scan_join (a := 248711) (b := 249611) (c := 249690) (by omega) (by omega) hj8 hs9
  exact hj9

private theorem case_69 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 69 := by
  refine ⟨53130, by omega, A077618_eq_of_scan (p := 51870) (p1 := 51871) (r := 6) (m := 68) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 51871) (b := 51971) (out := 7) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 51971) (b := 52071) (acc := 7) (out := 11) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 51871) (b := 51971) (c := 52071) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 52071) (b := 52171) (acc := 11) (out := 15) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 51871) (b := 52071) (c := 52171) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 52171) (b := 52271) (acc := 15) (out := 21) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 51871) (b := 52171) (c := 52271) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 52271) (b := 52371) (acc := 21) (out := 26) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 51871) (b := 52271) (c := 52371) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 52371) (b := 52471) (acc := 26) (out := 32) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 51871) (b := 52371) (c := 52471) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 52471) (b := 52571) (acc := 32) (out := 38) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 51871) (b := 52471) (c := 52571) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 52571) (b := 52671) (acc := 38) (out := 43) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 51871) (b := 52571) (c := 52671) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 52671) (b := 52771) (acc := 43) (out := 48) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 51871) (b := 52671) (c := 52771) (by omega) (by omega) hj7 hs8
  have hs9 := scanChunk (r := 6) (a := 52771) (b := 52871) (acc := 48) (out := 56) (by omega) (by omega) (by omega) (by rfl)
  have hj9 := scan_join (a := 51871) (b := 52771) (c := 52871) (by omega) (by omega) hj8 hs9
  have hs10 := scanChunk (r := 6) (a := 52871) (b := 52971) (acc := 56) (out := 61) (by omega) (by omega) (by omega) (by rfl)
  have hj10 := scan_join (a := 51871) (b := 52871) (c := 52971) (by omega) (by omega) hj9 hs10
  have hs11 := scanChunk (r := 6) (a := 52971) (b := 53071) (acc := 61) (out := 66) (by omega) (by omega) (by omega) (by rfl)
  have hj11 := scan_join (a := 51871) (b := 52971) (c := 53071) (by omega) (by omega) hj10 hs11
  have hs12 := scanChunk (r := 6) (a := 53071) (b := 53130) (acc := 66) (out := 68) (by omega) (by omega) (by omega) (by rfl)
  have hj12 := scan_join (a := 51871) (b := 53071) (c := 53130) (by omega) (by omega) hj11 hs12
  exact hj12

private theorem case_70 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 70 := by
  refine ⟨286230, by omega, A077618_eq_of_scan (p := 285285) (p1 := 285286) (r := 6) (m := 69) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 285286) (b := 285386) (out := 7) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 285386) (b := 285486) (acc := 7) (out := 12) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 285286) (b := 285386) (c := 285486) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 285486) (b := 285586) (acc := 12) (out := 21) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 285286) (b := 285486) (c := 285586) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 285586) (b := 285686) (acc := 21) (out := 27) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 285286) (b := 285586) (c := 285686) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 285686) (b := 285786) (acc := 27) (out := 37) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 285286) (b := 285686) (c := 285786) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 285786) (b := 285886) (acc := 37) (out := 47) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 285286) (b := 285786) (c := 285886) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 285886) (b := 285986) (acc := 47) (out := 55) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 285286) (b := 285886) (c := 285986) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 285986) (b := 286086) (acc := 55) (out := 60) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 285286) (b := 285986) (c := 286086) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 286086) (b := 286186) (acc := 60) (out := 65) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 285286) (b := 286086) (c := 286186) (by omega) (by omega) hj7 hs8
  have hs9 := scanChunk (r := 6) (a := 286186) (b := 286230) (acc := 65) (out := 69) (by omega) (by omega) (by omega) (by rfl)
  have hj9 := scan_join (a := 285286) (b := 286186) (c := 286230) (by omega) (by omega) hj8 hs9
  exact hj9

private theorem case_71 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 71 := by
  refine ⟨3570, by omega, A077618_eq_of_scan (p := 2730) (p1 := 2731) (r := 5) (m := 70) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 5) (a := 2731) (b := 2831) (out := 4) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 5) (a := 2831) (b := 2931) (acc := 4) (out := 16) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 2731) (b := 2831) (c := 2931) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 5) (a := 2931) (b := 3031) (acc := 16) (out := 21) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 2731) (b := 2931) (c := 3031) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 5) (a := 3031) (b := 3131) (acc := 21) (out := 32) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 2731) (b := 3031) (c := 3131) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 5) (a := 3131) (b := 3231) (acc := 32) (out := 42) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 2731) (b := 3131) (c := 3231) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 5) (a := 3231) (b := 3331) (acc := 42) (out := 52) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 2731) (b := 3231) (c := 3331) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 5) (a := 3331) (b := 3431) (acc := 52) (out := 60) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 2731) (b := 3331) (c := 3431) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 5) (a := 3431) (b := 3531) (acc := 60) (out := 67) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 2731) (b := 3431) (c := 3531) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 5) (a := 3531) (b := 3570) (acc := 67) (out := 70) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 2731) (b := 3531) (c := 3570) (by omega) (by omega) hj7 hs8
  exact hj8

private theorem case_72 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 72 := by
  refine ⟨5610, by omega, A077618_eq_of_scan (p := 4830) (p1 := 4831) (r := 5) (m := 71) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 5) (a := 4831) (b := 4931) (out := 6) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 5) (a := 4931) (b := 5031) (acc := 6) (out := 17) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 4831) (b := 4931) (c := 5031) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 5) (a := 5031) (b := 5131) (acc := 17) (out := 26) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 4831) (b := 5031) (c := 5131) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 5) (a := 5131) (b := 5231) (acc := 26) (out := 32) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 4831) (b := 5131) (c := 5231) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 5) (a := 5231) (b := 5331) (acc := 32) (out := 40) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 4831) (b := 5231) (c := 5331) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 5) (a := 5331) (b := 5431) (acc := 40) (out := 52) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 4831) (b := 5331) (c := 5431) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 5) (a := 5431) (b := 5531) (acc := 52) (out := 62) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 4831) (b := 5431) (c := 5531) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 5) (a := 5531) (b := 5610) (acc := 62) (out := 71) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 4831) (b := 5531) (c := 5610) (by omega) (by omega) hj6 hs7
  exact hj7

private theorem case_73 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 73 := by
  refine ⟨278070, by omega, A077618_eq_of_scan (p := 277134) (p1 := 277135) (r := 6) (m := 72) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 277135) (b := 277235) (out := 3) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 277235) (b := 277335) (acc := 3) (out := 11) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 277135) (b := 277235) (c := 277335) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 277335) (b := 277435) (acc := 11) (out := 21) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 277135) (b := 277335) (c := 277435) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 277435) (b := 277535) (acc := 21) (out := 28) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 277135) (b := 277435) (c := 277535) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 277535) (b := 277635) (acc := 28) (out := 36) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 277135) (b := 277535) (c := 277635) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 277635) (b := 277735) (acc := 36) (out := 46) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 277135) (b := 277635) (c := 277735) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 277735) (b := 277835) (acc := 46) (out := 53) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 277135) (b := 277735) (c := 277835) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 277835) (b := 277935) (acc := 53) (out := 60) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 277135) (b := 277835) (c := 277935) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 277935) (b := 278035) (acc := 60) (out := 69) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 277135) (b := 277935) (c := 278035) (by omega) (by omega) hj7 hs8
  have hs9 := scanChunk (r := 6) (a := 278035) (b := 278070) (acc := 69) (out := 72) (by omega) (by omega) (by omega) (by rfl)
  have hj9 := scan_join (a := 277135) (b := 278035) (c := 278070) (by omega) (by omega) hj8 hs9
  exact hj9

private theorem case_74 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 74 := by
  refine ⟨374946, by omega, A077618_eq_of_scan (p := 374010) (p1 := 374011) (r := 6) (m := 73) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 374011) (b := 374111) (out := 8) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 374111) (b := 374211) (acc := 8) (out := 15) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 374011) (b := 374111) (c := 374211) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 374211) (b := 374311) (acc := 15) (out := 26) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 374011) (b := 374211) (c := 374311) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 374311) (b := 374411) (acc := 26) (out := 35) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 374011) (b := 374311) (c := 374411) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 374411) (b := 374511) (acc := 35) (out := 42) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 374011) (b := 374411) (c := 374511) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 374511) (b := 374611) (acc := 42) (out := 54) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 374011) (b := 374511) (c := 374611) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 374611) (b := 374711) (acc := 54) (out := 60) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 374011) (b := 374611) (c := 374711) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 374711) (b := 374811) (acc := 60) (out := 67) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 374011) (b := 374711) (c := 374811) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 374811) (b := 374911) (acc := 67) (out := 70) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 374011) (b := 374811) (c := 374911) (by omega) (by omega) hj7 hs8
  have hs9 := scanChunk (r := 6) (a := 374911) (b := 374946) (acc := 70) (out := 73) (by omega) (by omega) (by omega) (by rfl)
  have hj9 := scan_join (a := 374011) (b := 374911) (c := 374946) (by omega) (by omega) hj8 hs9
  exact hj9

private theorem case_75 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 75 := by
  refine ⟨366366, by omega, A077618_eq_of_scan (p := 365190) (p1 := 365191) (r := 6) (m := 74) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 365191) (b := 365291) (out := 7) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 365291) (b := 365391) (acc := 7) (out := 14) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 365191) (b := 365291) (c := 365391) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 365391) (b := 365491) (acc := 14) (out := 22) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 365191) (b := 365391) (c := 365491) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 365491) (b := 365591) (acc := 22) (out := 29) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 365191) (b := 365491) (c := 365591) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 365591) (b := 365691) (acc := 29) (out := 32) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 365191) (b := 365591) (c := 365691) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 365691) (b := 365791) (acc := 32) (out := 36) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 365191) (b := 365691) (c := 365791) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 365791) (b := 365891) (acc := 36) (out := 42) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 365191) (b := 365791) (c := 365891) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 365891) (b := 365991) (acc := 42) (out := 47) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 365191) (b := 365891) (c := 365991) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 365991) (b := 366091) (acc := 47) (out := 54) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 365191) (b := 365991) (c := 366091) (by omega) (by omega) hj7 hs8
  have hs9 := scanChunk (r := 6) (a := 366091) (b := 366191) (acc := 54) (out := 61) (by omega) (by omega) (by omega) (by rfl)
  have hj9 := scan_join (a := 365191) (b := 366091) (c := 366191) (by omega) (by omega) hj8 hs9
  have hs10 := scanChunk (r := 6) (a := 366191) (b := 366291) (acc := 61) (out := 70) (by omega) (by omega) (by omega) (by rfl)
  have hj10 := scan_join (a := 365191) (b := 366191) (c := 366291) (by omega) (by omega) hj9 hs10
  have hs11 := scanChunk (r := 6) (a := 366291) (b := 366366) (acc := 70) (out := 74) (by omega) (by omega) (by omega) (by rfl)
  have hj11 := scan_join (a := 365191) (b := 366291) (c := 366366) (by omega) (by omega) hj10 hs11
  exact hj11

private theorem case_76 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 76 := by
  refine ⟨226590, by omega, A077618_eq_of_scan (p := 225330) (p1 := 225331) (r := 6) (m := 75) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 225331) (b := 225431) (out := 6) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 225431) (b := 225531) (acc := 6) (out := 12) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 225331) (b := 225431) (c := 225531) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 225531) (b := 225631) (acc := 12) (out := 19) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 225331) (b := 225531) (c := 225631) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 225631) (b := 225731) (acc := 19) (out := 22) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 225331) (b := 225631) (c := 225731) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 225731) (b := 225831) (acc := 22) (out := 35) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 225331) (b := 225731) (c := 225831) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 225831) (b := 225931) (acc := 35) (out := 44) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 225331) (b := 225831) (c := 225931) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 225931) (b := 226031) (acc := 44) (out := 47) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 225331) (b := 225931) (c := 226031) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 226031) (b := 226131) (acc := 47) (out := 53) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 225331) (b := 226031) (c := 226131) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 226131) (b := 226231) (acc := 53) (out := 59) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 225331) (b := 226131) (c := 226231) (by omega) (by omega) hj7 hs8
  have hs9 := scanChunk (r := 6) (a := 226231) (b := 226331) (acc := 59) (out := 65) (by omega) (by omega) (by omega) (by rfl)
  have hj9 := scan_join (a := 225331) (b := 226231) (c := 226331) (by omega) (by omega) hj8 hs9
  have hs10 := scanChunk (r := 6) (a := 226331) (b := 226431) (acc := 65) (out := 70) (by omega) (by omega) (by omega) (by rfl)
  have hj10 := scan_join (a := 225331) (b := 226331) (c := 226431) (by omega) (by omega) hj9 hs10
  have hs11 := scanChunk (r := 6) (a := 226431) (b := 226531) (acc := 70) (out := 74) (by omega) (by omega) (by omega) (by rfl)
  have hj11 := scan_join (a := 225331) (b := 226431) (c := 226531) (by omega) (by omega) hj10 hs11
  have hs12 := scanChunk (r := 6) (a := 226531) (b := 226590) (acc := 74) (out := 75) (by omega) (by omega) (by omega) (by rfl)
  have hj12 := scan_join (a := 225331) (b := 226531) (c := 226590) (by omega) (by omega) hj11 hs12
  exact hj12

private theorem case_77 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 77 := by
  refine ⟨7410, by omega, A077618_eq_of_scan (p := 6630) (p1 := 6631) (r := 5) (m := 76) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 5) (a := 6631) (b := 6731) (out := 11) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 5) (a := 6731) (b := 6831) (acc := 11) (out := 20) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 6631) (b := 6731) (c := 6831) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 5) (a := 6831) (b := 6931) (acc := 20) (out := 28) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 6631) (b := 6831) (c := 6931) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 5) (a := 6931) (b := 7031) (acc := 28) (out := 36) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 6631) (b := 6931) (c := 7031) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 5) (a := 7031) (b := 7131) (acc := 36) (out := 49) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 6631) (b := 7031) (c := 7131) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 5) (a := 7131) (b := 7231) (acc := 49) (out := 60) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 6631) (b := 7131) (c := 7231) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 5) (a := 7231) (b := 7331) (acc := 60) (out := 69) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 6631) (b := 7231) (c := 7331) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 5) (a := 7331) (b := 7410) (acc := 69) (out := 76) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 6631) (b := 7331) (c := 7410) (by omega) (by omega) hj6 hs7
  exact hj7

private theorem case_78 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 78 := by
  refine ⟨324786, by omega, A077618_eq_of_scan (p := 323610) (p1 := 323611) (r := 6) (m := 77) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 323611) (b := 323711) (out := 3) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 323711) (b := 323811) (acc := 3) (out := 7) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 323611) (b := 323711) (c := 323811) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 323811) (b := 323911) (acc := 7) (out := 16) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 323611) (b := 323811) (c := 323911) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 323911) (b := 324011) (acc := 16) (out := 20) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 323611) (b := 323911) (c := 324011) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 324011) (b := 324111) (acc := 20) (out := 29) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 323611) (b := 324011) (c := 324111) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 324111) (b := 324211) (acc := 29) (out := 37) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 323611) (b := 324111) (c := 324211) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 324211) (b := 324311) (acc := 37) (out := 44) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 323611) (b := 324211) (c := 324311) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 324311) (b := 324411) (acc := 44) (out := 48) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 323611) (b := 324311) (c := 324411) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 324411) (b := 324511) (acc := 48) (out := 55) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 323611) (b := 324411) (c := 324511) (by omega) (by omega) hj7 hs8
  have hs9 := scanChunk (r := 6) (a := 324511) (b := 324611) (acc := 55) (out := 62) (by omega) (by omega) (by omega) (by rfl)
  have hj9 := scan_join (a := 323611) (b := 324511) (c := 324611) (by omega) (by omega) hj8 hs9
  have hs10 := scanChunk (r := 6) (a := 324611) (b := 324711) (acc := 62) (out := 71) (by omega) (by omega) (by omega) (by rfl)
  have hj10 := scan_join (a := 323611) (b := 324611) (c := 324711) (by omega) (by omega) hj9 hs10
  have hs11 := scanChunk (r := 6) (a := 324711) (b := 324786) (acc := 71) (out := 77) (by omega) (by omega) (by omega) (by rfl)
  have hj11 := scan_join (a := 323611) (b := 324711) (c := 324786) (by omega) (by omega) hj10 hs11
  exact hj11

private theorem case_79 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 79 := by
  refine ⟨8610, by omega, A077618_eq_of_scan (p := 7854) (p1 := 7855) (r := 5) (m := 78) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 5) (a := 7855) (b := 7955) (out := 9) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 5) (a := 7955) (b := 8055) (acc := 9) (out := 22) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 7855) (b := 7955) (c := 8055) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 5) (a := 8055) (b := 8155) (acc := 22) (out := 35) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 7855) (b := 8055) (c := 8155) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 5) (a := 8155) (b := 8255) (acc := 35) (out := 42) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 7855) (b := 8155) (c := 8255) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 5) (a := 8255) (b := 8355) (acc := 42) (out := 53) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 7855) (b := 8255) (c := 8355) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 5) (a := 8355) (b := 8455) (acc := 53) (out := 65) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 7855) (b := 8355) (c := 8455) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 5) (a := 8455) (b := 8555) (acc := 65) (out := 74) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 7855) (b := 8455) (c := 8555) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 5) (a := 8555) (b := 8610) (acc := 74) (out := 78) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 7855) (b := 8555) (c := 8610) (by omega) (by omega) hj6 hs7
  exact hj7

private theorem case_80 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 80 := by
  refine ⟨257070, by omega, A077618_eq_of_scan (p := 255990) (p1 := 255991) (r := 6) (m := 79) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 255991) (b := 256091) (out := 14) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 256091) (b := 256191) (acc := 14) (out := 23) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 255991) (b := 256091) (c := 256191) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 256191) (b := 256291) (acc := 23) (out := 31) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 255991) (b := 256191) (c := 256291) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 256291) (b := 256391) (acc := 31) (out := 40) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 255991) (b := 256291) (c := 256391) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 256391) (b := 256491) (acc := 40) (out := 47) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 255991) (b := 256391) (c := 256491) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 256491) (b := 256591) (acc := 47) (out := 50) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 255991) (b := 256491) (c := 256591) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 256591) (b := 256691) (acc := 50) (out := 55) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 255991) (b := 256591) (c := 256691) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 256691) (b := 256791) (acc := 55) (out := 65) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 255991) (b := 256691) (c := 256791) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 256791) (b := 256891) (acc := 65) (out := 70) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 255991) (b := 256791) (c := 256891) (by omega) (by omega) hj7 hs8
  have hs9 := scanChunk (r := 6) (a := 256891) (b := 256991) (acc := 70) (out := 75) (by omega) (by omega) (by omega) (by rfl)
  have hj9 := scan_join (a := 255991) (b := 256891) (c := 256991) (by omega) (by omega) hj8 hs9
  have hs10 := scanChunk (r := 6) (a := 256991) (b := 257070) (acc := 75) (out := 79) (by omega) (by omega) (by omega) (by rfl)
  have hj10 := scan_join (a := 255991) (b := 256991) (c := 257070) (by omega) (by omega) hj9 hs10
  exact hj10

private theorem case_81 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 81 := by
  refine ⟨147630, by omega, A077618_eq_of_scan (p := 146370) (p1 := 146371) (r := 6) (m := 80) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 146371) (b := 146471) (out := 4) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 146471) (b := 146571) (acc := 4) (out := 10) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 146371) (b := 146471) (c := 146571) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 146571) (b := 146671) (acc := 10) (out := 16) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 146371) (b := 146571) (c := 146671) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 146671) (b := 146771) (acc := 16) (out := 23) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 146371) (b := 146671) (c := 146771) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 146771) (b := 146871) (acc := 23) (out := 29) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 146371) (b := 146771) (c := 146871) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 146871) (b := 146971) (acc := 29) (out := 37) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 146371) (b := 146871) (c := 146971) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 146971) (b := 147071) (acc := 37) (out := 42) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 146371) (b := 146971) (c := 147071) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 147071) (b := 147171) (acc := 42) (out := 51) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 146371) (b := 147071) (c := 147171) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 147171) (b := 147271) (acc := 51) (out := 58) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 146371) (b := 147171) (c := 147271) (by omega) (by omega) hj7 hs8
  have hs9 := scanChunk (r := 6) (a := 147271) (b := 147371) (acc := 58) (out := 65) (by omega) (by omega) (by omega) (by rfl)
  have hj9 := scan_join (a := 146371) (b := 147271) (c := 147371) (by omega) (by omega) hj8 hs9
  have hs10 := scanChunk (r := 6) (a := 147371) (b := 147471) (acc := 65) (out := 69) (by omega) (by omega) (by omega) (by rfl)
  have hj10 := scan_join (a := 146371) (b := 147371) (c := 147471) (by omega) (by omega) hj9 hs10
  have hs11 := scanChunk (r := 6) (a := 147471) (b := 147571) (acc := 69) (out := 76) (by omega) (by omega) (by omega) (by rfl)
  have hj11 := scan_join (a := 146371) (b := 147471) (c := 147571) (by omega) (by omega) hj10 hs11
  have hs12 := scanChunk (r := 6) (a := 147571) (b := 147630) (acc := 76) (out := 80) (by omega) (by omega) (by omega) (by rfl)
  have hj12 := scan_join (a := 146371) (b := 147571) (c := 147630) (by omega) (by omega) hj11 hs12
  exact hj12

private theorem case_82 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 82 := by
  refine ⟨72930, by omega, A077618_eq_of_scan (p := 71610) (p1 := 71611) (r := 6) (m := 81) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 71611) (b := 71711) (out := 7) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 71711) (b := 71811) (acc := 7) (out := 15) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 71611) (b := 71711) (c := 71811) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 71811) (b := 71911) (acc := 15) (out := 21) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 71611) (b := 71811) (c := 71911) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 71911) (b := 72011) (acc := 21) (out := 29) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 71611) (b := 71911) (c := 72011) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 72011) (b := 72111) (acc := 29) (out := 32) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 71611) (b := 72011) (c := 72111) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 72111) (b := 72211) (acc := 32) (out := 38) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 71611) (b := 72111) (c := 72211) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 72211) (b := 72311) (acc := 38) (out := 44) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 71611) (b := 72211) (c := 72311) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 72311) (b := 72411) (acc := 44) (out := 48) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 71611) (b := 72311) (c := 72411) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 72411) (b := 72511) (acc := 48) (out := 53) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 71611) (b := 72411) (c := 72511) (by omega) (by omega) hj7 hs8
  have hs9 := scanChunk (r := 6) (a := 72511) (b := 72611) (acc := 53) (out := 59) (by omega) (by omega) (by omega) (by rfl)
  have hj9 := scan_join (a := 71611) (b := 72511) (c := 72611) (by omega) (by omega) hj8 hs9
  have hs10 := scanChunk (r := 6) (a := 72611) (b := 72711) (acc := 59) (out := 68) (by omega) (by omega) (by omega) (by rfl)
  have hj10 := scan_join (a := 71611) (b := 72611) (c := 72711) (by omega) (by omega) hj9 hs10
  have hs11 := scanChunk (r := 6) (a := 72711) (b := 72811) (acc := 68) (out := 76) (by omega) (by omega) (by omega) (by rfl)
  have hj11 := scan_join (a := 71611) (b := 72711) (c := 72811) (by omega) (by omega) hj10 hs11
  have hs12 := scanChunk (r := 6) (a := 72811) (b := 72911) (acc := 76) (out := 81) (by omega) (by omega) (by omega) (by rfl)
  have hj12 := scan_join (a := 71611) (b := 72811) (c := 72911) (by omega) (by omega) hj11 hs12
  have hs13 := scanChunk (r := 6) (a := 72911) (b := 72930) (acc := 81) (out := 81) (by omega) (by omega) (by omega) (by rfl)
  have hj13 := scan_join (a := 71611) (b := 72911) (c := 72930) (by omega) (by omega) hj12 hs13
  exact hj13

private theorem case_83 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 83 := by
  refine ⟨253110, by omega, A077618_eq_of_scan (p := 251790) (p1 := 251791) (r := 6) (m := 82) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 251791) (b := 251891) (out := 8) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 251891) (b := 251991) (acc := 8) (out := 16) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 251791) (b := 251891) (c := 251991) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 251991) (b := 252091) (acc := 16) (out := 22) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 251791) (b := 251991) (c := 252091) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 252091) (b := 252191) (acc := 22) (out := 27) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 251791) (b := 252091) (c := 252191) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 252191) (b := 252291) (acc := 27) (out := 31) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 251791) (b := 252191) (c := 252291) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 252291) (b := 252391) (acc := 31) (out := 36) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 251791) (b := 252291) (c := 252391) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 252391) (b := 252491) (acc := 36) (out := 43) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 251791) (b := 252391) (c := 252491) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 252491) (b := 252591) (acc := 43) (out := 50) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 251791) (b := 252491) (c := 252591) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 252591) (b := 252691) (acc := 50) (out := 54) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 251791) (b := 252591) (c := 252691) (by omega) (by omega) hj7 hs8
  have hs9 := scanChunk (r := 6) (a := 252691) (b := 252791) (acc := 54) (out := 60) (by omega) (by omega) (by omega) (by rfl)
  have hj9 := scan_join (a := 251791) (b := 252691) (c := 252791) (by omega) (by omega) hj8 hs9
  have hs10 := scanChunk (r := 6) (a := 252791) (b := 252891) (acc := 60) (out := 67) (by omega) (by omega) (by omega) (by rfl)
  have hj10 := scan_join (a := 251791) (b := 252791) (c := 252891) (by omega) (by omega) hj9 hs10
  have hs11 := scanChunk (r := 6) (a := 252891) (b := 252991) (acc := 67) (out := 74) (by omega) (by omega) (by omega) (by rfl)
  have hj11 := scan_join (a := 251791) (b := 252891) (c := 252991) (by omega) (by omega) hj10 hs11
  have hs12 := scanChunk (r := 6) (a := 252991) (b := 253091) (acc := 74) (out := 79) (by omega) (by omega) (by omega) (by rfl)
  have hj12 := scan_join (a := 251791) (b := 252991) (c := 253091) (by omega) (by omega) hj11 hs12
  have hs13 := scanChunk (r := 6) (a := 253091) (b := 253110) (acc := 79) (out := 82) (by omega) (by omega) (by omega) (by rfl)
  have hj13 := scan_join (a := 251791) (b := 253091) (c := 253110) (by omega) (by omega) hj12 hs13
  exact hj13

private theorem case_84 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 84 := by
  refine ⟨303810, by omega, A077618_eq_of_scan (p := 302610) (p1 := 302611) (r := 6) (m := 83) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 302611) (b := 302711) (out := 6) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 302711) (b := 302811) (acc := 6) (out := 14) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 302611) (b := 302711) (c := 302811) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 302811) (b := 302911) (acc := 14) (out := 24) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 302611) (b := 302811) (c := 302911) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 302911) (b := 303011) (acc := 24) (out := 31) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 302611) (b := 302911) (c := 303011) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 303011) (b := 303111) (acc := 31) (out := 40) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 302611) (b := 303011) (c := 303111) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 303111) (b := 303211) (acc := 40) (out := 50) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 302611) (b := 303111) (c := 303211) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 303211) (b := 303311) (acc := 50) (out := 53) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 302611) (b := 303211) (c := 303311) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 303311) (b := 303411) (acc := 53) (out := 58) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 302611) (b := 303311) (c := 303411) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 303411) (b := 303511) (acc := 58) (out := 67) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 302611) (b := 303411) (c := 303511) (by omega) (by omega) hj7 hs8
  have hs9 := scanChunk (r := 6) (a := 303511) (b := 303611) (acc := 67) (out := 70) (by omega) (by omega) (by omega) (by rfl)
  have hj9 := scan_join (a := 302611) (b := 303511) (c := 303611) (by omega) (by omega) hj8 hs9
  have hs10 := scanChunk (r := 6) (a := 303611) (b := 303711) (acc := 70) (out := 75) (by omega) (by omega) (by omega) (by rfl)
  have hj10 := scan_join (a := 302611) (b := 303611) (c := 303711) (by omega) (by omega) hj9 hs10
  have hs11 := scanChunk (r := 6) (a := 303711) (b := 303810) (acc := 75) (out := 83) (by omega) (by omega) (by omega) (by rfl)
  have hj11 := scan_join (a := 302611) (b := 303711) (c := 303810) (by omega) (by omega) hj10 hs11
  exact hj11

private theorem case_85 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 85 := by
  refine ⟨317730, by omega, A077618_eq_of_scan (p := 316470) (p1 := 316471) (r := 6) (m := 84) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 316471) (b := 316571) (out := 5) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 316571) (b := 316671) (acc := 5) (out := 13) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 316471) (b := 316571) (c := 316671) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 316671) (b := 316771) (acc := 13) (out := 18) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 316471) (b := 316671) (c := 316771) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 316771) (b := 316871) (acc := 18) (out := 26) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 316471) (b := 316771) (c := 316871) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 316871) (b := 316971) (acc := 26) (out := 32) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 316471) (b := 316871) (c := 316971) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 316971) (b := 317071) (acc := 32) (out := 38) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 316471) (b := 316971) (c := 317071) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 317071) (b := 317171) (acc := 38) (out := 46) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 316471) (b := 317071) (c := 317171) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 317171) (b := 317271) (acc := 46) (out := 52) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 316471) (b := 317171) (c := 317271) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 317271) (b := 317371) (acc := 52) (out := 59) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 316471) (b := 317271) (c := 317371) (by omega) (by omega) hj7 hs8
  have hs9 := scanChunk (r := 6) (a := 317371) (b := 317471) (acc := 59) (out := 63) (by omega) (by omega) (by omega) (by rfl)
  have hj9 := scan_join (a := 316471) (b := 317371) (c := 317471) (by omega) (by omega) hj8 hs9
  have hs10 := scanChunk (r := 6) (a := 317471) (b := 317571) (acc := 63) (out := 72) (by omega) (by omega) (by omega) (by rfl)
  have hj10 := scan_join (a := 316471) (b := 317471) (c := 317571) (by omega) (by omega) hj9 hs10
  have hs11 := scanChunk (r := 6) (a := 317571) (b := 317671) (acc := 72) (out := 80) (by omega) (by omega) (by omega) (by rfl)
  have hj11 := scan_join (a := 316471) (b := 317571) (c := 317671) (by omega) (by omega) hj10 hs11
  have hs12 := scanChunk (r := 6) (a := 317671) (b := 317730) (acc := 80) (out := 84) (by omega) (by omega) (by omega) (by rfl)
  have hj12 := scan_join (a := 316471) (b := 317671) (c := 317730) (by omega) (by omega) hj11 hs12
  exact hj12

private theorem case_86 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 86 := by
  refine ⟨225330, by omega, A077618_eq_of_scan (p := 224070) (p1 := 224071) (r := 6) (m := 85) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 224071) (b := 224171) (out := 4) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 224171) (b := 224271) (acc := 4) (out := 13) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 224071) (b := 224171) (c := 224271) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 224271) (b := 224371) (acc := 13) (out := 22) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 224071) (b := 224271) (c := 224371) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 224371) (b := 224471) (acc := 22) (out := 28) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 224071) (b := 224371) (c := 224471) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 224471) (b := 224571) (acc := 28) (out := 35) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 224071) (b := 224471) (c := 224571) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 224571) (b := 224671) (acc := 35) (out := 44) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 224071) (b := 224571) (c := 224671) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 224671) (b := 224771) (acc := 44) (out := 54) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 224071) (b := 224671) (c := 224771) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 224771) (b := 224871) (acc := 54) (out := 59) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 224071) (b := 224771) (c := 224871) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 224871) (b := 224971) (acc := 59) (out := 64) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 224071) (b := 224871) (c := 224971) (by omega) (by omega) hj7 hs8
  have hs9 := scanChunk (r := 6) (a := 224971) (b := 225071) (acc := 64) (out := 64) (by omega) (by omega) (by omega) (by rfl)
  have hj9 := scan_join (a := 224071) (b := 224971) (c := 225071) (by omega) (by omega) hj8 hs9
  have hs10 := scanChunk (r := 6) (a := 225071) (b := 225171) (acc := 64) (out := 74) (by omega) (by omega) (by omega) (by rfl)
  have hj10 := scan_join (a := 224071) (b := 225071) (c := 225171) (by omega) (by omega) hj9 hs10
  have hs11 := scanChunk (r := 6) (a := 225171) (b := 225271) (acc := 74) (out := 81) (by omega) (by omega) (by omega) (by rfl)
  have hj11 := scan_join (a := 224071) (b := 225171) (c := 225271) (by omega) (by omega) hj10 hs11
  have hs12 := scanChunk (r := 6) (a := 225271) (b := 225330) (acc := 81) (out := 85) (by omega) (by omega) (by omega) (by rfl)
  have hj12 := scan_join (a := 224071) (b := 225271) (c := 225330) (by omega) (by omega) hj11 hs12
  exact hj12

private theorem case_87 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 87 := by
  refine ⟨480810, by omega, A077618_eq_of_scan (p := 479570) (p1 := 479571) (r := 6) (m := 86) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 479571) (b := 479671) (out := 7) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 479671) (b := 479771) (acc := 7) (out := 13) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 479571) (b := 479671) (c := 479771) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 479771) (b := 479871) (acc := 13) (out := 20) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 479571) (b := 479771) (c := 479871) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 479871) (b := 479971) (acc := 20) (out := 25) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 479571) (b := 479871) (c := 479971) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 479971) (b := 480071) (acc := 25) (out := 33) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 479571) (b := 479971) (c := 480071) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 480071) (b := 480171) (acc := 33) (out := 39) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 479571) (b := 480071) (c := 480171) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 480171) (b := 480271) (acc := 39) (out := 43) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 479571) (b := 480171) (c := 480271) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 480271) (b := 480371) (acc := 43) (out := 53) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 479571) (b := 480271) (c := 480371) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 480371) (b := 480471) (acc := 53) (out := 60) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 479571) (b := 480371) (c := 480471) (by omega) (by omega) hj7 hs8
  have hs9 := scanChunk (r := 6) (a := 480471) (b := 480571) (acc := 60) (out := 70) (by omega) (by omega) (by omega) (by rfl)
  have hj9 := scan_join (a := 479571) (b := 480471) (c := 480571) (by omega) (by omega) hj8 hs9
  have hs10 := scanChunk (r := 6) (a := 480571) (b := 480671) (acc := 70) (out := 74) (by omega) (by omega) (by omega) (by rfl)
  have hj10 := scan_join (a := 479571) (b := 480571) (c := 480671) (by omega) (by omega) hj9 hs10
  have hs11 := scanChunk (r := 6) (a := 480671) (b := 480771) (acc := 74) (out := 83) (by omega) (by omega) (by omega) (by rfl)
  have hj11 := scan_join (a := 479571) (b := 480671) (c := 480771) (by omega) (by omega) hj10 hs11
  have hs12 := scanChunk (r := 6) (a := 480771) (b := 480810) (acc := 83) (out := 86) (by omega) (by omega) (by omega) (by rfl)
  have hj12 := scan_join (a := 479571) (b := 480771) (c := 480810) (by omega) (by omega) hj11 hs12
  exact hj12

private theorem case_88 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 88 := by
  refine ⟨871530, by omega, A077618_eq_of_scan (p := 870366) (p1 := 870367) (r := 6) (m := 87) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 870367) (b := 870467) (out := 8) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 870467) (b := 870567) (acc := 8) (out := 19) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 870367) (b := 870467) (c := 870567) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 870567) (b := 870667) (acc := 19) (out := 27) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 870367) (b := 870567) (c := 870667) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 870667) (b := 870767) (acc := 27) (out := 36) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 870367) (b := 870667) (c := 870767) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 870767) (b := 870867) (acc := 36) (out := 43) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 870367) (b := 870767) (c := 870867) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 870867) (b := 870967) (acc := 43) (out := 50) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 870367) (b := 870867) (c := 870967) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 870967) (b := 871067) (acc := 50) (out := 55) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 870367) (b := 870967) (c := 871067) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 871067) (b := 871167) (acc := 55) (out := 64) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 870367) (b := 871067) (c := 871167) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 871167) (b := 871267) (acc := 64) (out := 70) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 870367) (b := 871167) (c := 871267) (by omega) (by omega) hj7 hs8
  have hs9 := scanChunk (r := 6) (a := 871267) (b := 871367) (acc := 70) (out := 77) (by omega) (by omega) (by omega) (by rfl)
  have hj9 := scan_join (a := 870367) (b := 871267) (c := 871367) (by omega) (by omega) hj8 hs9
  have hs10 := scanChunk (r := 6) (a := 871367) (b := 871467) (acc := 77) (out := 84) (by omega) (by omega) (by omega) (by rfl)
  have hj10 := scan_join (a := 870367) (b := 871367) (c := 871467) (by omega) (by omega) hj9 hs10
  have hs11 := scanChunk (r := 6) (a := 871467) (b := 871530) (acc := 84) (out := 87) (by omega) (by omega) (by omega) (by rfl)
  have hj11 := scan_join (a := 870367) (b := 871467) (c := 871530) (by omega) (by omega) hj10 hs11
  exact hj11

private theorem case_89 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 89 := by
  refine ⟨473970, by omega, A077618_eq_of_scan (p := 472758) (p1 := 472759) (r := 6) (m := 88) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 472759) (b := 472859) (out := 11) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 472859) (b := 472959) (acc := 11) (out := 19) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 472759) (b := 472859) (c := 472959) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 472959) (b := 473059) (acc := 19) (out := 24) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 472759) (b := 472959) (c := 473059) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 473059) (b := 473159) (acc := 24) (out := 31) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 472759) (b := 473059) (c := 473159) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 473159) (b := 473259) (acc := 31) (out := 38) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 472759) (b := 473159) (c := 473259) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 473259) (b := 473359) (acc := 38) (out := 40) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 472759) (b := 473259) (c := 473359) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 473359) (b := 473459) (acc := 40) (out := 46) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 472759) (b := 473359) (c := 473459) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 473459) (b := 473559) (acc := 46) (out := 58) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 472759) (b := 473459) (c := 473559) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 473559) (b := 473659) (acc := 58) (out := 65) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 472759) (b := 473559) (c := 473659) (by omega) (by omega) hj7 hs8
  have hs9 := scanChunk (r := 6) (a := 473659) (b := 473759) (acc := 65) (out := 73) (by omega) (by omega) (by omega) (by rfl)
  have hj9 := scan_join (a := 472759) (b := 473659) (c := 473759) (by omega) (by omega) hj8 hs9
  have hs10 := scanChunk (r := 6) (a := 473759) (b := 473859) (acc := 73) (out := 80) (by omega) (by omega) (by omega) (by rfl)
  have hj10 := scan_join (a := 472759) (b := 473759) (c := 473859) (by omega) (by omega) hj9 hs10
  have hs11 := scanChunk (r := 6) (a := 473859) (b := 473959) (acc := 80) (out := 87) (by omega) (by omega) (by omega) (by rfl)
  have hj11 := scan_join (a := 472759) (b := 473859) (c := 473959) (by omega) (by omega) hj10 hs11
  have hs12 := scanChunk (r := 6) (a := 473959) (b := 473970) (acc := 87) (out := 88) (by omega) (by omega) (by omega) (by rfl)
  have hj12 := scan_join (a := 472759) (b := 473959) (c := 473970) (by omega) (by omega) hj11 hs12
  exact hj12

private theorem case_90 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 90 := by
  refine ⟨264810, by omega, A077618_eq_of_scan (p := 263670) (p1 := 263671) (r := 6) (m := 89) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 263671) (b := 263771) (out := 6) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 263771) (b := 263871) (acc := 6) (out := 17) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 263671) (b := 263771) (c := 263871) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 263871) (b := 263971) (acc := 17) (out := 22) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 263671) (b := 263871) (c := 263971) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 263971) (b := 264071) (acc := 22) (out := 28) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 263671) (b := 263971) (c := 264071) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 264071) (b := 264171) (acc := 28) (out := 36) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 263671) (b := 264071) (c := 264171) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 264171) (b := 264271) (acc := 36) (out := 43) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 263671) (b := 264171) (c := 264271) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 264271) (b := 264371) (acc := 43) (out := 54) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 263671) (b := 264271) (c := 264371) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 264371) (b := 264471) (acc := 54) (out := 62) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 263671) (b := 264371) (c := 264471) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 264471) (b := 264571) (acc := 62) (out := 70) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 263671) (b := 264471) (c := 264571) (by omega) (by omega) hj7 hs8
  have hs9 := scanChunk (r := 6) (a := 264571) (b := 264671) (acc := 70) (out := 74) (by omega) (by omega) (by omega) (by rfl)
  have hj9 := scan_join (a := 263671) (b := 264571) (c := 264671) (by omega) (by omega) hj8 hs9
  have hs10 := scanChunk (r := 6) (a := 264671) (b := 264771) (acc := 74) (out := 86) (by omega) (by omega) (by omega) (by rfl)
  have hj10 := scan_join (a := 263671) (b := 264671) (c := 264771) (by omega) (by omega) hj9 hs10
  have hs11 := scanChunk (r := 6) (a := 264771) (b := 264810) (acc := 86) (out := 89) (by omega) (by omega) (by omega) (by rfl)
  have hj11 := scan_join (a := 263671) (b := 264771) (c := 264810) (by omega) (by omega) hj10 hs11
  exact hj11

private theorem case_91 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 91 := by
  refine ⟨188790, by omega, A077618_eq_of_scan (p := 187530) (p1 := 187531) (r := 6) (m := 90) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 187531) (b := 187631) (out := 8) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 187631) (b := 187731) (acc := 8) (out := 13) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 187531) (b := 187631) (c := 187731) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 187731) (b := 187831) (acc := 13) (out := 18) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 187531) (b := 187731) (c := 187831) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 187831) (b := 187931) (acc := 18) (out := 27) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 187531) (b := 187831) (c := 187931) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 187931) (b := 188031) (acc := 27) (out := 40) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 187531) (b := 187931) (c := 188031) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 188031) (b := 188131) (acc := 40) (out := 48) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 187531) (b := 188031) (c := 188131) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 188131) (b := 188231) (acc := 48) (out := 54) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 187531) (b := 188131) (c := 188231) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 188231) (b := 188331) (acc := 54) (out := 60) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 187531) (b := 188231) (c := 188331) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 188331) (b := 188431) (acc := 60) (out := 68) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 187531) (b := 188331) (c := 188431) (by omega) (by omega) hj7 hs8
  have hs9 := scanChunk (r := 6) (a := 188431) (b := 188531) (acc := 68) (out := 72) (by omega) (by omega) (by omega) (by rfl)
  have hj9 := scan_join (a := 187531) (b := 188431) (c := 188531) (by omega) (by omega) hj8 hs9
  have hs10 := scanChunk (r := 6) (a := 188531) (b := 188631) (acc := 72) (out := 79) (by omega) (by omega) (by omega) (by rfl)
  have hj10 := scan_join (a := 187531) (b := 188531) (c := 188631) (by omega) (by omega) hj9 hs10
  have hs11 := scanChunk (r := 6) (a := 188631) (b := 188731) (acc := 79) (out := 88) (by omega) (by omega) (by omega) (by rfl)
  have hj11 := scan_join (a := 187531) (b := 188631) (c := 188731) (by omega) (by omega) hj10 hs11
  have hs12 := scanChunk (r := 6) (a := 188731) (b := 188790) (acc := 88) (out := 90) (by omega) (by omega) (by omega) (by rfl)
  have hj12 := scan_join (a := 187531) (b := 188731) (c := 188790) (by omega) (by omega) hj11 hs12
  exact hj12

private theorem case_92 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 92 := by
  refine ⟨632730, by omega, A077618_eq_of_scan (p := 631470) (p1 := 631471) (r := 6) (m := 91) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 631471) (b := 631571) (out := 6) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 631571) (b := 631671) (acc := 6) (out := 10) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 631471) (b := 631571) (c := 631671) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 631671) (b := 631771) (acc := 10) (out := 18) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 631471) (b := 631671) (c := 631771) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 631771) (b := 631871) (acc := 18) (out := 23) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 631471) (b := 631771) (c := 631871) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 631871) (b := 631971) (acc := 23) (out := 33) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 631471) (b := 631871) (c := 631971) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 631971) (b := 632071) (acc := 33) (out := 42) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 631471) (b := 631971) (c := 632071) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 632071) (b := 632171) (acc := 42) (out := 47) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 631471) (b := 632071) (c := 632171) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 632171) (b := 632271) (acc := 47) (out := 55) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 631471) (b := 632171) (c := 632271) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 632271) (b := 632371) (acc := 55) (out := 63) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 631471) (b := 632271) (c := 632371) (by omega) (by omega) hj7 hs8
  have hs9 := scanChunk (r := 6) (a := 632371) (b := 632471) (acc := 63) (out := 73) (by omega) (by omega) (by omega) (by rfl)
  have hj9 := scan_join (a := 631471) (b := 632371) (c := 632471) (by omega) (by omega) hj8 hs9
  have hs10 := scanChunk (r := 6) (a := 632471) (b := 632571) (acc := 73) (out := 81) (by omega) (by omega) (by omega) (by rfl)
  have hj10 := scan_join (a := 631471) (b := 632471) (c := 632571) (by omega) (by omega) hj9 hs10
  have hs11 := scanChunk (r := 6) (a := 632571) (b := 632671) (acc := 81) (out := 87) (by omega) (by omega) (by omega) (by rfl)
  have hj11 := scan_join (a := 631471) (b := 632571) (c := 632671) (by omega) (by omega) hj10 hs11
  have hs12 := scanChunk (r := 6) (a := 632671) (b := 632730) (acc := 87) (out := 91) (by omega) (by omega) (by omega) (by rfl)
  have hj12 := scan_join (a := 631471) (b := 632671) (c := 632730) (by omega) (by omega) hj11 hs12
  exact hj12

private theorem case_93 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 93 := by
  refine ⟨665210, by omega, A077618_eq_of_scan (p := 663810) (p1 := 663811) (r := 6) (m := 92) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 663811) (b := 663911) (out := 13) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 663911) (b := 664011) (acc := 13) (out := 22) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 663811) (b := 663911) (c := 664011) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 664011) (b := 664111) (acc := 22) (out := 30) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 663811) (b := 664011) (c := 664111) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 664111) (b := 664211) (acc := 30) (out := 32) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 663811) (b := 664111) (c := 664211) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 664211) (b := 664311) (acc := 32) (out := 38) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 663811) (b := 664211) (c := 664311) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 664311) (b := 664411) (acc := 38) (out := 46) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 663811) (b := 664311) (c := 664411) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 664411) (b := 664511) (acc := 46) (out := 50) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 663811) (b := 664411) (c := 664511) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 664511) (b := 664611) (acc := 50) (out := 57) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 663811) (b := 664511) (c := 664611) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 664611) (b := 664711) (acc := 57) (out := 61) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 663811) (b := 664611) (c := 664711) (by omega) (by omega) hj7 hs8
  have hs9 := scanChunk (r := 6) (a := 664711) (b := 664811) (acc := 61) (out := 65) (by omega) (by omega) (by omega) (by rfl)
  have hj9 := scan_join (a := 663811) (b := 664711) (c := 664811) (by omega) (by omega) hj8 hs9
  have hs10 := scanChunk (r := 6) (a := 664811) (b := 664911) (acc := 65) (out := 75) (by omega) (by omega) (by omega) (by rfl)
  have hj10 := scan_join (a := 663811) (b := 664811) (c := 664911) (by omega) (by omega) hj9 hs10
  have hs11 := scanChunk (r := 6) (a := 664911) (b := 665011) (acc := 75) (out := 81) (by omega) (by omega) (by omega) (by rfl)
  have hj11 := scan_join (a := 663811) (b := 664911) (c := 665011) (by omega) (by omega) hj10 hs11
  have hs12 := scanChunk (r := 6) (a := 665011) (b := 665111) (acc := 81) (out := 84) (by omega) (by omega) (by omega) (by rfl)
  have hj12 := scan_join (a := 663811) (b := 665011) (c := 665111) (by omega) (by omega) hj11 hs12
  have hs13 := scanChunk (r := 6) (a := 665111) (b := 665210) (acc := 84) (out := 92) (by omega) (by omega) (by omega) (by rfl)
  have hj13 := scan_join (a := 663811) (b := 665111) (c := 665210) (by omega) (by omega) hj12 hs13
  exact hj13

private theorem case_94 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 94 := by
  refine ⟨277134, by omega, A077618_eq_of_scan (p := 275730) (p1 := 275731) (r := 6) (m := 93) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 275731) (b := 275831) (out := 3) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 275831) (b := 275931) (acc := 3) (out := 10) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 275731) (b := 275831) (c := 275931) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 275931) (b := 276031) (acc := 10) (out := 17) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 275731) (b := 275931) (c := 276031) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 276031) (b := 276131) (acc := 17) (out := 27) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 275731) (b := 276031) (c := 276131) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 276131) (b := 276231) (acc := 27) (out := 37) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 275731) (b := 276131) (c := 276231) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 276231) (b := 276331) (acc := 37) (out := 41) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 275731) (b := 276231) (c := 276331) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 276331) (b := 276431) (acc := 41) (out := 46) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 275731) (b := 276331) (c := 276431) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 276431) (b := 276531) (acc := 46) (out := 55) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 275731) (b := 276431) (c := 276531) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 276531) (b := 276631) (acc := 55) (out := 64) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 275731) (b := 276531) (c := 276631) (by omega) (by omega) hj7 hs8
  have hs9 := scanChunk (r := 6) (a := 276631) (b := 276731) (acc := 64) (out := 68) (by omega) (by omega) (by omega) (by rfl)
  have hj9 := scan_join (a := 275731) (b := 276631) (c := 276731) (by omega) (by omega) hj8 hs9
  have hs10 := scanChunk (r := 6) (a := 276731) (b := 276831) (acc := 68) (out := 72) (by omega) (by omega) (by omega) (by rfl)
  have hj10 := scan_join (a := 275731) (b := 276731) (c := 276831) (by omega) (by omega) hj9 hs10
  have hs11 := scanChunk (r := 6) (a := 276831) (b := 276931) (acc := 72) (out := 79) (by omega) (by omega) (by omega) (by rfl)
  have hj11 := scan_join (a := 275731) (b := 276831) (c := 276931) (by omega) (by omega) hj10 hs11
  have hs12 := scanChunk (r := 6) (a := 276931) (b := 277031) (acc := 79) (out := 85) (by omega) (by omega) (by omega) (by rfl)
  have hj12 := scan_join (a := 275731) (b := 276931) (c := 277031) (by omega) (by omega) hj11 hs12
  have hs13 := scanChunk (r := 6) (a := 277031) (b := 277131) (acc := 85) (out := 93) (by omega) (by omega) (by omega) (by rfl)
  have hj13 := scan_join (a := 275731) (b := 277031) (c := 277131) (by omega) (by omega) hj12 hs13
  have hs14 := scanChunk (r := 6) (a := 277131) (b := 277134) (acc := 93) (out := 93) (by omega) (by omega) (by omega) (by rfl)
  have hj14 := scan_join (a := 275731) (b := 277131) (c := 277134) (by omega) (by omega) hj13 hs14
  exact hj14

private theorem case_95 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 95 := by
  refine ⟨258258, by omega, A077618_eq_of_scan (p := 257070) (p1 := 257071) (r := 6) (m := 94) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 257071) (b := 257171) (out := 9) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 257171) (b := 257271) (acc := 9) (out := 19) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 257071) (b := 257171) (c := 257271) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 257271) (b := 257371) (acc := 19) (out := 30) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 257071) (b := 257271) (c := 257371) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 257371) (b := 257471) (acc := 30) (out := 32) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 257071) (b := 257371) (c := 257471) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 257471) (b := 257571) (acc := 32) (out := 38) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 257071) (b := 257471) (c := 257571) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 257571) (b := 257671) (acc := 38) (out := 45) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 257071) (b := 257571) (c := 257671) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 257671) (b := 257771) (acc := 45) (out := 55) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 257071) (b := 257671) (c := 257771) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 257771) (b := 257871) (acc := 55) (out := 60) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 257071) (b := 257771) (c := 257871) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 257871) (b := 257971) (acc := 60) (out := 69) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 257071) (b := 257871) (c := 257971) (by omega) (by omega) hj7 hs8
  have hs9 := scanChunk (r := 6) (a := 257971) (b := 258071) (acc := 69) (out := 77) (by omega) (by omega) (by omega) (by rfl)
  have hj9 := scan_join (a := 257071) (b := 257971) (c := 258071) (by omega) (by omega) hj8 hs9
  have hs10 := scanChunk (r := 6) (a := 258071) (b := 258171) (acc := 77) (out := 87) (by omega) (by omega) (by omega) (by rfl)
  have hj10 := scan_join (a := 257071) (b := 258071) (c := 258171) (by omega) (by omega) hj9 hs10
  have hs11 := scanChunk (r := 6) (a := 258171) (b := 258258) (acc := 87) (out := 94) (by omega) (by omega) (by omega) (by rfl)
  have hj11 := scan_join (a := 257071) (b := 258171) (c := 258258) (by omega) (by omega) hj10 hs11
  exact hj11

private theorem case_96 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 96 := by
  refine ⟨187530, by omega, A077618_eq_of_scan (p := 186186) (p1 := 186187) (r := 6) (m := 95) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 186187) (b := 186287) (out := 7) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 186287) (b := 186387) (acc := 7) (out := 14) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 186187) (b := 186287) (c := 186387) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 186387) (b := 186487) (acc := 14) (out := 25) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 186187) (b := 186387) (c := 186487) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 186487) (b := 186587) (acc := 25) (out := 31) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 186187) (b := 186487) (c := 186587) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 186587) (b := 186687) (acc := 31) (out := 38) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 186187) (b := 186587) (c := 186687) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 186687) (b := 186787) (acc := 38) (out := 47) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 186187) (b := 186687) (c := 186787) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 186787) (b := 186887) (acc := 47) (out := 55) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 186187) (b := 186787) (c := 186887) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 186887) (b := 186987) (acc := 55) (out := 62) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 186187) (b := 186887) (c := 186987) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 186987) (b := 187087) (acc := 62) (out := 68) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 186187) (b := 186987) (c := 187087) (by omega) (by omega) hj7 hs8
  have hs9 := scanChunk (r := 6) (a := 187087) (b := 187187) (acc := 68) (out := 75) (by omega) (by omega) (by omega) (by rfl)
  have hj9 := scan_join (a := 186187) (b := 187087) (c := 187187) (by omega) (by omega) hj8 hs9
  have hs10 := scanChunk (r := 6) (a := 187187) (b := 187287) (acc := 75) (out := 83) (by omega) (by omega) (by omega) (by rfl)
  have hj10 := scan_join (a := 186187) (b := 187187) (c := 187287) (by omega) (by omega) hj9 hs10
  have hs11 := scanChunk (r := 6) (a := 187287) (b := 187387) (acc := 83) (out := 86) (by omega) (by omega) (by omega) (by rfl)
  have hj11 := scan_join (a := 186187) (b := 187287) (c := 187387) (by omega) (by omega) hj10 hs11
  have hs12 := scanChunk (r := 6) (a := 187387) (b := 187487) (acc := 86) (out := 93) (by omega) (by omega) (by omega) (by rfl)
  have hj12 := scan_join (a := 186187) (b := 187387) (c := 187487) (by omega) (by omega) hj11 hs12
  have hs13 := scanChunk (r := 6) (a := 187487) (b := 187530) (acc := 93) (out := 95) (by omega) (by omega) (by omega) (by rfl)
  have hj13 := scan_join (a := 186187) (b := 187487) (c := 187530) (by omega) (by omega) hj12 hs13
  exact hj13

private theorem case_97 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 97 := by
  refine ⟨154770, by omega, A077618_eq_of_scan (p := 153510) (p1 := 153511) (r := 6) (m := 96) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 153511) (b := 153611) (out := 7) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 153611) (b := 153711) (acc := 7) (out := 19) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 153511) (b := 153611) (c := 153711) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 153711) (b := 153811) (acc := 19) (out := 28) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 153511) (b := 153711) (c := 153811) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 153811) (b := 153911) (acc := 28) (out := 32) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 153511) (b := 153811) (c := 153911) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 153911) (b := 154011) (acc := 32) (out := 34) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 153511) (b := 153911) (c := 154011) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 154011) (b := 154111) (acc := 34) (out := 42) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 153511) (b := 154011) (c := 154111) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 154111) (b := 154211) (acc := 42) (out := 51) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 153511) (b := 154111) (c := 154211) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 154211) (b := 154311) (acc := 51) (out := 58) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 153511) (b := 154211) (c := 154311) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 154311) (b := 154411) (acc := 58) (out := 67) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 153511) (b := 154311) (c := 154411) (by omega) (by omega) hj7 hs8
  have hs9 := scanChunk (r := 6) (a := 154411) (b := 154511) (acc := 67) (out := 73) (by omega) (by omega) (by omega) (by rfl)
  have hj9 := scan_join (a := 153511) (b := 154411) (c := 154511) (by omega) (by omega) hj8 hs9
  have hs10 := scanChunk (r := 6) (a := 154511) (b := 154611) (acc := 73) (out := 81) (by omega) (by omega) (by omega) (by rfl)
  have hj10 := scan_join (a := 153511) (b := 154511) (c := 154611) (by omega) (by omega) hj9 hs10
  have hs11 := scanChunk (r := 6) (a := 154611) (b := 154711) (acc := 81) (out := 91) (by omega) (by omega) (by omega) (by rfl)
  have hj11 := scan_join (a := 153511) (b := 154611) (c := 154711) (by omega) (by omega) hj10 hs11
  have hs12 := scanChunk (r := 6) (a := 154711) (b := 154770) (acc := 91) (out := 96) (by omega) (by omega) (by omega) (by rfl)
  have hj12 := scan_join (a := 153511) (b := 154711) (c := 154770) (by omega) (by omega) hj11 hs12
  exact hj12

private theorem case_98 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 98 := by
  refine ⟨162690, by omega, A077618_eq_of_scan (p := 161070) (p1 := 161071) (r := 6) (m := 97) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 161071) (b := 161171) (out := 2) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 161171) (b := 161271) (acc := 2) (out := 11) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 161071) (b := 161171) (c := 161271) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 161271) (b := 161371) (acc := 11) (out := 21) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 161071) (b := 161271) (c := 161371) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 161371) (b := 161471) (acc := 21) (out := 21) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 161071) (b := 161371) (c := 161471) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 161471) (b := 161571) (acc := 21) (out := 29) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 161071) (b := 161471) (c := 161571) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 161571) (b := 161671) (acc := 29) (out := 33) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 161071) (b := 161571) (c := 161671) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 161671) (b := 161771) (acc := 33) (out := 39) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 161071) (b := 161671) (c := 161771) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 161771) (b := 161871) (acc := 39) (out := 46) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 161071) (b := 161771) (c := 161871) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 161871) (b := 161971) (acc := 46) (out := 56) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 161071) (b := 161871) (c := 161971) (by omega) (by omega) hj7 hs8
  have hs9 := scanChunk (r := 6) (a := 161971) (b := 162071) (acc := 56) (out := 64) (by omega) (by omega) (by omega) (by rfl)
  have hj9 := scan_join (a := 161071) (b := 161971) (c := 162071) (by omega) (by omega) hj8 hs9
  have hs10 := scanChunk (r := 6) (a := 162071) (b := 162171) (acc := 64) (out := 69) (by omega) (by omega) (by omega) (by rfl)
  have hj10 := scan_join (a := 161071) (b := 162071) (c := 162171) (by omega) (by omega) hj9 hs10
  have hs11 := scanChunk (r := 6) (a := 162171) (b := 162271) (acc := 69) (out := 75) (by omega) (by omega) (by omega) (by rfl)
  have hj11 := scan_join (a := 161071) (b := 162171) (c := 162271) (by omega) (by omega) hj10 hs11
  have hs12 := scanChunk (r := 6) (a := 162271) (b := 162371) (acc := 75) (out := 80) (by omega) (by omega) (by omega) (by rfl)
  have hj12 := scan_join (a := 161071) (b := 162271) (c := 162371) (by omega) (by omega) hj11 hs12
  have hs13 := scanChunk (r := 6) (a := 162371) (b := 162471) (acc := 80) (out := 88) (by omega) (by omega) (by omega) (by rfl)
  have hj13 := scan_join (a := 161071) (b := 162371) (c := 162471) (by omega) (by omega) hj12 hs13
  have hs14 := scanChunk (r := 6) (a := 162471) (b := 162571) (acc := 88) (out := 92) (by omega) (by omega) (by omega) (by rfl)
  have hj14 := scan_join (a := 161071) (b := 162471) (c := 162571) (by omega) (by omega) hj13 hs14
  have hs15 := scanChunk (r := 6) (a := 162571) (b := 162671) (acc := 92) (out := 95) (by omega) (by omega) (by omega) (by rfl)
  have hj15 := scan_join (a := 161071) (b := 162571) (c := 162671) (by omega) (by omega) hj14 hs15
  have hs16 := scanChunk (r := 6) (a := 162671) (b := 162690) (acc := 95) (out := 97) (by omega) (by omega) (by omega) (by rfl)
  have hj16 := scan_join (a := 161071) (b := 162671) (c := 162690) (by omega) (by omega) hj15 hs16
  exact hj16

private theorem case_99 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 99 := by
  refine ⟨305970, by omega, A077618_eq_of_scan (p := 304590) (p1 := 304591) (r := 6) (m := 98) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 304591) (b := 304691) (out := 9) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 304691) (b := 304791) (acc := 9) (out := 16) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 304591) (b := 304691) (c := 304791) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 304791) (b := 304891) (acc := 16) (out := 25) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 304591) (b := 304791) (c := 304891) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 304891) (b := 304991) (acc := 25) (out := 29) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 304591) (b := 304891) (c := 304991) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 304991) (b := 305091) (acc := 29) (out := 38) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 304591) (b := 304991) (c := 305091) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 305091) (b := 305191) (acc := 38) (out := 41) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 304591) (b := 305091) (c := 305191) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 305191) (b := 305291) (acc := 41) (out := 47) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 304591) (b := 305191) (c := 305291) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 305291) (b := 305391) (acc := 47) (out := 55) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 304591) (b := 305291) (c := 305391) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 305391) (b := 305491) (acc := 55) (out := 60) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 304591) (b := 305391) (c := 305491) (by omega) (by omega) hj7 hs8
  have hs9 := scanChunk (r := 6) (a := 305491) (b := 305591) (acc := 60) (out := 66) (by omega) (by omega) (by omega) (by rfl)
  have hj9 := scan_join (a := 304591) (b := 305491) (c := 305591) (by omega) (by omega) hj8 hs9
  have hs10 := scanChunk (r := 6) (a := 305591) (b := 305691) (acc := 66) (out := 77) (by omega) (by omega) (by omega) (by rfl)
  have hj10 := scan_join (a := 304591) (b := 305591) (c := 305691) (by omega) (by omega) hj9 hs10
  have hs11 := scanChunk (r := 6) (a := 305691) (b := 305791) (acc := 77) (out := 83) (by omega) (by omega) (by omega) (by rfl)
  have hj11 := scan_join (a := 304591) (b := 305691) (c := 305791) (by omega) (by omega) hj10 hs11
  have hs12 := scanChunk (r := 6) (a := 305791) (b := 305891) (acc := 83) (out := 91) (by omega) (by omega) (by omega) (by rfl)
  have hj12 := scan_join (a := 304591) (b := 305791) (c := 305891) (by omega) (by omega) hj11 hs12
  have hs13 := scanChunk (r := 6) (a := 305891) (b := 305970) (acc := 91) (out := 98) (by omega) (by omega) (by omega) (by rfl)
  have hj13 := scan_join (a := 304591) (b := 305891) (c := 305970) (by omega) (by omega) hj12 hs13
  exact hj13

private theorem case_100 : ∃ k : ℕ, 1 ≤ k ∧ A077618 k = 100 := by
  refine ⟨418110, by omega, A077618_eq_of_scan (p := 416670) (p1 := 416671) (r := 6) (m := 99) (by omega) (by omega) (by omega) rfl rfl (by rfl) (Or.inr (by rfl)) ?_⟩
  have hj0 := scanFirst (r := 6) (a := 416671) (b := 416771) (out := 7) (by omega) (by omega) (by omega) (by rfl)
  have hs1 := scanChunk (r := 6) (a := 416771) (b := 416871) (acc := 7) (out := 13) (by omega) (by omega) (by omega) (by rfl)
  have hj1 := scan_join (a := 416671) (b := 416771) (c := 416871) (by omega) (by omega) hj0 hs1
  have hs2 := scanChunk (r := 6) (a := 416871) (b := 416971) (acc := 13) (out := 28) (by omega) (by omega) (by omega) (by rfl)
  have hj2 := scan_join (a := 416671) (b := 416871) (c := 416971) (by omega) (by omega) hj1 hs2
  have hs3 := scanChunk (r := 6) (a := 416971) (b := 417071) (acc := 28) (out := 34) (by omega) (by omega) (by omega) (by rfl)
  have hj3 := scan_join (a := 416671) (b := 416971) (c := 417071) (by omega) (by omega) hj2 hs3
  have hs4 := scanChunk (r := 6) (a := 417071) (b := 417171) (acc := 34) (out := 39) (by omega) (by omega) (by omega) (by rfl)
  have hj4 := scan_join (a := 416671) (b := 417071) (c := 417171) (by omega) (by omega) hj3 hs4
  have hs5 := scanChunk (r := 6) (a := 417171) (b := 417271) (acc := 39) (out := 46) (by omega) (by omega) (by omega) (by rfl)
  have hj5 := scan_join (a := 416671) (b := 417171) (c := 417271) (by omega) (by omega) hj4 hs5
  have hs6 := scanChunk (r := 6) (a := 417271) (b := 417371) (acc := 46) (out := 54) (by omega) (by omega) (by omega) (by rfl)
  have hj6 := scan_join (a := 416671) (b := 417271) (c := 417371) (by omega) (by omega) hj5 hs6
  have hs7 := scanChunk (r := 6) (a := 417371) (b := 417471) (acc := 54) (out := 59) (by omega) (by omega) (by omega) (by rfl)
  have hj7 := scan_join (a := 416671) (b := 417371) (c := 417471) (by omega) (by omega) hj6 hs7
  have hs8 := scanChunk (r := 6) (a := 417471) (b := 417571) (acc := 59) (out := 67) (by omega) (by omega) (by omega) (by rfl)
  have hj8 := scan_join (a := 416671) (b := 417471) (c := 417571) (by omega) (by omega) hj7 hs8
  have hs9 := scanChunk (r := 6) (a := 417571) (b := 417671) (acc := 67) (out := 73) (by omega) (by omega) (by omega) (by rfl)
  have hj9 := scan_join (a := 416671) (b := 417571) (c := 417671) (by omega) (by omega) hj8 hs9
  have hs10 := scanChunk (r := 6) (a := 417671) (b := 417771) (acc := 73) (out := 78) (by omega) (by omega) (by omega) (by rfl)
  have hj10 := scan_join (a := 416671) (b := 417671) (c := 417771) (by omega) (by omega) hj9 hs10
  have hs11 := scanChunk (r := 6) (a := 417771) (b := 417871) (acc := 78) (out := 82) (by omega) (by omega) (by omega) (by rfl)
  have hj11 := scan_join (a := 416671) (b := 417771) (c := 417871) (by omega) (by omega) hj10 hs11
  have hs12 := scanChunk (r := 6) (a := 417871) (b := 417971) (acc := 82) (out := 90) (by omega) (by omega) (by omega) (by rfl)
  have hj12 := scan_join (a := 416671) (b := 417871) (c := 417971) (by omega) (by omega) hj11 hs12
  have hs13 := scanChunk (r := 6) (a := 417971) (b := 418071) (acc := 90) (out := 95) (by omega) (by omega) (by omega) (by rfl)
  have hj13 := scan_join (a := 416671) (b := 417971) (c := 418071) (by omega) (by omega) hj12 hs13
  have hs14 := scanChunk (r := 6) (a := 418071) (b := 418110) (acc := 95) (out := 99) (by omega) (by omega) (by omega) (by rfl)
  have hj14 := scan_join (a := 416671) (b := 418071) (c := 418110) (by omega) (by omega) hj13 hs14
  exact hj14

theorem OMA.solution : OMA.R_oeis_a291056_R1.H1 := by
  intro n hle h1
  interval_cases n
  · exact case_1
  · exact case_2
  · exact case_3
  · exact case_4
  · exact case_5
  · exact case_6
  · exact case_7
  · exact case_8
  · exact case_9
  · exact case_10
  · exact case_11
  · exact case_12
  · exact case_13
  · exact case_14
  · exact case_15
  · exact case_16
  · exact case_17
  · exact case_18
  · exact case_19
  · exact case_20
  · exact case_21
  · exact case_22
  · exact case_23
  · exact case_24
  · exact case_25
  · exact case_26
  · exact case_27
  · exact case_28
  · exact case_29
  · exact case_30
  · exact case_31
  · exact case_32
  · exact case_33
  · exact case_34
  · exact case_35
  · exact case_36
  · exact case_37
  · exact case_38
  · exact case_39
  · exact case_40
  · exact case_41
  · exact case_42
  · exact case_43
  · exact case_44
  · exact case_45
  · exact case_46
  · exact case_47
  · exact case_48
  · exact case_49
  · exact case_50
  · exact case_51
  · exact case_52
  · exact case_53
  · exact case_54
  · exact case_55
  · exact case_56
  · exact case_57
  · exact case_58
  · exact case_59
  · exact case_60
  · exact case_61
  · exact case_62
  · exact case_63
  · exact case_64
  · exact case_65
  · exact case_66
  · exact case_67
  · exact case_68
  · exact case_69
  · exact case_70
  · exact case_71
  · exact case_72
  · exact case_73
  · exact case_74
  · exact case_75
  · exact case_76
  · exact case_77
  · exact case_78
  · exact case_79
  · exact case_80
  · exact case_81
  · exact case_82
  · exact case_83
  · exact case_84
  · exact case_85
  · exact case_86
  · exact case_87
  · exact case_88
  · exact case_89
  · exact case_90
  · exact case_91
  · exact case_92
  · exact case_93
  · exact case_94
  · exact case_95
  · exact case_96
  · exact case_97
  · exact case_98
  · exact case_99
  · exact case_100
