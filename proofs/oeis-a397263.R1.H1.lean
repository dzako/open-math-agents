-- Credit: @Qwer2077

import OMAReductions.R_oeis_a397263_R1

/-!
# Proof of oeis-a397263.R1.H1

Proves `min (nextprime (n * n) - n * n) ((n + 1) * (n + 1) - prevprime ((n + 1) * (n + 1))) ≤ n`
for every `1 ≤ n ≤ 10000` (equivalently, Legendre's conjecture up to `10001^2 = 100,020,001`).

For `1 ≤ n ≤ 9`, explicit small primes are checked directly. For each of the 9,991 intervals
`10 ≤ n ≤ 10000`, we exhibit a 1-prime Pocklington certificate `(p, a)` with `p` prime,
`n < p ≤ 10529 < 12288`, `a ∈ {2, 3}`, and deterministic even `k` such that
`q = k * p + 1 ∈ (n^2, (n+1)^2)` is prime (`p^2 > q`). Each certificate packs into just
11 bits (`10` bits for `p - n` + `1` bit for `a ∈ {2, 3}`), totaling only 27.5 KB of hex
across 20 independent 500-interval chunks, with all `p < 12288` certified once by
a 12288-bit (1.5 KB) GMP-native SWAR Sieve of Eratosthenes.
-/

namespace OMAProofA397263

open Finset OMA.S_oeis_a397263

private def M : ℕ := 12288
private def capM : ℕ := (1 <<< M) - 1

private theorem testBit_capM {x : ℕ} : capM.testBit x = decide (x < M) := by
  unfold capM
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

private def doubleMask (cap : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, m => m
  | k + 1, sh, m =>
    if M ≤ sh then m
    else doubleMask cap k (sh + sh) ((m ||| (m <<< sh)) &&& cap)

private theorem doubleMask_spec {step : ℕ} (hs : 0 < step) :
    ∀ (k e m : ℕ),
      (∀ t < M, m.testBit t = true ↔ step ∣ t ∧ t < step * 2 ^ e) →
      ∀ t < M, (doubleMask capM k (step * 2 ^ e) m).testBit t = true ↔
        step ∣ t ∧ t < step * 2 ^ (e + k)
  | 0, e, m, hm, t, ht => by simpa [doubleMask] using hm t ht
  | k + 1, e, m, hm, t, ht => by
    simp only [doubleMask]
    split_ifs with hge
    · constructor
      · intro h
        obtain ⟨hd, hlt⟩ := (hm t ht).mp h
        exact ⟨hd, lt_of_lt_of_le hlt
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))⟩
      · intro ⟨hd, _⟩
        exact (hm t ht).mpr ⟨hd, lt_of_lt_of_le ht hge⟩
    · have h2 : step * 2 ^ e + step * 2 ^ e = step * 2 ^ (e + 1) := by rw [pow_succ]; ring
      rw [h2]
      have hm' : ∀ u < M, ((m ||| (m <<< (step * 2 ^ e))) &&& capM).testBit u = true ↔
          step ∣ u ∧ u < step * 2 ^ (e + 1) := by
        intro u hu
        simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_capM,
          decide_eq_true hu, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro (h | ⟨hle, h⟩)
          · obtain ⟨hd, hlt⟩ := (hm u hu).mp h; exact ⟨hd, by rw [← h2]; omega⟩
          · obtain ⟨hd, hlt⟩ := (hm (u - step * 2 ^ e) (by omega)).mp h
            refine ⟨?_, by rw [← h2]; omega⟩
            rw [← Nat.sub_add_cancel hle]; exact dvd_add hd (dvd_mul_right step _)
        · intro ⟨hd, hlt⟩
          by_cases hu1 : u < step * 2 ^ e
          · left; exact (hm u hu).mpr ⟨hd, hu1⟩
          · right
            refine ⟨by omega, (hm (u - step * 2 ^ e) (by omega)).mpr ⟨?_, by rw [← h2] at hlt; omega⟩⟩
            exact (Nat.dvd_sub_iff_left (by omega) (dvd_mul_right step _)).mpr hd
      have := doubleMask_spec hs k (e + 1) _ hm' t ht
      rwa [show e + 1 + k = e + (k + 1) by omega] at this

private def sieveLoop : List ℕ → ℕ → ℕ
  | [], acc => acc
  | p :: ps, acc =>
    let mm := (doubleMask capM 14 p 1 <<< (p * p)) &&& capM
    sieveLoop ps (acc ||| mm)

private theorem sieveLoop_spec :
    ∀ (ps : List ℕ) (acc : ℕ), (∀ p ∈ ps, 0 < p) →
      ∀ x < M, (sieveLoop ps acc).testBit x = true ↔
        acc.testBit x = true ∨ ∃ p ∈ ps, p * p ≤ x ∧ p ∣ x
  | [], acc, _, x, _ => by simp [sieveLoop]
  | p :: ps, acc, hpos, x, hx => by
    have hp : 0 < p := hpos p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, 0 < q := fun q hq => hpos q (List.mem_cons_of_mem _ hq)
    simp only [sieveLoop]
    rw [sieveLoop_spec ps _ hps x hx]
    have hbase : ∀ t < M, (1 : ℕ).testBit t = true ↔ p ∣ t ∧ t < p * 2 ^ 0 := by
      intro t _; simp only [pow_zero, mul_one]
      cases t with
      | zero => simp [hp]
      | succ m =>
        simp only [Nat.testBit_succ, Nat.div_eq_of_lt (by omega : 1 < 2), Nat.zero_testBit,
          Bool.false_eq_true, false_iff, not_and, not_lt]
        intro hd; exact Nat.le_of_dvd (Nat.succ_pos m) hd
    have hdm := doubleMask_spec hp 14 0 1 hbase
    simp only [pow_zero, mul_one, zero_add] at hdm
    have hmm : (((doubleMask capM 14 p 1) <<< (p * p)) &&& capM).testBit x = true ↔
        p * p ≤ x ∧ p ∣ x := by
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, testBit_capM, decide_eq_true hx,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro ⟨hle, h⟩
        obtain ⟨hd, _⟩ := (hdm (x - p * p) (by omega)).mp h
        exact ⟨hle, by rw [← Nat.sub_add_cancel hle]; exact dvd_add hd (dvd_mul_left p p)⟩
      · intro ⟨hle, hd⟩
        refine ⟨hle, (hdm (x - p * p) (by omega)).mpr ⟨?_, ?_⟩⟩
        · exact (Nat.dvd_sub_iff_left hle (dvd_mul_left p p)).mpr hd
        · have : M ≤ 2 ^ 14 := by decide
          have : 2 ^ 14 ≤ p * 2 ^ 14 := Nat.le_mul_of_pos_left _ hp
          omega
    simp only [Nat.testBit_or, Bool.or_eq_true, hmm, List.mem_cons, exists_eq_or_imp, or_assoc]

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109]

private def primesLt31 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]

private theorem smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by
  have hmem : ∀ q < 31, q.Prime → q ∈ primesLt31 := by decide +kernel
  have hchk : smallPrimes.all (fun p => 2 ≤ p && p < 961 &&
      primesLt31.all (fun q => if q * q ≤ p then p % q != 0 else true)) = true := by
    decide +kernel
  intro p hp
  have h1 := List.all_eq_true.mp hchk p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  by_contra hnp
  set q := p.minFac
  have hqp := Nat.minFac_prime (by omega : p ≠ 1)
  have hqsq : q * q ≤ p := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have h2 := List.all_eq_true.mp h1.2 q (hmem q (by nlinarith) hqp)
  rw [if_pos hqsq] at h2
  simp only [bne_iff_ne, ne_eq] at h2
  exact h2 (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

private theorem prime_le_sqrt_mem : ∀ p < 113, p.Prime → p ∈ smallPrimes := by
  have hpr : ∀ q ∈ primesLt31, q.Prime := by decide
  have hchk : (List.range 113).all (fun p =>
      if 2 ≤ p && primesLt31.all (fun q => if q * q ≤ p then p % q != 0 else true)
      then smallPrimes.elem p else true) = true := by
    decide +kernel
  intro p hp hpp
  have h1 := List.all_eq_true.mp hchk p (List.mem_range.mpr hp)
  have hcond : (2 ≤ p && primesLt31.all (fun q => if q * q ≤ p then p % q != 0 else true)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨hpp.two_le, fun q hq => ?_⟩
    split_ifs with hsq
    · simp only [bne_iff_ne, ne_eq]
      intro hm
      have heq := (Nat.prime_dvd_prime_iff_eq (hpr q hq) hpp).mp (Nat.dvd_of_mod_eq_zero hm)
      subst heq; have hq2 := hpp.two_le; have h2 := Nat.mul_le_mul_left q hq2; omega
    · rfl
  rw [if_pos hcond] at h1
  exact List.mem_of_elem_eq_true h1

private def primeMask : ℕ := capM ^^^ sieveLoop smallPrimes 3

private theorem primeMask_spec {x : ℕ} (hx : x < M) :
    primeMask.testBit x = true ↔ x.Prime := by
  unfold primeMask
  rw [Nat.testBit_xor, testBit_capM, decide_eq_true hx, Bool.true_xor, Bool.not_eq_true']
  have hpos : ∀ p ∈ smallPrimes, 0 < p := fun p hp => (smallPrimes_prime p hp).pos
  have hsl := sieveLoop_spec smallPrimes 3 hpos x hx
  constructor
  · intro hf
    have hnot : ¬ ((3 : ℕ).testBit x = true ∨ ∃ p ∈ smallPrimes, p * p ≤ x ∧ p ∣ x) := by
      rw [← hsl, hf]; decide
    push Not at hnot
    have hx2 : 2 ≤ x := by
      rcases x with _ | _ | k
      · exact absurd (by decide : (3 : ℕ).testBit 0 = true) hnot.1
      · exact absurd (by decide : (3 : ℕ).testBit 1 = true) hnot.1
      · omega
    by_contra hnp
    set q := x.minFac
    have hqp := Nat.minFac_prime (by omega : x ≠ 1)
    have hqsq : q * q ≤ x := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hq113 : q < 113 := by have : M = 12288 := rfl; nlinarith
    exact hnot.2 q (prime_le_sqrt_mem q hq113 hqp) hqsq (Nat.minFac_dvd x)
  · intro hxp
    cases h : (sieveLoop smallPrimes 3).testBit x with
    | false => rfl
    | true =>
      exfalso
      rcases hsl.mp h with h3 | ⟨p, hp, hpsq, hpd⟩
      · have hx2 := hxp.two_le
        have : (3 : ℕ).testBit x = false := by
          rcases x with _ | _ | k
          · omega
          · omega
          · simp [Nat.testBit_succ]
        rw [this] at h3; cases h3
      · have heq := (Nat.prime_dvd_prime_iff_eq (smallPrimes_prime p hp) hxp).mp hpd
        subst heq; have := hxp.two_le; nlinarith

-- 1024-bit SWAR parallel popcount (10 GMP ops per 1024-bit word)
private def repeatMask (pat width : ℕ) : ℕ → ℕ
  | 0 => pat
  | k + 1 => let x := repeatMask pat width k; x ||| (x <<< (width <<< k))

private def swarMask (j : ℕ) : ℕ :=
  repeatMask ((1 <<< (1 <<< j)) - 1) (1 <<< (j + 1)) (9 - j)

private def popStep (j w : ℕ) : ℕ :=
  let m := swarMask j
  (w &&& m) + ((w >>> (1 <<< j)) &&& m)

private def pop1024 (w : ℕ) : ℕ :=
  popStep 9 (popStep 8 (popStep 7 (popStep 6 (popStep 5
    (popStep 4 (popStep 3 (popStep 2 (popStep 1 (popStep 0 w)))))))))

private theorem testBit_repeatMask (pat width : ℕ) (hpat : pat < 2 ^ width) :
    ∀ (k x : ℕ), x < width * 2 ^ k →
      (repeatMask pat width k).testBit x = pat.testBit (x % width)
  | 0, x, hx => by simp only [pow_zero, mul_one] at hx; simp [repeatMask, Nat.mod_eq_of_lt hx]
  | k + 1, x, hx => by
    dsimp only [repeatMask]
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.shiftLeft_eq]
    by_cases hlt : x < width * 2 ^ k
    · have hnot : ¬ (width * 2 ^ k ≤ x) := by omega
      rw [decide_eq_false hnot, Bool.false_and, Bool.or_false]
      exact testBit_repeatMask pat width hpat k x hlt
    · have hge : width * 2 ^ k ≤ x := by omega
      have hzero : (repeatMask pat width k).testBit x = false := by
        apply Nat.testBit_eq_false_of_lt
        have hbd : ∀ r : ℕ, repeatMask pat width r < 2 ^ (width * 2 ^ r) := by
          intro r; induction r with
          | zero => simpa [repeatMask] using hpat
          | succ r' ih =>
            simp only [repeatMask]
            apply Nat.or_lt_two_pow
            · exact lt_of_lt_of_le ih
                (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left width (Nat.pow_le_pow_right (by omega) (Nat.le_succ r'))))
            · rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
              have hmul : 2 ^ (width * 2 ^ r') * 2 ^ (width * 2 ^ r') =
                  2 ^ (width * 2 ^ (r' + 1)) := by rw [← pow_add, pow_succ]; congr 1; ring
              rw [← hmul]; exact Nat.mul_lt_mul_of_pos_right ih (pow_pos (by omega) _)
        exact lt_of_lt_of_le (hbd k) (Nat.pow_le_pow_right (by omega) hge)
      have hmod : (x - width * 2 ^ k) % width = x % width := by
        have : x = (x - width * 2 ^ k) + width * 2 ^ k := (Nat.sub_add_cancel hge).symm
        conv_rhs => rw [this, Nat.add_mul_mod_self_left]
      rw [hzero, Bool.false_or, decide_eq_true hge, Bool.true_and,
        testBit_repeatMask pat width hpat k (x - width * 2 ^ k) (by rw [pow_succ, mul_comm (2 ^ k) 2, ← mul_assoc, mul_comm width 2, mul_assoc, two_mul] at hx; omega),
        hmod]

private theorem testBit_swarMask {j x : ℕ} (hj : j ≤ 9) (hx : x < 1024) :
    (swarMask j).testBit x = decide (x % (2 ^ (j + 1)) < 2 ^ j) := by
  unfold swarMask
  have h1 : (1 <<< j) = 2 ^ j := by rw [Nat.shiftLeft_eq, one_mul]
  have h2 : (1 <<< (j + 1)) = 2 ^ (j + 1) := by rw [Nat.shiftLeft_eq, one_mul]
  have h3 : (1 <<< (2 ^ j)) = 2 ^ (2 ^ j) := by rw [Nat.shiftLeft_eq, one_mul]
  rw [h1, h2, h3]
  have hpat : 2 ^ (2 ^ j) - 1 < 2 ^ (2 ^ (j + 1)) := by
    have : 2 ^ j < 2 ^ (j + 1) := by rw [pow_succ]; linarith [Nat.one_le_two_pow (n := j)]
    have hlt := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (le_of_lt this)
    have hp : 1 ≤ 2 ^ (2 ^ j) := Nat.one_le_two_pow
    omega
  have hmul : 2 ^ (j + 1) * 2 ^ (9 - j) = 1024 := by
    rw [← pow_add, show j + 1 + (9 - j) = 10 by omega]; norm_num
  rw [testBit_repeatMask _ _ hpat (9 - j) x (by rw [hmul]; exact hx),
    Nat.testBit_two_pow_sub_one]

private def LaneSum (s n : ℕ) (f : ℕ → ℕ) (w : ℕ) : Prop :=
  w = ∑ i ∈ range n, f i * 2 ^ (s * i) ∧ ∀ i < n, f i ≤ s

private theorem sum_lanes_lt {s : ℕ} (hs : 1 ≤ s) (f : ℕ → ℕ) :
    ∀ n : ℕ, (∀ i < n, f i < 2 ^ s) → ∑ i ∈ range n, f i * 2 ^ (s * i) < 2 ^ (s * n)
  | 0, _ => by simp
  | n + 1, hf => by
    rw [sum_range_succ]
    have ih := sum_lanes_lt hs f n (fun i hi => hf i (by omega))
    have hfn : f n + 1 ≤ 2 ^ s := hf n (by omega)
    have hmul := Nat.mul_le_mul_right (2 ^ (s * n)) hfn
    have hpow : 2 ^ s * 2 ^ (s * n) = 2 ^ (s * (n + 1)) := by rw [← pow_add]; congr 1; ring
    nlinarith

private theorem testBit_laneSum {s n : ℕ} (hs : 1 ≤ s) {f : ℕ → ℕ} {w : ℕ}
    (hf : ∀ i < n, f i < 2 ^ s) (hw : w = ∑ i ∈ range n, f i * 2 ^ (s * i))
    {x : ℕ} (hx : x < s * n) :
    w.testBit x = (f (x / s)).testBit (x % s) := by
  set q := x / s
  set r := x % s
  have hqn : q < n := Nat.div_lt_of_lt_mul hx
  have hrs : r < s := Nat.mod_lt x (by omega)
  have hxr : x = s * q + r := (Nat.div_add_mod x s).symm
  have hsplit : w = (∑ i ∈ range q, f i * 2 ^ (s * i)) +
      (f q + (∑ j ∈ range (n - (q + 1)), f (q + 1 + j) * 2 ^ (s * j)) * 2 ^ s) * 2 ^ (s * q) := by
    rw [hw]
    have hn : n = q + 1 + (n - (q + 1)) := by omega
    conv_lhs => rw [hn, sum_range_add, sum_range_succ]
    rw [add_assoc]; congr 1; rw [add_mul, mul_assoc, ← pow_add, sum_mul]
    congr 1; refine sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← pow_add]; congr 1; ring
  have hlo := sum_lanes_lt hs f q (fun i hi => hf i (by omega))
  have hdiv : w / 2 ^ (s * q) =
      f q + (∑ j ∈ range (n - (q + 1)), f (q + 1 + j) * 2 ^ (s * j)) * 2 ^ s := by
    rw [hsplit, Nat.add_mul_div_right _ _ (pow_pos (by omega) _), Nat.div_eq_of_lt hlo, zero_add]
  have htb : w.testBit (s * q + r) = (w / 2 ^ (s * q)).testBit r := by
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      pow_add, Nat.div_div_eq_div_mul]
  rw [hxr, htb, hdiv]
  have hmod2 : (f q + (∑ j ∈ range (n - (q + 1)), f (q + 1 + j) * 2 ^ (s * j)) * 2 ^ s) / 2 ^ r % 2 =
      f q / 2 ^ r % 2 := by
    have hsr : 2 ^ s = 2 ^ (s - r) * 2 ^ r := by rw [← pow_add, Nat.sub_add_cancel (le_of_lt hrs)]
    rw [hsr, ← mul_assoc, Nat.add_mul_div_right _ _ (pow_pos (by omega) _)]
    have h2dvd : 2 ∣ 2 ^ (s - r) := dvd_pow_self 2 (by omega)
    obtain ⟨t, ht⟩ := h2dvd
    rw [ht, ← mul_assoc, show _ * 2 * t = (_ * t) * 2 by ring, Nat.add_mul_mod_self_right]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hmod2]

private theorem popStep_spec {j : ℕ} (hj : j ≤ 9) {f : ℕ → ℕ} {w : ℕ}
    (hL : LaneSum (2 ^ j) (2 ^ (10 - j)) f w) :
    LaneSum (2 ^ (j + 1)) (2 ^ (10 - (j + 1))) (fun i => f (2 * i) + f (2 * i + 1)) (popStep j w) := by
  set s := 2 ^ j
  set m := 2 ^ (10 - (j + 1))
  have hs1 : 1 ≤ s := Nat.one_le_two_pow
  have h2s : 2 * s = 2 ^ (j + 1) := by dsimp only [s]; rw [pow_succ']
  have h2m : 2 * m = 2 ^ (10 - j) := by
    dsimp only [m]; rw [← pow_succ', show 10 - (j + 1) + 1 = 10 - j by omega]
  have hsm : s * (2 * m) = 1024 := by
    rw [h2m]; dsimp only [s]; rw [← pow_add, show j + (10 - j) = 10 by omega]; norm_num
  have h2sm : 2 ^ (j + 1) * m = 1024 := by rw [← h2s]; linarith
  have hflt : ∀ i < 2 * m, f i < 2 ^ s := fun i hi =>
    lt_of_le_of_lt (hL.2 i (by rwa [← h2m])) Nat.lt_two_pow_self
  have hflt2 : ∀ i < m, f (2 * i) + f (2 * i + 1) ≤ 2 ^ (j + 1) := fun i hi => by
    have a := hL.2 (2 * i) (by rw [← h2m]; omega)
    have b := hL.2 (2 * i + 1) (by rw [← h2m]; omega)
    rw [← h2s]; omega
  have hwlt : w < 2 ^ 1024 := by
    rw [hL.1, ← h2m, ← hsm]; exact sum_lanes_lt hs1 f (2 * m) hflt
  let ev := ∑ i ∈ range m, f (2 * i) * 2 ^ (2 ^ (j + 1) * i)
  let od := ∑ i ∈ range m, f (2 * i + 1) * 2 ^ (2 ^ (j + 1) * i)
  have hev_f : ∀ i < m, f (2 * i) < 2 ^ (2 ^ (j + 1)) := fun i hi =>
    lt_of_lt_of_le (hflt (2 * i) (by omega)) (Nat.pow_le_pow_right (by omega) (by rw [← h2s]; omega))
  have hod_f : ∀ i < m, f (2 * i + 1) < 2 ^ (2 ^ (j + 1)) := fun i hi =>
    lt_of_lt_of_le (hflt (2 * i + 1) (by omega)) (Nat.pow_le_pow_right (by omega) (by rw [← h2s]; omega))
  have hev_lt : ev < 2 ^ 1024 := by rw [← h2sm]; exact sum_lanes_lt (by omega) _ m hev_f
  have hod_lt : od < 2 ^ 1024 := by rw [← h2sm]; exact sum_lanes_lt (by omega) _ m hod_f
  have hev_eq : w &&& swarMask j = ev := by
    apply Nat.eq_of_testBit_eq; intro x
    by_cases hx : x < 1024
    · rw [Nat.testBit_and, testBit_swarMask hj hx,
        testBit_laneSum hs1 hflt (by rw [h2m]; exact hL.1) (by rw [hsm]; exact hx),
        testBit_laneSum (s := 2 ^ (j + 1)) (n := m) (by omega) hev_f rfl (by rw [h2sm]; exact hx)]
      by_cases hr : x % 2 ^ (j + 1) < s
      · rw [decide_eq_true hr, Bool.and_true]
        have hdm := Nat.div_add_mod x (2 * s); rw [← h2s] at hr ⊢
        have h1 : x = s * (2 * (x / (2 * s))) + x % (2 * s) := by linarith
        have hq : x / s = 2 * (x / (2 * s)) := by
          conv_lhs => rw [h1, Nat.mul_add_div hs1, Nat.div_eq_of_lt hr, add_zero]
        have hrm : x % s = x % (2 * s) := by
          conv_lhs => rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
        rw [hq, hrm]
      · rw [decide_eq_false hr, Bool.and_false]; symm
        apply Nat.testBit_eq_false_of_lt
        have hqm : x / 2 ^ (j + 1) < m :=
          Nat.div_lt_of_lt_mul (by rw [h2sm]; exact hx)
        exact lt_of_lt_of_le (hflt (2 * (x / 2 ^ (j + 1))) (by omega))
          (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.testBit_and,
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hwlt (Nat.pow_le_pow_right (by omega) (by omega))),
        Bool.false_and]; symm
      exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hev_lt (Nat.pow_le_pow_right (by omega) (by omega)))
  have hod_eq : (w >>> (1 <<< j)) &&& swarMask j = od := by
    apply Nat.eq_of_testBit_eq; intro x
    rw [show 1 <<< j = s by rw [Nat.shiftLeft_eq, one_mul]]
    by_cases hx : x < 1024
    · rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_swarMask hj hx,
        testBit_laneSum (s := 2 ^ (j + 1)) (n := m) (by omega) hod_f rfl (by rw [h2sm]; exact hx)]
      by_cases hr : x % 2 ^ (j + 1) < s
      · rw [decide_eq_true hr, Bool.and_true]
        have hqm : x / 2 ^ (j + 1) < m :=
          Nat.div_lt_of_lt_mul (by rw [h2sm]; exact hx)
        have hxs : s + x < 1024 := by
          have := Nat.div_add_mod x (2 ^ (j + 1)); nlinarith
        rw [testBit_laneSum hs1 hflt (by rw [h2m]; exact hL.1) (by rw [hsm]; exact hxs)]
        have hdm := Nat.div_add_mod x (2 * s); rw [← h2s] at hr ⊢
        have h1 : x = s * (2 * (x / (2 * s))) + x % (2 * s) := by linarith
        have hq : (s + x) / s = 2 * (x / (2 * s)) + 1 := by
          rw [Nat.add_div_left x hs1]
          conv_lhs => rw [h1, Nat.mul_add_div hs1, Nat.div_eq_of_lt hr, add_zero]
        have hrm : (s + x) % s = x % (2 * s) := by
          rw [Nat.add_mod_left]
          conv_lhs => rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
        rw [hq, hrm]
      · rw [decide_eq_false hr, Bool.and_false]; symm
        apply Nat.testBit_eq_false_of_lt
        have hqm : x / 2 ^ (j + 1) < m :=
          Nat.div_lt_of_lt_mul (by rw [h2sm]; exact hx)
        exact lt_of_lt_of_le (hflt (2 * (x / 2 ^ (j + 1)) + 1) (by omega))
          (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.testBit_and, Nat.testBit_shiftRight,
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hwlt (Nat.pow_le_pow_right (by omega) (by omega))),
        Bool.false_and]; symm
      exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hod_lt (Nat.pow_le_pow_right (by omega) (by omega)))
  refine ⟨?_, hflt2⟩
  unfold popStep; dsimp only; rw [hev_eq, hod_eq]; dsimp only [ev, od]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => by ring

private theorem sum_pair_fold (f : ℕ → ℕ) (m : ℕ) :
    ∑ i ∈ range m, (f (2 * i) + f (2 * i + 1)) = ∑ i ∈ range (2 * m), f i := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
      sum_range_succ, sum_range_succ, add_assoc]

private theorem pop1024_spec {w : ℕ} (hw : w < 2 ^ 1024) :
    pop1024 w = ∑ i ∈ range 1024, if w.testBit i then 1 else 0 := by
  let f0 : ℕ → ℕ := fun i => if w.testBit i then 1 else 0
  have h0 : LaneSum (2 ^ 0) (2 ^ 10) f0 w := by
    refine ⟨?_, fun i _ => by dsimp only [f0]; split_ifs <;> omega⟩
    apply Nat.eq_of_testBit_eq; intro x
    by_cases hx : x < 1024
    · change w.testBit x = (∑ i ∈ range 1024, f0 i * 2 ^ (1 * i)).testBit x
      rw [testBit_laneSum (s := 1) (n := 1024) le_rfl
        (fun i _ => by change (if w.testBit i then 1 else 0) < 2; split_ifs <;> omega) rfl (by omega)]
      simp only [Nat.div_one, Nat.mod_one, f0]; cases w.testBit x <;> decide
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) (by omega)))]
      symm; apply Nat.testBit_eq_false_of_lt
      have := sum_lanes_lt (s := 1) le_rfl f0 1024 (fun i _ => by dsimp only [f0]; split_ifs <;> omega)
      exact lt_of_lt_of_le (by simpa using this) (Nat.pow_le_pow_right (by omega) (by omega))
  let fold : ℕ → (ℕ → ℕ) → ℕ → ℕ := Nat.rec (fun f => f) (fun _ ih f i => ih f (2 * i) + ih f (2 * i + 1))
  have hsum_fold : ∀ (k : ℕ) (m : ℕ),
      ∑ i ∈ range m, fold k f0 i = ∑ i ∈ range (2 ^ k * m), f0 i := by
    intro k; induction k with
    | zero => intro m; simp [fold]
    | succ k' ih =>
      intro m
      change ∑ i ∈ range m, (fold k' f0 (2 * i) + fold k' f0 (2 * i + 1)) = _
      rw [sum_pair_fold, ih, pow_succ, mul_assoc]
  have h1 : LaneSum (2 ^ 1) (2 ^ 9) (fold 1 f0) (popStep 0 w) := popStep_spec (j := 0) (by omega) h0
  have h2 : LaneSum (2 ^ 2) (2 ^ 8) (fold 2 f0) (popStep 1 _) := popStep_spec (j := 1) (by omega) h1
  have h3 : LaneSum (2 ^ 3) (2 ^ 7) (fold 3 f0) (popStep 2 _) := popStep_spec (j := 2) (by omega) h2
  have h4 : LaneSum (2 ^ 4) (2 ^ 6) (fold 4 f0) (popStep 3 _) := popStep_spec (j := 3) (by omega) h3
  have h5 : LaneSum (2 ^ 5) (2 ^ 5) (fold 5 f0) (popStep 4 _) := popStep_spec (j := 4) (by omega) h4
  have h6 : LaneSum (2 ^ 6) (2 ^ 4) (fold 6 f0) (popStep 5 _) := popStep_spec (j := 5) (by omega) h5
  have h7 : LaneSum (2 ^ 7) (2 ^ 3) (fold 7 f0) (popStep 6 _) := popStep_spec (j := 6) (by omega) h6
  have h8 : LaneSum (2 ^ 8) (2 ^ 2) (fold 8 f0) (popStep 7 _) := popStep_spec (j := 7) (by omega) h7
  have h9 : LaneSum (2 ^ 9) (2 ^ 1) (fold 9 f0) (popStep 8 _) := popStep_spec (j := 8) (by omega) h8
  have h10 : LaneSum (2 ^ 10) (2 ^ 0) (fold 10 f0) (popStep 9 _) := popStep_spec (j := 9) (by omega) h9
  have heq : pop1024 w = fold 10 f0 0 := by
    have := h10.1
    simp only [pow_zero, sum_range_one, mul_zero, mul_one] at this
    exact this
  rw [heq, ← sum_range_one (fold 10 f0), hsum_fold 10 1]
  rfl


private def pmLit : ℕ := 0x220208028028008000808200000000a20208000008228220000028000020a20000008800008200a00820028208800208200800008800000828820208200208a00000000800800a00028020220000200000200220000220808000000a00000808000820a08008800008820008008008200800200028000020220800800808200220808800000200020000228028020000800a20000208800a00a00800008000008020808200020200a00000020800a08000828208020800000008020200800020008220800a00008800008820800808800208220200000808000000a00020028008020008a20000228000000808000020020008228020200a00200028808208800008008000200220208808028200000808828008028200000a00000028000000020800020200a08000820008800800a08008220020808008820028000208820028000020200a00020020800a08820020008000000008808200200800208008208a00000a28028200820800208000020a20008808000200a20000200028008200208800820200220800220800020800800000808020a00200028828000000a08008020220800000020800008a00200a08028008800008800020208220800820808220220208000820028800200a00020200800008a00820200200000000820008800a08800000028020208020000020020800228800220800008228028020000800808820008000008208020228200200820008000020a00020000000800a00220808008200008a20800200200208200000220000000a20020008820008808820220000208800020008800a08220028028220208200808028220000a08000200020800020000020000a00028020028020008000000208820200828800208020000808000028200208000008020020008800808200220808208828028000000208808000800a08200020228800008028028000a00000220008020a00a00820028200020000800808000220a08028800020200000008020220000a00000820000020200820828200820208208028008020a08200800020220808a00000200800808028020200200a00820800208820200008800008200000020008008800008200028028220a08800820208200808800000020a20000208020220800200a28828000800000008020220820000008828008a00008a08000020a20800a20808208200000008800200800208200028200200000228800020020200808800208000000820828008220000808008000a00a08820800228020808228008020800200208020000000800220028228800000808000220a00008008008200820a08a00020000820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a20008228000800828008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac

private theorem pmLit_eq : primeMask = pmLit := by decide +kernel

private lemma hpmLit (x : ℕ) (hx : x < M) : pmLit.testBit x = true ↔ x.Prime := by
  rw [← pmLit_eq]; exact primeMask_spec hx

-- Fast 14-bit modular exponentiation (covers all k, p < 2^14 = 16384)
private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModAux fuel a (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * a) % m

private lemma powModAux_eq : ∀ (fuel a e m : ℕ), e < 2 ^ fuel →
    powModAux fuel a e m = (a ^ e) % m
  | 0, a, e, m, hlt => by
    have he : e = 0 := by simp at hlt; omega
    subst he; simp [powModAux]
  | fuel + 1, a, e, m, hlt => by
    unfold powModAux
    split_ifs with h0 hev
    · subst h0; simp
    · have hhalf : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      rw [powModAux_eq fuel a (e / 2) m hhalf]
      have he : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [he, pow_add]
      rw [Nat.mul_mod]
    · have hhalf : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      rw [powModAux_eq fuel a (e / 2) m hhalf]
      have he : e = (e / 2 + e / 2) + 1 := by omega
      conv_rhs => rw [he, pow_succ, pow_add]
      rw [Nat.mul_mod, Nat.mul_mod (a ^ (e / 2) * a ^ (e / 2)) a m,
        Nat.mul_mod (a ^ (e / 2)) (a ^ (e / 2)) m, Nat.mod_mod]

private def powMod14 (a e m : ℕ) : ℕ := powModAux 14 a e m

private lemma powMod14_eq {a e m : ℕ} (he : e < 2 ^ 14) : powMod14 a e m = a ^ e % m :=
  powModAux_eq 14 a e m he

-- Single-prime Pocklington primality theorem: q = k*p + 1 < p^2
private lemma pocklington_prime {p k a : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hgt : k * p + 1 < p * p)
    (hpow : (a ^ k % (k * p + 1)) ^ p % (k * p + 1) = 1)
    (hcop : Nat.gcd (a ^ k % (k * p + 1) - 1) (k * p + 1) = 1)
    (hak_pos : 1 ≤ a ^ k % (k * p + 1)) : (k * p + 1).Prime := by
  set q := k * p + 1
  have hpow' : (a ^ k) ^ p % q = 1 := by rwa [Nat.pow_mod]
  have hq2 : 2 ≤ q := by
    have hp2 := hp.two_le
    have hkp : 2 ≤ k * p := by nlinarith
    show 2 ≤ k * p + 1; omega
  by_contra hnp
  set r := q.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrq : r ∣ q := Nat.minFac_dvd q
  have hr_sq : r ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hnp
  have : Fact r.Prime := ⟨hr⟩
  set y : ZMod r := ((a ^ k : ℕ) : ZMod r)
  have hge1 : 1 ≤ (a ^ k) ^ p := by
    by_contra h0; push Not at h0
    have : (a ^ k) ^ p = 0 := by omega
    rw [this] at hpow'; simp at hpow'
  have hyp : y ^ p = 1 := by
    have hq_dvd : q ∣ (a ^ k) ^ p - 1 := by
      have hdm := Nat.div_add_mod ((a ^ k) ^ p) q
      rw [hpow'] at hdm
      exact ⟨(a ^ k) ^ p / q, by omega⟩
    have hcast : (((a ^ k) ^ p - 1 : ℕ) : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (hrq.trans hq_dvd)
    rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_one] at hcast
    exact sub_eq_zero.mp hcast
  have hyne : y ≠ 1 := by
    intro heq
    have hmod_cast : ((a ^ k % q : ℕ) : ZMod r) = y := by
      dsimp only [y]
      have hdm := Nat.div_add_mod (a ^ k) q
      have hrc : ((q : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff q r).mpr hrq
      have := congrArg (fun t : ℕ => (t : ZMod r)) hdm
      push_cast at this; rw [hrc, zero_mul, zero_add] at this
      simpa [Nat.cast_pow] using this
    have hsub0 : (((a ^ k % q - 1 : ℕ) : ZMod r)) = 0 := by
      rw [Nat.cast_sub hak_pos, Nat.cast_one, hmod_cast, heq, sub_self]
    have hrdvd : r ∣ a ^ k % q - 1 := (ZMod.natCast_eq_zero_iff _ _).mp hsub0
    have hr1 : r ∣ Nat.gcd (a ^ k % q - 1) q := Nat.dvd_gcd hrdvd hrq
    rw [hcop] at hr1
    exact hr.ne_one (Nat.dvd_one.mp hr1)
  have hy0 : y ≠ 0 := by
    intro h0; rw [h0, zero_pow hp.ne_zero] at hyp; exact zero_ne_one hyp
  let u : (ZMod r)ˣ := Units.mk0 y hy0
  have hup : u ^ p = 1 := Units.ext (by simpa [u] using hyp)
  have hune : u ≠ 1 := fun h => hyne (congrArg Units.val h)
  have hord_dvd : orderOf u ∣ p := orderOf_dvd_of_pow_eq_one hup
  have hord_eq : orderOf u = p := by
    rcases hp.eq_one_or_self_of_dvd _ hord_dvd with h1 | heq
    · exact absurd (orderOf_eq_one_iff.mp h1) hune
    · exact heq
  have hp_dvd : p ∣ r - 1 := by
    rw [← hord_eq, ← Nat.totient_prime hr, ← ZMod.card_units_eq_totient]
    exact orderOf_dvd_card
  have hr2 : 2 ≤ r := hr.two_le
  have hpr : p < r := by
    have hle : p ≤ r - 1 := Nat.le_of_dvd (by omega) hp_dvd
    omega
  have hsq : p * p ≤ r * r := Nat.mul_le_mul hpr.le hpr.le
  rw [sq] at hr_sq
  omega

private lemma min_le_of_prime {n q : ℕ} (hq1 : n * n < q)
    (hq2 : q < (n + 1) * (n + 1)) (hqp : q.Prime) :
    min (nextprime (n * n) - n * n) ((n + 1) * (n + 1) - prevprime ((n + 1) * (n + 1))) ≤ n := by
  have hnext : nextprime (n * n) ≤ q := Nat.find_min' _ ⟨hq1, hqp⟩
  have hprev : q ≤ prevprime ((n + 1) * (n + 1)) :=
    Nat.le_findGreatest (by omega) ⟨hqp, hq2⟩
  have : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by ring
  omega

private def checkOne (pm n w : ℕ) : Bool :=
  let dp := w &&& 1023
  let a := if (w >>> 10) &&& 1 == 0 then 2 else 3
  let p := n + dp
  let k0 := (n * n + p - 1) / p
  let k := if k0 % 2 == 0 then k0 else k0 + 1
  let q := k * p + 1
  if decide (0 < dp) && decide (p < M) && decide (0 < k) && decide (k < 16384) &&
     decide (n * n < q) && decide (q < (n + 1) * (n + 1)) && pm.testBit p then
    let ak := powMod14 a k q
    decide (1 ≤ ak) && (powMod14 ak p q == 1) && (Nat.gcd (ak - 1) q == 1)
  else false

private lemma checkOne_sound {pm : ℕ} (hpm : ∀ x < M, pm.testBit x = true ↔ x.Prime)
    {n w : ℕ} (hc : checkOne pm n w = true) :
    ∃ q, n * n < q ∧ q < (n + 1) * (n + 1) ∧ q.Prime := by
  set dp := w &&& 1023
  set a := if (w >>> 10) &&& 1 == 0 then 2 else 3
  set p := n + dp
  set k0 := (n * n + p - 1) / p
  set k := if k0 % 2 == 0 then k0 else k0 + 1
  set q := k * p + 1
  have hdef : checkOne pm n w =
      if (decide (0 < dp) && decide (p < M) && decide (0 < k) && decide (k < 16384) &&
          decide (n * n < q) && decide (q < (n + 1) * (n + 1)) && pm.testBit p) = true then
        let ak := powMod14 a k q
        decide (1 ≤ ak) && (powMod14 ak p q == 1) && (Nat.gcd (ak - 1) q == 1)
      else false := rfl
  rw [hdef] at hc
  by_cases hpre : (decide (0 < dp) && decide (p < M) && decide (0 < k) && decide (k < 16384) &&
      decide (n * n < q) && decide (q < (n + 1) * (n + 1)) && pm.testBit p) = true
  · rw [if_pos hpre] at hc
    dsimp only at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpre hc
    obtain ⟨⟨⟨⟨⟨⟨hdp, hpM⟩, hk0⟩, hk14⟩, hqlo⟩, hqhi⟩, hptb⟩ := hpre
    obtain ⟨⟨hak1, hpow⟩, hgcd⟩ := hc
    have hp : p.Prime := (hpm p hpM).mp hptb
    have hp14 : p < 2 ^ 14 := by have : M = 12288 := rfl; omega
    have hgt : q < p * p := by
      have : (n + 1) * (n + 1) ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hak_eq : powMod14 a k q = a ^ k % q := powMod14_eq (by omega)
    rw [hak_eq] at hak1 hpow hgcd
    rw [powMod14_eq hp14] at hpow
    exact ⟨q, hqlo, hqhi, pocklington_prime hp hk0 hgt hpow hgcd hak1⟩
  · rw [if_neg hpre] at hc; cases hc

private def checkChunk (pm : ℕ) : ℕ → ℕ → ℕ → Bool
  | _, 0, _ => true
  | n, rem + 1, pk =>
    checkOne pm n (pk &&& 2047) && checkChunk pm (n + 1) rem (pk >>> 11)

private lemma checkChunk_sound {pm : ℕ} (hpm : ∀ x < M, pm.testBit x = true ↔ x.Prime) :
    ∀ (n0 rem pk : ℕ), checkChunk pm n0 rem pk = true →
      ∀ n, n0 ≤ n → n < n0 + rem →
        ∃ q, n * n < q ∧ q < (n + 1) * (n + 1) ∧ q.Prime
  | _, 0, _, _, _, h1, h2 => by omega
  | n0, rem + 1, pk, hc, n, h1, h2 => by
    simp only [checkChunk, Bool.and_eq_true] at hc
    rcases eq_or_lt_of_le h1 with heq | hgt
    · rw [← heq]; exact checkOne_sound hpm hc.1
    · exact checkChunk_sound hpm (n0 + 1) rem (pk >>> 11) hc.2 n (by omega) (by omega)

private def data0 : ℕ := 0x180c41f0470680440a045004114150050300cc0706903802c0407f01400c2300d0480641d0270b002c3c04505802c0c0310fc0cc0802703c0a40c06101c3b441005004184020410540040102100824c2300b018124080031500bc0303d0101441800502807c070090b402c0101b074014120290300ac0a00b08402c010b702003c2001100c2bc050350c811c0d02b0080142002f1380ac2c07d0440340103f0100741400b0181cc050031640940701b010024290010300ac0201b0fc02c0401b0080cc3002b0c00640800b02c01c2d01501406c1100501c0e40101103c0041902b0080141207300c0840700b0a40040104b00806c150110900546b01506c1040401b02002c0e00d0640fc220110480a4030490040141a00500406c2800b10802c070210f802c1b09102804c140530380f40a01b08005c0e00b00406c1300307808c150550101441200b0580c40800b038014030130700240900b1bc0540704d024014670150410240b05b01806c2301503c02c2501904400c1700700c04c0102902c02c280a30040240903700c04c0500f03001c0605d0640441a06b00407c1101502c0740409303809c0e01d05806c010050b40040101500800c0c00500c06c0403903c0d40603d05c00c090050100540100b03c02c0301b0381342f00100c0541a01705411c0101b0141a40f0010040ac0d0110240bc0300f0a40d40900104806c0e0110200ec190130e00fc120190040340201102001c0900d02c02c1104308404c0e06502407403021808134110050040940500304401403037008014060290180341400306c0140d00f07006c0b001018054020050440940602b298014060010041240200b0180a40103702000c0603b00c0f40a0150180140601900405c0800500406c010450549a40100d01c02c0f00d0540340740502c0341800700405c0600b01c01c0101700c00401007
set_option maxRecDepth 8192 in
private theorem ch0_ok : checkChunk pmLit 10 500 data0 = true := by decide +kernel
private def data1 : ℕ := 0x5405c1505b0200742f01f0180fc070230540340c0250380a41e0010046e40d00b0600642b0250040442303d00c1e40802305002c0302b01c0cc1a0110040843201504802c0606907c02c2f01102409c2201105422c0307b02c06c4b00503c0940100f0bc044150390a00541700b0540ac1c0030d4074070570201741a0010280940b0050501940402b02814c3e0410901a40d03305c02c0a02b11005c150110b40b45001d08004c0a0330040b453065004184250090541040302501409c1d00b01819c0a00b05440c270310280441e03d1380dc0201d0bc02c0d09301411c1100b0180942002305c04c0702b0c812c470190640c40404d06c4342a01f0040141209500c09c0a00305405c0302b08002c1a03500407c1c0171100140302507402c2000d0400f43e01b0a80140302502c05c140190300940202f0541240f0331042c4110350600c40d0110680040303907c084180190880c407003144034220390081941e0130300fc5b00b0bc0640704f0140440f01700c1741f01104802c0402b008014110010600840800b1a004c0702106800c2f01900c07c2b06320402e0a03300808c1d05f01009c0100304805c540a514008c1a00b0a007c2300f04401c2202d07c0fc1403100c0e40801113410c0303908005c510070880940a0270741c4010df02000c6f05904c07c0102109c0342e0250bc03c3600102813c0101506c01c0302b028114150110041ec0804103804c0402501411c1b0170b806c0801105c0040301f0084441400b04c0ac070050680d42708d05c044830050280c40101103802c0d11113c024120af0242f41a0170540440d0b70080141202f0040842b05f0480140301f0040441403b03c07c1f00905c0140605d02c05c140170180641d04718000443019014014110350ac1440800b0380c40f033020044170770340ac010050680bc0301b0743141202f
set_option maxRecDepth 8192 in
private theorem ch1_ok : checkChunk pmLit 510 500 data1 = true := by decide +kernel
private def data2 : ℕ := 0x4403c3801900c13c040290541843c02d0c806c3902500c0f40105d0d805c0306f0042242a00b0241240100b0a40140c10301c0cc1a0530180ac0805d0b001c120a502c06c4d00d04810c4702305011c2e07902c0144d01900c1b40202905402c0604910c02c390250240cc010110e40140a03d0080bc3c0010040fc0700506c034060550c403c3c01d0280b408011054164180450a00241800b06443c1001d09c29c100b504402c1505f01c0dc080290680041803316c05c180190100cc0e01d0e413c1503d0040441700b0b410c0b017098014060750981ac650110180f40a01b09c0740903904015c2301703c1242e09505018412079040084140490542bc3a06f05c20c0102b0b802c1a0890c00c4050110680346c06701c0443c0bb0c424c2903f0980140104900802c2301f01c22c0a00315c134090270100245600b0a80cc1000506007c0d0670280241400d0182a40708905c0741504516006c1504900c10c0402f05002c1503301c0147816313c09c5e01505405c0702d0ac0b4230010040f42000312801c1c0b113002c140050280f4220690e40640304908c14c570190c40b41100f0c80041903d0200543801310c0940d0270540741603f0201741400b0480940b00905c02c1b03902803c1a00b0784740d0330601cc0f03308c0541d01700c1241f01b08011c0f033004014140110541142801505c07c0608d0f415c1701102809c1f0290800641b0ab03406c2f01f2080ac5902305c0043d04302002c150530a80ac25003108404030310040743900500c2dc0b0230c80040d0270040543200b04c10c02063054044060c90f802c1506b0280b40d01b06004c2a0390080d41705900416c0200b050014070251181941a0890180ac0801711c01c3c02d07c02c1800b0342c41f0050480ec0a04307c00c1201700c0940800b0840040602d17003c8600500c1a40e00b
set_option maxRecDepth 8192 in
private theorem ch2_ok : checkChunk pmLit 1010 500 data2 = true := by decide +kernel
private def data3 : ℕ := 0x3c1240a04d0602540c05100402c2907303c10c2c04b07816c360df01c03c260010040dc0200b0b00441903302000c1a09b00c0dc080090740641209301c0242601f0180cc0a0151041c40c0490440bc170bb00416c1400509008c1c05704002c1d00b0480cc2902705c0040903f02805c8a0670900dc0403308407c070370200e46b0530e82a40103f0b005c210510040742300b0180c42c003068014030f301c0e42c0290540fc380150841c41803102806c1a01725c0e41000f09808c0103d14000c2000501c4440702d0b402c0605b0b803c2600701c0c40800b0680341b0ab0b029c5c01902828c2e02108c02c0d06104403c290671540f45f033150164040311b40a41d01d0e421c3a0a50f008c0603d17800c210290341542b02d1580040105b09806c1a0110241141002909c004160510b80442a04f02833c0b01706c08c0105d04c02c1a04d01c13c3400b0f8094070eb0341dc1a01d13816c0b02f060064120490a40fc2a0010840b4440050a42b40703f020044180070280b40802f0a404c1c04b02c24c2100b07c10c1101708c01c1f02d01402c3c10d0180cc0800f06013c090f70100542c00b07c1440201d1040041004500808c170b501828c350410680443102b02805c210550300f40b0270681b41c0791a80b41e0950900fc0500508034c3107b0200a4170070640b4050170600640a03702c0e43901902830c110770e40141213f0441042300b0c015411047098004340870140bc1b05500c1e4310110b00140f07f0b80143c0050100e4070031380040102b00808c4100703013c2906f054064070370400741802303c15c4a00505c16c0403111800c150010cc0fc0a02f05c01c0603f1100e4150050d00b40a03f0680040a03300809c2604d0100f4250290801242e03f01402c2706b0041b40802105408c0a04f04c02c1805b0480cc110110b002c0603d
set_option maxRecDepth 8192 in
private theorem ch3_ok : checkChunk pmLit 1510 500 data3 = true := by decide +kernel
private def data4 : ℕ := 0x12c0341905702009c54029028274160170680641f03f0642cc650290882ac340871ac0bc130430e00a41e01906c33c1701d0741dc0304f23011c1b00b018274070050a41dc24051020044440d100c16c040090d802c250670c415c2701f0480fc010fb0cc07c0611104408c2d0cb05812c0a0290680441605105c20c380290700f40d02d0780641803900400c4800b1141244d0150840940603d0d400c1a02f03c0dc0d01b08c014240510080d42f11901813c0700b0781840109303402c1a01302816c080050a40742706f02802c1a01f0843b4010111740640305704005c2001f00c10c1107506834c1e0330d00b4200590301b4010090780141b03316406c2f0230180f42e051084044120eb0380b42101d05416c1401b3141ac1204505002c1a00d0480f45600f1201841c03d02c05c1a02f16c0fc05045098004010630281442600701c22c0101b0b00340304305c134230190100cc2e0090980340605501c0543212d0041740d0830800641608d01406c4200100c19c31009128014030c101c1041e01101c27c0807709004c2203f0b805c1b0190100dc0100b0740ac0303d004024230051141246a0050900a41c09313c02c260110640cc0a01b06c04c0c0450501d44d01d04810c3807b08c1cc4506704402c1b0f507024c2c029098254360fd05c1441a0070340dc490751080141e03d0b8134230011b00fc0204b084004030490d002c4b01f01c2640500b09c01c0306302802c2a00d04816c0b0270840040904505800c2401f0480e4340330681ac070910a403c3f05500c0cc0b02706002c0d03300803c2309b00c0fc0501506c02c0308b0d40e4210110181240804d0601646d0330b80cc230170700e41101b07402c1f0670080141a0110880dc0502d090184161990200841800500c0c40b03907802c240670040b46e0290540c41103308c0041b0610c41dc1a001
set_option maxRecDepth 8192 in
private theorem ch4_ok : checkChunk pmLit 2010 500 data4 = true := by decide +kernel
private def data5 : ℕ := 0x140a46f0370402ec0a023084224220ff11800c2a0050241143b00b09020c120970200443003705419c3703f0d40640d04b06417c380710401244702d09837c6704b0040241e00b0841bc0802d0d84340a0490080546f0070180e40e03b0d80440c0e721406c4a01d0884840d02908c0a40f06f00403c390651001440a0090bc05c0105701c0143802f06c16c0a0870740c40c0431180445c00b14842c1000f2d002c0303f06412c210350fc274070811c822c5109f01400c5713300c5740801127c02c2d05706809c5701902410c1900308c07c0303f0583143b00709c4841400b3381b40403704c0e42703100c1e40b01b14c0644204f0f821c3800b0901241100b0c01840703d0280b43300502812c1002908c0c40f05b0c40bc6e0c507019c010050b42b4010ff0d00cc2102f07c18c170990cc04c090370140441d01302825c0702d08c064240430280742301700415c070050c01fc100551540542c06104c1b40d0330bc0a40306f05c0241d00b0180fc3803306c034070670100b4210010040f41400f0900640f0af014024390850480f40800f09c1f40104302c00c1e02f0580fc0d04b0c002c0a0670f402c4a01101c154040110b0004030690040241d0010041140200b09805c070370281343b0250580f46e0050a80bc0405700402cb60010341741002707802c030670b80242f00101c12c0a0331382841903706402c1b05f0300dc080350740c41c057164024210290480e41400306c0a4030491100b42902f08812c340030a804403057040054b301302816c3804108440c0904504000c2302300c1b43e00b21c02c0f06f0e8084330230280f42e02f11c16c1905101c0b42f06103c27c310330d40041b03f0bc0e43006100422c0500b09801c1804b0b802c2300500c2741600f0b00640a03f01402c1a06b00c1b45305712c0740103d0d003c3302301018480027
set_option maxRecDepth 8192 in
private theorem ch5_ok : checkChunk pmLit 2510 500 data5 = true := by decide +kernel
private def data6 : ℕ := 0x43040d0230b01b40713f0340743600d0a815c020110b40640404506400c230350340fc1103308404c0603d05011c3b03b0700f40a01509c05c2e05104406c2100503c1240200908c02c1f0490141345d0070541540800b16404c3105b0d4024240170282ac4901b0841fc01051008014240230ac10c0d0d10d83141505d0500842602f09c1e4130270b40a4190691301042c0890180f4400230840442203f11818c2101105812c1700309c01c2708101002c510370485040804b0b40a40a05b0080143000500c19c0400b0d802c0705b0d423c2700500c1443700b0d802c6a06f01c0442d0950041ec1901515c02c1c07f01c02c5d0010580fc0a00308404c0a04518806c6009103416c0200f09c26c1207b044014b901700415c340051b02141003f02005c2007700c13c0401108c0348703d02003c1e01903413c1902d0840bc0c04905c0ec780010040fc1c0050bc0940404310011c1e00d0841cc0102d0841b40103f00400c3007301815c0504d0900444305d23005c2f0190283640a01b08c3342b0ed0080bc3e0891141441a0030a40940305700817c3602f05816c1900308404403079004044240050941a4070a50e42d413051050074230790041240204509802c010eb01402c300070ac15c4100b14020c0a0a3004044870b51140f46500509002c1003f12437421011078124080230900940d03d02c0bc29019064144171010740dc240d517008c2600b054174160290840bc0105b02800c24073064114350f90d802c0f06f00814c870650480fc0505d0d40340705d02011c240e503c2943401709c1f4450ab01009c2c00b00c15c4000f164244130610c80cc5101701c19c0d09f1f80740f03d01402c2106d01c0e40804508c004460a30580442101901025c5b0031ac0142a0670202544e0130280f46108f0bc0dc090630502845101300c2bc0d0050983d40d0b5
set_option maxRecDepth 8192 in
private theorem ch6_ok : checkChunk pmLit 3010 500 data6 = true := by decide +kernel
private def data7 : ℕ := 0x8c02c0a0f70040242d0011301fc730091e802c0308704424c2101101819cc10150840140304b02806c390170943f40702f0980dc0907b0280543e02914430c0202d0ec01c7908d1900b42f02f01c114190330d80dc0a04305814c5f01907810c020050840d41b07501402c470a107816c140030980140a0ff014114230010905bc0101d0b40dc0305d04400c2f00b0041cc020150ec01c0607b23002c6601901c1bc0801d0e00045205107c0b45f03d04854c1601d0e023c220b10440142402902812c1909b0cc0bc1c0431180cc2403b06421411041098254060450500742000100410c040451dc02c1505b01402c2602f06012c080151e80140a05b0f406c3602904018c3801d0900141205d0441043808901819c380110e00c40904b02c0bc3c0910643044c01b20007c1f0ed0080242f00704810c19029084044150670201343500500c16c0401b0a402c0f0c901c09c2c02300c19c0a0091d002c2206d06403c2900b01819c6402109c064190690280fc3901703c10c3b02308c004120430ec09c5a07d0481240500509801c5506701402c200130701540b03b16804c0a0730080e43b0190841844a06908c0340c0490080a4c900b01816c0500b0981b4090a902002c290170a81fc0101b0840640f07b0040a43200b00c0fc4600b1f40440604b20c0a42a00502810c3a01b08c02c1f0510f40bc260770045bc0a00509034c2a07f0581942117507c16c0500b0a823c180b500402c2d00d0701d4160090b007c0303f00805c2100103410c0502909807c5405d05c1443001d02810c0101b08c1c4120570402545d00b0343c40100f0a40141507f0440b42100b06c12c0811909001c1605102814c4203706410c0808f0d40dc030bd05802c3f00d0c40fc0204b0980048d07914008c330b900c1fc0e0650d80140a05705c03c3201901015c0b00908402c0704300811c24001
set_option maxRecDepth 8192 in
private theorem ch7_ok : checkChunk pmLit 3510 500 data7 = true := by decide +kernel
private def data8 : ℕ := 0x1403c2600101815c4a00b11404c0c07b1240d42c01903412c0801b09c0742509713014c450a704019c020530b428c0304906408c2600b1f81cc0d0110c00ec090570043cc450310341bc0100908c0a41f06f0041943200100c19c0a05118c02c0604b05c0142701d07816c100110b40dc2805702c09c3207f15419c160030b40645406915402c3301f0401547300f2040440306f05c14c3e0190641bc010570b00dc4f04910400c2302500c22c04029098074220671540542908b0481140101b1f8014390930ec1346e00b0cc16c070330bc0d41b14500802c2402915c1241900b09c1040308b0100e4330130781e4010050b007c1e04f0440b4440010041243b0c536c0942404928405c4a0190641b40e0110c80a45705b0ec15c3507907024c3d0330bc0d4100611481442402f0641e44400b18c0dc78043020024230d700c15c4a0ad09852c060f711800c3018d040304050151042242d0690e80442f0050281bc100090b405c1205105806c5a01f0181b4020173480641b0670280cc3b00b01c42408003114104031270140a43600b15c24c020b108c0140f0930280842d02301c4e40404718802c0f04b11c104270190241140500b08c0342505704006c2709d028144140291e81e4150bd0701447d00713c16c6700b0d4104280610640cc230010781cc8f04b19852c040670080142300b0182dc3b0571742745e07b0e800c2600500c1544702f0a40140d05b1480743001f00c1440702911002c0607f020254210010301bc0a01b1700dc1206304c02c3b0371481e4110111e822c010b502c05c2300d00c12c1602d1940bc0707b10c0cc4701107810c0101d2c00ec030cf05c12c3900b15010c1005f08c004270670740543f0a106416c700210b00c40305b01402c3200b0c016c0b0270c00a40d04512805c2401903010c0d00517c07c0105d0500142607304c1e41f011
set_option maxRecDepth 8192 in
private theorem ch8_ok : checkChunk pmLit 4010 500 data8 = true := by decide +kernel
private def data9 : ℕ := 0xc416c730510984c43704b124024630050a01440804124002c0105b0444ecce01100412c1c0c518c0743107b03402c2601906015c080330d820c0d0990040142601900c18c4d0291880dc3009304403c2401103016c0500511c0dc0f0610200743803703c25c080410d40645404900407424019040184110150a40440704b0280446601100c1444601509c0740f0850801ac2d0890041b40202109001c1f07f0200a42602901c1cc190170d80640a06907c0cc3c00b0dc1bc0102d0c020c0904905008c690050901240704b0e002c1e09905c0842909d0301d4220450f00341c057040044320a903c2144d0410902140d06703815c6802f0041443e0230bc0940406d0640a42d0a915437c1c04b0ec0046907b07c0d4300190701244000f0cc2143706902000c2f07d010154010090b00643a05b1301a44d01f1e41b40203518002c0706707403c4201d03c19c0802f0d43d41908d12811c4101903424c1f01d17c07c1205105802c5f02905442c1d0291a42a40a0970f80d4680371544544101d0b005c670e11300242600b0101241400b09801c2505705c12c6e0130181443e0350c00640a055338074aa0a30b421c110090c03bc0605d05803c2404100c19c130290e00a41607305c0b4260110242348c0590b41e41207f01c15c3008b0544540200f12005c1204b04c3ec4411f0dc19c0d00509c01c0f06d07c0244a00b0c02647100923c2740306701403c2601903421c0706b200044010490500a43901903c1d42206f12c07c5a0610580b426095028324140170fc0bc0108b00802c6901f04016c080330ec01c070790740a43801309415c0804d0c802c0605102c14c2301900430c1d00511c0040105b1d006c2a043058154080290900342d14b05c0bc3603d00c1448b00b1740641f0750f8104380110d81740a029114064d60450500744102b3101440202308c0140305d
set_option maxRecDepth 8192 in
private theorem ch9_ok : checkChunk pmLit 4510 500 data9 = true := by decide +kernel
private def data10 : ℕ := 0x10804c1907501c1342c03d03424c470150bc01c3009101402c4a00b0183e48014f1a026c0c051158054330171542947601b1dc25c5a0f100400c7100d01c27c040290e002c1e06917005c390110641d40a0451940d41206f04406c6608b1901441600b0bc2140105d0200144202f01828c050050980440a04f0740ec2c0130b42740201d1dc4ac0305b07c0142f00d0181d4050050d401c0a0670280b44201901c13c080330ec0640307521803c3200506416c010030cc0441f06103403c4203105819c4c02919810c0904b05c09c290a3078294100271282a43f05b06400c2f00500c394020d71440a4270db08c1ac2a01106012c4a03309c0140306f1301144a00b00415c4100f09826c1007b04402c3308501c1547d06509804c570730401d42c0190e8184470691200140307b0440fc350170c01cc070291402240c06708c00c420230303340100b12828c0308d01c09c3b0bb0282744d0271b8014150910580b44101f03c154431011d0104090690282b4360b30481bc5b01b0980a4240d30080cc290a115c6ac1c07d09801c0608521402c2f01116816c0b04511c004210d30401142713f0cc1b47900b0980a4070550200b4420070d816c050170984ac030730700743b0010a8274020231b81040405b02800c4404307c1cc0206f14410c8b11701402c290370341b40801d09c2140a0cd00414c2d00b16c1e48200f11c07c0609314803c300251b419c230650cc0740c04b0741d43601d03c1d44f0271280a41c0ed17802c2d04107c12c2200b1882242d0c707000c2a00500c234460090b40343706f01c0442c0050841d40a06513402c270690080a43f00b03c1548002318808c520750200443801307016c0d0711200dc1806701409c7100d01c1fc1102d1280940604b05003c630190881440a0090b42841909901c06c3004103c1fc4a0030a40f4030d501012c4e001
set_option maxRecDepth 8192 in
private theorem ch10_ok : checkChunk pmLit 5010 500 data10 = true := by decide +kernel
private def data11 : ℕ := 0x4432c78001040154020331580941b0510702c44501101c1440802714405c2110500414c2d0190601e4200650b42741b07364c12c3000b0541bc230b91280440905505c06c360310641440d05d0b43d4330810080ec320230f43fc4a02d0fc0bc070eb20800c3b1510281842604d0c80642807f01c4a42c0410241d4020450bc05c6c06101402c441cf01c19c5b0150f81343606912415c410290b4234470750b00145e09d1e403c3c02906c19c1602913829c0c06728406c5109b06c1b40501b0ec0dc6a05700403c2d0a71c83544a00310402c1515d0080cc4e1070281a405003144224090d307018c2c00100c15c1000f0d402c0906d01c0a44d01905836c0d005140074010a903406c3801901c16c0e0110b02cc0a13b020044c808900c3940b0170a802c0305512408c3501f0645dc4c01b0ec0940c0e10041142700103c34c0801b0d43ac0a0ed0400b42d01907c1845f02d1f404c0a05514c15c3001d07818c140290c800412051044114300a104c144010450e00dc0106901002c290c106446c4700f0a404c3c0d911815c2c0130341bc4c0570fc01403067050024350230181841107d0a43bc0105111c1bc420370301b4050331400141c0ed0080ec3208b00428c1f0210d401c0708b1280b4680130402145601709c23c1304f05020c4700b07825c110050b00a4030810080fc2d017004354070d10c00040606f3a00144a0070101bc4a00b0a402c0d05b0401342701902416c0b0210f810c0d06103802c291790a036c190110c00dc1806302c09c380190e4384620391b84041904f00400c3e03d0a81a4b90291500ec1e05b05c1ac2f0890243ac950570a40342e051130134300af07c16c0b00f0fc0340109304c02c3002901c19c0800b0d822c070690200cc3c0f50e415c1702f0fc2841306d06800c8f0010f41d4110330cc0941908510c00c3600700c2044a00b
set_option maxRecDepth 8192 in
private theorem ch11_ok : checkChunk pmLit 5510 500 data11 = true := by decide +kernel
private def data12 : ℕ := 0x542d45c0e7128064160971400bc450370643c40d01b0b03442805b00414c2d00500c1cc130570c010c010ff1a811c3302f01016c1900b0cc014330df17815c48113018174070170e03140707f1340544a0011c019ca60d70a828c2707f0140243608f19037c170230ec4540910502c0a4470010581844a033128004190871940144411301c21c050470f00ac930a502c0b4950190901e44a01d0bc0040109d0082042903d07c36c920030c029c130b5020164540010c05141707515c2cc0106717002c2a0071744a42000b1b010c0707315802c440a70c022c260271680140307f01c0b46e00b01815c020151105841009d0140a44701f0301e44700b0f808c030a902c59c4d0190644bc0101d1100141f0a302808c510050303dc1915f1c813c0f1cf284054b600701015c1000920c02c0f08d00403c2d02307c144200150a40d4610d903403c300c70404144d0050bc094040630701743300b00c2941f0450d411c0605d12809c380170041540200f12801c0c05b13008c3e02501c1a4470110d80740a05b05812c3214901016c4602d0a8004030551701048303b0041741900b0c00446105500402ce704f00c16c0b0450d80640a0571281142901107c19c1104111010c0c05516005c3e01903016c100b71340140f09d0441c44a00b04c1b41f0050e40dc360670140b44b0c10641e40d01b0cc0dc0a07316c1342d0190f0144080091ec02c0606300811c4401109015c1903313802c160670200142c01d0281b40b0770b42541205b02007448047018184010170cc044340af1480cc290010042145c00f0fc40c0907902802c7a03504834c0200f12811c7205107c02c5100d0c415c0506f0a40741f069230044300130481bc0803312c014030750041143600100419c070330a807c1606100803c290a70302a4490030fc0140a13b0200449f00b0a8274100270b007c10067
set_option maxRecDepth 8192 in
private theorem ch12_ok : checkChunk pmLit 6010 500 data12 = true := by decide +kernel
private def data13 : ℕ := 0x1dc08c120ab04409c3b00b1a81b4070030d428c1009d0080cc440c50043fc0d00b0f80740f0e70200bc2d00d00c2bc010450c002c060571300243800b0181a4110d71ec0ec310910280143301d03c1d4080091340d4120e7004474530050242040502d0cc02c0709101c38cbd02f1182d4140650bc0641607503406c4b0350a04141a02d0b00dc0305706400c2d02907015c0208d11c02c3c11716c00c2c00500c25c260d50d804c4608d18415c3200103416c0205d1440a40c07501418c350291e0244d01470cc2541205500402c2d00b0342ac0100f14c1041807904405c3e019034384250691dc0ec100791240bc3f0b303c1d4050450f034c0f1451300444409500424c050090b401c300a305817c3501101c27c1c01114404c0f09d0340745101f00c1e41102f0b40a41205d0a000c300070582140a00b0cc0bc1f05d0640142c01300c3dc1000b0c80640d075020044440c70241840a04511c014240ed0140cc4a01f0a01cc2600f0ec0c40905b02c0cc2d0410702bc1601d0b411c03085008014300230701d4580771102fc150690281347a0310601d44c01b20c0640d05701c224320010b81ec010030a810c070550581943802f0181a4170032240c40406d1240244a0190701d41600f0d807c0405d06405c3f00d0901d41400b144134250670200843e0050642041300b0e00640d09116c0bc4a0a104c184190170f80040d0671281945101f0581a4170890bc26c0f08d020114320371ec1d40202d0b42cc151330680b43000d0ac214850751080f43c0693401ac2f0c700c15c1f0090f002c2e07513012c3b0191a41bc010030cc004010750341043300b1181e4820050f80dc0306f098134420050a01d40b02d0d80040606f0041f4390110482bc0e0770c010c1508d020044450af02415c0a0291400a4970af02c12c5901f0602dc1f01d0cc0bc2106901015c4a03b
set_option maxRecDepth 8192 in
private theorem ch13_ok : checkChunk pmLit 6510 500 data13 = true := by decide +kernel
private def data14 : ℕ := 0x6809c3000b1a81d4020051580c41e0ab01400c380bb06024c130110c8074330990080b42d019034174010030fc0a4030670341a4540070781a46b0290c0064070610380442d01710c16c0d0450d4064040850400243204700c1840804b0c00942d0670640b42c0a90301b40a04514405c1e0a30401a43b0a10181b42300f0e008c0107b0580b4350ad0b416c190050bc01c3009f0201343200d0f01bc081b32280042205b2e01143802f0341840e0330c029c070910500a43e04d0ac1b40b02f0e04641911b0681c42c0470c0184050350f02d41f0bb0743445d0ad0dc19c6101711010c0407314c1bc3804f0a03040804d134274281050080542d0051082940504714c07c060ab0207d47a00704c1e45e08d0cc0a4340b500406c4d09d0281d40b021144064010bb07430c530071c84740a0410d809419081020074450130b84242603b0c02ec1907b07c0a47802905415c1d0231ec3640c05b1600a47503706c2340102f20414c960f10681ac2c04100c5355b0450c001c310730942245d0070a019c940030f80141e0572a41947401303c16c070051100641006f00823c5100700c3fc040050d434c3108502002cad0310243c40a0110ec04c1907907c06c3f01f00c1fc2500f15c02c1607b0283bc380290302d4050150b00dc2505b1400444b12d028414b80050b41541f0670580fc3502f05419c080690e00bc0a06905011c8d01109415c0a0cb0b42a4370750341148710f0f415c100030b42fc0707323003c300111002f4580170cc0640d05b3c41ac7d00b03c16c100751e04b40606113420c4e10905419c130690c00a42808506400c3b0b31141a41006b14002c73099058104300950543e40a04513805c2509d0340cc8004702827c1c00b1440642a06d07c0442d0290842744f0231644ac040810643242f00110c19c1108926c0ec3606f18415c2c00505816c01045
set_option maxRecDepth 8192 in
private theorem ch14_ok : checkChunk pmLit 7010 500 data14 = true := by decide +kernel
private def data15 : ℕ := 0x3c19c170050d401c3c10b04c0ec380291e049c1600f0c00640106f00805c2f0a10302dc1c00b0e013c3605b05008c3512b0581cc130271800647907f16c1f4350d100425c020350cc14c6a0691481d4530010584746e0110d8014040b502c204560470a025c0101d1100040306d158164420250041740700b1580741005b028134450af00c3fc040111400ac4909316c0bc35005034174110092b40140c09f17803c3f0110181e45b04110810c160f100406c410371983c4100051102d40f0fd01c0243000b0ac2640200f2cc1340705b1a80446301d01c1bc100db0c804c030ff02c1646200b0184548e02d0c00a4240b104408c300250581e40d0351500141e109028414570170483f4940272540140305b0281042f0110181840a0330fc0441b08703414c450230606840d057290104032410081143002906019c1602d0c80341505d0200b4440470901cc5c0170e00641e05b13c1745003b0481bc1102718c0043f07500802c2f00b01c2140707d14c0c40105b02035c3b0070a81b45501b1140742d05b0201043204700419c110c91380640606703802c510df04073cc10151582a4070730200e4570b303c2745602f28807c1f07f01c02c330290542dc0206f11004c0607305c0a4630e90241d4050d10b40c40305b00801441019010304070290cc07c1606902011c860d90301741c02d0c00141306f07c024770410d01d41a06b17002c1505d01403c6217f03019c170330d404c1906908c1bc3604303416c0500b0b40f4210790981144e05502819c5f0170f002c1b0611c002c3804f01c5ac560030c00941e0691580244a00500c2dc200110c0004330810440543e00703421c0a0292300bcca07b1700cc4411300c2f41a00b1080a41e0610200143209d06019c0100b120014240bd0080a45001d0f04840a00b0e42741207f25009c4101f0282ac0100f2d802c1206f
set_option maxRecDepth 8192 in
private theorem ch15_ok : checkChunk pmLit 7510 500 data15 = true := by decide +kernel
private def data16 : ℕ := 0xc808c0f0ab0200ec3f0b304824c0700f0cc014160671e808c5605b0a821c6502924c0ec0907507c24cb00170642940d02712c3ac210811580b4300472a428c950331500a46d11707002c3602f0601bc2c011108104280750b8044450a700418c020690c807c0d0690b002c3802501c1bc0a0110ec31c0a0730101dc3301903c2740800912c02c0908101403c650af01c1d4160410fc2b40c07305c06c540430481b40e0291f80a47f09d058014930e304c214140531440341607f01c0144e01106c57c6b0150c00140308b01006c5900b00c1bc710f312802c060750a412c6013d05419c0d00b0fc0c40c0b70500842f0a703c9dc680270c80641e075008104320291241b4650650cc0bc1b0690080a48703b028484170050f83442a07507c0445100d1e02ac080450c0064030f902c3fc4e00704019c0500514c02c3708d1700a42f01101c184290290d80040a0b51644047d0190641d410023144034250730501943303d0286e4560330ec0bc0d09317c0bc4101903425c1c0093303941e0c10041044b00b07c2940706b23002c0119907000c4d03103c1a4050090cc02c1209d0ac0443f05507c1bc0a04735c05c150750200cc3002f0041ec2b0390e001c121bd0500a4360290701e41102f0c011c0a07b0500fc3500d00c24c2304711004c2412f15803c390370101d40800b2c00ac490a50441f43c01900c48c100510fc07c1206704c18c3502904019c530290bc0942b0a90b00a43b00500c2d40102f0d84f40306d07c00c410050e41d46100f1100442406f08c06c3e04306c1d4010590cc004281510a4044b600b00ca6c0b00911c0640d09304c03c5101101819c190171ec0441b063040024380b31a83fc0d0050ec3ac1206f050014320370581ec5e00b1643040a0b502012c420231001cc1d01d14402c2d08d1a81145d047084234110150c8004250610340a450119
set_option maxRecDepth 8192 in
private theorem ch16_ok : checkChunk pmLit 8010 500 data16 = true := by decide +kernel
private def data17 : ℕ := 0x6408c330e90f44cc170411100040f1b119400c390bb00c21c0400b1800f4280c302036c8901903424c110e118805c100bb0382244e04f0041ec6b005114014180d301002c6300510c24c0802d30802c0606d06405c4803507c1a4220471a402c060671883d43e19304c27c220150c8004280d300809c3b00b06433c160050f80342b0d51c0224300c101c19c1c01b2f40942206d07c0a4540190341bc1c0270ec34c2806d07c0143c0010041cc140511500f41608541002c540b90282a41a0110cc0dc3308d02c23c9b00500423429053230154060af0141d46812d01834c5b029144314160cf0100244103703c2bc070870c007c0908b1ac0243500d00c1d4040410e00a41509709805c3f1430101e41900b36002c280c3040164530010281ec6b01710802c1508703803c470110786dce202d1280940a0a906409c3601907830c100ff0f01040406107c09c5c0370a81841d0a10fc0047f06703405c450b30d84540100b24c014030cd0040449503d0841845f0290e00ac0307302811c8600106419c1c0050c0044070cf0340543800112c33c0b0051103bc1507f0580143902f10c19c020330d401c0a07902002c360190582040103311c0040a09704421c5301907027c050030cc034210930740545300b03c1cc2b00f0c00dc0909d0280744a00b0b425c2602d1640a40d0610a403c390010c019c0d03318c0a40c08d014014330ad05831c1f0650cc3440a0b50940144501909027c1601710429c3a1ad070254b4011078214a708320464c0307502c06c5a01f0641bc010450c00dc7206d0440243800b07030c1d0894440bc1609905c0bc450190301a40106b12c07c3306f05813432001060214020050e00643d08705c2045404d0c41cc260830c00dc491170040e4410190ac3341704b0c016c060630440b43000d0902a40200f11c04c1b0910281444d0b30301d455099
set_option maxRecDepth 8192 in
private theorem ch17_ok : checkChunk pmLit 8510 500 data17 = true := by decide +kernel
private def data18 : ℕ := 0x1501cc1402d0d808c1606f160204860590481d41611f3802ec0f06f0581f43f00b00c24c130691880ec060871700b4380d706024c0a033140014030b701c12c5000107827c280151380141512132c144440470182640a1110d410c0f0b50280cc3604904825c0101d1881040f0670040143c00d0481cc0800b2280bc0607320805c3e01300c33c0a00b18002c2108d0200244403d0181bca000512c17c151470380143501d090484050210d404c070a904c02c680190342742b02f1400647306d02c05c4101937c24c5e0290d4044280670a00bc3603b08427c0d01511c05c0f0750b812c411a906418c0100511c01c4806907411c4403d01c19c940330d81640d08b004074320010f42bc0d00916402c1006d0500a43e0ad0ac5140a04b0e04b4750a30a003c3e01103422c2801d2880141906f04409c9f03d0181d45e0290c8544300750281f4531610541ec0500b128154090730201643b0dd0ac2340d01d14c06410105058084330230842ec070651100040108505057c470590641b40400b0d802c0f06f01c1146803702419c1f0690cc05c0306901003c4201f0182f42b0212fc0141208d0040a4450010a0234170750fc16c120cf01c0cc8a0110041fc080150cc0046d0730340b4350190a81a41c01112c08c2d0751c412cdb0190181e4590a1110004400b7044054470590b428c1404b0e00dc071bd01402c320ef138334010111280a40f0c105805c3200107c19c0500514413cb412702804459025028184640750e00c4280970080144501903419c020050d42e41f0690a017c5d02f0902a4140050ec1642209f01402c330370f41bc110db1700dc1c06f0441143903d07c1842006314c3741906709800c3b03700c24c580110d802c2d18301c0bc360010041d45e003194034070670981a45604f07c1a49e01714413c090690280bc6500b0341bc160930f00dc10075
set_option maxRecDepth 8192 in
private theorem ch18_ok : checkChunk pmLit 9010 500 data18 = true := by decide +kernel
private def data19 : ℕ := 0x19c5b0ab13402c0611108827c3803102819c190331640642b06d0a01bc510530fc3047606914017c010792982ac330010042c41700b0d41340706f17024c900370a81d4080390f01640a09302c0143b0dd0101fc0500b0cc094250851a008c8c0130dc2dc7f003110014490730040244a01f1446340803b1642cc0a07f0c80545d0190cc19c0206b1103c4150ab0343b43903704c31c140f312c2cc1211b0800443f0010ac2ec0200914401c810a506447c4401101c4e4140ab11c01c1e0c70341650a0412281d4100050f03440a12d0040255500b05437c140290fc04c160df1c000c4201100c1d4010ed2940042813300803c5d15103c1e41a06f1800341c0c10080b44e0fb09464c2800b0cc3a4180930141ac4702900c634260232242d40a08b01c0a4bf01900424c0203311c0040113b05014c3803724c1bc2b0110ec0042d0750ac0145d0f50641fc2300b0e407c060671ac104350110a019c0a0170e00642509103423c380350e43041c04518c0dc1206702809c3500d0301cc1602d1100bc010730201944800700c3641d0270d80ec340c301c09c4101f0ac2142901715c16c4e087038014530610642342800318c2ec3c0810742543303d1f82bc020411382cc0907501402c320430d019c6108d0fc0041f06f0500a4860070341cc1300b1681245207904412c3f0e50604b41902715c064070870201ac4e04307834c5805d1200140406f17c0a46e0050e82ec110091100040a06d00802c570110301cc050154340040a09705c0bc3e0250282343100b1040644e0b70040ec4503d0281d4200330e0064160671dc0cc350110581bc0a11d19410c0c07519c2043301d0f42dc2f02f1742ec1207f06809c65005004444260650cc02c460690ac0cc480051001bc2c0150c805c1e0750981646201903419c0100321c08c390690101ace4101
set_option maxRecDepth 8192 in
private theorem ch19_ok : checkChunk pmLit 9510 491 data19 = true := by decide +kernel

private lemma exists_prime_small {n : ℕ} (h1 : 0 < n) (h2 : n < 10) :
    ∃ q, n * n < q ∧ q < (n + 1) * (n + 1) ∧ q.Prime := by
  interval_cases n
  · exact ⟨2, by omega, by omega, by decide⟩
  · exact ⟨5, by omega, by omega, by decide⟩
  · exact ⟨11, by omega, by omega, by decide⟩
  · exact ⟨17, by omega, by omega, by decide⟩
  · exact ⟨29, by omega, by omega, by decide⟩
  · exact ⟨37, by omega, by omega, by decide⟩
  · exact ⟨53, by omega, by omega, by decide⟩
  · exact ⟨67, by omega, by omega, by decide⟩
  · exact ⟨83, by omega, by omega, by decide⟩

theorem solve : OMA.R_oeis_a397263_R1.H1 := by
  intro n hn0 hn10000
  have hq : ∃ q, n * n < q ∧ q < (n + 1) * (n + 1) ∧ q.Prime := by
    by_cases hsm : n < 10
    · exact exists_prime_small hn0 hsm
    · exact
        if hn0_19 : n < 5010 then
          if hn0_9 : n < 2510 then
            if hn0_4 : n < 1510 then
              if hn0_2 : n < 1010 then
                if hn0_1 : n < 510 then
                  checkChunk_sound (pm := pmLit) hpmLit 10 500 data0 ch0_ok n (by omega) (by omega)
                else
                  checkChunk_sound (pm := pmLit) hpmLit 510 500 data1 ch1_ok n (by omega) (by omega)
              else
                checkChunk_sound (pm := pmLit) hpmLit 1010 500 data2 ch2_ok n (by omega) (by omega)
            else
              if hn3_4 : n < 2010 then
                checkChunk_sound (pm := pmLit) hpmLit 1510 500 data3 ch3_ok n (by omega) (by omega)
              else
                checkChunk_sound (pm := pmLit) hpmLit 2010 500 data4 ch4_ok n (by omega) (by omega)
          else
            if hn5_9 : n < 4010 then
              if hn5_7 : n < 3510 then
                if hn5_6 : n < 3010 then
                  checkChunk_sound (pm := pmLit) hpmLit 2510 500 data5 ch5_ok n (by omega) (by omega)
                else
                  checkChunk_sound (pm := pmLit) hpmLit 3010 500 data6 ch6_ok n (by omega) (by omega)
              else
                checkChunk_sound (pm := pmLit) hpmLit 3510 500 data7 ch7_ok n (by omega) (by omega)
            else
              if hn8_9 : n < 4510 then
                checkChunk_sound (pm := pmLit) hpmLit 4010 500 data8 ch8_ok n (by omega) (by omega)
              else
                checkChunk_sound (pm := pmLit) hpmLit 4510 500 data9 ch9_ok n (by omega) (by omega)
        else
          if hn10_19 : n < 7510 then
            if hn10_14 : n < 6510 then
              if hn10_12 : n < 6010 then
                if hn10_11 : n < 5510 then
                  checkChunk_sound (pm := pmLit) hpmLit 5010 500 data10 ch10_ok n (by omega) (by omega)
                else
                  checkChunk_sound (pm := pmLit) hpmLit 5510 500 data11 ch11_ok n (by omega) (by omega)
              else
                checkChunk_sound (pm := pmLit) hpmLit 6010 500 data12 ch12_ok n (by omega) (by omega)
            else
              if hn13_14 : n < 7010 then
                checkChunk_sound (pm := pmLit) hpmLit 6510 500 data13 ch13_ok n (by omega) (by omega)
              else
                checkChunk_sound (pm := pmLit) hpmLit 7010 500 data14 ch14_ok n (by omega) (by omega)
          else
            if hn15_19 : n < 9010 then
              if hn15_17 : n < 8510 then
                if hn15_16 : n < 8010 then
                  checkChunk_sound (pm := pmLit) hpmLit 7510 500 data15 ch15_ok n (by omega) (by omega)
                else
                  checkChunk_sound (pm := pmLit) hpmLit 8010 500 data16 ch16_ok n (by omega) (by omega)
              else
                checkChunk_sound (pm := pmLit) hpmLit 8510 500 data17 ch17_ok n (by omega) (by omega)
            else
              if hn18_19 : n < 9510 then
                checkChunk_sound (pm := pmLit) hpmLit 9010 500 data18 ch18_ok n (by omega) (by omega)
              else
                checkChunk_sound (pm := pmLit) hpmLit 9510 491 data19 ch19_ok n (by omega) (by omega)
  obtain ⟨q, hq1, hq2, hqp⟩ := hq
  exact min_le_of_prime hq1 hq2 hqp

end OMAProofA397263

theorem OMA.solution : OMA.R_oeis_a397263_R1.H1 := OMAProofA397263.solve
