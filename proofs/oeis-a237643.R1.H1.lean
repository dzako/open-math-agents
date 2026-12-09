-- Credit: @Qwer2077

import OMAReductions.R_oeis_a237643_R1

/-!
# Proof of oeis-a237643.R1.H1

Shows that for every `0 < n ≤ 300` and every `r < n`, there exists `1 ≤ k ≤ 2 * prime(n)`
(where `prime(n) = Nat.nth Nat.Prime (n - 1)`) such that `Nat.primeCounting (k * n) % n = r`.

Uses one 720896-bit (90 KB) GMP-native SWAR Sieve of Eratosthenes (`sieve_ok`) to certify the
two 65,536-bit low prime bitmaps `pm0`, `pm1` (`x < 131072`), their 128-entry block prefix-count
table `blkCnt128`, the 300-prime table `pTable`, and the 3370 high witnesses (`x ≥ 131072`).
The remaining 41780 low witnesses (`x < 131072`) are split across
32 independent tiny theorems (`≤ 1,400` witnesses each) using O(1) block `pop1024`
lookups into `pm0`/`pm1` and per-modulus `n`-bit (`≤ 38`-byte) residue masks.
-/

namespace OMAProofA237643

open Finset

private def M : ℕ := 720896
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
    let mm := (doubleMask capM 20 p 1 <<< (p * p)) &&& capM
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
    have hdm := doubleMask_spec hp 20 0 1 hbase
    simp only [pow_zero, mul_one, zero_add] at hdm
    have hmm : (((doubleMask capM 20 p 1) <<< (p * p)) &&& capM).testBit x = true ↔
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
        · have : M ≤ 2 ^ 20 := by decide
          have : 2 ^ 20 ≤ p * 2 ^ 20 := Nat.le_mul_of_pos_left _ hp
          omega
    simp only [Nat.testBit_or, Bool.or_eq_true, hmm, List.mem_cons, exists_eq_or_imp, or_assoc]

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839]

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

private theorem prime_le_sqrt_mem : ∀ p < 850, p.Prime → p ∈ smallPrimes := by
  have hpr : ∀ q ∈ primesLt31, q.Prime := by decide
  have hchk : (List.range 850).all (fun p =>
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
    have hq850 : q < 850 := by have : M = 720896 := rfl; nlinarith
    exact hnot.2 q (prime_le_sqrt_mem q hq850 hqp) hqsq (Nat.minFac_dvd x)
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

private def mask1024 : ℕ := (1 <<< 1024) - 1

private theorem count_primes_add_block {base off : ℕ} (hoff : off ≤ 1024) (hbd : base + off ≤ M) :
    Nat.count Nat.Prime (base + off) = Nat.count Nat.Prime base +
      pop1024 (((primeMask >>> base) &&& mask1024) &&& ((1 <<< off) - 1)) := by
  have hwlt : ((primeMask >>> base) &&& mask1024) &&& ((1 <<< off) - 1) < 2 ^ 1024 := by
    apply Nat.lt_of_le_of_lt (Nat.and_le_left ..)
    apply Nat.lt_of_le_of_lt (Nat.and_le_right ..)
    unfold mask1024; rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.sub_lt (pow_pos (by omega) _) (by omega)
  rw [pop1024_spec hwlt, Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  have hsplit : (range (base + off)).filter Nat.Prime =
      (range base).filter Nat.Prime ∪
        ((range off).filter (fun i => (base + i).Prime)).image (base + ·) := by
    ext x; simp only [mem_union, mem_filter, mem_range, mem_image]
    constructor
    · intro ⟨hx, hxp⟩
      by_cases hb : x < base
      · left; exact ⟨hb, hxp⟩
      · right; exact ⟨x - base, ⟨by omega, by rwa [Nat.add_sub_cancel' (by omega)]⟩,
          Nat.add_sub_cancel' (by omega)⟩
    · rintro (⟨hx, hxp⟩ | ⟨i, ⟨hi, hip⟩, rfl⟩)
      · exact ⟨by omega, hxp⟩
      · exact ⟨by omega, hip⟩
  have hdisj : Disjoint ((range base).filter Nat.Prime)
      (((range off).filter (fun i => (base + i).Prime)).image (base + ·)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [mem_filter, mem_range, mem_image] at hx1 hx2
    obtain ⟨i, _, rfl⟩ := hx2; omega
  rw [hsplit, card_union_of_disjoint hdisj, card_image_of_injective _ (fun _ _ h => by omega)]
  apply congrArg (Nat.add _)
  have hfilt : ((range off).filter (fun i => (base + i).Prime)).card =
      ∑ i ∈ range 1024, if i < off ∧ (base + i).Prime then 1 else 0 := by
    rw [Finset.card_eq_sum_ones, sum_filter]
    symm
    calc ∑ i ∈ range 1024, (if i < off ∧ (base + i).Prime then 1 else 0)
        = ∑ i ∈ range off, (if i < off ∧ (base + i).Prime then 1 else 0) := by
          symm
          apply Finset.sum_subset (range_mono hoff)
          intro i _ hi; rw [mem_range] at hi; exact if_neg (fun h => hi h.1)
      _ = ∑ i ∈ range off, (if (base + i).Prime then 1 else 0) :=
          Finset.sum_congr rfl fun i hi => by
            rw [mem_range] at hi; simp only [hi, true_and]
  rw [hfilt]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have htb : (((primeMask >>> base) &&& mask1024) &&& ((1 <<< off) - 1)).testBit i = true ↔
      i < off ∧ (base + i).Prime := by
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight]
    have hm1 : mask1024.testBit i = true := by
      unfold mask1024; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hi
    have hm2 : ((1 <<< off) - 1).testBit i = decide (i < off) := by
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    rw [hm1, Bool.and_true, hm2, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro ⟨hpm, hio⟩; exact ⟨hio, (primeMask_spec (by omega)).mp hpm⟩
    · intro ⟨hio, hip⟩; exact ⟨(primeMask_spec (by omega)).mpr hip, hio⟩
  by_cases h : i < off ∧ (base + i).Prime
  · rw [if_pos h, if_pos (htb.mpr h)]
  · have hf : ¬ (((primeMask >>> base) &&& mask1024) &&& ((1 <<< off) - 1)).testBit i = true :=
      fun ht => h (htb.mp ht)
    rw [if_neg h, if_neg hf]


private def mask65536 : ℕ := (1 <<< 65536) - 1
private def pm0 : ℕ := 0x28000020000800000028020008820800200200800220000008800200020800028020000800000200800008828800008200208808028020000808020000228000808200000020000800200828000200800a08000220000000208000200a00008000800000020200020008008a00000020820220200800a00800200000000020008020800000028008200000008800020200000000020808000a00008808000000020808200000028000800228000000800200008020008800000220008208020000200000020000200020820000000008220028000800208820020200200008200808020820a00008808028000200208828028020000800020208200000820800208800008800028020020a00200820208020800228008000220000000820000000800a00008000000200008800200820000820808000000a00000000028a00a00000008028200008200000220200800000808000200800020020200800808000020008800000820008208020008208020000800200820000008220008220808000000008200020000800000008800008800808a00000200000000020008208200a00008000000a20a00800008000200800220808000020808008828008200200020800020000000808020000820000820000000200000208000020820008000820208020808208800220800008000028208800000808800208800a08000020000020208000028000820008828000000020808000020200000808008000000000200028020020200000808000000020808008800008200000000020200820008a20028028000200800000000200800020008200a20000220808000800200800028028020808208820020000000000008008200200220000000020208000800200020008020000200820800200000220000800a08000000820200000000028200200820800008a00a08200000000220200220008000200800208000020200000000808000800000020000020020800808000208800208000808200000a08808000028220800000020008220000800000220020000028800208a00000a00808208020200a08020200000000000020200800008820028028020008000808020200008820800200820208028000020a00a00208008008800008200020228220200000000000000800000000028000808200020208000800820808000220000008000200a00000820800020820000008000000220000028028008020808028008028800000200020220000000008000000820a00208808220000a00028800020000a00800000208220208008800200000800220000008800008200028000200000820808020000208028820200000800208808220020200800800220220000000020208000800a00000028000008020800008020000000800200020208020800028000a00000020008800a00808020000a00008028008200800208808008008020200220008008220000000008220800008208020020a00a00228000200020008000820228000008820800008020800028020008200808800000220000800a08000020000008028808020a00200a20800200820800200020200820200800000200000800800000028800200a00000028020000808800020000808020028208200000020028000000208200800008000200028820000a20200008000020820208a20808208000008000000200220800208020208a00000828028020800200800000008200200008020008000200200028000000800800020200000808a28000200000800000008020800200a20820000000808000800008020208000008200220a00000020020200008820008020200000a00800000220200008000220000000800808208000800000820220000000820800008000a08200020000a20008800828000220008a20000020000208200028220a00000208820008000808808000208020200008000000020000020020008800800820020000200808000008020020000028020208000000808008008820000a08820000220200008008200000808220008000000800a00008200200000220008220820a00228000020000a00000800008800000800000200220000808820000220000820000008800200800028028000000828000000220200028020028000200220020228020200008800000020008800020208820800200008000a00208800028000020000220800000800200200800208200a00208000208000000808800020000008808820200a00200208020020000000220000200000000008808020a00000000020200200a00000808220020008000020020a20008020800008200008000020028020800000820020000800228000020200200020808200000a00820008028020008200800028000200000028200000808820008008020800020808200220008008008000220808000828200200200a08828208000008000020028a00200000800008800008200028020020008a20000020020800228000020000000008028008800800000020220000a00208000020800200028000208020200820020000000200220800200200008000800000800800008800008000000828820000000a08800800200820000000028000200008208000008820008800020220200800008800200a00000008820008000000200008208000a08808020208020200028800200a00000828000000020008a00828000000800208000200800808008820028800000200828008000800200020028800000820800200820000000008028020a08000008000220008808000220020a00028000028800000828000008020000a00020200000008008828200020a00200008000a20208000020020020008228008020800a00020000208000000000800020800a00a00800000a20200800828008220800028000000000000a20020028000008808000220000808000028208800000208828200800200200000228020008008000200220000028008000200800800808000200000220808000820000008028020000800820000020000208200000000220208008808200020808000020020020008200008028020800a00000000a20000228028000200000a20008020800200808020020800008020820208220800000008000200800a00800028200008028008000020208220808020000800200020008000200000020028820208808000208000000a08020000020000220000000020000020008000200200200820200000a00a08800000000a00208800008800008008828000800208820008000200a00020808020000008008808020020800208828000000800800020000000a00200800028200000828020000020200800008008a00800020820200000008828000200200a00000820000000200808008220800000000000208000208020020208a20000000008008820800200000008020800220808000200800020008028000200220020200800008208020000000000820800200800200200020000a20200a00800220200008800800200000000208028000200000a08828000000008200020200000000020800008800808820008008020200020808008000808800008020020200228000200200200008028008800000208820200a20000000808000800208228008008220808000000220000000200000020a00800208000000000000020028228820200000020008a00200808008000000a08808020028000800820020028220000208800220a00808020000200000a00000800200000000000020228a20000820000000220800008000020200a00020800228020800a20000000a00000200008008200000208020008000808a08000000000000008028200000808008020000020008000820020020000808000200020008020000008800a00200008200800200800820200820208000028000000008820028020200000220800208000808200808020a20208200800020a00000008000020020a00200000200000200808800208a20808220000028820800820008020020808000808200a00000200008008a00200220828020020000808000000200208028020000800008a20008000a00200a20820008000808220808000800a08000000220200000208028000020200800000008200200808820008220a08220008000000208800028208000800800800200800000028008028200000208020200000000800020020820008028820200a00208a00020020a00800220000000220000208808000820800020000200200200820800000820008800800228200208820020008000808808008000000200a20000000000000a00800020020808200008000800a00800808208800800800000228800000000800000220808000000000000208200000200220800020000220020208028000028800800820800000800000a08000220000208808000200020200000020008820208200828028200000808008020200200020808020800000808808000000808800800000200208008020000200a08800000000200808800008020020008028808000a00008220020200000000008028228020200808020000a20000820008208820200800000008a00008800000200020800820000200a20008008000208200800820020000800808000800028020208028808200020a00028008020000a08020000028220008000000000200000000028228000800000000200020800008000228220008800820200200000a08008000220208200800220000000820000000800200020808000000800228800008820800000000008020200808020208000800028008000a00000000800000020000828000000820208020008008000a00828820028020200208820220800008000820000800200200008020a20000a00020228000000220000200800008200028020200800800008000820000200800000220200800028200820000820000008800a08820028008020800200800200200200028828008200200800020220020808208000200820200000808008800808808020028800000220008228020800020000000000208020000200a00000820808200020208008020020020200008800000200800208000028020008020820000020000228808200820208008000200800800a00008020800800a08000020a20000008008208000a00000000000020800000000000020008228000220000008228820028000800000020028020008800820200200008020008008820800008028008020800000820000200000008008220200200208808020a00200828000008800000000020000a00200800008200020008208000028a00000800800000200008a00808020200008020808208000a00008000208800a08000000020820000828028008800a00200008020200008000020028200800200808200a20008020828200000800228000000800800a00820028800000000000000220000828008000020000000820000220808008000220000808208000028000a00208000228020a00800020200800000800000008220208a20028028220208000800220200008020808020220000000800220800800200008228800a00208020028000000000800000800808808028000200a00000008208000808028000220020208020008208800a00200028200020a00000800020000008828000000a20208808000020000000a20800208000000020800200200a08000808220a00000228000008820800800800000a00208028020000220a08820020008a00208a00000000220800220000200800a08020008000a00000a00008020820208a08000028000208008020200820000000000008000808020008028000000200008200000a00008020028a00000800800008820208000800008200008020800008a00800228000020220200000000000000000228808000020000220828008000000208808228020808800000220a20000828808000a00000008028020800800820008200000008208000020220800008000200200a00828028020020208000020200820000000800208820200208020020820800000000200020000a20008020020200228000028000200008800000800a00000800008200008820800200000a00820020000800808200820020200000a20008220820a00008008008000200028000020800000800800008220000000028208800800220008000800200000028200200008200000000800a08000020220000800800820228000000208800000200008020000200820208008028028800008000808208000808200800020000808008020028200800820800208020a08000020000020008800000208a20200000008000200200020820020200000808808000820000220800220000800828000020800808200800020a20208008828008820800828008028220000220008200020008000808220000a08020800000000a00000008028020208a00000000000200808020000a00008008000000800a00a00820020020800008808000220008000820208a00000a00020200800000008800008820208828008208800a08a20000000220a00020000208000800208000000a00000008028028000200000828000020200208800028020000000820000020200000008000a20800820028000000800208008000000008000800028800800220828000800800208000208200000828800008200008028028000a00200820020200200008200008000020a08228028208a00200000820208000000208000200220000800000200220200800008020020808200808208000800200808000220200220000008a00a00200800020800208208020200200000828808000800000020020020220008a00020020000808828008200800200020800028200000800028200000808800820200020008020008208020008820020020a00208a00020000220008000000000000a08220808000800a00008000208020208800020028a00000000020208820200800000020800a08020800008220800200800200020000228000200000200a08800200800008a00800020020000808820000200200820020008800200020000020020808208008000000808008000200000800008800208020200800020220000008800028208000800828008000020200200000000200000008808020800008200028020000800220020228820808208020020800208800820200220800200000020020a00820808220020000028808200200200020820208a00000800000028020a08000000228800208820020008a20200a08000020020000020008008000800200008000000a00200008208200800228008020000800000800020a20200020808000800800200008008200808a20028028220808020000200a00008200020008200000208028200000000208800008820200008028008220200a08008020000808a00028200000000028800020a00800008020000a00200020820200000200208020028000208000000008800808a28008008000200000000220000800a20800220800a00028008208800800a08800200820800200020000820200008000200200808808028000220008800800208020800a00800200200008020020028000000228028028020208a00000020a20008828820008000000020008008220808a00000008200008a20000000820200000800008200800028808020820208800020008200200000828000000808a28020000a00008800808020200008a00808200020200000000028000200028008228800800a00800200200008000028008000800820000000800a08020020028000008a00000000a00800008808220000200a20820208800000200800020200200028008000200008220020028800208220820020000808008800020a00800228008200a00200200808200000a00000820200a00000820020200020008828008008020200a00820000200000000000020820008208008200a00800000820020820a08200820228a20008008828200000000020008020200200020808020020800828800000a00008200028000200000000828220000800208000220200000820008008000000a28008000000200800008000000008220800200020208008008200200800808020000020000200000208800000020028000a20008020020000220808820800200220000808800200200200028820028000200228000220820800808020020000208028828000020200200028028a00000020000028220800a00008020a00a08008020000800800a00800008000a08000020028020200020800000a00200a00000008800200a00028220000800800008020020a08208800020800800a00020228820000808020208220000828000000020000808000028800a08000808000020008200808200020000020820228200800020828000800008208820000a00208808000000800a08008000008000008800820020000008828000200220a00028008008800000020820208000200800000208220000028800208220800000020020a00200820008000200000020800220000a08200000228800000000028008000808208800228a20000020000008200800028008000020008820820028220000800000000820208208800208200200a28800000000008808820028a00200800820000a00200808020008000800220000208200808800800200200808220028020000a00820808028020a08800020208020000820800200200200a08020008200808220020200000800220000000800200208808020800000208808028000808008820200020008808808208220808220008000800200220008228200000028000000a20a08220008000800200800020028020808808820028000200000820008a00008020020000000a08000020008020000220008220800000000800008a00800208000220000a00a00000008800000028020208a00008a20008000200a00000808020200008a08000020a00a00228828020000200020808200020800200800200020008020008008020208208020000220800a00020008000000a08800220020800000808020200200a00000008820808808800008200208820000000800208220000028a00008820808200200008a08808220000000020020020a00200808020000820008800020200820200008008208220000828020020820200020828008020808208808200020800220020220200800a20000008800208000020020220208028028008000808200000000a20208000008228220000028000020a20000008800008200a00820028208800208200800008800000828820208200208a00000000800800a00028020220000200000200220000220808000000a00000808000820a08008800008820008008008200800200028000020220800800808200220808800000200020000228028020000800a20000208800a00a00800008000008020808200020200a00000020800a08000828208020800000008020200800020008220800a00008800008820800808800208220200000808000000a00020028008020008a20000228000000808000020020008228020200a00200028808208800008008000200220208808028200000808828008028200000a00000028000000020800020200a08000820008800800a08008220020808008820028000208820028000020200a00020020800a08820020008000000008808200200800208008208a00000a28028200820800208000020a20008808000200a20000200028008200208800820200220800220800020800800000808020a00200028828000000a08008020220800000020800008a00200a08028008800008800020208220800820808220220208000820028800200a00020200800008a00820200200000000820008800a08800000028020208020000020020800228800220800008228028020000800808820008000008208020228200200820008000020a00020000000800a00220808008200008a20800200200208200000220000000a20020008820008808820220000208800020008800a08220028028220208200808028220000a08000200020800020000020000a00028020028020008000000208820200828800208020000808000028200208000008020020008800808200220808208828028000000208808000800a08200020228800008028028000a00000220008020a00a00820028200020000800808000220a08028800020200000008020220000a00000820000020200820828200820208208028008020a08200800020220808a00000200800808028020200200a00820800208820200008800008200000020008008800008200028028220a08800820208200808800000020a20000208020220800200a28828000800000008020220820000008828008a00008a08000020a20800a20808208200000008800200800208200028200200000228800020020200808800208000000820828008220000808008000a00a08820800228020808228008020800200208020000000800220028228800000808000220a00008008008200820a08a00020000820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a20008228000800828008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac
private def pm1 : ℕ := 0x808800020000800a00000820220020000000800000000000020008000a00200208800008800200000000020000000820820000020a08828028000000200800000208000808220000020820200200808000800a00800008028800208200000008800000800828200200008008028000800800000800008200000800808220020808000820000800000008808200020000a00020208000000020020000000008020000020820200220008008000000008000000a00a00000800228200000020008228020200a08000020220208800008000a00000800020008200000020000228220008000000020a00200220800020000000000828200020208000020020020008008020208a00a00808028000800008000008200220000228008200000000000820028000000200000200820208a00000020200008808000000800a00000028020000208220820020020800028008220020000008828008200800008800200020000a00020200a00200020008208000000828008000000000020800200200000200008200000800008020200000000220808020820000a00800000200008000808208020a08008028020820208200000028220808800000020200200000800208200000020800000800008800000200800008008020000220a00208020028200000a00800020000008200008200800008000028000000800228000000000200000820020800008020000000000000a08008008800000000020000220808820008200800808000000200200800028020000800000008820000020000828820200220008020020000020000000008020220008208800000000800200020228800800800000200000808008800008020000800800008220808828020000000008800020228200000a00800000800000000020200800a00200000200820800208800208800200808028008220000208000000000800800800028020000008000200200208000808008800800020008020000808800800020200008008028008220008000000020200800a20820200000008020000020020008008828000000800000008028020000000000208000008800008200a20a00820008000220008820008220000008020000000200000200820000a00200020000220020800800800228000000000000008800a08a00000020a20800200000028000800020008200a00800020808200a00000200800008000000000020000220208820000200200808008000008000008020000220220008008800000020000228808008200000200820200020800800020200a00000028800008020008828008000020200820808008220000a20000000200008008800020000200800008020020208008000020000008000820200000808200008020000800200820000000808220008020200000008800028200200820808000000200200020200a00000800020200000008028000000000a00a00008000220000020800020a20200208000220800000000028228000008000800008a00000800008208800800008008028a00000020800028000800200008000200200028028228200800220000008800a00208020020000208000800200800000000000028000008000000008200800200800000200000228020028000800a08008208000808000820208000200020828000200008000008028020a08020820220000808008808000000200000000020200a00208008000800000000020008a00000800028208220000200000008a20200a00808020020808008800220820800000008008800200a00020220000a00208020008200008800800008020208208008000000808000000200000000008800200220808008000020000800800008200820000000800200800200820020008820000000020000820800a00800028200000208000200a00808020000020a00000008020020000a00808800220020008028008008020008000028028020800a20000208020800008000020820a00020000200800200000000008000200a00000020000008800000000200800a28000008000008220800000000808820008000000a00000828028800200200808208000000000000208000000008800208a20800020020000800800800028008000000208808000020200008820220200000020028000800208008000020800200000000200000808220000020800a00800800220200008000000000020000220008228000000828000020000a08000800008000000020020000220808220000000000a00a20008000020000208008020a20000008028200000a00200808200820800008820020a00000828008000800000a00000000020808000028020020808a00000000000008208800200000200028020200000a00800800000200200808028000800208028000008800000020808020200000008000200a20008200000220200200820000228800808000020008000200020808000820a00000000008200800800800028200008200008000000000020008000000200a28000008000808008020008820008008000008200800808020020000000020008220020008800000000200a00200808000200800020828020000000000820008000200000828000800000028000000a00808a20028220020808008800200a20a08208020208000000020008000820000208000200a20200008020208000008020008000000a00800000020200000800000000a00008208828020a00000800008020020008008020000800008028000208820000800008008220000000028200220000020800000200000020020020800000800800208000200a00020220220208000000200000a00808028020a00000220028200020800020800000000000020808208000800000008008000000208000000800200808008000220200800000020220008a20000008220008000000200000208220800000a00800020020020800208200800200200208808000000000008200008020020008a00028020000808a00000000800000200800000a00000008000008020000a00000200220200000800200020000200000000a00808a00020028000000000808000000000020800220000200228828228800808208000220a00008008028008a20800200008008000800800828220200000200008000800800000808008000800a00020000000000008800000820008000020000a00208228008000800000000820000200000800000020000008200000000a00200a08800000820a00800020228220008020808000200008020008020200808200800028200000008008000020000220008220000000820000200000a08200800228200000808028208000800028020000020000000808200220008008008200220000000008200200200228800008000008808800020000000020000008220008200020000000a08020000028020800008800000000208000828020800800000000220800a00000000020020200008808208a20200800028000800200000028208000000208000220000a00008000000200000008820020800208200820228820008020800000a00800a00008000220800800000000000000800008000a00800008020220200800220020000000008000020000000200800000000800208808008000820000000800000200008200008200820808020008028a00a00800800220000000008020000220000000000200a00000800028020020208800800008220000a00800000200a00028020200800000208808008820000008020200820000800800200000200008028000000a00800828200200808200000200800200200000200200800008828028800208200800208a20208000000008200008828000020200800800800028000000200000020820800000000008000800220020220020008a00000000a20000800020200200000a00008008800000000020228000808000800200820808028808000200000808800028000200800020000220008028808000200800008020008800008200020208020008a00800000000800220020008200000a20008208000800000820000200208800020000800000000000028000000020800220200000000000000020000208808000800200000008220000808000800020220008008000000020008800028020020a00220000200200000020008000a20200200020008800000208828200000008000020008a00000828808008200008820020020a20200200828000000800000000000a20800000020008000000028020208020800208000208820200008028008820800a20020000800000a20800028200008000000020a00208000800000000000028008200020008208800200800200020808000800808000000020020000000000028200800020800000200808020800220000000820820000000008200020228020208808000008000200200000008220200820828000220808800000000020208028008028000800800000208000008200000008020000008000000020808800008008000800820800200020800008008020000a00008800000a00200820028000800208208820200a20000808008000800000220008000200a08200800200000800828008000000000200008200a00200000800008800a00200820000000008828000008000008820020028000008820800028000000820800200200208228028028800800000008200800200000800000a20000028020008000200000000000800008800820020020808000008200000808220820220000200008000000800800208000000a00200828800000020200020008008000a00000000000020800200000000820800000020000800000828808028000208000000008200008000800200000a00028000000220800800020020000800220000020a00000000000000200000a20800208800000008800208000008808808200800008a00020000200800220000028020000000808000020200200028200000000828020220020008a08020000200200800020008a00000a08028000800808820028008020008200008020220000008008220800000a20000008020200008000028220008800020200200008020020008000808800020200200000228800200a00208200800020000200808008000820008800820200800000020828208000000000020028820008020028020200000a28800020200008008000008200200800820000020008208800208000000000000208000208008028008000200000820200000008820000220000200000020220000800000008028020008a08020200800200800800000020808028008000a20008020000200020800808800000020000020800220800200028000020000208000000020020208000008000800a00008020000000208000820000220800800008220820200020800008200000020028228000200800820000800008008800000220808808000028800000200800020000000808000020220800208800028000000200000020020000a08020200800000008020200000200a28008020800208800000200200008220008200200008020808028000a00a20800228000200200000028200000820000000020a00228000020000208000028008200000200000200a00008020008008000800820808200800200808800028020200000800008a20000a00000020020800000820208000000800000000800208000020000200000200820000020a00000800208200008008808000000008808028028a00200020000028020800000000020000800000800200000a00000000228000008a08020228000008008028000000008820020020800000200828228000000000800000a00008000008000200800020000008020a00a08000008020008000020200000000800020008a20200820008200000800008800200000000208800008a00000a00808020820200a08000000820000008820000800000000020028200000220000008020000220808020220808008008000200000200000200020a08000000220200208800000200a00800800028008020200200000000020000800008200800000220020028000800a00800020820800008020220020000000008200a00a08020000008020808220820000000000008000220220008200020020200200808800008000008808820000a00200820020200800200000008008020800000808208220000828008200800a00200000200800800008820228800808000000008200208820000000200a00020000008800200020000028220008808000220220800000800008800200020800000000a00000020200820008020028008a00a00020000000820008000828208200000a00008000000a08008820028000800020020200000200800820000000200028000000220a00800008000820200020000028020008808800020220008028020228000800008000008000a00000800000a00000800008000a00008000000000020200000820000200008a20000020800008228828000800000000808008000008208000000020208800800008a00008228028020000000800808020000800828000200820208200008208000000000020208000000a08020008200000820000008a20200008020020200a00800820200020008200808200a00a00200828008800000020020028020800000000008800200800828000000800820028008a20208220800200020800200000020000808220828000800200a20000200800000808800000820000008020200000208200000028220808800020020000000020800000220008028820000200800220000200000808008000200000000808020000000808228000000200200020008200000008a20000200800800220820228000000008000020820808000000220820200000008200800008828028028200000a00028000000000020008020020200208000008000800208820008000008000820200a00008020800000000200008000020820000a00008008200800a00008000800000000800228800800800020220000000a00000008a20000828008200000000020000020200808000808008020008a08800200800200000820008000200028808200000808a08820020820008800008000820200a08000008000200820028020020008800808200000000000000020200a00a20000208000808a08000008a00000020828200200800200008020800800220008208200808000000020020008020000220200000208800220800200000000200020008820820008800a00208020000220208220000020000800200008000820008020820200800000a28828220000800000820020200000000020008a20808000000028000a00000000008000008020008200000a08000000008800800200008000000000a00820000200200000028000220008008000000020200000000020020000020008020000000200008008a00800220028000800800208000008220200020000200000808220000008000808800028000220808808000020a00a08020000028800000a20828000820a00008020200000008020820008800008000008000020008220008200220000228000000a00800000828000000a00020028008800008008000020220000028000200200200808008028800000000000020220808200000200000008008800200800200808000220020000000000028000000800808200200000828000020200800200820200200008020008020200a00228020000800800228800020820208800000020220008808020000820800228000000820200000000028020800808000000000000028000020800200000000208820a00a00000200200000008000200020808008000028200008800828008220000208000020000808220000008000200028808028000800000020020a00000028000200820000000008008820208020028200000000800800200200208028820000200200200820020000800a00820008000000820000000000a00a00000008000a00020800000200800208008200220800020008220000a00000000020000000808000200a00208800020008820208208020008200a00200000028000000a20808000000008000808020a00800808028000800008208820000000200000828208000000208000008800200000008200200808008000220020008020000200000800220020000020000a00020020000008020028000220200208008000a20000200000000020000208008020820808200828020800000200028000000800800000228020008028828008800000200000000020000200020220020808800800000800208200020000800000800000200800a08000000008020000028008208200008a00000028a00000800000000020800020008220200800008828020000a00000808208800a08200000000200000020800200200a00800000008200000800820000220808a00800220800808020028020000000000000208000800a08020228800000028800200820a00800028000800200020808000020000800000220200200200800008a00200208800028020200808000000000208828800208020200000000000820000800020020200000028008220800800000808200a00000000008200800008a00020200820000008008000220008208000028a00808a20020020000008020000220820a00200000000800200028008020800208a00020028020000020020008a20a00208000028200808800000008020000200800200000a00028000028000200000800008000208000820020020200000808200800800828020028000800220800228200000008800000020800008008000200000a00808208000008800000008a00200020820008a00208228020000020200200000000000000a28800020020000028820220200200800028020020800000000200200000008000208800800a20008008020200220008020200008820008000200a00000020208200000828808200000808000800000800008808000000000200a00000000200200800020228020000220008000800208208828000000000200020208020800000000220800008000800200820a00020028000020a00200808008000000a00800000200000000800008200000208820000820000800020220000008028008208820000a00020000200000800008020200800200808000820200008000220000000820000008800200800000200220008020020008800808828008028200000800820000220800008800220820a08000820220000a00a08000008000800a00000000820200808808000820000008008028a00208a00000200200800008800200220000000020200200200000820020820008008000000a00208000008208000008028000008020a00800020000220800220000200020000200008208000a00008000008820000800020000a20000808800208200808000020000a00008000808028000008020000000800208000028220800800020800000000008a00800020800008808028000000000808000000a20a08800800000220800020000000800200020000200200000220820208000008008020028800208800008200200200a08000000820800220028208200808000008000000000208000008a00a00200800208020208000800020020200020008008820a00020020028200200020000020000008800000000220200228000000000000800020220800008208800220220008008820000020000808028008000a00a20808008000000020000000800a00200800208200800008820028000200008000220200000828000000a20008220000000820800220808000020000008008020a20200200828020800800000028200020800008800008220000800000200200808800000008020008200808028000008800000000800800208000008200200820028200000808200000228020208008020208000208200000000820800820000200220000000808020a00800008800020800800200008000820000000000020200000000020208200000008008000a00008a00008220020000220008220020808008820220800a00800000000820000200000008800000820808008200200828020028800008220000000020000808800200000008220020028200000008020000000008800800200220000020800008020a00028000028a00800000000228200000800000020a00a00220000208800800800008208800808000820200020200800828008200208200020028000200200020000200000828808200000808000800200000000220000020800a00200800000800008828000200820200828008028000008820828228020000020800000a20200220000020000800008820208800200800000020200200800008000800800a08028020020a00200028200200800a00800220a00008000000200800200020000020020200000800008820000800828008000208028000020020200000820028200000a08008020800000020028200000800000820220020200008000020220208000828000a20008200028000a20800800008008200800800008020a20800000008000200a00008008000020000a00800228200200000008008a00000a00000020020800200020200000008000000200000000200008000000000a28020208820000808800000a00208808000000220000220000000000008a00808200200008228000000800a08000808020000000020820000000a00808020200000008000800008020208a08028000800000000028200000800208800020820200028008008800200800008200000800200020008000008808020008200a08220000028820000000008020000800008000020000800000028000200000800808228000000008020008200000028008008000800820020000800000020808008220008828800000200808000800200800200800820020820008a08020200800200800008000000800008008008200200a00808008020808008008220220000020800228200a00808000020000208800000008000200028020008000800a28000028200200220028020200008000008200220208020020000800000220008028800808800000020820008028020000200200208000000800a00820020200220008000000200800200200020208000a00020020220800200808000008820200008000200800008220028008820000000020200000800000008000200000008008220200000200000028800208008800008220200000000200a00008208000028200000800020008000808a08800020000200200020000000a00a20828008020000208800220020200800828000820808a
private def blkCnt128 : ℕ := 0x2f832f2f2ed32e7c2e282dd12d792d222cc62c6b2c122bbc2b662b0d2ab22a5e2a0929b22959290328b0285427fc27a7274e26f3269e264d25ec2592253d24df248d243723dc237f232822c3226c221721b62164210520ab20551ffb1fa71f491eeb1e901e351de11d7e1d291ccb1c711c161bb71b571afa1aa41a4e19ec198e193518db187e182317ce1773171416b6164f15f01590153814db1477142013bb135c12fa129f124611e7118f112710c0106510020fa60f440ee00e840e230db80d560cf20c950c340bc80b660b020aa50a3a09d5096d0908089d083e07d2076c07020691062c05bd055204e6047604040394032102ad023401b7013500ac0000
private def pTable : ℕ := 0x7c37bb7b579f79d78d78b77977376d76175775575174f74b74573772771f7137096fd6fb6f76f16df6d96d36cd6c56bb6b96ad6a36a169d68568367f67966565b65565364d64964764163d62f62b62361f61761160d6075fb5f35e75db5d55d15cf5cb5c95bf5b35ad5ab5a759f59959559358f58157756555d55755152f52952751b51751551150b5095034ff4fd4eb4e14d54cf4cd4c74c14bd4b14a94a349d49348b48147f46946345d45544f44944544343f42d42742541b41940f4094073fd3fb3f53f13e53df3d73d13cb3c73b93b33ad3a93a139738f38b37737337136d35f35b35935534733d33b33733532b32931d3133053012f92f52ef2e72e32dd2d72cf2c52bd2b32ab2a52a129529328d28728328127726b26926525f25925725124b24123b23923322d22321d20b2091fd1f71f31eb1e71df1d31cf1cd1c91c11bb1b71b11af1a51a319919118d18517f17b17516f16716115d15b15114b13d13913713312511b11911510f10d1071010fb0f10ef0e90e50e30df0d30c70c50c10bf0b50b30ad0a70a309d09709508b08908307f07106d06b06706506105905304f04904704303d03b03502f02b02902501f01d01701301100d00b007005003002000
private def pLookup (n : ℕ) : ℕ := (pTable >>> (12 * n)) &&& 4095
private def hiTri : ℕ := 0x900b04e02101820300a04640003c130400b8086888b04806188210300048302028a050328084400118982007402202118600042102009412900c09c228600320c050002440181870003239100027408c809e02311180104448214112a4400d04180498006402c0200410160858084a09200073010281d2100c20441101808021044280c0c0c4004009001082041c00801326a400f2008001e0048148002c20520111040204251100224064040042224150402b01020225000080720032011001490000c409000186202151a80860204842a168040000141201002e890004e04004c43028016000236204042010020a0b0004a30801030860c54308488012807004110444800c200804b848028a0c022308212440b00020208222240828120620a800480101000a880002080193001100244020e2415841a8240288080c200280022044408608641904440102081806000040449002160000a81a000c482300085451082086948080080824008020a01b804400108018845002427023480e0090a82500a848b0802002200060870000439000201488042010006601c8164150102c001008c08618000002403020a00030082002089820025d6001a09401020060020081206408218100250004a3044121806040c80528402262208988410a40c00050420404e012800800a020000050002818010914a401803a000024d20210960004804000020420214190524068200023050070020840908da812023801032a420464d80001045404802420807408020241303448280900218448520440a2930000508008a0020008000000403800094d75200c10006220090618080c01220b2000000a802410881a00a101002680081018001018122508060a40012800046200c201428440308810010400e020009806a01009005010408c1c800544040020018150400a00020091320101022008a29405224000026649904600841800094002000a00162000084021002571000508d450182c2805400641488a288000105200141010528220cca000028a0a0a100e2202024001400d000808040c00a0414c0402008010803d010800204d00090000208214010000c02c0000005048004810200002040001a01288294000010830800292844001902004c030460c41c2002a80012c0004004000f04060040448000088c10180820a212a0008901001604004492008020b20c02820000122021123000400c0384108400500820482004002400048148809088c20014000000541300003433008903201011400b0042041002498112048010108904460200080220204002000b8201001410122c0804a1010052400140140280910a101050804400020c00c004004215000400101451060800d04241200000406082000a20004201100d90380230160004c0000048000000008a2002000c0120042820c0450410a02842006208801a04a005101410040804008840508010000080800200000100280a2214100300001001418108584080200840104041200001800308000104200c0112820400c01404404206288048004400000084440400002010260000081040080090004610100300060000900200240a38620c09e1202248000041884202004001004840008001006060800050204040001248000000220402608200a030021020000032008140000800003000a804100c204900402a0080c010804c0020650008400880101280c9302220a0010068000508808c1800840a00520242048000a8008040012020100450280001a042880000001004600800080c00c0200050000080a0000060020a9010840680101000000880001a050068040084040236500400445010000400020c00800012802022000534080800100081421040008001c04200400000a200108442800286100104122024a00000400281204214020900026080080a1004700104182e401040040900001a041400014280004008004000a02006074003002004800002000a800004000000451001101000082300001800014200a010084000850100021005200212001a0800040400098501008004c0082003004100100000020002050500a8004000004000118011022000804000300080801040600000004000009014008010800440800682000043000108000425250000050208800a0260000b200001200220014800010400002800200010100021080800004040081800000c030020400040820004010019000040000848004200114022012001804091210010600100000008000080203200200a001001040010910001240a00000008048404010000800c8400100040400390008000242100a411009220809001c0000400040100220010002000020500080100400448400208200120208000002004420880300010041000003104200802070001080210410000482000080800000104400000200c010010a4302000209004001400001800000008014001000040000002000008202040318022400014000012004108000100048001200000a04020108142488000211000a100081000828000080040000260002000000040300050000101000e208015000018020000020100220000880000006101000280002200250420404001481004100000480000000040002204022000011020000a0000000000060c09000040000005040025040000008004001290000004460020010003040006010010110002408020000c0000840002468018a0421200000800218088840000044a004400032010208000000004020000000004260040240000004450040300002040480088808408000000028000a0000402800409000000008400000200012040020140200220800001004208000010000200064000000000024204420080800881040000000c000008080138520002000110006200020800800101000020200000600020004002022080800000018c0001800400000400a4100001c30001c00003008080060140400001000244005000000000881080a0803000021008010000004800840000080000800200081800088000204000400100842100148000000000000040000040020011000120300804504000890090a08140200800800020050008000c42000000000200800008100001000008200040000000910000880000000000001000000008000000252c009000042000020042001420000000c0004000010c00010000000040000010000000010000008c3020040082010200100000001000104004088110000080008000000140100200002008084030000002001000002010000000004040000080000400201000000000100006000840004000000205040040140410010000000200008200001100004104101008000020818000404208008009000001000002001000000180008000800000000800200c002000001082100000000100000000400080809400001000420040002000000400000000100028000000400800200000030010080008010000030800001000000800000400000040100000082000100004000100000000800020000680000010000000800000000020001000008002024000400010a8024020001010000010040000002800000000040403000000800200000140100004000000008008000040000000000101802006000100000000020000400009000021080820000000010000000000000200000000000001040001010000000020000800008000000040000800000000010000400014000200000000000240000000004000080000800000000004000020002a0000000000006004000042008090000800040005200a00010100110000002020100211000800000000020040000008000040000000000000008000800000000400400800008020000000000000000008040000001008000000000004000020005080000000010000100400004000000000000000000800000100800801000028000000000000100002002000000000000000200200000000000404000000801000000000c0000000000000004000080001000000000000020000040008000100000000180100020000000000000000000100000000000002000000400000000000000100000000000000040008000000000000000800004000040000220000040100000000100000004020000000000110800002000000001000000002000000000000000040008000001000000000040000800100000022000000000000000000000001000000100002820220001080208010100000000200020000000800000001000400000000200000000000010000000204000000000010000000010000010100000000008100000000000000008000000000200000000002000020000000000000400000300000000800002008801080000000000000000000040000010000400280000000000000000040000000200000000010000000000000000002220400000000020000008000000050000000000000000008000040000001000000200000000000800800000800000000000000000000000000002000804000000000004000000020001a8000004000000000000000000010810000100000000000000000000020400002000000000000000000000000000000000000000100000000002000000000000000000000800000000000000100000000000000040000000000101800000000000000040020800000000000000000000200000080400000000008001000002000000010040080800000008000020000000000000000020000000000400000000000000004000000000400002000000000001800000000100000000000000000000000000800000000000000000000000000010200004000040000000000000000000000002000100000000005000200080000000040000002000000000000000000000000000000004000000000000000000000000000000000000000000001000004000000000000080040080000000000000000001000000200000000000000000000000000000000000000000000000000000000020000000000000000012000000000000000080002000800000000010000000000008000000000000000000000080000000000000000010000004000000000000100000000020000000000000000000080000000000000200000000000000000100800000000000000000000000040000000000000000010000000000001000000000000000000800000000000000000000000800000800000000000000000000000000000000000000000000000000000004000000000002000000000000000000000000204000020000000000000000000000000000000000000000100000000000000000000002000000000000000000000000000000000000000000000002000100000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000040000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000040000000000200000000001000000000800000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def tri (n : ℕ) : ℕ := n * (n - 1) / 2

private lemma tri_lt_step {n : ℕ} (hn : 1 ≤ n) : tri n + n = tri (n + 1) := by
  unfold tri
  have h1 : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (n - 1), by rw [hk]; ring⟩
    · exact ⟨n * k, by rw [show n - 1 = 2 * k by omega]; ring⟩
  have h2 : 2 ∣ (n + 1) * n := by
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨(n + 1) * k, by rw [hk]; ring⟩
    · exact ⟨(k + 1) * n, by rw [show n + 1 = 2 * (k + 1) by omega]; ring⟩
  have hm1 := Nat.mul_div_cancel' h1
  have hm2 := Nat.mul_div_cancel' h2
  have hmul : (n + 1) * n = n * (n - 1) + 2 * n := by
    cases n with
    | zero => omega
    | succ m => simp; ring
  rw [show n + 1 - 1 = n by omega]
  omega

private lemma tri_mono {a b : ℕ} (hab : a ≤ b) : tri a ≤ tri b :=
  Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.sub_le_sub_right hab 1))

private lemma tri_inj {n1 r1 n2 r2 : ℕ} (h1 : 1 ≤ n1) (hr1 : r1 < n1)
    (h2 : 1 ≤ n2) (hr2 : r2 < n2) (heq : tri n1 + r1 = tri n2 + r2) :
    n1 = n2 ∧ r1 = r2 := by
  by_contra hne
  rcases lt_trichotomy n1 n2 with hlt | rfl | hgt
  · have : tri n1 + r1 < tri (n1 + 1) := by rw [← tri_lt_step h1]; omega
    have : tri (n1 + 1) ≤ tri n2 := tri_mono (by omega)
    omega
  · exact hne ⟨rfl, by omega⟩
  · have : tri n2 + r2 < tri (n2 + 1) := by rw [← tri_lt_step h2]; omega
    have : tri (n2 + 1) ≤ tri n1 := tri_mono (by omega)
    omega

private lemma testBit_or_one_shift {m a b : ℕ} (h : (m ||| (1 <<< a)).testBit b = true) :
    m.testBit b = true ∨ b = a := by
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with hm | hb
  · exact Or.inl hm
  · rw [Nat.testBit_shiftLeft] at hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have h0 : b - a = 0 := by
      cases hd : b - a with
      | zero => rfl
      | succ z =>
        rw [hd] at hb
        have := hb.2
        simp [Nat.testBit_succ] at this
    exact Or.inr (by omega)

-- 1. Verify pTable (primes 1..300) using pm0 (since p_299 = 1987 < 2048 < 65536)
private def checkPTable (pm : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | rem + 1, x, idx =>
    if idx == 300 then true
    else if pm.testBit x then
      (pLookup (idx + 1) == x) && checkPTable pm rem (x + 1) (idx + 1)
    else checkPTable pm rem (x + 1) idx

private lemma checkPTable_sound :
    ∀ (rem x : ℕ), x + rem ≤ M →
      checkPTable primeMask rem x (Nat.count Nat.Prime x) = true →
      ∀ n, Nat.count Nat.Prime x < n → n ≤ min 300 (Nat.count Nat.Prime (x + rem)) →
        pLookup n = Nat.nth Nat.Prime (n - 1)
  | 0, x, _, _, n, h1, h2 => by simp at h2; omega
  | rem + 1, x, hbd, hc, n, h1, h2 => by
    simp only [checkPTable] at hc
    split_ifs at hc with hdone htb
    · have : Nat.count Nat.Prime x = 300 := beq_iff_eq.mp hdone; omega
    · simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have hxp : x.Prime := (primeMask_spec (by omega)).mp htb
      have hcs : Nat.count Nat.Prime (x + 1) = Nat.count Nat.Prime x + 1 := by
        rw [Nat.count_succ, if_pos hxp]
      have hc2 := hc.2
      rw [← hcs] at hc2
      rcases eq_or_lt_of_le (show Nat.count Nat.Prime x + 1 ≤ n by omega) with heq | hgt
      · rw [← heq, hc.1, show Nat.count Nat.Prime x + 1 - 1 = Nat.count Nat.Prime x by omega,
          Nat.nth_count hxp]
      · exact checkPTable_sound rem (x + 1) (by omega) hc2 n (by rw [hcs]; omega)
          (by rw [show x + 1 + rem = x + (rem + 1) by omega]; exact h2)
    · have hxnp : ¬ x.Prime := fun hp => htb ((primeMask_spec (by omega)).mpr hp)
      have hcs : Nat.count Nat.Prime (x + 1) = Nat.count Nat.Prime x := by
        rw [Nat.count_succ, if_neg hxnp, add_zero]
      rw [← hcs] at hc
      exact checkPTable_sound rem (x + 1) (by omega) hc n (by rw [hcs]; exact h1)
        (by rw [show x + 1 + rem = x + (rem + 1) by omega]; exact h2)

-- 2. Verify blkCnt128 on pm0 (blocks 0..63) and pm1 (blocks 64..127)
private def checkBlkCnt (bc : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool × ℕ
  | 0, _, _, cnt => (true, cnt)
  | k + 1, srem, b, cnt =>
    let word := srem &&& mask1024
    if ((bc >>> (16 * b)) &&& 65535) == cnt then
      checkBlkCnt bc k (srem >>> 1024) (b + 1) (cnt + pop1024 word)
    else (false, 0)

private lemma testBit_mask65536 {i : ℕ} (hi : i < 65536) : mask65536.testBit i = true := by
  unfold mask65536; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true hi]

private lemma testBit_mask1024_false {i : ℕ} (hi : ¬ i < 1024) : mask1024.testBit i = false := by
  unfold mask1024; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_false hi]

private lemma shiftRight_65536 (pm base : ℕ) : (pm >>> base) >>> 65536 = pm >>> (base + 65536) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, ← pow_add]

private lemma and_mask1024_self (w : ℕ) : (w &&& mask1024) &&& ((1 <<< 1024) - 1) = w &&& mask1024 := by
  show (w &&& mask1024) &&& mask1024 = w &&& mask1024
  rw [Nat.and_assoc, Nat.and_self]

private lemma checkBlkCnt_sound {bc pm : ℕ}
    (hblk : ∀ base, base + 1024 ≤ M →
      Nat.count Nat.Prime (base + 1024) = Nat.count Nat.Prime base + pop1024 ((pm >>> base) &&& mask1024))
    (k : ℕ) :
    ∀ (srem b : ℕ),
      (b + k) * 1024 ≤ M →
      (∀ i < k * 1024, srem.testBit i = pm.testBit (b * 1024 + i)) →
      (checkBlkCnt bc k srem b (Nat.count Nat.Prime (b * 1024))).1 = true →
        (checkBlkCnt bc k srem b (Nat.count Nat.Prime (b * 1024))).2 = Nat.count Nat.Prime ((b + k) * 1024) ∧
        ∀ j, b ≤ j → j < b + k → ((bc >>> (16 * j)) &&& 65535) = Nat.count Nat.Prime (j * 1024) := by
  induction k with
  | zero =>
    intro srem b _ _ _
    exact ⟨rfl, fun _ h1 h2 => by omega⟩
  | succ k ih =>
    intro srem b hbd hagree hc
    have hweq : srem &&& mask1024 = (pm >>> (b * 1024)) &&& mask1024 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight]
      by_cases hi : i < 1024
      · rw [hagree i (by omega)]
      · simp [testBit_mask1024_false hi]
    have hstep : checkBlkCnt bc (k + 1) srem b (Nat.count Nat.Prime (b * 1024)) =
        if ((bc >>> (16 * b)) &&& 65535 == Nat.count Nat.Prime (b * 1024)) = true then
          checkBlkCnt bc k (srem >>> 1024) (b + 1)
            (Nat.count Nat.Prime (b * 1024) + pop1024 (srem &&& mask1024))
        else (false, 0) := rfl
    rw [hstep, hweq] at hc ⊢
    by_cases heq : ((bc >>> (16 * b)) &&& 65535 == Nat.count Nat.Prime (b * 1024)) = true
    · rw [if_pos heq] at hc ⊢
      have hcnt : Nat.count Nat.Prime (b * 1024) + pop1024 ((pm >>> (b * 1024)) &&& mask1024) =
          Nat.count Nat.Prime ((b + 1) * 1024) := by
        rw [show (b + 1) * 1024 = b * 1024 + 1024 by omega]
        exact (hblk (b * 1024) (by omega)).symm
      have hagree' : ∀ i < k * 1024, (srem >>> 1024).testBit i = pm.testBit ((b + 1) * 1024 + i) := by
        intro i hi
        rw [Nat.testBit_shiftRight, hagree (1024 + i) (by omega),
          show (b + 1) * 1024 + i = b * 1024 + (1024 + i) by omega]
      rw [hcnt] at hc ⊢
      obtain ⟨hend, hrest⟩ := ih (srem >>> 1024) (b + 1) (by rw [show b + 1 + k = b + (k + 1) by ring]; exact hbd) hagree' hc
      refine ⟨by rw [hend, show b + 1 + k = b + (k + 1) by omega], fun j hj1 hj2 => ?_⟩
      rcases eq_or_lt_of_le hj1 with rfl | hgt
      · exact beq_iff_eq.mp heq
      · exact hrest j (by omega) (by omega)
    · rw [if_neg heq] at hc; cases hc

-- O(1) primeCounting lookup for x < 131072 using pm0, pm1, blkCnt128
private def lowPi (x : ℕ) : ℕ :=
  let b := x >>> 10
  let off := x &&& 1023
  let cnt := (blkCnt128 >>> (16 * b)) &&& 65535
  let word := if b < 64 then (pm0 >>> (b * 1024)) &&& mask1024
              else (pm1 >>> ((b - 64) * 1024)) &&& mask1024
  cnt + pop1024 (word &&& ((1 <<< (off + 1)) - 1))

set_option maxRecDepth 8192 in
private lemma lowPi_eq
    (hpm0 : primeMask &&& mask65536 = pm0)
    (hpm1 : (primeMask >>> 65536) &&& mask65536 = pm1)
    (hbc : ∀ b < 128, ((blkCnt128 >>> (16 * b)) &&& 65535) = Nat.count Nat.Prime (b * 1024))
    {x : ℕ} (hx : x < 131072) : lowPi x = Nat.primeCounting x := by
  unfold lowPi
  dsimp only
  set b := x >>> 10
  set off := x &&& 1023
  have hx_eq : b * 1024 + off = x := by
    dsimp only [b, off]
    rw [Nat.shiftRight_eq_div_pow, show (1023 : ℕ) = 2 ^ 10 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (1024 : ℕ) = 2 ^ 10 by rfl, mul_comm]
    exact Nat.div_add_mod x (2 ^ 10)
  have hoff : off < 1024 := by
    dsimp only [off]; rw [show (1023 : ℕ) = 2 ^ 10 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by omega)
  have hb : b < 128 := by omega
  have hword : (if b < 64 then (pm0 >>> (b * 1024)) &&& mask1024
                else (pm1 >>> ((b - 64) * 1024)) &&& mask1024) =
      (primeMask >>> (b * 1024)) &&& mask1024 := by
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < 1024
    · split_ifs with hb64
      · rw [← hpm0, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_and,
          Nat.testBit_and, Nat.testBit_shiftRight]
        have hm : mask65536.testBit (b * 1024 + i) = true := by
          unfold mask65536; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
          exact decide_eq_true (by omega)
        rw [hm, Bool.and_true]
      · rw [← hpm1, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_and,
          Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftRight]
        have hm : mask65536.testBit ((b - 64) * 1024 + i) = true := by
          unfold mask65536; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
          exact decide_eq_true (by omega)
        rw [hm, Bool.and_true, show 65536 + ((b - 64) * 1024 + i) = b * 1024 + i by omega]
    · have hm : mask1024.testBit i = false := by
        unfold mask1024; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
        exact decide_eq_false hi
      split_ifs <;> simp [Nat.testBit_and, hm]
  rw [hbc b hb, hword]
  have hM : M = 720896 := rfl
  have hc := count_primes_add_block (base := b * 1024) (off := off + 1) (by omega) (by omega)
  rw [show Nat.primeCounting x = Nat.count Nat.Prime (b * 1024 + (off + 1)) by
    show Nat.count Nat.Prime (x + 1) = _
    rw [← hx_eq, add_assoc]]
  exact hc.symm

-- 3. Sweep high witnesses (x >= 131072, only 3370 pairs!) in one pass over primeMask
private def WitOk (n r : ℕ) : Prop :=
  ∃ k, 1 ≤ k ∧ k ≤ 2 * Nat.nth Nat.Prime (n - 1) ∧ Nat.primeCounting (k * n) % n = r

private def TriOk (hm : ℕ) : Prop :=
  ∀ n r, 1 ≤ n → n ≤ 300 → r < n → hm.testBit (tri n + r) = true → WitOk n r

private def runHiBlock (word base cnt : ℕ) :
    ℕ → ℕ → ℕ → List (ℕ × ℕ) → ℕ → Bool × ℕ × ℕ × List (ℕ × ℕ) × ℕ
  | 0, rem, pk, rest, hm => (true, rem, pk, rest, hm)
  | fuel + 1, 0, _, [], hm => (true, 0, 0, [], hm)
  | fuel + 1, 0, _, (len, pk) :: rest, hm => runHiBlock word base cnt fuel len pk rest hm
  | fuel + 1, rem + 1, pk, rest, hm =>
    let item := pk &&& ((1 <<< 29) - 1)
    let x := item &&& 1048575
    let n := item >>> 20
    if x < base + 1024 then
      let off := x - base
      let c := cnt + pop1024 (word &&& ((1 <<< (off + 1)) - 1))
      if base ≤ x && 1 ≤ n && n ≤ 300 && 0 < x && x % n == 0 && x ≤ 2 * n * pLookup n then
        runHiBlock word base cnt fuel rem (pk >>> 29) rest (hm ||| (1 <<< (tri n + c % n)))
      else (false, 0, 0, [], 0)
    else (true, rem + 1, pk, rest, hm)

private lemma runHiBlock_sound {base : ℕ} (hbd : base + 1024 ≤ M)
    (hpTab : ∀ n, 1 ≤ n → n ≤ 300 → pLookup n = Nat.nth Nat.Prime (n - 1)) :
    ∀ (fuel rem pk : ℕ) (rest : List (ℕ × ℕ)) (hm : ℕ),
      TriOk hm →
      (runHiBlock ((primeMask >>> base) &&& mask1024) base (Nat.count Nat.Prime base)
        fuel rem pk rest hm).1 = true →
      TriOk (runHiBlock ((primeMask >>> base) &&& mask1024) base (Nat.count Nat.Prime base)
        fuel rem pk rest hm).2.2.2.2
  | 0, _, _, _, _, hhm, _ => hhm
  | _ + 1, 0, _, [], _, hhm, _ => hhm
  | fuel + 1, 0, _, (len, pk') :: rest, hm, hhm, hc =>
    runHiBlock_sound hbd hpTab fuel len pk' rest hm hhm hc
  | fuel + 1, rem + 1, pk, rest, hm, hhm, hc => by
    dsimp only [runHiBlock] at hc ⊢
    set item := pk &&& ((1 <<< 29) - 1)
    set x := item &&& 1048575
    set n := item >>> 20
    by_cases hlt : x < base + 1024
    · rw [if_pos hlt] at hc ⊢
      set off := x - base
      set c := Nat.count Nat.Prime base +
        pop1024 (((primeMask >>> base) &&& mask1024) &&& ((1 <<< (off + 1)) - 1))
      by_cases hok : (base ≤ x && 1 ≤ n && n ≤ 300 && 0 < x && x % n == 0 && x ≤ 2 * n * pLookup n) = true
      · rw [if_pos hok] at hc ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
        obtain ⟨⟨⟨⟨⟨hxge, hn1⟩, hn300⟩, hxpos⟩, hxdvd⟩, hxle⟩ := hok
        have hc_eq : c = Nat.primeCounting x := by
          have h1 := count_primes_add_block (base := base) (off := off + 1) (by omega) (by omega)
          show _ = Nat.count Nat.Prime (x + 1)
          rw [show base + (off + 1) = x + 1 by omega] at h1
          exact h1.symm
        have hhm' : TriOk (hm ||| (1 <<< (tri n + c % n))) := by
          intro n' r' hn'1 hn'300 hr' htb
          rcases testBit_or_one_shift htb with hold | hidx
          · exact hhm n' r' hn'1 hn'300 hr' hold
          · obtain ⟨hn_eq, hr_eq⟩ := tri_inj hn'1 hr' hn1 (Nat.mod_lt _ (by omega)) hidx
            rw [hn_eq, hr_eq]
            have hkn : x / n * n = x := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hxdvd)
            refine ⟨x / n, ?_, ?_, ?_⟩
            · exact Nat.div_pos (Nat.le_of_dvd hxpos (Nat.dvd_of_mod_eq_zero hxdvd)) (by omega)
            · rw [hpTab n hn1 hn300] at hxle
              have : x / n * n ≤ 2 * Nat.nth Nat.Prime (n - 1) * n := by rw [hkn]; linarith
              exact Nat.le_of_mul_le_mul_right this (by omega)
            · rw [hkn, ← hc_eq]
        exact runHiBlock_sound hbd hpTab fuel rem (pk >>> 29) rest _ hhm' hc
      · rw [if_neg hok] at hc; cases hc
    · rw [if_neg hlt] at hc ⊢; exact hhm

private def sweepHiInner (fuel : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → ℕ → Bool × ℕ × ℕ × ℕ × List (ℕ × ℕ) × ℕ
  | 0, _, _, cnt, rem, pk, rest, hm => (true, cnt, rem, pk, rest, hm)
  | k + 1, srem, base, cnt, rem, pk, rest, hm =>
    let word := srem &&& mask1024
    let r := runHiBlock word base cnt fuel rem pk rest hm
    if r.1 then
      sweepHiInner fuel k (srem >>> 1024) (base + 1024) (cnt + pop1024 word)
        r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2
    else (false, 0, 0, 0, [], 0)

private lemma sweepHiInner_sound {pm fuel : ℕ}
    (hblk : ∀ base, base + 1024 ≤ M →
      Nat.count Nat.Prime (base + 1024) = Nat.count Nat.Prime base + pop1024 ((pm >>> base) &&& mask1024))
    (hrun : ∀ base rem pk rest hm, base + 1024 ≤ M → TriOk hm →
      (runHiBlock ((pm >>> base) &&& mask1024) base (Nat.count Nat.Prime base) fuel rem pk rest hm).1 = true →
      TriOk (runHiBlock ((pm >>> base) &&& mask1024) base (Nat.count Nat.Prime base) fuel rem pk rest hm).2.2.2.2)
    (k : ℕ) :
    ∀ (srem base rem pk : ℕ) (rest : List (ℕ × ℕ)) (hm : ℕ),
      base + k * 1024 ≤ M →
      (∀ i < k * 1024, srem.testBit i = pm.testBit (base + i)) →
      TriOk hm →
      (sweepHiInner fuel k srem base (Nat.count Nat.Prime base) rem pk rest hm).1 = true →
        (sweepHiInner fuel k srem base (Nat.count Nat.Prime base) rem pk rest hm).2.1 =
          Nat.count Nat.Prime (base + k * 1024) ∧
        TriOk (sweepHiInner fuel k srem base (Nat.count Nat.Prime base) rem pk rest hm).2.2.2.2.2 := by
  induction k with
  | zero =>
    intro srem base rem pk rest hm _ _ hhm _
    exact ⟨by simp [sweepHiInner], hhm⟩
  | succ k ih =>
    intro srem base rem pk rest hm hbd hagree hhm hc
    have hweq : srem &&& mask1024 = (pm >>> base) &&& mask1024 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight]
      by_cases hi : i < 1024
      · rw [hagree i (by omega)]
      · simp [testBit_mask1024_false hi]
    have hstep : sweepHiInner fuel (k + 1) srem base (Nat.count Nat.Prime base) rem pk rest hm =
        let word := srem &&& mask1024
        let r := runHiBlock word base (Nat.count Nat.Prime base) fuel rem pk rest hm
        if r.1 = true then
          sweepHiInner fuel k (srem >>> 1024) (base + 1024)
            (Nat.count Nat.Prime base + pop1024 word) r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2
        else (false, 0, 0, 0, [], 0) := rfl
    rw [hstep] at hc ⊢
    dsimp only at hc ⊢
    rw [hweq] at hc ⊢
    set rb := runHiBlock ((pm >>> base) &&& mask1024) base (Nat.count Nat.Prime base) fuel rem pk rest hm
    by_cases h1 : rb.1 = true
    · rw [if_pos h1] at hc ⊢
      have hhm1 : TriOk rb.2.2.2.2 := hrun base rem pk rest hm (by omega) hhm h1
      have hcnt : Nat.count Nat.Prime base + pop1024 ((pm >>> base) &&& mask1024) =
          Nat.count Nat.Prime (base + 1024) := (hblk base (by omega)).symm
      have hagree' : ∀ i < k * 1024, (srem >>> 1024).testBit i = pm.testBit (base + 1024 + i) := by
        intro i hi; rw [Nat.testBit_shiftRight, hagree (1024 + i) (by omega), add_assoc]
      rw [hcnt] at hc ⊢
      obtain ⟨hend, hhm2⟩ := ih (srem >>> 1024) (base + 1024)
        rb.2.1 rb.2.2.1 rb.2.2.2.1 rb.2.2.2.2 (by omega) hagree' hhm1 hc
      exact ⟨by rw [hend, show base + 1024 + k * 1024 = base + (k + 1) * 1024 by omega], hhm2⟩
    · rw [if_neg h1] at hc; cases hc

private def sweepHiOuter (fuel nIn : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → ℕ → Bool × ℕ
  | 0, _, _, _, _, _, _, hm => (true, hm)
  | s + 1, srem, base, cnt, rem, pk, rest, hm =>
    let sword := srem &&& mask65536
    let r := sweepHiInner fuel nIn sword base cnt rem pk rest hm
    if r.1 then
      sweepHiOuter fuel nIn s (srem >>> 65536) (base + 65536) r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2
    else (false, 0)

private lemma sweepHiOuter_sound {pm fuel nIn : ℕ} (hnIn : nIn = 64)
    (hblk : ∀ base, base + 1024 ≤ M →
      Nat.count Nat.Prime (base + 1024) = Nat.count Nat.Prime base + pop1024 ((pm >>> base) &&& mask1024))
    (hrun : ∀ base rem pk rest hm, base + 1024 ≤ M → TriOk hm →
      (runHiBlock ((pm >>> base) &&& mask1024) base (Nat.count Nat.Prime base) fuel rem pk rest hm).1 = true →
      TriOk (runHiBlock ((pm >>> base) &&& mask1024) base (Nat.count Nat.Prime base) fuel rem pk rest hm).2.2.2.2)
    (s : ℕ) :
    ∀ (base rem pk : ℕ) (rest : List (ℕ × ℕ)) (hm : ℕ),
      base + s * 65536 ≤ M →
      TriOk hm →
      (sweepHiOuter fuel nIn s (pm >>> base) base (Nat.count Nat.Prime base) rem pk rest hm).1 = true →
      TriOk (sweepHiOuter fuel nIn s (pm >>> base) base (Nat.count Nat.Prime base) rem pk rest hm).2 := by
  induction s with
  | zero =>
    intro base rem pk rest hm _ hhm _
    exact hhm
  | succ s ih =>
    intro base rem pk rest hm hbd hhm hc
    have hstep : sweepHiOuter fuel nIn (s + 1) (pm >>> base) base (Nat.count Nat.Prime base) rem pk rest hm =
        let sword := (pm >>> base) &&& mask65536
        let r := sweepHiInner fuel nIn sword base (Nat.count Nat.Prime base) rem pk rest hm
        if r.1 = true then
          sweepHiOuter fuel nIn s ((pm >>> base) >>> 65536) (base + 65536)
            r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2
        else (false, 0) := rfl
    rw [hstep] at hc ⊢
    dsimp only at hc ⊢
    set ri := sweepHiInner fuel nIn ((pm >>> base) &&& mask65536) base (Nat.count Nat.Prime base) rem pk rest hm
    by_cases h1 : ri.1 = true
    · rw [if_pos h1] at hc ⊢
      have hagree : ∀ i < nIn * 1024,
          ((pm >>> base) &&& mask65536).testBit i = pm.testBit (base + i) := by
        intro i hi
        rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_mask65536 (by omega), Bool.and_true]
      have hbd_in : base + nIn * 1024 ≤ M := by
        have h1 : nIn * 1024 ≤ (s + 1) * 65536 := by rw [hnIn]; nlinarith
        exact le_trans (Nat.add_le_add_left h1 base) hbd
      obtain ⟨hend, hhm1⟩ := sweepHiInner_sound hblk hrun nIn ((pm >>> base) &&& mask65536)
        base rem pk rest hm hbd_in hagree hhm h1
      rw [show base + nIn * 1024 = base + 65536 by rw [hnIn]] at hend
      rw [shiftRight_65536, hend] at hc ⊢
      have hbd_next : base + 65536 + s * 65536 ≤ M := by
        rw [add_assoc, show 65536 + s * 65536 = (s + 1) * 65536 by rw [add_mul, one_mul, add_comm]]
        exact hbd
      exact ih (base + 65536) ri.2.2.1 ri.2.2.2.1 ri.2.2.2.2.1 ri.2.2.2.2.2 hbd_next hhm1 hc
    · rw [if_neg h1] at hc; cases hc

private def hiPieces : List (ℕ × ℕ) := [
  (64, 0x9490222c6081101ec4080d002040086901f7c6480f9a24407c905203e283901dd4a080ec2544075cc1203ac92101c846880e21f2407051d2037385101b03e080d81884068927203198890189c3080c424a406151e203066f90168c5880af2264051b0a202568590117c3080811fe403f925201e551900eab8880731e04038119201b48b100d324080641e64030f1f2017693100ad450804c17a40236df201137890088c008040202401fefd200eb8210072328803922a401c50d200c87d1005948c802a5f24012f08200887390044358801ba26400cf0f2005c791002e2b4800fa2e40074f520003),
  (64, 0x8310477420823224a411871b208ad8510449454821d616410e32a208566410428430821322c41054f72080d6a90402c10820020a40fecc2207dc94903e04ac81efe1240f4ce32079e75903c944481d5e3240e6328207287f1037543881ba22640db31a206d68e9036532081b021e40d6cc5206aa959034a428819fa4640cb111206467990323484818ae3840c28d82061089103044a88180a0640c010020600701030041c81721e240b8ceb205bc76902c1b90815d1d440ab91520536761029639c8142e4240a151c204f8891027b4148139e4c4099924204b48d102513c081241be4091f142046c),
  (64, 0x8b90732c60838620441c291020df084906ee470837615e41b5ee820da089106c3304835e56c41ac51b20d19811068938083401ac419f12120cf17e90663bbc832ba2241958ea20cac859064ea78832717441928fb20c8d9590635a80831824e418a2eb20c299190603bcc82fe230417d0fe20be08c905cab7c82e1e18416e0c820b7061905a6c3482d29e841688b820b408e9059f3cc82c160e415d71820ad0791056142482b0598415812820aa070105303e0828a226414252020a004d904f5494827a20e413c8fd209d091904e0c60826e254413012c2097c86904983e0824c1d44120917208f2),
  (64, 0x52909dec9884eea1a42764fd213b266109c23d884d9a52426b51521347939099dc0c84c9e22426250c212c46f1095c2cc84ad63c4255521212967d109232d48491a5642484e3212428c90915be4848662c423e0f4211f072108f64b0846c22e423552a211a689908cbc788463242422eae0211607310897470844b2564222f012110f84108844888441a12421ef27210ed64108743f884359d24219b0c210ac909082a418840623842021012100e8f90804c6483fe61441fb11d20fb292907d0bbc83dee5841eb10e20f5872107a046083cc20a41e330020f008490772b9483b863241dc11620eae),
  (64, 0x6f90cbbb8c8656a5643289022192a9490c93c008640244431e90d218f36c90c48ba886239cc430bd26218529090c1dae4860da2e430691b218279490bff3bc85f89ae42fa4ab217b69290bd23b085e718a42f311a2175c6e90b9e38885bf24842de8d9216df8690b6cca485b55fc42d952c216608290b1e424858920442c4926216068590b00484857e64842ba0fe215cc7e90ad647c856923842b38fc215887210abe464855da0c42a6cc3215349510a9248c8547d68429f0c6214e67410a70460852a23842900d7214769390a31464851764a4286b032142a8490a094688503a54427f51e213c8),
  (64, 0x7d10f7c3cc87bd1d443de91021ef07710f7834487ba5ea43d472221e9e7910f4e33c87a457c43d14e921e749310f083cc878063c43bad1121dbc8910eca3f4876524443af91821d688990eb43f0875a15043ad10921d639510ea540c87515bc43a410e21d0e7990e8745887331ce439030b21c427710e1343887001cc437ece021be09310de23f486e6a0c436b50921b518210da63a886d3226436851f21b3f8190d9fbcc86ca19043620cd21aed7910d6a3a486b4198435612121a7d7b90d3135886961d0434a10421a487d90d23c3486801d6433dcc7219ec9610cf23d48676a46433572621978),
  (64, 0x7491269c508931212449450b2249a939124241489209ea448c2f22244888112203bc890158a447d126223ce90911c2c3088e124844700b62236c71111ac3c888d59ba446a52222326759118e2c488b9dfe445b720222c08c911514ac88a71fa4450b292226f9091132398889015e44462f4222245f91112404888825844430e4221f490110d04248861e3a44304f2221728811088400884022e441d92022080839103f328881d2564408d2122022949100eb9c880764844028fa21ff29610fe03c087f023e43f770821f788310fb93f087d824643eb4fb21f2e8090f8eb0c87c6e3443e250f21f0f),
  (64, 0x64116203988b089ea458132b22bf469915c33bc8adf6044569c9f22b428b115754348ab417c454d4f322a5881115263a48a925684542116229d485114e94208a7217a4536ced2299e65914bf4488a569bc4528924229347a9149539c8a48dfc4514d04228807c9143c39c8a0f1a6450751322826671140232c89fa1e844fb8ed227c486913d4b7489e8e2044ee1112275573913aac8c89d3df044e7101227256d9137649c89b4a3444d90eb226c8641136443089aa24444d1900226007b912fb464897b64844b9109225ab84112d43388966a0a44b0f0e2257e91112b52e889521b844a4926224f4),
  (64, 0x7b918c54588c5b9d8462d91c2315896118aa42c8c479c84623100231008f1186a3a48c2a25646140e6230a076118404548c1fa46460cf292305b661181a3bc8c0a248460191d22ffb84117fc3ec8bf65fe45f9d1322fab6d117bd4988bd2a2e45e2ef822ef887917784908bba24e45dc71022ee088917664488bad1e445d5cb322ead71917514688b9fa3645c86e822e4090117003e08b801d245bdb1822dd054116e84148b6bdba45b5d1922d9c58116c84888b561da45aa52822d508b1168b42c8b3c9c6459b90f22cd27f91668c408b301ee4596f2c22ca4939164ab508b20226458e4ed22c65),
  (64, 0x8a11b023848d811da46b4ef52359b8191ac6c608d5e21c46aa100235009611a6c3e08d322404698116234b08e11a5649c8d29a5446924d8234787091a214a08d102324686501234326a91a0f2f48d031784680113233f794919eb32c8cf35c846789162339a8e119c84908cde22e466e72a2336879119b43b88cd91e846699102332084919902a88cc81c646623112331084119884888cc09e2465ecef232f56691979ca48cab5c046540fe23292961194045c8c971d8464b0fd23255921192a4848c8c9d44644d1023210801190044c8c74594463a0fb231cf8d118e63fc8c7320a46386c1231a9),
  (64, 0x9111e094608f0223c47800e323bef7e11df648c8ef15fe47784cd23bc28711dd24348ee8222477310c23b989291d8fc748ec75ac475e4fc23af07811d7847c8ea8e46475450e23a968811d484308ea3212474bf1c23a385f11d003088e78230473b0c3239c46f91cd948c8e5fdd4472ece3239469391ca14508e50210472811c2391c6e11c744948e35630471811a238688891c32c4c8e10da2470711b238369391c0dbb88e029cc46fa0cb237c49591bd14648ddf62446e891b2371b7311b7535c8db964846dc904236b89591b3bc648d9921a46cbf0c2365c8811b284488d8ca4646c2d0723611),
  (64, 0x82121f645c90f323048760e5243a85f121d34ac90d42504869129242eb961217445890b3a3048531022427c7e92112c94907f65248384f9241c285120dc3d0906623c4832cc8241586892099c90904a1f44824ccc240f08792077c44903b5fe4817b16240a2911204d424902563c480f0f8240687992016ba4900862047fc11123fdc7811fd04b08fd91f447e652723f055d91f70c808fb820847db11523e8f9291f472ac8f9d24c47c70fd23e318d11ef53d08f721ae47b3ae923d666f11e9b4888f4d1c047a40ed23d0f9511e5c46c8f28a244793d1c23c709091e2dae48f162564789d2523c44),
  (64, 0x9392545c4492a1a1e494ecfe24a628f9252ac6092901ec494592024a207692502c249279a3849380bf249af8e924cb41c92659e24931d0f2496770124b037c92581c6492791824928731247140c9231a5249170c6248b891124443f89219a4e4907aea2481656123ee3ac91f523648f60de2479e96123cc3b091e321a48e5f16247269592368ca091b024048d80de246c06e9235bb3891a624448c8927245ef92122dc4849158da848ab11c2455068922a42e4914119c489f90b244ef939226447c912e9de48964e52448d90122403609120172488971124420771221047491015b648804d2243f6),
  (64, 0x829282cb6094142144a089232503b821280e4a094001ec49fe11524fdf8b127eb49493ee61a49f2f2124f8c8d927b6c2c93d765449eb10124f4d77127a435c93d01d649e590924f1353927833b093bb1e449da52c24ea09092735b28938e25449c5cd624e2c5b1270a3e0937e24849b691f24db283926d9440936c1ae49b251824d8894926ae48893441f049a00f224cee649266f44c932b1f8499511624c948112648438932120c498f50d24c7096126244a4930ce1449838b324c0b79125fe38c92f9610497a11024b908f925ba39c92db5aa496d51824b5880125803a892b5244495990324acc),
  (64, 0x7092b44c2895a020a4acef19256396c12b1c440958c1f24ac5ebd256025c12b0041c957a9e24ab9728255c89612ad447c9562e0a4aae52a2552a8812a9046c953d2584a8f913254317d92a1046095061fa4a7df03253e76c929f3b8094f82364a7b2bd253cb86129d634094e41fc4a6a0f025350821299445494c7a104a6110f252ee951296b41c94b55f44a5750c252a06a1294c474949fa3c4a4b0f525251961291241094892224a3fae5251f873128ef37094752424a39d07251ce87128e549c945d5ea4a2b8f92515285128a74b0943e22a4a1e912250f488928763bc94356304a1a11b25088),
  (64, 0x6f12dc83e896e11e24b6e31d25b667712daf43896d22084b6912525b2b9512d7e38096b822a4b5632b25aac8112d563b8969c21e4b4af2425a408f12d1540096802044b355162599c8a12ccc46096641aa4b31f27259869112cc3414966195c4b30d1a259747112c994b0964b1c24b258f92591a7612c8847896431f64b20ec6258f66012c604a8962a24c4b14521258948512c4a45c962060a4b102bb258729112c3249c9617e384b058f52580f7812c0047c95f26044af4d262577c8992bb544895d82124aeb6f2257547c92b943ec95c46384ae211d256f28392b78ca095bc1d44ad6d02256a4),
  (64, 0x7193096bb4984aa284c248e6261248e9307bb5c9838dee4c1a31f260c18293054c8898149c24c06928260308912ff847897f020a4bf490925fa38f92fd143897e01e64bf00d825f808412fb43e097da1ca4bec6e125f538b12f8540097c01ee4bdc71c25ed48112f5a3fc97a7e1e4bd272b25e2d8012f003c8977ca344bbb91325ddc8d92ee6490976b1d84bb58db25dac7992ecd43897592404ba812625d3a9392e7db60973e22a4b9b70625cda8a12e6a4b0972c2044b960f125c628412e2847c97115e44b81d0325bff8592df0bf496f5e444b7951725bc68c92ddb42896eca344b7512825b90),
  (64, 0x6e134163e09a082544cf951d267a58f133c944c99e1de44cecd07267617a933afc9c99d69604cea0fc2673c941339048c99bddda4cd710d266b58e9334433c99a223c4cce900266008c132cc4649965e284cae8cd265667e132a23b49937a444c9b509264d072132603a499226364c8dd1226438801320035098ff1a44c7e8f1263ea90931ef3a098ee1e44c73cef2638182131b43ac98d7a2a4c6b2ba2630a931317c39898bc2404c5c0ee262ce5b1315937898a01f44c4b5162624c8a93122450988e10e4c4471f261e088130f0480987021e4c38105261ae75130d748498672464c2910c26148),
  (64, 0x92137644a89bb1a4a4dd40c526e8d78137404989b9d21e4dce8c426e7485137334649b97de24dc8b1626e3e551371d4809b881dc4dbed1226dda94936ec3a89b6420e4db16d526d8787936b2c289b5723c4da50d426d1867936803bc9b35e224d94d2426c807893631a709b162564d8630e26c287c1360049c9afda284d7d91326bd390935e2be49ae55664d7052426b5c76935acca89ad22324d628f826b089393567bdc9a9dd7c4d47cfe26a226e9350e3e09a842004d4012b269db8a934ebbb09a6a1e84d340d8269a06b934a4bf89a491d24d22d242691490134403389a191cc4d0a8ef2682c),
  (64, 0x8093b3a4309d8e2104ec3110276107193ac94989d562584ea991c275046993a70c809d381ea4e98b16274c27913a513889d242024e8e52b2745e8493a2bc309d081f44e7dd1a273e485939ef43c9cefe0e4e76b152739479939b7ba09cc81f84e6192c272f4811396e47c9cac5e64e4f8d32726882938ff3689c7999e4e3b4b9271d296138e42b49c71a384e360ee271ae8f138d04609c682024e2df0e2716e8a138a83609c4e22e4e0f6f02706075138273dc9c105fc4e02cd0270007c137f04089bf5a564df651026fb07d937ca3fc9be3a3a4dee0fc26f1c9493780c489bbb1be4ddab0226ed4),
  (64, 0x8713f924a89fc4a344fdd12b27ee18c93f6b4249fac62e4fd4d1027e906f93f41a809f882524fc2d2127dd59613ec03309f602104faa11427d2c7b13e8d3a09f461d64fa250a27cf29513e5f4689f2d2324f9492327c908b93e3c44c9efc2244f7891c27bac7813dd04309edd24a4f66edc27b147213d824289eb7a264f5bb1227ab29013d403a09e9822a4f424d927a0c8a13cf83289e679844f3111a279669093ca8c149e485fc4f208c0279006393c614609e0c1e64f05cc2278047b93bfcb849dfbe044efcd07277d17893bd7be09de81d44ef3d1e277366593b9a4809dc81ce4ed7b2b276b4),
  (64, 0x8d9450245ca26324051241212891f7d9448946ca23a5ce511932a288625f9442dc30a2011c450ff91c287e06f143e5384a1f063450f71012878594143c0440a1c41de50df71e286da8c94342ba0a18a25450c1cf9284df8314262438a11a9d0508b107284257d141c74aca0e363c507010528353929419d354a0ca5d250524b2282787c940fa45ca07ae4e503b6bc281d884940e63b4a064628502f91b2812c7b140793b0a02d25050121152809077140472dca020202500fd08280687e94034414a011254500792b2800c9193ffcbcc9ff1a2e4ff7b1627f9e7a13fc64549fdedc64fea6fb27f44),
  (64, 0x8194950bf0a4a324052440c32922093149073dca4819be5235b2b291918c948bfcb0a45b1f452274f12911a939486b454a432e365214cfc290947c94845bb4a4185d4520992c290407e9481c2d0a40124251fcb1528fb66d147da4a0a3e620651f30ef28f6295147af410a3c521651df90828ed86e1476c490a3ae23e51d712628e9c83146fd3f0a3681d451b1cc628d8e66946b8350a359230519f12128c828f9463d478a31c220518c10c28c34799460ec10a3021d8517890528b7b83945ab474a2d15fc515c12928ad9759456bbd4a2b21dc51590f928ab59614532478a28d23a51450db28a28),
  (64, 0x9014d904a4a6c5dea5361b1d29adb8e14d5e3dca6ad61c53520ed29a908814d1848ca687a4c5343129299ee8f94cf74a8a676236532fd08299288694c92c90a63f1a8531f922298f67f14c624a8a62ba385310906298369114bea3eca5f1e2c52f0515297499614ba446ca5d213052e711a297248a14b86440a5c020052e00fe296c89014b50458a59b25652c7b00296007294afa460a56e24852b2127295728f94ab9470a54c22252a58ba2952c6494a8d450a5391c8529b103294a78794a4845ca51ca36527eee2293767f949b542ca4ca2045263906293188e949883cca4b09f0525812b292bc),
  (64, 0x6c151802f0a8b921e544a6fc2a24c6c15114498a8889e254419192a1f695950f5c0ca873a3e5438f0b2a1c270150e0474a86260c542d8fc2a1508015080498a83f20e541d2f42a0e88315033410a81623854091162a0325594ffd348a7f5a3253f892929fbb7894f9cc68a7b69f653d490b29ea19414f50480a7a025653cd51f29e6a8994f28288a789a1253b7f2929d698c14eb0408a74c25853a48f529cf78b14e78414a734232538f32629c649194e323aca71221053880d829c408994e15478a705224537c0e329bb38714dcf444a6e49e053700fc29b686c14db43cca6d362053680f429b30),
  (64, 0x869568e3b0ab3d186559931d2acab67155fe358aaf320c55750fa2ab987d955b1b70aacd23e5557f042aa807b1552245caa8fa4a554492c2aa087a154be438aa551b4552811c2a9287095493ca8aa3ea1a551d1082a8a07695439becaa1ca3a5506f072a81a8e15406440aa0020854ee9182a7388e9538d3a4a9be9ca54de71c2a6f08995374490a9ab17654d37062a68a6a9530dc74a97f60a54bfb282a5908a952ad464a95060a549f0f12a4df6915261360a92c1c654922fb2a486831523f454a91162254834c02a3c061951d2beca8e2e525466d152a33091151944aca8c5a58546010e2a300),
  (64, 0x8295aa43a0ad52226569bf012b4b27f15a4635cad0220656808fc2b4046f15a02478ace2a16566fb272b3688e959acc94acd321e56687222b3048b9597b324acbc1965655b1f2b298729594a42cac9ca1a564baff2b24b9595922c60ac8a24a5644edc2b2147a95902c8cac7f5b456389092b16a83958acc64ac5524e56234f82b0c8639585d46cac2d5ae56158d52b0177e1580a374ac0265855fc8ec2afb891957dbc40abdc23e55e76fc2af187695777490abaa1fc55d311a2ae467e1570e380ab8023a55b90eb2adb988956d9c70ab6624855b09172ad836e956b93ccab55a0e55a7b0b2ad3b),
  (64, 0x7215fcc408afdd23057e90e82bf408d95f8a4a4afc3a2857de1192be808915f10418af851f657c09292bde56c95eee494af6663a57abce12bd5e8915e87480af3823457931252bc748995e32428af152325789cfa2bc329095df6480aef025057710f12bb777515da13e8aece20057601212bacb7615d643dcaea3254574e0c82ba708295d30c30ae911e857360f02b9807695c8ebb0ae3c1ea57170f62b8ae8515c162b8ae001b256fdb192b7ea8e95be6c90adf21ea56f86f72b7a78a15bb2430adc824e56dbaf62b6c28115b31414ad9363656c790a2b6187015af03f4ad71a4a56b2cf92b581),
  (64, 0x7716665470b32a240599411b2cc588616608488b2fc228597c0fc2cba469965b63fcb2cca3c59601002cb007b16578468b2baa26594b71b2ca225f96501b80b2801ec593f5142c9b86f164d932cb26b25659342fd2c98a8a96487ba8b23e248591c9232c8b98d1645b4acb21d998590d1292c8569416420440b1f820458f08f82c7107096384c40b1b41d858d89082c6888a962e8438b1739de58b11142c5686f162ae37cb144a1c58980fe2c46c7b1621b40cb10d22a5874d0a2c39a8c961723c0b0b81c65856f2b2c29f8f16108424b07e9ca583932b2c1747a160a83e4b04b63258165252bfe3),
  (64, 0x9296d1b4a4b66f5f45b2fcd32d89c9496c4a328b613a1a5b0631a2d8228b96c02314b5fea2c5af29132d73f9396b90c98b5bda0a5addb232d65d8896b1cc78b58b1625abf51a2d5ee7f16aa5348b54a21a5aa14f92d4a17296a493d0b5182305a821292d3f06d169ea42cb4f4a345a775262d38486169b23acb4d724a5a6b0fe2d34e959697cb30b4b11de5a535142d2589296919c14b4751f25a36cf72d1b47a168c2458b44421e5a1cf232d0ae8e167fe3d8b3ef9dc59f29152cf8d81967aac1cb3c924259e3b132cea78f9674fc60b3a625259c47162cdce80966e5c88b344a28599e8cb2ccd8),
  (64, 0x9017220464b8f4a145c7a1042e3607d171a1490b8c82225c60ad52e2d8851716340cb8a39de5c4f31e2e276931713936cb8916545c408ed2e1d98e170de4a0b86c22c5c2b4f22e1588f97047b6cb823e445c0a9182e0188616ffa43cb7ee6545bf61232df757e16faa414b7c56185bdd0da2dee68e96f62308b794a3e5bca2c32de4c9116f08478b77fa225bb61072dd868b96ebbc70b7531e05ba40ea2dd148d96e76c78b7381665b990c92dc8d9016e304a8b70c9c85b831292dc0f8996dc5ac4b6e0a2a5b6e8fc2db648b96da4b2cb6c7a385b6291f2daf49496d73430b6ae1e25b510ea2da56),
  (64, 0x8997996c6cbcc26105e5c0f42f2e0851792e494bc46a165e20d122f06e831781d3d4bc0ea165dff7132eff48f177ef380bbe82245deb9222ef0e8e17786490bba21885dca1002ee0079976f13d8bb622405da80fd2ed1e7f97688434bb0a1fe5d823002ec008a975d7c98bae89cc5d7011d2eb0390175803a8bab2a185d4d90f2ea4f7b974e9c3cba5018c5d1a51f2e8688797418c04b9f95ec5cf891d2e7ac84173c4444b9d25a45ce69062e70479173823dcb9bba065cd35242e68c6f173283c8b9849885cbc9072e5be81972cbc60b9641e05cb20fa2e536931725f394b92b2365c955212e490),
  (64, 0x7217f6a470bfa520e5fccccd2fe598c97f15454bf8520a5fb57182fda07c97ebdc78bf51a4e5fa51092fcfb7697e59364bf259f05f8b12c2fc108017e00388beb01865f4f72a2fa768b17d2a394be892245f420ff2fa037917cf6440be742365f3570a2f9a29197ccd3c4be666305f281292f9107f97c823f0be3b2125f1af1b2f8907997c29c98be1121e5f024fe2f8047e97bfec94bdfe1e25ef6f1e2f7b08b97bcfc14bde36585eec1022f6e28917b6d478bda4a405ec812c2f6348397b17428bd5ea3c5eae9282f5587697aa5498bd34a065e9892a2f4a48b97a2d4b0bcf72345e759292f343),
  (64, 0x829847149cc22b9f66111126308588718420428c20ba2460ff4ba307f896183e4364c1e6e4e60f0ee9307745c983b4c50c1cb25260df8c5306eb8b98370b44c1b159e60d44d43064c8718312358c18516460bc506305b86c182dc4acc14ca1c60a2d26304e6891826245cc12ce2a60925213042c6c18204400c10023c607f514303f095181e3498c0f0252607031d3038188181b03a0c0ce2346063118303189398175cacc0b721e605510d3023971980d648cc063dea602e8dd3012f849808fbf8c03ca566010d0d3001f8117ffa428bff7a2c5ff852c2ff947797fb545cbfd01c45fe54ec2ff00),
  (64, 0x9098baebfcc5b9a5062dc122316b47998b59b1cc5a3e3a62cdd23316058418af844cc56363a62aa31f315409418a483c0c51c21862899193141e6d989f1c38c4f6a346273cf7313508f98981444c4c0a2e625bcf5312ae7d9892b458c48e21862468fa3122284988d7c98c462252622daef311278898870450c3f323a61f811230f788d1879b48cc3cce5261e36ff30eee94187643dcc39f5ec61c68e230e2c6d186de374c35161661a5ed730d0e931867849cc308e44616c11b30b5b85185a6434c2a8578614e0da30a548d985204a0c28a22e6144d21309d171984d3b44c24e250612011f308eb),
  (64, 0x8c194b04acca0f25065071253280a90193e0478c9eea1e64f6b1c327a07b993c9a80c9e021264ed91132745751938f448c9c11fe64dacd13269c889931a490c95223e649e4b6324c8901923049cc8cbe4464654e8322f077990fabd8c85b2406420122320e67699066be8c8321c46416d16320569218fca47cc7d5e3663e832b31ee48f18f65430c7b124e63d270f31e2e9318f15444c76b22a63aeb1831d586c18eac40cc74f1f663a3efa31ce07f18e5d458c6ffa1c636790131b187998d3fbc0c684248633c0c9319cb8c98ccdbccc66319c6313d1f3189d9318c36380c5f81de62f612a31790),
  (64, 0x6a19f4e45ccf9d9fa67c511133daa7999ecf474cf595b867a98fd33d2b8a19e8a47ccf1f5e2678e0fd33c2e6419e10430cf0523267744f633b5e8f19d5c49cce8ee306739126339ba8119cb3414ce3359e67188ef3385d8e19c22428cdfea0866f58eb3376b8e19b944a8cdbf9d266d9124336649019b30378cd8620866b4918335687e199fe434cce71f066720e73326d7e19902418cc6e9c66631d263308a7499834c94cc035f665f812432f8c78997a1404cbcb24665e0ef732e5482196c2348cb3ba4a6593d2a32c8489195a63bccad2e3c65628bc32ac096194e2388ca629b865310ce32984),
  (64, 0x8c9a8cb398d4419c26a20d18350c0899a851388d418a1469fc0f534ef9929a77a3bcd3b164c69ccd2434e58961a70c43cd3745f469b68f934d3d791a68e434d33523c699312734b846c9a5b5c60d2d2238696412834ae8851a5574b0d2a519a694d92534a608f1a52e438d2691f8693492a3499e769a44e43cd22199868fd0f4347b4931a3c13e8d1b79ac68ce50734650871a2b6390d14c20c68a58f1343f8899a1df478d0ea210686a0f034350831a190498d0ba99e6835303341a8799a0b5430d05424e6824b193411f949a07f3a8d02d9c2680a6c6340389399fff3fccfef63667ea10133f3c),
  (64, 0x8c1b1ac400d8c018e6c57b2b362a2849b136be8d88da3a6c44506361d48f1b0e947cd85f1ec6c1b113360bf849b02dc88d815a4e6c0852835fb87c1af94470d7c62466bd8b1935ec2881af604b0d7a01c86bc40ec35d08801ae80488d73c2266b8e71235b766e1adb0468d6ce2446b5590b35a5d851ad22450d68c1ba6b434fc35964929aca0c74d64e9f06b0c10c35858839abe3c84d5eda0c6af311c357548c1aba844cd5c51e06ae012235624841aaf03fcd569dda6ab25263554a659aa9e34cd54464e6a979023549c909aa29c6cd5146566a6e6c6352c88a1a95236cd4959b86a3d918351d8),
  (64, 0x961bb8e290dda82406ed012737627901bab03f0dd3d1e46e9a109374068a9ba02c58dcfd24a6e7290a37334899b981450dcbf22a6e5e102372d88e9b96ac18dc8d2466e430fc37200849b8fa414dc796226e1b516370b27c1b84c464dc14a4a6e04b2a37008941b7f4438dbe71d86def11836f60861b7b03a0dbc42406dd412b36e50929b6edb98db71a186da910f36c846b9b5fac70dad323a6d614fa36b00769b56ec7cda9d20e6d48b1d369ed7e9b4d245cda3de426d14b1b36837761b396418d9bca586cd691a3663c891b31542cd975a286c9f0f8364f88e1b252374d91d9d66c8cd1236406),
  (64, 0x731c5b6410e2bd232715551c38a5c7b1c5154a8e269218713192838958909c420c2ce2105fe70eeb27387707b9c310c28e17a24c70b0d2738522951c27e46ce13d60e707e8f638370959c1ab420e0d0234705c10f382bf929c13ac58e084a1c70314f6381848a1c080458e03f22e701e329380cd921c0444a8e0151dc6fe94fe37ef4941bf78410dfb124c6fd451a37e785e9bf07c3cdf5d2586f9f12c37bcc859bddec50dee71946f5b4bf37ad6951bd413d0de8e2006f40102379e6901bcf042cde69e586f2e91437974951bcac430de332026f0eb1537859951bc173b4ddf4dae6ef6eff37785),
  (64, 0x8a1d0ac44ce84ce54741d91c3a08c8b1d03d3d0e81622473fed0d39fd7869cf65444e7ad62c73c9d0939d6e751ce84448e7301e0738c10839c008a1cdfa36ce6fa240737412c39b70831cd9249ce6c1de0735012539a7e6f9cccf330e64c216731e305398a3881cc104a8e5e721472f2502397208f1cb2a390e58f25672c0d173948f759ca114a8e5079dc7277d2b393b08e1c99e490e4b21cc725391839260889c8f4b5ce4701c6722a5173914a779c80fc34e4051dc7200d2a38f768c1c78c46ce3ba23e71ca92b38dd9961c6b0428e34ba3671964f638c16811c605400e300248717e11638bd8),
  (64, 0x869dd0e484ee7b5d6771b5283b8c0949dbaa4acedaea3c76d75233b64c849db23494ed7d9d476b6ce33b5ad7e1da78474ed2122a767b9103b3c07b9d941b5ceca0654764c5193b22e891d914450ec611ee7612b243b0707d1d82b464ebff25675f711a3aef0909d751ca0eb9623e75b70ed3ad85911d6af48ceb4d21875a49003ad008b9d644c4ceafc5e8757911b3aba68d1d5d1434ead9a06755c12b3a9e17d1d4c0444ea57dfc74f45183a7288d1d3103e0e97822a74b97143a5a8789d277c0ce933a4074941213a47a8f9d1d0c8ce8be62074580ea3a284901d130394e8941ec74461253a15c),
  (64, 0x781ebb8414f5b51c47ad251e3d602839ea8ebf4f5181587a889183d400959e9f6c0cf4d62107a5511d3d176961e8ac448f44ca507a2110e3d0a48d1e7fe444f3f0e5279f63263cf06809e765c90f3861fa79aeb133cd3e791e65d49cf32522079861223cbf4739e57648cf2b0a3079451153c980801e480448f228a4a7908d283c7c8861e3a84acf1c520678c631f3c424581e1f03d4f0eedbe786dcd73c34d961e1a430cf08363a783c0f33c18f841e0903b8f017a3677f19293bf737f1dfb9490efd125477e61263bef2809df5dafcefaee3277c82ff3be3e919de8f4a8ef37236778771e3bb32),
  (64, 0x8f1fd703dcfe7a5e67f321233f95d949fc264a8fd79a527e9a3143f45c7e1f9f83d4fce563c7e61ce83f2787f1f90636cfc5d2527e2ad2a3f13e779f89bba8fc4824c7e0a9053ef4c831f7883f4fbc3e287dbc9293eddb931f671408fb329647d974e53ebaa861f5743a4fa855ba7d2d1243e854941f4144b0f9e723c7cd89273e5ee839f2c6c24f936e127c7a5273e3a08f9f1c4410f8d41e67c590f23e278871f03b490f8162487be69143decc641ef503e4f78aa447bc29293dd9d909ee76480f73824e7b96d033dc73919ede7c90f6f224a7b777023dba88d9ed97bd8f6b8a2c7b411253d84c),
  (64, 0x80212804290938a248495d234248f8fa11284110892226842110e420cc842100042507f71ee83f152841e8090a0e1247507035c6835870541a1e94a0cf8c05060523682dc31a4167c93a0b2a43d05792428287b1d4132595a097fc8104b82188256108411908020880349043ea4281f72fd40eaf952072c3dd038b24a81c2ed840a7090204f04550255de881261254085e7fa037ab4101901ce80b27204056088201b83fd00be6568054ad14023993a00cb4490057228802990f400b87e1ffe044cffeee1c7fe19253fe11921ff00424ff6cdcc7fb0d2b3fcce7d1fe412f4ff13a4e7f7a7233fba3),
  (64, 0x8da27a146113a021e899e12a44c0a802260048912fda08895d10344aba7fa2558c79128ca4a8933701449458ea244ac651223e4688d5326445508da22a7c0d10a8a408844123440fa6221f984b10f951fc87ae92043c8070a1d684750e8717c874391243a168aa1d0433d0e45dfc870fd254362683a1ad7cb10d3d24a867b919433b48fa19014710c781dc861b922430c6952180d4ad0b771a4859bd2642c0c90a15f94310af41f6857770d42b9887215ac3dd0ac7a24856350f42b1068215684890a7ea1a852fd064296681a14abca50a41a5484d950d4265792a1310481098023884b592842570),
  (64, 0x8b23f014a51f6dde88f5392947a3c93a3c23bed1e0d6088ef30ed477578ea3b1d4811d782028eae31a475388923a7a4891d2fa488e941044748c82239c44b11c792568e0df1a46d826ea35e1b951a39a348d0010b46773892338547d19ace428cd4d294668383a32fc47918f92568c72d2c462a872231183ed186a1f08c1b102460b089a3034c8918169ea8bf752845f406da2f7a41917a7a588bbf10c45d0482a2e31c491715a388b8111a45be28d22d6444d167de588b290e24593a7322c9549d1600e148a95d174545f9522a183f914d22468a1c926450cc852284346913f124c89f4d1644f50),
  (64, 0x8fa62ff3ad317463a98a8b134c22a79a60ecc41306823a97d2f1d4bb409025d4046d2e9f5d0973b1284b9707ca5b0c46d2d8461296beaf14b5f17a25ada4792d5ca12967c71b4b3db8ca59844152c81e4096301244b114962580044d2ae6e26952eb2b4a87f88a541f48d29895ce94a95164a51a94251bc48928cc246943330949f2f8aa4e3fc5126992109336123499a48424c5437925c29ce92a19204920094247e84b123cc1ea91b54fb48ccc7524558465229ae58910510048800912424d45120f020c904e0ea4818c83240b53791fe824a8fecce447eb09423f3c3c51f99a4a8fc832a47e18),
  (64, 0x88a9b924414da0256a694f2c52c388e295304b14a7824ea537b1d5273d85293494994950a3ea461724520dc8228f963e547c91eaa3e452851e088aa8ea1489471999ea389d2651aec8ca8d1b459465324aa31890e518a677289da3c542aae38a146905509b587a84af4a1424e228a0a4108500d088a7f4fc693ee721e9f7370c4f7f49527b943f93d801f09dc91214ee1e8d276a54653b072429d334fc4e61892271103ed378b6589b910e84dc4883a6e0ec8936aca3e9b458da4d99485a6b00ca53578ddc9a8f9284d40888266203cd32d5e429963f0e4ca9a762650c4a53248208991b1074c898),
  (64, 0x942eefc4a975aa234ba4d52c5cf1c812e53f4556d74e3ab69410b5aef17dad29b42d6815e46b3be71759c6a8face0fc45653f244b28f52a58fa6912c6464a9622a970b0d01245841889ac139c41607c21ab00192157fbf762beee4415f28202af6ed075794c902bc503e55d2f24cae90115573d2962b9444815c78234ae0c0e8570008f2b6e44ad5b2de3ead5972856a5894ab08dc69583d24cabd5d2155cc082aae25459569d1faab385165584894aab554415598240aab8124554308e2a80c4a553ed244a8ee51e546ae8d2a3424895194200a880120542a082a9fdf4994fa1a4ea7cf72353d54),
  (64, 0x91b6628c81b2d0244d85e1226c1ce7a358dc455ab21e02d5145196a44595b5087c49a81ca54d40151269c2a82b4795c95a177e26d043b236814b86338f048d9bc6e52cda352666c908ab33193b5996d644cc3092665c7c93b2e21c1596cb21ecb61f0f65a0091b2cc14699519a28c9349286473082321d643990849ecc83c50863f788631ba04918ca7252c4efd156277095b13364558996e2ec4b7921625b27d3102e4918785254c3b551761bed8c30cf042583ece22c1afb26602e8942ff2c41d7ef160cbf415285f9b88cafc84bbd7bf9254bde35225ef1a832f6e14797b49232bd9ed295e686),
  (42, 0x2255fdd921aa64f95cf6c048e717ae49383f11e9beae8c4be1049e5eb5a372bff31e93ada90c93ce47640f564b1b8ed228d09093c666ac8a1b3820d0a7a50e832d488c1158c75fc7de50fd5d1257e9d292bd8dec6de9ffe58f4ec1217a586863d0bc481e0a823cec9092876278893a99845dd1e8a52e64a92c732308f396e342dc9dd1cee4db723724fb8f381a942dbb85e40da401196d02d)
]

set_option maxRecDepth 16384 in
private theorem sieve_ok :
    (let pm := primeMask
     let w0 := pm &&& mask65536
     let w1 := (pm >>> 65536) &&& mask65536
     let b0 := checkBlkCnt blkCnt128 64 w0 0 0
     let b1 := checkBlkCnt blkCnt128 64 w1 64 b0.2
     let ptOk := checkPTable pm 2048 0 0
     let cnt2048 := pop1024 (w0 &&& mask1024) + pop1024 ((w0 >>> 1024) &&& mask1024)
     let hr := sweepHiOuter 4000 64 9 (pm >>> 131072) 131072 b1.2 0 0 hiPieces 0
     (w0 == pm0) && (w1 == pm1) && b0.1 && b1.1 && ptOk &&
       decide (300 ≤ cnt2048) && hr.1 && (hr.2 == hiTri)) = true := by
  decide +kernel

-- 4. Independent tiny per-modulus low checker (reads only pm0, pm1, blkCnt128, pTable, hiTri!)
private def runLowPiece (n lim : ℕ) : ℕ → ℕ → ℕ → Bool × ℕ
  | 0, _, mask => (true, mask)
  | rem + 1, pk, mask =>
    let k := pk &&& 4095
    let x := k * n
    if 1 ≤ k && k ≤ lim && x < 131072 then
      runLowPiece n lim rem (pk >>> 12) (mask ||| (1 <<< (lowPi x % n)))
    else (false, 0)

private lemma runLowPiece_sound {n : ℕ} (hn1 : 1 ≤ n)
    (hLow : ∀ x < 131072, lowPi x = Nat.primeCounting x) :
    ∀ (rem pk mask : ℕ),
      (∀ r < n, mask.testBit r = true → WitOk n r) →
      let r := runLowPiece n (2 * Nat.nth Nat.Prime (n - 1)) rem pk mask
      r.1 = true → ∀ r' < n, r.2.testBit r' = true → WitOk n r'
  | 0, _, _, hmask, _, r', hr', htb => hmask r' hr' htb
  | rem + 1, pk, mask, hmask, hc, r', hr', htb => by
    simp only [runLowPiece] at hc htb ⊢
    split_ifs at hc htb ⊢ with hok
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hk1, hklim⟩, hxlt⟩ := hok
      refine runLowPiece_sound hn1 hLow rem (pk >>> 12) _ ?_ hc r' hr' htb
      intro u hu hub
      rcases testBit_or_one_shift hub with hold | heq
      · exact hmask u hu hold
      · exact ⟨pk &&& 4095, hk1, hklim, by rw [← hLow _ hxlt, heq]⟩

private def runLowPieces (n lim : ℕ) : List (ℕ × ℕ) → ℕ → Bool × ℕ
  | [], mask => (true, mask)
  | (len, pk) :: rest, mask =>
    let r := runLowPiece n lim len pk mask
    if r.1 then runLowPieces n lim rest r.2 else (false, 0)

private lemma runLowPieces_sound {n : ℕ} (hn1 : 1 ≤ n)
    (hLow : ∀ x < 131072, lowPi x = Nat.primeCounting x) :
    ∀ (ps : List (ℕ × ℕ)) (mask : ℕ),
      (∀ r < n, mask.testBit r = true → WitOk n r) →
      let r := runLowPieces n (2 * Nat.nth Nat.Prime (n - 1)) ps mask
      r.1 = true → ∀ r' < n, r.2.testBit r' = true → WitOk n r'
  | [], _, hmask, _, r', hr', htb => hmask r' hr' htb
  | (len, pk) :: rest, mask, hmask, hc, r', hr', htb => by
    simp only [runLowPieces] at hc htb ⊢
    split_ifs at hc htb ⊢ with h1
    · exact runLowPieces_sound hn1 hLow rest _
        (runLowPiece_sound hn1 hLow len pk mask hmask h1) hc r' hr' htb

private def checkGroup : ℕ → ℕ → List (ℕ × List (ℕ × ℕ)) → Bool
  | lo, hi, [] => decide (hi < lo)
  | lo, hi, (n, ps) :: rest =>
    let full := (1 <<< n) - 1
    let init := (hiTri >>> tri n) &&& full
    let r := runLowPieces n (2 * pLookup n) ps init
    (n == lo) && decide (1 ≤ n) && decide (n ≤ 300) && r.1 && (r.2 == full) &&
      checkGroup (lo + 1) hi rest

private lemma checkGroup_sound :
    ∀ (lo hi : ℕ) (gs : List (ℕ × List (ℕ × ℕ))),
      checkGroup lo hi gs = true →
      (∀ n, 1 ≤ n → n ≤ 300 → pLookup n = Nat.nth Nat.Prime (n - 1)) →
      (∀ x < 131072, lowPi x = Nat.primeCounting x) →
      TriOk hiTri →
      ∀ n, lo ≤ n → n ≤ hi → ∀ r < n, WitOk n r
  | lo, hi, [], hc, _, _, _, n, h1, h2, _, _ => by
    simp only [checkGroup, decide_eq_true_eq] at hc; omega
  | lo, hi, (m, ps) :: rest, hc, hpTab, hLow, hHi, n, h1, h2, r, hr => by
    simp only [checkGroup, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨hmlo, hm1⟩, hm300⟩, hr1⟩, hreq⟩, hrest⟩ := hc
    rcases eq_or_lt_of_le h1 with hlon | hgt
    · have hnm : m = n := by omega
      subst hnm
      rw [hpTab m hm1 hm300] at hr1 hreq
      have hinit : ∀ u < m, ((hiTri >>> tri m) &&& ((1 <<< m) - 1)).testBit u = true → WitOk m u := by
        intro u hu hub
        rw [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at hub
        exact hHi m u hm1 hm300 hu hub.1
      apply runLowPieces_sound hm1 hLow ps _ hinit hr1 r hr
      rw [hreq, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true hr]
    · exact checkGroup_sound (lo + 1) hi rest hrest hpTab hLow hHi n (by omega) h2 r hr

private def grpData0 : List (ℕ × List (ℕ × ℕ)) := [
  (1, [(1, 0x1)]),
  (2, [(2, 0x2001)]),
  (3, [(3, 0x3002001)]),
  (4, [(4, 0x8003002001)]),
  (5, [(5, 0x8006003002001)]),
  (6, [(6, 0xc00b005003002001)]),
  (7, [(7, 0xd00b00a004003002001)]),
  (8, [(8, 0xe008007006004003002001)]),
  (9, [(9, 0x1b00d00c00a005004003002001)]),
  (10, [(10, 0x1901400d007006005004003002001)]),
  (11, [(11, 0x20015013011008007006004003002001)]),
  (12, [(12, 0x1901301000c00a009008006004003002001)]),
  (13, [(13, 0x1000e00d00c009008007006005004003002001)]),
  (14, [(14, 0x1701601401200f00d00b008007005004003002001)]),
  (15, [(15, 0x5e01b01000f00e00c00b00a008007006004003002001)]),
  (16, [(16, 0x2902001801701501100f00e00d00a007006004003002001)]),
  (17, [(17, 0x2e02d02201901100f00e00c00b00a007006005004003002001)]),
  (18, [(18, 0x4302902501301100f00e00d00b00a009007006005004003002001)]),
  (19, [(19, 0x2602402302202101d01100e00d00a009008007006005004003002001)]),
  (20, [(20, 0x3c03b03702502202101e01400e00d00b00a009007006005004003002001)]),
  (21, [(21, 0x4d04b03402c02401b01601501301200e00d00c00a009006005004003002001)]),
  (22, [(22, 0x3702e02402001d01c01b01901201000f00e00d00c00b00a006005004003002001)]),
  (23, [(23, 0x5404003e03702b01d01c01901301200f00e00d00c00b00a009006005004003002001)]),
  (24, [(24, 0x2e02702302201f01c01b01a01701601201100d00c00b00a009008006005004003002001)]),
  (25, [(25, 0x5804903e03602d02602401b01a01901601100f00e00d00c00b00a009006005004003002001)]),
  (26, [(26, 0x4f04303302f02a02502201a01901701501401201101000c00a009008007006005004003002001)]),
  (27, [(27, 0x5503c03803302902101b01901701601401201101000f00c00b00a009008007006005004003002001)]),
  (28, [(28, 0x7105705304a03f02802001f01a01901701601401301201000f00e00b00a009008006005004003002001)]),
  (29, [(29, 0x5204003d03903103002c02b02702501c01901801601501401301100b00a009008007006005004003002001)]),
  (30, [(30, 0x9b05d05a03803303002f02b02a01c01b01801701401301201100e00c00b00a009008007006005004003002001)]),
  (31, [(31, 0x7205504003b03203102d02902402001f01c01a01901801701501401301200d00b00a009008007005004003002001)]),
  (32, [(32, 0x8d07506706305703603503102302201c01a01801601501401301201101000f00c00b00a009008007005004003002001)]),
  (33, [(33, 0xb205704103b03503102f02d02902701f01e01d01b01701501401301201100f00d00b00a009008007006005004003002001)]),
  (34, [(34, 0x8408007105604b04904703402e02d02801f01b01901701601501401301201100f00e00b00a009008007006005004003002001)]),
  (35, [(35, 0x7c05404a03c03a03903702f02a02702602001e01a01901601501401301201101000f00e00d00b00a009008007005004003002001)]),
  (36, [(36, 0xb009108d08306405404e04603903203102e02d02902802502101d01a01801301201101000f00e00d00a009008007005004003002001)]),
  (37, [(37, 0x9b05104003e03b03803202e02d02b02802602201f01e01d01a01901801701501401301101000f00e00a009008007006005004003002001)]),
  (38, [(38, 0x6004f04b04804203e03d03c03603002d02a02902702602402001d01c01901601501401301201101000f00e00a008007006005004003002001)]),
  (39, [(39, 0x8706605704f04e04404003d03803402b02902702602402301d01c01901801701501401301200f00e00d00c00b00a009008007005004003002001)]),
  (40, [(40, 0xb00a609507904e03d03a03903503002f02c02a02802602502402001e01c01b01a01801601301201101000f00d00b00a009008007005004003002001)]),
  (41, [(41, 0x9206705304e04904703a03403303002f02d02c02602502402202001f01b01a01901601501401301201101000e00d00a009008007006005004003002001)]),
  (42, [(42, 0x9407f07806405905705204904704503a03403302d02b02602502302202101f01b01a01901801701601501201101000d00b009008007006005004003002001)]),
  (43, [(43, 0x7e07507406e05f05e05d05203f03e03803703403303002e02c02a02802502402201f01a01801701401201101000e00d00c00b009008007006005004003002001)]),
  (44, [(44, 0x7d07b06e06405204704303903703502d02902602402302202102001f01e01d01901801701601501301201101000e00d00c00b00a009008007006005004003002001)]),
  (45, [(45, 0xb70b40b309308606105704d04c04804704103d03903703303102c02502302101e01d01b01901701601501401201101000d00c00b00a009008007006005004003002001)]),
  (46, [(46, 0xbf0a007d07305f05305004504304103e03d03b03002e02c02b02a02902702402102001f01e01901801701601401201101000f00e00d00c009008007006005004003002001)]),
  (47, [(47, 0xb907507105405304f04d04904304104003d03a03903503002d02c02802602402201f01d01c01a01801601401201101000f00e00d00c00b00a009008007006005004003002001)]),
  (48, [(48, 0xc20c00a507a06a05a04e04304204003b03a03403303202f02d02c02a02802302102001e01d01a01801701601301201101000f00e00d00c00b00a009008007006005004003002001)]),
  (49, [(49, 0xa609407706705a05904e04303e03d03803703303103002f02c02802502402302202102001d01c01b01801701601401301201101000f00e00d00c00b009008007006005004003002001)]),
  (50, [(50, 0x10509d08f07c07006d06706605805105004904704003c03a03603303103002f02e02c02b02602502201f01d01c01b01601501301201000f00d00c00b00a009008007006005004003002001)]),
  (51, [(51, 0x17a10608907106e06206106005c05b05505204504104003e03b03002f02e02d02a02101f01d01c01b01a01901801701601501401301101000f00e00d00c00b009008007006005004003002001)]),
  (52, [(52, 0xe60be0b009f09908306b06806505605405104d04a03a03903803703403102f02e02d02802101e01d01c01b01a01801701501401201101000f00e00d00c00b00a009008007006005004003002001)])
]
set_option maxRecDepth 8192 in
private theorem grp0_ok : checkGroup 1 52 grpData0 = true := by decide +kernel
private def grpData1 : List (ℕ × List (ℕ × ℕ)) := [
  (53, [(53, 0x1161020a608408307606205a05605204f04e04b04904604203b03a03703603403303202f02e02d02c02802102001d01c01b01a01901601101000f00e00d00c00b00a009008007006005004003002001)]),
  (54, [(54, 0xcb0a409b08808708307906c06a06506105405305204804403a03903703403102f02e02d02602102001e01d01c01b01a01901701601501201101000f00e00d00c00b00a009008007006005004003002001)]),
  (55, [(55, 0xc70a209a08f08b08208006906705e05704904804704404204003f03c03603102d02b02a02802702402302102001c01b01a01801701601401201101000f00e00d00c00b00a009008007006005004003002001)]),
  (56, [(56, 0xa109609508c07907807507306d06a06605e05d05905805104e04b04a04904303f03903503303203102f02c02a02902802702501d01c01a01901401101000f00e00d00c00b00a009008007006005004003002001)]),
  (57, [(57, 0x1250f00d30b30ad09e09409007607405c05905805705204d04804704604404003e03a03503403102c02902602502401f01d01c01b01a01901801701401301201000f00e00d00c00b00a009007006005004003002001)]),
  (58, [(58, 0x11e0fd0a609c09a07206f06b06205d05705204e04d04704503c03903603503303203103002f02c02b02a02902802702302001f01e01b01a01901801701601301201000f00e00d00c00b00a008007006005004003002001)]),
  (59, [(59, 0xaf09f09c08f08807e07206c06b06806305705604c04704403b03903703603303202f02d02a02902802702402202001f01e01d01c01b01a01901801601501401301201101000f00e00c00b00a008007006005004003002001)]),
  (60, [(60, 0x1120c50be09b09a09008707907807707306f06e06406205e05b05604703d03b03a03603503403202f02d02c02902802702001f01e01c01a01901801701601501401301101000f00e00c00b00a009008007006005004003002001)]),
  (61, [(61, 0x14a0dc0b609507a07607306e06906806606305f05a05505204c04604504304003f03e03d03703603203103002e02c02a02802702101f01e01c01b01a01901801701501301100f00e00d00c00b00a009008007006005004003002001)]),
  (62, [(62, 0x1ef0e90d80d60be09a09209007907606a06306205a05905405305204704504304203e03c03903503302d02c02b02802702602502402302001f01e01a01901801701401301201000f00e00d00c00b00a009008007006005004003002001)]),
  (63, [(63, 0x1590f60e80d308a08608207e07907407006f06b06505805705305205104f04d04903e03d03a03703603203002c02a02902702602402302202102001f01e01d01b01901601501401200f00e00d00c00b00a009008007006005004003002001)]),
  (64, [(64, 0x12d0f20eb0e60cc0c20b80a40a009609407c07106e06b06306205b05905805605505305204f04c04a04704504003f03403202902802702601e01d01b01a01901801601501401301101000f00e00d00c00b00a009008007006005004003002001)]),
  (65, [(64, 0xf00ef0bc0ad0a60a409608f07906306205405004f04e04c04804704504404304103e03d03c03a03503303203103002f02e02a02902602402202102001e01d01c01b01a01801701501000f00e00d00c00b00a009008007006005004003002001), (1, 0x115)]),
  (66, [(64, 0xc90c40ae0a909909808808107b07807707006b06a06605d05c05b05905805004a04704404003f03d03c03803603503303202f02c02a02602402302201e01d01c01a01901801401201100f00e00d00c00b00a009008007006005004003002001), (2, 0x1150f4)]),
  (67, [(64, 0x9308e07e07b07707407306906606405c05a05605504f04d04c04904404304103f03e03d03a03703503403102e02d02c02b02a02902802602402101f01e01d01b01a01901801701501301100f00e00d00c00b00a009007006005004003002001), (3, 0x1170fb0c8)]),
  (68, [(64, 0xb809008307e07d07006906806506405d05a05905305105004d04c04b04904504204104003d03b03a03903503403002f02d02b02802602502302201e01b01a01901801701601501401301000f00e00d00c00b00a009007006005004003002001), (4, 0x1321140ed0de)]),
  (69, [(64, 0xdd0db0bb0ad0a70a109c08908408107d07907607207107006406205c05505405004f04d04a04304003f03903703002e02d02c02a02802502001d01c01b01a01901801701501401301000f00e00d00c00b00a009008007006005004003002001), (5, 0x1471371150e50de)]),
  (70, [(64, 0x7c07806f06d06b06506306005f05a05905205004f04e04b04804604303f03e03c03b03703303203102f02c02a02802702602502402302202101e01d01c01b01901801501401301201000f00e00d00c00b00a009008007006005004003002001), (6, 0x16810f0ed0a509a089)]),
  (71, [(64, 0xa40a20a109a09408108007806a06606205f05e05905505204f04e04a04904304203f03e03b03903803703402e02802702402302202101f01e01d01c01b01a01801701601501401201100f00e00d00c00b00a009008007006005004003002001), (7, 0x1581291141100f50e90dc)]),
  (72, [(64, 0x8f08c08907c07a07807707607306906706405a05805505104f04804704303e03d03a03403203103002f02d02c02b02a02902802702602502302102001e01d01c01b01a01901801701401300f00d00c00b00a009008007006005004003002001), (8, 0x1cf1aa1371230b10a0099096)]),
  (73, [(64, 0x8c08207c07707607306906706405c05905805605305205004e04804304103e03b03a03503002f02b02a02902702602502402302101f01e01d01c01b01a01901801701501401301201100f00e00d00c00b00a009008007006005004003002001), (9, 0x15b1310f00de0dc0bc094093091)]),
  (74, [(64, 0x8c08808507b07807507207005705405305205004f04e04704604404103d03c03b03903703603303103002f02d02c02902602502202102001f01d01c01a01901801701601401301201101000f00e00d00c00b00a008007006005004003002001), (10, 0xf50eb0e20c90c10bf0ba0b709d09c)])
]
set_option maxRecDepth 8192 in
private theorem grp1_ok : checkGroup 53 74 grpData1 = true := by decide +kernel
private def grpData2 : List (ℕ × List (ℕ × ℕ)) := [
  (75, [(64, 0x8308207f07e07a07707207107006c06a06706406205305205104d04c04704604204103f03d03c03b03a03803603203102f02e02c02902502402202101c01b01a01801701501201101000f00e00d00c00b00a009008007006005004003002001), (11, 0x1490f20f00e50df0d60b409008d08a084)]),
  (76, [(64, 0x6806506306206106005d05705605505304c04b04604504104003c03b03903803703603503403002e02902802702602502402202102001f01e01d01c01b01a01801701501401301201000f00e00d00c00b00a009008007006005004003002001), (12, 0x12b1170d60d50cd0b60b10a808c07a06d06c)]),
  (77, [(64, 0x8107c07607206f06c06806705705605505004d04b04a04904804103e03a03903803703403303203002f02e02902802502402302001f01d01c01b01a01901801701601501401301201100f00e00d00c00b00a009008007006005004003002001), (13, 0x26814211d1040e70dc0d80bc0b50b409809408d)]),
  (78, [(64, 0x7e07607506c06806706105c05a05505105004504404103f03d03c03b03a03903803603302f02b02a02802702602502402302202102001e01d01c01b01a01901801701601501401301201101000e00d00c00b00a009007006005004003002001), (14, 0xff0fa0f40ed0d10cd0c90ba0b30a109e098091086)]),
  (79, [(64, 0x9609409108608407006e06b06606506005a05905705605204c04b04a04904604504404303d03a03903803703603503203002f02b02702402302101e01d01c01b01a01901801701601501301000e00d00c00b00a009008006005004003002001), (15, 0x1c512211d10b1060e60e50d60cf0b60b10b00a30a009b)]),
  (80, [(64, 0x7a07807707607507407206a06806706505905805405305104904604504204003c03b03703603503202b02a02702502402302202102001d01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008006005004003002001), (16, 0x1751701210c70c10aa0a309e09409309208c08908107d07b)]),
  (81, [(64, 0x7807607507206906806506206105f05b05905505305204a04704604504304104003e03a03903703603403202f02e02b02902602402302201f01d01c01b01a01901801701601501401301201100f00e00d00c00b00a009006005004003002001), (17, 0x17b15510c1051040fc0f40ed0cf0b80b70a109d09909609408b)]),
  (82, [(64, 0x7907407306e06d06806106005605305004f04904804704604504104003f03c03903803603503403303203103002a02902802702402302202101e01d01a01901801701601401301201101000e00d00c00b00a009008007006005004003002001), (18, 0x1eb16110a0fa0f60e50b80aa0a90a70a409f09a08e087084082081)]),
  (83, [(64, 0x7307106a06906806706305e05c05b05405305004f04e04d04804704604504404304204104003f03e03d03c03803603503402f02802702602502302201e01c01a01901701601501301201101000f00e00d00c00b00a009006005004003002001), (19, 0x13411b0fd0f90ce0cc0c30c20bb0a70a10a0095094091086080079078)]),
  (84, [(64, 0x6a06706606506005905705605405305204f04e04c04b04a04904804604404204003f03e03c03b03a03903803703603503403202f02902302201e01d01c01a01901801701601501401301201100e00d00c00b00a009008006005004003002001), (20, 0x1180f70f40b90af0aa0a509d09a09909709208e08d08808508007e074070)]),
  (85, [(64, 0x7d07c07407106a06606506306005305205104f04d04b04504303f03e03d03b03903803703403303203103002f02902802702602302202102001e01d01a01901701601501401301201101000f00e00d00c00b00a009008006005004003002001), (21, 0x1f70fe0fa0e60d60d50bd0bb0b70b60b40b30a80a609a09909609008f08e08c)]),
  (86, [(64, 0x7306906806306005a05805505305104c04904804704404304204103f03e03c03b03a03903803703403302f02c02902602502402202001f01c01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (22, 0x1be1b814a0fd0de0d60d20cf0ca0c50bd0b10a90a40a109e08f08e08d08a07e077)]),
  (87, [(64, 0x7b07206c06606205f05605405104e04c04b04a04404103f03d03b03a03703503403303002d02902802702602402202102001f01e01d01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (23, 0x21a2121291050dd0d60d50d10ab0a90a80a309a09309208e08a08908808307e07d07c)]),
  (88, [(64, 0x5d05805605105004d04c04b04904804404204104003f03e03d03c03a03703503403303202f02e02d02b02902802402302202102001f01e01d01c01a01801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (24, 0x18e18a13d12a1060d00b70b50b20b00ad0a709809409309008d08b08908607b071066061)]),
  (89, [(64, 0x7706c06b06205e05a05705405304f04e04d04b04a04904804704504304103f03e03d03c03803503303203103002c02602502302202102001d01c01a01901801701601501401301201101000f00d00c00b00a009008007006005004003002001), (25, 0x16c16515813a10f10d0fe0d90d80d60c50c30b40af0a90a80a709709609208f08d08c07c07a)]),
  (90, [(64, 0x8208107c07a07607407207106806506005e05d05a05805605504b04704303f03e03d03c03b03a03703503403303203102d02802702602402302202101f01e01d01801701601501401101000f00e00d00c00b00a009008006005004003002001), (26, 0x21817116815f15b1541300f50c80c00bf0bb0ba0ae0a909c09409309209008f08e08d088087086)])
]
set_option maxRecDepth 8192 in
private theorem grp2_ok : checkGroup 75 90 grpData2 = true := by decide +kernel
private def grpData3 : List (ℕ × List (ℕ × ℕ)) := [
  (91, [(64, 0x7407006d06205c05a05905605305204d04c04904804604504404203f03e03d03c03a03903703403303203102f02c02a02602302202102001f01e01d01c01b01901801701601501401101000f00e00d00c00b00a009008006005004003002001), (27, 0x15a13b11a1150fb0fa0f30ef0e30da0d50c90bd0ba0b90b70b20a80a709809608d08a08908808507b)]),
  (92, [(64, 0x7607406f06d06c05a05505405105004d04c04804704304204104003e03d03c03b03703603503403303203103002a02802602402302001f01e01c01b01a01901801701601501401201101000f00d00c00b00a009008007006005004003002001), (28, 0x1fe16c1671251150e80dc0cd0c80ba0b10aa0a70a109d09b09a09909809108e08c08708608307f07a077)]),
  (93, [(64, 0x7207106d06206005905505004e04a04204104003e03d03a03903803603403303203002f02c02b02902802602502402302202102001f01e01d01c01b01a01701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (29, 0x21a15413511511410a1080ef0e50cb0c00bb0b90b70b50ae0aa0a009709509108e089088084083080079073)]),
  (94, [(64, 0x5b05a05805405205105004d04c04a04704003e03d03c03903803603503403303203103002f02d02b02a02702602502402302202001f01e01d01c01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (30, 0x13412b10d0f90eb0d60d20ca0c20ba0b60a209509008d08307f07c07607407307207107006806706506105d05c)]),
  (95, [(64, 0x7106b06306206105f05a05705405204e04c04b04904804704604403d03c03b03a03903703603203103002f02d02c02b02902602502302001f01e01d01b01801601501401301201101000f00e00d00c00b00a009008007006005004003002001), (31, 0x1bd18f12610d0ec0e30d20cf0cc0c30bd0b40ab09f09a09509408e08d08508308108007f07e07d07c07b078074073)]),
  (96, [(64, 0x5c05b05a05905505405004e04c04a04904604404304203f03e03d03c03b03a03703603503403303203103002f02d02b02802702402102001f01e01d01c01a01901701601501401301201000f00d00c00b00a009008007006005004003002001), (32, 0x18617515914e12d10c10a0f90ea0e80df0d40d20c70b30a709b09309208f08708508208108007c07b07706f06c061060)]),
  (97, [(64, 0x5705605105004d04b04904704604504003f03d03c03a03803703603503403303203103002f02e02d02802702602402302202102001f01e01d01c01b01a01901601501401301201101000f00e00d00c00b00a009008007006005004003002001), (33, 0x17813212b11a1080f70e80db0d60d00b40b00ac0a90a809408b08508107f07e07d07b07a07507407106806606105e05c05b)]),
  (98, [(64, 0x6a06706306106005605405305204d04c04a04904704604404103b03703603503403303203103002f02d02b02a02902702602502402001f01e01d01c01901801701601501401301201101000f00e00c00b00a009008007006005004003002001), (34, 0x14e13712711b0f20eb0e80d80d70d40cc0c30c20c10be0b90b30ae0a209a08a08808408207d07a07907807207107006f06e06d)]),
  (99, [(64, 0x5b05805605505204f04b04a04804604404304103f03e03c03b03903703603403303103002f02d02c02b02802702602502402301f01e01d01c01b01a01901801701601501401301101000f00e00d00c00b00a009008007006005004003002001), (35, 0x19116c1521351221050f10d60ca0c90c00bc0b90b10ad0a70a60a40a20a109908808708308107e07a07107006f06c06906706605f)]),
  (100, [(64, 0x6f06e06c06b06406305c05905605505104f04d04604504404203e03c03b03a03803603503403303202f02d02c02a02902802602502302102001e01d01c01b01901801701601501401301101000e00d00c00b00a009008006005004003002001), (36, 0x1a018d17311b11a11711511210e0ed0e80e50e30cc0c40b60b40b00af0ae0ac0a90a309e09d09109008b08a08007c07b07a079076070)]),
  (101, [(64, 0x5505405305105004f04e04c04a04904704604504404204103e03d03c03b03a03903803603503303203103002f02c02b02a02802602302201e01d01c01b01901801701601501401301201101000e00d00b00a009008007006005004003002001), (37, 0x1e81a117f17e16e16815214112f12b1201121100df0de0da0c40af0ae0ab0a009f09309108d08308206f06e06d06c06b06a06906205f056)]),
  (102, [(64, 0x6706605905705605505404f04504404204003f03e03c03b03a03903703603503303103002f02e02d02c02b02902802502402001f01e01d01c01b01a01901801701601501401301201100f00e00d00c00b00a009008007006005004003002001), (38, 0x27e19e17315714513e1231121020fe0de0d60d50c40bf0bd0bc0ad0a80a509f09509309209108f08e08307907807407206f06e06c06b069068)]),
  (103, [(64, 0x6606506305905605405105004d04c04804003e03d03c03b03a03903803603503403203103002f02e02d02c02b02a02802702502402001e01c01b01a01801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (39, 0x1ee19d19015114614413b12111b11210d10a0f10e50dc0d80d60ca0c90bd0b10a40a30a10a008708208007c07907807707407306e06d06c068067)]),
  (104, [(64, 0x6406205f05e05d05805405304c04804604504304103f03e03d03c03b03a03903803403303203102f02e02b02a02902702502402302001f01d01c01a01801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (40, 0x14f12b11f1060fb0f40ee0e00dc0d70d10cf0ba0b90ac0a909e09d09909308c08b08a08508308107e07d07807707607507407307207107006b06a068)])
]
set_option maxRecDepth 8192 in
private theorem grp3_ok : checkGroup 91 104 grpData3 = true := by decide +kernel
private def grpData4 : List (ℕ × List (ℕ × ℕ)) := [
  (105, [(64, 0x5a05805605405305104e04d04c04a04704404304204103f03c03b03a03903603503303203002f02e02d02c02b02a02802402302201f01e01d01c01b01a01701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (41, 0x18c18a18014d13a1391070f50e90e10da0d40c40c30bf0b80a80a50a109d09a09609209008d08b08a08308007707407107006f06c06b06a06906506405e)]),
  (106, [(64, 0x6105705405305204c04804404304203f03e03d03b03a03903803603503403303103002f02e02d02c02b02a02902802702402302202101d01c01b01a01901801701601501401301201101000f00e00d00b00a009008007006005004003002001), (42, 0x23d2221d01be19f13b13310e0f40ec0e60e50d10cc0bb0b10b00ab0a70a50a409f09409208f08d08c08b08908708408107d07c07b07807206f06a065064062)]),
  (107, [(64, 0x6e06806506406105e05d05c05a05605205004d04c04704604304204103c03b03a03903803603503402f02e02d02c02b02a02902402202102001e01d01b01a01801701501401301201000f00e00d00c00b00a009008007006005004003002001), (43, 0x27124920f19319017215d1511401341261040f30e40cf0ca0c50bf0be0ba0b60b40ae0ab0a409f09c08c08b08a08908608308208107d07a077076075074073072)]),
  (108, [(64, 0x5d05c05605505205105004f04e04a04604404304204103e03d03c03b03a03903803603503403202f02e02c02a02902702402302202102001d01c01b01a01901701601501401301201000f00e00d00c00b00a009008007006005004003002001), (44, 0x25a20e1fa18a16014813712111c11910f1041010fe0d90ce0c90b20ac0aa0a409c09909209109008b08a08608507d07b07907807407307106d06c068067065064063)]),
  (109, [(64, 0x5f05905705605405305205104f04c04a04604504404304003f03e03b03a03903803703503402f02e02b02a02902802702502402302202102001e01c01b01901801501401301201101000f00e00d00c00b00a009008007006005004003002001), (45, 0x34618417317216f14212c12211410f0f40ed0da0d90d70d20c10b20b10a90a70a309b09909709609208e08c08908707e07c07b07507107006f06c067066065064063060)]),
  (110, [(64, 0x5805605305205104f04d04904604504304204104003e03c03a03903803703303103002f02e02d02c02b02a02902802602402302202102001e01d01c01b01901801501401301201101000f00e00d00c00b00a009008007006005004003002001), (46, 0x26d1de1c919816f16d16815b14f12b12a1251141020dd0d80d10c70bc0b70ac0a70a60a309608a08908608508308208007c07807707307106c06b06a06606406306205e05d)]),
  (111, [(64, 0x6105a05705605505405305205004e04c04a04904804604504404304204103b03a03903803703403202f02e02d02c02902702602302201f01e01c01b01a01901801701501401301201000f00e00d00c00b00a009008007006005004003002001), (47, 0x25521a1b417c15012512212010d1010f80f60eb0d80d70d10cb0c70c10bc0b70b60b50ac0a80a60a409c09409309008f08908508407a07907607507407107006f06d06a065064)]),
  (112, [(64, 0x6b06a06806706606406306206106005b05905704d04c04b04a04604003e03c03b03a03803703603503403303203102f02e02d02c02b02902802702501b01a01901601501401301201000f00e00d00c00b00a009008007006005004003002001), (48, 0x1e01ae19c17a12011c1031010f50f40f30f20e40dc0da0d00cd0ca0c70c50b60b50b40ab0a60a20a10a009e09d09308f08d08608308007f07d07c07a07907807607507407306f06e)]),
  (113, [(64, 0x4f04c04b04a04904704504404204104003f03e03c03903803703603503403303203102f02e02d02c02b02a02902802702602502302201f01c01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (49, 0x28e20e1971841831801751581331201121071030ec0df0d90d60d50cc0c10b40af0a60a109b09909708908508408107f07c07807707307206d06706606506306206106005f055054051)]),
  (114, [(64, 0x4c04b04a04904804704404204103f03c03b03a03903803703603503403303202e02d02c02b02a02902802702602502402302202001f01e01d01b01a01901801601501401301201101000f00e00d00c00b00a009008007006005004003002001), (50, 0x2011fa1dd1d71911491471321191120fb0f50e20de0dc0d60cb0c40c30be0bc0b10af0ab0a70a20a109e09709008b08a08708007f07a07907807607207106e06a06506205f05805405304f)]),
  (115, [(64, 0x6706606406106005f05a05705605504f04b04904804704304204104003f03e03803703603403303102e02d02c02b02902802702602302202001e01d01c01a01901801701501401301201101000f00d00b00a009008007006005004003002001), (51, 0x2161e51af15f15614414312612412112011d1191181000e90e80e70e30e20de0db0ce0cb0c30bf0bc0bb0b00aa0a70a50a309e09a09509109008e08d08608507f07a07907507206f06d06a069)]),
  (116, [(64, 0x5705305205004f04e04d04c04b04904804604504304204104003f03a03903703603303203102d02c02b02a02902802702602102001f01e01d01c01b01a01901801601501401301201101000f00d00c00b00a009008007006005004003002001), (52, 0x2021b419218917517116316015f15414513c13a12e11611410e1071030ef0db0d80c90c80a70a60a109d09c09a09609409308f08c08508408308007f07d07907807707407306f06e06406306005d)])
]
set_option maxRecDepth 8192 in
private theorem grp4_ok : checkGroup 105 116 grpData4 = true := by decide +kernel
private def grpData5 : List (ℕ × List (ℕ × ℕ)) := [
  (117, [(64, 0x5b05805705605505205104f04e04804504404203f03e03c03b03803703603503303002f02e02d02c02b02802702602402302202102001e01d01c01b01a01901801701501401301201101000f00e00d00c00a009008007006005004003002001), (53, 0x29a27421016415515414614313b12f12211211110d1030f70d30ce0ca0c00bf0bb0b00a90a50a009f09b09509008f08808708608408208007f07e07c07a07907707307207006a06906806606205f05d)]),
  (118, [(64, 0x6105f05e05d05c05b05105004e04d04c04a04904804504404304003f03e03a03903803703603503403303102c02b02a02802702602202101c01b01a01901801601501401301201101000f00e00d00c00b00a009008007006005004003002001), (54, 0x3442501ad19c16d15f15815312c1281071040f70ee0e80e70e40df0da0c80c40bf0bd0bc0ba0b90b70b40ae09f09b09a09909709509409108f08e08908808308207f07e07c07b07607507107006e069062)]),
  (119, [(64, 0x6306005c05705605505405305205105004e04a04804604404104003f03e03b03a03903703603403303202f02c02b02a02902802702602502402201d01c01901801501401301201101000f00e00d00c00b00a009008007006005004003002001), (55, 0x2f02452191e81b718515214413f13e1261251020ff0f60f50e90e60e50df0da0d40ca0c70bf0bd0b90ad0a60a009e09d09809709208e08d08a08708208007e07c07a07707607507006e06c06a069068067065)]),
  (120, [(64, 0x5205105004d04c04904804704504303f03e03c03903803703603403303203103002f02e02d02c02b02a02802702602502402302202101f01d01c01b01a01901801601401301201101000f00e00d00c00b00a009008007006005004003002001), (56, 0x1ff17b16d14111310a1050fd0fc0fa0f40ef0eb0ea0cd0c80c50bc0b50aa0a90a70a50a20a009b09609109008e08c08908808708608508408208007d07607507207006f06e06d06b06906806706305f05e05d058)]),
  (121, [(64, 0x5805605205105004f04e04c04904704304003f03e03d03c03b03a03903803703603503303203002d02b02a02902802602502202102001e01d01c01b01a01901801701501401301201100f00e00d00c00b00a009008007006005004003002001), (57, 0x1c81b519e19518b17f17116515c15a15915114514313d11b1121020fa0ed0eb0ea0e90e60e30d70d30c80c70c50bc0b60a70a30a009e09909708b08708307e07b07607506f06c06b06706606406306206005d05c05a)]),
  (122, [(64, 0x5c05b05a05905505405004f04e04904804704604304204003d03b03a03703603503403303203102f02d02c02b02a02902602502302202001f01c01b01901801701601501401301201100f00e00d00c00b00a009008007006005004003002001), (58, 0x1fd1f019817717115b14713f13b13212212011e10a1060ff0fd0fa0ec0eb0e80e00d10ce0c30c20be0bb0b70b40b20aa0a50a109f09509008e08508408308208007b07407307207107006f06e06c06a06406306205e05d)]),
  (123, [(64, 0x5c05a05805705505104f04d04a04804604504304104003f03e03d03c03b03903803703503403203103002f02d02b02a02902802602502202102001f01b01a01801701601401301201101000f00e00d00c00a009008007006005004003002001), (59, 0x2152061db1a018d18716214f14513913513112e1211051041021010f10ee0eb0ea0e90e00d90d60d20cb0bf0b70b60b30b10af0a70a60a20a10a009f09708c08308208007c07b07a07707607507306e06d06c06906206105f)]),
  (124, [(64, 0x6306206105f05c05805605404e04d04904804704604404003e03c03b03a03903503403102f02d02b02a02902602502402302202101f01e01d01c01b01a01901801701601401301201101000f00e00d00c00a009008007006005004003002001), (60, 0x2541b91b01a81a217817615d1531481391301221161061010fe0fd0fb0f80f50e90e80e70e30e20e10e00d50d10d00c70c60c50c20bf0bd0ba0b70ae0ab0aa0a50a009f09609408e08408308208107c07907006f06d06c06b068)]),
  (125, [(64, 0x5c05b05a05905805505004e04b04a04904704604504404203e03d03c03a03703603503403303203103002f02c02b02a02902802702602502402302102001f01a01901801701601501401301201100f00e00a009008007006005004003002001), (61, 0x2811de1b31b217417015714e13512211b1091051000f70f20f00ef0eb0e80e70d20d10c50bd0bc0b60b20b00ad0a209b09a09609409209109008b08908308108007e07d07b07a07907807607207106f06e06b069068067065062061)]),
  (126, [(64, 0x6b06a06906205a05905105004f04b04a04804504404304104003f03e03d03c03b03a03803703603403103002f02d02c02b02902802602502401f01d01b01901801701601501401301201101000f00e00b00a009008007006005004003002001), (62, 0x2f31e11da19315f15813f13e13d13b12a1231211161061031020f80ef0e80e60e10e00de0dd0d80d40d30cf0cb0c70be0bd0b80b50af0ad0a90a209f09e09c09a09909109008d08c08a08708207f07b07a07907807507407106f06e06d)]),
  (127, [(64, 0x6105f05b05a05805405304f04c04504404303f03d03b03903803703603503403203103002f02e02c02b02902602502402302202102001f01d01c01b01a01901801701601401301201100f00e00d00c00b00a009008007006005004003002001), (63, 0x24b2151e71e21d41c91c01ac1901701691401361331321271261171091070ef0ed0e80e60e10dd0da0c70c60bd0bb0ba0b90b60b40b10af0ab0a80a20a109f09e09809709209008808608207d07c07907807607507407206f06d06c068064)])
]
set_option maxRecDepth 8192 in
private theorem grp5_ok : checkGroup 117 127 grpData5 = true := by decide +kernel
private def grpData6 : List (ℕ × List (ℕ × ℕ)) := [
  (128, [(64, 0x5305205004f04d04c04b04a04704404003e03d03c03703603503403303103002f02d02c02b02902802702602502402302202102001e01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0x2752502182141df1c71ad1751621531351281131080f70f20ee0eb0e10dc0da0d80ce0c60be0bc0ad0ab0a90a70a009e09c09b09909809709608f08e08b08908108007e07a07907807707607306e06d06b06606106005d05c05a057056055054)]),
  (129, [(64, 0x5505405305204e04b04704404104003f03e03d03c03b03603503403303203103002f02d02c02b02a02902802702602502402302202102001f01e01d01b01a01701501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0x2842271de1d61d01ce1bf1b518717717216f15414f12b11d1000f10f00ef0eb0ea0de0da0d60d40c40be0ba0b80b50b40b30a909f09e09b09a09609309108f08e08a08908808408307e07807206f06e06d06c06b06a06106005f05e05d05c059), (1, 0x2a2)]),
  (130, [(64, 0x5905805705505305204e04d04c04b04704604204103f03d03903803703603503403303102f02e02c02b02a02802702602502402202001f01e01d01c01b01901801701501301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0x2152141e21de1d81d61c61b51aa18216b16316115815414a14313c11211010f1071040f70e90e80e00de0dc0d20bb0b70b30b20af0ac0a80a70a609b09709509209008f08e08d08b08908407d07c07907807507306d06b06806506306206005e), (2, 0x2d126f)]),
  (131, [(64, 0x5205104f04d04a04704504404304104003d03b03803703603503403303203102f02e02d02c02b02a02802702602502402302202102001f01e01b01a01801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0x19c19b19518517717617516a16815315114912111010d0ff0fa0f90f30e80dd0db0da0d90d80d60d20d00cd0c20c10bc0b30b20ac0a90a509d09809608c08a08708408107e07807507307107006e06c06b06806706105e05c058057056054053), (3, 0x27e1fa1db)]),
  (132, [(64, 0x5205105004e04c04a04904604504404003c03a03903803703603503403303203102f02e02c02a02902802702602502402302202102001e01c01b01a01901801701601501301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0x1e51e31cf1b51b41a818216513812111b11411110f10e10b1071021010fc0f50ec0ea0e60dc0db0d10ca0c90c20bb0b90b70b10ad0a90a80a70a009709509309108b08a08908207f07b07a07707607207107006b06706206005e057056055053), (4, 0x24223c22e1f7)]),
  (133, [(64, 0x5c05a05705605505105004d04a04904704604504204104003f03d03b03a03903703503403303203102f02e02c02b02a02802602502402302202102001f01c01701601501401301201101000f00e00d00c00a009008007006005004003002001), (64, 0x17617516f16816415e14f14b13b13311e1161121091081010ff0f10ee0e60e50da0d90d50d30cf0ce0be0b70af0ae0ab0a80a70a60a40a109609509208f08e08b08908808608508308208108007e07807507207107006d06b06a06706606405f), (5, 0x2081f51df1cd1b8)]),
  (134, [(64, 0x5305205004f04e04c04b04a04704504404104003f03d03c03b03a03903803703403303203102f02e02d02c02b02a02902702602502402302202101f01d01a01801701601501401301201100f00e00d00c00a009008007006005004003002001), (64, 0x16214e14b13a13913813711c11b1181131111091080f60f10ec0eb0d90d80d00cc0c90c80c70c60c10c00bf0bc0b00af0ae0ac0ab0a90a70a50a109d09b09209008f08e08c08a08908808508107807607206a06906806706406305c056055054), (6, 0x1cc1c819c197171170)]),
  (135, [(64, 0x5205104d04c04b04904804204104003f03e03d03c03b03903803703603403303203103002f02e02d02b02a02602502402302202102001f01e01d01a01801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0x1a318c16f16e16b15e14e14c12a11e11d11a1191181171091071050f80f60e70e20e10e00d60d00ce0b50b30b20b00ad0ac0a50a309f09d09a09609509108d08c08b08808308007f07e07907707607507307106f06d06906606505d05a056055), (6, 0x26f2682371f11b71b5)]),
  (136, [(64, 0x5004d04c04a04904804604304204103f03e03d03c03903803603403303203103002f02e02d02b02902802702602502402302202102001e01d01c01a01901801601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0x18217b16d15b15714a14013713413212811c11a1071050f80f20e60db0d60d50d40cc0c40c20bf0bd0bc0bb0ba0b50b10af0ac0aa0a60a50a409d09909809509309008e08a08808708608107f07c07b07907006f06b06706505c05b059052051), (8, 0x2b22ae24f1d91a219b196185)]),
  (137, [(64, 0x5105004d04a04904704504304204104003f03d03c03b03803703603503303203103002f02e02d02c02a02802602502402302102001f01e01c01b01a01901801701601401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0x18217316f16d16b16a15f13f12712411a1030fe0f80ec0e50e40df0dd0db0d80d70d40ca0c90c70c30b00af0a209f09d09a09709609408f08c08b08a08908708608508307e07b07a07707507006f06e06c06b069066065064062057055054053), (9, 0x31b2f32e92b12111f51a119d183)])
]
set_option maxRecDepth 8192 in
private theorem grp6_ok : checkGroup 128 137 grpData6 = true := by decide +kernel
private def grpData7 : List (ℕ × List (ℕ × ℕ)) := [
  (138, [(64, 0x5105004f04e04b04904504204104003e03d03c03b03a03903803603503303203103002f02e02d02b02a02902802702602502402302001d01c01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0x19817116e16a16916015c15815715214914812010f1000fe0fb0ed0ec0e30e00dd0dc0db0da0d60cd0cc0c70c50c10bd0bb0b50b40b00af0aa0a50a30a009d09408a08408107e07c07707306f06e06c06606406205d05c05b058056054053052), (10, 0x37330824a21e1f41e91dd1cd1a31a2)]),
  (139, [(64, 0x5705605505305205105004e04b04904804604003f03e03a03903803703603503303203102f02e02d02b02902802702502402302202102001c01b01a01901701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0x15915514613e12b12512211211010d1080fc0f90f50f10eb0ea0e20de0d50cf0ca0c40c00bd0bc0b30b00af0ae0ad0ac0ab0aa0a40a30a20a109e09309209008a08908608508007d07a07707607307107006b06506406105f05d05c05b059058), (11, 0x22e20b1d81b91b71a319018e18d170168)]),
  (140, [(64, 0x5705405105004f04e04d04b04804404304104003f03e03c03b03a03903803703503203103002f02e02d02b02a02902802702502402302101f01e01b01a01901701601501401301201101000f00e00d00c00a009008007006005004003002001), (64, 0x1a214b14913b13913612f12912010e1071021000ff0f00e70de0da0d90d20d00cd0cb0ca0c90c50c30bc0bb0ba0b90b40ae0ac0ab0aa0a90a70a30a20a109e09208a08708508408307c07b07907707607506b06606406306105f05c05b05a059), (12, 0x32329f29829323c22b22a22320e2021d01b3)]),
  (141, [(64, 0x5b05a05505405205104f04e04d04b04804604504404104003f03d03c03b03a03903803703503102f02e02d02c02b02a02802702502402302202101f01e01d01c01901601501401301201101000f00e00d00c009008007006005004003002001), (64, 0x18117f17216715915515114b14513611d11b1131111101050ef0eb0e30de0dd0db0d80cd0cc0cb0c70c20c00bb0ba0b50b10ad0a90a60a50a40a20a009e09409108808408308208108007f07d07a07907807607507206606406306106005f05e), (13, 0x2a828326524d2041dc1d11c81c41b71aa19818d)]),
  (142, [(64, 0x5105004f04d04b04a04504404304204003f03d03c03b03a03803703603503303203103002f02e02c02b02902802702602502402302101f01c01b01a01901701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0x15b15a14914713f13813112912611f11c11910c10b0f80f70de0dc0d70cc0cb0ca0c90c80c40c10bc0b90b80b70b10ac0ab0aa0a60a50a30a109f09e09d09c09b09409008f08a08808708107f07d07907507406e06c06b06806506305c054052), (14, 0x2d42b129f2622471e21bf1bd1a719e19618f180174)]),
  (143, [(64, 0x5405205004f04d04c04b04a04704604504404304104003f03c03a03903803703503403102f02e02d02c02b02a02902702402302202102001f01d01c01b01901801701501401301201101000f00e00d00c00a009008007006005004003002001), (64, 0x14714614413e13713413112512311d11711510c10a0fb0f70ee0ec0e80e10dc0db0d90d80d60d40cb0ca0bb0ba0b80b70b30aa0a90a50a40a109f09d09c09909409208908608508208108007a07907807507406f06e06c068066063062061055), (15, 0x2892782752482101dc1ac1a519d18217216c163154151)]),
  (144, [(64, 0x4f04d04b04a04904704604504404304003f03e03d03c03b03903803703603203103002f02e02d02c02a02902702402302202102001f01e01d01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0x11410c10a1091030fa0f90f00ea0de0dd0db0d50d40cd0c90c80c70c50c20b90b70b60b50b40b00af0ac0aa0a90a80a70a40a20a10a009f09e09d09b09008a08808708608508408108007907307206c06b06a06706306206005a058056055050), (15, 0x2a12872212071b319f19419317717614813b13212d12a)]),
  (145, [(64, 0x5305205004f04d04c04b04904704304003f03e03d03b03903703603503403203103002f02e02d02c02b02a02902702602402302202101f01e01d01a01901801701601501401301201101000f00e00d00c00b009008007006005004003002001), (64, 0x15313b13813713312f12e12c11610a1081071060f40db0d20cd0cc0ca0c90c70c60c30c20c10be0ba0b90b70b60ad0ac0a80a60a009f09e09d09b09209008708608508408007f07e07907807707307207107006b067066064063061060055054), (17, 0x31d2f42ab2141ff1f31e51d71c61c01b51a619018617e17a16a)]),
  (146, [(64, 0x4d04a04904604404304104003f03e03c03b03a03903703603303203103002f02e02d02c02b02a02902802702602502402302202102001f01e01d01c01b01901801601501401301201101000f00e00d00c00a009008007006005004003002001), (64, 0x12b12311a1121091071061051030f30f10ef0e40d90d70d50d40d10cc0c80c50c20bf0bd0b80b70ac0aa0a80a209f09e09b09a09408f08608508407f07e07c07a07807707307106f06e06706606506406005e05a05805705605505305204f04e), (18, 0x2512152091e71ad1a319218e18017c17315014613c13513012f12e)])
]
set_option maxRecDepth 8192 in
private theorem grp7_ok : checkGroup 138 146 grpData7 = true := by decide +kernel
private def grpData8 : List (ℕ × List (ℕ × ℕ)) := [
  (147, [(64, 0x4e04d04c04b04a04904804604404304204104003f03e03a03903803703603503303203103002f02e02d02c02b02902802702602402302202001f01e01d01c01a01901801701501301201101000e00d00c00b009008007006005004003002001), (64, 0x13f12811911811510d1061041010fe0fc0f80f70ef0ee0ed0e50d70d60d50d40d20d00cf0c90c70c60c30c20c00bc0bb0b70b60b20ae0a709e09d09c09309008e08408208107e07b07907707607407106f06e06d06c06b06606505f05b058056), (19, 0x3042a32562532131e11e01ca1c41bf1b11a5198195184174173152147)]),
  (148, [(64, 0x5c05b05204f04e04d04c04b04804604404304204003e03c03b03a03903803703503403103002f02e02d02c02a02902802702602302202102001f01e01b01a01801601501401301201101000e00d00c00b00a009008007006005004003002001), (64, 0x13312a12712612111811010a0fc0fa0f90f00e50e10dd0db0da0d90d80d40d10cb0c80c70c40c00bf0bd0bc0b40b10ad0ac0aa0a60a40a009f09d09c09a09909709608f08808508308107907807607507207107006f06906806606506105f05d), (20, 0x34f24b2442091a51a119819619218017b16f16415c14c14a14813c13b138)]),
  (149, [(64, 0x4e04d04c04b04a04904804704504404304104003e03d03b03803703603503303203002f02e02d02c02902802702602302202102001f01e01d01c01b01a01801601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0x13713012a12410f0ff0f70f40ef0e70e40e20e10da0d90d80d70d40d20cf0ce0cd0ca0c90c60bf0bc0b50b30b10ae0a80a309f09d09c09408b08808608408208108007d07c07b07a07807407107006c06a06606506406005b05a058055054052), (21, 0x34d2cf26825522920f2021e51df1d21cd1c61b91a819619517d17515514e147)]),
  (150, [(64, 0x4d04b04a04804704604504404204104003f03e03d03903803703603503303203103002f02e02d02c02a02902802702602402302202101f01e01d01c01b01901801701601401301201101000f00e00d00c00a009008007006005004003002001), (64, 0x12312111f10f10c0fe0f00ef0ee0ea0e90d70d10cd0cc0c30c00bd0bb0ba0b90b50b40b20a70a50a30a109d09b09a09809509209008e08d08c08b08a08708408108007f07d07907807607107006f06d06b06905f05e05d05a05905705505004e), (22, 0x2bf2552532302231cd19f19418f15d15815515414e14814714113e13513012f12e)]),
  (151, [(64, 0x5305205104d04c04b04904704604204103f03c03b03a03803703603403303203002e02d02c02a02902802702602402302201f01e01d01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0x11c11411210a1060fe0fd0f70ef0ee0ec0ea0e90e30da0d60d10ce0cd0cc0c50c40be0bd0bc0bb0ba0b90b80b60b20ab0a90a70a30a009f09e09909509108e08d08b08a08908208007f07e07c07807107006c06606506305e05b05a058056054), (23, 0x3452e722120f2001ff1dc1c519b19418117016315415114714514314112b12a12411e)]),
  (152, [(64, 0x5104f04d04c04b04804704604404304003f03e03d03c03b03903603503403303203103002f02e02d02c02b02902802702602302202102001e01d01c01b01a01801701501401301201101000f00e00d00c00a009008007006005004003002001), (64, 0xfd0fb0f70f60ee0e90e80e60e50da0d90d60d40d30d00cf0c60c50c20c10c00bf0bd0b90b80b30ac0aa0a90a80a70a60a20a009f09709309109008e08d08c08a08808508408307f07e07b07207106d06c06b06806606506306205f05c05b054), (23, 0x2a822c22021f1ec1a41a317d17616914c14a14614514414313412711911810d10b0ff)]),
  (153, [(64, 0x4d04c04b04a04904804704604504104003f03e03d03c03b03803703603503403303102f02e02d02c02b02a02902702602502402202102001e01d01b01a01801701601501401301201101000f00e00d00c00b009008007006005004003002001), (64, 0xf90f40f10eb0e30e10df0dd0db0d80d30cf0ce0c70c20bb0b90b80b50b20af0ae0a70a60a20a009f09e09709409209109008e08d08a08308208107f07e07d07c07b07907507307107006e06d06c06a06606506206105f05d05a059055054050), (25, 0x31327126a2632452441cb1c317b17016c16714514313e13713413213011711611210e109108)]),
  (154, [(64, 0x5a05405305205104e04c04b04a04904304204003e03b03903703603503402f02e02d02c02b02a02902802702602502402302202001f01e01d01c01a01901801701601401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0x12c12011f11e11311010f10d10c1091051040ff0f90f50e70e60e10dc0d90d80d50cd0cc0c90c40c10b90b70b20b10ab0a80a70a60a50a10a009f09e09509309008c08b08a08208107f07d07b07a07707406e06c06b06a06906406206005e05c), (26, 0x2ec2c128125020b1f01e81cc1bd1a619318d15b15615515115014f14c14514213c13813413212f)]),
  (155, [(64, 0x5905805505405205104e04a04904304103e03d03903603503403303103002f02e02d02c02b02a02902802702602502402302202102001f01e01d01b01a01901801601501401201101000f00e00d00c00b00a009008007006005004003002001), (64, 0x11511210c10a0f80eb0e50dd0d60d30cd0cc0cb0ca0c70c60c10ba0b60b50b10b00af0a60a50a30a009f09e09c09b09a09909409209109008f08d08a08808308208108007d07c07a07807407307006e06d06c06b06a06606306005f05c05b05a), (26, 0x2e828327024f2311ed1da1c61ac1a419c19419218518318117d15915114013f12512111e11d118)])
]
set_option maxRecDepth 8192 in
private theorem grp8_ok : checkGroup 147 155 grpData8 = true := by decide +kernel
private def grpData9 : List (ℕ × List (ℕ × ℕ)) := [
  (156, [(64, 0x5205104f04c04b04a04904804704504404304203f03e03d03b03a03803603503403303202f02e02d02c02b02902802702602502202102001e01d01c01b01801601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0x12e11310b1071050ff0f70ee0e20e00df0d50d30d10cc0cb0c40c10b90b50b40a60a50a009e09d09c09b09a09809709409208f08e08a08308208108007f07e07d07c07b07a07606c06b06a06906706606406306005f05e05d05a059057056055), (27, 0x29621620e1f41d51a419518818718518318217f17816315f15a15414d14a14814714613f13d13b133)]),
  (157, [(64, 0x5205105004e04c04a04904804704504203f03e03b03a03703603503403203103002e02d02c02b02a02902802602502302202102001f01e01d01c01b01901801701601501301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xf10ed0ec0e60e30e00dd0d20cd0c90c70c60c50c40bc0b80b70b60b30af0ae0ab0aa0a309e09a09909509108f08e08c08a08908808708508408207f07e07a07707607407306d06b06a06906806506406306205f05e05d05c05b059058057054), (29, 0x30b2a826c25a24f2372352222141fd1e51d71c71aa18918117116215114813b12412312111911610a0ff0fe)]),
  (158, [(64, 0x5205105004f04d04c04b04a04904804704404304204104003d03c03a03803703503403303203002d02c02b02902802702602502402302202102001f01e01d01c01b01901801501401201101000f00e00d00c00b008007006005004003002001), (64, 0x1111101081071010fe0fc0fb0ec0eb0e80e40e30dd0d50d20cd0cb0c60c40b80b50b30af0ad0ab0a40a109e09c09b09909809509209108d08908808708408308107f07e07b07307206e06c06b06a06906806406206005f05e05b059058057054), (29, 0x3102dd2a62452352031ee1d61cf1c51c21ba1af19c18418117116c16a15e14113813012c12911f11d11b118)]),
  (159, [(64, 0x5004f04e04c04b04904804704504404103f03e03d03c03a03803703503403203103002f02e02d02c02b02a02902602502402202102001f01e01d01c01b01a01901801701601401201101000f00e00d00c00b009008007006005004003002001), (64, 0x11611410e1081070fd0f20ef0e80e70e40e30e10d40d20c80c70c30b90b70b40b10af0ad0a70a50a40a30a209e09b09909809709609409309108d08c08408208107f07e07d07a07807607206f06b06906806605e05d05b05a058057056052051), (30, 0x3002e82a927925023b23622422221a1ff1e81d61d11b91b018916e16116015f15e14e14614514413813512811b)]),
  (160, [(64, 0x4e04d04c04b04a04904804604504404304204104003e03d03c03b03a03903703503403303102d02c02b02a02502402302202102001f01e01d01c01b01a01901801701601501401201101000e00d00c00b00a009008007006005004003002001), (64, 0x1041031010fd0f10e80e70e00dc0da0d50d30ce0c50c20c10bf0bb0b80b60b20ae0ac0a50a20a109909709609309208f08e08c08b08a08808708507e07d07c07907806f06e06b06a06906806706306105e05d05c05b05905805505205105004f), (29, 0x2e92db2b229f27c23923822e2271ca1c31a119917517217116414c14413913311c11b11810d10b109106105)]),
  (161, [(64, 0x4f04e04d04b04804704604504404304203f03e03d03b03a03903403303203002e02d02c02b02a02902802702602502402302202102001f01e01d01c01b01a01901701501301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xef0ee0ea0e90e70e50e10df0da0d90d80d70d20c70c60c20c10bc0ba0b70b50b40b20b10ad0ac0ab0a60a50a40a30a20a10a009f09b09608e08b08508207f07d07707407106e06c06906806606406306105e05d05c05b05a059056055053050), (33, 0x2c52a62982852732542431dc1cc1a319419218517616e16c16516416315814e14b13e13c13713212112011111010c10a0fe)]),
  (162, [(64, 0x5405004f04e04b04a04904804704604504404304204104003c03b03903703403303102f02d02c02b02902802502402302202102001f01d01c01b01a01901801701601501301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0x1041010f90f10eb0e50e20e00de0db0d80d60d00cf0ca0c30c20c10c00bd0bb0b90b80b60b50b30b20b00ad0a90a50a40a109c09709609509409309108d08b08808608508208107e07d07b07a06806706606406306005f05d05c05b05a058055), (33, 0x2d52ad26224a24123722321d21320a1ff1c919d19118818718617a16b16716615f15a14e14a14613d13213112712010a108)]),
  (163, [(64, 0x5104e04d04a04904804704504404304204103e03d03c03a03903803703603403303203103002c02b02902802702602402302202102001f01d01c01b01a01901701501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0x1020fe0f50f30e70e50e40d90d60ce0c90c70c50c40c30bd0b70b50b30b20b10ad0ac0a90a80a40a30a109f09d09b09909809709609509408e08c08a08608407f07e07c07907607407306d06b06a06906806706406306205f05e05c05b055054), (34, 0x2ce28c24621521020f2031ef1eb1dd1c418717917617317216c16315d15914c14614414213e13d13813711511410d109108107)])
]
set_option maxRecDepth 8192 in
private theorem grp9_ok : checkGroup 156 163 grpData9 = true := by decide +kernel
private def grpData10 : List (ℕ × List (ℕ × ℕ)) := [
  (164, [(64, 0x4a04904804704604504304204103e03d03b03a03803703403303203103002f02e02d02c02b02902802602502402302202102001f01e01d01c01b01a01901801701601501401201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xdd0d40cb0c60c50c40c00be0bd0bc0b60b50b10af0aa0a80a60a30a209f09e09b09a09909809509409108a08808508308007f07d07b07a07707607407306e06c06906806706506305e05d05c05b05a05905805705505305205105004e04d04c), (35, 0x2bc24023e22f1d11cb1b41ac19018e18116d16416215f15c15815215014c14b14913512f12d12712211811410e0f80f20eb0ea0e2)]),
  (165, [(64, 0x5905705605204f04e04b04904704504404304204103e03903703603503303203103002f02e02d02c02b02a02902802702502302202102001f01d01c01b01901801701601501401201101000f00e00d00c00b009008007006005004003002001), (64, 0xfa0f70f20eb0e90e20e10e00df0de0dc0d80ce0cb0c70c30c00bf0bc0bb0b70b40b20ae0a90a60a30a209f09d09b09309209109008f08b08908808608208107c07a07907807707507106e06d06c06806706606506206105f05e05d05c05b05a), (36, 0x2ff29f29b28725e2412352302121d319819717e17817617016f16215b15815615114914614414113a13912f12b11b11310d1071060fd)]),
  (166, [(64, 0x5605505405004e04d04c04a04904804604504404304104003d03c03903603503403302f02e02c02b02a02902802702602502402302202102001f01e01d01c01b01a01701501401301201100f00e00d00c00b009008007006005004003002001), (64, 0xfc0fb0f60f40f20ea0e90e80e60e30df0da0d10cb0c30c10c00be0bc0bb0b10ad0aa0a80a60a50a30a209e09d09a09709609408f08e08c08b08908808708607e07c07a07507307207106e06d06c06806706606506406206105d05a059058057), (38, 0x2c324a23b1e11de1ba1b318b18a18818017d16e16b16416015915815215014e14113e13a13713613213012f12912411610a1081051021000fe)]),
  (167, [(64, 0x5905805705605505404e04d04804704404304204104003c03903603503303202f02e02d02c02b02902802702602402302202102001f01e01d01c01b01a01801701601501401201101000f00e00d00c00b00a009008007006005004003002001), (64, 0x1000fb0fa0f70e80e40df0de0d80d70d50d30c80c50be0bd0bb0b60b30ae0ac0a80a70a60a50a40a20a009f09e09d09b09909809709609409309209109008d08808708407c07b07907407306f06d06b06a06706606506306206005e05d05c05a), (38, 0x28c26225824a23522b1e71dc1da1c81c11b41ac1a819f19d18c18718618117917816916715f14e14d14314013d13612e12c12912212111d106)]),
  (168, [(64, 0x4d04a04904704604504404304104003f03c03a03903803503303203103002f02e02d02b02a02902802702602502402302202102001f01e01d01c01b01a01901801601501301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xdc0db0d90d70d30d20d10cf0ce0cc0c90c20c10c00bd0b40b10af0a80a60a50a40a20a109f09e09a09909809709609209008f08e08c08608508408308207d07b07a07707507107006c06b06806606506406306005e05c05b05905705605504e), (38, 0x2972582342332102021fe1f31d81ab1a319c17717416a16715e15b15014713a13813613513413313112511a1041000f50f40ef0e90e80df0de)]),
  (169, [(64, 0x5304e04d04c04b04a04804704604404304204104003f03c03703503403303203002e02d02c02b02a02902802702502402302202102001f01d01c01b01a01801701601501301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xd90d80d40c60c50c40c30c20bb0ba0b80b50b30b00af0ae0ac0ab0aa0a80a60a40a209f09e09c09709609308f08b08a08808708608408208107f07b07a07707607407207006f06c06b06906806706606506406306106005e05c05b05a059054), (41, 0x2cb2b92b42a72472241c61bd1a61a217c17616015714e14b14914714614214113a13413313112b12712511b10e1081030f80f40f30eb0ea0e70e40dc0da)]),
  (170, [(64, 0x5905605505405305204e04d04c04b04a04804704604404304204104003e03c03b03a03903503303002f02d02b02a02902702602302102001f01d01c01b01a01901801701401301101000f00e00d00c00b00a009008007006005004003002001), (64, 0xdb0da0cf0ce0cd0cb0c90c70c60c50c20c10bb0b90b80b70b60af0ad0ab0aa0a90a70a60a50a40a10a009e09d09a09909509409309209008f08d08b08808508408308007f07d07a07907807707407307207106f06e06c06b06806005c05b05a), (40, 0x26424622c2211e91d01c31bf1bc1b91b71a118816a16215a15614714114013d1381351341331301221171061030fd0f90f40f30f20e60e50e30e10dc)]),
  (171, [(64, 0x5905805705505004d04c04b04a04804704604504404304204104003903803503403303203103002f02e02d02b02a02902702602502302202001f01d01c01b01a01901801601301101000f00e00d00c00b00a009008007006005004003002001), (64, 0xe60e10db0da0d90d80cf0cd0cb0ca0c60c50c20bf0be0bc0ba0b90b80b60b40b30ad0aa0a80a60a50a409f09e09d09c09809609208e08d08a08908808608508408308107f07807707607307006f06e06c06b06a06806206005f05d05c05b05a), (40, 0x22b20c2052031d91d31bf1b61a618718217f17e17d17416f16e15b15415114c1491441431411401361351331291231181141031000f70f50f20eb0ea)])
]
set_option maxRecDepth 8192 in
private theorem grp10_ok : checkGroup 164 171 grpData10 = true := by decide +kernel
private def grpData11 : List (ℕ × List (ℕ × ℕ)) := [
  (172, [(64, 0x5405305205104f04e04d04c04a04804704604504404203f03b03803703403303103002f02d02c02a02902702602502402202101f01e01d01c01b01a01901801601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xe40e00df0dd0dc0da0d90d30ce0cd0c60c50c40c20bf0bc0b90b40b20ae0ad0ac0aa0a80a70a50a40a30a10a009f09c09b09509409308d08708608408308207e07d07907607507407006f06e06d06b06906806606506206106005d05b05a055), (42, 0x2f629027e27125f25d24c2142081d71c51c31b51a619a18718117a17216e16a16815915515415014e14714314012712011a11711611410e0fc0f60f10f00ed)]),
  (173, [(64, 0x5705605505405304f04e04904704604504204103f03b03a03903303203102f02e02d02c02b02a02902802702602502302202101f01e01d01c01b01a01901801701601501401301101000f00e00d00c00b00a009008007006005004003002001), (64, 0xde0d90d70d10cd0ca0c80c50c40c30c10bf0bc0bb0b80b30b10af0ad0ac0aa0a90a80a70a60a40a30a109e09809709609509108e08d08c08b08808708608408308208007e07d07a07907807607207106f06b06906206106005f05e05b05a059), (43, 0x2f22f124022020e1f51dc1db1d01b81a519e18f17b17a17517015d15014a14714514213913613313213112f12912712211e11511110d0f40f10f00ee0eb0e20e1)]),
  (174, [(64, 0x4904804704604504404304204104003f03e03a03903603503403303102f02e02d02c02b02a02902802702602502402202102001f01e01d01c01b01a01801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xd10d00ce0cb0c40c30be0b90b80b70b20b00ae0ad0a90a60a50a30a209909809609509209108c08b08a08908708508408308208108007e07907607207106c06b06806606506406206005f05b05a05905805705505405305205004e04d04c04b), (44, 0x26025825723f2221f11d01c31b81b31af19f19817417216415615114f14e13e13d13612e12d11511411110f10e10d1090fe0fa0f40f10ee0ea0de0dc0da0d70d50d2)]),
  (175, [(64, 0x5204f04d04b04a04904804704604504304204104003f03e03d03a03903803703603303102e02c02b02a02902702602502402302202001f01e01d01c01b01a01901801601401201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xe80e40de0dc0d60d10ce0c70c40c20be0bb0b90b70b50b30b20ab0a90a80a70a60a50a40a309f09909709609409309108d08b08808708508408107f07c07a07807707607507206f06b06a06906806606506406206005c05b05a059057055054), (45, 0x2a92782602011f01da1d51c91c61c51bb1b11ae19f19819619319018f18317a16416215f15815315014e14a14614313913712a12612511b11110f10e1080fb0f00ee0ea)]),
  (176, [(64, 0x5405205004f04d04c04b04a04904804704604504304104003e03a03903803603303202c02b02902802702602502402202102001f01e01d01c01b01a01901801701601501401201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xcc0ca0c80c70c60c50c10bc0b90b80b70b60b10ae0a90a50a40a30a109f09a09709609509209109008f08c08908408308108007f07e07c07807607507307106e06d06c06b06a06906806706506406306206105f05c05b05a059058057056055), (45, 0x2cb2a129128226626025223d2221f11d11a81a719a19518616e16516015215014714213c13713412411f11a11911410c10b0fb0f70f50f20ef0e70e10df0d80d50d00cf)]),
  (177, [(64, 0x4d04b04904804704604504304204104003f03e03d03a03903803703503403303203002d02c02b02a02902802702602502402102001f01e01d01c01b01a01801601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xd70d40d10d00cf0ce0c70bf0be0b70b10b00af0ae0ad0aa0a90a80a70a30a20a10a009f09d09c09b09a09609509209109008d08808708508308108007f07e07907807707407006d06c06506406306206106005f05a05905605405205105004e), (46, 0x28025f2552482091db1d71c41c11b719618f18d17f17b17516416316215f15a15914e14c13612f12d12c12411b11710e10c1050f80f70f10e90e80e70e60e40e30df0dc0d9)]),
  (178, [(64, 0x4804704604504404304204104003f03e03d03c03b03a03903803703603303103002f02e02d02c02b02a02802702602502402202102001f01e01d01c01b01a01901801601501301101000f00e00d00c00b00a009008007006005004003002001), (64, 0xd50d10cf0c80c00be0bc0bb0ba0b80b70b60b30b00af0ae0ad0ac0aa0a80a40a10a009e09d09a09609509209109008908708308108007f07b07807407307207106d06c06b06a06906205f05d05a05905805705605505405305205104d04b049), (47, 0x28226324821a2111ff1d11be1bd1a318c18718518418117515e14314213713612c12b12612412212111d11a11611511410f10e10a1021010fd0f90f80f70f10f00ea0e90e80e6)]),
  (179, [(64, 0x4c04b04904804704604504304204104003f03d03b03903803703603503203103002f02e02d02b02a02902802702602502202102001f01e01c01b01a01901801701601501401301201101000f00e00d00c00b009008007006005004003002001), (64, 0xe60e00df0de0d60ce0c90c00bd0bb0b90b70b60b40b20b00ae0ac0a109f09d09809509409209008f08c08a08908808708608508408208108007f07e07d07c07a07907507407306e06d06c06b06906506306206105f05e05d057053052051050), (46, 0x2c92bf25e24c24b2331d51d11be1bd1a519a18d18416716416115114f14814314213a13613112f12b12912311e11d11a1171141131111081040fb0f80f60f50f40ee0eb0e7)])
]
set_option maxRecDepth 8192 in
private theorem grp11_ok : checkGroup 172 179 grpData11 = true := by decide +kernel
private def grpData12 : List (ℕ × List (ℕ × ℕ)) := [
  (180, [(64, 0x4e04a04904804704604504404304204104003e03d03c03b03a03903703503403103002f02d02c02b02a02902802702602502102001f01e01d01c01b01a01901801701401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xda0d90d70d40cd0c80c50c40c20bf0be0bd0b80b60b40af0aa0a80a70a60a509c09b09809509409109008f08e08a08608208107f07e07b07807507207106e06d06c06b06a06906606506406306106005f05e05d05c05805705505205105004f), (49, 0x29825823e22f21221120f2092001f11de1d31c51c219819119018d17016615e14d14b14514314013112d12a11911711611110c10b1071051030fb0f70f50f40ee0ec0e80e60e50e30e1)]),
  (181, [(64, 0x5105004d04c04904804704604404304204104003f03e03d03c03b03a03903803703303203002f02d02c02b02a02802702602502402202102001f01e01c01b01a01801701601501401000f00e00d00c00b00a009008007006005004003002001), (64, 0xdd0d30d10ce0ca0c80c30c10c00be0bd0b70b50b30b20af0ae0aa0a70a60a20a009d09c09b09909709409308f08e08d08c08808508408108007f07e07d07707607407307207106f06d06606306206105f05e05d05c05a058057056055054053), (52, 0x2c925c24423022f1fa1f51ea1e31e11d31cd1c81bc1b219f19218d18718116916816015f15b13a13813613513113012c12811e11a1171121111081041021000fc0f60f50f40f00eb0e90e40e30e2)]),
  (182, [(64, 0x4804704604504404304104003f03e03c03a03903803703503403103002f02e02d02c02b02a02902802702602502402302202102001f01e01d01c01b01a01901801701601501301101000f00e00d00c00b00a009008007006005004003002001), (64, 0xd20c80c70c20be0b90b80b60b50b40b00ad0ab0a90a60a50a10a009f09e09d09b09909809709509309008f08e08d08b08508407f07e07d07707306f06d06c06a06906706606506106005e05d05c05905705505405305205105004f04e04c04b), (49, 0x29b25823c1ff1fa1f91f11c91c61c41b91b41b11a51a218717916b16415e15d15513b13913112712411e11d11c11811611411010a1051041020fc0fb0f80ef0ee0ea0e80e00db0d50d3)]),
  (183, [(64, 0x4e04804704604504404204104003f03e03d03c03b03a03903803503403303103002d02a02902802702602502402302202102001f01e01d01c01b01a01901701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xbe0bb0ba0b70b60b50b40b00af0ac0ab0a90a70a40a30a20a109f09e09d09c09b09709309208f08908708508408208007f07e07d07c07b07707407307107006f06e06d06a06806706506206105f05e05d05c05905805605505405305205004f), (54, 0x28027720b1d91cc1cb1c91c81be1ab1a91a818818617717616416015c15614b14814213a13312311b11a11310f10a1041011000fd0fc0f40ea0e80e60e50dd0d80d70d40d10cf0cd0cb0c80c70c60c00bf)]),
  (184, [(64, 0x4d04c04a04804704604504404304203f03e03d03b03a03903803603502e02d02b02a02902802702602502402302202102001f01e01d01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xe00d70d50d10d00cf0ce0c90c70c60bf0b80b70b60b20b10b00af0ad0ac0a90a009e09c09b09a09909809609508b08908808708608508408207e07d07b07707407207006e06c06b06706606406306205f05e05d05b05905505405305004f04e), (53, 0x2bb2a526f26c25824623b22c1fe1ec1cc1b91b71b21a619519218c18618318117717516f16b16714d14414213f13e13312d12b11f11c11a11410f1091081071041031000ff0fd0fa0f90f70f60f40f1)]),
  (185, [(64, 0x4d04a04704604504404304003f03e03c03b03903803703403303203103002f02d02c02b02a02902802702602502402302202001f01e01d01c01b01a01901801701601501401301201000f00e00d00c00b00a009008007006005004003002001), (64, 0xc70c60c20c10bf0bd0bb0b80b70b40b30b00af0ad0ac0ab0aa0a90a70a40a30a009f09909809609309108508408208107d07c07b07a07807507307207106c06b06906706606406306005f05e05c05b05a05805705605505405305205104f04e), (51, 0x2972822261f01cd1c41c01b31a919e19a18b18a18917516b16715b14c14814714514213012a12512112011f11e11d11611110d1061050ff0fc0f40ee0e60e00dd0d60d40d00cf0cd0cc0cb0c9)]),
  (186, [(64, 0x4804704604404304204104003f03e03d03b03a03903703603303203103002f02e02d02902802702602502402302202102001f01e01d01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xd10d00cb0c50c30c20c10c00bf0bb0ba0b90b70b10ad0ac0ab0aa0a70a50a409f09a09809509309008e08b08a08708508408208007d07b07a07707407206f06e06b06906706606506106005f05e05c05b05705605505305205105004f04e04c), (53, 0x2bc2b42a029d25c24523b2251f61f31e21ba1a51a319b19819718617e17117016d15d13f13e13712a12912411911611511210f10d1081041000ff0fc0f90f80f10ef0e70e60e50e40e00dd0db0da0d4)])
]
set_option maxRecDepth 8192 in
private theorem grp12_ok : checkGroup 180 186 grpData12 = true := by decide +kernel
private def grpData13 : List (ℕ × List (ℕ × ℕ)) := [
  (187, [(64, 0x4e04d04c04704604504404204104003e03d03b03a03903803703603403303102f02e02d02a02902802702602502402302202001f01e01d01c01b01a01901801701601501401201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xc70c50c30c20c10b60b30b20b10ae0ad0ac0ab0a80a609f09d09b09a09909709509409208e08b08908808708508408308208108007e07b07a07807607507206f06c06b06a06906706506306205e05d05c05b05a059058057056055053052050), (56, 0x2ab28d23f22421d2061e81e11de1d11c31ac19d18d17316f15e15a15714c14413a13613513112b12412211f11d11711511411310f10e10d10a1050fd0f70f10ef0ec0eb0e90e60e50e30df0db0da0d20cf0cd0c8)]),
  (188, [(64, 0x4904804604504404204103f03e03d03c03b03a03903803703603403303103002f02e02d02c02a02902802702602502402302202001f01e01d01c01b01a01901801501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xd00cb0c90c60c30c00bb0b90b70b00ac09d09a09909709409309209008f08e08d08b08a08908508408308108007f07c07a07607507407307006e06c06b06a06906806606506306206105f05d05c05b05905705605505405305205105004e04d), (55, 0x28227925d22521b1f41ef1d41c81c61be1b81b11ad1ab18c17716a16415d15715515415014a14213f13212e12b11f11d11c11b11a11511310d10c1041000fa0f90f00ef0ee0ec0eb0e30e20df0dd0db0da0d4)]),
  (189, [(64, 0x5205105004e04904804604504404304204103e03d03c03a03903803703603503203102e02a02902702602502402302202101f01e01d01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xd00cf0cd0cc0cb0ca0c60c20bf0be0bc0b90b70b60af0ae0ab0aa0a70a40a109e09d09c09b09809609409209109008e08c08b08a08808708408308208007f07e07c07b07a07307107006c06b06a06906706606406105e05b059057056055053), (54, 0x2b023520a2021f21e01d91d01be1a81a419f19c19a19418717817416e16d16b16015814b14914112812712412211e11d11910d10b10a1091061050fe0f90f00ee0ec0e80e60e40de0db0da0d80d60d30d1)]),
  (190, [(64, 0x5105004f04e04d04c04b04a04904804704604504404204104003f03e03d03c03a03703603203102f02e02d02a02902702602502402302201f01e01d01b01a01901801701601501301000f00e00d00c00b00a009008007006005004003002001), (64, 0xd30d00cf0ce0cd0cb0ca0c70c50be0bb0ba0b80b60b20b10af0aa0a70a309e09c09a09909709609409309109008d08a08808508408007d07b07907707607207106f06d06c06a06906606406206106005e05d05c05b05a057056055054053052), (56, 0x2a627124823623520d1f61db1d71d21ca1bf1bc1ba1b61b11a519f19316e16b16815a15615515114f14a14814414313913212112011d11c11b11110c10a1081051000f70f20ee0ec0e90e50df0dd0d90d70d60d4)]),
  (191, [(64, 0x4804604504404304204104003f03e03d03c03903803703603403203103002f02e02c02b02902802702602502402302202102001f01e01d01c01b01a01901801701601501401301201000f00e00d00c00b00a009008007006005004003002001), (64, 0xbb0b80b70b50b40b30b20b10af0ad0ac0ab0aa0a90a70a009b09809609309108f08b08a08908808608408308207d07a07707507307207106f06d06c06b06a06906506306106005f05d05c05b05a05805705605405305205105004e04d04b049), (57, 0x2a82a02702382021fd1fa1f61f41f11c11c01b71b11a71a61a31a118317c17417116014e14d13613012c11d11911511110f0f90f50f30ed0ec0e90e80e70e00df0de0dd0da0d90d80d40cf0ce0cd0cc0c50c40be0bc)]),
  (192, [(64, 0x5405305205105004904504404304204104003f03e03d03c03a03903703603203103002e02d02c02a02802702602502402302202101f01e01d01c01b01a01901801701601501401201000f00e00d00c00b00a009008007006005004003002001), (64, 0xba0b80b60b50b40a90a80a70a60a50a409f09e09b09809709509409209109008f08e08d08c08b08a08908708608508408108007e07d07b07a07907707607507407307207106f06e06c06b06a06906606506406206105d05c05b059058056055), (61, 0x29422922720a2071f71f41f11e11c51bb1a419c17b16315e15815715115014c14714613c12d12312011d11211010f10b1051011000fe0fa0f90f70f40f30eb0e90e40e10e00df0d80d50d40d30d20d10cd0cc0cb0c70c60c30bc0bb)]),
  (193, [(64, 0x4b04a04904504404304204104003f03e03c03a03903803703503403303103002e02d02c02a02902802702602502402302202101f01e01d01c01b01a01901801701601501401301201000f00e00d00c00b00a009008007006005004003002001), (64, 0xbf0be0bc0bb0b90b80b70b60b50b40af0ae0a90a80a60a50a409b09a09709609409209008f08e08c08a08708608308208108007c07b07707607507207107006e06d06b06a06906506406306206005f05c05b05905805705405305205105004e), (62, 0x29027924b22d2152031f61e91df1da1a219d18218017b17817116d16b16916615b15414e14a14914814314212612412212111711611210a1091041000f30ee0e90e70e60e50e00df0de0dc0db0d90d40d30d10cf0cd0cc0c50c40c20c0)])
]
set_option maxRecDepth 8192 in
private theorem grp13_ok : checkGroup 187 193 grpData13 = true := by decide +kernel
private def grpData14 : List (ℕ × List (ℕ × ℕ)) := [
  (194, [(64, 0x4b04a04804404304204104003f03e03d03c03b03a03703403303103002f02e02d02b02a02902802702602502402302102001f01e01d01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xca0c80c70c30c10bf0bc0bb0b70b00af0a70a50a40a309b09a09909709108e08d08a08908608408308208007d07c07a07907407307207107006f06d06b06a06806706606506306206105f05b05a05905805705605505405305205105004e04c), (61, 0x28a24923c1eb1e21c81c71be1b41b219f19d19c19319219018017716c16315e15c15815514914814013e13c12a12912212011c11a11911611210b10a1071060ff0fe0fb0fa0f40f00eb0e90e80e70de0d90d80d70d40d20d10cf0cb)]),
  (195, [(64, 0x4a04904804604504404304204003f03e03d03c03a03903803603503203102f02e02d02c02b02a02802702502402302202102001e01d01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xb70b40b10af0ae0ab0aa0a90a80a70a60a40a30a20a109f09709409309108e08d08c08b08808708408108007f07e07d07c07b07a07807707607507307207107006f06e06c06906806506306106005f05c05b05805705405305105004f04e04d), (57, 0x24922521b21a1e71df1cc1c51a018b17c17617016f16b16a16416315214e14b13c13412d12712512411a1191161131111101071051041030fb0f90f30f20f10f00ee0e30dd0dc0d90d40d30d20cd0c40c20c00be0bc)]),
  (196, [(64, 0x4b04a04904804504404304204104003f03e03d03c03b03a03903803703603503103002f02e02d02c02b02a02902802602502402302202101e01d01b01a01901801601501401301201000f00e00d00c00b00a009008007006005004003002001), (64, 0xc80c70c40c10c00be0bb0ba0b90b70b60b30ae0ac0aa0a70a60a40a20a10a009d09c09709609509409308c08b08908808407d07b07907607407307006f06d06c06b06a06806606306105f05e05d05c05a05905805705605505405205104e04d), (63, 0x29529328f27b2532021dc1d41d21cf1c31b41b01af1ac1a119018e18618518417c16d16b16916816716015c15915715615515014f14714614313212c12411f11d11b10b1051021000f80f60ed0ec0e90e60e50e30e00de0d60d30d10ce0c9)]),
  (197, [(64, 0x4d04c04a04904604304204104003e03d03c03b03a03803703603503403103002f02d02c02b02a02902802602502402302202102001e01d01c01b01a01901801701601501401301201101000f00e00d00c00b00a008007006005004003002001), (64, 0xc50bd0b90b70b50b40b30b00af0ac0ab0aa0a90a70a60a50a30a109f09e09c09b09a09909709408f08d08b08408107e07c07b07a07907807707307206f06e06d06c06b06806706606506406206105e05d05a05705605405305205105004f04e), (63, 0x29424c24824622720c1ef1e81d01cb1c61b61b21af1a71a018618317a17516916716615f15714f14c13e13b13213012e12812612311d11711411211110d10c10a1030ff0fe0fd0fc0f70f60f30f10ed0eb0ea0e90e30dc0db0d30d10cc0c7)]),
  (198, [(64, 0x5004f04e04c04b04a04904804504404304204103f03e03d03c03b03a03803703603403303102e02d02c02b02a02902802702502402302201f01e01d01b01a01901801601501401301201100f00e00d00c00b00a008007006005004003002001), (64, 0xd10cf0cd0c80c70c60c10bf0be0bd0bb0b80b60ad0aa0a90a70a109c09b09909709509309109008f08d08b08908708608408207f07c07a07907807607307206f06b06a06906806706506406206005e05d05c05b05a058057056055053052051), (63, 0x24d24123d21d20e2042011fc1f91ee1e91d11c51b81a819b19619418417817417317116b16616415f15915815615515415214413f13712e12211e11d11611110f1041000fe0fb0f70f40f20ee0eb0ea0e90e70e50e40e00d90d60d40d30d2)]),
  (199, [(64, 0x5004f04e04d04c04a04804604304204104003e03d03c03b03703603503403203103002f02e02d02c02b02902802702602502402302202001f01e01d01b01a01901801601501401201000f00e00d00c00b00a009008007006005004003002001), (64, 0xd80d30d00cf0c60c10be0bd0bc0b90b60b50b30b10ad0ac0aa0a80a70a60a10a009f09809309108c08b08a08708608408207f07d07c07a07907707507107006f06e06b06a06706606506406306206005e05d05b05a059058056055054053051), (64, 0x2682552202172142011fd1f41e21ca1c51bd1af19f19418f18918617a17217016d16b16215e15b15414c14a14914714614513f13d13a13913613313112911811611511111010f10a1091020fd0fc0fb0fa0f90f50f10ee0ec0ea0e60e40e20e0), (2, 0x28f27d)]),
  (200, [(64, 0x4e04c04b04a04904804704504304204104003f03e03d03c03b03903803703603403203103002f02e02d02c02b02902702602402302202102001f01e01d01c01b01a01901601501401301000f00e00d00c00b00a008007006005004003002001), (64, 0xc80c50c20c10be0ba0b70b60b20b10b00af0a90a80a30a20a109f09d09909709209109008d08c08b08a08908808708508207f07e07c07a07907807407307106f06d06c06b06806706606506306205f05e05c05b05a05905805705605105004f), (61, 0x2642422372182111fe1fc1ee1ec1e81b31a219f19018718117e17a17817717016416316215a14814714414313b13412912511f11d11911511310b1071061051031000fe0fc0fa0f90f60f00ed0e90db0d90d70d20d00ce0cd0cb0ca)])
]
set_option maxRecDepth 8192 in
private theorem grp14_ok : checkGroup 194 200 grpData14 = true := by decide +kernel
private def grpData15 : List (ℕ × List (ℕ × ℕ)) := [
  (201, [(64, 0x4e04d04b04a04804704404304204104003f03e03d03c03b03a03903803703503203102f02e02d02c02a02902802702602502402302202102001e01d01c01b01a01901601501401301200f00e00d00c00b00a009008007006005004003002001), (64, 0xc10bf0bd0b60b30b10af0ad0ac0ab0a90a50a30a009f09c09909809709609509309209008f08e08d08c08a08908608508407f07c07b07807707607407207006e06d06c06a06906606406205f05d05c05b05a05905805705605505205105004f), (64, 0x21320e1fb1fa1f41ee1e91e11de1d91d71ca1c41c31c21c01b81b71a81a718117a17716f16816216015314a14413313212912712612412212111d11411310b1040fe0fb0f90f80f60f50f40ea0e90e70e10db0d30d10cf0ce0cd0ca0c90c50c2), (4, 0x28026d254220)]),
  (202, [(64, 0x4704604504404304104003f03e03d03c03b03a03903803703603503403103002f02e02d02c02b02a02902802702602502402302202101f01e01d01c01b01a01901801601501401301100f00e00d00c00b00a009008007006005004003002001), (64, 0xbf0bc0bb0ba0b70b60b40b30b10b00ae0ac0ab0aa0a90a10a009e09b09a09809609309109008d08a08908808508408007d07607407307207006f06e06d06c06a06906606506205f05d05c05b05a05905705605505205004f04e04d04b04a048), (64, 0x24923f23e23c23822a20f20e20d2061c71c31b91ac1a91a51a319d17f17616e16c16516015e15114d14a13813413312a12311c11911711111010e1031021011000fb0f90f80f50f40f20eb0e00d80d40d10d00cf0cd0ca0c90c80c70c40c30c2), (3, 0x27624f24e)]),
  (203, [(64, 0x4f04d04c04b04a04804704504204104003f03e03d03c03b03a03903703603503403303203102e02d02c02b02a02902702402302201e01d01c01b01a01901801701601401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xc80c60c50c40c00bf0be0bd0b60b20b10af0ae0ad0ab0aa0a90a50a30a20a009f09e09d09a09709609209109008e08d08a08908608208007e07d07a07907707607507207106d06c06b06906506206005f05e05c05a059058057056055052050), (64, 0x27627422821c2122081f61e51dc1db1d61d41cd1af1ab1a219c19b19718e18a18218017d17c17717316f16c16215f15b14613c13a12a12912412011711410a1061011000fb0fa0f80f70f40f00e90e80e20dc0db0d90d70d60d50d40d10ce0cd), (1, 0x27e)]),
  (204, [(64, 0x4904804704604204104003f03e03d03c03b03a03903703603403303203103002f02d02c02b02a02802702602402302202102001f01e01d01c01b01a01901801701601501401301201000f00e00d00c00b00a009008007006005004003002001), (64, 0xab0aa0a80a70a50a30a109f09e09c09b09a09809609209108f08e08a08908808708208108007f07d07c07907807607507407307207107006f06c06b06906706606406206005f05e05c05b05a05905805605505405205104f04e04d04c04b04a), (64, 0x26525924f24d24723e23b23022221d1f81eb1d219f18017c17516515514713f13012f12a12712512312211f11911811110f10d10b10a1091060f80f70f50ef0e90e70e50e10d40d00cf0cb0c80c70c40c00bf0bc0bb0b60b30b00af0ae0ad0ac), (2, 0x27226d)]),
  (205, [(64, 0x4c04b04a04804704604504404304204104003f03e03d03c03b03a03803703603503303002b02a02902802702602502402302202102001f01e01d01c01b01a01901801701501401301000f00e00d00c00b00a009008007006005004003002001), (64, 0xc10bf0bd0bc0b80b70b20b10b00af0ae0ad0ac0aa0a90a60a20a10a009e09c09709509409308f08e08d08908708007e07d07c07907507407307207107006f06e06d06b06906606306105e05d05c05a05905805705605405305205004f04e04d), (64, 0x2092041fc1e71df1c81c61c21b91b51a41a119c19918d18417d17316915f15e15c14f14914114013b13112f12e12d12c12312011e11b11811511411211010d10c10b1081051041000ff0fb0fa0f60f50ef0e70e60e00dc0d60d30d10cc0c80c7), (6, 0x27b25024922b21f21d)]),
  (206, [(64, 0x4f04e04d04b04a04904704604504104003f03e03d03c03b03a03703603503403303103002d02b02a02902802602502402302102001f01e01d01c01b01a01901801701601501401201000f00e00d00c00b00a009008007006005004003002001), (64, 0xdb0d30d10cf0c90c80c70c60c50be0bd0bc0b50b30af0ae0ad0ac0ab0aa0a80a30a20a109f09d09c09809609509308f08d08a08908708608508208107f07d07207106e06d06c06b06706506406306206105c05b059058056055054052051050), (64, 0x2122011fa1f91f01dd1d11c31bc1b61ac18e17e16f16e16d16c16b16916616316216015815315214914413d13a13413113012f12712412212111a11811611311211010b1081061041020ff0fb0fa0f90f70f40f20f10f00ec0e60e00df0dd0dc), (6, 0x26a26425c25b25523a)]),
  (207, [(64, 0x4e04d04c04b04a04904804704604304104003f03e03d03c03b03a03903803603503403002d02c02b02a02902802602502402302202001f01e01d01c01b01a01901801701501401301000f00e00d00c00b00a009008007006005004003002001), (64, 0xc20c10bf0be0bc0b20b10b00af0ac0aa0a70a60a50a209f09e09c09a09909709609509409309109008f08d08b08a08908808708608408107f07e07807707607307207107006f06e06d06c06b06a066063062061060059057055054052051050), (64, 0x2272192001fa1f71f41ef1db1c51bb1b71b21a719c19719618f18718417f17016916716515f15c15b15014814013d13b13813613412f12d12612511810e10d10b1071051040fa0f90f30f10f00ec0eb0e80e60e40dc0d50d40d30d10c80c60c5), (6, 0x26326225325224e242)])
]
set_option maxRecDepth 8192 in
private theorem grp15_ok : checkGroup 201 207 grpData15 = true := by decide +kernel
private def grpData16 : List (ℕ × List (ℕ × ℕ)) := [
  (208, [(64, 0x4a04904704604504404304204003f03d03c03b03a03903803703603503403203103002f02e02d02c02b02a02702602502402302202102001f01e01d01c01a01901801701501401201000f00e00d00c00b00a009008007006005004003002001), (64, 0xba0b70b50b40b20b10b00ae0aa0a60a109f09e09c09909509409008e08b08a08708608508308108007f07e07d07c07b07a07707507407006f06e06d06c06a06906806706606506406206105d05c05b05a05905805705605505404f04e04d04b), (64, 0x1bf1bc1b91ad1ab1a619c19018e18d18c18017e17817516a16716615815615014a14914613b13713412d12311d11c11b11411111010e10d10c10a1091021000fe0fd0fa0f80f70f40f20e50e30e00d60d30d10d00ce0cd0cb0c90c70c10c00bc), (12, 0x26524e23823322e22d2061fd1fb1f91e31ce)]),
  (209, [(64, 0x4b04a04804604504404304204104003f03d03c03b03a03903803703603503403103002f02e02d02c02b02a02902802602402302202102001e01d01c01a01901801701501401301201101000f00e00d00c00b00a008007006005004003002001), (64, 0xc50bd0bc0ba0b90b60b50b40b20b10af0ad0a80a70a60a40a30a209f09e09609509409108b08a08908708608508408307f07e07d07a07807707507307107006e06d06c06b06a06906806306205e05a05905805705505405305004f04e04d04c), (64, 0x1ef1ee1e91d21cc1c41bd1a219817016d16716616215d15615114e14814614213e13c13a13012d12512412311e11c11b11511311010f10d10c10a1031021011000ff0fd0f90f80f60f20f00ee0e40e20de0dd0db0d80d70d50d30d10cf0ce0c9), (9, 0x27226224c24923423221120b1ff)]),
  (210, [(64, 0x4a04904804704604504104003f03d03c03b03a03903803703603503202f02e02d02c02b02a02802702602502402302202102001f01e01d01c01b01a01901801701601501401301201100f00e00d00c00b00a009008007006005004003002001), (64, 0xb70b00af0ad0ac0aa0a90a60a40a30a009f09e09d09c09a09909409108f08d08c08a08608408308107f07e07b07907807607407307107006f06e06d06c06a06906806306206105f05e05c05b05905805705505405205105004f04e04d04c04b), (64, 0x1ec1e31de1c71c61c01b71b01ae1a219518f17116816515514714514013f13d13712c12a12712512311c11810f10d10c10a1091051021011000ff0fe0fd0fc0f80f60f30ef0e90e80e30e10da0d40d00cf0ce0cd0ca0c80c70c60c50c00bf0b9), (9, 0x25623122f223220213212205203)]),
  (211, [(64, 0x4d04a04904804604504404304204104003f03d03c03b03a03903803703603503403302f02e02c02a02702602502402302202101f01e01d01c01b01a01901801701601501401301101000f00e00d00c00b00a009008007006005004003002001), (64, 0xc60c50bf0bc0ba0b90b80b30b20af0ab0aa0a80a509f09e09d09c09a09309209108e08b08a08908808508408308208107f07e07d07b07a07907707507407107006f06e06b06906806306206106005c05a05905805605505405305205104f04e), (64, 0x1f41ee1eb1de1cd1c61c51be1b31ab1a819819318e18917f17d17416d16b16916816015d15915215115014313f13d13c13b13412e12b12911a11711511410f10d10c0fe0f80f70f60f50f30f00ef0ed0e20e10e00df0de0db0da0d10cd0cc0ca), (12, 0x25725625524123423323122e22c228216207)]),
  (212, [(64, 0x4604304204103f03e03d03c03b03a03903803703603503403303203103002f02d02c02b02a02902802702602402302202101f01e01d01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xce0cb0c60c40bf0bc0bb0b70b30b00ae0ab0aa0a50a309f09e09d09c09b09609408e08d08c08b08908808708608408307d07b07a07707607507307107006f06e06d06c06806706606106005d05b05805505305205104f04e04d04c04a049047), (64, 0x1e21da1d81cb1ca1c31bf1b71b21a219c19a19519417f17c17b17116d16b16a16315c15114f14d14914814714514013e13c13b12f12c12b12412211f11211110c10a1081061021011000fc0fb0fa0f40f30f10f00e80e60e00df0dd0dc0d20d0), (11, 0x24d24424122f2182062042022011f31ea)]),
  (213, [(64, 0x4b04804704604304204104003f03e03d03c03b03a03903803703603503403303203103002e02c02b02902802602502402302202101f01e01d01c01b01a01901801701601501401301200f00e00d00c00b00a009008007006005004003002001), (64, 0xc50c40c30c10c00bf0bb0b90b70b60b50b30b20ae0ac0a90a50a209f09e09d09c09209108b08a08808708608508408308208108007d07c07b07a07907607507006f06d06b06906806706306005d05c05905705605405305205105004e04d04c), (64, 0x1f71eb1ea1dc1be1b41b01ad1a81a319a19018117f17317116f16e16d16b16915715615514614013b13a13713412e12d12c12a12412011f11a11010d10b1061031011000fd0f90f60f50f20f10ee0e80e60e20e10de0d90d50d20cd0cc0cb0c6), (12, 0x25024224123f23d22d21e21820c20b20a207)])
]
set_option maxRecDepth 8192 in
private theorem grp16_ok : checkGroup 208 213 grpData16 = true := by decide +kernel
private def grpData17 : List (ℕ × List (ℕ × ℕ)) := [
  (214, [(64, 0x4604504304104003f03d03c03b03a03903803703503403203102f02e02d02c02b02a02902802702602502402302202102001f01e01d01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xb60b30b20b00af0ad0ab0aa0a90a40a30a009d09c09a09609309208c08b08808708608308208108007f07e07d07c07b07a07907307207107006e06c06b06a06806506406306106005f05d05b05a05805705505405305205104e04c049048047), (64, 0x1d31c81bb1b31b219d19919819317e17d17b17317116915b15915415114e14413f13e13112f12b12a12412111f11810d10c10a1091081000fc0fb0fa0f50f20ef0e50e40dd0d90d80d30cf0cc0cb0c90c80c60c50c40c30c20bf0bb0ba0b90b8), (14, 0x23222922521721220d2021fe1fa1e81e61e01d51d4)]),
  (215, [(64, 0x4704604504404204003f03e03d03c03b03a03903803703503403303203103002d02c02b02902802702602502402302202102001f01e01d01c01b01a01901801701601501401301201000f00e00d00c00b00a009008007006005004003002001), (64, 0xd00ce0cc0cb0c90c40c10be0bd0bb0b80b70b60b40b30b00af0ae0ad0ab0a80a50a30a209d09c09709008f08808708508208108007f07d07b07a07907207106f06d06c06806206106005f05c05b05805705505105004f04e04d04b04a049048), (64, 0x2222182051f41df1d51d41d11c61bc1b41a318a18617c17b17717416f16215f15b15915714e14814613f13c13a13813413313012f12b12a12912812612312112011911811710d1071051040f20ec0eb0ea0e90e80e70e20db0da0d80d60d20d1), (7, 0x26125424324023622d22c)]),
  (216, [(64, 0x4804604504404304204103f03e03d03c03b03a03903703603503403303203002e02c02b02902802702602502402302202101f01e01d01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xbd0bb0ba0b60b50b10b00ae0ab0aa0a90a80a60a40a209f09c09b09709508f08e08d08c08b08a08908608508408308207f07e07c07b07a07307006f06b06a06906706606206106005d05c05b05a05905705605505405205104e04d04c04b049), (64, 0x21f21b2042011e41e11d11c01b11a41a119a19519218f17a17717517016715e15c15a15814e14c14914113212d12c12b12311c11711610e10c1071061051041030fd0fc0f60f20f10f00ef0ed0ec0e80e60e20dd0dc0d70d10cf0cd0cb0c50c0), (6, 0x25825324b24422c226)]),
  (217, [(64, 0x4d04c04b04a04904704604504404204104003f03e03d03c03b03a03903803703603503403303002e02b02a02702502302202102001f01e01d01c01b01a01901801701601501401301200f00e00d00c00b00a009008007006005004003002001), (64, 0xb80b70b60b50b40b30b20b10b00ad0ac0a90a70a60a40a30a20a009f09d09a09809709609509309008e08a08908808608408208007e07c07a07507307207107006e06d06c06b06a06706306005f05e05d05c05a05905705605405205105004e), (64, 0x1d81d71c71c31b41ad1aa19419317d17417116e16b16516415f15e15915815214d14c14b14914314213c13b13813612411f11e11c11b11711610c10b1051031020ff0fc0f80f10ef0ee0eb0e80e40e30e00dd0d10cf0c90c60c40c30bd0bc0b9), (16, 0x24924123c2222162112012001f91f61f51f41e61e51e21d9)]),
  (218, [(64, 0x4904804704604504404304003f03e03c03b03a03903803703603403303203103002f02c02b02a02902702602502302202001f01e01d01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xc00be0bd0bb0b90b80b60b50b10b00af0a90a80a70a60a30a20a109f09a09909609108b08a08708608408308208007e07d07b07a07807707407207106f06e06d06a06906706206106005c05b05a05905605505405205105004e04d04c04b04a), (64, 0x1a019118e18a18417b17a17917016f16d16a16815f15e15715515014e14c14a14714514414314214013a13412a12612412211b1161151061020ff0fd0fb0f80f70f40f00ef0ee0ec0eb0e70e40e20e10e00dd0da0d80d10d00cb0c90c70c50c2), (16, 0x24d24022d2082021dd1c91c51bb1b31af1ad1ac1ab1a31a1)]),
  (219, [(64, 0x4704604504404304103f03e03d03c03b03a03903803703603503403303203103002f02e02b02a02902702602502402302202001f01e01d01c01b01a01901801701601501401301101000f00e00d00c00b00a009008007006005004003002001), (64, 0xca0c70c50c40bd0bb0b90b50b40b20b00ad0ac0a90a50a40a20a109e09d09c09909209108b08908808608408308208107e07d07b07a07707606f06d06c06b06a06906706606506106005c05b05a05905705505305004f04e04c04b04a049048), (64, 0x1a81a119b19919518d18b18818618117d17c17a17917516f16616315b15815114814614113f13e13d13913813412f12b12812512211e11b1181161151131121051031021010fa0f80f60f30f00ec0eb0ea0e90e60e50e30e00df0db0d40d30cf), (16, 0x24123823723122121420b2021fe1f41e71d21cf1c61ac1a9)])
]
set_option maxRecDepth 8192 in
private theorem grp17_ok : checkGroup 214 219 grpData17 = true := by decide +kernel
private def grpData18 : List (ℕ × List (ℕ × ℕ)) := [
  (220, [(64, 0x4a04904804704604504304204104003e03c03b03a03903703603503403303203103002f02c02b02a02902702602302202102001f01e01d01c01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xb80b60b50b40b30af0ac0a90a80a70a60a50a40a009b09809609509409309208d08c08b08a08908708608508208107f07d07c07a07907407307106f06e06d06c06b06a06806706606506205e05d05c05805705605505405305105004d04c04b), (64, 0x1a019f19b19719118d18718617f17716d15b15a15415214814314114013d13413313012e12d12311e11d11b11a1191181071061020fd0f90f80f70f60f40f30ef0ed0ea0e80e30e00df0de0dd0dc0da0d90d60d40d10cc0c70c40bd0bb0ba0b9), (16, 0x24e23f2352052001fb1f51ee1eb1d11cd1c91ba1b91a91a8)]),
  (221, [(64, 0x4804704604504304204104003f03e03d03c03b03a03903803703603403303203103002e02c02b02a02902702602502302101f01e01d01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xbb0ba0b90b60b50b40b30b10b00af0ae0ab0a90a70a40a30a10a009e09b09709509209008e08d08c08b08a08908808708608408308007707607206e06d06c06b06a06906706606506406306106005e05d05705605305205105004f04d04b049), (64, 0x1c01b21ae1ac1a51a319118718616f16d16416115a15315215014814614114013f13e13d13a13513112f12812512311e11d11c11b11911811511010e10b1000fc0f90f80f50f30f20f00ec0e80e00de0dd0db0d60d50d30d10cd0c80c50c00bd), (15, 0x24723b23620f2092061f61ef1e01db1da1d91cb1c81c4)]),
  (222, [(64, 0x4704604304204103f03e03d03c03b03a03903803703503403303203102e02d02c02b02a02902802702602502402302202102001f01e01d01c01b01a01901801701601401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xbe0bc0ba0b80b40b30b20ae0ad0ab0a90a80a50a009f09b09a09609509209109008d08908808708608408308108007f07c07b07a07907807607507307106d06c06a06906606306105e05b05705605405305205105004e04d04c04b04a049048), (64, 0x18b18618518317d17c17b17917717317216c16316115915515315115014b14713b13713513313112e12d12b12412111d11811711111010d10c1091030fe0fc0fa0f60f50f30ee0eb0e80e50e20e00df0dd0dc0da0d20d00cf0cc0cb0c80c50bf), (14, 0x23c2101e71e31d61d41d11c81c61b81ac1a7197190)]),
  (223, [(64, 0x4904704604504404304204104003e03d03b03a03903803703603503403303203103002b02a02902802702602502402302202102001f01e01d01c01b01a01901801701601501401301100f00e00d00c00b00a009008007006005004003002001), (64, 0xc20bd0bc0bb0b90b70b60b30b20b00ae0ad0a70a30a009f09b09a09209109008e08d08908808708408308208108007e07c07b07907807707607407207107006d06b06a06706606306206106005f05e05c05b05905805505405305205104c04b), (64, 0x18317c17817617417317116c15f15c15915815315014a14914714214113f13d13a13913813713412f12d12212111c11711611010e10c10a1091051021000fd0fb0f90f80f40f20ef0ea0e80e60e50e00de0dd0da0d40d20ce0cc0c90c70c60c4), (18, 0x23722121e21020a1e61d51d21cd1c31b91b31a4195194192191184)]),
  (224, [(64, 0x4f04d04b04904804704604504304204104003e03d03c03b03a03903703603503403303203103002c02b02a02902702602502302202102001f01e01d01c01b01a01901801701601401300f00e00d00c00b00a009008007006005004003002001), (64, 0xcc0c70c20c10c00be0bd0bb0ba0b90b50b40b20b10b00ad0ab0a80a60a50a009f09a09809509109008f08e08d08808408308208107f07c07b07a07907707607307206e06d06c06b06a06806506206005f05c05b05a058056054053052051050), (64, 0x1a719e19719519318e18a18918518217c17b17916f16d16915915314f14b14814714214013f13e13d13c13b13813713313212312011c11211111010d1081010fd0f70f50f30f20f00eb0e90e80e70e50df0de0dd0dc0db0d80d70d40d10cf0ce), (16, 0x24223322521d2142101f71ec1e91e71e51d81ca1c91c01b9)]),
  (225, [(64, 0x4c04a04904804704504404304204104003e03d03c03b03a03903703603503403303203002f02e02c02b02a02902702602402302202102001e01c01b01a01901801701601501401301200f00e00d00c00b00a009008007006005004003002001), (64, 0xb20b10b00af0ad0ac0ab0a80a70a60a50a30a009f09e09d09c09a09909609409209008f08b08908808508308208107f07e07c07a07907807707606f06e06d06c06b06a06906806606406206106005f05e05c05b05905805705305205105004d), (64, 0x18818718317e17b17a17416815e15715615315014f14e14614413f13c13a13813713413212812512211f11d11c11b11410f1091071021000fc0f40ee0ec0eb0ea0e90e80e60e10db0da0d90d20cd0c90c50c40c30c00ba0b90b80b70b50b40b3), (19, 0x24322921d2182072041fd1f81f21ee1e91e61e41c81bd1b719a18e189)])
]
set_option maxRecDepth 8192 in
private theorem grp18_ok : checkGroup 220 225 grpData18 = true := by decide +kernel
private def grpData19 : List (ℕ × List (ℕ × ℕ)) := [
  (226, [(64, 0x5104f04e04b04a04904704204003f03e03c03b03a03903803703603303203103002e02d02c02b02a02902802702602502202102001f01e01c01b01a01901801701601501401301201100f00e00d00c00b00a009008007006005004003002001), (64, 0xc90c70c20c00b90b70b60b50b30b10b00af0ad0ac0ab0a80a60a50a409f09e09d09a09909809709409309109008f08e08c08a08908808708608508408308208108007e07d07607307106f06e06b06a06906606306005b05a058057054053052), (64, 0x17d17917817016815d15c15a15515214d14b14714113f13b13a13913813713112f12b11b1181161151141121101081071061040ff0fd0fc0fb0fa0f90f70f60f50f10f00ef0ec0eb0ea0e70e60e50e30e20df0de0dd0dc0db0da0d90d00cd0cb), (19, 0x23823122a21c2021f81f01e91c31c11c01bd1ad1ac1aa1a7199191187)]),
  (227, [(64, 0x4504304204104003f03e03d03c03b03a03903703603503403303203103002f02e02c02b02a02902802602502402202102001f01e01d01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xb70b40b10b00af0ac0aa0a80a60a50a309f09b09a09909609509409108d08a08908808608408208108007f07b07a07907106e06b06a06806706606506206106005f05e05b05a05905805705505405305205105004f04e04d04c049048047046), (64, 0x19719419218e18c18b18618317a17216115b15615314d14a14914413a13913713613513212e12512011e11d11911811411110f10c1081071061051031010f40f30ee0ed0ea0e90e80e40e20dd0dc0da0d50d30d20cd0cc0ca0c70c40c20c00bf), (13, 0x23820a2071f61f11d71c51bf1aa1a91a619b199)]),
  (228, [(64, 0x4904804704604504404104003e03d03c03b03a03903803703603503303203102c02b02a02802702602502402302202102001f01e01d01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xb20b00ab0aa0a90a70a40a209e09d09c09b09a09909609409308f08d08c08a08908708608108007e07d07a07807707407307207107006f06e06c06b06a06606506406306206005f05e05d05b05805705605505405305205104f04d04c04b04a), (64, 0x19a19919819118b18a18617f17c17917016516015c15715314a14914513d13a13913813613113012c12912612412111d11c11811311210f10e10a0ff0fd0f80f50f30f20ee0e90e70e60e40e30da0d80d60d40cc0cb0c60c50c00bf0be0bb0b7), (18, 0x22b2272102091f71ef1e71e61d51ce1c01bb1b51b31a91a219f19e)]),
  (229, [(64, 0x4c04b04a04804704604404204104003e03d03c03b03a03903803703603503403303203102f02c02a02902802702602502402302202102001f01e01d01c01b01a01901801701601401301200e00d00c00b00a009008007006005004003002001), (64, 0xaf0ad0ab0a90a80a70a60a40a30a209e09d09c09b09a09709609508f08d08c08b08908708608508208108007f07e07c07a07907807707107006d06c06a06806706606506406306106005f05e05c05b05a05705605505405305105004f04e04d), (64, 0x18818718017a16d16c15f15e15615314d14b14a14914514214113913613513413313012311d11c11411311010f10e1061000ff0fb0f40f10ef0ee0ed0ec0e50e40e30e00df0dd0dc0d90d60d50d40ce0cc0c80c10c00bf0be0bc0b70b40b10b0), (22, 0x23b23923822722021b21020f2081e71e31df1d81cc1c21bb1ac1aa1a41a118c18b)]),
  (230, [(64, 0x4d04c04b04a04904804704604504303e03d03a03903803703603503303203103002f02d02c02b02a02902702502402202102001f01e01d01c01b01a01901801701601401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xb70b30af0ad0ac0ab0a90a80a70a60a40a30a20a009d09b09809709609509309209109008f08e08d08c08808408308208108007f07a07707407106f06e06c06b06a06906806706606506306106005f05e05d05a05905805705505205105004f), (64, 0x19419218618417c17817416e16816516315c15715515314d14b14a14914414214013513413313212f12c12512312211f11d11511311110c10b0ff0f90f80f40f20ed0ec0e90e50e40e30e00df0db0da0d90d70d50ca0c30c00be0bd0bb0ba0b9), (18, 0x2362182162091ed1eb1e11d81d51d11ca1c41bb1b61ae1a619a198)]),
  (231, [(64, 0x4404204104003f03e03d03c03b03a03903803703603503403303203103002f02c02b02a02902702602502402302202102001f01e01d01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xa20a10a009f09e09d09c09b09a09809709609008f08d08c08a08808608508408308007f07e07d07a07907807707607407207006e06d06c06a06906706606506306206005f05e05d05c05b05a05805605505305105004d04b04a049048046045), (64, 0x16115d15a15915615415314b14a14414314114013f13d13b13713413212812312111e11d11511411111010e10d1091031021000f80f50f20ec0e70e50e40e30e00db0da0d60d50d40d30d10ca0bf0be0bc0b80b20b10ae0ad0ab0aa0a90a70a3), (23, 0x2342302232122021e11df1d31d01c21bd1a41a219d19419018b18817d17b17a16d166)])
]
set_option maxRecDepth 8192 in
private theorem grp19_ok : checkGroup 226 231 grpData19 = true := by decide +kernel
private def grpData20 : List (ℕ × List (ℕ × ℕ)) := [
  (232, [(64, 0x4804604504404204104003f03e03d03c03a03903803703603503403303203103002f02c02a02902802702602502402302202102001f01e01d01c01b01901801701601501401301201000f00e00d00c00b00a009008007006005004003002001), (64, 0xb20b10b00ae0ad0ac0ab0aa0a90a80a309f09e09d09809709608c08b08a08808708508007f07a07907807707607407307006e06c06b06906806706606506406005f05e05d05c05b05a05905805605505405305205105004f04e04d04b04a049), (64, 0x16c16b16216015815614e14d14814714114013d13c13b13713213112f12d12712311c11b1171151111091081051031021011000ff0fd0f50f20f10ec0e50e40e30e20e10e00dc0db0da0d90d30d20d10d00cd0c90c50c00bf0be0bd0bb0b50b4), (21, 0x21d2141ec1e51e41e21d61c31b81b51b31ae19518f18818618418217c17b172)]),
  (233, [(64, 0x4504404304204104003f03e03d03c03b03a03903803703603503403203103002f02e02d02b02a02902702602502402202102001f01e01d01c01b01a01901801701601501401301201101000f00e00d00c00b00a009007006005004003002001), (64, 0xae0ad0ac0aa0a90a70a60a109f09e09d09a09709308c08a08808608508207f07e07d07c07b07a07907707607407307107006f06e06c06a06906806706606406306205f05e05d05c05905705405305205105004e04d04c04b04a049048047046), (64, 0x18017e17c17b17116c16b16115b14a13e13d13713413113012e12612312011f11d11c11911411110d1091081071041030f70f30ef0ec0e90e60e40e20e10e00d90d80d70d40d30cd0cb0ca0c90c80c70c60c20c00bf0be0bb0ba0b50b30b10af), (24, 0x22f22021621220b2091fa1f51ef1d71cd1c91c81c71b91b31b21b01aa1a31a118f18c18b)]),
  (234, [(64, 0x4c04b04904804704604404304204104003f03e03d03c03903803703603503403303203103002c02b02a02902702402202102001f01e01d01c01b01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xc10bf0bd0bc0bb0b90b20ac0ab0aa0a90a80a70a60a50a309f09e09b09a09909409109008b08908608508408308208007e07a07907807707607506d06c06a06706606506406306106005f05e05d05a05905805605505405305205004f04e04d), (64, 0x1a81a51a41a119b19619419218317e17c17816916816315b15915114f14d14914714113e13a13713513412b12111f11e11d11c11911811311010d10c1081031010f50f40f30f20ef0ec0eb0e80e40e30e00db0d50d40cf0cc0c80c70c60c30c2), (12, 0x2222081e81e31df1db1d91c51c21b31b01ae)]),
  (235, [(64, 0x4604504404304204104003f03e03d03c03903803703603503403303203102f02e02d02c02a02902802702602502402202102001f01e01d01c01b01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xbf0be0bd0bc0bb0ba0b50b40b30b20b10ab0aa0a90a70a40a30a109d09a09909609509308f08c08b08608307e07d07a07907807707507107006e06d06c06806506406306206105f05e05d05c05905705405305105004f04e04c04a049048047), (64, 0x18217f17e17d17c17a17917816916816315d15c15715414c14914614414214113f13d13c13913512b12a12112011511410e10b1091051041030fb0f40f10ef0ee0ec0eb0e70e60e50e20e00df0de0db0d70d50d40d00cf0ce0cc0c70c40c30c0), (24, 0x22a21f21d1f71f31ec1e61dc1d91d81d31cf1cc1b91b11aa1a21a019718d18b187184183)]),
  (236, [(64, 0x4904804704604504404104003f03e03d03c03b03903803703603503303203103002f02e02b02a02902802702602502402202102001f01e01d01c01b01a01901801701601501401301201100e00d00c00b00a009008007006005004003002001), (64, 0xaf0ae0ad0ac0a90a80a30a109f09e09d09c09b09909809609509409309108d08c08608508208007f07e07d07807707607507407307207107006d06c06a06706506406206106005f05e05d05c05b05a05905805705305205104f04e04d04c04a), (64, 0x15715415314c14a14814614514414314114013d13c13913413312d12c12812311c11711611311111010f10e10b1081071041031020ff0fe0fd0f00ef0ea0e90e70e60e30e20e10e00d80d40d30ce0cd0c70c60c50c40c00bd0bb0ba0b80b50b3), (21, 0x21820c1eb1e71e11df1d41c31c21a219b19619519118e17016a16716315a158)]),
  (237, [(64, 0x4704504404304003f03e03d03b03903803703603503403303203103002f02e02d02c02b02a02902802702602502402302202102001f01e01d01c01b01901801701601501401301201101000e00d00c00b00a009008007006005004003002001), (64, 0xb70b00af0ac0aa0a90a80a709e09d09c09709609509409308b08a08808708608508408308207e07d07b07807707607407307207107006f06e06d06a06806706506406106005f05e05d05c05a05905805705605405205104f04e04c04b04a048), (64, 0x1af1a119518c18b18216f16c16916816716616015f15b14f14914714314213c13813212e12c12b12a12212112011811610f10e10b1071061051020fe0f80f30e70e60e20e10de0da0d90d60d50d40d30d00ce0cd0cc0cb0c60c50c00bc0bb0b9), (16, 0x21720b2032011f91f41f31f21ec1e91d91d81d51cb1b61b4)])
]
set_option maxRecDepth 8192 in
private theorem grp20_ok : checkGroup 232 237 grpData20 = true := by decide +kernel
private def grpData21 : List (ℕ × List (ℕ × ℕ)) := [
  (238, [(64, 0x4c04904804704504404104003f03e03d03c03b03803703603503403303203103002e02b02a02902802702602502402302202102001f01e01d01c01b01a01901801701601501401301201100e00d00c00b00a009008007006005004003002001), (64, 0xc30c20bd0b90b50af0ab0a90a70a50a40a209f09d09a09809409309108f08e08a08908808308108007f07e07d07c07b07907707607507407307207106f06d06b06a06806706506406306106005e05d05c05a05905805405305205004f04e04d), (64, 0x1a019e18d18a18817c17817416216115e15b15915714b14814414314213f13e13d13a13813313012e12912712511510c10b10a1091041021010fc0f80f70f40f10f00ef0ee0eb0e40e30e20e00df0de0dd0dc0d70d20cd0cb0c90c80c70c50c4), (24, 0x22320d20c2051fd1f81f51ee1ed1eb1e81e31e11de1d11cf1cb1c01b31b01ac1a61a41a1)]),
  (239, [(64, 0x4e04c04b04a04904804704604504404304204104003e03d03b03903803703603503403303203103002e02a02902702602402202102001f01e01d01c01b01901801701601501401301201100e00d00c00b00a009008007006005004003002001), (64, 0xb90b60b20b00ae0ab0aa0a70a60a50a40a10a009f09d09c09b09809709609509409308f08c08b08908608508408308207f07e07d07c07b07807607507407307207107006e06d06c06b06a06706606506406306005e05d058054053052051050), (64, 0x16516416015e15815715514814413d13c13612f12c12812712612412312011e11c11b11a11711510f10b1091051041021010fe0fb0fa0f50f40f20ef0ed0ec0eb0ea0e80e70e60e20e10df0d90d80d40d30d20d10ce0cd0c60c50c40c10bf0ba), (20, 0x2172132042021f31cd1c61ba1b51b01a61a519f19a18617d17c17316e16d)]),
  (240, [(64, 0x4904804704604504404304204104003d03c03b03a03903803703603503403303203103002f02c02b02902802702602502402102001f01e01d01c01b01a01901801701601501401301201100e00d00c00b00a009008007006005004003002001), (64, 0xb00af0ae0ab0aa0a90a80a70a60a10a009f09e09d09c09b09a09709509409309208e08d08808708608508408007e07d07c07b07a07907507407307207107006e06d06c06906606506406306206005e05d05c05a05905705505105004e04b04a), (64, 0x17917717016d16416315415115014814614214113e13c13b13a13913813713613413012c12712612312211a1171151041031011000f90f80ef0ee0ec0e00df0de0dc0db0d70d10cf0cd0cc0ca0c90c70c60c50c30c20c00ba0b90b80b60b50b1), (26, 0x2192152082061f91f61ea1e41db1cc1c81c31bb1b91ae1aa1a619a19919819618f18e18a17c17a)]),
  (241, [(64, 0x4604404304204104003d03c03b03903803703603503403303203103002f02e02d02c02b02a02902802702602502402202102001f01e01d01c01b01a01901801701601501401301201100f00e00d00c00b00a009008007006005004003002001), (64, 0xb70b60b50b40b30b10b00af0a80a60a30a009c09809709609509409309209108f08c08a08908708608508208107f07e07d07b07707607507407307206e06c06906606406306105f05e05d05b05905805705305205105004e04c04b049048047), (64, 0x18118016a16916716616116015e15b15515414914713b13913613312e12d12a12612511e11d11c11911811711411311010b10a1051041021000ff0fc0fa0f70f60f00ef0ee0ed0eb0e90e80e40df0de0d80d10d00cf0c70c50c10c00bb0ba0b9), (23, 0x21b21921821620d2021e91e71e21d81d41cc1c01b61ad1a61a51a21a119e19d19c186)]),
  (242, [(64, 0x4e04d04c04a04904804704604404303f03e03d03c03b03903803603503403303203103002e02d02c02b02902802702602302102001f01e01d01c01b01901801701601501401301201101000f00e00d00c00b00a009007006005004003002001), (64, 0xce0c60c10bf0be0bd0ba0b80b60b40ae0ad0ab0a80a60a50a009d09c09b09a09909809609509409209109008f08c08a08908408107f07d07c07b07a07707507407307207106f06d06c06606406306206106005e05d05c05b05905205105004f), (64, 0x19a18a18618017e17817717617517416f16b16416015f15d15a15815715614f14e14814714614314214013913713313113012e12d12612312111c11b11a11311210f1091061020ff0fe0fd0fc0fb0fa0f50f40ee0ec0e90e80e60e40e20df0cf), (24, 0x21a2192112052042011fb1f41ef1e81e71e61dd1db1d91d51ce1cb1ca1c11bf1ba1a519c)]),
  (243, [(64, 0x4604504404304104003f03e03d03c03b03a03803703603503403303203103002f02e02d02c02b02a02902802702602402302102001f01e01d01c01b01a01901801701601501301201100f00e00d00c00b00a009008007006005004003002001), (64, 0xac0ab0aa0a90a70a60a50a309f09d09c09b09a09809609509409209108f08d08b08608408207f07e07d07c07b07807607407307207107006f06e06c06b06806706606406306206106005f05c05b05905805705605405305205104f04d048047), (64, 0x16c15e15d15515014914714614314213c13b13a13813713012612412111f11811511210c10b1091010fe0fd0fb0fa0f70f50f30f20eb0ea0e90e80e70e50df0dc0db0da0d00cf0cc0cb0c80c30c20c10bf0be0bb0ba0b80b70b60b30b00ae0ad), (19, 0x2111ed1e71e41dc1d91d31cb1b919f19e19d19919418417b17617016d)])
]
set_option maxRecDepth 8192 in
private theorem grp21_ok : checkGroup 238 243 grpData21 = true := by decide +kernel
private def grpData22 : List (ℕ × List (ℕ × ℕ)) := [
  (244, [(64, 0x4504404304204104003f03e03c03b03a03903803703603503403303203103002f02e02d02a02902802702602402302202102001f01e01d01c01b01a01901801701601501401301201101000f00e00d00c00b00a009007006005004003002001), (64, 0xa60a50a409f09e09d09b09909809709509309109008f08b08708508308208108007e07d07c07b07a07907707607507407307207006e06d06a06806706506406306206106005f05e05c05b05a05905505105004f04e04d04c04b049048047046), (64, 0x17316916516316216115c15915815615514514013e13a13813613313012f12211b11911611010d10c10b1071051040ff0fc0f80f60ee0e90e80e70e00dd0dc0da0d90d00cf0cc0cb0c50c20be0bd0bc0bb0ba0b80b60b50b30b00ae0aa0a90a8), (27, 0x2081fb1ec1ea1e31df1d81d51d21cc1c71c41c31bf1bd1b81b618d18c18318017f17e17c17a175174)]),
  (245, [(64, 0x4a04904804704604404304104003e03d03c03b03803703603503403303203103002f02e02d02c02a02902802702602502302202102001f01e01d01b01a01901801701601501401301200f00e00d00c00b00a009008007006005004003002001), (64, 0xb70b50b30b20b10af0ae0ac0aa0a90a80a50a40a209e09d09c09909809709609409209108d08a08308208107c07b07907807707607507307207107006f06d06a06506105f05e05d05c05b05a05905805705405305205105004f04e04d04c04b), (64, 0x17917717317216c16916716115f15d15c15914d14b14314214113c13713513413212712212111f11c1191161141101081061041010fd0fb0f80ec0eb0ea0e90e80e30e20e00dd0dc0db0d60d40ce0cb0ca0c90c80c60c20c10c00bd0ba0b90b8), (26, 0x21020f2082072021fc1f51ea1e01d71d61d51ce1c91ba1b519f19d19c19b19219118f18c183180)]),
  (246, [(64, 0x4e04d04b04a04904804604504404304104003e03d03b03a03803703603503403203103002f02e02d02c02b02602502402302102001f01e01d01c01a01901801701601501401301201101000e00d00c00b00a009008007006005004003002001), (64, 0xb60b30b20b10af0ac0a50a10a009e09d09b09a09909809709609509409209109008f08a08908708508208108007f07e07b07a07907807707507407307207006e06c06b06a06906706506406306106005e05b059058057056055053052051050), (64, 0x17116f16916015f15e15d15c15815714c14814614514414314013e12f12e12d12c12512111b1171161141071051030fe0fd0fb0fa0f60f10f00ee0ed0ec0ea0e90e80e70e60e30e20e10dc0db0d70d10d00ca0c70c40c30c10bf0bd0bc0b90b7), (28, 0x20d20c2012001f71f61ec1e41de1d41c61b81ae1a91a319d19b19819219119018f18b18418218117c174)]),
  (247, [(64, 0x4d04c04b04904804704504404204104003f03d03b03903803703603503403203103002f02e02d02c02b02a02902602502402302102001f01e01d01c01901801701601501301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xae0ac0ab0aa0a70a50a30a109f09e09d09c09909709409209108f08e08b08808508408108007f07c07b07a07907807707607507407307207106f06e06c06a06806406306206106005f05e05d05c05b05a05905805605405305205105004f04e), (64, 0x17c17817716f16c16a16316015e15a15815714f14513413212f12c12612111e11811611510f1091051041021010fd0f90f70f50f20e60e50de0dd0dc0da0d70d60d10d00ce0cc0cb0c90c80c30c10c00bf0be0bc0ba0b90b80b70b50b20b10b0), (27, 0x20f20d2092072032001fd1e61e31e01df1de1dd1da1d61ce1c11b31ae1a91a71a41a119718f184183)]),
  (248, [(64, 0x4e04c04b04a04904704604304204104003f03e03d03903803703603503403103002f02e02c02b02a02902802702502402302202102001f01e01d01c01a01901801701601501301201100f00e00d00c00b00a009008007006005004003002001), (64, 0xb20b10ae0ac0ab0a90a50a40a209f09d09c09909809609509409209109008f08e08c08b08408308208007f07e07d07c07a07907807707607507407307207107006c06b06a06806406306206105d05c05b05a05905805705505305205105004f), (64, 0x17f17e17817617116f16816616415d15915815214c14413f13c13713012e12d12c12a12312111d11911811611411210c1031010fe0fd0fb0f70f30f20f00ec0e60e50e30da0d90d80d60d40d30d10d00cd0cc0ca0c60bf0be0bc0bb0ba0b80b3), (27, 0x2021f51ed1e91e11df1de1dd1dc1c91c81c01bc1ad1a419f19e19d19819719619018f187186185181)]),
  (249, [(64, 0x4d04a04704604504404304204104003f03d03a03803703603503403203103002f02e02d02c02b02902802702602502302202102001f01e01d01c01b01a01901801701601501401301201100f00d00c00b00a009008007006005004003002001), (64, 0xaf0ad0ac0ab0a80a60a40a20a109c09909709609409209008f08e08d08c08908508408307f07e07d07b07a07907807707607507407307107006f06e06d06c06906806706606506306206005f05c05b05a05905805705605505305205105004e), (64, 0x16a16816516315f15e15c15815615514c14313212a12912612512312011f11e11c11811711411211110a1020fc0fb0f80f60f50ee0ea0e90e80e70e40df0dc0db0da0d90d80d50d40d20d00cf0ce0cc0cb0c80c70bf0be0bb0b90b70b50b30b1), (33, 0x2082041ff1f31ef1ed1e21de1da1c61c11c01be1b31ad1a51a41a31a21a119f19718f18918618017f17d17917717416f16e)])
]
set_option maxRecDepth 8192 in
private theorem grp22_ok : checkGroup 244 249 grpData22 = true := by decide +kernel
private def grpData23 : List (ℕ × List (ℕ × ℕ)) := [
  (250, [(64, 0x4704604504404304204104003f03d03c03b03a03903803703603503403303203103002f02e02d02c02b02a02902802702502302202101f01e01d01c01b01a01901801701601501401301201101000d00c00b00a009007006005004003002001), (64, 0xac0ab0a90a80a70a60a50a40a209f09e09c09a09909809509409209109008f08e08a08908608208108007f07b07a07907807707507407307107006f06c06a06906506306205f05e05b05a05905805705205105004f04e04d04c04b04a049048), (64, 0x15615515315014f14c14914214113412d12a12812712512011f11511010d1041031010ff0fd0fc0fa0f50f00ef0ee0eb0ea0e80e40e20e10dd0d90d80d70d60d30cf0cc0cb0c80c50c30c20c10c00be0bd0bc0bb0ba0b80b60b50b40b20b10b0), (29, 0x20a1fd1f91f81f61ed1e91e11d51d31c51be1b51b11af1a319d19c19619318b18017617517316e16515a157)]),
  (251, [(64, 0x4904704604504404304203f03e03d03c03a03903703603503403303203103002f02e02d02c02a02902802702602502302202102001f01e01d01b01a01901801701601501401301201101000f00d00c00b00a009008007006005004003002001), (64, 0xaf0ab0aa0a70a30a109f09e09d09c09709509409209108f08e08d08a08508408307f07c07b07a07907807707607507307207107006f06e06d06c06b06a06906806406306105f05e05d05c05b05a05905805705605505305205104f04e04d04b), (64, 0x16816616516115d15b15a15915815715314f14e14914714514313d13312f12e12a12812712011e11a11611411310f10e10a1031020f70f50f30f10ed0ec0ea0e90e70e30df0db0da0d70d10cf0cd0cb0c90c70c50bd0ba0b70b50b30b20b10b0), (31, 0x1f81f01ee1e81e31df1dc1d91d11ce1c71c31be1bc1ba1b81b21b11af19d19b19a19419118718618117e17716d16b)]),
  (252, [(64, 0x5004f04e04d04c04a04804704604504304204104003e03d03c03a03703503403303203103002f02e02d02b02a02902802502402202102001f01e01d01c01b01a01901801701601501401301200d00c00b00a009008007006005004003002001), (64, 0xba0b80b50b40b30b10b00ac0a90a80a70a40a30a209f09d09b09909609509309209109008f08e08d08c08b08608308107f07c07907807707607507407307207006f06e06c06a06806406306206106005f05d05c05b05a058057056055052051), (64, 0x16316215e15d15515415114e14914814013a13813413213112e12912812712612311f11d11c11b11a11711310d10c10b1091051011000fc0fa0f90f80f60f30f20f00ed0eb0e90e80e70e60e40e20e10db0d80d70d50cf0cd0cc0ca0c80c60bd), (26, 0x1ff1f51eb1cb1c41c01b81b11ab1aa1a919e19d19b19219119018017e17917417016e16b168165)]),
  (253, [(64, 0x4704604504404304203f03e03d03c03b03a03903803703603503403303203103002f02d02b02a02902802602502402302202102001f01d01c01b01a01901801701601501401301201101000e00d00c00b00a009008007006005004003002001), (64, 0xa20a10a009e09c09b09a09809709409309209109008f08d08b08708608508408007e07d07b07a07907807707607507407307207107006f06d06c06b06a06906806406206106005f05e05b05a05805605505305205105004f04d04c04b04a048), (64, 0x16115f15e15d15b15a15815214d14b14413c13713313012c12712212111e11710f10e1091081020ff0fd0fc0fb0f90f80f70f40ef0ec0eb0e90e80e70e40e10e00d80d60d40d10ce0cc0c90c80c00bf0bd0bb0ba0b50b40b10b00af0ad0ac0a6), (33, 0x2052032022001f81f71f61f51e71e01dd1d71d51cf1cc1c61c51b01ad19b19a19919619218c18817016b16a168164163162)]),
  (254, [(64, 0x4d04c04b04a04904804604504404304103e03d03c03b03a03903803703603503403303203103002f02e02d02c02b02a02802602502202001f01d01c01b01a01901801701601501301201101000e00d00c00b00a009007006005004003002001), (64, 0xb80b40b30b00ae0ad0ac0a90a60a30a10a009f09b09909809709609409309209109008f08d08a08507f07a07907807707607507407307207107006f06e06d06c06a06906806706606306206106005e05d05b05a05805705605505405104f04e), (64, 0x15215114d14714214113c13b13a13213012f12e12d12c12812612211f11e11c11711611311110e10d10b10a1091081071021000fb0f60f10ee0ea0e80e70e60e50e40e00df0dc0d80d70d60d40d20ce0cc0ca0c80c70c50c30c10c00bc0bb0b9), (29, 0x2022011f81ef1e51e01df1d51d31cd1cb1ca1b71b51b31af1ad1a919718d16a16916816516415d157155154)]),
  (255, [(64, 0x4804704504404304204103f03e03d03c03b03a03803703603503403303203103002f02e02d02c02b02a02802602502402302202102001f01e01d01c01b01a01901801701601501301201101000e00d00c00b00a009007006005004003002001), (64, 0xa10a009e09d09b09a09909709509409309209109008f08e08d08c08b08a08408308108007f07b07a07907807707407307207107006f06e06d06b06a06806406306206005e05d05c05b05905805705605505305205004f04e04d04c04b04a049), (64, 0x16215f15c15b15a15815715115014a14614214013813213112f12e12912112011f11611511311211110d10a1081061031021000ff0fb0f60f50ef0ee0eb0ea0e20df0dd0d90cf0ce0cb0c80c10bb0ba0b40b10b00af0ae0ad0ac0ab0a90a80a3), (36, 0x1ff1fb1f81ec1db1d71d01c71b71b61b41ae1ac1a81a719d19a19819619419118f18718218118017c17a17917617517016e16c16a169)])
]
set_option maxRecDepth 8192 in
private theorem grp23_ok : checkGroup 250 255 grpData23 = true := by decide +kernel
private def grpData24 : List (ℕ × List (ℕ × ℕ)) := [
  (256, [(64, 0x4b04a04804704604504404204104003f03d03c03b03a03803703503403303103002f02e02d02b02a02902802602502402202001f01e01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xb00af0ae0ac0a90a80a50a40a20a009f09e09d09c09b09709409109008f08e08d08c08b08a08908408308007f07e07d07907707607507307207106e06d06c06b06a06806706506306106005f05e05d05c05b05a05805605505305004f04e04c), (64, 0x16a16616516215f15615214d14a14814114013a13513112f12b12912812612512311d11a11110e10d10c10a1081071061000fe0fd0fa0f50f10ef0ec0e90e70e60e30e00dd0dc0d80d70d60cf0cc0ca0c70c50c40c20c10c00bd0b80b30b20b1), (27, 0x1fa1f61df1db1d01c21bc1b91b61ac1a91a219819519418a18818318017a17717617417116e16c16b)]),
  (257, [(64, 0x4904804704604504404204103f03e03d03c03b03a03903803703503403303103002f02e02d02c02a02802702602502302202102001f01e01c01b01a01901801701601501401301201101000e00d00c00b00a009008007006005004003002001), (64, 0xa20a10a009f09d09c09b09a09909809609509409209109008f08e08d08c08a08908808707f07e07b07a07907807707607507407307207107006f06e06c06b06a06806706606306105f05d05b05a05905805705605505205004f04d04c04b04a), (64, 0x13413012f12e12b12812711d11b11511411211110f10e1061051011000fe0fd0fc0fb0f90f70f60f40ee0eb0ea0e90e80e60e20e00df0dd0d20d10ce0cc0cb0c90c70c60c30c10c00bd0bb0ba0b90b80b70b40b20b00af0ae0ad0ac0ab0aa0a7), (38, 0x1f51f11ed1e01da1cb1c91c71be1b51ae1aa1a319719618718217a17417016f16816616216115f15e15a15714e14b14a14713e13c138136135)]),
  (258, [(64, 0x4904704604504404304204103f03e03c03b03a03903803703603503403303203103002f02e02d02a02902702602302202102001f01e01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xb90b70b50b10af0ad0ac0ab0aa0a90a70a50a40a009e09b09a08f08e08d08c08b08808608007f07e07b07907807707607507407307207107006f06e06d06b06a06806706205f05e05d05c05b05a05905605505405105004f04e04d04c04b04a), (64, 0x16216115b15a15915114d14a14214013f13d13713613513412f12912312212111b11911510f10d1081051041010fe0fd0fb0f90f70f60f50f40f30f20f10f00ef0ed0ec0eb0e80e70e60e50e40e30e20d70d60d40d00cf0cd0cb0c60c50c00ba), (31, 0x1f71ea1e81e71dd1d51d21d11cc1c51c21bf1b01ab19f19c19319118f18918618318218017d17b17716e16a166164)]),
  (259, [(64, 0x4304204104003f03c03b03a03903803703603503403303203103002f02e02d02c02b02a02902802702602502402302202102001f01e01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xa10a009f09d09c09a09909609509208e08d08c08b08a08808308108007f07d07907807707607507407107006f06e06d06b06a06906806706506306206005f05e05d05b05a05905805705605505405205004f04e04c04b04a049048047046044), (64, 0x14713513212e12c12912811d11a11310f10e10c10b1091071051021010fd0fb0fa0f80f70f20ed0ea0e00df0d50d40d30d20d10d00cf0cd0cb0ca0c90c70c60c50c20c00be0bd0ba0b80b70b60b20b10b00af0ae0ad0aa0a80a70a50a40a30a2), (36, 0x1f41d81d61d41ca1c71be1bd1b41b01af1ae1ac1a919f19c19b19619118e18c18718317a17317116b16916516416115f15e15815014e)]),
  (260, [(64, 0x4b04a04904804704604504404204103e03c03b03803703603503403303203103002f02e02d02c02a02902802702602502302102001e01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xbb0b80b70b60b50b40b10b00af0ae0ad0ac0aa0a80a50a30a209e09c09b09a09909709409209108f08e08c08b08908808608308207f07d07b07a07507407107006f06e06d06c06a06906506105f05d05a05905805705605405305205004d04c), (64, 0x14213713613513413313113012f12d12c12b12912812612512411d11b11211110f10e10c10b10a1081071000ff0f70f60f10ef0ed0ec0eb0ea0e90e80e60e50e40e30e00df0de0da0d90d50d40d10d00cf0ce0cb0c90c80c70c60c40c30c10bc), (35, 0x1f71f31ef1e81db1d81d41d21c41bb1a319b19619318d18c18818718117e17617417217016f16d16a16915615214e14d14c146145)]),
  (261, [(64, 0x4904704604504404204104003f03d03903803603503403303203103002f02e02d02c02b02a02902702602402302202102001f01e01d01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xb10b00af0ae0ac0ab0a80a70a60a30a009f09d09b09909509409309109008f08e08b08a08908808708608508208107f07e07d07a07907507407307207107006e06d06a06806606506406306206105d05a05905705505405304f04e04d04b04a), (64, 0x17317016e16d16a16716416316115d15b15915615415315214f14b14814614314013c12d12712311c11811010f0ff0fd0fb0f90f80f60f40f10ed0ec0eb0ea0e60df0de0d60d30d20d10d00cf0ce0ca0c60c50c30c00bf0bb0ba0b90b60b50b4), (22, 0x1eb1e31de1dd1dc1c81c31c21c11be1b91af1ae19218d18c18918418117e17a175)])
]
set_option maxRecDepth 8192 in
private theorem grp24_ok : checkGroup 256 261 grpData24 = true := by decide +kernel
private def grpData25 : List (ℕ × List (ℕ × ℕ)) := [
  (262, [(64, 0x4604504404204104003f03e03d03c03903803703603503403303103002f02e02d02c02b02a02902802702502402202102001f01e01d01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xb40af0ae0ac0a70a30a20a10a009f09e09b09a09909809709008f08e08d08b08a08908808608207f07e07d07c07a07907507407307207006f06e06d06c06b06906806706606506206105f05e05d05c05a05905805705605404e04d04c04b049), (64, 0x14d13f13b13713613512f12b12a12812511a11911611411311010f10d10c10b10a1071020fe0fd0fa0f90f80f70f40f30f20ef0ee0eb0e90e70e60e50e20e10df0dc0d80d50d30d00cf0ce0cc0c90c80c60c50c40c30c20bf0bb0ba0b90b80b5), (34, 0x1ed1ea1d71d61d31c41c31bd1bb1ba1b61b31b11a71a51a31a21a119919819419318918216e16d16816716415c15a159151150)]),
  (263, [(64, 0x4d04b04904804604504304204104003d03a03903803603503403303002f02e02d02c02b02a02902702502402302202102001f01e01d01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xb50b30b10ae0ab0a60a50a40a20a10a009f09d09c09a09909809709609309209108f08e08d08c08a08908708408107f07c07907607507407307107006f06e06d06c06a06806406106005f05e05d05c05b05a05905805705605505405204f04e), (64, 0x15515315014614514314113f13d13b13913813312c12b12912812512211f11e11b11a11811310e10a1071061040fd0fa0f90f20ec0eb0ea0e90e70e50e40e00de0d80d60d50d10d00cf0cd0c90c80c50c40c30c20c10c00be0bc0bb0b90b80b6), (32, 0x1de1d61d31d21c51bf1ba1b71a71a51a019e19b19218e18718518418218117d17517417316d16916115f15e15d15a158)]),
  (264, [(64, 0x4904804604504404104003f03d03b03903803703503403303103002f02e02d02c02b02a02902802702602502302202102001f01e01d01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xb80b70b60b30b10af0ad0ac0ab0a90a80a50a40a30a10a009c09a09709409309008f08e08d08c08a08708608508107e07d07c07b07a07807707607507407307207106f06e06d06c06a06806706506406106005e05d05a05905705405004d04c), (64, 0x14c14314213d13613413012d12812212112011f11e11b11911811711511010f10e10d1091081061031021010fe0fb0f80f60f40f20f10ef0ec0eb0ea0e50e30e00df0de0dd0da0d90d40d30d00cd0cc0c90c80c70c60c50c40c30c10bf0be0bd), (36, 0x1ef1df1db1d01cb1c01b11ac1aa1a71a419c19719619018d18b18818518217f17b17917817417316915e15d15915715515215115014f)]),
  (265, [(64, 0x4504404304204104003f03e03d03c03a03903803603503403303103002f02e02d02c02a02902802702602502402302202102001f01e01d01c01b01a01901801701601501401301201101000f00e00c00b00a009008007006005004003002001), (64, 0xa30a10a009f09e09c09b09a09809609108f08e08d08c08b08a08908808608508007e07d07b07707607507407307107006f06d06c06906806706606506406206106005f05e05d05c05b05a05905805705605405305205104d04a049048047046), (64, 0x15415115014f14c14a14914613f13d13c13812e12d12c12712112011f11911811711511010f10d1081071030fb0f70f20f00ee0e90e30e20e00df0dd0db0d90d00ce0cd0cc0ca0c80c70c50c40c10bc0b90b80b60b50b20ae0ad0ac0ab0a80a6), (28, 0x1da1d51c41b81b31b21b01a91a41a019e19d19819619219018d18918518317916d16a16916215d15b15a)]),
  (266, [(64, 0x4d04c04b04904804704604504404304104003f03c03b03a03903803703503403303203103002f02e02d02c02b02a02802602502302202102001e01d01a01901801701601501401301201101000e00c00b00a009008007006005004003002001), (64, 0xa60a50a30a20a10a009f09e09c09a09909709509409309208f08e08d08c08b08a08908808608508408308107e07d07a07907707607507407307107006f06e06d06c06b06a06906706406306005f05e05d05c05a059058057056055054053052), (64, 0x13012e12d12b12912812712011f11e11b11811611411311111010e10c10b1071040fc0f90f30f10ef0ee0ed0ec0e90e70e60e10e00df0dd0dc0d60d20d00cf0cd0cc0c80c50c40c10bd0bc0bb0b80b70b60b50b40b30b20b00af0ad0a90a80a7), (33, 0x1eb1e11de1d31cd1bd1b81b11b01aa1a71a21a118a18918718518117917817316b16a16916816114914814414313f13c136)]),
  (267, [(64, 0x4804704604504404304104003f03e03c03b03903803603503403303203103002f02e02d02c02b02a02902802702602502402102001f01e01d01c01a01901801701601501401301201101000e00d00c00b00a009008007006005004003002001), (64, 0x9e09d09c09b09909609509409209008f08e08d08b08a08908808708508408207f07e07d07c07b07a07907807707607507307006f06e06d06c06b06a06906806706606506406206106005f05d05b05a05805705605505305205104e04d04b049), (64, 0x12411f11e11d11a11911811711210e10a1071061021011000fd0fb0fa0f80f40ee0ed0ea0e90e80e70e60e40e30e10e00dc0da0d70d40d00cf0cd0ca0c90c80c50c40c30c10c00be0bc0b90b80b70b60b50b30b10ac0ab0a70a60a50a30a209f), (40, 0x1e21da1d91d01ce1c41c11b91b11a51a019d19518e18d18818517717517116616115c15915415315214d14c14814314113813613413313112e129127)])
]
set_option maxRecDepth 8192 in
private theorem grp25_ok : checkGroup 262 267 grpData25 = true := by decide +kernel
private def grpData26 : List (ℕ × List (ℕ × ℕ)) := [
  (268, [(64, 0x4b04904804704604504404103f03e03c03b03903703503403303203103002f02e02d02c02b02a02902802702602502402302202102001f01e01d01c01a01901801701601501401301201101000e00d00c00b00a009007006005004003002001), (64, 0xa70a60a50a40a10a009f09e09d09c09a09909809709509409008f08e08d08c08b08a08908808608508408208007d07c07b07707607507307006f06d06c06b06a06906806706606406306106005e05b05905805705605505405305104f04e04c), (64, 0x14914814314213f13713613313213113012b12a12912211e11d11c11911811610d10c10a1081040fd0f40f10ed0ea0e80e60e50e40e30e10df0d60d30d10d00ce0cd0cb0ca0c70c50c40c30c20c00be0bc0bb0b80b60b50b20b10af0ae0ac0ab), (29, 0x1df1d01cd1ca1c21c01be1bb1a81a318f18918618418017717616c16916616415e15c15a15915715314f14d)]),
  (269, [(64, 0x4804604504404304204104003f03e03d03b03a03903603503403303203103002f02e02d02c02b02902802602502402302102001f01e01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xaa0a60a50a40a30a10a009e09c09b09909809709609509409308d08b08a08908808508408308108007f07e07c07a07807407307106f06e06d06c06b06a06906806706606306206005f05b05a05705605505305205105004f04d04c04b04a049), (64, 0x13913713513313113012f12c12712612112011d11b11711311110f10d10b1091071011000fb0fa0f60ef0eb0ea0e90e80e70e60e40e10df0dc0da0d70d60d50d30d10cc0c90c80c50c30c20c10bf0bd0bb0ba0b90b60b50b30b20b10af0ac0ab), (40, 0x1e41e31d81d71cd1ca1c71c41c01bf1be1b31b019e19418e18b18818217f17a17917517317216716415f15c15a15915715615414e14c14a143142140)]),
  (270, [(64, 0x4c04b04904804704604504404304204104003f03e03c03b03a03603503403303203103002f02e02d02c02b02902802602402102001f01e01c01b01a01901801701601501401301201101000f00d00c00b00a009008007006005004003002001), (64, 0xaf0ab0aa0a70a60a50a30a10a009f09e09c09a09909809609509309208f08e08d08c08a08908808708608508408308207c07b07807507407107006f06e06d06c06b06906806706606306106005f05c05b05a05905805605505405305205104d), (64, 0x15b15815614f14c14b14814614514314114013e13a13413213112f12e12c12912512411c11b11a11611511311210e10c10a1091021000fc0f60ef0ee0ed0e80e60e50e40e30df0db0d40d30cf0cd0c90c70c60c10bf0bb0b90b70b60b40b30b1), (37, 0x1e51e41e21db1da1d01c21be1b91b81b71b61a51a419e19d19719619419319118c18818218117b17717617517316f16a16916616115f15e)]),
  (271, [(64, 0x4504404304204104003f03e03d03c03b03a03803703603503403303203103002f02e02d02c02b02902802702602502302102001f01e01d01c01b01a01801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xab0a90a80a70a60a50a10a009e09c09b09909709509308c08b08a08808708608508308208007f07e07907507407307206f06d06c06b06a06906806706606506306206005f05c05b05a05905705605505405305205105004f04c04b048047046), (64, 0x14314214114013f13e13d13913112f12e12512112011e11c11b11711611311211110d10c10a1091081071061031000fe0f80f70f50ef0e90e80e70e60e50e40e20dc0da0d50d30d20d10d00ca0c90c70c50c30c10c00ba0b80b60b40b20b10b0), (39, 0x1e31e01df1db1d31d21d11cb1ca1c51c41c11b91b31b11aa1a91a819819718d18218117d17c17817117016a16816416316216015815614d14c14b)]),
  (272, [(64, 0x4704604504404304204104003f03e03d03c03b03903803603503403303203002f02e02d02c02b02902802702602502402302101f01e01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xa60a50a40a10a009f09e09d09c09a09909709509409108f08e08d08b08a08908808708408208107f07c07b07907507407307006f06e06d06c06b06a06906806706606506206106005f05e05d05905805605505305205105004e04d04c04b048), (64, 0x13c13913813613513313012e12d12b12a11e11d11c11911811611511411211110d1071041000ff0fe0fb0ee0ed0ea0e80e70e40e30e20e10df0d90d80d40d30d10d00ce0cc0cb0c90c60c40c30c10be0bd0bb0ba0b90b40b30b10b00ae0aa0a8), (37, 0x1dd1dc1cc1ca1c81c41bd1bb1b81ae1a419f19e19919719518e18818717817617117016e16916816616516015915714f14e14b14914513e)]),
  (273, [(64, 0x4a04804704604404304204003f03e03d03c03a03903803703603403303203103002f02e02d02c02b02a02902802702502302202001f01e01d01c01b01801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xad0a60a50a40a30a10a009d09b09a09809709609309209008f08c08b08a08908808608408308208108007f07c07b07407307107006f06e06d06c06b06906806706606506306106005f05e05a05905805705605505305205105004f04d04c04b), (64, 0x14113d13c13b13513012e12412312212011d11c11a11911711511411211110c10b10a1000fe0fc0fa0f90f60f40f10f00ee0ed0e90e70e60e40e20df0dd0da0d80d70d40d30d10d00cc0cb0c70c10bf0bd0bc0bb0b90b70b50b40b30b00af0ae), (38, 0x1d91d71d41c81c11be1ba1b71b61b31ae1aa1a61a419a19719118b18718417c17717617316716316115c158157154153152149146145144143)])
]
set_option maxRecDepth 8192 in
private theorem grp26_ok : checkGroup 268 273 grpData26 = true := by decide +kernel
private def grpData27 : List (ℕ × List (ℕ × ℕ)) := [
  (274, [(64, 0x4a04904704604504404304204003f03d03803703603403303203103002f02e02d02c02b02a02902802702602502402302202102001e01d01c01b01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xb70b50b00af0ad0a90a80a50a40a109e09d09609509409209109008e08d08c08b08a08908708608508208107f07c07807607207006e06d06c06b06a06906806706606506406305f05e05a05905805705605505405305205105004e04d04c04b), (64, 0x15615515214e14714614414314114013c13b13613513412e12b12a12812712611c11911711411211111010f10b10a1091041030fb0f90f60f50f20f10ee0e70e50e40e30e20e10e00df0dc0d80d70d40d30cc0c60c40c30c10c00bf0be0bd0ba), (33, 0x1d71d61cd1c71c51c21bb1b51ae1ad1aa1a61a419419119018b18a18918718318218017717617016f16b166165160159158)]),
  (275, [(64, 0x4e04d04c04b04a04904804704504404204104003f03d03c03a03903303203103002f02e02c02b02902802602502402302102001f01e01d01c01b01a01901801701601501401201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xb90b70b50b20b10ae0ad0a90a509f09e09d09c09b09909809609409309109008f08908808708608408308208108007e07c07807707607207106e06c06b06906806606506406306206106005f05e05d05c05905805705505405305205105004f), (64, 0x15c15714714314113c13813513412e12d12011e11d11b11911811311211111010f1091050ff0fc0fa0f60f30f10ef0ee0ea0e80e50e30e20e10e00df0de0dd0db0d70d60d50d40d10d00ce0cc0cb0c90c80c70c60c40c30c20c00bf0bd0bb0ba), (32, 0x1d61d51bf1bc1bb1b71b61ae1ac1a819d19c19b19819719118c18a18918718618217f17d17c17617516d16c16b16615f)]),
  (276, [(64, 0x4c04b04a04904604504404204104003f03e03d03b03703603303203103002f02e02d02c02b02a02902802702502402202102001f01e01d01c01b01a01901801701601501401301201101000e00d00c00b00a009008007006005004003002001), (64, 0xbc0bb0b70b50b40b30b10b00af0ae0ac0aa0a90a70a60a50a40a20a109d09c09b09a09909609509409109008e08d08c08a08808408308208108007f07c07b07a07907707607006e06d06c06b06906606506306205e05a05905805705505004d), (64, 0x14113f13c13a13513312e12b12912612512412312112011f11d11c11b11a11911811611311111010f10e10b1061041010fa0f80f60f50f20f10ee0ed0ec0eb0ea0e70df0de0db0d90d80d70d60d50d30d20d10ce0cd0cc0cb0c90c80c60c00bd), (37, 0x1d71d61d31d11cd1c21ba1b91b71b61b41b21af1ac1ab1aa19318918618518418017c17b17216f16516316215c15a15815615414e14a143)]),
  (277, [(64, 0x4e04c04a04904704604504304204104003f03e03d03b03a03803703303203103002f02e02d02c02b02a02902802702502402202001f01e01d01c01b01a01801701601501401301201101000f00d00c00b00a009008007006005004003002001), (64, 0xae0ad0ac0a90a60a50a40a30a10a009c09a09909809709509409309209108908508308208108007f07c07b07907807707607507407307207106f06e06d06b06a06706606506106005f05e05d05c05b05a05905805705605505405205105004f), (64, 0x13b13a13613413212e12d12a12812312111f11e11b11911611511311210f10e10b1051040f90f70f50f30f00ee0ec0ea0e90e70e30e10e00de0dd0db0d90d50d20d10d00ce0cc0ca0c70c60c50c40c30be0bd0bc0bb0b90b80b60b50b40b30b1), (36, 0x1d41d21cb1c01bb1b81a319319219119018818618518217f17e17b17a17817417317216c16b16a16916616015e15b159153152149143)]),
  (278, [(64, 0x4a04904804604504404304204104003f03e03d03b03a03803603503403303203103002f02e02d02c02b02a02902802702502402302001f01e01d01c01b01901801701601501401201101000e00d00c00b00a009008007006005004003002001), (64, 0xab0a90a50a40a30a10a009f09d09c09b09a09709509409309209109008d08c08908808408308208007e07507407307207107006f06e06d06c06a06706606506406306206106005e05d05c05b05905805705605505305205105004f04e04c04b), (64, 0x16916416316116015c15715615515415315214f14813b13913713112c12512412111e11d11811711611511311211110e10c1051010fd0fb0f40f20f10ec0ea0e90e70e20e00dd0da0d90d00cf0ca0c90c80c70c60c20c10c00bd0b90b80b40ae), (36, 0x1d71d51d41d21c91c11bf1bc1b91b21ad1ac1ab1a71a51a219f19a19819719519018b18718518218117f17d17b17617417216f16d16c)]),
  (279, [(64, 0x4904804704604504404304204003f03e03d03b03a03903803703603303203103002f02e02d02c02b02a02802702602302102001f01e01d01c01b01a01801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xa30a009e09d09b09809709509409309209108f08a08908808708608408308208108007f07e07c07b07a07907807707507407207006e06d06c06b06a06906706606506406306206005d05c05a05805705605405205105004f04e04d04c04b04a), (64, 0x12912412312112011f11e11c11811611211010c10b1091041000fb0f90f40f30f20f10f00ed0eb0ea0e70e40e30e20e10e00df0dd0d80d70d30d20d00cf0ce0cc0cb0c70c50c40c30c10be0bd0bb0b70b40b30b20b10b00af0ae0ab0a60a50a4), (44, 0x1d41d11be1b31a61a119f19318e18d18b18918818618418017f17e17b17917417316f16e16316216115915615315014f14d14113d13913713513113012f12d12c12a)])
]
set_option maxRecDepth 8192 in
private theorem grp27_ok : checkGroup 274 279 grpData27 = true := by decide +kernel
private def grpData28 : List (ℕ × List (ℕ × ℕ)) := [
  (280, [(64, 0x5004f04e04b04904804704504404204104003f03e03c03b03903603403303203002f02e02d02c02b02a02802702502402202102001f01e01d01c01b01901801701601501401301201101000f00d00c00b00a009008007006005004003002001), (64, 0xc00be0bd0bc0bb0ba0b50ac0ab0a60a40a30a20a109f09e09b09809709409309109008e08908708608508408308208108007b07a07807607507107006f06d06c06b06a06906806506406206106005f05e05d05b05a059057056055054053051), (64, 0x15815415315114c14a14914814714114013e13d13c13813213012f12e12c12812512312112011e11d11a11711611511411311210e10a1081071011000fb0f80f50f40f10ef0ed0ea0e80e60e30dd0dc0da0d90d60d10cf0ca0c90c60c50c40c2), (32, 0x1c51bd1b81b61b11ad1ac1a61a21a119e19919618f18c18918718618318217c17b17a17917717116b16816715f15d15a)]),
  (281, [(64, 0x4704604504404304204104003f03e03d03c03b03a03803703603403203102f02e02d02c02b02a02802702602502402302202102001e01d01c01b01a01801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xb30ae0ad0ac0a90a50a40a30a009f09c09a09409309108f08e08d08c08908808708608408208108007f07d07c07907807707507307206f06c06b06a06906606506406206105f05e05d05c05b05705605505405305204f04e04d04b04a049048), (64, 0x14d14b14914614213e13d13c13913613513412311f11c11911411211111010e10d10b1081061051041030fd0f90f40f20f10f00ee0ed0eb0ea0e60e20e10de0d80d60d40d20d10cf0ce0cd0cc0cb0ca0c90c80c70c60c50c30c00bf0bc0b90b5), (32, 0x1d01ca1c51b81b71b21b11aa1a51a119418c18918518117c17917416a16215f15e15c15b159158157156153152151150)]),
  (282, [(64, 0x4604404304204104003f03e03d03c03b03a03903803603503303203002f02e02d02c02b02a02902802702602502402302202102001f01e01d01c01b01801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xb30ae0ac0a70a30a20a10a009e09c09b09909509309209109008f08d08808708608508208108007f07e07b07a07507407307106f06e06c06a06906806606506406306206106005f05e05d05c05a05805705605505405305205105004f04a047), (64, 0x15b15815715414714614113f13813713212e12c12812712512311d11c11911611311110b10a1031021000ff0fe0fd0fa0f90f80f30f10f00ef0ee0e40e20e10df0dc0d90d80d50cf0ce0cd0cc0ca0c90c70c60c50bf0be0bd0bc0ba0b90b70b6), (36, 0x1d01cc1cb1ca1c91c71c41c21c11bc1ba1b71b61af1a31a21a019c19b19a19819519018f18c18b18a18618117c17b17316e16715e15c)]),
  (283, [(64, 0x4f04b04a04804704604404304104003f03e03d03c03b03a03703603503303203103002f02e02d02c02b02a02902802702502402202101e01d01c01b01a01901801701601501401301201101000d00c00b00a009008007006005004003002001), (64, 0xc40c30c10b90b80b60b30b20b10ab0aa0a50a40a30a20a009f09c09909809209008f08d08b08a08908608508408007f07b07a07907707507407307006f06e06d06c06b06a06906806606506406306206105d05c05a058056055054053052051), (64, 0x14f14e14d14c14a14914313d13c13813513413213112e12a12812712612412011e11910f10e10a1091071051021010fe0fc0f90f50f20f10f00ef0ee0ed0eb0e90e70e40e30e20e10df0de0dd0dc0db0d90d70d50d40d00ce0cb0ca0c90c80c7), (39, 0x1cf1ca1c91c21b51b11a91a81a71a11a019719619018b18a18918318118017e17d17b17517417016f16916816716516416116015f15d159158150)]),
  (284, [(64, 0x4504404304204104003f03e03d03c03b03a03903703603403303203103002f02e02c02b02a02902802702602502402302202102001e01d01c01b01a01901801701601501401301201101000e00d00c00b00a009008007006005004003002001), (64, 0xad0ab0aa0a50a40a30a20a10a009c09909809609509309209109008f08e08c08908808708608508407f07e07c07b07a07907407307006f06e06c06b06a06906806606506406306206106005e05c05a05605505405305204f04e04c04a048046), (64, 0x14414013813713213112f12d12c12612211e11d11811611511311110f10a1061040fb0f80f70f60f20f10f00ed0ec0eb0ea0e90e70e20e00dc0da0d90d80d50d40d20d10d00cf0cc0cb0ca0c90c80c70c50c40c20c00be0bc0ba0b90b80b20b0), (38, 0x1cc1c81c71c21c01af1ac19d19218f18e18d18b18a18918718618417f17d17c17916a16916616516115c15815715615315214f14d14c149146)]),
  (285, [(64, 0x4504404304104003f03e03d03c03b03a03903803703603503303203002f02e02c02b02a02902802702602502402302202102001e01d01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xae0ad0ac0aa0a90a60a40a30a209f09b09709509409209109008e08c08708608508408308108007f07e07c07a07907807607507407307207006e06c06b06a06906806606506406306206106005c05805605505405305104f04e04b04a047046), (64, 0x13513012e12b12a12812712612512412312111c11b11711611110d10a1091081051041010fe0fd0fa0f90f70f40f10ef0ec0e90df0dd0db0da0d90d80d50d30d10ce0cc0c90c80c70c60c50c40c20c10c00bf0be0bc0bb0ba0b90b80b70b10b0), (36, 0x1c01b91b61b51b21b01ad1a81a219f19d19a19619519219118918718618117c17116d16916316215d15b15615415214e14d147141138)])
]
set_option maxRecDepth 8192 in
private theorem grp28_ok : checkGroup 280 285 grpData28 = true := by decide +kernel
private def grpData29 : List (ℕ × List (ℕ × ℕ)) := [
  (286, [(64, 0x4704604504304204104003f03e03d03c03b03a03903703603403303102f02e02d02c02b02a02902802702602502402302202001f01e01d01c01b01a01901801701601501401301201101000e00d00c00b00a009008007006005004003002001), (64, 0xb10b00af0ae0ad0ab0aa0a40a30a20a109f09a09809709309209008e08d08c08b08608508408208108007f07e07d07a07907707607507407307206f06e06c06b06a06806606506406206106005d05c05b05a05605505405305204f04e04a049), (64, 0x13413012c12b12712412112011d11c11a11311210f10c10b10a1081071031010ff0fe0fd0fc0fa0f70f60f30f10f00ef0ee0eb0ea0e80e30e20e00df0db0da0d90d80d70d60d50d30d00cf0cc0cb0c80c70c60c40c20c10bd0b90b70b60b40b2), (32, 0x1c61c51c41c31ba1ae1ab1a81a71a419519218618417d17a17417016d16b16a15c14d14c14814513f13d13c137136135)]),
  (287, [(64, 0x4b04a04904804704604504404304204003f03e03d03b03a03903803703603503203102f02e02d02c02b02a02902802702602402302001d01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xab0aa0a90a70a50a30a20a10a009f09d09a09909709509409008c08b08a08708508408308208108007f07e07d07c07b07307106f06e06d06b06a06806706606506406306206106005f05d05c05b05a05905805705505405305004f04e04d04c), (64, 0x12312111d11b11911711611511010b10a1081071061031010ff0fe0fd0fc0fa0f90f80f70f60f30ef0ee0ec0eb0ea0e90e70e40e20e10e00df0dd0da0d70d60d40d30cf0ce0cc0cb0c80c70c60c50c40c20c10bf0bc0ba0b90b60b00af0ad0ac), (42, 0x1c01bc1b61b01ac1aa1a919d19c19319018e18017b17a17617516d16b16716616516316215e15d15915415214914514113f13b13913713413312f12d12c126)]),
  (288, [(64, 0x4a04904804604504404304204003f03e03d03c03b03903603503203103002f02e02d02c02b02a02902802702602502402302202001f01e01c01b01a01901801701601501401301201101000f00d00c00b00a009008007006005004003002001), (64, 0xa30a10a009e09c09a09909509409209108d08c08a08808608508408308208108007e07d07c07807507307107006f06d06c06b06a06906706606506406306206106005f05e05d05c05b05a05905805705605505405305205105004f04e04d04c), (64, 0x13d13b13a13613212d12b12a12812011f11e11110f10e10b10a1081041030fd0fc0fb0fa0f90f70f30f20ef0ed0e80e70e10e00df0dd0da0d90d70d10ce0ca0c90c80c70c50c30c10c00bd0bc0bb0ba0b90b70b40b00af0ae0ad0a90a80a70a4), (36, 0x1c01b81b21b11ae1ad1ab1a81a51a319d19a19919619518f18d18c18b18518117917817617316416216015615115014f14d14a149146)]),
  (289, [(64, 0x4504404304204104003f03e03d03c03a03903803603403303203103002f02e02d02c02b02a02902802702602502402302102001f01e01d01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xa70a50a10a009f09e09d09a09909809609409309208e08d08808608208007f07d07c07b07a07607307207106d06c06b06a06906806706506406306206106005f05d05c05b05a05705505405305205105004f04e04d04c04b04a049048047046), (64, 0x14213b13a13413313112d12c12612412112011f11e11b11711611410d10c10a1091071061000ff0fc0f90f50f40f20f00ef0ee0ed0ec0eb0e40e20df0de0db0da0d90d80d40cf0cc0cb0c90c50c40c10c00bf0bd0ba0b70b50b30b10af0ae0a8), (41, 0x1c51c41c21bf1bc1bb1ba1a91a81a019218f18d18b18818618418118017917817717516c16b16916516416315d15915815515415214f14b149146145143)]),
  (290, [(64, 0x4904804704604404304204003f03e03d03c03b03a03903803703603503403303203103002e02d02c02b02a02902802702602402001f01d01c01b01a01901801701601501401301201101000f00d00c00b00a009008007006005004003002001), (64, 0xa60a40a30a20a009f09e09d09c09b09a09709609509109008f08e08d08c08b08908808608508408308208007e07d07c07a07307107006d06c06b06a06906806706606506406306206106005f05e05d05b05a05905705605405305205004f04b), (64, 0x12f12c12612511e11711511411110d10c10a1081061051041021011000f80f20f10ef0ee0ec0e90e80e60e50e30e10e00df0dd0db0d80d50d40d30d10d00cf0ce0cc0cb0c90c80c60c30bf0bd0bb0ba0b70b60b50b20b10ae0ab0aa0a90a80a7), (38, 0x1c31b61b01ae1a81a219a18618417c17a17917817617416e16816716616416316216115f15915815014d14714314013e13b139138134133130)]),
  (291, [(64, 0x4c04b04904804704504404204003f03e03d03c03a03903803603303203103002f02e02d02c02b02a02902702602502402202102001f01d01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xb00af0ae0ab0aa0a70a60a40a009f09d09809709609509309109008f08e08608408308208108007e07d07c07b07a07607407307207107006f06d06c06a06906706606306106005f05e05d05c05b05a05905805605505405305205105004e04d), (64, 0x13713313113012e12d12912811f11c11911210f10e10b10a1091081051011000fb0fa0f70f40f30f10f00ef0ee0ed0eb0e60e50e30e00df0de0dd0db0d70d60d30d20cf0ce0cd0cc0cb0ca0c80c40c30c10c00bf0be0bc0bb0ba0b90b70b60b5), (43, 0x1bf1b91b41a71a519719519419219118e18d18a18618418217e17b17817717417116e16d16516015d15b15a15815715515415115014e14d14c14a145143141139)])
]
set_option maxRecDepth 8192 in
private theorem grp29_ok : checkGroup 286 291 grpData29 = true := by decide +kernel
private def grpData30 : List (ℕ × List (ℕ × ℕ)) := [
  (292, [(64, 0x4404304203f03e03d03c03b03a03903803703603503403303203103002f02e02d02c02b02a02902802702602502402302202102001f01e01d01b01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xad0ac0a80a50a30a009e09d09c09b09a09909809709208f08e08d08c08b08908808608307f07d07c07b07a07707407207106f06c06b06a06906806706606506406306106005f05c05b05a05905605505405305205104f04e04d04c04b04a047), (64, 0x13313112f12c12a12912812712612412311811311210f10c10b1091081061051021010ff0fc0fa0f80f40f00ee0ed0ec0e60e50e40e30e10e00df0dc0db0d70d60d50d30d20d10c90c80c70c60c50c40c20c00be0bd0bb0b90b50b40b30b10af), (41, 0x1bf1b61b31ae1ab1aa1a81a51a419919519319219018518218017c17817717517016916816616516316216115f15c15b15815715315115014414113b136)]),
  (293, [(64, 0x4804704604504404204103f03e03d03c03b03a03903803703403303102f02e02d02c02b02a02902802702602502402302202102001f01d01c01b01a01801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0x9b09a09709509409309209108f08d08c08a08808708508308208108007e07d07c07a07907707607507407307207107006f06e06d06b06a06906806706606506406306206106005f05e05d05b05a05905705605505405205105004f04e04b049), (64, 0x12c12b12812612512212011f11d1171121111080ff0fd0fc0f80f60f50f40f30ef0eb0e50e40e30e10e00dc0db0d80d70d60d20d10cf0ce0cc0cb0ca0c80c70c60c40c30c20c10bd0bb0ba0b90b70b60b50b30b20b10ad0aa0a50a40a109f09e), (42, 0x1bd1b91b71b61ae1ad1ab1a91a619f19519419018e18d18b18918217e17d17a16916816515d15615515315215014f14e14b14514314013e13c13a135132130)]),
  (294, [(64, 0x4d04b04804704404304204103f03e03d03c03b03a03903803703603303102e02d02c02b02a02902802702602502402302202102001f01d01c01b01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0x9e09d09b09a09809709609509409309209109008f08e08d08c08708608508408308208107f07e07d07c07b07907707507307207107006f06e06c06b06a06906806606406306206106005e05d05c05b05a05905805705605505205105004f04e), (64, 0x12912612411f11c11b11411110b1091081071051031010ff0fc0fa0f90f50f10f00eb0e90e80e50e40e30e20e10df0de0dc0db0d80d70d50d40d30d20d10d00cf0ce0cc0cb0c80c70c30c20c10bc0ba0b90b70b50b40b20ad0ac0a90a40a009f), (40, 0x1bc1bb1ba1b91b71ab1a51a21a119f19e19d19a19518f18d18c18818217d17316e16916816416316115a15615214a14013913713613413213113012b)]),
  (295, [(64, 0x4504404304104003f03e03d03c03b03a03903803503403303203103002e02d02c02b02a02902702602502402302202102001f01e01d01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0x9e09d09c09b09a09909709609409309209008f08c08b08a08908808708408308208007d07c07b07907807407307107006d06c06b06a06906806606506406306206106005e05d05c05b05a05905805705505405205004f04e04d04b049048047), (64, 0x13313213012f12e12912512212111e11411311210e10c1071061041031021010ff0fd0f80f40f00ed0ea0e90e80e50e20df0de0da0d80d10ce0cd0cb0ca0c90c80c60c50c30c20c10c00bb0ba0b90b80b70b20b10af0ad0ac0a90a80a50a40a1), (41, 0x1bb1b11ae1ad1a31a11a019d18f18d18718518117f17e17917416f16d16816316216015f15e15915815415014e14a14914614414214013f13b138137135)]),
  (296, [(64, 0x4604504404304103f03e03d03c03b03903803603503403303203103002f02e02d02c02b02a02902702602502402302202102001f01e01d01c01b01a01901801701601501401301201101000f00d00c00b00a009008007006005004003002001), (64, 0xa109f09e09d09c09909609509309209109008f08e08d08c08b08a08808608508408208108007f07e07d07c07b07807407106e06d06c06a06906806706606506406306206106005f05e05d05b05a05905605505305205105004f04e04d04b047), (64, 0x12912512212112011b11911811411210d10c1091081050fe0fd0f90f80f50f40ec0e80e70e50e30e10de0dd0db0d90d50d30d10cf0ce0cd0cc0cb0c90c80c70c60c50c30c20c00bf0be0b90b80b70b20b10b00ae0ad0ab0aa0a90a80a60a50a4), (49, 0x1b91b71b51b01a91a81a51a31a019f19b19919518d18b18918718217c17b17917817617016f16d16c16b16916616015815715515215114b14814514413e13c13a13913713613413312b)])
]
set_option maxRecDepth 8192 in
private theorem grp30_ok : checkGroup 292 296 grpData30 = true := by decide +kernel
private def grpData31 : List (ℕ × List (ℕ × ℕ)) := [
  (297, [(64, 0x4904804704604304204104003f03e03d03c03b03a03903803603303203103002f02e02d02c02b02a02902702602502402302202102001d01c01b01a01901801701601501401301201101000f00d00c00b00a009008007006005004003002001), (64, 0xa40a309e09d09c09a09909809509409309209008e08d08c08b08a08908808708508308208108007f07d07b07a07907807407107006f06d06c06b06a06906806706606406306206106005f05e05d05c05b05905805705605105004e04d04b04a), (64, 0x14213d13b13913713413212d12812512311611211111010f1081071041031020ff0fe0fc0fb0fa0f80f60f50f40f30f20f10ec0eb0ea0e90e60e50e40e10e00df0d90d80d50d40d20d00cf0c70c50c30c00bb0b80b60b20af0ae0ac0aa0a90a7), (41, 0x1b61b21af1a81a719f19b19418c18b18918318217e17b17917817517417216f16d16816716015f15e15d15815515415014f14d14c14a149148147146144)]),
  (298, [(64, 0x4704404304204104003e03d03c03b03a03903803603503303203103002f02e02d02c02b02a02902802702602502402302202001f01d01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xa60a209d09c09809709509409309209008f08d08c08908708608408208107f07e07d07c07b07a07907707507407207107006e06d06c06b06a06906706506406306206106005f05e05d05a05905805705505405305104f04e04d04c04b04a048), (64, 0x12712212112011f11e11d11911111010f10d10c10a1091071061041031010fe0fc0f80f50f40ed0ea0e90e30e10e00df0de0dc0db0d60d40d10d00cf0ce0cd0cc0cb0c80c70c60c20bf0bd0bc0ba0b90b80b70b10b00af0ad0ac0ab0aa0a80a7), (37, 0x1b11a019f19218a18818318017f17b17a17717516f16716015815114e14d14b14814714514414314214113f13b13a13613413012f12b128)]),
  (299, [(64, 0x4504404304204104003e03d03c03b03a03903803503303203103002f02e02d02c02b02a02902702602502402302202102001f01e01d01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001), (64, 0xaf0ad0ac0aa0a70a40a30a209c09b09809609209008f08e08c08b08a08808708608508308107f07e07d07a07907807607306f06e06d06b06a06906806706606506406306206005f05e05d05c05b05905705405105004f04e04c04b048047046), (64, 0x12212011f11e11c11a11810f10c10b10a1091071061051041031020ff0fa0f90f50f40f00ef0ee0e90e80e70e60e50e00df0de0db0d90d80d70d60d50cf0ce0cd0cc0cb0ca0c90c80c50c30c20be0bd0bc0bb0ba0b80b70b50b40b30b20b10b0), (41, 0x1b51b41b21b01a91a71a419d19919719618c17f17917417217116c16b16716616415f15d15a15915515415315214f148145144141140139137136130123)]),
  (300, [(64, 0x4704604504404204003e03d03c03b03a03903803603403203103002f02e02d02c02b02a02902802702602502402302202102001f01e01d01c01b01a01901801701601501401301201101000f00e00c00b00a009008007006005004003002001), (64, 0xa60a50a40a30a109f09d09b09a09809709609509209108d08c08608508308108007f07e07d07c07a07907807707607507307207107006a06706606506406306206005e05d05c05b05a05905805705505305205105004f04e04d04c04a049048), (64, 0x13d13b13813513413012f12e12d12612512312011f11811711511310c10b1061051020fe0fc0fa0f90f10ef0e40e10e00df0de0db0da0d70d50d40d10d00cf0ce0cc0ca0c60c40c10c00bf0be0bd0bb0b80b60b00af0ad0ac0ab0aa0a90a80a7), (38, 0x1b01af1a91a019e19d19819618a18518017f17a17917817317217117016e16d16a16616015e15d15915715515415315114e149146145143141)])
]
set_option maxRecDepth 8192 in
private theorem grp31_ok : checkGroup 297 300 grpData31 = true := by decide +kernel

theorem solve : OMA.R_oeis_a237643_R1.H1 := by
  have hok := sieve_ok
  dsimp only at hok
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hw0, hw1⟩, hb0⟩, hb1⟩, hpt⟩, hcnt2⟩, hhr1⟩, hhreq⟩ := hok
  have hagree0 : ∀ i < 64 * 1024, (primeMask &&& mask65536).testBit i = primeMask.testBit (0 * 1024 + i) := by
    intro i hi; rw [Nat.testBit_and, zero_mul, zero_add]
    have : mask65536.testBit i = true := by
      unfold mask65536; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (by omega)
    rw [this, Bool.and_true]
  have hblk_pm : ∀ base, base + 1024 ≤ M →
      Nat.count Nat.Prime (base + 1024) = Nat.count Nat.Prime base + pop1024 ((primeMask >>> base) &&& mask1024) := by
    intro base hbd
    have h := count_primes_add_block (base := base) (off := 1024) le_rfl hbd
    rwa [and_mask1024_self] at h
  obtain ⟨hc0_end, hbc0⟩ := checkBlkCnt_sound hblk_pm 64 (primeMask &&& mask65536) 0 (by decide) hagree0
    (by simpa [Nat.count_zero] using hb0)
  have hagree1 : ∀ i < 64 * 1024,
      ((primeMask >>> 65536) &&& mask65536).testBit i = primeMask.testBit (64 * 1024 + i) := by
    intro i hi; rw [Nat.testBit_and, Nat.testBit_shiftRight]
    have : mask65536.testBit i = true := by
      unfold mask65536; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (by omega)
    rw [this, Bool.and_true]
  rw [show (0 + 64) * 1024 = 64 * 1024 by rfl] at hc0_end
  have hb1' : (checkBlkCnt blkCnt128 64 ((primeMask >>> 65536) &&& mask65536) 64
      (Nat.count Nat.Prime (64 * 1024))).1 = true := by
    rw [← hc0_end]; simpa [Nat.count_zero] using hb1
  obtain ⟨hc1_end, hbc1⟩ := checkBlkCnt_sound hblk_pm 64 ((primeMask >>> 65536) &&& mask65536) 64
    (by decide) hagree1 hb1'
  have hbc : ∀ b < 128, ((blkCnt128 >>> (16 * b)) &&& 65535) = Nat.count Nat.Prime (b * 1024) := by
    intro b hb
    by_cases h64 : b < 64
    · exact hbc0 b (Nat.zero_le _) (by omega)
    · exact hbc1 b (by omega) (by omega)
  have hLowPi : ∀ x < 131072, lowPi x = Nat.primeCounting x :=
    fun x hx => lowPi_eq hw0 hw1 hbc hx
  have hw0_m0 : (primeMask &&& mask65536) &&& mask1024 = (primeMask >>> 0) &&& mask1024 := by
    apply Nat.eq_of_testBit_eq; intro i; rw [Nat.shiftRight_zero, Nat.testBit_and, Nat.testBit_and, Nat.testBit_and]
    by_cases hi : i < 1024
    · have : mask65536.testBit i = true := by
        unfold mask65536; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true (by omega)
      simp [this]
    · have : mask1024.testBit i = false := by
        unfold mask1024; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
        exact decide_eq_false hi
      simp [this]
  have hw0_m1 : ((primeMask &&& mask65536) >>> 1024) &&& mask1024 = (primeMask >>> 1024) &&& mask1024 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases hi : i < 1024
    · have : mask65536.testBit (1024 + i) = true := by
        unfold mask65536; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true (by omega)
      simp [this]
    · have : mask1024.testBit i = false := by
        unfold mask1024; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
        exact decide_eq_false hi
      simp [this]
  have hcnt2048 : Nat.count Nat.Prime 2048 ≥ 300 := by
    have c1 := count_primes_add_block (base := 0) (off := 1024) le_rfl (by decide)
    have c2 := count_primes_add_block (base := 1024) (off := 1024) le_rfl (by decide)
    have ha : ∀ x : ℕ, (x &&& mask1024) &&& ((1 <<< 1024) - 1) = x &&& mask1024 := fun x => by
      change (x &&& mask1024) &&& mask1024 = _; rw [Nat.and_assoc, Nat.and_self]
    simp only [Nat.count_zero, zero_add, ha] at c1
    simp only [ha] at c2
    rw [show 1024 + 1024 = 2048 by rfl, c1] at c2
    rw [hw0_m0, hw0_m1] at hcnt2
    omega
  have hpTab : ∀ n, 1 ≤ n → n ≤ 300 → pLookup n = Nat.nth Nat.Prime (n - 1) := by
    intro n hn1 hn300
    exact checkPTable_sound 2048 0 (by decide) (by simpa [Nat.count_zero] using hpt) n
      (by simp [Nat.count_zero]; omega)
      (by simp only [zero_add, le_min_iff]; exact ⟨hn300, by omega⟩)
  have hcnt131 : (checkBlkCnt blkCnt128 64 ((primeMask >>> 65536) &&& mask65536) 64
      (checkBlkCnt blkCnt128 64 (primeMask &&& mask65536) 0 0).2).2 = Nat.count Nat.Prime 131072 := by
    have h1 : (checkBlkCnt blkCnt128 64 (primeMask &&& mask65536) 0 0).2 = Nat.count Nat.Prime (64 * 1024) := by
      simpa [Nat.count_zero] using hc0_end
    rw [h1]
    simpa [show (64 + 64) * 1024 = 131072 by rfl] using hc1_end
  have hHiTri : TriOk hiTri := by
    rw [hcnt131] at hhr1 hhreq
    rw [← hhreq]
    exact sweepHiOuter_sound rfl hblk_pm (fun base rem pk rest hm hbd hhm hc => runHiBlock_sound hbd hpTab 4000 rem pk rest hm hhm hc) 9 131072 0 0 hiPieces 0 (by decide)
      (fun _ _ _ _ _ h => by simp at h) hhr1
  intro n hn0 hn300 r hr
  exact
    if hn0_31 : n < 208 then
      if hn0_15 : n < 147 then
        if hn0_7 : n < 105 then
          if hn0_3 : n < 75 then
            if hn0_1 : n < 53 then
              checkGroup_sound 1 52 grpData0 grp0_ok hpTab hLowPi hHiTri n (by omega) (by omega) r hr
            else
              checkGroup_sound 53 74 grpData1 grp1_ok hpTab hLowPi hHiTri n (by omega) (by omega) r hr
          else
            if hn2_3 : n < 91 then
              checkGroup_sound 75 90 grpData2 grp2_ok hpTab hLowPi hHiTri n (by omega) (by omega) r hr
            else
              checkGroup_sound 91 104 grpData3 grp3_ok hpTab hLowPi hHiTri n (by omega) (by omega) r hr
        else
          if hn4_7 : n < 128 then
            if hn4_5 : n < 117 then
              checkGroup_sound 105 116 grpData4 grp4_ok hpTab hLowPi hHiTri n (by omega) (by omega) r hr
            else
              checkGroup_sound 117 127 grpData5 grp5_ok hpTab hLowPi hHiTri n (by omega) (by omega) r hr
          else
            if hn6_7 : n < 138 then
              checkGroup_sound 128 137 grpData6 grp6_ok hpTab hLowPi hHiTri n (by omega) (by omega) r hr
            else
              checkGroup_sound 138 146 grpData7 grp7_ok hpTab hLowPi hHiTri n (by omega) (by omega) r hr
      else
        if hn8_15 : n < 180 then
          if hn8_11 : n < 164 then
            if hn8_9 : n < 156 then
              checkGroup_sound 147 155 grpData8 grp8_ok hpTab hLowPi hHiTri n (by omega) (by omega) r hr
            else
              checkGroup_sound 156 163 grpData9 grp9_ok hpTab hLowPi hHiTri n (by omega) (by omega) r hr
          else
            if hn10_11 : n < 172 then
              checkGroup_sound 164 171 grpData10 grp10_ok hpTab hLowPi hHiTri n (by omega) (by omega) r hr
            else
              checkGroup_sound 172 179 grpData11 grp11_ok hpTab hLowPi hHiTri n (by omega) (by omega) r hr
        else
          if hn12_15 : n < 194 then
            if hn12_13 : n < 187 then
              checkGroup_sound 180 186 grpData12 grp12_ok hpTab hLowPi hHiTri n (by omega) (by omega) r hr
            else
              checkGroup_sound 187 193 grpData13 grp13_ok hpTab hLowPi hHiTri n (by omega) (by omega) r hr
          else
            if hn14_15 : n < 201 then
              checkGroup_sound 194 200 grpData14 grp14_ok hpTab hLowPi hHiTri n (by omega) (by omega) r hr
            else
              checkGroup_sound 201 207 grpData15 grp15_ok hpTab hLowPi hHiTri n (by omega) (by omega) r hr
    else
      if hn16_31 : n < 256 then
        if hn16_23 : n < 232 then
          if hn16_19 : n < 220 then
            if hn16_17 : n < 214 then
              checkGroup_sound 208 213 grpData16 grp16_ok hpTab hLowPi hHiTri n (by omega) (by omega) r hr
            else
              checkGroup_sound 214 219 grpData17 grp17_ok hpTab hLowPi hHiTri n (by omega) (by omega) r hr
          else
            if hn18_19 : n < 226 then
              checkGroup_sound 220 225 grpData18 grp18_ok hpTab hLowPi hHiTri n (by omega) (by omega) r hr
            else
              checkGroup_sound 226 231 grpData19 grp19_ok hpTab hLowPi hHiTri n (by omega) (by omega) r hr
        else
          if hn20_23 : n < 244 then
            if hn20_21 : n < 238 then
              checkGroup_sound 232 237 grpData20 grp20_ok hpTab hLowPi hHiTri n (by omega) (by omega) r hr
            else
              checkGroup_sound 238 243 grpData21 grp21_ok hpTab hLowPi hHiTri n (by omega) (by omega) r hr
          else
            if hn22_23 : n < 250 then
              checkGroup_sound 244 249 grpData22 grp22_ok hpTab hLowPi hHiTri n (by omega) (by omega) r hr
            else
              checkGroup_sound 250 255 grpData23 grp23_ok hpTab hLowPi hHiTri n (by omega) (by omega) r hr
      else
        if hn24_31 : n < 280 then
          if hn24_27 : n < 268 then
            if hn24_25 : n < 262 then
              checkGroup_sound 256 261 grpData24 grp24_ok hpTab hLowPi hHiTri n (by omega) (by omega) r hr
            else
              checkGroup_sound 262 267 grpData25 grp25_ok hpTab hLowPi hHiTri n (by omega) (by omega) r hr
          else
            if hn26_27 : n < 274 then
              checkGroup_sound 268 273 grpData26 grp26_ok hpTab hLowPi hHiTri n (by omega) (by omega) r hr
            else
              checkGroup_sound 274 279 grpData27 grp27_ok hpTab hLowPi hHiTri n (by omega) (by omega) r hr
        else
          if hn28_31 : n < 292 then
            if hn28_29 : n < 286 then
              checkGroup_sound 280 285 grpData28 grp28_ok hpTab hLowPi hHiTri n (by omega) (by omega) r hr
            else
              checkGroup_sound 286 291 grpData29 grp29_ok hpTab hLowPi hHiTri n (by omega) (by omega) r hr
          else
            if hn30_31 : n < 297 then
              checkGroup_sound 292 296 grpData30 grp30_ok hpTab hLowPi hHiTri n (by omega) (by omega) r hr
            else
              checkGroup_sound 297 300 grpData31 grp31_ok hpTab hLowPi hHiTri n (by omega) (by omega) r hr

end OMAProofA237643

theorem OMA.solution : OMA.R_oeis_a237643_R1.H1 := OMAProofA237643.solve
