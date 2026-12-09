import OMAReductions.R_oeis_a238643_R1
import Mathlib

/-!
# Proof of oeis-a238643.R1.H1

Certifies `0 < a n` for `2 < n ≤ 3000` by proving:
1. Soundness and completeness of `12k ± {1, 5, 7, 11}` trial division (`isPrimeFast_iff` for `n < 2265025`).
2. Soundness of `32`-chunked `piChunks` (`736` entries) for `Nat.primeCounting`.
3. `120` pure kernel-`rfl` witness blocks (`witBlk_0`..`witBlk_119`) covering `3 ≤ n ≤ 3000`.
-/

namespace OEIS_A238643_H1

open OMA.S_oeis_a238643
open OMA.R_oeis_a238643_R1

private def check4 (n d : ℕ) : Bool :=
  !(n % d == 0) && !(n % (d + 2) == 0) && !(n % (d + 6) == 0) && !(n % (d + 8) == 0)

private def isPrimeAux : ℕ → ℕ → ℕ → Bool
  | 0, n, d => Nat.blt n (d * d)
  | fuel + 1, n, d =>
    if Nat.blt n (d * d) then true
    else check4 n d && isPrimeAux fuel n (d + 12)

private lemma isPrimeAux_sound :
    ∀ (fuel n d : ℕ), 5 ≤ d → d % 12 = 5 →
      isPrimeAux fuel n d = true →
      ∀ m : ℕ, d ≤ m → m < d + 12 * fuel → m * m ≤ n →
        m % 2 ≠ 0 → m % 3 ≠ 0 → ¬ m ∣ n
  | 0, n, d, _, _, h, m, hdm, _, hmsq, _, _, _ => by
    simp only [isPrimeAux, Nat.blt_eq] at h
    have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
    omega
  | fuel + 1, n, d, hd5, hd12, h, m, hdm, hmlt, hmsq, hm2, hm3, hdvd => by
    simp only [isPrimeAux] at h
    split at h
    · rename_i hlt
      rw [Nat.blt_eq] at hlt
      have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · simp only [Bool.and_eq_true, check4, Bool.not_eq_true'] at h
      rcases h with ⟨⟨⟨⟨h0, h2⟩, h6⟩, h8⟩, hrec⟩
      by_cases hmd : m < d + 12
      · have hcases : m = d ∨ m = d + 2 ∨ m = d + 6 ∨ m = d + 8 := by omega
        have hmod := Nat.dvd_iff_mod_eq_zero.mp hdvd
        rcases hcases with rfl | rfl | rfl | rfl <;> simp_all
      · exact isPrimeAux_sound fuel n (d + 12) (by omega) (by omega) hrec m
          (by omega) (by omega) hmsq hm2 hm3 hdvd

private lemma not_dvd_of_prime_of_lt {n : ℕ} (r : ℕ) (hp : n.Prime) (hr5 : 5 ≤ r) (hrlt : r < n) :
    (!(n % r == 0)) = true := by
  have hne : n % r ≠ 0 := fun hmod => by
    rcases hp.eq_one_or_self_of_dvd r (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega
  simp [hne]

private lemma isPrimeAux_of_prime :
    ∀ (fuel n d : ℕ), 5 ≤ d → n.Prime → n < (d + 12 * fuel) * (d + 12 * fuel) →
      isPrimeAux fuel n d = true
  | 0, n, d, _, _, hlt => by
    simp only [isPrimeAux, Nat.blt_eq]
    simpa using hlt
  | fuel + 1, n, d, hd5, hp, hlt => by
    simp only [isPrimeAux]
    by_cases hnd : n < d * d
    · rw [if_pos (Nat.blt_eq.mpr hnd)]
    · rw [if_neg (by intro h; exact hnd (Nat.blt_eq.mp h))]
      have hd2n : d * d ≤ n := by omega
      have hsub1 : d + 8 < d * d := by nlinarith
      have hc4 : check4 n d = true := by
        simp only [check4, Bool.and_eq_true]
        refine ⟨⟨⟨not_dvd_of_prime_of_lt d hp (by omega) (by omega),
          not_dvd_of_prime_of_lt (d + 2) hp (by omega) (by omega)⟩,
          not_dvd_of_prime_of_lt (d + 6) hp (by omega) (by omega)⟩,
          not_dvd_of_prime_of_lt (d + 8) hp (by omega) (by omega)⟩
      have hrec := isPrimeAux_of_prime fuel n (d + 12) (by omega) hp
        (by nlinarith)
      simp [hc4, hrec]

private def isPrimeFast (n : ℕ) : Bool :=
  (n == 2) || (n == 3) ||
    (Nat.ble 5 n && !(n % 2 == 0) && !(n % 3 == 0) && isPrimeAux 125 n 5)

private lemma isPrimeFast_iff {n : ℕ} (hn : n < 2265025) :
    isPrimeFast n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPrimeFast, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Nat.ble_eq,
      Bool.not_eq_true'] at h
    rcases h with (rfl | rfl) | ⟨⟨⟨hn5, h2⟩, h3⟩, haux⟩
    · exact Nat.prime_two
    · exact Nat.prime_three
    · by_contra hnp
      have hm_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hm_dvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hm_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hm2 : n.minFac % 2 ≠ 0 := fun h0 => by
        have hd2 : 2 ∣ n := (Nat.dvd_of_mod_eq_zero h0).trans hm_dvd
        have hmod2 := Nat.dvd_iff_mod_eq_zero.mp hd2
        rw [hmod2] at h2; cases h2
      have hm3 : n.minFac % 3 ≠ 0 := fun h0 => by
        have hd3 : 3 ∣ n := (Nat.dvd_of_mod_eq_zero h0).trans hm_dvd
        have hmod3 := Nat.dvd_iff_mod_eq_zero.mp hd3
        rw [hmod3] at h3; cases h3
      have hm5 : 5 ≤ n.minFac := by
        have hm2' := hm_prime.two_le
        omega
      have hm_lt : n.minFac < 5 + 12 * 125 := by
        by_contra hge
        have h1505 : 1505 ≤ n.minFac := by omega
        have hsq' : 1505 ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left h1505 2
        omega
      exact isPrimeAux_sound 125 n 5 (by decide) (by decide) haux n.minFac hm5 hm_lt
        (by simpa [sq] using hm_sq) hm2 hm3 hm_dvd
  · intro hp
    simp only [isPrimeFast, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Nat.ble_eq,
      Bool.not_eq_true']
    by_cases hn2 : n = 2
    · exact Or.inl (Or.inl hn2)
    by_cases hn3 : n = 3
    · exact Or.inl (Or.inr hn3)
    have hn5 : 5 ≤ n := by
      have := hp.two_le
      by_cases hn4 : n = 4
      · subst hn4; norm_num at hp
      · omega
    have hnd2 : n % 2 ≠ 0 := fun h0 => by
      rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    have hnd3 : n % 3 ≠ 0 := fun h0 => by
      rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    refine Or.inr ⟨⟨⟨hn5, by simp [hnd2]⟩, by simp [hnd3]⟩,
      isPrimeAux_of_prime 125 n 5 (by decide) hp (by omega)⟩

private def piChunks : List (List ℕ) := [
  [0, 0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 11],
  [11, 11, 11, 11, 11, 12, 12, 12, 12, 13, 13, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 17, 17, 18, 18, 18],
  [18, 18, 18, 19, 19, 19, 19, 20, 20, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24],
  [24, 25, 25, 25, 25, 26, 26, 27, 27, 27, 27, 28, 28, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31],
  [31, 31, 31, 32, 32, 32, 32, 32, 32, 33, 33, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 35, 35, 36, 36, 36, 36, 36, 36, 37, 37, 37],
  [37, 37, 37, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 40, 40, 40, 40, 40, 40, 41, 41, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 43],
  [43, 44, 44, 44, 44, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48],
  [48, 48, 48, 49, 49, 50, 50, 50, 50, 51, 51, 51, 51, 51, 51, 52, 52, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 54, 54, 54, 54, 54],
  [54, 55, 55, 55, 55, 55, 55, 56, 56, 56, 56, 56, 56, 57, 57, 58, 58, 58, 58, 58, 58, 59, 59, 59, 59, 60, 60, 61, 61, 61, 61, 61],
  [61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 64, 64, 65, 65, 65, 65, 66, 66, 66],
  [66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 67, 67, 67, 67, 67, 67, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 69, 69, 70, 70, 70],
  [70, 71, 71, 71, 71, 71, 71, 72, 72, 72, 72, 72, 72, 72, 72, 73, 73, 73, 73, 73, 73, 74, 74, 74, 74, 74, 74, 75, 75, 75, 75, 76],
  [76, 76, 76, 76, 76, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 80, 80, 80, 80, 80, 80, 80],
  [80, 80, 80, 81, 81, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 83, 83, 84, 84, 84, 84, 84, 84, 85, 85, 85, 85, 86, 86, 86, 86, 86],
  [86, 87, 87, 87, 87, 87, 87, 87, 87, 88, 88, 88, 88, 89, 89, 90, 90, 90, 90, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 92],
  [92, 92, 92, 92, 92, 92, 92, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95, 95, 95, 96, 96, 96, 96, 96, 96, 97, 97, 97],
  [97, 97, 97, 97, 97, 97, 97, 97, 97, 98, 98, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 100, 100, 100],
  [100, 100, 100, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 102, 102, 102, 102, 102, 102, 103, 103, 103, 103, 103, 103, 104, 104, 105, 105, 105, 105, 105],
  [105, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 107, 107, 107, 107, 107, 107, 108, 108, 108, 108, 108, 108, 109, 109, 110, 110, 110, 110, 110, 110, 111],
  [111, 111, 111, 111, 111, 112, 112, 112, 112, 113, 113, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 115, 115, 115, 115, 115, 115, 115, 115, 115],
  [115, 116, 116, 117, 117, 117, 117, 118, 118, 118, 118, 118, 118, 119, 119, 119, 119, 119, 119, 120, 120, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121],
  [121, 122, 122, 122, 122, 123, 123, 123, 123, 123, 123, 124, 124, 124, 124, 124, 124, 124, 124, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 126, 126, 126],
  [126, 126, 126, 126, 126, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 128, 128, 128, 128, 128, 128, 128, 128, 129, 129, 129, 129, 129, 129, 130, 130, 130]
]

private def checkPiChunk : ℕ → ℕ → List ℕ → Option ℕ
  | _, acc, [] => some acc
  | n, acc, x :: xs =>
    let acc' := if isPrimeFast n then acc + 1 else acc
    if x == acc' then checkPiChunk (n + 1) acc' xs else none

private def checkPiChunks : ℕ → ℕ → List (List ℕ) → Bool
  | _, _, [] => true
  | n, acc, c :: cs =>
    match checkPiChunk n acc c with
    | some acc' => checkPiChunks (n + c.length) acc' cs
    | none => false

private lemma checkPiChunk_sound :
    ∀ (xs : List ℕ) (n acc acc' : ℕ),
      n + xs.length < 2265025 →
      acc = Nat.count Nat.Prime n →
      checkPiChunk n acc xs = some acc' →
      acc' = Nat.count Nat.Prime (n + xs.length) ∧
      ∀ k, k < xs.length → xs.getD k 0 = Nat.primeCounting (n + k)
  | [], n, acc, acc', _, hacc, hchk => by
    simp only [checkPiChunk, Option.some.injEq] at hchk
    subst hchk
    exact ⟨by simpa using hacc, fun k hk => by simp at hk⟩
  | x :: xs, n, acc, acc', hbd, hacc, hchk => by
    simp only [checkPiChunk] at hchk
    have hn_lt : n < 2265025 := by simp at hbd; omega
    have hacc' : (if isPrimeFast n then acc + 1 else acc) = Nat.count Nat.Prime (n + 1) := by
      rw [Nat.count_succ, ← hacc]
      cases hpf : isPrimeFast n with
      | false =>
        have hnp : ¬ n.Prime := fun hp => by
          have := (isPrimeFast_iff hn_lt).mpr hp
          rw [this] at hpf; cases hpf
        simp [if_neg hnp]
      | true =>
        have hp : n.Prime := (isPrimeFast_iff hn_lt).mp hpf
        simp [if_pos hp]
    by_cases hxeq : x = if isPrimeFast n then acc + 1 else acc
    · have hbx : (x == if isPrimeFast n then acc + 1 else acc) = true := beq_iff_eq.mpr hxeq
      rw [if_pos hbx] at hchk
      rcases checkPiChunk_sound xs (n + 1) (if isPrimeFast n then acc + 1 else acc) acc'
        (by simp at hbd ⊢; omega) hacc' hchk with ⟨hend, hget⟩
      refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 xs.length] using hend, fun k hk => ?_⟩
      cases k with
      | zero =>
        simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, Nat.add_zero]
        rw [hxeq, hacc']
        rfl
      | succ k' =>
        simp only [List.getD, List.getElem?_cons_succ]
        have hk' : k' < xs.length := by simp at hk; omega
        simpa [List.getD, Nat.add_assoc, Nat.add_comm 1 k'] using hget k' hk'
    · have hbx : (x == if isPrimeFast n then acc + 1 else acc) = false := beq_false_of_ne hxeq
      rw [if_neg (by simp [hbx])] at hchk
      cases hchk

private lemma checkPiChunks_sound :
    ∀ (cs : List (List ℕ)) (n acc : ℕ),
      (∀ c ∈ cs, c.length = 32) →
      n + cs.length * 32 < 2265025 →
      acc = Nat.count Nat.Prime n →
      checkPiChunks n acc cs = true →
      ∀ i, i < cs.length * 32 →
        (cs.getD (i / 32) []).getD (i % 32) 0 = Nat.primeCounting (n + i)
  | [], n, _, _, _, _, _, i, hi => by simp at hi
  | c :: cs, n, acc, hclen, hbd, hacc, hchk, i, hi => by
    have hc32 : c.length = 32 := hclen c List.mem_cons_self
    simp only [checkPiChunks] at hchk
    cases hres : checkPiChunk n acc c with
    | none => rw [hres] at hchk; cases hchk
    | some acc' =>
      rw [hres] at hchk
      rcases checkPiChunk_sound c n acc acc' (by simp at hbd; omega) hacc hres with ⟨hend, hget⟩
      by_cases hi32 : i < 32
      · have hdiv : i / 32 = 0 := Nat.div_eq_of_lt hi32
        have hmod : i % 32 = i := Nat.mod_eq_of_lt hi32
        simp only [hdiv, hmod, List.getD, List.getElem?_cons_zero, Option.getD_some]
        exact hget i (hc32 ▸ hi32)
      · have hle : 32 ≤ i := by omega
        have hi' : i - 32 < cs.length * 32 := by simp at hi; omega
        have hdiv : i / 32 = (i - 32) / 32 + 1 := by omega
        have hmod : i % 32 = (i - 32) % 32 := by omega
        have hrec := checkPiChunks_sound cs (n + c.length) acc'
          (fun x hx => hclen x (List.mem_cons_of_mem c hx))
          (by simp at hbd; omega) hend hchk (i - 32) hi'
        simp only [hdiv, hmod, List.getD, List.getElem?_cons_succ]
        simpa [List.getD, hc32, Nat.add_assoc, show 32 + (i - 32) = i by omega] using hrec

private lemma piChunks_ok : checkPiChunks 0 0 piChunks = true := by rfl

private lemma piChunks_len :
    piChunks.length = 23 ∧ piChunks.all (fun c => c.length == 32) = true := by
  constructor <;> rfl

private def piAt (p : ℕ) : ℕ :=
  (piChunks.getD (p / 32) []).getD (p % 32) 0

private lemma piAt_eq {p : ℕ} (hp : p ≤ 727) :
    piAt p = Nat.primeCounting p := by
  have h := checkPiChunks_sound piChunks 0 0
    (fun c hc => beq_iff_eq.mp (List.all_eq_true.mp piChunks_len.2 c hc))
    (by rw [piChunks_len.1]; omega)
    (by simp [Nat.count_zero])
    piChunks_ok p (by rw [piChunks_len.1]; omega)
  simpa [piAt] using h

private def checkWit (n p : ℕ) : Bool :=
  Nat.ble p 727 && Nat.ble p n && isPrimeFast p &&
  Nat.blt (2 * piAt p + 2 * (n % 2) - 1) 2265025 &&
  Nat.blt (p * n - (1 + n % 2)) 2265025 &&
  isPrimeFast (2 * piAt p + 2 * (n % 2) - 1) &&
  isPrimeFast (p * n - (1 + n % 2))

private lemma checkWit_sound {n p : ℕ} (h : checkWit n p = true) : 0 < a n := by
  simp only [checkWit, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hp727, hpn⟩, hpf⟩, hq1bd⟩, hq2bd⟩, hq1f⟩, hq2f⟩
  have hp_prime : p.Prime := (isPrimeFast_iff (by omega)).mp hpf
  have hpi : piAt p = Nat.primeCounting p := piAt_eq hp727
  have hq1 : (2 * Nat.primeCounting p + 2 * (n % 2) - 1).Prime := by
    rw [← hpi]
    exact (isPrimeFast_iff hq1bd).mp hq1f
  have hq2 : (p * n - (1 + n % 2)).Prime := (isPrimeFast_iff hq2bd).mp hq2f
  have hfin : ({t : ℕ | t.Prime ∧ t ≤ n ∧ (2 * Nat.primeCounting t + 2 * (n % 2) - 1).Prime ∧
      (t * n - (1 + n % 2)).Prime} : Set ℕ).Finite :=
    (Finset.finite_toSet (Finset.range (n + 1))).subset fun t ht =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le ht.2.1)
  exact (Set.ncard_pos hfin).mpr ⟨p, hp_prime, hpn, hq1, hq2⟩

private def checkWitSpan (lo : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => checkWit lo p && checkWitSpan (lo + 1) ps

private lemma checkWitSpan_sound :
    ∀ (lo : ℕ) (ps : List ℕ), checkWitSpan lo ps = true →
      ∀ n, lo ≤ n → n < lo + ps.length → 0 < a n
  | _, [], _, n, hlo, hlt => by simp at hlt; omega
  | lo, p :: ps, hchk, n, hlo, hlt => by
    simp only [checkWitSpan, Bool.and_eq_true] at hchk
    by_cases heq : n = lo
    · subst heq; exact checkWit_sound hchk.1
    · exact checkWitSpan_sound (lo + 1) ps hchk.2 n (by omega) (by simp at hlt ⊢; omega)

private def witBlk_0 : List ℕ := [3, 3, 3, 3, 3, 3, 5, 3, 3, 5, 3, 3, 3, 3, 5, 3, 19, 3, 3, 5, 3, 3, 3, 7, 3]
private lemma witBlk_ok_0 : checkWitSpan 3 witBlk_0 = true := by rfl
private def witBlk_1 : List ℕ := [3, 11, 3, 13, 7, 3, 3, 3, 3, 3, 3, 5, 5, 11, 7, 3, 3, 5, 3, 3, 5, 19, 3, 3, 17]
private lemma witBlk_ok_1 : checkWitSpan 28 witBlk_1 = true := by rfl
private def witBlk_2 : List ℕ := [3, 5, 3, 3, 5, 3, 5, 3, 3, 7, 5, 3, 3, 3, 3, 13, 11, 5, 3, 5, 13, 67, 3, 3, 3]
private lemma witBlk_ok_2 : checkWitSpan 53 witBlk_2 = true := by rfl
private def witBlk_3 : List ℕ := [3, 19, 3, 3, 5, 11, 3, 13, 3, 5, 3, 5, 3, 3, 7, 3, 3, 3, 5, 13, 3, 11, 5, 5, 5]
private lemma witBlk_ok_3 : checkWitSpan 78 witBlk_3 = true := by rfl
private def witBlk_4 : List ℕ := [3, 3, 3, 3, 23, 73, 19, 7, 3, 89, 3, 5, 13, 3, 3, 3, 5, 3, 13, 7, 3, 5, 3, 7, 3]
private lemma witBlk_ok_4 : checkWitSpan 103 witBlk_4 = true := by rfl
private def witBlk_5 : List ℕ := [3, 5, 3, 5, 5, 3, 3, 5, 17, 3, 29, 109, 3, 3, 5, 11, 3, 3, 7, 3, 3, 5, 3, 31, 7]
private lemma witBlk_ok_5 : checkWitSpan 128 witBlk_5 = true := by rfl
private def witBlk_6 : List ℕ := [3, 3, 3, 3, 13, 13, 11, 3, 23, 5, 3, 3, 5, 5, 3, 3, 19, 3, 5, 5, 5, 3, 3, 7, 5]
private lemma witBlk_ok_6 : checkWitSpan 153 witBlk_6 = true := by rfl
private def witBlk_7 : List ℕ := [23, 101, 7, 3, 37, 3, 5, 23, 3, 43, 3, 31, 3, 3, 37, 3, 13, 11, 3, 5, 3, 19, 3, 3, 5]
private lemma witBlk_ok_7 : checkWitSpan 178 witBlk_7 = true := by rfl
private def witBlk_8 : List ℕ := [3, 5, 3, 3, 3, 5, 11, 5, 3, 7, 5, 3, 3, 3, 13, 3, 5, 3, 3, 5, 13, 7, 3, 3, 47]
private lemma witBlk_ok_8 : checkWitSpan 203 witBlk_8 = true := by rfl
private def witBlk_9 : List ℕ := [3, 19, 7, 3, 17, 5, 3, 19, 13, 3, 53, 5, 3, 61, 7, 3, 47, 3, 5, 3, 3, 19, 5, 3, 5]
private lemma witBlk_ok_9 : checkWitSpan 228 witBlk_9 = true := by rfl
private def witBlk_10 : List ℕ := [3, 3, 11, 5, 3, 3, 19, 37, 5, 197, 3, 5, 43, 3, 13, 23, 11, 3, 3, 67, 11, 3, 3, 3, 3]
private lemma witBlk_ok_10 : checkWitSpan 253 witBlk_10 = true := by rfl
private def witBlk_11 : List ℕ := [13, 11, 3, 11, 5, 13, 7, 3, 3, 3, 3, 61, 7, 5, 5, 3, 3, 3, 3, 5, 5, 5, 5, 13, 7]
private lemma witBlk_ok_11 : checkWitSpan 278 witBlk_11 = true := by rfl
private def witBlk_12 : List ℕ := [3, 3, 5, 7, 3, 13, 5, 3, 5, 5, 3, 3, 11, 3, 5, 3, 31, 7, 11, 5, 3, 3, 19, 3, 19]
private lemma witBlk_ok_12 : checkWitSpan 303 witBlk_12 = true := by rfl
private def witBlk_13 : List ℕ := [3, 11, 7, 3, 79, 3, 5, 23, 7, 3, 3, 5, 3, 3, 5, 13, 3, 3, 17, 3, 13, 109, 3, 3, 5]
private lemma witBlk_ok_13 : checkWitSpan 328 witBlk_13 = true := by rfl
private def witBlk_14 : List ℕ := [11, 3, 3, 37, 3, 5, 11, 13, 13, 79, 3, 3, 3, 3, 19, 3, 11, 3, 11, 17, 3, 7, 3, 5, 3]
private lemma witBlk_ok_14 : checkWitSpan 353 witBlk_14 = true := by rfl
private def witBlk_15 : List ℕ := [5, 61, 7, 13, 89, 5, 3, 3, 37, 5, 3, 71, 5, 3, 37, 13, 3, 5, 3, 19, 3, 5, 5, 3, 17]
private lemma witBlk_ok_15 : checkWitSpan 378 witBlk_15 = true := by rfl
private def witBlk_16 : List ℕ := [13, 37, 3, 3, 113, 3, 109, 3, 3, 197, 3, 5, 13, 13, 3, 5, 251, 3, 13, 7, 5, 17, 11, 3, 3]
private lemma witBlk_ok_16 : checkWitSpan 403 witBlk_16 = true := by rfl
private def witBlk_17 : List ℕ := [3, 5, 3, 3, 7, 3, 3, 3, 3, 83, 13, 61, 3, 3, 47, 3, 17, 13, 7, 43, 5, 5, 13, 13, 7]
private lemma witBlk_ok_17 : checkWitSpan 428 witBlk_17 = true := by rfl
private def witBlk_18 : List ℕ := [43, 3, 5, 3, 13, 3, 5, 29, 3, 5, 73, 37, 11, 29, 3, 5, 31, 3, 11, 29, 47, 47, 3, 3, 3]
private lemma witBlk_ok_18 : checkWitSpan 453 witBlk_18 = true := by rfl
private def witBlk_19 : List ℕ := [3, 5, 3, 19, 7, 3, 3, 3, 13, 3, 13, 109, 17, 3, 5, 61, 3, 3, 3, 3, 3, 19, 3, 5, 29]
private lemma witBlk_ok_19 : checkWitSpan 478 witBlk_19 = true := by rfl
private def witBlk_20 : List ℕ := [11, 3, 13, 7, 19, 3, 5, 5, 3, 7, 11, 17, 3, 5, 3, 3, 5, 3, 23, 5, 3, 3, 13, 17, 3]
private lemma witBlk_ok_20 : checkWitSpan 503 witBlk_20 = true := by rfl
private def witBlk_21 : List ℕ := [3, 229, 7, 11, 5, 3, 3, 19, 3, 3, 3, 5, 3, 3, 7, 3, 5, 71, 3, 13, 79, 11, 5, 5, 7]
private lemma witBlk_ok_21 : checkWitSpan 528 witBlk_21 = true := by rfl
private def witBlk_22 : List ℕ := [3, 7, 3, 3, 3, 5, 31, 7, 5, 251, 47, 5, 3, 3, 3, 23, 5, 3, 19, 7, 11, 3, 3, 5, 13]
private lemma witBlk_ok_22 : checkWitSpan 553 witBlk_22 = true := by rfl
private def witBlk_23 : List ℕ := [3, 11, 17, 3, 5, 3, 13, 3, 23, 3, 5, 31, 7, 5, 29, 3, 5, 3, 3, 3, 29, 47, 5, 3, 37]
private lemma witBlk_ok_23 : checkWitSpan 578 witBlk_23 = true := by rfl
private def witBlk_24 : List ℕ := [31, 3, 5, 7, 43, 3, 47, 5, 3, 7, 31, 7, 11, 3, 5, 5, 307, 7, 3, 5, 3, 3, 3, 3, 3]
private lemma witBlk_ok_24 : checkWitSpan 603 witBlk_24 = true := by rfl
private def witBlk_25 : List ℕ := [29, 11, 3, 19, 7, 5, 3, 11, 3, 19, 3, 11, 197, 5, 5, 43, 3, 3, 5, 23, 13, 19, 3, 3, 5]
private lemma witBlk_ok_25 : checkWitSpan 628 witBlk_25 = true := by rfl
private def witBlk_26 : List ℕ := [23, 13, 13, 7, 13, 3, 11, 3, 109, 151, 3, 5, 3, 3, 3, 3, 5, 29, 3, 5, 3, 13, 5, 3, 3]
private lemma witBlk_ok_26 : checkWitSpan 653 witBlk_26 = true := by rfl
private def witBlk_27 : List ℕ := [5, 19, 3, 11, 17, 5, 7, 3, 7, 5, 3, 11, 3, 19, 37, 5, 3, 3, 3, 3, 139, 11, 3, 251, 17]
private lemma witBlk_ok_27 : checkWitSpan 678 witBlk_27 = true := by rfl
private def witBlk_28 : List ℕ := [13, 3, 3, 5, 5, 5, 19, 3, 3, 5, 3, 3, 3, 7, 5, 3, 5, 7, 3, 37, 5, 23, 5, 7, 3]
private lemma witBlk_ok_28 : checkWitSpan 703 witBlk_28 = true := by rfl
private def witBlk_29 : List ℕ := [13, 5, 17, 11, 5, 31, 67, 3, 3, 83, 3, 31, 7, 3, 5, 11, 5, 19, 3, 3, 3, 11, 13, 3, 37]
private lemma witBlk_ok_29 : checkWitSpan 728 witBlk_29 = true := by rfl
private def witBlk_30 : List ℕ := [13, 5, 101, 3, 3, 3, 5, 17, 3, 7, 3, 7, 3, 3, 5, 29, 241, 3, 3, 197, 5, 7, 19, 7, 13]
private lemma witBlk_ok_30 : checkWitSpan 753 witBlk_30 = true := by rfl
private def witBlk_31 : List ℕ := [3, 137, 3, 3, 37, 3, 3, 5, 3, 19, 13, 5, 23, 3, 17, 3, 3, 3, 23, 3, 3, 31, 3, 5, 17]
private lemma witBlk_ok_31 : checkWitSpan 778 witBlk_31 = true := by rfl
private def witBlk_32 : List ℕ := [5, 3, 13, 3, 19, 3, 101, 5, 43, 7, 3, 3, 5, 3, 43, 79, 5, 3, 11, 67, 3, 13, 3, 3, 5]
private lemma witBlk_ok_32 : checkWitSpan 803 witBlk_32 = true := by rfl
private def witBlk_33 : List ℕ := [5, 19, 13, 5, 5, 11, 17, 3, 7, 19, 23, 11, 7, 3, 37, 13, 3, 11, 5, 3, 3, 5, 3, 3, 5]
private lemma witBlk_ok_33 : checkWitSpan 828 witBlk_33 = true := by rfl
private def witBlk_34 : List ℕ := [3, 103, 5, 17, 5, 5, 19, 3, 23, 17, 11, 3, 3, 13, 179, 5, 47, 3, 13, 151, 3, 3, 5, 7, 13]
private lemma witBlk_ok_34 : checkWitSpan 853 witBlk_34 = true := by rfl
private def witBlk_35 : List ℕ := [3, 19, 53, 11, 5, 3, 13, 5, 3, 3, 3, 19, 7, 3, 29, 3, 7, 3, 3, 3, 3, 5, 3, 19, 79]
private lemma witBlk_ok_35 : checkWitSpan 878 witBlk_35 = true := by rfl
private def witBlk_36 : List ℕ := [3, 3, 3, 13, 3, 103, 101, 3, 3, 47, 13, 3, 19, 23, 3, 3, 109, 13, 5, 29, 3, 13, 19, 3, 13]
private lemma witBlk_ok_36 : checkWitSpan 903 witBlk_36 = true := by rfl
private def witBlk_37 : List ℕ := [5, 5, 3, 3, 37, 3, 3, 3, 5, 43, 73, 19, 3, 5, 47, 31, 7, 3, 3, 5, 3, 229, 37, 3, 5]
private lemma witBlk_ok_37 : checkWitSpan 928 witBlk_37 = true := by rfl
private def witBlk_38 : List ℕ := [3, 3, 13, 7, 5, 5, 5, 3, 13, 7, 3, 23, 11, 3, 13, 3, 11, 3, 113, 7, 3, 37, 11, 3, 23]
private lemma witBlk_ok_38 : checkWitSpan 953 witBlk_38 = true := by rfl
private def witBlk_39 : List ℕ := [5, 31, 3, 5, 5, 47, 5, 3, 3, 5, 3, 5, 3, 3, 67, 13, 5, 5, 7, 13, 13, 5, 3, 3, 5]
private lemma witBlk_ok_39 : checkWitSpan 978 witBlk_39 = true := by rfl
private def witBlk_40 : List ℕ := [13, 3, 5, 29, 3, 3, 31, 7, 11, 5, 3, 3, 73, 37, 3, 239, 251, 5, 3, 37, 3, 5, 11, 13, 3]
private lemma witBlk_ok_40 : checkWitSpan 1003 witBlk_40 = true := by rfl
private def witBlk_41 : List ℕ := [3, 11, 3, 5, 29, 43, 7, 11, 5, 3, 5, 19, 3, 3, 5, 11, 7, 19, 3, 5, 23, 137, 7, 31, 37]
private lemma witBlk_ok_41 : checkWitSpan 1028 witBlk_41 = true := by rfl
private def witBlk_42 : List ℕ := [13, 47, 3, 3, 3, 181, 101, 23, 3, 5, 3, 3, 5, 17, 5, 3, 241, 3, 11, 17, 3, 3, 229, 67, 3]
private lemma witBlk_ok_42 : checkWitSpan 1053 witBlk_42 = true := by rfl
private def witBlk_43 : List ℕ := [23, 5, 5, 13, 7, 5, 3, 3, 3, 3, 13, 5, 5, 3, 7, 13, 13, 11, 5, 5, 23, 19, 3, 3, 29]
private lemma witBlk_ok_43 : checkWitSpan 1078 witBlk_43 = true := by rfl
private def witBlk_44 : List ℕ := [3, 5, 3, 7, 3, 3, 11, 3, 3, 37, 5, 5, 3, 3, 13, 13, 31, 3, 3, 7, 61, 3, 3, 17, 23]
private lemma witBlk_ok_44 : checkWitSpan 1103 witBlk_44 = true := by rfl
private def witBlk_45 : List ℕ := [5, 109, 3, 3, 5, 137, 5, 13, 3, 5, 3, 5, 17, 13, 7, 47, 17, 3, 13, 337, 13, 5, 3, 11, 17]
private lemma witBlk_ok_45 : checkWitSpan 1128 witBlk_45 = true := by rfl
private def witBlk_46 : List ℕ := [3, 3, 3, 3, 3, 13, 241, 67, 13, 17, 5, 3, 19, 7, 3, 5, 5, 5, 3, 139, 3, 5, 11, 3, 3]
private lemma witBlk_ok_46 : checkWitSpan 1153 witBlk_46 = true := by rfl
private def witBlk_47 : List ℕ := [3, 11, 3, 3, 7, 3, 7, 5, 3, 3, 5, 31, 7, 3, 89, 11, 3, 3, 79, 13, 3, 11, 17, 19, 139]
private lemma witBlk_ok_47 : checkWitSpan 1178 witBlk_47 = true := by rfl
private def witBlk_48 : List ℕ := [3, 23, 3, 3, 43, 3, 5, 29, 3, 37, 3, 37, 3, 5, 83, 5, 19, 3, 19, 17, 5, 3, 3, 3, 5]
private lemma witBlk_ok_48 : checkWitSpan 1203 witBlk_48 = true := by rfl
private def witBlk_49 : List ℕ := [113, 5, 7, 3, 7, 3, 3, 5, 13, 3, 73, 11, 3, 5, 7, 3, 7, 3, 5, 3, 13, 109, 13, 11, 17]
private lemma witBlk_ok_49 : checkWitSpan 1228 witBlk_49 = true := by rfl
private def witBlk_50 : List ℕ := [5, 3, 31, 3, 3, 23, 71, 3, 19, 181, 13, 17, 3, 3, 19, 3, 5, 17, 5, 5, 13, 3, 3, 5, 47]
private lemma witBlk_ok_50 : checkWitSpan 1253 witBlk_50 = true := by rfl
private def witBlk_51 : List ℕ := [3, 61, 79, 13, 227, 3, 3, 3, 7, 13, 3, 11, 5, 19, 7, 3, 3, 5, 17, 3, 151, 47, 29, 23, 17]
private lemma witBlk_ok_51 : checkWitSpan 1278 witBlk_51 = true := by rfl
private def witBlk_52 : List ℕ := [3, 3, 13, 3, 3, 3, 31, 3, 3, 17, 5, 5, 3, 3, 43, 23, 47, 5, 19, 151, 3, 5, 47, 7, 43]
private lemma witBlk_ok_52 : checkWitSpan 1303 witBlk_52 = true := by rfl
private def witBlk_53 : List ℕ := [79, 101, 3, 5, 5, 13, 3, 3, 3, 83, 3, 19, 3, 3, 5, 3, 5, 13, 7, 5, 53, 101, 3, 3, 7]
private lemma witBlk_ok_53 : checkWitSpan 1328 witBlk_53 = true := by rfl
private def witBlk_54 : List ℕ := [3, 17, 113, 5, 223, 3, 5, 3, 5, 7, 73, 3, 3, 5, 3, 13, 31, 349, 3, 47, 5, 5, 43, 3, 3]
private lemma witBlk_ok_54 : checkWitSpan 1353 witBlk_54 = true := by rfl
private def witBlk_55 : List ℕ := [3, 47, 3, 19, 37, 13, 53, 3, 3, 3, 13, 11, 5, 11, 5, 3, 13, 13, 29, 5, 53, 151, 13, 3, 17]
private lemma witBlk_ok_55 : checkWitSpan 1378 witBlk_55 = true := by rfl
private def witBlk_56 : List ℕ := [5, 3, 19, 3, 3, 5, 5, 3, 3, 7, 11, 3, 3, 5, 19, 3, 11, 3, 3, 5, 31, 3, 3, 5, 137]
private lemma witBlk_ok_56 : checkWitSpan 1403 witBlk_56 = true := by rfl
private def witBlk_57 : List ℕ := [3, 307, 3, 11, 5, 3, 7, 31, 67, 13, 23, 5, 7, 13, 7, 3, 5, 71, 3, 3, 103, 5, 3, 5, 7]
private lemma witBlk_ok_57 : checkWitSpan 1428 witBlk_57 = true := by rfl
private def witBlk_58 : List ℕ := [3, 7, 3, 23, 5, 3, 61, 13, 11, 5, 11, 3, 31, 3, 5, 29, 71, 3, 13, 7, 43, 3, 3, 7, 229]
private lemma witBlk_ok_58 : checkWitSpan 1453 witBlk_58 = true := by rfl
private def witBlk_59 : List ℕ := [13, 5, 23, 3, 37, 3, 3, 11, 3, 5, 3, 19, 7, 13, 5, 11, 3, 3, 13, 23, 3, 11, 5, 19, 7]
private lemma witBlk_ok_59 : checkWitSpan 1478 witBlk_59 = true := by rfl
private def witBlk_60 : List ℕ := [3, 23, 3, 3, 3, 3, 19, 5, 11, 5, 31, 7, 5, 3, 3, 5, 19, 7, 3, 17, 3, 7, 73, 67, 83]
private lemma witBlk_ok_60 : checkWitSpan 1503 witBlk_60 = true := by rfl
private def witBlk_61 : List ℕ := [3, 5, 5, 3, 7, 3, 5, 3, 17, 13, 13, 11, 5, 3, 157, 43, 13, 5, 3, 3, 3, 19, 3, 3, 5]
private lemma witBlk_ok_61 : checkWitSpan 1528 witBlk_61 = true := by rfl
private def witBlk_62 : List ℕ := [3, 13, 3, 7, 19, 3, 5, 3, 43, 37, 11, 3, 5, 5, 13, 3, 11, 23, 5, 7, 31, 3, 3, 5, 3]
private lemma witBlk_ok_62 : checkWitSpan 1553 witBlk_62 = true := by rfl
private def witBlk_63 : List ℕ := [3, 31, 7, 11, 17, 113, 3, 19, 67, 3, 23, 11, 5, 13, 67, 5, 53, 3, 3, 3, 3, 5, 3, 3, 5]
private lemma witBlk_ok_63 : checkWitSpan 1578 witBlk_63 = true := by rfl
private def witBlk_64 : List ℕ := [43, 67, 3, 3, 47, 5, 31, 13, 3, 5, 23, 5, 151, 7, 13, 5, 5, 13, 3, 7, 11, 3, 5, 3, 13]
private lemma witBlk_ok_64 : checkWitSpan 1603 witBlk_64 = true := by rfl
private def witBlk_65 : List ℕ := [13, 19, 3, 11, 7, 13, 7, 3, 5, 3, 29, 19, 3, 11, 5, 101, 3, 3, 3, 5, 3, 5, 7, 3, 139]
private lemma witBlk_ok_65 : checkWitSpan 1628 witBlk_65 = true := by rfl
private def witBlk_66 : List ℕ := [3, 5, 5, 3, 3, 3, 5, 17, 11, 7, 3, 67, 3, 5, 3, 3, 61, 3, 3, 29, 5, 3, 3, 7, 13]
private lemma witBlk_ok_66 : checkWitSpan 1653 witBlk_66 = true := by rfl
private def witBlk_67 : List ℕ := [5, 149, 3, 13, 37, 23, 3, 5, 5, 3, 13, 5, 17, 23, 37, 3, 3, 19, 3, 47, 13, 31, 3, 3, 17]
private lemma witBlk_ok_67 : checkWitSpan 1678 witBlk_67 = true := by rfl
private def witBlk_68 : List ℕ := [3, 7, 3, 7, 3, 5, 5, 7, 19, 139, 5, 17, 5, 3, 19, 3, 101, 5, 23, 5, 3, 3, 5, 5, 3]
private lemma witBlk_ok_68 : checkWitSpan 1703 witBlk_68 = true := by rfl
private def witBlk_69 : List ℕ := [29, 31, 3, 13, 17, 3, 5, 31, 13, 3, 5, 5, 5, 43, 37, 3, 3, 3, 3, 13, 103, 11, 197, 5, 7]
private lemma witBlk_ok_69 : checkWitSpan 1728 witBlk_69 = true := by rfl
private def witBlk_70 : List ℕ := [13, 3, 19, 5, 5, 3, 151, 3, 3, 47, 11, 5, 13, 3, 23, 3, 11, 3, 13, 37, 5, 23, 3, 13, 13]
private lemma witBlk_ok_70 : checkWitSpan 1753 witBlk_70 = true := by rfl
private def witBlk_71 : List ℕ := [3, 5, 17, 23, 7, 3, 3, 5, 5, 5, 73, 31, 13, 11, 47, 5, 3, 13, 3, 19, 3, 47, 3, 19, 7]
private lemma witBlk_ok_71 : checkWitSpan 1778 witBlk_71 = true := by rfl
private def witBlk_72 : List ℕ := [3, 23, 3, 3, 3, 181, 5, 5, 3, 5, 3, 3, 3, 17, 3, 13, 151, 7, 5, 5, 11, 3, 19, 3, 3]
private lemma witBlk_ok_72 : checkWitSpan 1803 witBlk_72 = true := by rfl
private def witBlk_73 : List ℕ := [3, 11, 7, 13, 7, 11, 3, 3, 3, 13, 13, 19, 3, 3, 5, 3, 3, 19, 23, 149, 5, 19, 13, 11, 449]
private lemma witBlk_ok_73 : checkWitSpan 1828 witBlk_73 = true := by rfl
private def witBlk_74 : List ℕ := [3, 17, 3, 67, 3, 3, 5, 13, 3, 7, 31, 3, 5, 17, 43, 79, 5, 5, 83, 7, 31, 37, 3, 17, 113]
private lemma witBlk_ok_74 : checkWitSpan 1853 witBlk_74 = true := by rfl
private def witBlk_75 : List ℕ := [13, 61, 3, 3, 29, 3, 3, 3, 3, 3, 5, 101, 3, 73, 37, 5, 47, 3, 5, 3, 3, 11, 17, 3, 7]
private lemma witBlk_ok_75 : checkWitSpan 1878 witBlk_75 = true := by rfl
private def witBlk_76 : List ℕ := [31, 3, 13, 3, 5, 5, 19, 73, 11, 17, 3, 3, 3, 7, 3, 29, 11, 23, 13, 157, 5, 5, 5, 5, 3]
private lemma witBlk_ok_76 : checkWitSpan 1903 witBlk_76 = true := by rfl
private def witBlk_77 : List ℕ := [3, 5, 5, 3, 7, 13, 3, 11, 3, 23, 3, 31, 13, 3, 17, 3, 5, 31, 73, 3, 3, 5, 3, 3, 37]
private lemma witBlk_ok_77 : checkWitSpan 1928 witBlk_77 = true := by rfl
private def witBlk_78 : List ℕ := [3, 3, 11, 3, 3, 13, 31, 3, 3, 17, 43, 103, 11, 3, 5, 3, 19, 7, 13, 5, 11, 37, 3, 3, 5]
private lemma witBlk_ok_78 : checkWitSpan 1953 witBlk_78 = true := by rfl
private def witBlk_79 : List ℕ := [89, 11, 3, 31, 7, 31, 23, 3, 5, 43, 79, 31, 5, 71, 17, 31, 3, 5, 3, 83, 23, 31, 7, 23, 5]
private lemma witBlk_ok_79 : checkWitSpan 1978 witBlk_79 = true := by rfl
private def witBlk_80 : List ℕ := [3, 3, 193, 67, 47, 5, 47, 3, 13, 7, 3, 5, 3, 3, 19, 3, 5, 5, 5, 7, 3, 37, 3, 53, 3]
private lemma witBlk_ok_80 : checkWitSpan 2003 witBlk_80 = true := by rfl
private def witBlk_81 : List ℕ := [5, 31, 3, 3, 5, 5, 3, 61, 7, 13, 3, 5, 17, 3, 7, 13, 3, 3, 7, 19, 3, 5, 17, 3, 5]
private lemma witBlk_ok_81 : checkWitSpan 2028 witBlk_81 = true := by rfl
private def witBlk_82 : List ℕ := [13, 13, 3, 23, 23, 3, 19, 7, 5, 17, 5, 7, 19, 3, 3, 3, 5, 7, 3, 7, 3, 3, 47, 13, 3]
private lemma witBlk_ok_82 : checkWitSpan 2053 witBlk_82 = true := by rfl
private def witBlk_83 : List ℕ := [73, 19, 5, 83, 17, 3, 13, 13, 3, 5, 3, 109, 3, 3, 5, 3, 7, 109, 3, 13, 113, 11, 3, 3, 7]
private lemma witBlk_ok_83 : checkWitSpan 2078 witBlk_83 = true := by rfl
private def witBlk_84 : List ℕ := [5, 3, 23, 3, 19, 3, 11, 3, 83, 5, 3, 7, 3, 29, 47, 3, 31, 3, 3, 17, 3, 7, 3, 79, 3]
private lemma witBlk_ok_84 : checkWitSpan 2103 witBlk_84 = true := by rfl
private def witBlk_85 : List ℕ := [5, 11, 3, 13, 7, 3, 17, 23, 7, 13, 13, 19, 257, 3, 5, 3, 73, 5, 5, 5, 5, 19, 3, 3, 17]
private lemma witBlk_ok_85 : checkWitSpan 2128 witBlk_85 = true := by rfl
private def witBlk_86 : List ℕ := [83, 7, 109, 7, 3, 3, 11, 5, 3, 157, 23, 3, 11, 7, 43, 13, 11, 29, 5, 5, 151, 3, 23, 23, 3]
private lemma witBlk_ok_86 : checkWitSpan 2153 witBlk_86 = true := by rfl
private def witBlk_87 : List ℕ := [5, 19, 7, 5, 5, 3, 3, 3, 103, 13, 3, 11, 3, 3, 139, 3, 3, 5, 5, 13, 13, 5, 3, 5, 7]
private lemma witBlk_ok_87 : checkWitSpan 2178 witBlk_87 = true := by rfl
private def witBlk_88 : List ℕ := [3, 7, 13, 17, 3, 13, 19, 13, 31, 5, 3, 5, 13, 7, 5, 3, 5, 3, 3, 67, 5, 5, 3, 7, 3]
private lemma witBlk_ok_88 : checkWitSpan 2203 witBlk_88 = true := by rfl
private def witBlk_89 : List ℕ := [181, 11, 3, 3, 5, 13, 3, 3, 17, 3, 23, 379, 3, 13, 17, 5, 47, 3, 3, 13, 5, 5, 7, 19, 67]
private lemma witBlk_ok_89 : checkWitSpan 2228 witBlk_89 = true := by rfl
private def witBlk_90 : List ℕ := [11, 3, 3, 5, 13, 151, 11, 3, 3, 17, 61, 3, 3, 5, 83, 3, 61, 7, 5, 47, 443, 5, 3, 3, 3]
private lemma witBlk_ok_90 : checkWitSpan 2253 witBlk_90 = true := by rfl
private def witBlk_91 : List ℕ := [3, 5, 5, 3, 7, 11, 47, 5, 3, 19, 3, 5, 3, 3, 29, 31, 7, 3, 23, 5, 5, 61, 3, 5, 17]
private lemma witBlk_ok_91 : checkWitSpan 2278 witBlk_91 = true := by rfl
private def witBlk_92 : List ℕ := [3, 3, 19, 3, 13, 29, 149, 5, 43, 7, 23, 173, 11, 3, 3, 13, 5, 3, 3, 7, 3, 3, 13, 3, 5]
private lemma witBlk_ok_92 : checkWitSpan 2303 witBlk_92 = true := by rfl
private def witBlk_93 : List ℕ := [3, 19, 37, 3, 89, 3, 3, 31, 13, 109, 3, 251, 3, 13, 67, 3, 5, 11, 7, 3, 3, 5, 23, 71, 17]
private lemma witBlk_ok_93 : checkWitSpan 2328 witBlk_93 = true := by rfl
private def witBlk_94 : List ℕ := [3, 7, 11, 5, 3, 5, 19, 3, 11, 17, 5, 7, 43, 7, 5, 3, 47, 3, 61, 7, 5, 3, 23, 3, 3]
private lemma witBlk_ok_94 : checkWitSpan 2353 witBlk_94 = true := by rfl
private def witBlk_95 : List ℕ := [79, 109, 17, 5, 5, 13, 3, 5, 23, 3, 5, 19, 7, 5, 5, 3, 5, 19, 3, 13, 3, 11, 37, 109, 37]
private lemma witBlk_ok_95 : checkWitSpan 2378 witBlk_95 = true := by rfl
private def witBlk_96 : List ℕ := [3, 3, 3, 13, 3, 73, 5, 3, 71, 7, 3, 37, 3, 3, 23, 3, 19, 127, 23, 5, 5, 5, 19, 7, 23]
private lemma witBlk_ok_96 : checkWitSpan 2403 witBlk_96 = true := by rfl
private def witBlk_97 : List ℕ := [3, 5, 5, 13, 37, 3, 53, 11, 3, 3, 79, 151, 17, 3, 7, 31, 3, 3, 197, 149, 5, 241, 3, 3, 89]
private lemma witBlk_ok_97 : checkWitSpan 2428 witBlk_97 = true := by rfl
private def witBlk_98 : List ℕ := [5, 5, 19, 7, 3, 5, 47, 29, 13, 67, 11, 17, 3, 5, 13, 13, 5, 23, 3, 17, 3, 7, 5, 5, 83]
private lemma witBlk_ok_98 : checkWitSpan 2453 witBlk_98 = true := by rfl
private def witBlk_99 : List ℕ := [3, 31, 7, 13, 5, 5, 3, 13, 3, 3, 23, 47, 13, 13, 7, 3, 3, 5, 3, 3, 73, 11, 3, 5, 17]
private lemma witBlk_ok_99 : checkWitSpan 2478 witBlk_99 = true := by rfl
private def witBlk_100 : List ℕ := [3, 37, 13, 3, 113, 3, 307, 3, 5, 17, 3, 3, 13, 3, 3, 5, 167, 3, 3, 127, 5, 5, 3, 3, 193]
private lemma witBlk_ok_100 : checkWitSpan 2503 witBlk_100 = true := by rfl
private def witBlk_101 : List ℕ := [3, 11, 3, 3, 5, 43, 7, 3, 3, 47, 5, 19, 37, 3, 227, 5, 7, 13, 37, 3, 3, 5, 3, 13, 7]
private lemma witBlk_ok_101 : checkWitSpan 2528 witBlk_101 = true := by rfl
private def witBlk_102 : List ℕ := [5, 23, 23, 7, 3, 3, 19, 5, 3, 5, 3, 3, 5, 5, 3, 3, 19, 7, 5, 29, 3, 13, 3, 3, 113]
private lemma witBlk_ok_102 : checkWitSpan 2553 witBlk_102 = true := by rfl
private def witBlk_103 : List ℕ := [5, 5, 5, 3, 67, 11, 5, 3, 3, 3, 139, 11, 17, 5, 5, 43, 13, 5, 5, 3, 3, 31, 7, 5, 5]
private lemma witBlk_ok_103 : checkWitSpan 2578 witBlk_103 = true := by rfl
private def witBlk_104 : List ℕ := [11, 13, 13, 3, 5, 3, 5, 3, 13, 37, 5, 3, 101, 7, 13, 3, 5, 5, 5, 5, 3, 7, 3, 3, 3]
private lemma witBlk_ok_104 : checkWitSpan 2603 witBlk_104 = true := by rfl
private def witBlk_105 : List ℕ := [3, 61, 79, 31, 5, 5, 3, 13, 3, 5, 53, 11, 3, 19, 7, 3, 5, 3, 3, 19, 181, 11, 3, 3, 5]
private lemma witBlk_ok_105 : checkWitSpan 2628 witBlk_105 = true := by rfl
private def witBlk_106 : List ℕ := [13, 13, 3, 29, 83, 29, 151, 37, 11, 5, 5, 13, 3, 7, 19, 5, 47, 3, 3, 727, 3, 197, 11, 7, 109]
private lemma witBlk_ok_106 : checkWitSpan 2653 witBlk_106 = true := by rfl
private def witBlk_107 : List ℕ := [73, 31, 3, 503, 7, 13, 7, 3, 29, 3, 29, 31, 3, 11, 17, 5, 3, 19, 3, 3, 3, 47, 5, 3, 7]
private lemma witBlk_ok_107 : checkWitSpan 2678 witBlk_107 = true := by rfl
private def witBlk_108 : List ℕ := [5, 3, 5, 3, 19, 3, 47, 53, 5, 17, 13, 13, 11, 3, 83, 73, 19, 67, 3, 17, 3, 3, 13, 7, 3]
private lemma witBlk_ok_108 : checkWitSpan 2703 witBlk_108 = true := by rfl
private def witBlk_109 : List ℕ := [23, 71, 5, 3, 79, 13, 5, 23, 5, 3, 13, 5, 3, 3, 5, 73, 3, 3, 3, 23, 3, 151, 7, 11, 5]
private lemma witBlk_ok_109 : checkWitSpan 2728 witBlk_109 = true := by rfl
private def witBlk_110 : List ℕ := [5, 13, 3, 67, 3, 3, 11, 5, 19, 7, 3, 3, 3, 3, 13, 13, 19, 23, 3, 5, 3, 7, 5, 5, 3]
private lemma witBlk_ok_110 : checkWitSpan 2753 witBlk_110 = true := by rfl
private def witBlk_111 : List ℕ := [89, 109, 37, 5, 17, 5, 13, 3, 7, 5, 3, 11, 3, 43, 7, 3, 17, 23, 3, 3, 13, 31, 5, 11, 5]
private lemma witBlk_ok_111 : checkWitSpan 2778 witBlk_111 = true := by rfl
private def witBlk_112 : List ℕ := [151, 13, 11, 5, 3, 3, 151, 3, 3, 29, 11, 7, 3, 3, 5, 269, 47, 7, 3, 7, 3, 23, 71, 23, 13]
private lemma witBlk_ok_112 : checkWitSpan 2803 witBlk_112 = true := by rfl
private def witBlk_113 : List ℕ := [181, 5, 5, 5, 5, 73, 3, 5, 173, 47, 3, 19, 13, 3, 17, 3, 37, 61, 3, 3, 3, 5, 5, 13, 7]
private lemma witBlk_ok_113 : checkWitSpan 2828 witBlk_113 = true := by rfl
private def witBlk_114 : List ℕ := [13, 113, 3, 7, 13, 3, 5, 17, 3, 29, 13, 7, 5, 3, 3, 23, 31, 3, 13, 17, 11, 5, 3, 3, 3]
private lemma witBlk_ok_114 : checkWitSpan 2853 witBlk_114 = true := by rfl
private def witBlk_115 : List ℕ := [5, 11, 23, 3, 7, 3, 5, 5, 7, 13, 3, 47, 3, 11, 67, 3, 3, 13, 5, 3, 3, 19, 3, 5, 17]
private lemma witBlk_ok_115 : checkWitSpan 2878 witBlk_115 = true := by rfl
private def witBlk_116 : List ℕ := [3, 5, 3, 7, 3, 23, 5, 5, 3, 67, 3, 3, 11, 3, 43, 3, 5, 17, 3, 29, 13, 13, 11, 5, 3]
private lemma witBlk_ok_116 : checkWitSpan 2903 witBlk_116 = true := by rfl
private def witBlk_117 : List ℕ := [3, 109, 7, 5, 17, 11, 5, 3, 3, 5, 29, 11, 3, 3, 7, 5, 3, 5, 3, 3, 79, 137, 3, 5, 5]
private lemma witBlk_ok_117 : checkWitSpan 2928 witBlk_117 = true := by rfl
private def witBlk_118 : List ℕ := [31, 3, 3, 3, 5, 13, 61, 7, 11, 269, 3, 7, 3, 13, 13, 53, 5, 7, 109, 157, 43, 5, 3, 5, 3]
private lemma witBlk_ok_118 : checkWitSpan 2953 witBlk_118 = true := by rfl
private def witBlk_119 : List ℕ := [3, 19, 23, 3, 7, 151, 3, 5, 5, 23, 3, 31, 3, 3, 29, 71, 5, 13, 67, 5, 89, 11, 3]
private lemma witBlk_ok_119 : checkWitSpan 2978 witBlk_119 = true := by rfl

end OEIS_A238643_H1

theorem OMA.solution : OMA.R_oeis_a238643_R1.H1 := by
  intro n hn3 hn3000
  by_cases hb0 : n ≤ 27
  · exact OEIS_A238643_H1.checkWitSpan_sound 3 _ OEIS_A238643_H1.witBlk_ok_0 n (by omega) (by change n < 3 + 25; omega)
  by_cases hb1 : n ≤ 52
  · exact OEIS_A238643_H1.checkWitSpan_sound 28 _ OEIS_A238643_H1.witBlk_ok_1 n (by omega) (by change n < 28 + 25; omega)
  by_cases hb2 : n ≤ 77
  · exact OEIS_A238643_H1.checkWitSpan_sound 53 _ OEIS_A238643_H1.witBlk_ok_2 n (by omega) (by change n < 53 + 25; omega)
  by_cases hb3 : n ≤ 102
  · exact OEIS_A238643_H1.checkWitSpan_sound 78 _ OEIS_A238643_H1.witBlk_ok_3 n (by omega) (by change n < 78 + 25; omega)
  by_cases hb4 : n ≤ 127
  · exact OEIS_A238643_H1.checkWitSpan_sound 103 _ OEIS_A238643_H1.witBlk_ok_4 n (by omega) (by change n < 103 + 25; omega)
  by_cases hb5 : n ≤ 152
  · exact OEIS_A238643_H1.checkWitSpan_sound 128 _ OEIS_A238643_H1.witBlk_ok_5 n (by omega) (by change n < 128 + 25; omega)
  by_cases hb6 : n ≤ 177
  · exact OEIS_A238643_H1.checkWitSpan_sound 153 _ OEIS_A238643_H1.witBlk_ok_6 n (by omega) (by change n < 153 + 25; omega)
  by_cases hb7 : n ≤ 202
  · exact OEIS_A238643_H1.checkWitSpan_sound 178 _ OEIS_A238643_H1.witBlk_ok_7 n (by omega) (by change n < 178 + 25; omega)
  by_cases hb8 : n ≤ 227
  · exact OEIS_A238643_H1.checkWitSpan_sound 203 _ OEIS_A238643_H1.witBlk_ok_8 n (by omega) (by change n < 203 + 25; omega)
  by_cases hb9 : n ≤ 252
  · exact OEIS_A238643_H1.checkWitSpan_sound 228 _ OEIS_A238643_H1.witBlk_ok_9 n (by omega) (by change n < 228 + 25; omega)
  by_cases hb10 : n ≤ 277
  · exact OEIS_A238643_H1.checkWitSpan_sound 253 _ OEIS_A238643_H1.witBlk_ok_10 n (by omega) (by change n < 253 + 25; omega)
  by_cases hb11 : n ≤ 302
  · exact OEIS_A238643_H1.checkWitSpan_sound 278 _ OEIS_A238643_H1.witBlk_ok_11 n (by omega) (by change n < 278 + 25; omega)
  by_cases hb12 : n ≤ 327
  · exact OEIS_A238643_H1.checkWitSpan_sound 303 _ OEIS_A238643_H1.witBlk_ok_12 n (by omega) (by change n < 303 + 25; omega)
  by_cases hb13 : n ≤ 352
  · exact OEIS_A238643_H1.checkWitSpan_sound 328 _ OEIS_A238643_H1.witBlk_ok_13 n (by omega) (by change n < 328 + 25; omega)
  by_cases hb14 : n ≤ 377
  · exact OEIS_A238643_H1.checkWitSpan_sound 353 _ OEIS_A238643_H1.witBlk_ok_14 n (by omega) (by change n < 353 + 25; omega)
  by_cases hb15 : n ≤ 402
  · exact OEIS_A238643_H1.checkWitSpan_sound 378 _ OEIS_A238643_H1.witBlk_ok_15 n (by omega) (by change n < 378 + 25; omega)
  by_cases hb16 : n ≤ 427
  · exact OEIS_A238643_H1.checkWitSpan_sound 403 _ OEIS_A238643_H1.witBlk_ok_16 n (by omega) (by change n < 403 + 25; omega)
  by_cases hb17 : n ≤ 452
  · exact OEIS_A238643_H1.checkWitSpan_sound 428 _ OEIS_A238643_H1.witBlk_ok_17 n (by omega) (by change n < 428 + 25; omega)
  by_cases hb18 : n ≤ 477
  · exact OEIS_A238643_H1.checkWitSpan_sound 453 _ OEIS_A238643_H1.witBlk_ok_18 n (by omega) (by change n < 453 + 25; omega)
  by_cases hb19 : n ≤ 502
  · exact OEIS_A238643_H1.checkWitSpan_sound 478 _ OEIS_A238643_H1.witBlk_ok_19 n (by omega) (by change n < 478 + 25; omega)
  by_cases hb20 : n ≤ 527
  · exact OEIS_A238643_H1.checkWitSpan_sound 503 _ OEIS_A238643_H1.witBlk_ok_20 n (by omega) (by change n < 503 + 25; omega)
  by_cases hb21 : n ≤ 552
  · exact OEIS_A238643_H1.checkWitSpan_sound 528 _ OEIS_A238643_H1.witBlk_ok_21 n (by omega) (by change n < 528 + 25; omega)
  by_cases hb22 : n ≤ 577
  · exact OEIS_A238643_H1.checkWitSpan_sound 553 _ OEIS_A238643_H1.witBlk_ok_22 n (by omega) (by change n < 553 + 25; omega)
  by_cases hb23 : n ≤ 602
  · exact OEIS_A238643_H1.checkWitSpan_sound 578 _ OEIS_A238643_H1.witBlk_ok_23 n (by omega) (by change n < 578 + 25; omega)
  by_cases hb24 : n ≤ 627
  · exact OEIS_A238643_H1.checkWitSpan_sound 603 _ OEIS_A238643_H1.witBlk_ok_24 n (by omega) (by change n < 603 + 25; omega)
  by_cases hb25 : n ≤ 652
  · exact OEIS_A238643_H1.checkWitSpan_sound 628 _ OEIS_A238643_H1.witBlk_ok_25 n (by omega) (by change n < 628 + 25; omega)
  by_cases hb26 : n ≤ 677
  · exact OEIS_A238643_H1.checkWitSpan_sound 653 _ OEIS_A238643_H1.witBlk_ok_26 n (by omega) (by change n < 653 + 25; omega)
  by_cases hb27 : n ≤ 702
  · exact OEIS_A238643_H1.checkWitSpan_sound 678 _ OEIS_A238643_H1.witBlk_ok_27 n (by omega) (by change n < 678 + 25; omega)
  by_cases hb28 : n ≤ 727
  · exact OEIS_A238643_H1.checkWitSpan_sound 703 _ OEIS_A238643_H1.witBlk_ok_28 n (by omega) (by change n < 703 + 25; omega)
  by_cases hb29 : n ≤ 752
  · exact OEIS_A238643_H1.checkWitSpan_sound 728 _ OEIS_A238643_H1.witBlk_ok_29 n (by omega) (by change n < 728 + 25; omega)
  by_cases hb30 : n ≤ 777
  · exact OEIS_A238643_H1.checkWitSpan_sound 753 _ OEIS_A238643_H1.witBlk_ok_30 n (by omega) (by change n < 753 + 25; omega)
  by_cases hb31 : n ≤ 802
  · exact OEIS_A238643_H1.checkWitSpan_sound 778 _ OEIS_A238643_H1.witBlk_ok_31 n (by omega) (by change n < 778 + 25; omega)
  by_cases hb32 : n ≤ 827
  · exact OEIS_A238643_H1.checkWitSpan_sound 803 _ OEIS_A238643_H1.witBlk_ok_32 n (by omega) (by change n < 803 + 25; omega)
  by_cases hb33 : n ≤ 852
  · exact OEIS_A238643_H1.checkWitSpan_sound 828 _ OEIS_A238643_H1.witBlk_ok_33 n (by omega) (by change n < 828 + 25; omega)
  by_cases hb34 : n ≤ 877
  · exact OEIS_A238643_H1.checkWitSpan_sound 853 _ OEIS_A238643_H1.witBlk_ok_34 n (by omega) (by change n < 853 + 25; omega)
  by_cases hb35 : n ≤ 902
  · exact OEIS_A238643_H1.checkWitSpan_sound 878 _ OEIS_A238643_H1.witBlk_ok_35 n (by omega) (by change n < 878 + 25; omega)
  by_cases hb36 : n ≤ 927
  · exact OEIS_A238643_H1.checkWitSpan_sound 903 _ OEIS_A238643_H1.witBlk_ok_36 n (by omega) (by change n < 903 + 25; omega)
  by_cases hb37 : n ≤ 952
  · exact OEIS_A238643_H1.checkWitSpan_sound 928 _ OEIS_A238643_H1.witBlk_ok_37 n (by omega) (by change n < 928 + 25; omega)
  by_cases hb38 : n ≤ 977
  · exact OEIS_A238643_H1.checkWitSpan_sound 953 _ OEIS_A238643_H1.witBlk_ok_38 n (by omega) (by change n < 953 + 25; omega)
  by_cases hb39 : n ≤ 1002
  · exact OEIS_A238643_H1.checkWitSpan_sound 978 _ OEIS_A238643_H1.witBlk_ok_39 n (by omega) (by change n < 978 + 25; omega)
  by_cases hb40 : n ≤ 1027
  · exact OEIS_A238643_H1.checkWitSpan_sound 1003 _ OEIS_A238643_H1.witBlk_ok_40 n (by omega) (by change n < 1003 + 25; omega)
  by_cases hb41 : n ≤ 1052
  · exact OEIS_A238643_H1.checkWitSpan_sound 1028 _ OEIS_A238643_H1.witBlk_ok_41 n (by omega) (by change n < 1028 + 25; omega)
  by_cases hb42 : n ≤ 1077
  · exact OEIS_A238643_H1.checkWitSpan_sound 1053 _ OEIS_A238643_H1.witBlk_ok_42 n (by omega) (by change n < 1053 + 25; omega)
  by_cases hb43 : n ≤ 1102
  · exact OEIS_A238643_H1.checkWitSpan_sound 1078 _ OEIS_A238643_H1.witBlk_ok_43 n (by omega) (by change n < 1078 + 25; omega)
  by_cases hb44 : n ≤ 1127
  · exact OEIS_A238643_H1.checkWitSpan_sound 1103 _ OEIS_A238643_H1.witBlk_ok_44 n (by omega) (by change n < 1103 + 25; omega)
  by_cases hb45 : n ≤ 1152
  · exact OEIS_A238643_H1.checkWitSpan_sound 1128 _ OEIS_A238643_H1.witBlk_ok_45 n (by omega) (by change n < 1128 + 25; omega)
  by_cases hb46 : n ≤ 1177
  · exact OEIS_A238643_H1.checkWitSpan_sound 1153 _ OEIS_A238643_H1.witBlk_ok_46 n (by omega) (by change n < 1153 + 25; omega)
  by_cases hb47 : n ≤ 1202
  · exact OEIS_A238643_H1.checkWitSpan_sound 1178 _ OEIS_A238643_H1.witBlk_ok_47 n (by omega) (by change n < 1178 + 25; omega)
  by_cases hb48 : n ≤ 1227
  · exact OEIS_A238643_H1.checkWitSpan_sound 1203 _ OEIS_A238643_H1.witBlk_ok_48 n (by omega) (by change n < 1203 + 25; omega)
  by_cases hb49 : n ≤ 1252
  · exact OEIS_A238643_H1.checkWitSpan_sound 1228 _ OEIS_A238643_H1.witBlk_ok_49 n (by omega) (by change n < 1228 + 25; omega)
  by_cases hb50 : n ≤ 1277
  · exact OEIS_A238643_H1.checkWitSpan_sound 1253 _ OEIS_A238643_H1.witBlk_ok_50 n (by omega) (by change n < 1253 + 25; omega)
  by_cases hb51 : n ≤ 1302
  · exact OEIS_A238643_H1.checkWitSpan_sound 1278 _ OEIS_A238643_H1.witBlk_ok_51 n (by omega) (by change n < 1278 + 25; omega)
  by_cases hb52 : n ≤ 1327
  · exact OEIS_A238643_H1.checkWitSpan_sound 1303 _ OEIS_A238643_H1.witBlk_ok_52 n (by omega) (by change n < 1303 + 25; omega)
  by_cases hb53 : n ≤ 1352
  · exact OEIS_A238643_H1.checkWitSpan_sound 1328 _ OEIS_A238643_H1.witBlk_ok_53 n (by omega) (by change n < 1328 + 25; omega)
  by_cases hb54 : n ≤ 1377
  · exact OEIS_A238643_H1.checkWitSpan_sound 1353 _ OEIS_A238643_H1.witBlk_ok_54 n (by omega) (by change n < 1353 + 25; omega)
  by_cases hb55 : n ≤ 1402
  · exact OEIS_A238643_H1.checkWitSpan_sound 1378 _ OEIS_A238643_H1.witBlk_ok_55 n (by omega) (by change n < 1378 + 25; omega)
  by_cases hb56 : n ≤ 1427
  · exact OEIS_A238643_H1.checkWitSpan_sound 1403 _ OEIS_A238643_H1.witBlk_ok_56 n (by omega) (by change n < 1403 + 25; omega)
  by_cases hb57 : n ≤ 1452
  · exact OEIS_A238643_H1.checkWitSpan_sound 1428 _ OEIS_A238643_H1.witBlk_ok_57 n (by omega) (by change n < 1428 + 25; omega)
  by_cases hb58 : n ≤ 1477
  · exact OEIS_A238643_H1.checkWitSpan_sound 1453 _ OEIS_A238643_H1.witBlk_ok_58 n (by omega) (by change n < 1453 + 25; omega)
  by_cases hb59 : n ≤ 1502
  · exact OEIS_A238643_H1.checkWitSpan_sound 1478 _ OEIS_A238643_H1.witBlk_ok_59 n (by omega) (by change n < 1478 + 25; omega)
  by_cases hb60 : n ≤ 1527
  · exact OEIS_A238643_H1.checkWitSpan_sound 1503 _ OEIS_A238643_H1.witBlk_ok_60 n (by omega) (by change n < 1503 + 25; omega)
  by_cases hb61 : n ≤ 1552
  · exact OEIS_A238643_H1.checkWitSpan_sound 1528 _ OEIS_A238643_H1.witBlk_ok_61 n (by omega) (by change n < 1528 + 25; omega)
  by_cases hb62 : n ≤ 1577
  · exact OEIS_A238643_H1.checkWitSpan_sound 1553 _ OEIS_A238643_H1.witBlk_ok_62 n (by omega) (by change n < 1553 + 25; omega)
  by_cases hb63 : n ≤ 1602
  · exact OEIS_A238643_H1.checkWitSpan_sound 1578 _ OEIS_A238643_H1.witBlk_ok_63 n (by omega) (by change n < 1578 + 25; omega)
  by_cases hb64 : n ≤ 1627
  · exact OEIS_A238643_H1.checkWitSpan_sound 1603 _ OEIS_A238643_H1.witBlk_ok_64 n (by omega) (by change n < 1603 + 25; omega)
  by_cases hb65 : n ≤ 1652
  · exact OEIS_A238643_H1.checkWitSpan_sound 1628 _ OEIS_A238643_H1.witBlk_ok_65 n (by omega) (by change n < 1628 + 25; omega)
  by_cases hb66 : n ≤ 1677
  · exact OEIS_A238643_H1.checkWitSpan_sound 1653 _ OEIS_A238643_H1.witBlk_ok_66 n (by omega) (by change n < 1653 + 25; omega)
  by_cases hb67 : n ≤ 1702
  · exact OEIS_A238643_H1.checkWitSpan_sound 1678 _ OEIS_A238643_H1.witBlk_ok_67 n (by omega) (by change n < 1678 + 25; omega)
  by_cases hb68 : n ≤ 1727
  · exact OEIS_A238643_H1.checkWitSpan_sound 1703 _ OEIS_A238643_H1.witBlk_ok_68 n (by omega) (by change n < 1703 + 25; omega)
  by_cases hb69 : n ≤ 1752
  · exact OEIS_A238643_H1.checkWitSpan_sound 1728 _ OEIS_A238643_H1.witBlk_ok_69 n (by omega) (by change n < 1728 + 25; omega)
  by_cases hb70 : n ≤ 1777
  · exact OEIS_A238643_H1.checkWitSpan_sound 1753 _ OEIS_A238643_H1.witBlk_ok_70 n (by omega) (by change n < 1753 + 25; omega)
  by_cases hb71 : n ≤ 1802
  · exact OEIS_A238643_H1.checkWitSpan_sound 1778 _ OEIS_A238643_H1.witBlk_ok_71 n (by omega) (by change n < 1778 + 25; omega)
  by_cases hb72 : n ≤ 1827
  · exact OEIS_A238643_H1.checkWitSpan_sound 1803 _ OEIS_A238643_H1.witBlk_ok_72 n (by omega) (by change n < 1803 + 25; omega)
  by_cases hb73 : n ≤ 1852
  · exact OEIS_A238643_H1.checkWitSpan_sound 1828 _ OEIS_A238643_H1.witBlk_ok_73 n (by omega) (by change n < 1828 + 25; omega)
  by_cases hb74 : n ≤ 1877
  · exact OEIS_A238643_H1.checkWitSpan_sound 1853 _ OEIS_A238643_H1.witBlk_ok_74 n (by omega) (by change n < 1853 + 25; omega)
  by_cases hb75 : n ≤ 1902
  · exact OEIS_A238643_H1.checkWitSpan_sound 1878 _ OEIS_A238643_H1.witBlk_ok_75 n (by omega) (by change n < 1878 + 25; omega)
  by_cases hb76 : n ≤ 1927
  · exact OEIS_A238643_H1.checkWitSpan_sound 1903 _ OEIS_A238643_H1.witBlk_ok_76 n (by omega) (by change n < 1903 + 25; omega)
  by_cases hb77 : n ≤ 1952
  · exact OEIS_A238643_H1.checkWitSpan_sound 1928 _ OEIS_A238643_H1.witBlk_ok_77 n (by omega) (by change n < 1928 + 25; omega)
  by_cases hb78 : n ≤ 1977
  · exact OEIS_A238643_H1.checkWitSpan_sound 1953 _ OEIS_A238643_H1.witBlk_ok_78 n (by omega) (by change n < 1953 + 25; omega)
  by_cases hb79 : n ≤ 2002
  · exact OEIS_A238643_H1.checkWitSpan_sound 1978 _ OEIS_A238643_H1.witBlk_ok_79 n (by omega) (by change n < 1978 + 25; omega)
  by_cases hb80 : n ≤ 2027
  · exact OEIS_A238643_H1.checkWitSpan_sound 2003 _ OEIS_A238643_H1.witBlk_ok_80 n (by omega) (by change n < 2003 + 25; omega)
  by_cases hb81 : n ≤ 2052
  · exact OEIS_A238643_H1.checkWitSpan_sound 2028 _ OEIS_A238643_H1.witBlk_ok_81 n (by omega) (by change n < 2028 + 25; omega)
  by_cases hb82 : n ≤ 2077
  · exact OEIS_A238643_H1.checkWitSpan_sound 2053 _ OEIS_A238643_H1.witBlk_ok_82 n (by omega) (by change n < 2053 + 25; omega)
  by_cases hb83 : n ≤ 2102
  · exact OEIS_A238643_H1.checkWitSpan_sound 2078 _ OEIS_A238643_H1.witBlk_ok_83 n (by omega) (by change n < 2078 + 25; omega)
  by_cases hb84 : n ≤ 2127
  · exact OEIS_A238643_H1.checkWitSpan_sound 2103 _ OEIS_A238643_H1.witBlk_ok_84 n (by omega) (by change n < 2103 + 25; omega)
  by_cases hb85 : n ≤ 2152
  · exact OEIS_A238643_H1.checkWitSpan_sound 2128 _ OEIS_A238643_H1.witBlk_ok_85 n (by omega) (by change n < 2128 + 25; omega)
  by_cases hb86 : n ≤ 2177
  · exact OEIS_A238643_H1.checkWitSpan_sound 2153 _ OEIS_A238643_H1.witBlk_ok_86 n (by omega) (by change n < 2153 + 25; omega)
  by_cases hb87 : n ≤ 2202
  · exact OEIS_A238643_H1.checkWitSpan_sound 2178 _ OEIS_A238643_H1.witBlk_ok_87 n (by omega) (by change n < 2178 + 25; omega)
  by_cases hb88 : n ≤ 2227
  · exact OEIS_A238643_H1.checkWitSpan_sound 2203 _ OEIS_A238643_H1.witBlk_ok_88 n (by omega) (by change n < 2203 + 25; omega)
  by_cases hb89 : n ≤ 2252
  · exact OEIS_A238643_H1.checkWitSpan_sound 2228 _ OEIS_A238643_H1.witBlk_ok_89 n (by omega) (by change n < 2228 + 25; omega)
  by_cases hb90 : n ≤ 2277
  · exact OEIS_A238643_H1.checkWitSpan_sound 2253 _ OEIS_A238643_H1.witBlk_ok_90 n (by omega) (by change n < 2253 + 25; omega)
  by_cases hb91 : n ≤ 2302
  · exact OEIS_A238643_H1.checkWitSpan_sound 2278 _ OEIS_A238643_H1.witBlk_ok_91 n (by omega) (by change n < 2278 + 25; omega)
  by_cases hb92 : n ≤ 2327
  · exact OEIS_A238643_H1.checkWitSpan_sound 2303 _ OEIS_A238643_H1.witBlk_ok_92 n (by omega) (by change n < 2303 + 25; omega)
  by_cases hb93 : n ≤ 2352
  · exact OEIS_A238643_H1.checkWitSpan_sound 2328 _ OEIS_A238643_H1.witBlk_ok_93 n (by omega) (by change n < 2328 + 25; omega)
  by_cases hb94 : n ≤ 2377
  · exact OEIS_A238643_H1.checkWitSpan_sound 2353 _ OEIS_A238643_H1.witBlk_ok_94 n (by omega) (by change n < 2353 + 25; omega)
  by_cases hb95 : n ≤ 2402
  · exact OEIS_A238643_H1.checkWitSpan_sound 2378 _ OEIS_A238643_H1.witBlk_ok_95 n (by omega) (by change n < 2378 + 25; omega)
  by_cases hb96 : n ≤ 2427
  · exact OEIS_A238643_H1.checkWitSpan_sound 2403 _ OEIS_A238643_H1.witBlk_ok_96 n (by omega) (by change n < 2403 + 25; omega)
  by_cases hb97 : n ≤ 2452
  · exact OEIS_A238643_H1.checkWitSpan_sound 2428 _ OEIS_A238643_H1.witBlk_ok_97 n (by omega) (by change n < 2428 + 25; omega)
  by_cases hb98 : n ≤ 2477
  · exact OEIS_A238643_H1.checkWitSpan_sound 2453 _ OEIS_A238643_H1.witBlk_ok_98 n (by omega) (by change n < 2453 + 25; omega)
  by_cases hb99 : n ≤ 2502
  · exact OEIS_A238643_H1.checkWitSpan_sound 2478 _ OEIS_A238643_H1.witBlk_ok_99 n (by omega) (by change n < 2478 + 25; omega)
  by_cases hb100 : n ≤ 2527
  · exact OEIS_A238643_H1.checkWitSpan_sound 2503 _ OEIS_A238643_H1.witBlk_ok_100 n (by omega) (by change n < 2503 + 25; omega)
  by_cases hb101 : n ≤ 2552
  · exact OEIS_A238643_H1.checkWitSpan_sound 2528 _ OEIS_A238643_H1.witBlk_ok_101 n (by omega) (by change n < 2528 + 25; omega)
  by_cases hb102 : n ≤ 2577
  · exact OEIS_A238643_H1.checkWitSpan_sound 2553 _ OEIS_A238643_H1.witBlk_ok_102 n (by omega) (by change n < 2553 + 25; omega)
  by_cases hb103 : n ≤ 2602
  · exact OEIS_A238643_H1.checkWitSpan_sound 2578 _ OEIS_A238643_H1.witBlk_ok_103 n (by omega) (by change n < 2578 + 25; omega)
  by_cases hb104 : n ≤ 2627
  · exact OEIS_A238643_H1.checkWitSpan_sound 2603 _ OEIS_A238643_H1.witBlk_ok_104 n (by omega) (by change n < 2603 + 25; omega)
  by_cases hb105 : n ≤ 2652
  · exact OEIS_A238643_H1.checkWitSpan_sound 2628 _ OEIS_A238643_H1.witBlk_ok_105 n (by omega) (by change n < 2628 + 25; omega)
  by_cases hb106 : n ≤ 2677
  · exact OEIS_A238643_H1.checkWitSpan_sound 2653 _ OEIS_A238643_H1.witBlk_ok_106 n (by omega) (by change n < 2653 + 25; omega)
  by_cases hb107 : n ≤ 2702
  · exact OEIS_A238643_H1.checkWitSpan_sound 2678 _ OEIS_A238643_H1.witBlk_ok_107 n (by omega) (by change n < 2678 + 25; omega)
  by_cases hb108 : n ≤ 2727
  · exact OEIS_A238643_H1.checkWitSpan_sound 2703 _ OEIS_A238643_H1.witBlk_ok_108 n (by omega) (by change n < 2703 + 25; omega)
  by_cases hb109 : n ≤ 2752
  · exact OEIS_A238643_H1.checkWitSpan_sound 2728 _ OEIS_A238643_H1.witBlk_ok_109 n (by omega) (by change n < 2728 + 25; omega)
  by_cases hb110 : n ≤ 2777
  · exact OEIS_A238643_H1.checkWitSpan_sound 2753 _ OEIS_A238643_H1.witBlk_ok_110 n (by omega) (by change n < 2753 + 25; omega)
  by_cases hb111 : n ≤ 2802
  · exact OEIS_A238643_H1.checkWitSpan_sound 2778 _ OEIS_A238643_H1.witBlk_ok_111 n (by omega) (by change n < 2778 + 25; omega)
  by_cases hb112 : n ≤ 2827
  · exact OEIS_A238643_H1.checkWitSpan_sound 2803 _ OEIS_A238643_H1.witBlk_ok_112 n (by omega) (by change n < 2803 + 25; omega)
  by_cases hb113 : n ≤ 2852
  · exact OEIS_A238643_H1.checkWitSpan_sound 2828 _ OEIS_A238643_H1.witBlk_ok_113 n (by omega) (by change n < 2828 + 25; omega)
  by_cases hb114 : n ≤ 2877
  · exact OEIS_A238643_H1.checkWitSpan_sound 2853 _ OEIS_A238643_H1.witBlk_ok_114 n (by omega) (by change n < 2853 + 25; omega)
  by_cases hb115 : n ≤ 2902
  · exact OEIS_A238643_H1.checkWitSpan_sound 2878 _ OEIS_A238643_H1.witBlk_ok_115 n (by omega) (by change n < 2878 + 25; omega)
  by_cases hb116 : n ≤ 2927
  · exact OEIS_A238643_H1.checkWitSpan_sound 2903 _ OEIS_A238643_H1.witBlk_ok_116 n (by omega) (by change n < 2903 + 25; omega)
  by_cases hb117 : n ≤ 2952
  · exact OEIS_A238643_H1.checkWitSpan_sound 2928 _ OEIS_A238643_H1.witBlk_ok_117 n (by omega) (by change n < 2928 + 25; omega)
  by_cases hb118 : n ≤ 2977
  · exact OEIS_A238643_H1.checkWitSpan_sound 2953 _ OEIS_A238643_H1.witBlk_ok_118 n (by omega) (by change n < 2953 + 25; omega)
  exact OEIS_A238643_H1.checkWitSpan_sound 2978 _ OEIS_A238643_H1.witBlk_ok_119 n (by omega) (by change n < 2978 + 23; omega)
