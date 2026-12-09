import OMAReductions.R_oeis_a319012_R1
import Mathlib

namespace OMA.P_oeis_a319012_R1_H1

private def noDivFrom (m d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 => if d * d > m then true else if m % d == 0 then false else noDivFrom m (d + 1) fuel

private def isPrimeB (m : ℕ) : Bool :=
  if m < 2 then false else noDivFrom m 2 42

private lemma noDivFrom_true_iff (m d fuel : ℕ) (hf : ∀ k, d ≤ k → k * k ≤ m → k < d + fuel) :
    noDivFrom m d fuel = true ↔ ∀ k, d ≤ k → k * k ≤ m → ¬ k ∣ m := by
  induction fuel generalizing d with
  | zero =>
    simp only [noDivFrom, true_iff]
    intro k hdk hk
    have := hf k hdk hk
    omega
  | succ fuel ih =>
    unfold noDivFrom
    by_cases hgt : d * d > m
    · simp only [hgt, ite_true, true_iff]
      intro k hdk hk
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [hgt, ite_false]
      by_cases hmod : m % d = 0
      · simp only [hmod, beq_self_eq_true, ite_true, Bool.false_eq_true, false_iff, not_forall]
        exact ⟨d, le_rfl, by omega, not_not.mpr (Nat.dvd_of_mod_eq_zero hmod)⟩
      · have hbeq : (m % d == 0) = false := beq_false_of_ne hmod
        simp only [hbeq, Bool.false_eq_true, ite_false]
        rw [ih (d + 1) (fun k hk1 hk2 => by have := hf k (by omega) hk2; omega)]
        constructor
        · intro hall k hdk hk
          rcases eq_or_lt_of_le hdk with rfl | hlt
          · intro hdvd; exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
          · exact hall k (by omega) hk
        · intro hall k hdk hk
          exact hall k (by omega) hk

private lemma isPrimeB_iff {m : ℕ} (hm : m ≤ 1620) : isPrimeB m = true ↔ m.Prime := by
  unfold isPrimeB
  by_cases hm2 : m < 2
  · simp only [hm2, ite_true, Bool.false_eq_true, false_iff]
    intro hp; have := hp.two_le; omega
  · simp only [hm2, ite_false]
    rw [noDivFrom_true_iff m 2 42 (fun k _ hk => by nlinarith)]
    constructor
    · intro hall
      by_contra hnp
      have hm1 : m ≠ 1 := by omega
      have hmf := Nat.minFac_prime hm1
      have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
      exact hall m.minFac hmf.two_le (by nlinarith) (Nat.minFac_dvd m)
    · intro hp k hk2 hk hdvd
      rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2
      · omega
      · nlinarith

private def noPrimeStep (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => !isPrimeB lo && noPrimeStep (lo + 1) k

private lemma noPrimeStep_spec (lo k : ℕ) (h : noPrimeStep lo k = true) (hb : lo + k ≤ 1621) :
    ∀ m, lo ≤ m → m < lo + k → ¬ m.Prime := by
  induction k generalizing lo with
  | zero => intro m h1 h2; omega
  | succ k ih =>
    simp only [noPrimeStep, Bool.and_eq_true, Bool.not_eq_true'] at h
    intro m h1 h2
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · intro hp
      have := (isPrimeB_iff (by omega)).mpr hp
      rw [h.1] at this; cases this
    · exact ih (lo + 1) h.2 (by omega) m (by omega) (by omega)

private lemma count_eq_of_no_prime {a b : ℕ} (hab : a ≤ b)
    (hno : ∀ m, a ≤ m → m < b → ¬ m.Prime) : Nat.count Nat.Prime b = Nat.count Nat.Prime a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ n han ih =>
    rw [Nat.count_succ, if_neg (hno n han (Nat.lt_succ_self n)), Nat.add_zero]
    exact ih (fun m h1 h2 => hno m h1 (Nat.lt_succ_of_lt h2))

private def checkChunk (lo : ℕ) : List ℕ → Bool
  | [] => true
  | p :: rest => decide (lo ≤ p) && noPrimeStep lo (p - lo) && isPrimeB p && checkChunk (p + 1) rest

private def endLo (lo : ℕ) : List ℕ → ℕ
  | [] => lo
  | p :: rest => endLo (p + 1) rest

private lemma checkChunk_spec (lo k : ℕ) (ps : List ℕ)
    (hchk : checkChunk lo ps = true)
    (hb : ∀ p ∈ ps, p ≤ 1620)
    (hcnt : Nat.count Nat.Prime lo = k) :
    Nat.count Nat.Prime (endLo lo ps) = k + ps.length ∧
    ∀ i (hi : i < ps.length), Nat.nth Nat.Prime (k + i) = ps[i] := by
  induction ps generalizing lo k with
  | nil =>
    exact ⟨by simpa [endLo] using hcnt, fun i hi => by cases hi⟩
  | cons p rest ih =>
    simp only [checkChunk, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hle : lo ≤ p := hchk.1.1.1
    have hno := noPrimeStep_spec lo (p - lo) hchk.1.1.2 (by have := hb p (List.mem_cons_self ..); omega)
    have hp : p.Prime := (isPrimeB_iff (hb p (List.mem_cons_self ..))).mp hchk.1.2
    have hcnt_p : Nat.count Nat.Prime p = k := by
      rw [count_eq_of_no_prime hle (fun m h1 h2 => hno m h1 (by omega)), hcnt]
    have hcnt_succ : Nat.count Nat.Prime (p + 1) = k + 1 := by
      rw [Nat.count_succ, if_pos hp, hcnt_p]
    have hnth_k : Nat.nth Nat.Prime k = p := by
      rw [← hcnt_p]; exact Nat.nth_count hp
    have ⟨hcnt_end, hnth_rest⟩ := ih (p + 1) (k + 1) hchk.2
      (fun q hq => hb q (List.mem_cons_of_mem p hq)) hcnt_succ
    refine ⟨by simpa [endLo, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcnt_end, ?_⟩
    intro i hi
    cases i with
    | zero => simpa using hnth_k
    | succ j =>
      have hj : j < rest.length := by simpa using hi
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hnth_rest j hj

private def c0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131]
private def c1 : List ℕ := [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311]
private def c2 : List ℕ := [313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503]
private def c3 : List ℕ := [509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719]
private def c4 : List ℕ := [727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941]
private def c5 : List ℕ := [947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163]
private def c6 : List ℕ := [1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423]
private def c7 : List ℕ := [1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619]

private lemma hc0 : checkChunk 0 c0 = true := rfl
private lemma hb0 : ∀ p ∈ c0, p ≤ 1620 := by decide
private lemma hc1 : checkChunk 132 c1 = true := rfl
private lemma hb1 : ∀ p ∈ c1, p ≤ 1620 := by decide
private lemma hc2 : checkChunk 312 c2 = true := rfl
private lemma hb2 : ∀ p ∈ c2, p ≤ 1620 := by decide
private lemma hc3 : checkChunk 504 c3 = true := rfl
private lemma hb3 : ∀ p ∈ c3, p ≤ 1620 := by decide
private lemma hc4 : checkChunk 720 c4 = true := rfl
private lemma hb4 : ∀ p ∈ c4, p ≤ 1620 := by decide
private lemma hc5 : checkChunk 942 c5 = true := rfl
private lemma hb5 : ∀ p ∈ c5, p ≤ 1620 := by decide
private lemma hc6 : checkChunk 1164 c6 = true := rfl
private lemma hb6 : ∀ p ∈ c6, p ≤ 1620 := by decide
private lemma hc7 : checkChunk 1424 c7 = true := rfl
private lemma hb7 : ∀ p ∈ c7, p ≤ 1620 := by decide

private def primeAt (i : ℕ) : ℕ :=
  match i / 32 with
  | 0 => c0.getD (i % 32) 0
  | 1 => c1.getD (i % 32) 0
  | 2 => c2.getD (i % 32) 0
  | 3 => c3.getD (i % 32) 0
  | 4 => c4.getD (i % 32) 0
  | 5 => c5.getD (i % 32) 0
  | 6 => c6.getD (i % 32) 0
  | _ => c7.getD (i % 32) 0

private lemma nth_prime_eq (i : ℕ) (hi : i < 256) :
    Nat.nth Nat.Prime i = primeAt i := by
  have h0 := checkChunk_spec 0 0 c0 hc0 hb0 (by decide)
  have h1 := checkChunk_spec 132 32 c1 hc1 hb1 (by have h := h0.1; rw [show endLo 0 c0 = 132 from rfl] at h; exact h)
  have h2 := checkChunk_spec 312 64 c2 hc2 hb2 (by have h := h1.1; rw [show endLo 132 c1 = 312 from rfl] at h; exact h)
  have h3 := checkChunk_spec 504 96 c3 hc3 hb3 (by have h := h2.1; rw [show endLo 312 c2 = 504 from rfl] at h; exact h)
  have h4 := checkChunk_spec 720 128 c4 hc4 hb4 (by have h := h3.1; rw [show endLo 504 c3 = 720 from rfl] at h; exact h)
  have h5 := checkChunk_spec 942 160 c5 hc5 hb5 (by have h := h4.1; rw [show endLo 720 c4 = 942 from rfl] at h; exact h)
  have h6 := checkChunk_spec 1164 192 c6 hc6 hb6 (by have h := h5.1; rw [show endLo 942 c5 = 1164 from rfl] at h; exact h)
  have h7 := checkChunk_spec 1424 224 c7 hc7 hb7 (by have h := h6.1; rw [show endLo 1164 c6 = 1424 from rfl] at h; exact h)
  have hq : i / 32 < 8 := by omega
  have hr : i % 32 < 32 := Nat.mod_lt i (by decide)
  have heq : i = 32 * (i / 32) + i % 32 := (Nat.div_add_mod i 32).symm
  interval_cases h : i / 32
  · have hi' : i = 0 + i % 32 := by omega
    have hlen : i % 32 < c0.length := by simpa [c0] using hr
    conv_lhs => rw [hi']
    rw [h0.2 (i % 32) hlen]
    simp only [primeAt, h]
    exact (List.getD_eq_getElem c0 0 hlen).symm
  · have hi' : i = 32 + i % 32 := by omega
    have hlen : i % 32 < c1.length := by simpa [c1] using hr
    conv_lhs => rw [hi']
    rw [h1.2 (i % 32) hlen]
    simp only [primeAt, h]
    exact (List.getD_eq_getElem c1 0 hlen).symm
  · have hi' : i = 64 + i % 32 := by omega
    have hlen : i % 32 < c2.length := by simpa [c2] using hr
    conv_lhs => rw [hi']
    rw [h2.2 (i % 32) hlen]
    simp only [primeAt, h]
    exact (List.getD_eq_getElem c2 0 hlen).symm
  · have hi' : i = 96 + i % 32 := by omega
    have hlen : i % 32 < c3.length := by simpa [c3] using hr
    conv_lhs => rw [hi']
    rw [h3.2 (i % 32) hlen]
    simp only [primeAt, h]
    exact (List.getD_eq_getElem c3 0 hlen).symm
  · have hi' : i = 128 + i % 32 := by omega
    have hlen : i % 32 < c4.length := by simpa [c4] using hr
    conv_lhs => rw [hi']
    rw [h4.2 (i % 32) hlen]
    simp only [primeAt, h]
    exact (List.getD_eq_getElem c4 0 hlen).symm
  · have hi' : i = 160 + i % 32 := by omega
    have hlen : i % 32 < c5.length := by simpa [c5] using hr
    conv_lhs => rw [hi']
    rw [h5.2 (i % 32) hlen]
    simp only [primeAt, h]
    exact (List.getD_eq_getElem c5 0 hlen).symm
  · have hi' : i = 192 + i % 32 := by omega
    have hlen : i % 32 < c6.length := by simpa [c6] using hr
    conv_lhs => rw [hi']
    rw [h6.2 (i % 32) hlen]
    simp only [primeAt, h]
    exact (List.getD_eq_getElem c6 0 hlen).symm
  · have hi' : i = 224 + i % 32 := by omega
    have hlen : i % 32 < c7.length := by simpa [c7] using hr
    conv_lhs => rw [hi']
    rw [h7.2 (i % 32) hlen]
    simp only [primeAt, h]
    exact (List.getD_eq_getElem c7 0 hlen).symm

private def aComp (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 n, primeAt (n * (i - 1) + i - 1)

private lemma a_eq_aComp {n : ℕ} (hn1 : 1 ≤ n) (hn16 : n ≤ 16) :
    OMA.S_oeis_a319012.a n = aComp n := by
  unfold OMA.S_oeis_a319012.a aComp
  apply Finset.sum_congr rfl
  intro i hi
  have hi1 := (Finset.mem_Icc.mp hi).1
  have hin := (Finset.mem_Icc.mp hi).2
  apply nth_prime_eq
  have h1 : n * (i - 1) ≤ 16 * 15 := Nat.mul_le_mul hn16 (by omega)
  omega

private lemma not_isSquare_between {v k : ℕ} (h1 : k * k < v) (h2 : v < (k + 1) * (k + 1)) :
    ¬ IsSquare v := by
  rintro ⟨r, rfl⟩
  by_cases hr : r ≤ k
  · have : r * r ≤ k * k := Nat.mul_le_mul hr hr; omega
  · have : (k + 1) * (k + 1) ≤ r * r := Nat.mul_le_mul (by omega) (by omega); omega

end OMA.P_oeis_a319012_R1_H1

theorem OMA.solution : OMA.R_oeis_a319012_R1.H1 := by
  intro n hn1 hn16
  rw [OMA.P_oeis_a319012_R1_H1.a_eq_aComp hn1 hn16]
  interval_cases n
  · exact ⟨fun h => (OMA.P_oeis_a319012_R1_H1.not_isSquare_between (k := 1) (by decide) (by decide) h).elim, by omega⟩
  · exact ⟨fun _ => Or.inl rfl, fun _ => ⟨3, by decide⟩⟩
  · exact ⟨fun _ => Or.inr rfl, fun _ => ⟨6, by decide⟩⟩
  · exact ⟨fun h => (OMA.P_oeis_a319012_R1_H1.not_isSquare_between (k := 9) (by decide) (by decide) h).elim, by omega⟩
  · exact ⟨fun h => (OMA.P_oeis_a319012_R1_H1.not_isSquare_between (k := 14) (by decide) (by decide) h).elim, by omega⟩
  · exact ⟨fun h => (OMA.P_oeis_a319012_R1_H1.not_isSquare_between (k := 20) (by decide) (by decide) h).elim, by omega⟩
  · exact ⟨fun h => (OMA.P_oeis_a319012_R1_H1.not_isSquare_between (k := 26) (by decide) (by decide) h).elim, by omega⟩
  · exact ⟨fun h => (OMA.P_oeis_a319012_R1_H1.not_isSquare_between (k := 33) (by decide) (by decide) h).elim, by omega⟩
  · exact ⟨fun h => (OMA.P_oeis_a319012_R1_H1.not_isSquare_between (k := 41) (by decide) (by decide) h).elim, by omega⟩
  · exact ⟨fun h => (OMA.P_oeis_a319012_R1_H1.not_isSquare_between (k := 49) (by decide) (by decide) h).elim, by omega⟩
  · exact ⟨fun h => (OMA.P_oeis_a319012_R1_H1.not_isSquare_between (k := 58) (by decide) (by decide) h).elim, by omega⟩
  · exact ⟨fun h => (OMA.P_oeis_a319012_R1_H1.not_isSquare_between (k := 67) (by decide) (by decide) h).elim, by omega⟩
  · exact ⟨fun h => (OMA.P_oeis_a319012_R1_H1.not_isSquare_between (k := 77) (by decide) (by decide) h).elim, by omega⟩
  · exact ⟨fun h => (OMA.P_oeis_a319012_R1_H1.not_isSquare_between (k := 87) (by decide) (by decide) h).elim, by omega⟩
  · exact ⟨fun h => (OMA.P_oeis_a319012_R1_H1.not_isSquare_between (k := 98) (by decide) (by decide) h).elim, by omega⟩
  · exact ⟨fun h => (OMA.P_oeis_a319012_R1_H1.not_isSquare_between (k := 109) (by decide) (by decide) h).elim, by omega⟩
