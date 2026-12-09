import OMAReductions.R_oeis_a237168_R1
import Mathlib

/-!
# Proof of oeis-a237168.R1.H1

Verifies for every `12 < n ≤ 3000` an explicit prime `p` from a 24-element table
(each certified prime with `φ(p+1) - 1` and `φ(p+1) + 1` prime via explicit prime-power
factorization and `Nat.totient_mul`/`Nat.totient_prime_pow`) such that `2*n - 1 - 2*p`
is prime, using kernel-verified `6k±1` trial division (`decide +kernel`, zero `native_decide`).
-/

namespace OEIS_A237168_H1

open OMA.S_oeis_a237168

private def noDiv6 (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if n < d * d then true
    else
      decide (n % d ≠ 0) &&
      (decide (n % (d + 2) ≠ 0) &&
      (decide (n % (d + 6) ≠ 0) &&
      (decide (n % (d + 8) ≠ 0) &&
      (decide (n % (d + 12) ≠ 0) &&
      (decide (n % (d + 14) ≠ 0) &&
      noDiv6 n (d + 18) fuel)))))

private theorem noDiv6_sound (n d fuel : ℕ) (hd : 5 ≤ d) (hd6 : d % 6 = 5)
    (h : noDiv6 n d fuel = true) :
    ∀ k, d ≤ k → (k % 6 = 1 ∨ k % 6 = 5) → k * k ≤ n → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero => simp [noDiv6] at h
  | succ f ih =>
    unfold noDiv6 at h
    split_ifs at h with hlt
    · intro k hdk _ hk2
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨h0, h2, h6, h8, h12, h14, hrec⟩
      intro k hdk hk6 hk2 hdkn
      by_cases h18 : d + 18 ≤ k
      · exact ih (d + 18) (by omega) (by omega) hrec k h18 hk6 hk2 hdkn
      · have hmod := Nat.mod_eq_zero_of_dvd hdkn
        have hcases : k = d ∨ k = d + 2 ∨ k = d + 6 ∨ k = d + 8 ∨ k = d + 12 ∨ k = d + 14 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction

private def isPrimeBool (n : ℕ) : Bool :=
  (n == 2) || (n == 3) || (decide (5 ≤ n) && decide (n % 2 = 1) && decide (n % 3 ≠ 0) && noDiv6 n 5 6)

private theorem isPrimeBool_sound {n : ℕ} (h : isPrimeBool n = true) : n.Prime := by
  simp only [isPrimeBool, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (rfl | rfl) | ⟨⟨⟨hn5, hn2⟩, hn3⟩, hnd⟩
  · exact Nat.prime_two
  · exact Nat.prime_three
  · rw [Nat.prime_def_lt']
    refine ⟨by omega, fun k hk2 hkn hd => ?_⟩
    have hnot2 : ¬ 2 ∣ k := fun hk => by have := hk.trans hd; omega
    have hnot3 : ¬ 3 ∣ k := fun hk => by have := hk.trans hd; omega
    have hk6 : k % 6 = 1 ∨ k % 6 = 5 := by omega
    have hnd_s := noDiv6_sound n 5 6 (by omega) (by omega) hnd
    by_cases hsq : k * k ≤ n
    · exact hnd_s k (by omega) hk6 hsq hd
    · obtain ⟨m, hm⟩ := hd
      have hm2 : 2 ≤ m := by nlinarith
      have hm6 : m % 6 = 1 ∨ m % 6 = 5 := by
        have h2m : ¬ 2 ∣ m := fun h2 => by
          have : 2 ∣ n := hm ▸ dvd_mul_of_dvd_right h2 k; omega
        have h3m : ¬ 3 ∣ m := fun h3 => by
          have : 3 ∣ n := hm ▸ dvd_mul_of_dvd_right h3 k; omega
        omega
      exact hnd_s m (by omega) hm6 (by nlinarith) ⟨k, by rw [hm, mul_comm]⟩

private def evalFac : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * evalFac rest

private def evalPhi : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ (e - 1) * (p - 1) * evalPhi rest

private def wfFac : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, e) :: rest =>
    isPrimeBool p && decide (0 < e) && rest.all (fun q => decide (p < q.1)) && wfFac rest

private theorem coprime_of_lt_wf {p : ℕ} (hp : p.Prime) :
    ∀ {rest : List (ℕ × ℕ)}, wfFac rest = true →
      rest.all (fun q => decide (p < q.1)) = true → Nat.Coprime p (evalFac rest)
  | [], _, _ => by simp [evalFac]
  | (q, f) :: rest, hwf, halt => by
    simp only [wfFac, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at halt
    have hq : q.Prime := isPrimeBool_sound hwf.1.1.1
    have hcpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (by omega)
    have hrest : Nat.Coprime p (evalFac rest) := coprime_of_lt_wf hp hwf.2 halt.2
    rw [evalFac]
    exact hcpq.pow_right f |>.mul_right hrest

private theorem wfFac_props : ∀ {fs : List (ℕ × ℕ)}, wfFac fs = true →
    0 < evalFac fs ∧ Nat.totient (evalFac fs) = evalPhi fs
  | [], _ => ⟨by simp [evalFac], by simp [evalFac, evalPhi]⟩
  | (p, e) :: rest, hwf => by
    simp only [wfFac, Bool.and_eq_true, decide_eq_true_eq] at hwf
    rcases hwf with ⟨⟨⟨hpBool, he⟩, hall⟩, hrest⟩
    have hp : p.Prime := isPrimeBool_sound hpBool
    obtain ⟨hposR, hphiR⟩ := wfFac_props hrest
    have hcop : Nat.Coprime (p ^ e) (evalFac rest) :=
      (coprime_of_lt_wf hp hrest hall).pow_left e
    refine ⟨Nat.mul_pos (pow_pos hp.pos e) hposR, ?_⟩
    rw [evalFac, evalPhi, Nat.totient_mul hcop, Nat.totient_prime_pow hp he, hphiR]

private def pTable : List (ℕ × List (ℕ × ℕ)) := [
  (7, [(2, 3)]),
  (11, [(2, 2), (3, 1)]),
  (13, [(2, 1), (7, 1)]),
  (17, [(2, 1), (3, 2)]),
  (37, [(2, 1), (19, 1)]),
  (41, [(2, 1), (3, 1), (7, 1)]),
  (53, [(2, 1), (3, 3)]),
  (61, [(2, 1), (31, 1)]),
  (97, [(2, 1), (7, 2)]),
  (151, [(2, 3), (19, 1)]),
  (181, [(2, 1), (7, 1), (13, 1)]),
  (197, [(2, 1), (3, 2), (11, 1)]),
  (227, [(2, 2), (3, 1), (19, 1)]),
  (233, [(2, 1), (3, 2), (13, 1)]),
  (251, [(2, 2), (3, 2), (7, 1)]),
  (269, [(2, 1), (3, 3), (5, 1)]),
  (277, [(2, 1), (139, 1)]),
  (433, [(2, 1), (7, 1), (31, 1)]),
  (457, [(2, 1), (229, 1)]),
  (487, [(2, 3), (61, 1)]),
  (541, [(2, 1), (271, 1)]),
  (557, [(2, 1), (3, 2), (31, 1)]),
  (593, [(2, 1), (3, 3), (11, 1)]),
  (743, [(2, 3), (3, 1), (31, 1)])
]

private def checkPEntry (e : ℕ × List (ℕ × ℕ)) : Bool :=
  isPrimeBool e.1 && wfFac e.2 && decide (evalFac e.2 = e.1 + 1) &&
    isPrimeBool (evalPhi e.2 - 1) && isPrimeBool (evalPhi e.2 + 1)

private theorem checkPTable_ok : pTable.all checkPEntry = true := by decide +kernel

private def checkWit (n pi : ℕ) : Bool :=
  let p := (pTable.getD pi (0, [])).1
  decide (pi < pTable.length) && decide (2 * p + 1 < 2 * n) && isPrimeBool (2 * n - 1 - 2 * p)

private def checkBlk (start : ℕ) : List ℕ → Bool
  | [] => true
  | pi :: rest => checkWit start pi && checkBlk (start + 1) rest

private theorem checkBlk_sound (start : ℕ) (pis : List ℕ) (h : checkBlk start pis = true) :
    ∀ i (hi : i < pis.length), checkWit (start + i) pis[i] = true := by
  induction pis generalizing start with
  | nil => intro i hi; simp at hi
  | cons pi rest ih =>
    intro i hi
    simp only [checkBlk, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ j =>
      have := ih (start + 1) h.2 j (by simp at hi; omega)
      rwa [Nat.add_assoc, Nat.add_comm 1 j] at this

private theorem checkWit_sound {n pi : ℕ} (h : checkWit n pi = true) : 0 < a n := by
  simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hpi, hlt⟩, hq⟩
  have hpmem : pTable.getD pi (0, []) ∈ pTable := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpi, Option.getD_some]
    exact List.getElem_mem hpi
  have hpe := List.all_eq_true.mp checkPTable_ok _ hpmem
  simp only [checkPEntry, Bool.and_eq_true, decide_eq_true_eq] at hpe
  rcases hpe with ⟨⟨⟨⟨hpBool, hwf⟩, hfac⟩, hphi1⟩, hphi2⟩
  obtain ⟨_, hphiEq⟩ := wfFac_props hwf
  let p := (pTable.getD pi (0, [])).1
  let q := 2 * n - 1 - 2 * p
  have hp_mem : (p, q) ∈ {t : ℕ × ℕ | P n t.1 t.2} := by
    refine ⟨by change 2 * p + (2 * n - 1 - 2 * p) + 1 = 2 * n; omega,
      isPrimeBool_sound hpBool, isPrimeBool_sound hq, ?_, ?_⟩
    · have ht : Nat.totient (p + 1) = evalPhi (pTable.getD pi (0, [])).2 := by
        rw [← hfac]; exact hphiEq
      rw [ht]; exact isPrimeBool_sound hphi1
    · have ht : Nat.totient (p + 1) = evalPhi (pTable.getD pi (0, [])).2 := by
        rw [← hfac]; exact hphiEq
      rw [ht]; exact isPrimeBool_sound hphi2
  have hfin : {t : ℕ × ℕ | P n t.1 t.2}.Finite := by
    refine ((Set.finite_Icc 0 n).prod (Set.finite_Icc 0 (2 * n))).subset ?_
    rintro ⟨a1, a2⟩ ⟨hs, _⟩
    simp only [Set.mem_prod, Set.mem_Icc]; dsimp only at hs ⊢
    refine ⟨⟨Nat.zero_le _, by omega⟩, ⟨Nat.zero_le _, by omega⟩⟩
  exact (Set.ncard_pos hfin).mpr ⟨_, hp_mem⟩

private def wC_0 : List ℕ := [0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 3, 2, 0, 1, 0]
private theorem checkC_0 : checkBlk 13 wC_0 = true := by decide +kernel
private def wC_1 : List ℕ := [0, 1, 0, 1, 1, 0, 1, 3, 0, 0, 3, 2, 0, 1, 0, 0]
private theorem checkC_1 : checkBlk 29 wC_1 = true := by decide +kernel
private def wC_2 : List ℕ := [1, 4, 0, 1, 0, 2, 1, 0, 1, 3, 2, 0, 3, 0, 0, 1]
private theorem checkC_2 : checkBlk 45 wC_2 = true := by decide +kernel
private def wC_3 : List ℕ := [0, 0, 1, 0, 1, 1, 2, 1, 3, 2, 0, 3, 0, 3, 1, 0]
private theorem checkC_3 : checkBlk 61 wC_3 = true := by decide +kernel
private def wC_4 : List ℕ := [0, 5, 2, 1, 1, 0, 0, 6, 7, 0, 1, 2, 0, 1, 0, 2]
private theorem checkC_4 : checkBlk 77 wC_4 = true := by decide +kernel
private def wC_5 : List ℕ := [1, 0, 1, 3, 0, 0, 3, 2, 1, 1, 0, 0, 5, 0, 0, 1]
private theorem checkC_5 : checkBlk 93 wC_5 = true := by decide +kernel
private def wC_6 : List ℕ := [2, 1, 1, 2, 0, 3, 7, 3, 1, 7, 0, 5, 0, 0, 1, 0]
private theorem checkC_6 : checkBlk 109 wC_6 = true := by decide +kernel
private def wC_7 : List ℕ := [1, 1, 0, 0, 3, 2, 1, 1, 0, 2, 6, 0, 1, 3, 0, 1]
private theorem checkC_7 : checkBlk 125 wC_7 = true := by decide +kernel
private def wC_8 : List ℕ := [5, 0, 0, 6, 2, 0, 1, 0, 0, 1, 4, 1, 1, 0, 2, 3]
private theorem checkC_8 : checkBlk 141 wC_8 = true := by decide +kernel
private def wC_9 : List ℕ := [4, 1, 3, 2, 0, 5, 0, 0, 1, 0, 1, 1, 2, 1, 3, 2]
private theorem checkC_9 : checkBlk 157 wC_9 = true := by decide +kernel
private def wC_10 : List ℕ := [0, 3, 7, 0, 1, 4, 2, 1, 0, 0, 3, 0, 1, 1, 0, 1]
private theorem checkC_10 : checkBlk 173 wC_10 = true := by decide +kernel
private def wC_11 : List ℕ := [6, 2, 0, 3, 2, 0, 1, 4, 0, 1, 0, 2, 1, 0, 1, 3]
private theorem checkC_11 : checkBlk 189 wC_11 = true := by decide +kernel
private def wC_12 : List ℕ := [2, 0, 3, 0, 3, 1, 4, 0, 11, 2, 5, 1, 0, 0, 6, 7]
private theorem checkC_12 : checkBlk 205 wC_12 = true := by decide +kernel
private def wC_13 : List ℕ := [1, 1, 0, 0, 5, 8, 0, 1, 0, 2, 1, 0, 1, 3, 2, 0]
private theorem checkC_13 : checkBlk 221 wC_13 = true := by decide +kernel
private def wC_14 : List ℕ := [3, 0, 0, 1, 0, 1, 1, 2, 1, 3, 0, 3, 3, 9, 0, 5]
private theorem checkC_14 : checkBlk 237 wC_14 = true := by decide +kernel
private def wC_15 : List ℕ := [0, 4, 1, 7, 0, 5, 0, 7, 1, 0, 1, 6, 2, 1, 3, 0]
private theorem checkC_15 : checkBlk 253 wC_15 = true := by decide +kernel
private def wC_16 : List ℕ := [0, 5, 4, 1, 1, 2, 2, 11, 4, 0, 3, 9, 0, 1, 4, 2]
private theorem checkC_16 : checkBlk 269 wC_16 = true := by decide +kernel
private def wC_17 : List ℕ := [1, 0, 2, 3, 0, 1, 3, 0, 0, 11, 2, 0, 1, 2, 2, 1]
private theorem checkC_17 : checkBlk 285 wC_17 = true := by decide +kernel
private def wC_18 : List ℕ := [0, 2, 3, 0, 1, 3, 0, 0, 11, 2, 0, 1, 2, 0, 1, 0]
private theorem checkC_18 : checkBlk 301 wC_18 = true := by decide +kernel
private def wC_19 : List ℕ := [0, 1, 4, 1, 1, 2, 0, 3, 9, 3, 1, 0, 0, 5, 0, 1]
private theorem checkC_19 : checkBlk 317 wC_19 = true := by decide +kernel
private def wC_20 : List ℕ := [1, 0, 1, 11, 0, 0, 3, 2, 1, 1, 2, 0, 5, 0, 3, 1]
private theorem checkC_20 : checkBlk 333 wC_20 = true := by decide +kernel
private def wC_21 : List ℕ := [0, 1, 5, 2, 0, 3, 2, 3, 1, 0, 2, 6, 4, 0, 3, 2]
private theorem checkC_21 : checkBlk 349 wC_21 = true := by decide +kernel
private def wC_22 : List ℕ := [5, 1, 0, 2, 6, 7, 0, 3, 2, 0, 1, 4, 0, 1, 0, 2]
private theorem checkC_22 : checkBlk 365 wC_22 = true := by decide +kernel
private def wC_23 : List ℕ := [1, 7, 0, 3, 2, 0, 1, 0, 2, 1, 7, 0, 3, 0, 6, 1]
private theorem checkC_23 : checkBlk 381 wC_23 = true := by decide +kernel
private def wC_24 : List ℕ := [4, 1, 6, 2, 0, 3, 7, 3, 1, 0, 2, 5, 4, 1, 3, 0]
private theorem checkC_24 : checkBlk 397 wC_24 = true := by decide +kernel
private def wC_25 : List ℕ := [0, 11, 10, 1, 1, 0, 0, 5, 0, 0, 1, 2, 1, 1, 0, 2]
private theorem checkC_25 : checkBlk 413 wC_25 = true := by decide +kernel
private def wC_26 : List ℕ := [3, 9, 1, 3, 2, 0, 5, 0, 0, 1, 0, 1, 1, 2, 1, 3]
private theorem checkC_26 : checkBlk 429 wC_26 = true := by decide +kernel
private def wC_27 : List ℕ := [2, 0, 3, 0, 0, 1, 0, 1, 1, 2, 1, 3, 2, 3, 3, 7]
private theorem checkC_27 : checkBlk 445 wC_27 = true := by decide +kernel
private def wC_28 : List ℕ := [0, 13, 0, 4, 1, 4, 0, 5, 2, 5, 1, 0, 2, 15, 7, 0]
private theorem checkC_28 : checkBlk 461 wC_28 = true := by decide +kernel
private def wC_29 : List ℕ := [3, 0, 4, 1, 0, 1, 5, 0, 1, 3, 2, 1, 15, 2, 0, 6]
private theorem checkC_29 : checkBlk 477 wC_29 = true := by decide +kernel
private def wC_30 : List ℕ := [0, 3, 1, 0, 1, 11, 0, 1, 3, 2, 0, 11, 2, 0, 1, 4]
private theorem checkC_30 : checkBlk 493 wC_30 = true := by decide +kernel
private def wC_31 : List ℕ := [2, 1, 4, 0, 3, 0, 5, 1, 0, 0, 11, 2, 1, 1, 0, 0]
private theorem checkC_31 : checkBlk 509 wC_31 = true := by decide +kernel
private def wC_32 : List ℕ := [5, 4, 0, 1, 2, 2, 1, 0, 0, 3, 7, 1, 1, 0, 0, 5]
private theorem checkC_32 : checkBlk 525 wC_32 = true := by decide +kernel
private def wC_33 : List ℕ := [8, 0, 1, 2, 2, 1, 4, 2, 3, 7, 0, 3, 0, 0, 1, 0]
private theorem checkC_33 : checkBlk 541 wC_33 = true := by decide +kernel
private def wC_34 : List ℕ := [1, 1, 0, 1, 3, 0, 1, 3, 2, 0, 5, 2, 0, 1, 7, 0]
private theorem checkC_34 : checkBlk 557 wC_34 = true := by decide +kernel
private def wC_35 : List ℕ := [1, 8, 2, 1, 7, 2, 3, 9, 4, 3, 0, 0, 5, 4, 1, 1]
private theorem checkC_35 : checkBlk 573 wC_35 = true := by decide +kernel
private def wC_36 : List ℕ := [0, 2, 11, 4, 0, 3, 2, 4, 1, 0, 2, 5, 0, 1, 3, 0]
private theorem checkC_36 : checkBlk 589 wC_36 = true := by decide +kernel
private def wC_37 : List ℕ := [1, 5, 2, 0, 11, 2, 3, 1, 4, 0, 6, 0, 5, 1, 0, 1]
private theorem checkC_37 : checkBlk 605 wC_37 = true := by decide +kernel
private def wC_38 : List ℕ := [12, 0, 0, 3, 2, 0, 1, 2, 2, 1, 4, 0, 3, 4, 5, 1]
private theorem checkC_38 : checkBlk 621 wC_38 = true := by decide +kernel
private def wC_39 : List ℕ := [0, 2, 6, 9, 1, 3, 2, 4, 13, 0, 0, 5, 0, 1, 1, 0]
private theorem checkC_39 : checkBlk 637 wC_39 = true := by decide +kernel
private def wC_40 : List ℕ := [0, 6, 2, 0, 1, 0, 0, 1, 0, 1, 1, 2, 1, 3, 0, 0]
private theorem checkC_40 : checkBlk 653 wC_40 = true := by decide +kernel
private def wC_41 : List ℕ := [3, 7, 0, 1, 2, 2, 1, 4, 2, 3, 4, 5, 3, 4, 4, 15]
private theorem checkC_41 : checkBlk 669 wC_41 = true := by decide +kernel
private def wC_42 : List ℕ := [17, 4, 5, 0, 4, 5, 0, 1, 5, 0, 1, 11, 2, 0, 6, 2]
private theorem checkC_42 : checkBlk 685 wC_42 = true := by decide +kernel
private def wC_43 : List ℕ := [3, 1, 7, 2, 5, 7, 0, 3, 8, 7, 1, 0, 2, 6, 7, 1]
private theorem checkC_43 : checkBlk 701 wC_43 = true := by decide +kernel
private def wC_44 : List ℕ := [3, 2, 0, 14, 0, 0, 1, 0, 1, 1, 0, 1, 3, 2, 0, 3]
private theorem checkC_44 : checkBlk 717 wC_44 = true := by decide +kernel
private def wC_45 : List ℕ := [0, 0, 1, 8, 0, 1, 2, 2, 1, 4, 0, 3, 7, 5, 1, 0]
private theorem checkC_45 : checkBlk 733 wC_45 = true := by decide +kernel
private def wC_46 : List ℕ := [0, 13, 0, 0, 1, 0, 1, 1, 0, 1, 3, 2, 1, 3, 0, 3]
private theorem checkC_46 : checkBlk 749 wC_46 = true := by decide +kernel
private def wC_47 : List ℕ := [5, 7, 1, 5, 0, 6, 5, 10, 0, 11, 2, 7, 1, 4, 0, 6]
private theorem checkC_47 : checkBlk 765 wC_47 = true := by decide +kernel
private def wC_48 : List ℕ := [4, 0, 1, 0, 2, 1, 0, 1, 3, 2, 0, 3, 0, 3, 1, 9]
private theorem checkC_48 : checkBlk 781 wC_48 = true := by decide +kernel
private def wC_49 : List ℕ := [0, 6, 0, 6, 1, 7, 1, 11, 2, 0, 3, 0, 3, 1, 0, 0]
private theorem checkC_49 : checkBlk 797 wC_49 = true := by decide +kernel
private def wC_50 : List ℕ := [5, 0, 1, 1, 0, 0, 6, 2, 0, 1, 2, 2, 1, 0, 2, 3]
private theorem checkC_50 : checkBlk 813 wC_50 = true := by decide +kernel
private def wC_51 : List ℕ := [4, 1, 3, 2, 5, 12, 9, 0, 6, 4, 0, 1, 0, 0, 1, 4]
private theorem checkC_51 : checkBlk 829 wC_51 = true := by decide +kernel
private def wC_52 : List ℕ := [1, 1, 2, 2, 3, 20, 3, 3, 7, 0, 5, 0, 0, 1, 8, 1]
private theorem checkC_52 : checkBlk 845 wC_52 = true := by decide +kernel
private def wC_53 : List ℕ := [1, 0, 2, 3, 7, 1, 3, 0, 0, 5, 4, 1, 1, 0, 2, 5]
private theorem checkC_53 : checkBlk 861 wC_53 = true := by decide +kernel
private def wC_54 : List ℕ := [8, 0, 3, 2, 0, 1, 8, 0, 1, 4, 0, 1, 8, 2, 1, 4]
private theorem checkC_54 : checkBlk 877 wC_54 = true := by decide +kernel
private def wC_55 : List ℕ := [2, 3, 7, 0, 3, 4, 0, 1, 0, 0, 1, 4, 1, 1, 2, 0]
private theorem checkC_55 : checkBlk 893 wC_55 = true := by decide +kernel
private def wC_56 : List ℕ := [3, 7, 3, 1, 0, 2, 5, 7, 1, 3, 0, 6, 5, 7, 0, 6]
private theorem checkC_56 : checkBlk 909 wC_56 = true := by decide +kernel
private def wC_57 : List ℕ := [2, 4, 1, 7, 2, 5, 0, 4, 3, 18, 1, 5, 2, 0, 11, 17]
private theorem checkC_57 : checkBlk 925 wC_57 = true := by decide +kernel
private def wC_58 : List ℕ := [0, 1, 0, 0, 1, 0, 0, 1, 2, 1, 1, 0, 2, 3, 7, 1]
private theorem checkC_58 : checkBlk 941 wC_58 = true := by decide +kernel
private def wC_59 : List ℕ := [3, 0, 6, 13, 0, 1, 11, 0, 1, 14, 2, 1, 6, 2, 3, 5]
private theorem checkC_59 : checkBlk 957 wC_59 = true := by decide +kernel
private def wC_60 : List ℕ := [0, 0, 5, 4, 1, 1, 2, 2, 5, 0, 0, 3, 7, 1, 1, 2]
private theorem checkC_60 : checkBlk 973 wC_60 = true := by decide +kernel
private def wC_61 : List ℕ := [2, 6, 4, 3, 3, 0, 5, 11, 0, 1, 12, 2, 0, 11, 2, 0]
private theorem checkC_61 : checkBlk 989 wC_61 = true := by decide +kernel
private def wC_62 : List ℕ := [1, 0, 0, 1, 0, 1, 1, 2, 0, 3, 2, 0, 1, 7, 2, 1]
private theorem checkC_62 : checkBlk 1005 wC_62 = true := by decide +kernel
private def wC_63 : List ℕ := [0, 0, 3, 4, 1, 1, 0, 2, 6, 10, 1, 3, 2, 0, 5, 4]
private theorem checkC_63 : checkBlk 1021 wC_63 = true := by decide +kernel
private def wC_64 : List ℕ := [3, 1, 0, 2, 5, 0, 1, 3, 2, 1, 5, 0, 0, 5, 0, 0]
private theorem checkC_64 : checkBlk 1037 wC_64 = true := by decide +kernel
private def wC_65 : List ℕ := [1, 2, 1, 1, 0, 2, 3, 7, 1, 3, 0, 0, 13, 18, 1, 1]
private theorem checkC_65 : checkBlk 1053 wC_65 = true := by decide +kernel
private def wC_66 : List ℕ := [2, 2, 11, 0, 0, 3, 7, 0, 1, 0, 0, 1, 4, 1, 1, 0]
private theorem checkC_66 : checkBlk 1069 wC_66 = true := by decide +kernel
private def wC_67 : List ℕ := [2, 3, 4, 0, 3, 2, 5, 1, 4, 2, 6, 7, 0, 3, 8, 13]
private theorem checkC_67 : checkBlk 1085 wC_67 = true := by decide +kernel
private def wC_68 : List ℕ := [1, 4, 2, 12, 7, 4, 3, 4, 0, 5, 0, 5, 1, 0, 1, 12]
private theorem checkC_68 : checkBlk 1101 wC_68 = true := by decide +kernel
private def wC_69 : List ℕ := [2, 0, 3, 2, 3, 1, 20, 2, 6, 0, 0, 3, 0, 1, 1, 2]
private theorem checkC_69 : checkBlk 1117 wC_69 = true := by decide +kernel
private def wC_70 : List ℕ := [0, 6, 2, 3, 1, 7, 2, 14, 0, 0, 3, 0, 1, 1, 2, 0]
private theorem checkC_70 : checkBlk 1133 wC_70 = true := by decide +kernel
private def wC_71 : List ℕ := [13, 2, 0, 1, 8, 0, 1, 0, 2, 1, 4, 1, 3, 0, 0, 3]
private theorem checkC_71 : checkBlk 1149 wC_71 = true := by decide +kernel
private def wC_72 : List ℕ := [7, 1, 1, 2, 2, 13, 4, 3, 3, 0, 5, 5, 0, 0, 6, 2]
private theorem checkC_72 : checkBlk 1165 wC_72 = true := by decide +kernel
private def wC_73 : List ℕ := [0, 1, 0, 2, 1, 0, 1, 3, 2, 1, 3, 2, 0, 6, 7, 0]
private theorem checkC_73 : checkBlk 1181 wC_73 = true := by decide +kernel
private def wC_74 : List ℕ := [1, 0, 0, 1, 8, 0, 1, 0, 2, 1, 0, 1, 3, 2, 1, 3]
private theorem checkC_74 : checkBlk 1197 wC_74 = true := by decide +kernel
private def wC_75 : List ℕ := [0, 3, 5, 0, 1, 14, 0, 1, 12, 2, 1, 6, 2, 0, 5, 0]
private theorem checkC_75 : checkBlk 1213 wC_75 = true := by decide +kernel
private def wC_76 : List ℕ := [3, 1, 0, 1, 5, 2, 1, 3, 0, 3, 6, 7, 0, 6, 2, 0]
private theorem checkC_76 : checkBlk 1229 wC_76 = true := by decide +kernel
private def wC_77 : List ℕ := [1, 0, 2, 1, 4, 1, 3, 2, 5, 3, 9, 3, 14, 4, 0, 5]
private theorem checkC_77 : checkBlk 1245 wC_77 = true := by decide +kernel
private def wC_78 : List ℕ := [4, 5, 1, 8, 2, 11, 4, 0, 3, 7, 4, 1, 0, 2, 5, 4]
private theorem checkC_78 : checkBlk 1261 wC_78 = true := by decide +kernel
private def wC_79 : List ℕ := [0, 3, 0, 5, 1, 0, 0, 12, 2, 0, 1, 2, 2, 1, 7, 2]
private theorem checkC_79 : checkBlk 1277 wC_79 = true := by decide +kernel
private def wC_80 : List ℕ := [3, 8, 7, 3, 0, 4, 11, 7, 1, 5, 0, 0, 6, 8, 1, 1]
private theorem checkC_80 : checkBlk 1293 wC_80 = true := by decide +kernel
private def wC_81 : List ℕ := [2, 2, 5, 0, 3, 3, 10, 0, 5, 0, 6, 1, 8, 1, 6, 0]
private theorem checkC_81 : checkBlk 1309 wC_81 = true := by decide +kernel
private def wC_82 : List ℕ := [6, 3, 4, 1, 6, 2, 0, 6, 4, 3, 1, 0, 0, 5, 0, 1]
private theorem checkC_82 : checkBlk 1325 wC_82 = true := by decide +kernel
private def wC_83 : List ℕ := [1, 2, 0, 11, 2, 0, 1, 4, 0, 1, 0, 0, 1, 0, 1, 1]
private theorem checkC_83 : checkBlk 1341 wC_83 = true := by decide +kernel
private def wC_84 : List ℕ := [0, 1, 3, 2, 0, 3, 0, 0, 1, 4, 0, 1, 2, 2, 1, 0]
private theorem checkC_84 : checkBlk 1357 wC_84 = true := by decide +kernel
private def wC_85 : List ℕ := [0, 3, 9, 1, 1, 0, 2, 5, 4, 0, 3, 0, 5, 1, 4, 1]
private theorem checkC_85 : checkBlk 1373 wC_85 = true := by decide +kernel
private def wC_86 : List ℕ := [6, 2, 0, 3, 4, 3, 1, 0, 2, 5, 17, 1, 3, 0, 0, 13]
private theorem checkC_86 : checkBlk 1389 wC_86 = true := by decide +kernel
private def wC_87 : List ℕ := [7, 0, 1, 0, 0, 1, 7, 1, 1, 2, 2, 3, 0, 3, 3, 10]
private theorem checkC_87 : checkBlk 1405 wC_87 = true := by decide +kernel
private def wC_88 : List ℕ := [1, 12, 2, 0, 5, 0, 3, 1, 0, 1, 11, 2, 0, 3, 2, 0]
private theorem checkC_88 : checkBlk 1421 wC_88 = true := by decide +kernel
private def wC_89 : List ℕ := [1, 0, 2, 1, 8, 1, 3, 2, 7, 3, 0, 3, 6, 7, 0, 6]
private theorem checkC_89 : checkBlk 1437 wC_89 = true := by decide +kernel
private def wC_90 : List ℕ := [2, 4, 1, 0, 2, 5, 0, 1, 3, 0, 1, 12, 2, 0, 5, 2]
private theorem checkC_90 : checkBlk 1453 wC_90 = true := by decide +kernel
private def wC_91 : List ℕ := [3, 1, 0, 2, 11, 8, 1, 3, 0, 7, 6, 7, 1, 6, 2, 0]
private theorem checkC_91 : checkBlk 1469 wC_91 = true := by decide +kernel
private def wC_92 : List ℕ := [5, 0, 3, 1, 0, 1, 21, 0, 0, 3, 2, 1, 1, 2, 2, 5]
private theorem checkC_92 : checkBlk 1485 wC_92 = true := by decide +kernel
private def wC_93 : List ℕ := [4, 3, 3, 17, 5, 11, 0, 0, 13, 7, 1, 1, 0, 2, 23, 4]
private theorem checkC_93 : checkBlk 1501 wC_93 = true := by decide +kernel
private def wC_94 : List ℕ := [0, 3, 0, 5, 1, 4, 1, 12, 2, 0, 3, 0, 3, 1, 7, 0]
private theorem checkC_94 : checkBlk 1517 wC_94 = true := by decide +kernel
private def wC_95 : List ℕ := [11, 2, 6, 1, 4, 0, 6, 7, 0, 1, 4, 2, 1, 7, 0, 3]
private theorem checkC_95 : checkBlk 1533 wC_95 = true := by decide +kernel
private def wC_96 : List ℕ := [0, 9, 1, 0, 1, 6, 2, 1, 3, 2, 3, 5, 7, 0, 6, 18]
private theorem checkC_96 : checkBlk 1549 wC_96 = true := by decide +kernel
private def wC_97 : List ℕ := [6, 1, 0, 0, 12, 9, 1, 1, 2, 2, 5, 0, 3, 3, 4, 1]
private theorem checkC_97 : checkBlk 1565 wC_97 = true := by decide +kernel
private def wC_98 : List ℕ := [5, 2, 5, 6, 20, 3, 6, 17, 0, 13, 0, 0, 1, 18, 1, 1]
private theorem checkC_98 : checkBlk 1581 wC_98 = true := by decide +kernel
private def wC_99 : List ℕ := [2, 0, 3, 9, 0, 1, 0, 2, 1, 4, 1, 3, 0, 5, 3, 0]
private theorem checkC_99 : checkBlk 1597 wC_99 = true := by decide +kernel
private def wC_100 : List ℕ := [1, 6, 2, 0, 13, 0, 3, 1, 4, 0, 5, 2, 5, 1, 18, 2]
private theorem checkC_100 : checkBlk 1613 wC_100 = true := by decide +kernel
private def wC_101 : List ℕ := [12, 7, 4, 3, 0, 0, 5, 0, 0, 1, 2, 1, 1, 2, 0, 3]
private theorem checkC_101 : checkBlk 1629 wC_101 = true := by decide +kernel
private def wC_102 : List ℕ := [7, 3, 1, 4, 2, 5, 9, 4, 3, 17, 6, 5, 0, 0, 13, 10]
private theorem checkC_102 : checkBlk 1645 wC_102 = true := by decide +kernel
private def wC_103 : List ℕ := [0, 1, 2, 0, 1, 4, 0, 1, 0, 2, 1, 0, 0, 3, 2, 1]
private theorem checkC_103 : checkBlk 1661 wC_103 = true := by decide +kernel
private def wC_104 : List ℕ := [1, 2, 0, 6, 0, 3, 1, 19, 1, 12, 0, 0, 3, 7, 1, 1]
private theorem checkC_104 : checkBlk 1677 wC_104 = true := by decide +kernel
private def wC_105 : List ℕ := [0, 0, 5, 9, 1, 1, 2, 2, 5, 0, 0, 3, 17, 1, 1, 2]
private theorem checkC_105 : checkBlk 1693 wC_105 = true := by decide +kernel
private def wC_106 : List ℕ := [2, 6, 0, 3, 3, 0, 1, 11, 2, 1, 6, 2, 3, 5, 4, 0]
private theorem checkC_106 : checkBlk 1709 wC_106 = true := by decide +kernel
private def wC_107 : List ℕ := [6, 7, 5, 1, 17, 2, 11, 0, 4, 3, 7, 0, 5, 0, 0, 1]
private theorem checkC_107 : checkBlk 1725 wC_107 = true := by decide +kernel
private def wC_108 : List ℕ := [0, 0, 1, 2, 1, 1, 2, 2, 3, 10, 3, 3, 0, 4, 15, 7]
private theorem checkC_108 : checkBlk 1741 wC_108 = true := by decide +kernel
private def wC_109 : List ℕ := [0, 5, 2, 6, 1, 4, 0, 13, 7, 0, 1, 4, 2, 1, 0, 0]
private theorem checkC_109 : checkBlk 1757 wC_109 = true := by decide +kernel
private def wC_110 : List ℕ := [3, 0, 1, 1, 0, 0, 11, 2, 0, 1, 2, 2, 1, 0, 0, 3]
private theorem checkC_110 : checkBlk 1773 wC_110 = true := by decide +kernel
private def wC_111 : List ℕ := [17, 1, 1, 2, 0, 13, 7, 3, 1, 0, 0, 5, 4, 1, 1, 0]
private theorem checkC_111 : checkBlk 1789 wC_111 = true := by decide +kernel
private def wC_112 : List ℕ := [2, 5, 4, 1, 3, 2, 0, 5, 9, 0, 1, 0, 2, 1, 0, 1]
private theorem checkC_112 : checkBlk 1805 wC_112 = true := by decide +kernel
private def wC_113 : List ℕ := [3, 2, 0, 3, 2, 0, 1, 4, 0, 1, 7, 2, 1, 4, 2, 3]
private theorem checkC_113 : checkBlk 1821 wC_113 = true := by decide +kernel
private def wC_114 : List ℕ := [0, 5, 3, 7, 1, 12, 0, 0, 5, 0, 1, 1, 2, 1, 11, 2]
private theorem checkC_114 : checkBlk 1837 wC_114 = true := by decide +kernel
private def wC_115 : List ℕ := [0, 3, 9, 0, 1, 0, 2, 1, 8, 0, 3, 2, 6, 1, 0, 2]
private theorem checkC_115 : checkBlk 1853 wC_115 = true := by decide +kernel
private def wC_116 : List ℕ := [6, 7, 0, 3, 2, 0, 1, 4, 0, 1, 18, 2, 1, 9, 2, 3]
private theorem checkC_116 : checkBlk 1869 wC_116 = true := by decide +kernel
private def wC_117 : List ℕ := [9, 4, 3, 0, 6, 5, 0, 0, 11, 2, 1, 1, 0, 2, 6, 7]
private theorem checkC_117 : checkBlk 1885 wC_117 = true := by decide +kernel
private def wC_118 : List ℕ := [1, 3, 2, 0, 5, 0, 3, 1, 0, 1, 5, 2, 1, 3, 2, 3]
private theorem checkC_118 : checkBlk 1901 wC_118 = true := by decide +kernel
private def wC_119 : List ℕ := [6, 0, 0, 6, 4, 1, 1, 0, 2, 5, 4, 1, 3, 2, 0, 11]
private theorem checkC_119 : checkBlk 1917 wC_119 = true := by decide +kernel
private def wC_120 : List ℕ := [0, 0, 1, 4, 1, 1, 0, 2, 3, 7, 1, 3, 2, 0, 11, 0]
private theorem checkC_120 : checkBlk 1933 wC_120 = true := by decide +kernel
private def wC_121 : List ℕ := [3, 1, 7, 0, 5, 2, 6, 1, 8, 2, 12, 7, 0, 3, 0, 4]
private theorem checkC_121 : checkBlk 1949 wC_121 = true := by decide +kernel
private def wC_122 : List ℕ := [1, 0, 0, 5, 0, 1, 1, 0, 0, 21, 2, 1, 1, 2, 0, 5]
private theorem checkC_122 : checkBlk 1965 wC_122 = true := by decide +kernel
private def wC_123 : List ℕ := [0, 3, 1, 16, 1, 5, 2, 7, 3, 9, 0, 6, 4, 6, 1, 4]
private theorem checkC_123 : checkBlk 1981 wC_123 = true := by decide +kernel
private def wC_124 : List ℕ := [2, 6, 4, 5, 3, 0, 4, 11, 20, 1, 5, 0, 0, 14, 0, 1]
private theorem checkC_124 : checkBlk 1997 wC_124 = true := by decide +kernel
private def wC_125 : List ℕ := [1, 0, 1, 11, 0, 0, 3, 2, 0, 1, 2, 2, 1, 7, 2, 3]
private theorem checkC_125 : checkBlk 2013 wC_125 = true := by decide +kernel
private def wC_126 : List ℕ := [8, 10, 3, 0, 0, 11, 7, 0, 1, 2, 2, 1, 4, 2, 3, 0]
private theorem checkC_126 : checkBlk 2029 wC_126 = true := by decide +kernel
private def wC_127 : List ℕ := [5, 3, 0, 1, 12, 2, 1, 5, 0, 0, 5, 7, 0, 1, 2, 2]
private theorem checkC_127 : checkBlk 2045 wC_127 = true := by decide +kernel
private def wC_128 : List ℕ := [1, 4, 0, 3, 7, 4, 1, 7, 2, 5, 0, 0, 3, 0, 1, 1]
private theorem checkC_128 : checkBlk 2061 wC_128 = true := by decide +kernel
private def wC_129 : List ℕ := [0, 1, 6, 2, 1, 3, 2, 0, 15, 0, 0, 1, 16, 1, 1, 2]
private theorem checkC_129 : checkBlk 2077 wC_129 = true := by decide +kernel
private def wC_130 : List ℕ := [2, 3, 17, 0, 3, 7, 6, 1, 4, 2, 6, 4, 5, 3, 4, 0]
private theorem checkC_130 : checkBlk 2093 wC_130 = true := by decide +kernel
private def wC_131 : List ℕ := [6, 9, 5, 1, 0, 2, 14, 0, 0, 3, 2, 1, 1, 0, 0, 11]
private theorem checkC_131 : checkBlk 2109 wC_131 = true := by decide +kernel
private def wC_132 : List ℕ := [7, 1, 1, 0, 0, 5, 7, 1, 1, 0, 2, 11, 0, 0, 3, 2]
private theorem checkC_132 : checkBlk 2125 wC_132 = true := by decide +kernel
private def wC_133 : List ℕ := [1, 1, 0, 0, 13, 4, 1, 1, 0, 2, 5, 0, 1, 3, 2, 0]
private theorem checkC_133 : checkBlk 2141 wC_133 = true := by decide +kernel
private def wC_134 : List ℕ := [5, 2, 3, 1, 8, 2, 5, 4, 9, 3, 4, 4, 6, 7, 0, 5]
private theorem checkC_134 : checkBlk 2157 wC_134 = true := by decide +kernel
private def wC_135 : List ℕ := [4, 4, 1, 0, 0, 5, 4, 1, 1, 0, 2, 6, 10, 0, 3, 2]
private theorem checkC_135 : checkBlk 2173 wC_135 = true := by decide +kernel
private def wC_136 : List ℕ := [0, 1, 7, 2, 1, 0, 2, 3, 7, 1, 3, 2, 4, 6, 0, 3]
private theorem checkC_136 : checkBlk 2189 wC_136 = true := by decide +kernel
private def wC_137 : List ℕ := [5, 0, 1, 11, 2, 1, 5, 0, 3, 15, 9, 1, 6, 0, 0, 5]
private theorem checkC_137 : checkBlk 2205 wC_137 = true := by decide +kernel
private def wC_138 : List ℕ := [9, 1, 1, 2, 2, 11, 8, 0, 3, 7, 0, 1, 0, 2, 1, 0]
private theorem checkC_138 : checkBlk 2221 wC_138 = true := by decide +kernel
private def wC_139 : List ℕ := [1, 3, 0, 1, 3, 2, 1, 11, 2, 3, 11, 0, 0, 22, 10, 1]
private theorem checkC_139 : checkBlk 2237 wC_139 = true := by decide +kernel
private def wC_140 : List ℕ := [1, 0, 2, 12, 7, 1, 3, 2, 0, 5, 4, 0, 1, 0, 0, 1]
private theorem checkC_140 : checkBlk 2253 wC_140 = true := by decide +kernel
private def wC_141 : List ℕ := [0, 1, 1, 2, 1, 3, 2, 3, 3, 4, 3, 13, 0, 0, 5, 4]
private theorem checkC_141 : checkBlk 2269 wC_141 = true := by decide +kernel
private def wC_142 : List ℕ := [1, 1, 2, 0, 13, 7, 0, 1, 7, 2, 1, 4, 2, 3, 0, 5]
private theorem checkC_142 : checkBlk 2285 wC_142 = true := by decide +kernel
private def wC_143 : List ℕ := [3, 7, 0, 12, 2, 0, 1, 7, 0, 1, 4, 2, 1, 16, 2, 3]
private theorem checkC_143 : checkBlk 2301 wC_143 = true := by decide +kernel
private def wC_144 : List ℕ := [10, 0, 3, 7, 4, 1, 7, 2, 5, 0, 0, 3, 0, 1, 1, 0]
private theorem checkC_144 : checkBlk 2317 wC_144 = true := by decide +kernel
private def wC_145 : List ℕ := [0, 6, 2, 0, 1, 2, 0, 1, 16, 2, 1, 0, 2, 3, 0, 1]
private theorem checkC_145 : checkBlk 2333 wC_145 = true := by decide +kernel
private def wC_146 : List ℕ := [3, 2, 1, 5, 0, 3, 6, 4, 1, 12, 0, 5, 5, 4, 1, 6]
private theorem checkC_146 : checkBlk 2349 wC_146 = true := by decide +kernel
private def wC_147 : List ℕ := [2, 4, 5, 0, 0, 5, 8, 0, 1, 0, 2, 1, 4, 1, 3, 2]
private theorem checkC_147 : checkBlk 2365 wC_147 = true := by decide +kernel
private def wC_148 : List ℕ := [5, 3, 0, 3, 6, 7, 0, 14, 2, 6, 1, 9, 2, 21, 17, 8]
private theorem checkC_148 : checkBlk 2381 wC_148 = true := by decide +kernel
private def wC_149 : List ℕ := [3, 4, 0, 14, 0, 0, 1, 0, 1, 1, 0, 0, 3, 2, 1, 1]
private theorem checkC_149 : checkBlk 2397 wC_149 = true := by decide +kernel
private def wC_150 : List ℕ := [2, 0, 6, 0, 3, 1, 8, 1, 5, 2, 0, 3, 9, 3, 1, 7]
private theorem checkC_150 : checkBlk 2413 wC_150 = true := by decide +kernel
private def wC_151 : List ℕ := [2, 14, 4, 4, 3, 4, 5, 5, 4, 0, 11, 10, 5, 1, 0, 2]
private theorem checkC_151 : checkBlk 2429 wC_151 = true := by decide +kernel
private def wC_152 : List ℕ := [6, 0, 1, 3, 2, 1, 11, 0, 3, 6, 7, 1, 5, 2, 0, 6]
private theorem checkC_152 : checkBlk 2445 wC_152 = true := by decide +kernel
private def wC_153 : List ℕ := [7, 0, 1, 8, 2, 1, 0, 2, 3, 7, 1, 3, 0, 0, 13, 0]
private theorem checkC_153 : checkBlk 2461 wC_153 = true := by decide +kernel
private def wC_154 : List ℕ := [1, 1, 0, 1, 11, 2, 0, 3, 2, 0, 1, 9, 2, 1, 0, 0]
private theorem checkC_154 : checkBlk 2477 wC_154 = true := by decide +kernel
private def wC_155 : List ℕ := [3, 0, 1, 1, 2, 1, 11, 2, 0, 3, 4, 0, 1, 4, 0, 1]
private theorem checkC_155 : checkBlk 2493 wC_155 = true := by decide +kernel
private def wC_156 : List ℕ := [0, 2, 1, 0, 0, 3, 2, 1, 1, 0, 0, 5, 4, 1, 1, 2]
private theorem checkC_156 : checkBlk 2509 wC_156 = true := by decide +kernel
private def wC_157 : List ℕ := [2, 5, 0, 3, 3, 7, 1, 6, 0, 4, 5, 8, 0, 5, 2, 6]
private theorem checkC_157 : checkBlk 2525 wC_157 = true := by decide +kernel
private def wC_158 : List ℕ := [1, 4, 2, 13, 7, 0, 3, 0, 4, 1, 0, 1, 5, 2, 1, 3]
private theorem checkC_158 : checkBlk 2541 wC_158 = true := by decide +kernel
private def wC_159 : List ℕ := [0, 0, 6, 9, 0, 1, 2, 0, 1, 7, 0, 1, 8, 2, 1, 7]
private theorem checkC_159 : checkBlk 2557 wC_159 = true := by decide +kernel
private def wC_160 : List ℕ := [2, 3, 10, 4, 3, 4, 6, 5, 0, 5, 6, 0, 1, 21, 2, 1]
private theorem checkC_160 : checkBlk 2573 wC_160 = true := by decide +kernel
private def wC_161 : List ℕ := [11, 2, 0, 5, 0, 3, 1, 9, 0, 5, 2, 7, 1, 0, 2, 6]
private theorem checkC_161 : checkBlk 2589 wC_161 = true := by decide +kernel
private def wC_162 : List ℕ := [7, 0, 3, 2, 8, 1, 4, 0, 6, 4, 5, 1, 8, 2, 12, 9]
private theorem checkC_162 : checkBlk 2605 wC_162 = true := by decide +kernel
private def wC_163 : List ℕ := [0, 3, 0, 0, 1, 0, 1, 1, 2, 1, 3, 2, 3, 3, 7, 3]
private theorem checkC_163 : checkBlk 2621 wC_163 = true := by decide +kernel
private def wC_164 : List ℕ := [6, 0, 6, 5, 8, 1, 6, 0, 7, 5, 0, 0, 11, 2, 1, 1]
private theorem checkC_164 : checkBlk 2637 wC_164 = true := by decide +kernel
private def wC_165 : List ℕ := [2, 2, 5, 0, 3, 3, 0, 1, 15, 0, 1, 11, 2, 1, 6, 2]
private theorem checkC_165 : checkBlk 2653 wC_165 = true := by decide +kernel
private def wC_166 : List ℕ := [0, 6, 8, 3, 1, 0, 2, 11, 4, 1, 3, 2, 0, 5, 0, 3]
private theorem checkC_166 : checkBlk 2669 wC_166 = true := by decide +kernel
private def wC_167 : List ℕ := [1, 4, 1, 13, 2, 5, 3, 4, 3, 6, 9, 5, 11, 0, 4, 13]
private theorem checkC_167 : checkBlk 2685 wC_167 = true := by decide +kernel
private def wC_168 : List ℕ := [0, 1, 5, 0, 1, 12, 0, 1, 11, 2, 0, 12, 2, 0, 1, 0]
private theorem checkC_168 : checkBlk 2701 wC_168 = true := by decide +kernel
private def wC_169 : List ℕ := [0, 1, 18, 1, 1, 2, 0, 3, 9, 0, 1, 0, 0, 1, 4, 0]
private theorem checkC_169 : checkBlk 2717 wC_169 = true := by decide +kernel
private def wC_170 : List ℕ := [1, 2, 2, 1, 4, 2, 3, 20, 4, 3, 0, 4, 5, 0, 0, 5]
private theorem checkC_170 : checkBlk 2733 wC_170 = true := by decide +kernel
private def wC_171 : List ℕ := [0, 1, 1, 2, 1, 11, 2, 3, 3, 0, 0, 5, 0, 1, 1, 2]
private theorem checkC_171 : checkBlk 2749 wC_171 = true := by decide +kernel
private def wC_172 : List ℕ := [1, 5, 0, 0, 3, 7, 0, 1, 0, 2, 1, 4, 1, 3, 2, 5]
private theorem checkC_172 : checkBlk 2765 wC_172 = true := by decide +kernel
private def wC_173 : List ℕ := [3, 7, 3, 12, 17, 0, 11, 4, 0, 1, 4, 0, 1, 0, 2, 1]
private theorem checkC_173 : checkBlk 2781 wC_173 = true := by decide +kernel
private def wC_174 : List ℕ := [4, 0, 3, 2, 4, 1, 0, 2, 5, 8, 1, 3, 2, 13, 11, 7]
private theorem checkC_174 : checkBlk 2797 wC_174 = true := by decide +kernel
private def wC_175 : List ℕ := [3, 6, 7, 4, 6, 8, 0, 5, 7, 4, 1, 4, 2, 5, 0, 0]
private theorem checkC_175 : checkBlk 2813 wC_175 = true := by decide +kernel
private def wC_176 : List ℕ := [3, 10, 0, 1, 0, 0, 1, 0, 0, 1, 2, 1, 1, 0, 2, 3]
private theorem checkC_176 : checkBlk 2829 wC_176 = true := by decide +kernel
private def wC_177 : List ℕ := [9, 1, 3, 2, 0, 13, 8, 0, 1, 0, 2, 1, 4, 0, 3, 2]
private theorem checkC_177 : checkBlk 2845 wC_177 = true := by decide +kernel
private def wC_178 : List ℕ := [4, 1, 0, 2, 5, 0, 1, 3, 2, 1, 5, 2, 3, 6, 10, 0]
private theorem checkC_178 : checkBlk 2861 wC_178 = true := by decide +kernel
private def wC_179 : List ℕ := [6, 0, 0, 1, 7, 0, 1, 2, 2, 1, 7, 2, 3, 7, 7, 3]
private theorem checkC_179 : checkBlk 2877 wC_179 = true := by decide +kernel
private def wC_180 : List ℕ := [4, 11, 6, 4, 0, 6, 0, 5, 1, 9, 0, 6, 2, 4, 1, 0]
private theorem checkC_180 : checkBlk 2893 wC_180 = true := by decide +kernel
private def wC_181 : List ℕ := [2, 5, 0, 1, 3, 0, 1, 5, 2, 0, 11, 2, 0, 1, 8, 2]
private theorem checkC_181 : checkBlk 2909 wC_181 = true := by decide +kernel
private def wC_182 : List ℕ := [1, 8, 0, 3, 0, 7, 1, 0, 0, 12, 2, 0, 1, 0, 2, 1]
private theorem checkC_182 : checkBlk 2925 wC_182 = true := by decide +kernel
private def wC_183 : List ℕ := [0, 0, 3, 2, 1, 1, 0, 0, 6, 20, 1, 1, 2, 2, 5, 0]
private theorem checkC_183 : checkBlk 2941 wC_183 = true := by decide +kernel
private def wC_184 : List ℕ := [3, 3, 0, 1, 5, 2, 1, 6, 2, 3, 5, 4, 0, 5, 0, 4]
private theorem checkC_184 : checkBlk 2957 wC_184 = true := by decide +kernel
private def wC_185 : List ℕ := [1, 16, 1, 5, 0, 4, 3, 9, 1, 5, 2, 0, 13, 4, 3, 1]
private theorem checkC_185 : checkBlk 2973 wC_185 = true := by decide +kernel
private def wC_186 : List ℕ := [4, 2, 12, 7, 5, 3, 7, 7, 13, 0, 4, 22]
private theorem checkC_186 : checkBlk 2989 wC_186 = true := by decide +kernel

end OEIS_A237168_H1

theorem OMA.solution : OMA.R_oeis_a237168_R1.H1 := by
  intro n hn1 hn2
  by_cases h_0_186 : n ≤ 1516
  · by_cases h_0_93 : n ≤ 764
    · by_cases h_0_46 : n ≤ 396
      · by_cases h_0_23 : n ≤ 204
        · by_cases h_0_11 : n ≤ 108
          · by_cases h_0_5 : n ≤ 60
            · by_cases h_0_2 : n ≤ 44
              · by_cases h_0_1 : n ≤ 28
                · have hlen : n - 13 < OEIS_A237168_H1.wC_0.length := by
                    change n - 13 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 13 _ OEIS_A237168_H1.checkC_0 (n - 13) hlen
                  rw [show 13 + (n - 13) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 29 < OEIS_A237168_H1.wC_1.length := by
                    change n - 29 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 29 _ OEIS_A237168_H1.checkC_1 (n - 29) hlen
                  rw [show 29 + (n - 29) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 45 < OEIS_A237168_H1.wC_2.length := by
                  change n - 45 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 45 _ OEIS_A237168_H1.checkC_2 (n - 45) hlen
                rw [show 45 + (n - 45) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
            · by_cases h_3_5 : n ≤ 92
              · by_cases h_3_4 : n ≤ 76
                · have hlen : n - 61 < OEIS_A237168_H1.wC_3.length := by
                    change n - 61 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 61 _ OEIS_A237168_H1.checkC_3 (n - 61) hlen
                  rw [show 61 + (n - 61) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 77 < OEIS_A237168_H1.wC_4.length := by
                    change n - 77 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 77 _ OEIS_A237168_H1.checkC_4 (n - 77) hlen
                  rw [show 77 + (n - 77) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 93 < OEIS_A237168_H1.wC_5.length := by
                  change n - 93 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 93 _ OEIS_A237168_H1.checkC_5 (n - 93) hlen
                rw [show 93 + (n - 93) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
          · by_cases h_6_11 : n ≤ 156
            · by_cases h_6_8 : n ≤ 140
              · by_cases h_6_7 : n ≤ 124
                · have hlen : n - 109 < OEIS_A237168_H1.wC_6.length := by
                    change n - 109 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 109 _ OEIS_A237168_H1.checkC_6 (n - 109) hlen
                  rw [show 109 + (n - 109) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 125 < OEIS_A237168_H1.wC_7.length := by
                    change n - 125 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 125 _ OEIS_A237168_H1.checkC_7 (n - 125) hlen
                  rw [show 125 + (n - 125) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 141 < OEIS_A237168_H1.wC_8.length := by
                  change n - 141 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 141 _ OEIS_A237168_H1.checkC_8 (n - 141) hlen
                rw [show 141 + (n - 141) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
            · by_cases h_9_11 : n ≤ 188
              · by_cases h_9_10 : n ≤ 172
                · have hlen : n - 157 < OEIS_A237168_H1.wC_9.length := by
                    change n - 157 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 157 _ OEIS_A237168_H1.checkC_9 (n - 157) hlen
                  rw [show 157 + (n - 157) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 173 < OEIS_A237168_H1.wC_10.length := by
                    change n - 173 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 173 _ OEIS_A237168_H1.checkC_10 (n - 173) hlen
                  rw [show 173 + (n - 173) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 189 < OEIS_A237168_H1.wC_11.length := by
                  change n - 189 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 189 _ OEIS_A237168_H1.checkC_11 (n - 189) hlen
                rw [show 189 + (n - 189) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
        · by_cases h_12_23 : n ≤ 300
          · by_cases h_12_17 : n ≤ 252
            · by_cases h_12_14 : n ≤ 236
              · by_cases h_12_13 : n ≤ 220
                · have hlen : n - 205 < OEIS_A237168_H1.wC_12.length := by
                    change n - 205 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 205 _ OEIS_A237168_H1.checkC_12 (n - 205) hlen
                  rw [show 205 + (n - 205) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 221 < OEIS_A237168_H1.wC_13.length := by
                    change n - 221 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 221 _ OEIS_A237168_H1.checkC_13 (n - 221) hlen
                  rw [show 221 + (n - 221) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 237 < OEIS_A237168_H1.wC_14.length := by
                  change n - 237 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 237 _ OEIS_A237168_H1.checkC_14 (n - 237) hlen
                rw [show 237 + (n - 237) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
            · by_cases h_15_17 : n ≤ 284
              · by_cases h_15_16 : n ≤ 268
                · have hlen : n - 253 < OEIS_A237168_H1.wC_15.length := by
                    change n - 253 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 253 _ OEIS_A237168_H1.checkC_15 (n - 253) hlen
                  rw [show 253 + (n - 253) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 269 < OEIS_A237168_H1.wC_16.length := by
                    change n - 269 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 269 _ OEIS_A237168_H1.checkC_16 (n - 269) hlen
                  rw [show 269 + (n - 269) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 285 < OEIS_A237168_H1.wC_17.length := by
                  change n - 285 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 285 _ OEIS_A237168_H1.checkC_17 (n - 285) hlen
                rw [show 285 + (n - 285) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
          · by_cases h_18_23 : n ≤ 348
            · by_cases h_18_20 : n ≤ 332
              · by_cases h_18_19 : n ≤ 316
                · have hlen : n - 301 < OEIS_A237168_H1.wC_18.length := by
                    change n - 301 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 301 _ OEIS_A237168_H1.checkC_18 (n - 301) hlen
                  rw [show 301 + (n - 301) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 317 < OEIS_A237168_H1.wC_19.length := by
                    change n - 317 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 317 _ OEIS_A237168_H1.checkC_19 (n - 317) hlen
                  rw [show 317 + (n - 317) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 333 < OEIS_A237168_H1.wC_20.length := by
                  change n - 333 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 333 _ OEIS_A237168_H1.checkC_20 (n - 333) hlen
                rw [show 333 + (n - 333) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
            · by_cases h_21_23 : n ≤ 380
              · by_cases h_21_22 : n ≤ 364
                · have hlen : n - 349 < OEIS_A237168_H1.wC_21.length := by
                    change n - 349 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 349 _ OEIS_A237168_H1.checkC_21 (n - 349) hlen
                  rw [show 349 + (n - 349) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 365 < OEIS_A237168_H1.wC_22.length := by
                    change n - 365 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 365 _ OEIS_A237168_H1.checkC_22 (n - 365) hlen
                  rw [show 365 + (n - 365) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 381 < OEIS_A237168_H1.wC_23.length := by
                  change n - 381 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 381 _ OEIS_A237168_H1.checkC_23 (n - 381) hlen
                rw [show 381 + (n - 381) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
      · by_cases h_24_46 : n ≤ 588
        · by_cases h_24_35 : n ≤ 492
          · by_cases h_24_29 : n ≤ 444
            · by_cases h_24_26 : n ≤ 428
              · by_cases h_24_25 : n ≤ 412
                · have hlen : n - 397 < OEIS_A237168_H1.wC_24.length := by
                    change n - 397 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 397 _ OEIS_A237168_H1.checkC_24 (n - 397) hlen
                  rw [show 397 + (n - 397) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 413 < OEIS_A237168_H1.wC_25.length := by
                    change n - 413 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 413 _ OEIS_A237168_H1.checkC_25 (n - 413) hlen
                  rw [show 413 + (n - 413) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 429 < OEIS_A237168_H1.wC_26.length := by
                  change n - 429 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 429 _ OEIS_A237168_H1.checkC_26 (n - 429) hlen
                rw [show 429 + (n - 429) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
            · by_cases h_27_29 : n ≤ 476
              · by_cases h_27_28 : n ≤ 460
                · have hlen : n - 445 < OEIS_A237168_H1.wC_27.length := by
                    change n - 445 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 445 _ OEIS_A237168_H1.checkC_27 (n - 445) hlen
                  rw [show 445 + (n - 445) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 461 < OEIS_A237168_H1.wC_28.length := by
                    change n - 461 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 461 _ OEIS_A237168_H1.checkC_28 (n - 461) hlen
                  rw [show 461 + (n - 461) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 477 < OEIS_A237168_H1.wC_29.length := by
                  change n - 477 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 477 _ OEIS_A237168_H1.checkC_29 (n - 477) hlen
                rw [show 477 + (n - 477) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
          · by_cases h_30_35 : n ≤ 540
            · by_cases h_30_32 : n ≤ 524
              · by_cases h_30_31 : n ≤ 508
                · have hlen : n - 493 < OEIS_A237168_H1.wC_30.length := by
                    change n - 493 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 493 _ OEIS_A237168_H1.checkC_30 (n - 493) hlen
                  rw [show 493 + (n - 493) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 509 < OEIS_A237168_H1.wC_31.length := by
                    change n - 509 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 509 _ OEIS_A237168_H1.checkC_31 (n - 509) hlen
                  rw [show 509 + (n - 509) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 525 < OEIS_A237168_H1.wC_32.length := by
                  change n - 525 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 525 _ OEIS_A237168_H1.checkC_32 (n - 525) hlen
                rw [show 525 + (n - 525) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
            · by_cases h_33_35 : n ≤ 572
              · by_cases h_33_34 : n ≤ 556
                · have hlen : n - 541 < OEIS_A237168_H1.wC_33.length := by
                    change n - 541 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 541 _ OEIS_A237168_H1.checkC_33 (n - 541) hlen
                  rw [show 541 + (n - 541) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 557 < OEIS_A237168_H1.wC_34.length := by
                    change n - 557 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 557 _ OEIS_A237168_H1.checkC_34 (n - 557) hlen
                  rw [show 557 + (n - 557) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 573 < OEIS_A237168_H1.wC_35.length := by
                  change n - 573 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 573 _ OEIS_A237168_H1.checkC_35 (n - 573) hlen
                rw [show 573 + (n - 573) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
        · by_cases h_36_46 : n ≤ 684
          · by_cases h_36_41 : n ≤ 636
            · by_cases h_36_38 : n ≤ 620
              · by_cases h_36_37 : n ≤ 604
                · have hlen : n - 589 < OEIS_A237168_H1.wC_36.length := by
                    change n - 589 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 589 _ OEIS_A237168_H1.checkC_36 (n - 589) hlen
                  rw [show 589 + (n - 589) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 605 < OEIS_A237168_H1.wC_37.length := by
                    change n - 605 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 605 _ OEIS_A237168_H1.checkC_37 (n - 605) hlen
                  rw [show 605 + (n - 605) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 621 < OEIS_A237168_H1.wC_38.length := by
                  change n - 621 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 621 _ OEIS_A237168_H1.checkC_38 (n - 621) hlen
                rw [show 621 + (n - 621) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
            · by_cases h_39_41 : n ≤ 668
              · by_cases h_39_40 : n ≤ 652
                · have hlen : n - 637 < OEIS_A237168_H1.wC_39.length := by
                    change n - 637 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 637 _ OEIS_A237168_H1.checkC_39 (n - 637) hlen
                  rw [show 637 + (n - 637) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 653 < OEIS_A237168_H1.wC_40.length := by
                    change n - 653 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 653 _ OEIS_A237168_H1.checkC_40 (n - 653) hlen
                  rw [show 653 + (n - 653) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 669 < OEIS_A237168_H1.wC_41.length := by
                  change n - 669 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 669 _ OEIS_A237168_H1.checkC_41 (n - 669) hlen
                rw [show 669 + (n - 669) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
          · by_cases h_42_46 : n ≤ 732
            · by_cases h_42_44 : n ≤ 716
              · by_cases h_42_43 : n ≤ 700
                · have hlen : n - 685 < OEIS_A237168_H1.wC_42.length := by
                    change n - 685 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 685 _ OEIS_A237168_H1.checkC_42 (n - 685) hlen
                  rw [show 685 + (n - 685) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 701 < OEIS_A237168_H1.wC_43.length := by
                    change n - 701 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 701 _ OEIS_A237168_H1.checkC_43 (n - 701) hlen
                  rw [show 701 + (n - 701) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 717 < OEIS_A237168_H1.wC_44.length := by
                  change n - 717 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 717 _ OEIS_A237168_H1.checkC_44 (n - 717) hlen
                rw [show 717 + (n - 717) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
            · by_cases h_45_46 : n ≤ 748
              · have hlen : n - 733 < OEIS_A237168_H1.wC_45.length := by
                  change n - 733 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 733 _ OEIS_A237168_H1.checkC_45 (n - 733) hlen
                rw [show 733 + (n - 733) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 749 < OEIS_A237168_H1.wC_46.length := by
                  change n - 749 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 749 _ OEIS_A237168_H1.checkC_46 (n - 749) hlen
                rw [show 749 + (n - 749) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
    · by_cases h_47_93 : n ≤ 1148
      · by_cases h_47_70 : n ≤ 956
        · by_cases h_47_58 : n ≤ 860
          · by_cases h_47_52 : n ≤ 812
            · by_cases h_47_49 : n ≤ 796
              · by_cases h_47_48 : n ≤ 780
                · have hlen : n - 765 < OEIS_A237168_H1.wC_47.length := by
                    change n - 765 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 765 _ OEIS_A237168_H1.checkC_47 (n - 765) hlen
                  rw [show 765 + (n - 765) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 781 < OEIS_A237168_H1.wC_48.length := by
                    change n - 781 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 781 _ OEIS_A237168_H1.checkC_48 (n - 781) hlen
                  rw [show 781 + (n - 781) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 797 < OEIS_A237168_H1.wC_49.length := by
                  change n - 797 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 797 _ OEIS_A237168_H1.checkC_49 (n - 797) hlen
                rw [show 797 + (n - 797) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
            · by_cases h_50_52 : n ≤ 844
              · by_cases h_50_51 : n ≤ 828
                · have hlen : n - 813 < OEIS_A237168_H1.wC_50.length := by
                    change n - 813 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 813 _ OEIS_A237168_H1.checkC_50 (n - 813) hlen
                  rw [show 813 + (n - 813) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 829 < OEIS_A237168_H1.wC_51.length := by
                    change n - 829 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 829 _ OEIS_A237168_H1.checkC_51 (n - 829) hlen
                  rw [show 829 + (n - 829) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 845 < OEIS_A237168_H1.wC_52.length := by
                  change n - 845 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 845 _ OEIS_A237168_H1.checkC_52 (n - 845) hlen
                rw [show 845 + (n - 845) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
          · by_cases h_53_58 : n ≤ 908
            · by_cases h_53_55 : n ≤ 892
              · by_cases h_53_54 : n ≤ 876
                · have hlen : n - 861 < OEIS_A237168_H1.wC_53.length := by
                    change n - 861 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 861 _ OEIS_A237168_H1.checkC_53 (n - 861) hlen
                  rw [show 861 + (n - 861) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 877 < OEIS_A237168_H1.wC_54.length := by
                    change n - 877 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 877 _ OEIS_A237168_H1.checkC_54 (n - 877) hlen
                  rw [show 877 + (n - 877) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 893 < OEIS_A237168_H1.wC_55.length := by
                  change n - 893 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 893 _ OEIS_A237168_H1.checkC_55 (n - 893) hlen
                rw [show 893 + (n - 893) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
            · by_cases h_56_58 : n ≤ 940
              · by_cases h_56_57 : n ≤ 924
                · have hlen : n - 909 < OEIS_A237168_H1.wC_56.length := by
                    change n - 909 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 909 _ OEIS_A237168_H1.checkC_56 (n - 909) hlen
                  rw [show 909 + (n - 909) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 925 < OEIS_A237168_H1.wC_57.length := by
                    change n - 925 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 925 _ OEIS_A237168_H1.checkC_57 (n - 925) hlen
                  rw [show 925 + (n - 925) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 941 < OEIS_A237168_H1.wC_58.length := by
                  change n - 941 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 941 _ OEIS_A237168_H1.checkC_58 (n - 941) hlen
                rw [show 941 + (n - 941) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
        · by_cases h_59_70 : n ≤ 1052
          · by_cases h_59_64 : n ≤ 1004
            · by_cases h_59_61 : n ≤ 988
              · by_cases h_59_60 : n ≤ 972
                · have hlen : n - 957 < OEIS_A237168_H1.wC_59.length := by
                    change n - 957 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 957 _ OEIS_A237168_H1.checkC_59 (n - 957) hlen
                  rw [show 957 + (n - 957) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 973 < OEIS_A237168_H1.wC_60.length := by
                    change n - 973 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 973 _ OEIS_A237168_H1.checkC_60 (n - 973) hlen
                  rw [show 973 + (n - 973) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 989 < OEIS_A237168_H1.wC_61.length := by
                  change n - 989 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 989 _ OEIS_A237168_H1.checkC_61 (n - 989) hlen
                rw [show 989 + (n - 989) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
            · by_cases h_62_64 : n ≤ 1036
              · by_cases h_62_63 : n ≤ 1020
                · have hlen : n - 1005 < OEIS_A237168_H1.wC_62.length := by
                    change n - 1005 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1005 _ OEIS_A237168_H1.checkC_62 (n - 1005) hlen
                  rw [show 1005 + (n - 1005) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 1021 < OEIS_A237168_H1.wC_63.length := by
                    change n - 1021 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1021 _ OEIS_A237168_H1.checkC_63 (n - 1021) hlen
                  rw [show 1021 + (n - 1021) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 1037 < OEIS_A237168_H1.wC_64.length := by
                  change n - 1037 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 1037 _ OEIS_A237168_H1.checkC_64 (n - 1037) hlen
                rw [show 1037 + (n - 1037) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
          · by_cases h_65_70 : n ≤ 1100
            · by_cases h_65_67 : n ≤ 1084
              · by_cases h_65_66 : n ≤ 1068
                · have hlen : n - 1053 < OEIS_A237168_H1.wC_65.length := by
                    change n - 1053 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1053 _ OEIS_A237168_H1.checkC_65 (n - 1053) hlen
                  rw [show 1053 + (n - 1053) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 1069 < OEIS_A237168_H1.wC_66.length := by
                    change n - 1069 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1069 _ OEIS_A237168_H1.checkC_66 (n - 1069) hlen
                  rw [show 1069 + (n - 1069) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 1085 < OEIS_A237168_H1.wC_67.length := by
                  change n - 1085 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 1085 _ OEIS_A237168_H1.checkC_67 (n - 1085) hlen
                rw [show 1085 + (n - 1085) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
            · by_cases h_68_70 : n ≤ 1132
              · by_cases h_68_69 : n ≤ 1116
                · have hlen : n - 1101 < OEIS_A237168_H1.wC_68.length := by
                    change n - 1101 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1101 _ OEIS_A237168_H1.checkC_68 (n - 1101) hlen
                  rw [show 1101 + (n - 1101) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 1117 < OEIS_A237168_H1.wC_69.length := by
                    change n - 1117 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1117 _ OEIS_A237168_H1.checkC_69 (n - 1117) hlen
                  rw [show 1117 + (n - 1117) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 1133 < OEIS_A237168_H1.wC_70.length := by
                  change n - 1133 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 1133 _ OEIS_A237168_H1.checkC_70 (n - 1133) hlen
                rw [show 1133 + (n - 1133) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
      · by_cases h_71_93 : n ≤ 1340
        · by_cases h_71_82 : n ≤ 1244
          · by_cases h_71_76 : n ≤ 1196
            · by_cases h_71_73 : n ≤ 1180
              · by_cases h_71_72 : n ≤ 1164
                · have hlen : n - 1149 < OEIS_A237168_H1.wC_71.length := by
                    change n - 1149 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1149 _ OEIS_A237168_H1.checkC_71 (n - 1149) hlen
                  rw [show 1149 + (n - 1149) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 1165 < OEIS_A237168_H1.wC_72.length := by
                    change n - 1165 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1165 _ OEIS_A237168_H1.checkC_72 (n - 1165) hlen
                  rw [show 1165 + (n - 1165) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 1181 < OEIS_A237168_H1.wC_73.length := by
                  change n - 1181 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 1181 _ OEIS_A237168_H1.checkC_73 (n - 1181) hlen
                rw [show 1181 + (n - 1181) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
            · by_cases h_74_76 : n ≤ 1228
              · by_cases h_74_75 : n ≤ 1212
                · have hlen : n - 1197 < OEIS_A237168_H1.wC_74.length := by
                    change n - 1197 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1197 _ OEIS_A237168_H1.checkC_74 (n - 1197) hlen
                  rw [show 1197 + (n - 1197) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 1213 < OEIS_A237168_H1.wC_75.length := by
                    change n - 1213 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1213 _ OEIS_A237168_H1.checkC_75 (n - 1213) hlen
                  rw [show 1213 + (n - 1213) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 1229 < OEIS_A237168_H1.wC_76.length := by
                  change n - 1229 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 1229 _ OEIS_A237168_H1.checkC_76 (n - 1229) hlen
                rw [show 1229 + (n - 1229) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
          · by_cases h_77_82 : n ≤ 1292
            · by_cases h_77_79 : n ≤ 1276
              · by_cases h_77_78 : n ≤ 1260
                · have hlen : n - 1245 < OEIS_A237168_H1.wC_77.length := by
                    change n - 1245 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1245 _ OEIS_A237168_H1.checkC_77 (n - 1245) hlen
                  rw [show 1245 + (n - 1245) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 1261 < OEIS_A237168_H1.wC_78.length := by
                    change n - 1261 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1261 _ OEIS_A237168_H1.checkC_78 (n - 1261) hlen
                  rw [show 1261 + (n - 1261) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 1277 < OEIS_A237168_H1.wC_79.length := by
                  change n - 1277 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 1277 _ OEIS_A237168_H1.checkC_79 (n - 1277) hlen
                rw [show 1277 + (n - 1277) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
            · by_cases h_80_82 : n ≤ 1324
              · by_cases h_80_81 : n ≤ 1308
                · have hlen : n - 1293 < OEIS_A237168_H1.wC_80.length := by
                    change n - 1293 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1293 _ OEIS_A237168_H1.checkC_80 (n - 1293) hlen
                  rw [show 1293 + (n - 1293) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 1309 < OEIS_A237168_H1.wC_81.length := by
                    change n - 1309 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1309 _ OEIS_A237168_H1.checkC_81 (n - 1309) hlen
                  rw [show 1309 + (n - 1309) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 1325 < OEIS_A237168_H1.wC_82.length := by
                  change n - 1325 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 1325 _ OEIS_A237168_H1.checkC_82 (n - 1325) hlen
                rw [show 1325 + (n - 1325) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
        · by_cases h_83_93 : n ≤ 1436
          · by_cases h_83_88 : n ≤ 1388
            · by_cases h_83_85 : n ≤ 1372
              · by_cases h_83_84 : n ≤ 1356
                · have hlen : n - 1341 < OEIS_A237168_H1.wC_83.length := by
                    change n - 1341 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1341 _ OEIS_A237168_H1.checkC_83 (n - 1341) hlen
                  rw [show 1341 + (n - 1341) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 1357 < OEIS_A237168_H1.wC_84.length := by
                    change n - 1357 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1357 _ OEIS_A237168_H1.checkC_84 (n - 1357) hlen
                  rw [show 1357 + (n - 1357) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 1373 < OEIS_A237168_H1.wC_85.length := by
                  change n - 1373 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 1373 _ OEIS_A237168_H1.checkC_85 (n - 1373) hlen
                rw [show 1373 + (n - 1373) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
            · by_cases h_86_88 : n ≤ 1420
              · by_cases h_86_87 : n ≤ 1404
                · have hlen : n - 1389 < OEIS_A237168_H1.wC_86.length := by
                    change n - 1389 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1389 _ OEIS_A237168_H1.checkC_86 (n - 1389) hlen
                  rw [show 1389 + (n - 1389) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 1405 < OEIS_A237168_H1.wC_87.length := by
                    change n - 1405 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1405 _ OEIS_A237168_H1.checkC_87 (n - 1405) hlen
                  rw [show 1405 + (n - 1405) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 1421 < OEIS_A237168_H1.wC_88.length := by
                  change n - 1421 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 1421 _ OEIS_A237168_H1.checkC_88 (n - 1421) hlen
                rw [show 1421 + (n - 1421) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
          · by_cases h_89_93 : n ≤ 1484
            · by_cases h_89_91 : n ≤ 1468
              · by_cases h_89_90 : n ≤ 1452
                · have hlen : n - 1437 < OEIS_A237168_H1.wC_89.length := by
                    change n - 1437 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1437 _ OEIS_A237168_H1.checkC_89 (n - 1437) hlen
                  rw [show 1437 + (n - 1437) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 1453 < OEIS_A237168_H1.wC_90.length := by
                    change n - 1453 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1453 _ OEIS_A237168_H1.checkC_90 (n - 1453) hlen
                  rw [show 1453 + (n - 1453) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 1469 < OEIS_A237168_H1.wC_91.length := by
                  change n - 1469 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 1469 _ OEIS_A237168_H1.checkC_91 (n - 1469) hlen
                rw [show 1469 + (n - 1469) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
            · by_cases h_92_93 : n ≤ 1500
              · have hlen : n - 1485 < OEIS_A237168_H1.wC_92.length := by
                  change n - 1485 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 1485 _ OEIS_A237168_H1.checkC_92 (n - 1485) hlen
                rw [show 1485 + (n - 1485) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 1501 < OEIS_A237168_H1.wC_93.length := by
                  change n - 1501 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 1501 _ OEIS_A237168_H1.checkC_93 (n - 1501) hlen
                rw [show 1501 + (n - 1501) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
  · by_cases h_94_186 : n ≤ 2268
    · by_cases h_94_140 : n ≤ 1900
      · by_cases h_94_117 : n ≤ 1708
        · by_cases h_94_105 : n ≤ 1612
          · by_cases h_94_99 : n ≤ 1564
            · by_cases h_94_96 : n ≤ 1548
              · by_cases h_94_95 : n ≤ 1532
                · have hlen : n - 1517 < OEIS_A237168_H1.wC_94.length := by
                    change n - 1517 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1517 _ OEIS_A237168_H1.checkC_94 (n - 1517) hlen
                  rw [show 1517 + (n - 1517) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 1533 < OEIS_A237168_H1.wC_95.length := by
                    change n - 1533 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1533 _ OEIS_A237168_H1.checkC_95 (n - 1533) hlen
                  rw [show 1533 + (n - 1533) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 1549 < OEIS_A237168_H1.wC_96.length := by
                  change n - 1549 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 1549 _ OEIS_A237168_H1.checkC_96 (n - 1549) hlen
                rw [show 1549 + (n - 1549) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
            · by_cases h_97_99 : n ≤ 1596
              · by_cases h_97_98 : n ≤ 1580
                · have hlen : n - 1565 < OEIS_A237168_H1.wC_97.length := by
                    change n - 1565 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1565 _ OEIS_A237168_H1.checkC_97 (n - 1565) hlen
                  rw [show 1565 + (n - 1565) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 1581 < OEIS_A237168_H1.wC_98.length := by
                    change n - 1581 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1581 _ OEIS_A237168_H1.checkC_98 (n - 1581) hlen
                  rw [show 1581 + (n - 1581) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 1597 < OEIS_A237168_H1.wC_99.length := by
                  change n - 1597 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 1597 _ OEIS_A237168_H1.checkC_99 (n - 1597) hlen
                rw [show 1597 + (n - 1597) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
          · by_cases h_100_105 : n ≤ 1660
            · by_cases h_100_102 : n ≤ 1644
              · by_cases h_100_101 : n ≤ 1628
                · have hlen : n - 1613 < OEIS_A237168_H1.wC_100.length := by
                    change n - 1613 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1613 _ OEIS_A237168_H1.checkC_100 (n - 1613) hlen
                  rw [show 1613 + (n - 1613) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 1629 < OEIS_A237168_H1.wC_101.length := by
                    change n - 1629 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1629 _ OEIS_A237168_H1.checkC_101 (n - 1629) hlen
                  rw [show 1629 + (n - 1629) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 1645 < OEIS_A237168_H1.wC_102.length := by
                  change n - 1645 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 1645 _ OEIS_A237168_H1.checkC_102 (n - 1645) hlen
                rw [show 1645 + (n - 1645) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
            · by_cases h_103_105 : n ≤ 1692
              · by_cases h_103_104 : n ≤ 1676
                · have hlen : n - 1661 < OEIS_A237168_H1.wC_103.length := by
                    change n - 1661 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1661 _ OEIS_A237168_H1.checkC_103 (n - 1661) hlen
                  rw [show 1661 + (n - 1661) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 1677 < OEIS_A237168_H1.wC_104.length := by
                    change n - 1677 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1677 _ OEIS_A237168_H1.checkC_104 (n - 1677) hlen
                  rw [show 1677 + (n - 1677) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 1693 < OEIS_A237168_H1.wC_105.length := by
                  change n - 1693 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 1693 _ OEIS_A237168_H1.checkC_105 (n - 1693) hlen
                rw [show 1693 + (n - 1693) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
        · by_cases h_106_117 : n ≤ 1804
          · by_cases h_106_111 : n ≤ 1756
            · by_cases h_106_108 : n ≤ 1740
              · by_cases h_106_107 : n ≤ 1724
                · have hlen : n - 1709 < OEIS_A237168_H1.wC_106.length := by
                    change n - 1709 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1709 _ OEIS_A237168_H1.checkC_106 (n - 1709) hlen
                  rw [show 1709 + (n - 1709) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 1725 < OEIS_A237168_H1.wC_107.length := by
                    change n - 1725 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1725 _ OEIS_A237168_H1.checkC_107 (n - 1725) hlen
                  rw [show 1725 + (n - 1725) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 1741 < OEIS_A237168_H1.wC_108.length := by
                  change n - 1741 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 1741 _ OEIS_A237168_H1.checkC_108 (n - 1741) hlen
                rw [show 1741 + (n - 1741) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
            · by_cases h_109_111 : n ≤ 1788
              · by_cases h_109_110 : n ≤ 1772
                · have hlen : n - 1757 < OEIS_A237168_H1.wC_109.length := by
                    change n - 1757 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1757 _ OEIS_A237168_H1.checkC_109 (n - 1757) hlen
                  rw [show 1757 + (n - 1757) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 1773 < OEIS_A237168_H1.wC_110.length := by
                    change n - 1773 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1773 _ OEIS_A237168_H1.checkC_110 (n - 1773) hlen
                  rw [show 1773 + (n - 1773) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 1789 < OEIS_A237168_H1.wC_111.length := by
                  change n - 1789 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 1789 _ OEIS_A237168_H1.checkC_111 (n - 1789) hlen
                rw [show 1789 + (n - 1789) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
          · by_cases h_112_117 : n ≤ 1852
            · by_cases h_112_114 : n ≤ 1836
              · by_cases h_112_113 : n ≤ 1820
                · have hlen : n - 1805 < OEIS_A237168_H1.wC_112.length := by
                    change n - 1805 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1805 _ OEIS_A237168_H1.checkC_112 (n - 1805) hlen
                  rw [show 1805 + (n - 1805) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 1821 < OEIS_A237168_H1.wC_113.length := by
                    change n - 1821 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1821 _ OEIS_A237168_H1.checkC_113 (n - 1821) hlen
                  rw [show 1821 + (n - 1821) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 1837 < OEIS_A237168_H1.wC_114.length := by
                  change n - 1837 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 1837 _ OEIS_A237168_H1.checkC_114 (n - 1837) hlen
                rw [show 1837 + (n - 1837) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
            · by_cases h_115_117 : n ≤ 1884
              · by_cases h_115_116 : n ≤ 1868
                · have hlen : n - 1853 < OEIS_A237168_H1.wC_115.length := by
                    change n - 1853 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1853 _ OEIS_A237168_H1.checkC_115 (n - 1853) hlen
                  rw [show 1853 + (n - 1853) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 1869 < OEIS_A237168_H1.wC_116.length := by
                    change n - 1869 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1869 _ OEIS_A237168_H1.checkC_116 (n - 1869) hlen
                  rw [show 1869 + (n - 1869) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 1885 < OEIS_A237168_H1.wC_117.length := by
                  change n - 1885 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 1885 _ OEIS_A237168_H1.checkC_117 (n - 1885) hlen
                rw [show 1885 + (n - 1885) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
      · by_cases h_118_140 : n ≤ 2092
        · by_cases h_118_129 : n ≤ 1996
          · by_cases h_118_123 : n ≤ 1948
            · by_cases h_118_120 : n ≤ 1932
              · by_cases h_118_119 : n ≤ 1916
                · have hlen : n - 1901 < OEIS_A237168_H1.wC_118.length := by
                    change n - 1901 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1901 _ OEIS_A237168_H1.checkC_118 (n - 1901) hlen
                  rw [show 1901 + (n - 1901) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 1917 < OEIS_A237168_H1.wC_119.length := by
                    change n - 1917 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1917 _ OEIS_A237168_H1.checkC_119 (n - 1917) hlen
                  rw [show 1917 + (n - 1917) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 1933 < OEIS_A237168_H1.wC_120.length := by
                  change n - 1933 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 1933 _ OEIS_A237168_H1.checkC_120 (n - 1933) hlen
                rw [show 1933 + (n - 1933) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
            · by_cases h_121_123 : n ≤ 1980
              · by_cases h_121_122 : n ≤ 1964
                · have hlen : n - 1949 < OEIS_A237168_H1.wC_121.length := by
                    change n - 1949 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1949 _ OEIS_A237168_H1.checkC_121 (n - 1949) hlen
                  rw [show 1949 + (n - 1949) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 1965 < OEIS_A237168_H1.wC_122.length := by
                    change n - 1965 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1965 _ OEIS_A237168_H1.checkC_122 (n - 1965) hlen
                  rw [show 1965 + (n - 1965) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 1981 < OEIS_A237168_H1.wC_123.length := by
                  change n - 1981 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 1981 _ OEIS_A237168_H1.checkC_123 (n - 1981) hlen
                rw [show 1981 + (n - 1981) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
          · by_cases h_124_129 : n ≤ 2044
            · by_cases h_124_126 : n ≤ 2028
              · by_cases h_124_125 : n ≤ 2012
                · have hlen : n - 1997 < OEIS_A237168_H1.wC_124.length := by
                    change n - 1997 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 1997 _ OEIS_A237168_H1.checkC_124 (n - 1997) hlen
                  rw [show 1997 + (n - 1997) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 2013 < OEIS_A237168_H1.wC_125.length := by
                    change n - 2013 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2013 _ OEIS_A237168_H1.checkC_125 (n - 2013) hlen
                  rw [show 2013 + (n - 2013) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 2029 < OEIS_A237168_H1.wC_126.length := by
                  change n - 2029 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 2029 _ OEIS_A237168_H1.checkC_126 (n - 2029) hlen
                rw [show 2029 + (n - 2029) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
            · by_cases h_127_129 : n ≤ 2076
              · by_cases h_127_128 : n ≤ 2060
                · have hlen : n - 2045 < OEIS_A237168_H1.wC_127.length := by
                    change n - 2045 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2045 _ OEIS_A237168_H1.checkC_127 (n - 2045) hlen
                  rw [show 2045 + (n - 2045) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 2061 < OEIS_A237168_H1.wC_128.length := by
                    change n - 2061 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2061 _ OEIS_A237168_H1.checkC_128 (n - 2061) hlen
                  rw [show 2061 + (n - 2061) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 2077 < OEIS_A237168_H1.wC_129.length := by
                  change n - 2077 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 2077 _ OEIS_A237168_H1.checkC_129 (n - 2077) hlen
                rw [show 2077 + (n - 2077) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
        · by_cases h_130_140 : n ≤ 2188
          · by_cases h_130_135 : n ≤ 2140
            · by_cases h_130_132 : n ≤ 2124
              · by_cases h_130_131 : n ≤ 2108
                · have hlen : n - 2093 < OEIS_A237168_H1.wC_130.length := by
                    change n - 2093 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2093 _ OEIS_A237168_H1.checkC_130 (n - 2093) hlen
                  rw [show 2093 + (n - 2093) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 2109 < OEIS_A237168_H1.wC_131.length := by
                    change n - 2109 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2109 _ OEIS_A237168_H1.checkC_131 (n - 2109) hlen
                  rw [show 2109 + (n - 2109) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 2125 < OEIS_A237168_H1.wC_132.length := by
                  change n - 2125 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 2125 _ OEIS_A237168_H1.checkC_132 (n - 2125) hlen
                rw [show 2125 + (n - 2125) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
            · by_cases h_133_135 : n ≤ 2172
              · by_cases h_133_134 : n ≤ 2156
                · have hlen : n - 2141 < OEIS_A237168_H1.wC_133.length := by
                    change n - 2141 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2141 _ OEIS_A237168_H1.checkC_133 (n - 2141) hlen
                  rw [show 2141 + (n - 2141) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 2157 < OEIS_A237168_H1.wC_134.length := by
                    change n - 2157 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2157 _ OEIS_A237168_H1.checkC_134 (n - 2157) hlen
                  rw [show 2157 + (n - 2157) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 2173 < OEIS_A237168_H1.wC_135.length := by
                  change n - 2173 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 2173 _ OEIS_A237168_H1.checkC_135 (n - 2173) hlen
                rw [show 2173 + (n - 2173) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
          · by_cases h_136_140 : n ≤ 2236
            · by_cases h_136_138 : n ≤ 2220
              · by_cases h_136_137 : n ≤ 2204
                · have hlen : n - 2189 < OEIS_A237168_H1.wC_136.length := by
                    change n - 2189 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2189 _ OEIS_A237168_H1.checkC_136 (n - 2189) hlen
                  rw [show 2189 + (n - 2189) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 2205 < OEIS_A237168_H1.wC_137.length := by
                    change n - 2205 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2205 _ OEIS_A237168_H1.checkC_137 (n - 2205) hlen
                  rw [show 2205 + (n - 2205) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 2221 < OEIS_A237168_H1.wC_138.length := by
                  change n - 2221 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 2221 _ OEIS_A237168_H1.checkC_138 (n - 2221) hlen
                rw [show 2221 + (n - 2221) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
            · by_cases h_139_140 : n ≤ 2252
              · have hlen : n - 2237 < OEIS_A237168_H1.wC_139.length := by
                  change n - 2237 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 2237 _ OEIS_A237168_H1.checkC_139 (n - 2237) hlen
                rw [show 2237 + (n - 2237) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 2253 < OEIS_A237168_H1.wC_140.length := by
                  change n - 2253 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 2253 _ OEIS_A237168_H1.checkC_140 (n - 2253) hlen
                rw [show 2253 + (n - 2253) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
    · by_cases h_141_186 : n ≤ 2636
      · by_cases h_141_163 : n ≤ 2460
        · by_cases h_141_152 : n ≤ 2364
          · by_cases h_141_146 : n ≤ 2316
            · by_cases h_141_143 : n ≤ 2300
              · by_cases h_141_142 : n ≤ 2284
                · have hlen : n - 2269 < OEIS_A237168_H1.wC_141.length := by
                    change n - 2269 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2269 _ OEIS_A237168_H1.checkC_141 (n - 2269) hlen
                  rw [show 2269 + (n - 2269) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 2285 < OEIS_A237168_H1.wC_142.length := by
                    change n - 2285 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2285 _ OEIS_A237168_H1.checkC_142 (n - 2285) hlen
                  rw [show 2285 + (n - 2285) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 2301 < OEIS_A237168_H1.wC_143.length := by
                  change n - 2301 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 2301 _ OEIS_A237168_H1.checkC_143 (n - 2301) hlen
                rw [show 2301 + (n - 2301) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
            · by_cases h_144_146 : n ≤ 2348
              · by_cases h_144_145 : n ≤ 2332
                · have hlen : n - 2317 < OEIS_A237168_H1.wC_144.length := by
                    change n - 2317 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2317 _ OEIS_A237168_H1.checkC_144 (n - 2317) hlen
                  rw [show 2317 + (n - 2317) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 2333 < OEIS_A237168_H1.wC_145.length := by
                    change n - 2333 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2333 _ OEIS_A237168_H1.checkC_145 (n - 2333) hlen
                  rw [show 2333 + (n - 2333) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 2349 < OEIS_A237168_H1.wC_146.length := by
                  change n - 2349 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 2349 _ OEIS_A237168_H1.checkC_146 (n - 2349) hlen
                rw [show 2349 + (n - 2349) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
          · by_cases h_147_152 : n ≤ 2412
            · by_cases h_147_149 : n ≤ 2396
              · by_cases h_147_148 : n ≤ 2380
                · have hlen : n - 2365 < OEIS_A237168_H1.wC_147.length := by
                    change n - 2365 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2365 _ OEIS_A237168_H1.checkC_147 (n - 2365) hlen
                  rw [show 2365 + (n - 2365) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 2381 < OEIS_A237168_H1.wC_148.length := by
                    change n - 2381 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2381 _ OEIS_A237168_H1.checkC_148 (n - 2381) hlen
                  rw [show 2381 + (n - 2381) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 2397 < OEIS_A237168_H1.wC_149.length := by
                  change n - 2397 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 2397 _ OEIS_A237168_H1.checkC_149 (n - 2397) hlen
                rw [show 2397 + (n - 2397) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
            · by_cases h_150_152 : n ≤ 2444
              · by_cases h_150_151 : n ≤ 2428
                · have hlen : n - 2413 < OEIS_A237168_H1.wC_150.length := by
                    change n - 2413 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2413 _ OEIS_A237168_H1.checkC_150 (n - 2413) hlen
                  rw [show 2413 + (n - 2413) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 2429 < OEIS_A237168_H1.wC_151.length := by
                    change n - 2429 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2429 _ OEIS_A237168_H1.checkC_151 (n - 2429) hlen
                  rw [show 2429 + (n - 2429) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 2445 < OEIS_A237168_H1.wC_152.length := by
                  change n - 2445 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 2445 _ OEIS_A237168_H1.checkC_152 (n - 2445) hlen
                rw [show 2445 + (n - 2445) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
        · by_cases h_153_163 : n ≤ 2556
          · by_cases h_153_158 : n ≤ 2508
            · by_cases h_153_155 : n ≤ 2492
              · by_cases h_153_154 : n ≤ 2476
                · have hlen : n - 2461 < OEIS_A237168_H1.wC_153.length := by
                    change n - 2461 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2461 _ OEIS_A237168_H1.checkC_153 (n - 2461) hlen
                  rw [show 2461 + (n - 2461) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 2477 < OEIS_A237168_H1.wC_154.length := by
                    change n - 2477 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2477 _ OEIS_A237168_H1.checkC_154 (n - 2477) hlen
                  rw [show 2477 + (n - 2477) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 2493 < OEIS_A237168_H1.wC_155.length := by
                  change n - 2493 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 2493 _ OEIS_A237168_H1.checkC_155 (n - 2493) hlen
                rw [show 2493 + (n - 2493) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
            · by_cases h_156_158 : n ≤ 2540
              · by_cases h_156_157 : n ≤ 2524
                · have hlen : n - 2509 < OEIS_A237168_H1.wC_156.length := by
                    change n - 2509 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2509 _ OEIS_A237168_H1.checkC_156 (n - 2509) hlen
                  rw [show 2509 + (n - 2509) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 2525 < OEIS_A237168_H1.wC_157.length := by
                    change n - 2525 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2525 _ OEIS_A237168_H1.checkC_157 (n - 2525) hlen
                  rw [show 2525 + (n - 2525) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 2541 < OEIS_A237168_H1.wC_158.length := by
                  change n - 2541 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 2541 _ OEIS_A237168_H1.checkC_158 (n - 2541) hlen
                rw [show 2541 + (n - 2541) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
          · by_cases h_159_163 : n ≤ 2604
            · by_cases h_159_161 : n ≤ 2588
              · by_cases h_159_160 : n ≤ 2572
                · have hlen : n - 2557 < OEIS_A237168_H1.wC_159.length := by
                    change n - 2557 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2557 _ OEIS_A237168_H1.checkC_159 (n - 2557) hlen
                  rw [show 2557 + (n - 2557) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 2573 < OEIS_A237168_H1.wC_160.length := by
                    change n - 2573 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2573 _ OEIS_A237168_H1.checkC_160 (n - 2573) hlen
                  rw [show 2573 + (n - 2573) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 2589 < OEIS_A237168_H1.wC_161.length := by
                  change n - 2589 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 2589 _ OEIS_A237168_H1.checkC_161 (n - 2589) hlen
                rw [show 2589 + (n - 2589) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
            · by_cases h_162_163 : n ≤ 2620
              · have hlen : n - 2605 < OEIS_A237168_H1.wC_162.length := by
                  change n - 2605 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 2605 _ OEIS_A237168_H1.checkC_162 (n - 2605) hlen
                rw [show 2605 + (n - 2605) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 2621 < OEIS_A237168_H1.wC_163.length := by
                  change n - 2621 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 2621 _ OEIS_A237168_H1.checkC_163 (n - 2621) hlen
                rw [show 2621 + (n - 2621) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
      · by_cases h_164_186 : n ≤ 2828
        · by_cases h_164_175 : n ≤ 2732
          · by_cases h_164_169 : n ≤ 2684
            · by_cases h_164_166 : n ≤ 2668
              · by_cases h_164_165 : n ≤ 2652
                · have hlen : n - 2637 < OEIS_A237168_H1.wC_164.length := by
                    change n - 2637 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2637 _ OEIS_A237168_H1.checkC_164 (n - 2637) hlen
                  rw [show 2637 + (n - 2637) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 2653 < OEIS_A237168_H1.wC_165.length := by
                    change n - 2653 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2653 _ OEIS_A237168_H1.checkC_165 (n - 2653) hlen
                  rw [show 2653 + (n - 2653) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 2669 < OEIS_A237168_H1.wC_166.length := by
                  change n - 2669 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 2669 _ OEIS_A237168_H1.checkC_166 (n - 2669) hlen
                rw [show 2669 + (n - 2669) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
            · by_cases h_167_169 : n ≤ 2716
              · by_cases h_167_168 : n ≤ 2700
                · have hlen : n - 2685 < OEIS_A237168_H1.wC_167.length := by
                    change n - 2685 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2685 _ OEIS_A237168_H1.checkC_167 (n - 2685) hlen
                  rw [show 2685 + (n - 2685) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 2701 < OEIS_A237168_H1.wC_168.length := by
                    change n - 2701 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2701 _ OEIS_A237168_H1.checkC_168 (n - 2701) hlen
                  rw [show 2701 + (n - 2701) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 2717 < OEIS_A237168_H1.wC_169.length := by
                  change n - 2717 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 2717 _ OEIS_A237168_H1.checkC_169 (n - 2717) hlen
                rw [show 2717 + (n - 2717) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
          · by_cases h_170_175 : n ≤ 2780
            · by_cases h_170_172 : n ≤ 2764
              · by_cases h_170_171 : n ≤ 2748
                · have hlen : n - 2733 < OEIS_A237168_H1.wC_170.length := by
                    change n - 2733 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2733 _ OEIS_A237168_H1.checkC_170 (n - 2733) hlen
                  rw [show 2733 + (n - 2733) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 2749 < OEIS_A237168_H1.wC_171.length := by
                    change n - 2749 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2749 _ OEIS_A237168_H1.checkC_171 (n - 2749) hlen
                  rw [show 2749 + (n - 2749) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 2765 < OEIS_A237168_H1.wC_172.length := by
                  change n - 2765 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 2765 _ OEIS_A237168_H1.checkC_172 (n - 2765) hlen
                rw [show 2765 + (n - 2765) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
            · by_cases h_173_175 : n ≤ 2812
              · by_cases h_173_174 : n ≤ 2796
                · have hlen : n - 2781 < OEIS_A237168_H1.wC_173.length := by
                    change n - 2781 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2781 _ OEIS_A237168_H1.checkC_173 (n - 2781) hlen
                  rw [show 2781 + (n - 2781) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 2797 < OEIS_A237168_H1.wC_174.length := by
                    change n - 2797 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2797 _ OEIS_A237168_H1.checkC_174 (n - 2797) hlen
                  rw [show 2797 + (n - 2797) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 2813 < OEIS_A237168_H1.wC_175.length := by
                  change n - 2813 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 2813 _ OEIS_A237168_H1.checkC_175 (n - 2813) hlen
                rw [show 2813 + (n - 2813) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
        · by_cases h_176_186 : n ≤ 2924
          · by_cases h_176_181 : n ≤ 2876
            · by_cases h_176_178 : n ≤ 2860
              · by_cases h_176_177 : n ≤ 2844
                · have hlen : n - 2829 < OEIS_A237168_H1.wC_176.length := by
                    change n - 2829 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2829 _ OEIS_A237168_H1.checkC_176 (n - 2829) hlen
                  rw [show 2829 + (n - 2829) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 2845 < OEIS_A237168_H1.wC_177.length := by
                    change n - 2845 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2845 _ OEIS_A237168_H1.checkC_177 (n - 2845) hlen
                  rw [show 2845 + (n - 2845) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 2861 < OEIS_A237168_H1.wC_178.length := by
                  change n - 2861 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 2861 _ OEIS_A237168_H1.checkC_178 (n - 2861) hlen
                rw [show 2861 + (n - 2861) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
            · by_cases h_179_181 : n ≤ 2908
              · by_cases h_179_180 : n ≤ 2892
                · have hlen : n - 2877 < OEIS_A237168_H1.wC_179.length := by
                    change n - 2877 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2877 _ OEIS_A237168_H1.checkC_179 (n - 2877) hlen
                  rw [show 2877 + (n - 2877) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 2893 < OEIS_A237168_H1.wC_180.length := by
                    change n - 2893 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2893 _ OEIS_A237168_H1.checkC_180 (n - 2893) hlen
                  rw [show 2893 + (n - 2893) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 2909 < OEIS_A237168_H1.wC_181.length := by
                  change n - 2909 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 2909 _ OEIS_A237168_H1.checkC_181 (n - 2909) hlen
                rw [show 2909 + (n - 2909) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
          · by_cases h_182_186 : n ≤ 2972
            · by_cases h_182_184 : n ≤ 2956
              · by_cases h_182_183 : n ≤ 2940
                · have hlen : n - 2925 < OEIS_A237168_H1.wC_182.length := by
                    change n - 2925 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2925 _ OEIS_A237168_H1.checkC_182 (n - 2925) hlen
                  rw [show 2925 + (n - 2925) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
                · have hlen : n - 2941 < OEIS_A237168_H1.wC_183.length := by
                    change n - 2941 < 16; omega
                  have hchk := OEIS_A237168_H1.checkBlk_sound 2941 _ OEIS_A237168_H1.checkC_183 (n - 2941) hlen
                  rw [show 2941 + (n - 2941) = n by omega] at hchk
                  exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 2957 < OEIS_A237168_H1.wC_184.length := by
                  change n - 2957 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 2957 _ OEIS_A237168_H1.checkC_184 (n - 2957) hlen
                rw [show 2957 + (n - 2957) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
            · by_cases h_185_186 : n ≤ 2988
              · have hlen : n - 2973 < OEIS_A237168_H1.wC_185.length := by
                  change n - 2973 < 16; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 2973 _ OEIS_A237168_H1.checkC_185 (n - 2973) hlen
                rw [show 2973 + (n - 2973) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
              · have hlen : n - 2989 < OEIS_A237168_H1.wC_186.length := by
                  change n - 2989 < 12; omega
                have hchk := OEIS_A237168_H1.checkBlk_sound 2989 _ OEIS_A237168_H1.checkC_186 (n - 2989) hlen
                rw [show 2989 + (n - 2989) = n by omega] at hchk
                exact OEIS_A237168_H1.checkWit_sound hchk
