import OMAReductions.R_oeis_a083139_R1
import Mathlib

namespace OMA.P_oeis_a083139_R1_H1

open OMA.S_oeis_a083139

private lemma digits_ten_pow (m : ℕ) : Nat.digits 10 (10 ^ m) = List.replicate m 0 ++ [1] := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.digits_def' (by decide : 1 < 10) (by positivity : 0 < 10 ^ (m + 1))]
    rw [pow_succ, Nat.mul_mod_left, Nat.mul_div_left _ (by decide : 0 < 10), ih]
    rfl

private lemma palindrome_ten_pow_add_one (m : ℕ) : palindrome (10 ^ (m + 1) + 1) := by
  unfold palindrome
  rw [Nat.digits_def' (by decide : 1 < 10) (by positivity : 0 < 10 ^ (m + 1) + 1)]
  have hmod : (10 ^ (m + 1) + 1) % 10 = 1 := by
    rw [pow_succ, Nat.mul_add_mod_self_right]
  have hdiv : (10 ^ (m + 1) + 1) / 10 = 10 ^ m := by
    rw [pow_succ, mul_comm (10 ^ m) 10, Nat.mul_add_div (by decide : 0 < 10)]
    simp
  rw [hmod, hdiv, digits_ten_pow]
  simp [List.reverse_replicate]

private lemma exists_palindrome_gt_coprime (M P : ℕ) (hP : 0 < P) :
    ∃ p : ℕ, palindrome p ∧ M < p ∧ p.Coprime P := by
  let S := (P.primeFactors.erase 2).erase 5
  let prodS := ∏ q ∈ S, (q - 1)
  have hprod_pos : 0 < prodS := by
    apply Finset.prod_pos
    intro q hq
    have hqP : q.Prime := (Nat.mem_primeFactors.mp
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))).1
    have := hqP.two_le
    omega
  let k := (M + 1) * prodS
  have hk_pos : 1 ≤ k := Nat.mul_pos (Nat.succ_pos M) hprod_pos
  have hMk : M < k := lt_of_lt_of_le (Nat.lt_succ_self M) (Nat.le_mul_of_pos_right _ hprod_pos)
  let p := 10 ^ (2 * k) + 1
  refine ⟨p, ?_, ?_, ?_⟩
  · have h2k : 2 * k = (2 * k - 1) + 1 := by omega
    rw [show p = 10 ^ ((2 * k - 1) + 1) + 1 by dsimp [p]; rw [← h2k]]
    exact palindrome_ten_pow_add_one (2 * k - 1)
  · have hlt : 2 * k < 10 ^ (2 * k) := Nat.lt_pow_self (by decide : 1 < 10)
    dsimp [p]
    omega
  · rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hne
    have hqp : q ∣ p := hqg.trans (Nat.gcd_dvd_left p P)
    have hqP : q ∣ P := hqg.trans (Nat.gcd_dvd_right p P)
    have hq2 : q ≠ 2 := by
      rintro rfl
      have h10 : 2 ∣ 10 ^ (2 * k) := dvd_pow (by decide : 2 ∣ 10) (by omega)
      have h1 : 2 ∣ 1 := (Nat.dvd_add_right h10).mp hqp
      omega
    have hq5 : q ≠ 5 := by
      rintro rfl
      have h10 : 5 ∣ 10 ^ (2 * k) := dvd_pow (by decide : 5 ∣ 10) (by omega)
      have h1 : 5 ∣ 1 := (Nat.dvd_add_right h10).mp hqp
      omega
    have hqS : q ∈ S := by
      refine Finset.mem_erase.mpr ⟨hq5, Finset.mem_erase.mpr ⟨hq2, ?_⟩⟩
      exact Nat.mem_primeFactors.mpr ⟨hq, hqP, hP.ne'⟩
    have hdvd_k : q - 1 ∣ 2 * k :=
      (Finset.dvd_prod_of_mem (fun x => x - 1) hqS).trans
        ((dvd_mul_left prodS (M + 1)).trans (dvd_mul_left k 2))
    obtain ⟨t, ht⟩ := hdvd_k
    have hq10 : ¬ q ∣ 10 := by
      intro hd
      have : q ∣ 2 * 5 := hd
      rcases hq.dvd_mul.mp this with h2 | h5
      · exact hq2 ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hq.ne_one)
      · exact hq5 ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h5 |>.resolve_left hq.ne_one)
    have : Fact q.Prime := ⟨hq⟩
    have h10ne : (10 : ZMod q) ≠ 0 := by
      intro h0
      exact hq10 ((ZMod.natCast_eq_zero_iff 10 q).mp h0)
    have hflt : (10 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h10ne
    have hpow : (10 : ZMod q) ^ (2 * k) = 1 := by
      rw [ht, pow_mul, hflt, one_pow]
    have hp0 : (p : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff p q).mpr hqp
    have hp2 : (p : ZMod q) = (2 : ℕ) := by
      dsimp [p]
      push_cast
      rw [hpow]
      norm_num
    have h20 : ((2 : ℕ) : ZMod q) = 0 := hp2.symm.trans hp0
    have hq2' : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h20
    exact hq2 ((Nat.dvd_prime Nat.prime_two).mp hq2' |>.resolve_left hq.ne_one)

private noncomputable def nextVal (l : List ℕ) : ℕ :=
  sInf {p | palindrome p ∧ ∀ x ∈ l, x < p ∧ p.Coprime x}

private noncomputable def pref : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => pref n ++ [nextVal (pref n)]

private lemma pref_length (n : ℕ) : (pref n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pref, ih]

private lemma nextVal_nonempty (l : List ℕ) (hl : ∀ x ∈ l, 0 < x) :
    {p | palindrome p ∧ ∀ x ∈ l, x < p ∧ p.Coprime x}.Nonempty := by
  let M := l.foldr max 0
  let P := l.prod
  have hP : 0 < P := by
    induction l with
    | nil => simp [P]
    | cons y ys ih =>
      simp only [P, List.prod_cons]
      exact Nat.mul_pos (hl y (List.mem_cons_self ..))
        (ih (fun x hx => hl x (List.mem_cons_of_mem y hx)))
  obtain ⟨p, hpal, hMp, hcop⟩ := exists_palindrome_gt_coprime M P hP
  refine ⟨p, hpal, fun x hx => ⟨?_, ?_⟩⟩
  · have hxM : x ≤ M := by
      dsimp [M]
      clear hP hMp hcop hpal hl p P
      induction l with
      | nil => cases hx
      | cons y ys ih =>
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact le_max_left _ _
        · exact (ih hmem).trans (le_max_right _ _)
    omega
  · exact hcop.coprime_dvd_right (List.dvd_prod hx)

private lemma pref_pos (n : ℕ) : ∀ x ∈ pref n, 0 < x := by
  induction n with
  | zero =>
    intro x hx
    simp only [pref, List.mem_singleton] at hx
    omega
  | succ n ih =>
    intro x hx
    simp only [pref, List.mem_append, List.mem_singleton] at hx
    rcases hx with h | rfl
    · exact ih x h
    · have hne := nextVal_nonempty (pref n) ih
      have hmem := Nat.sInf_mem hne
      have h1 : 1 ∈ pref n := by
        clear ih hne hmem
        induction n with
        | zero => simp [pref]
        | succ k ihk => simp [pref, ihk]
      have := (hmem.2 1 h1).1
      dsimp [nextVal]
      omega

private lemma pref_getElem_succ (n i : ℕ) (hi : i < (pref n).length) :
    (pref (n + 1))[i]'(by rw [pref_length]; rw [pref_length] at hi; omega) = (pref n)[i]'hi := by
  simp only [pref]
  exact List.getElem_append_left hi

private lemma pref_getElem_mono {n m i : ℕ} (hnm : n ≤ m) (hi : i < (pref n).length) :
    (pref m)[i]'(by rw [pref_length]; rw [pref_length] at hi; omega) = (pref n)[i]'hi := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ k hnk ih =>
    rw [pref_getElem_succ k i (by rw [pref_length]; rw [pref_length] at hi; omega)]
    exact ih

private noncomputable def seq (n : ℕ) : ℕ :=
  (pref n)[n]'(by rw [pref_length]; omega)

private lemma mem_pref_iff (n x : ℕ) : x ∈ pref n ↔ ∃ i ≤ n, seq i = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hin : i ≤ n := by rw [pref_length] at hi; omega
    refine ⟨i, hin, ?_⟩
    dsimp [seq]
    exact (pref_getElem_mono hin (by rw [pref_length]; omega)).symm
  · rintro ⟨i, hin, rfl⟩
    refine ⟨i, by rw [pref_length]; omega, ?_⟩
    exact pref_getElem_mono hin (by rw [pref_length]; omega)

end OMA.P_oeis_a083139_R1_H1

theorem OMA.solution : OMA.R_oeis_a083139_R1.H1 := by
  refine ⟨OMA.P_oeis_a083139_R1_H1.seq, rfl, fun n => ?_⟩
  have hset : {p | OMA.S_oeis_a083139.eligible OMA.P_oeis_a083139_R1_H1.seq n p} =
      {p | OMA.S_oeis_a083139.palindrome p ∧
        ∀ x ∈ OMA.P_oeis_a083139_R1_H1.pref n, x < p ∧ p.Coprime x} := by
    ext p
    simp only [Set.mem_ofPred_eq, OMA.S_oeis_a083139.eligible, OMA.P_oeis_a083139_R1_H1.mem_pref_iff]
    constructor
    · rintro ⟨hpal, hall⟩
      refine ⟨hpal, ?_⟩
      rintro x ⟨i, hi, rfl⟩
      exact hall i hi
    · rintro ⟨hpal, hall⟩
      exact ⟨hpal, fun i hi => hall _ ⟨i, hi, rfl⟩⟩
  have hval : OMA.P_oeis_a083139_R1_H1.seq (n + 1) =
      OMA.P_oeis_a083139_R1_H1.nextVal (OMA.P_oeis_a083139_R1_H1.pref n) := by
    unfold OMA.P_oeis_a083139_R1_H1.seq
    simp only [OMA.P_oeis_a083139_R1_H1.pref]
    rw [List.getElem_append_right (by rw [OMA.P_oeis_a083139_R1_H1.pref_length])]
    simp [OMA.P_oeis_a083139_R1_H1.pref_length]
  rw [hset, hval]
  have hne := OMA.P_oeis_a083139_R1_H1.nextVal_nonempty _ (OMA.P_oeis_a083139_R1_H1.pref_pos n)
  exact ⟨Nat.sInf_mem hne, fun p hp => Nat.sInf_le hp⟩
