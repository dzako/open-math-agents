import OMAStatements.S_mo_424601

/-!
# Proof of MO 424601: Cyclic sieving equivalence between skew SYT and non-crossing forests

We prove `OMA.S_mo_424601.main` in four parts:
1. Basic `q`-binomial identities (`qChoose_gt`, `qChoose_self`, the dual `q`-Pascal identity,
   and symmetry `qChoose_symm`).
2. Bijection between standard Young tableaux of shape `(2n+1, n)/(1)` and ballot binary words
   with `2n` zeros, `n` ones, and prefix excess at most `1`, proving
   `tableauPolynomial n = qChoose (3 * n) n - (if 2 ≤ n then qChoose (3 * n) (n - 2) else 0)`.
3. The `q`-binomial theorem and `q`-Lucas theorem at primitive `d`-th roots of unity (`d ≥ 2`),
   yielding divisibility `qInteger (2 * n + 2) ∣ qInteger (n + 2) * qChoose (3 * n + 1) n`.
4. Verification of `(tableauPolynomial n).eval z = forest.eval z` at all `z` with `z^n = 1` or
   `z^(n+2) = 1` (cases `z = 1`, `z = -1` via derivative, and `orderOf z ≥ 3` via `q`-Lucas).
-/

namespace OMA.P_mo_424601

open Polynomial

abbrev Cells (n : ℕ) :=
  {p : Fin 2 × Fin (2 * n + 1) //
    (p.1.val = 0 ∧ 0 < p.2.val) ∨ (p.1.val = 1 ∧ p.2.val < n)}

def isStandard {n : ℕ} (T : Cells n ≃ Fin (3 * n)) : Prop :=
  ∀ a b : Cells n,
    ((a.val.1 = b.val.1 ∧ a.val.2 < b.val.2) ∨
      (a.val.2 = b.val.2 ∧ a.val.1 < b.val.1)) → T a < T b

def majorIndex {n : ℕ} (T : Cells n ≃ Fin (3 * n)) : ℕ :=
  ∑ i : Fin (3 * n),
    if 0 < i.val ∧
      (T.symm ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩).val.1 <
        (T.symm i).val.1 then i.val else 0

open Classical in
noncomputable def tableauPolynomial (n : ℕ) : Polynomial ℂ :=
  ∑ T ∈ Finset.univ.filter isStandard, X ^ majorIndex (n := n) T

noncomputable def qInteger (n : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range n, X ^ j

noncomputable def qChoose : ℕ → ℕ → Polynomial ℂ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => qChoose n (k + 1) + X ^ (n - k) * qChoose n k

private lemma lift_qChoose {P : Polynomial ℂ → Prop} {a b : ℕ}
    (g : ℕ → ℕ → Polynomial ℂ)
    (h00 : g 0 0 = 1)
    (h0s : ∀ k, g 0 (k + 1) = 0)
    (hs0 : ∀ m, g (m + 1) 0 = 1)
    (hss : ∀ m k, g (m + 1) (k + 1) = g m (k + 1) + X ^ (m - k) * g m k)
    (hP : P (qChoose a b)) :
    P (g a b) := by
  have hg : ∀ m k, g m k = qChoose m k := by
    intro m
    induction m with
    | zero =>
      intro k
      cases k with
      | zero => exact h00
      | succ k => exact h0s k
    | succ m ih =>
      intro k
      cases k with
      | zero => exact hs0 m
      | succ k => rw [hss m k, ih (k + 1), ih k]; rfl
  rw [hg a b]
  exact hP

/-! ### Part 1: Basic `qChoose` and `qInteger` lemmas -/

private lemma qChoose_zero_right (n : ℕ) : qChoose n 0 = 1 := by
  cases n <;> rfl

private lemma qChoose_gt {n k : ℕ} (h : n < k) : qChoose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [qChoose, ih (by omega : n < k + 1), ih (by omega : n < k), mul_zero, add_zero]

private lemma qChoose_self (n : ℕ) : qChoose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [qChoose, qChoose_gt (Nat.lt_succ_self n), ih, Nat.sub_self, pow_zero, mul_one,
      zero_add]

private lemma qChoose_succ_succ (n k : ℕ) :
    qChoose (n + 1) (k + 1) = qChoose n (k + 1) + X ^ (n - k) * qChoose n k := rfl

private lemma qChoose_succ_succ_alt (n k : ℕ) :
    qChoose (n + 1) (k + 1) = qChoose n k + X ^ (k + 1) * qChoose n (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [qChoose]
    | succ k => simp [qChoose]
  | succ n ih =>
    cases k with
    | zero =>
      rw [qChoose_succ_succ (n + 1) 0, Nat.sub_zero, qChoose_zero_right, mul_one]
      have h0 : qChoose (n + 1) 1 = 1 + X ^ 1 * qChoose n 1 := by
        simpa [qChoose_zero_right] using ih 0
      conv_lhs => rw [h0]
      rw [qChoose_succ_succ n 0, Nat.sub_zero, qChoose_zero_right, mul_one]
      ring
    | succ k =>
      by_cases hkn : k + 1 ≤ n
      · rw [qChoose_succ_succ (n + 1) (k + 1), show (n + 1) - (k + 1) = n - k by omega]
        rw [show k + 1 + 1 = (k + 1) + 1 from rfl]
        conv_lhs => rw [ih (k + 1), ih k]
        conv_rhs => rw [qChoose_succ_succ n k, qChoose_succ_succ n (k + 1)]
        have hpow : (n - k) + (k + 1) = (k + 2) + (n - (k + 1)) := by omega
        calc
          qChoose n (k + 1) + X ^ (k + 2) * qChoose n (k + 2) +
              X ^ (n - k) * (qChoose n k + X ^ (k + 1) * qChoose n (k + 1))
            = qChoose n (k + 1) + X ^ (n - k) * qChoose n k +
                X ^ (k + 2) * qChoose n (k + 2) +
                X ^ ((n - k) + (k + 1)) * qChoose n (k + 1) := by rw [pow_add]; ring
          _ = qChoose n (k + 1) + X ^ (n - k) * qChoose n k +
                X ^ (k + 2) * qChoose n (k + 2) +
                X ^ ((k + 2) + (n - (k + 1))) * qChoose n (k + 1) := by rw [hpow]
          _ = qChoose n (k + 1) + X ^ (n - k) * qChoose n k +
                X ^ (k + 2) * (qChoose n (k + 2) + X ^ (n - (k + 1)) * qChoose n (k + 1)) := by
              rw [pow_add]; ring
      · have hn : n ≤ k := by omega
        rcases Nat.eq_or_lt_of_le hn with rfl | hlt
        · rw [qChoose_self, qChoose_self,
            qChoose_gt (by omega : n + 1 < n + 2), mul_zero, add_zero]
        · rw [qChoose_gt (by omega : n + 2 < k + 2), qChoose_gt (by omega : n + 1 < k + 1),
            qChoose_gt (by omega : n + 1 < k + 2), mul_zero, add_zero]

private lemma qChoose_symm {n k : ℕ} (h : k ≤ n) : qChoose n k = qChoose n (n - k) := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; rfl
  | succ n ih =>
    cases k with
    | zero => simp [qChoose_zero_right, qChoose_self]
    | succ k =>
      by_cases hkn : k = n
      · subst hkn; simp [qChoose_self, qChoose_zero_right]
      · have hkn' : k + 1 ≤ n := by omega
        have hsub : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
        rw [hsub, qChoose_succ_succ n (n - (k + 1)), qChoose_succ_succ_alt n k]
        rw [ih hkn', ih (by omega : k ≤ n)]
        have hdiff : n - (n - (k + 1)) = k + 1 := by omega
        have hdiff2 : n - k = (n - (k + 1)) + 1 := by omega
        rw [hdiff, ← hdiff2]

private lemma qChoose_eval_one (n k : ℕ) : (qChoose n k).eval 1 = (Nat.choose n k : ℂ) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [qChoose]
    | succ k => simp [qChoose]
  | succ n ih =>
    cases k with
    | zero => simp [qChoose_zero_right]
    | succ k =>
      simp only [qChoose, eval_add, eval_mul, eval_pow, eval_X, one_pow, one_mul,
        ih (k + 1), ih k, Nat.choose_succ_succ]
      push_cast
      ring

private lemma qInteger_mul_X_sub_one (m : ℕ) : (X - 1) * qInteger m = X ^ m - 1 := by
  unfold qInteger
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma qInteger_eval_one (m : ℕ) : (qInteger m).eval 1 = (m : ℂ) := by
  simp [qInteger]

private lemma qInteger_eval_eq_zero_iff (m : ℕ) {z : ℂ} (hz : z ≠ 1) :
    (qInteger m).eval z = 0 ↔ z ^ m = 1 := by
  have hmul := congrArg (Polynomial.eval z) (qInteger_mul_X_sub_one m)
  simp only [eval_mul, eval_sub, eval_X, eval_one, eval_pow] at hmul
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  constructor
  · intro h
    rw [h, mul_zero] at hmul
    exact sub_eq_zero.mp hmul.symm
  · intro h
    rw [h, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hz1

/-! ### Part 2: Ballot words and `tableauPolynomial` -/

private def listMaj (w : List Bool) : ℕ :=
  ∑ i ∈ Finset.range w.length,
    if 0 < i ∧ w[i - 1]? = some false ∧ w[i]? = some true then i else 0

private lemma listMaj_append_false (w : List Bool) : listMaj (w ++ [false]) = listMaj w := by
  unfold listMaj
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
  have hlast : ¬ (0 < w.length ∧ (w ++ [false])[w.length - 1]? = some false ∧
      (w ++ [false])[w.length]? = some true) := by
    simp
  rw [if_neg hlast, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hil : i < w.length := Finset.mem_range.mp hi
  have hi1 : i - 1 < w.length := by omega
  simp [List.getElem?_append_left hil, List.getElem?_append_left hi1]

private lemma listMaj_append_true (w : List Bool) :
    listMaj (w ++ [true]) = listMaj w + (if w.getLast? = some false then w.length else 0) := by
  unfold listMaj
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
  have h1 : Finset.sum (Finset.range w.length)
      (fun i => if 0 < i ∧ (w ++ [true])[i - 1]? = some false ∧
          (w ++ [true])[i]? = some true then i else 0) =
      Finset.sum (Finset.range w.length)
      (fun i => if 0 < i ∧ w[i - 1]? = some false ∧ w[i]? = some true then i else 0) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hil : i < w.length := Finset.mem_range.mp hi
    have hi1 : i - 1 < w.length := by omega
    simp [List.getElem?_append_left hil, List.getElem?_append_left hi1]
  rw [h1]
  congr 1
  cases hw : w.length with
  | zero =>
    have hnil : w = [] := List.length_eq_zero_iff.mp hw
    subst hnil
    simp
  | succ m =>
    have hlast : (w ++ [true])[w.length - 1]? = w.getLast? := by
      rw [List.getElem?_append_left (by omega), List.getLast?_eq_getElem?]
    have hcur : (w ++ [true])[w.length]? = some true := by simp [hw]
    have hwpos : 0 < w.length := by omega
    have hc : (0 < m + 1 ∧ (w ++ [true])[m + 1 - 1]? = some false ∧
        (w ++ [true])[m + 1]? = some true) ↔ w.getLast? = some false := by
      rw [← hw, hlast, hcur]
      simp [hwpos]
    exact if_congr hc rfl rfl

private def IsBallotWord (a b : ℕ) (w : List Bool) : Prop :=
  w.length = a + b ∧ w.count false = a ∧ w.count true = b ∧
    ∀ i ≤ w.length, (w.take i).count true ≤ (w.take i).count false + 1

private def ballotWords : ℕ → ℕ → Finset (List Bool)
  | 0, 0 => {[]}
  | 0, 1 => {[true]}
  | 0, _ + 2 => ∅
  | a + 1, 0 => (ballotWords a 0).image (· ++ [false])
  | a + 1, b + 1 =>
      if a + 1 < b then ∅
      else (ballotWords a (b + 1)).image (· ++ [false]) ∪
           (ballotWords (a + 1) b).image (· ++ [true])

private lemma ballotWords_iff (a b : ℕ) (w : List Bool) :
    w ∈ ballotWords a b ↔ IsBallotWord a b w := by
  induction hsum : a + b using Nat.strong_induction_on generalizing a b w with
  | h s ih =>
    cases a with
    | zero =>
      cases b with
      | zero =>
        simp only [ballotWords, Finset.mem_singleton, IsBallotWord]
        constructor
        · rintro rfl; simp
        · rintro ⟨hl, _⟩; exact List.length_eq_zero_iff.mp hl
      | succ b =>
        cases b with
        | zero =>
          simp only [show (0 + 1 : ℕ) = 1 from rfl, ballotWords, Finset.mem_singleton, IsBallotWord]
          constructor
          · rintro rfl
            refine ⟨rfl, rfl, rfl, fun i hi => ?_⟩
            simp only [List.length_singleton] at hi
            interval_cases i <;> simp
          · rintro ⟨hl, _, ht, _⟩
            cases w with
            | nil => simp at hl
            | cons x xs =>
              have hxs : xs = [] := List.length_eq_zero_iff.mp (by simpa using hl)
              subst hxs
              cases x with
              | false => simp at ht
              | true => rfl
        | succ b =>
          simp only [ballotWords, Finset.notMem_empty, false_iff, IsBallotWord]
          rintro ⟨hl, hf, ht, hpref⟩
          have hlast := hpref w.length (le_refl _)
          rw [List.take_length, hf, ht] at hlast
          omega
    | succ a =>
      cases b with
      | zero =>
        simp only [ballotWords, Finset.mem_image, IsBallotWord]
        constructor
        · rintro ⟨w', hw', rfl⟩
          have ih' := (ih (a + 0) (by omega) a 0 w' rfl).mp hw'
          rcases ih' with ⟨hl, hf, ht, hpref⟩
          refine ⟨by simp [hl], by simp [hf], by simp [ht], fun i hi => ?_⟩
          by_cases hil : i ≤ w'.length
          · rw [List.take_append_of_le_length hil]
            exact hpref i hil
          · have hiw : i = w'.length + 1 := by simp at hi; omega
            subst hiw
            rw [List.take_of_length_le (by simp)]
            simp [hf, ht]
        · rintro ⟨hl, hf, ht, hpref⟩
          have hne : w ≠ [] := by intro h; simp [h] at hl
          have hdrop : w = w.dropLast ++ [w.getLast hne] := (List.dropLast_append_getLast hne).symm
          have hgl : w.getLast hne = false := by
            cases hgx : w.getLast hne
            · rfl
            · exfalso
              have hc := congrArg (List.count true) hdrop
              rw [ht, List.count_append, hgx] at hc
              simp at hc
          rw [hgl] at hdrop
          refine ⟨w.dropLast, ?_, hdrop.symm⟩
          apply (ih (a + 0) (by omega) a 0 w.dropLast rfl).mpr
          have hdl : w.dropLast.length = a := by
            rw [List.length_dropLast, hl]; omega
          have hdf : w.dropLast.count false = a := by
            have := congrArg (List.count false) hdrop; simp [hf] at this; omega
          have hdt : w.dropLast.count true = 0 := by
            have := congrArg (List.count true) hdrop; simp [ht] at this; exact this.symm
          refine ⟨hdl, hdf, hdt, fun i hi => ?_⟩
          have hpref' := hpref i (by omega)
          rw [hdrop, List.take_append_of_le_length hi] at hpref'
          exact hpref'
      | succ b =>
        simp only [ballotWords]
        split_ifs with hlt
        · simp only [Finset.notMem_empty, false_iff, IsBallotWord]
          rintro ⟨hl, hf, ht, hpref⟩
          have hlast := hpref w.length (le_refl _)
          rw [List.take_length, hf, ht] at hlast
          omega
        · simp only [Finset.mem_union, Finset.mem_image, IsBallotWord]
          constructor
          · rintro (⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩)
            · have ih' := (ih (a + (b + 1)) (by omega) a (b + 1) w' rfl).mp hw'
              rcases ih' with ⟨hl, hf, ht, hpref⟩
              refine ⟨by simp [hl]; omega, by simp [hf], by simp [ht], fun i hi => ?_⟩
              by_cases hil : i ≤ w'.length
              · rw [List.take_append_of_le_length hil]; exact hpref i hil
              · have hiw : i = w'.length + 1 := by simp at hi; omega
                subst hiw
                rw [List.take_of_length_le (by simp)]
                simp [hf, ht]; omega
            · have ih' := (ih ((a + 1) + b) (by omega) (a + 1) b w' rfl).mp hw'
              rcases ih' with ⟨hl, hf, ht, hpref⟩
              refine ⟨by simp [hl]; omega, by simp [hf], by simp [ht], fun i hi => ?_⟩
              by_cases hil : i ≤ w'.length
              · rw [List.take_append_of_le_length hil]; exact hpref i hil
              · have hiw : i = w'.length + 1 := by simp at hi; omega
                subst hiw
                rw [List.take_of_length_le (by simp)]
                simp [hf, ht]; omega
          · rintro ⟨hl, hf, ht, hpref⟩
            have hne : w ≠ [] := by intro h; simp [h] at hl
            have hdrop : w = w.dropLast ++ [w.getLast hne] := (List.dropLast_append_getLast hne).symm
            have hdl : w.dropLast.length = a + b + 1 := by
              rw [List.length_dropLast, hl]; omega
            cases hgx : w.getLast hne
            · left
              rw [hgx] at hdrop
              refine ⟨w.dropLast, ?_, hdrop.symm⟩
              apply (ih (a + (b + 1)) (by omega) a (b + 1) w.dropLast rfl).mpr
              have hdf : w.dropLast.count false = a := by
                have := congrArg (List.count false) hdrop; simp [hf] at this; omega
              have hdt : w.dropLast.count true = b + 1 := by
                have := congrArg (List.count true) hdrop; simp [ht] at this; exact this.symm
              refine ⟨by omega, hdf, hdt, fun i hi => ?_⟩
              have hpref' := hpref i (by omega)
              rw [hdrop, List.take_append_of_le_length hi] at hpref'
              exact hpref'
            · right
              rw [hgx] at hdrop
              refine ⟨w.dropLast, ?_, hdrop.symm⟩
              apply (ih ((a + 1) + b) (by omega) (a + 1) b w.dropLast rfl).mpr
              have hdf : w.dropLast.count false = a + 1 := by
                have := congrArg (List.count false) hdrop; simp [hf] at this; exact this.symm
              have hdt : w.dropLast.count true = b := by
                have := congrArg (List.count true) hdrop; simp [ht] at this; omega
              refine ⟨by omega, hdf, hdt, fun i hi => ?_⟩
              have hpref' := hpref i (by omega)
              rw [hdrop, List.take_append_of_le_length hi] at hpref'
              exact hpref'

private noncomputable def B0 (a b : ℕ) : Polynomial ℂ :=
  ∑ w ∈ (ballotWords a b).filter (fun w => w.getLast? = some false), X ^ listMaj w

private noncomputable def B1 (a b : ℕ) : Polynomial ℂ :=
  ∑ w ∈ (ballotWords a b).filter (fun w => w.getLast? = some true), X ^ listMaj w

private lemma B0_zero_left (b : ℕ) : B0 0 b = 0 := by
  unfold B0
  rw [Finset.sum_filter]
  cases b with
  | zero => simp [ballotWords]
  | succ b =>
    cases b with
    | zero => simp [ballotWords]
    | succ b => simp [ballotWords]

private lemma B1_zero_right (a : ℕ) : B1 a 0 = 0 := by
  unfold B1
  rw [Finset.sum_filter]
  induction a with
  | zero => simp [ballotWords]
  | succ a _ =>
    rw [Finset.sum_eq_zero]
    intro w hw
    simp only [ballotWords, Finset.mem_image] at hw
    rcases hw with ⟨w', _, rfl⟩
    simp

private lemma ballotWords_sum_split (a b : ℕ) (hpos : 0 < a + b) :
    ∑ w ∈ ballotWords a b, X ^ listMaj w = B0 a b + B1 a b := by
  unfold B0 B1
  rw [← Finset.sum_union]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext w
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hw
      have hw' := (ballotWords_iff a b w).mp hw
      have hne : w ≠ [] := by intro h; have hl := hw'.1; rw [h] at hl; simp at hl; omega
      cases hgl : w.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) hne
      | some x => cases x <;> simp [hw]
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
  · rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_filter] at hw1 hw2
    have heq : some false = some true := hw1.2.symm.trans hw2.2
    cases heq

private lemma append_false_inj : Function.Injective (fun w : List Bool => w ++ [false]) := by
  intro w₁ w₂ h
  exact (List.append_left_inj [false]).mp h

private lemma append_true_inj : Function.Injective (fun w : List Bool => w ++ [true]) := by
  intro w₁ w₂ h
  exact (List.append_left_inj [true]).mp h

private lemma B0_succ_rec (a b : ℕ) (hle : b ≤ a + 1) (hpos : 0 < a + b) :
    B0 (a + 1) b = B0 a b + B1 a b := by
  rw [← ballotWords_sum_split a b hpos]
  unfold B0
  have hfilt : (ballotWords (a + 1) b).filter (fun w => w.getLast? = some false) =
      (ballotWords a b).image (· ++ [false]) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_image]
    cases b with
    | zero =>
      simp only [ballotWords, Finset.mem_image]
      constructor
      · rintro ⟨⟨w', hw', rfl⟩, _⟩; exact ⟨w', hw', rfl⟩
      · rintro ⟨w', hw', rfl⟩; exact ⟨⟨w', hw', rfl⟩, by simp⟩
    | succ b =>
      simp only [ballotWords]
      have hnot : ¬ a + 1 < b := by omega
      rw [if_neg hnot]
      simp only [Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩, hgl⟩
        · exact ⟨w', hw', rfl⟩
        · simp at hgl
      · rintro ⟨w', hw', rfl⟩
        exact ⟨Or.inl ⟨w', hw', rfl⟩, by simp⟩
  rw [hfilt, Finset.sum_image (fun x _ y _ h => append_false_inj h)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [listMaj_append_false]

private lemma B1_succ_rec (a b : ℕ) (hle : b + 1 ≤ a + 1) (hpos : 0 < a + b) :
    B1 a (b + 1) = B1 a b + X ^ (a + b) * B0 a b := by
  unfold B1 B0
  have hfilt : (ballotWords a (b + 1)).filter (fun w => w.getLast? = some true) =
      (ballotWords a b).image (· ++ [true]) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_image]
    cases a with
    | zero => omega
    | succ a =>
      simp only [ballotWords]
      have hnot : ¬ a + 1 < b := by omega
      rw [if_neg hnot]
      simp only [Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩, hgl⟩
        · simp at hgl
        · exact ⟨w', hw', rfl⟩
      · rintro ⟨w', hw', rfl⟩
        exact ⟨Or.inr ⟨w', hw', rfl⟩, by simp⟩
  rw [hfilt, Finset.sum_image (fun x _ y _ h => append_true_inj h)]
  have hsplit : ballotWords a b =
      (ballotWords a b).filter (fun w => w.getLast? = some true) ∪
      (ballotWords a b).filter (fun w => w.getLast? = some false) := by
    ext w
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hw
      have hw' := (ballotWords_iff a b w).mp hw
      have hne : w ≠ [] := by intro h; have hl := hw'.1; rw [h] at hl; simp at hl; omega
      cases hgl : w.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) hne
      | some x => cases x <;> simp [hw]
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
  have hdisj : Disjoint ((ballotWords a b).filter (fun w => w.getLast? = some true))
      ((ballotWords a b).filter (fun w => w.getLast? = some false)) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Finset.mem_filter] at h1 h2
    have heq : some true = some false := h1.2.symm.trans h2.2
    cases heq
  conv_lhs => rw [hsplit]
  rw [Finset.sum_union hdisj, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun w hw => ?_
    simp only [Finset.mem_filter] at hw
    rw [listMaj_append_true, hw.2]
    simp
  · refine Finset.sum_congr rfl fun w hw => ?_
    simp only [Finset.mem_filter] at hw
    have hw' := (ballotWords_iff a b w).mp hw.1
    rw [listMaj_append_true, hw.2, if_pos rfl, hw'.1, pow_add]
    ring

private lemma B0_B1_formula (a b : ℕ) (hle : b ≤ a + 1) (hpos : 0 < a + b) :
    B0 a b = (if 0 < a then qChoose (a + b - 1) b - (if 2 ≤ b then qChoose (a + b - 1) (b - 2) else 0) else 0) ∧
    B1 a b = (if 0 < b then X ^ a * qChoose (a + b - 1) (b - 1) - (if 3 ≤ b then X ^ (a + 2) * qChoose (a + b - 1) (b - 3) else 0) else 0) := by
  induction hs : a + b using Nat.strong_induction_on generalizing a b with
  | h s ih =>
    cases a with
    | zero =>
      have hb1 : b = 1 := by omega
      subst hb1
      simp only [B0_zero_left, lt_self_iff_false, ↓reduceIte, zero_add, Nat.sub_self,
        Nat.zero_lt_one, pow_zero, qChoose_zero_right, mul_one,
        show ¬ (3 ≤ 1) by omega, sub_zero, true_and]
      unfold B1
      rw [Finset.sum_filter]
      simp [ballotWords, listMaj]
    | succ a =>
      cases b with
      | zero =>
        simp only [Nat.zero_lt_succ, ↓reduceIte, show ¬ (2 ≤ 0) by omega,
          sub_zero, qChoose_zero_right, B1_zero_right, lt_self_iff_false, and_true]
        unfold B0
        have heq1 : ballotWords (a + 1) 0 = {List.replicate (a + 1) false} := by
          ext w
          simp only [Finset.mem_singleton, ballotWords_iff, IsBallotWord]
          constructor
          · rintro ⟨hl, hf', ht', _⟩
            apply List.ext_getElem
            · simp [hl]
            · intro i hi1 _
              simp only [List.getElem_replicate]
              by_contra htr
              have hti : w[i] = true := by cases h : w[i] <;> simp_all
              have : 1 ≤ w.count true := List.count_pos_iff.mpr (List.mem_of_getElem hti)
              omega
          · rintro rfl
            refine ⟨by simp, by simp, by simp [List.count_replicate], fun i hi => ?_⟩
            rw [List.take_replicate, List.count_replicate, List.count_replicate]
            simp
        have hf : (ballotWords (a + 1) 0).filter (fun w => w.getLast? = some false) =
            {List.replicate (a + 1) false} := by
          rw [heq1]
          ext w
          simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
          rintro rfl
          rw [List.getLast?_eq_getElem?]
          simp
        rw [hf, Finset.sum_singleton]
        have hmaj : listMaj (List.replicate (a + 1) false) = 0 := by
          unfold listMaj
          rw [Finset.sum_eq_zero]
          intro i hi
          simp only [List.length_replicate, Finset.mem_range] at hi
          split_ifs with hcond
          · have : (List.replicate (a + 1) false)[i]? = some false := by simp [hi]
            rw [this] at hcond
            cases hcond.2.2
          · rfl
        rw [hmaj, pow_zero]
      | succ b =>
        have hih1 := ih ((a + 1) + b) (by omega) (a + 1) b (by omega) (by omega) rfl
        rw [← hs]
        constructor
        · by_cases htop : b + 1 ≤ a + 1
          · have hih0 := ih (a + (b + 1)) (by omega) a (b + 1) htop (by omega) rfl
            rw [B0_succ_rec a (b + 1) htop (by omega), hih0.1, hih0.2]
            simp only [Nat.zero_lt_succ, ↓reduceIte]
            have hs0 : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
            have hs1 : a + (b + 1) - 1 = a + b := by omega
            rw [hs0, hs1]
            by_cases ha0 : a = 0
            · subst ha0
              have hb0 : b = 0 := by omega
              subst hb0
              simp [qChoose]
            · have hapos : 0 < a := Nat.pos_of_ne_zero ha0
              simp only [hapos, ↓reduceIte, Nat.add_sub_cancel]
              have hmain : qChoose (a + b + 1) (b + 1) =
                  qChoose (a + b) (b + 1) + X ^ a * qChoose (a + b) b := by
                rw [qChoose_succ_succ (a + b) b, Nat.add_sub_cancel]
              rw [hmain]
              by_cases hb0 : b = 0
              · subst hb0
                simp [qChoose_zero_right]
              · by_cases hb1 : b = 1
                · subst hb1
                  simp [qChoose_zero_right]
                  ring
                · have hb2 : 2 ≤ b := by omega
                  have h2a : 2 ≤ b + 1 := by omega
                  have h3a : 3 ≤ b + 1 := by omega
                  simp only [h2a, h3a, ↓reduceIte]
                  have hsub : qChoose (a + b + 1) (b + 1 - 2) =
                      qChoose (a + b) (b + 1 - 2) + X ^ (a + 2) * qChoose (a + b) (b + 1 - 3) := by
                    rw [show b + 1 - 2 = (b - 2) + 1 by omega, show b + 1 - 3 = b - 2 by omega]
                    rw [qChoose_succ_succ (a + b) (b - 2), show a + b - (b - 2) = a + 2 by omega]
                  rw [hsub]
                  ring
          · have hb_eq : b = a + 1 := by omega
            subst hb_eq
            have hB0_empty : (ballotWords (a + 1) (a + 1 + 1)).filter
                (fun w => w.getLast? = some false) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro w hw hgl
              have hw' := (ballotWords_iff (a + 1) (a + 1 + 1) w).mp hw
              have hne : w ≠ [] := by intro h; have hl := hw'.1; rw [h] at hl; simp at hl
              have hdrop : w = w.dropLast ++ [false] := by
                have h1 := List.dropLast_append_getLast hne
                have h2 : some (w.getLast hne) = w.getLast? := (List.getLast?_eq_some_getLast hne).symm
                rw [hgl] at h2
                have h3 : w.getLast hne = false := Option.some.inj h2
                rw [h3] at h1
                exact h1.symm
              have hpref := hw'.2.2.2 w.dropLast.length (by rw [List.length_dropLast]; omega)
              have htake : w.take w.dropLast.length = w.dropLast := by
                conv_lhs => arg 2; rw [hdrop]
                rw [List.take_left]
              rw [htake] at hpref
              have hcf : w.dropLast.count false = a := by
                have := congrArg (List.count false) hdrop; simp [hw'.2.1] at this; omega
              have hct : w.dropLast.count true = a + 2 := by
                have := congrArg (List.count true) hdrop; simp [hw'.2.2.1] at this; omega
              omega
            have hB0_zero : B0 (a + 1) (a + 1 + 1) = 0 := by
              unfold B0; rw [hB0_empty, Finset.sum_empty]
            rw [hB0_zero]
            simp only [Nat.zero_lt_succ, show 2 ≤ a + 1 + 1 by omega, ↓reduceIte]
            have hs0 : a + 1 + (a + 1 + 1) - 1 = 2 * a + 2 := by omega
            have hs1 : a + 1 + 1 - 2 = a := by omega
            have hsym := qChoose_symm (by omega : a ≤ 2 * a + 2)
            rw [hs0, hs1]
            rw [show 2 * a + 2 - a = a + 1 + 1 by omega] at hsym
            rw [hsym, sub_self]
        · rw [B1_succ_rec (a + 1) b (by omega) (by omega), hih1.1, hih1.2]
          simp only [Nat.zero_lt_succ, ↓reduceIte]
          have hs0 : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
          have hs1 : a + 1 + b - 1 = a + b := by omega
          rw [hs0, hs1]
          by_cases hb0 : b = 0
          · subst hb0
            simp [qChoose_zero_right]
          · have hbpos : 0 < b := Nat.pos_of_ne_zero hb0
            simp only [hbpos, ↓reduceIte, Nat.add_sub_cancel]
            have hmain : qChoose (a + b + 1) b =
                qChoose (a + b) (b - 1) + X ^ b * qChoose (a + b) b := by
              rw [show b = (b - 1) + 1 by omega]
              have := qChoose_succ_succ_alt (a + b) (b - 1)
              simpa [show b - 1 + 1 = b by omega] using this
            have hmul : X ^ (a + 1) * qChoose (a + b) (b - 1) + X ^ (a + 1 + b) * qChoose (a + b) b =
                X ^ (a + 1) * qChoose (a + b + 1) b := by
              rw [hmain, pow_add]; ring
            by_cases hb1 : b = 1
            · subst hb1
              simp only [show ¬ (3 ≤ 1 + 1) by omega, show ¬ (3 ≤ 1) by omega,
                show ¬ (2 ≤ 1) by omega, ↓reduceIte, sub_zero, mul_zero]
              simpa using hmul
            · by_cases hb2 : b = 2
              · subst hb2
                simp only [show 3 ≤ 2 + 1 by omega, show ¬ (3 ≤ 2) by omega,
                  show 2 ≤ 2 by omega, ↓reduceIte, sub_zero, mul_zero,
                  show 2 + 1 - 3 = 0 by omega, show 2 - 2 = 0 by omega, qChoose_zero_right]
                rw [show X ^ (a + 1 + 2) * 1 = X ^ (a + 1 + 2) by ring]
                calc
                  X ^ (a + 1) * qChoose (a + 2) (2 - 1) +
                      X ^ (a + 1 + 2) * (qChoose (a + 2) 2 - 1)
                    = (X ^ (a + 1) * qChoose (a + 2) (2 - 1) + X ^ (a + 1 + 2) * qChoose (a + 2) 2) -
                        X ^ (a + 1 + 2) := by ring
                  _ = X ^ (a + 1) * qChoose (a + 2 + 1) 2 - X ^ (a + 1 + 2) := by rw [hmul]
              · have hb3 : 3 ≤ b := by omega
                have h3a : 3 ≤ b + 1 := by omega
                have h2b : 2 ≤ b := by omega
                simp only [h3a, hb3, h2b, ↓reduceIte]
                have hsub : qChoose (a + b + 1) (b + 1 - 3) =
                    qChoose (a + b) (b - 3) + X ^ (b - 2) * qChoose (a + b) (b - 2) := by
                  rw [show b + 1 - 3 = (b - 3) + 1 by omega]
                  have := qChoose_succ_succ_alt (a + b) (b - 3)
                  simpa [show b - 3 + 1 = b - 2 by omega] using this
                have hpow1 : X ^ (a + 1 + 2) * qChoose (a + b + 1) (b + 1 - 3) =
                    X ^ (a + 1 + 2) * qChoose (a + b) (b - 3) +
                    X ^ (a + 1 + b) * qChoose (a + b) (b - 2) := by
                  rw [hsub, mul_add, ← mul_assoc, ← pow_add, show a + 1 + 2 + (b - 2) = a + 1 + b by omega]
                rw [hpow1]
                calc
                  X ^ (a + 1) * qChoose (a + b) (b - 1) - X ^ (a + 1 + 2) * qChoose (a + b) (b - 3) +
                      X ^ (a + 1 + b) * (qChoose (a + b) b - qChoose (a + b) (b - 2))
                    = (X ^ (a + 1) * qChoose (a + b) (b - 1) + X ^ (a + 1 + b) * qChoose (a + b) b) -
                        (X ^ (a + 1 + 2) * qChoose (a + b) (b - 3) + X ^ (a + 1 + b) * qChoose (a + b) (b - 2)) := by
                      ring
                  _ = X ^ (a + 1) * qChoose (a + b + 1) b -
                        (X ^ (a + 1 + 2) * qChoose (a + b) (b - 3) + X ^ (a + 1 + b) * qChoose (a + b) (b - 2)) := by
                      rw [hmul]

private lemma ballotWords_sum_formula (n : ℕ) (hn : 0 < n) :
    ∑ w ∈ ballotWords (2 * n) n, X ^ listMaj w =
      qChoose (3 * n) n - (if 2 ≤ n then qChoose (3 * n) (n - 2) else 0) := by
  have h := B0_B1_formula (2 * n) n (by omega) (by omega)
  rw [ballotWords_sum_split (2 * n) n (by omega), h.1, h.2]
  simp only [show 0 < 2 * n by omega, show 0 < n by omega, ↓reduceIte]
  have hs : 2 * n + n - 1 = 3 * n - 1 := by omega
  rw [hs]
  have hmain : qChoose (3 * n) n =
      qChoose (3 * n - 1) n + X ^ (2 * n) * qChoose (3 * n - 1) (n - 1) := by
    have h0 := qChoose_succ_succ (3 * n - 1) (n - 1)
    rwa [show 3 * n - 1 + 1 = 3 * n by omega, show n - 1 + 1 = n by omega,
      show 3 * n - 1 - (n - 1) = 2 * n by omega] at h0
  by_cases hn2 : 2 ≤ n
  · by_cases hn3 : 3 ≤ n
    · simp only [hn2, hn3, ↓reduceIte]
      have hsub : qChoose (3 * n) (n - 2) =
          qChoose (3 * n - 1) (n - 2) + X ^ (2 * n + 2) * qChoose (3 * n - 1) (n - 3) := by
        have h0 := qChoose_succ_succ (3 * n - 1) (n - 3)
        rwa [show 3 * n - 1 + 1 = 3 * n by omega, show n - 3 + 1 = n - 2 by omega,
          show 3 * n - 1 - (n - 3) = 2 * n + 2 by omega] at h0
      rw [hmain, hsub]
      ring
    · have hn_eq : n = 2 := by omega
      subst hn_eq
      simp only [show 2 ≤ 2 by omega, show ¬ (3 ≤ 2) by omega, ↓reduceIte, sub_zero,
        Nat.sub_self, qChoose_zero_right]
      rw [hmain]
      ring
  · have hn_eq : n = 1 := by omega
    subst hn_eq
    simp only [show ¬ (2 ≤ 1) by omega, show ¬ (3 ≤ 1) by omega, ↓reduceIte, sub_zero]
    rw [hmain]

/-! #### Bijection between `isStandard` tableaux and `ballotWords (2 * n) n` -/

private lemma cells_equiv_sum (n : ℕ) :
    Nonempty (Cells n ≃ Fin (2 * n) ⊕ Fin n) := by
  refine ⟨⟨fun c => ?_, fun s => ?_, fun c => ?_, fun s => ?_⟩⟩
  · exact if h0 : c.val.1.val = 0 then
      Sum.inl ⟨c.val.2.val - 1, by
        rcases c.property with ⟨_, hp2⟩ | ⟨h1, _⟩
        · have := c.val.2.isLt; omega
        · exact absurd (h0.symm.trans h1) (by decide)⟩
    else
      Sum.inr ⟨c.val.2.val, by
        rcases c.property with ⟨h0', _⟩ | ⟨_, hp2⟩
        · exact absurd h0' h0
        · exact hp2⟩
  · exact match s with
    | Sum.inl k => ⟨(0, ⟨k.val + 1, by have hk := k.isLt; omega⟩), Or.inl ⟨rfl, by dsimp; omega⟩⟩
    | Sum.inr k => ⟨(1, ⟨k.val, by have hk := k.isLt; omega⟩), Or.inr ⟨rfl, k.isLt⟩⟩
  · rcases c with ⟨⟨r, col⟩, hp⟩
    fin_cases r
    · simp only [Fin.val_zero, ↓reduceDIte]
      rcases hp with ⟨_, hpos⟩ | ⟨h1, _⟩
      · apply Subtype.ext; apply Prod.ext <;> simp [Fin.ext_iff]; dsimp at hpos; have hc := col.isLt; omega
      · simp at h1
    · simp only [Fin.val_one, show (1 : ℕ) ≠ 0 by omega, ↓reduceDIte]
      rcases hp with ⟨h0, _⟩ | ⟨_, _⟩
      · simp at h0
      · apply Subtype.ext; apply Prod.ext <;> simp [Fin.ext_iff]
  · rcases s with k | k <;> simp [Fin.ext_iff]

private lemma cells_card (n : ℕ) : Fintype.card (Cells n) = 3 * n := by
  obtain ⟨e⟩ := cells_equiv_sum n
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

private lemma count_take_ofFn {m : ℕ} (p : Fin m → Bool) (b : Bool) (k : ℕ) (hk : k ≤ m) :
    ((List.ofFn p).take k).count b =
      (Finset.univ.filter fun i : Fin m => i.val < k ∧ p i = b).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    have htake : (List.ofFn p).take (k + 1) =
        (List.ofFn p).take k ++ [p ⟨k, hk⟩] := by
      have hk' : k < (List.ofFn p).length := by simp; omega
      rw [List.take_succ_eq_append_getElem hk']
      simp
    rw [htake, List.count_append, ih (by omega), List.count_singleton]
    have hsplit : Finset.univ.filter (fun i : Fin m => i.val < k + 1 ∧ p i = b) =
        Finset.univ.filter (fun i : Fin m => i.val < k ∧ p i = b) ∪
        Finset.univ.filter (fun i : Fin m => i.val = k ∧ p i = b) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hi1, hi2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi1 with h | h
        · exact Or.inl ⟨h, hi2⟩
        · exact Or.inr ⟨h, hi2⟩
      · rintro (⟨h, hi2⟩ | ⟨h, hi2⟩)
        · exact ⟨Nat.lt_succ_of_lt h, hi2⟩
        · exact ⟨by omega, hi2⟩
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin m => i.val < k ∧ p i = b))
        (Finset.univ.filter (fun i : Fin m => i.val = k ∧ p i = b)) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_filter] at h1 h2
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    congr 1
    by_cases hpb : p ⟨k, hk⟩ = b
    · rw [beq_iff_eq.mpr hpb, if_pos rfl]
      have hsing : Finset.univ.filter (fun i : Fin m => i.val = k ∧ p i = b) = {⟨k, hk⟩} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        constructor
        · rintro ⟨hik, _⟩; exact hik
        · rintro rfl; exact ⟨rfl, hpb⟩
      rw [hsing, Finset.card_singleton]
    · have hne : (p ⟨k, hk⟩ == b) = false := beq_false_of_ne hpb
      rw [hne, if_neg Bool.false_ne_true]
      have hemp : Finset.univ.filter (fun i : Fin m => i.val = k ∧ p i = b) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hik, hpi⟩
        have hieq : i = ⟨k, hk⟩ := Fin.ext hik
        subst hieq
        exact hpb hpi
      rw [hemp, Finset.card_empty]

private lemma count_take_lt_count {w : List Bool} {i : ℕ} (hi : i < w.length) (b : Bool)
    (hwb : w[i] = b) :
    (w.take i).count b < w.count b := by
  have h1 : w = w.take i ++ [w[i]] ++ w.drop (i + 1) := by
    have htd : w = w.take (i + 1) ++ w.drop (i + 1) := (List.take_append_drop (i + 1) w).symm
    rwa [List.take_succ_eq_append_getElem hi] at htd
  conv_rhs => rw [h1]
  rw [List.count_append, List.count_append, hwb, List.count_singleton]
  simp only [beq_self_eq_true, ↓reduceIte]
  omega

private def toWord {n : ℕ} (T : Cells n ≃ Fin (3 * n)) : List Bool :=
  List.ofFn fun i : Fin (3 * n) => decide ((T.symm i).val.1.val = 1)

private lemma toWord_in_ballot {n : ℕ} (T : Cells n ≃ Fin (3 * n)) (hT : isStandard T) :
    toWord T ∈ ballotWords (2 * n) n := by
  rw [ballotWords_iff]
  have hlen : (toWord T).length = 2 * n + n := by simp [toWord]; omega
  let p : Fin (3 * n) → Bool := fun i => decide ((T.symm i).val.1.val = 1)
  have hcnt_gen : ∀ (b : Bool) (k : ℕ) (hk : k ≤ 3 * n),
      ((toWord T).take k).count b =
        (Finset.univ.filter fun i : Fin (3 * n) => i.val < k ∧ p i = b).card := by
    intro b k hk
    exact count_take_ofFn p b k hk
  have hc_true : (toWord T).count true = n := by
    have h1 := hcnt_gen true (3 * n) (le_refl _)
    rw [List.take_of_length_le (by simp [toWord])] at h1
    rw [h1]
    have hbij : Finset.univ.filter (fun i : Fin (3 * n) => i.val < 3 * n ∧ p i = true) =
        Finset.univ.filter (fun i : Fin (3 * n) => (T.symm i).val.1.val = 1) := by
      ext i; simp [p, i.isLt]
    rw [hbij]
    trans (Finset.univ : Finset (Fin n)).card
    · refine Finset.card_bij
        (s := Finset.univ.filter (fun i : Fin (3 * n) => (T.symm i).val.1.val = 1))
        (t := (Finset.univ : Finset (Fin n)))
        (fun i hi => (⟨(T.symm i).val.2.val, by
          rcases (T.symm i).property with ⟨h0, _⟩ | ⟨_, hp2⟩
          · exfalso
            have hi' : (T.symm i).val.1.val = 1 := (Finset.mem_filter.mp hi).2
            exact absurd (h0.symm.trans hi') (by decide)
          · exact hp2⟩ : Fin n)) ?_ ?_ ?_
      · intro i _; exact Finset.mem_univ _
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        have hcol : (T.symm i₁).val.2.val = (T.symm i₂).val.2.val := congrArg (Fin.val (n := n)) heq
        apply T.symm.injective
        apply Subtype.ext; apply Prod.ext <;> ext
        · rw [hi₁, hi₂]
        · exact hcol
      · intro j _
        refine ⟨T ⟨(1, ⟨j.val, by omega⟩), Or.inr ⟨rfl, j.isLt⟩⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]; rfl
        · ext; simp
    · exact Fintype.card_fin n
  have hc_false : (toWord T).count false = 2 * n := by
    have htot := List.length_eq_countP_add_countP (fun x => x == true) (l := toWord T)
    have h1 : (toWord T).countP (fun x => x == true) = (toWord T).count true := rfl
    have h2 : (toWord T).countP (fun a => decide ¬(a == true) = true) = (toWord T).count false := by
      congr 1; ext x; cases x <;> rfl
    have hlen' : (toWord T).length = 3 * n := by simp [toWord]
    rw [h1, h2, hc_true, hlen'] at htot
    omega
  refine ⟨hlen, hc_false, hc_true, fun k hk => ?_⟩
  have hk' : k ≤ 3 * n := by simp [toWord] at hk; exact hk
  rw [hcnt_gen true k hk', hcnt_gen false k hk']
  set S₁ := Finset.univ.filter (fun i : Fin (3 * n) => i.val < k ∧ p i = true)
  set S₀ := Finset.univ.filter (fun i : Fin (3 * n) => i.val < k ∧ p i = false)
  by_cases hcard : S₁.card ≤ 1
  · omega
  · have hcpos : 1 ≤ S₁.card - 1 := by omega
    have hcn : S₁.card - 1 < n := by
      have hsub1 : S₁ ⊆ Finset.univ.filter (fun i : Fin (3 * n) => p i = true) := by
        intro i hi
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi.2
      have hle1 : S₁.card ≤ (Finset.univ.filter (fun i : Fin (3 * n) => p i = true)).card :=
        Finset.card_le_card hsub1
      have heq_n : (Finset.univ.filter (fun i : Fin (3 * n) => p i = true)).card = n := by
        have h' := hcnt_gen true (3 * n) (le_refl _)
        rw [List.take_of_length_le (by simp [toWord]), hc_true] at h'
        have hfilt : Finset.univ.filter (fun i : Fin (3 * n) => i.val < 3 * n ∧ p i = true) =
            Finset.univ.filter (fun i : Fin (3 * n) => p i = true) := by
          ext i; simp [i.isLt]
        rw [hfilt] at h'
        exact h'.symm
      omega
    have hcn2 : S₁.card - 1 < 2 * n + 1 := by omega
    have hc_mem : (T ⟨(1, ⟨S₁.card - 1, hcn2⟩), Or.inr ⟨rfl, hcn⟩⟩).val < k := by
      by_contra hge
      have hge' : k ≤ (T ⟨(1, ⟨S₁.card - 1, hcn2⟩), Or.inr ⟨rfl, hcn⟩⟩).val := by omega
      have hsub : S₁ ⊆ Finset.image (fun j : Fin (S₁.card - 1) =>
          T ⟨(1, ⟨j.val, by have hj := j.isLt; omega⟩),
            Or.inr ⟨rfl, by show j.val < n; have hj := j.isLt; omega⟩⟩) Finset.univ := by
        intro i hi
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, p, decide_eq_true_eq] at hi
        have hcol : (T.symm i).val.2.val < S₁.card - 1 := by
          by_contra hcol_ge
          rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hcol_ge) with heq | hlt
          · have hsame : T.symm i = ⟨(1, ⟨S₁.card - 1, hcn2⟩), Or.inr ⟨rfl, hcn⟩⟩ := by
              apply Subtype.ext; apply Prod.ext
              · ext; exact hi.2
              · ext; exact heq.symm
            have : i = T ⟨(1, ⟨S₁.card - 1, hcn2⟩), Or.inr ⟨rfl, hcn⟩⟩ := by
              rw [← hsame, Equiv.apply_symm_apply]
            omega
          · have hord := hT ⟨(1, ⟨S₁.card - 1, hcn2⟩), Or.inr ⟨rfl, hcn⟩⟩ (T.symm i)
              (Or.inl ⟨by ext; exact hi.2.symm, by simp [Fin.lt_def]; exact hlt⟩)
            rw [Equiv.apply_symm_apply] at hord
            have hlt_val : (T ⟨(1, ⟨S₁.card - 1, hcn2⟩), Or.inr ⟨rfl, hcn⟩⟩).val < i.val := hord
            omega
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨⟨(T.symm i).val.2.val, hcol⟩, ?_⟩
        apply T.symm.injective
        rw [Equiv.symm_apply_apply]
        apply Subtype.ext; apply Prod.ext
        · ext; exact hi.2.symm
        · rfl
      have hle_c := Finset.card_le_card hsub
      have hle_im := hle_c.trans Finset.card_image_le
      rw [Finset.card_fin] at hle_im
      omega
    have hsub0 : Finset.image (fun j : Fin (S₁.card - 1) =>
        T ⟨(0, ⟨j.val + 1, by have hj := j.isLt; omega⟩),
          Or.inl ⟨rfl, by show 0 < j.val + 1; omega⟩⟩) Finset.univ ⊆ S₀ := by
      intro i hi
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hi
      rcases hi with ⟨j, rfl⟩
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, p, decide_eq_false_iff_not,
        Equiv.symm_apply_apply]
      refine ⟨?_, by simp⟩
      have hcol : T ⟨(0, ⟨j.val + 1, by have hj := j.isLt; omega⟩),
            Or.inl ⟨rfl, by show 0 < j.val + 1; omega⟩⟩ ≤
          T ⟨(0, ⟨S₁.card - 1, hcn2⟩), Or.inl ⟨rfl, hcpos⟩⟩ := by
        rcases Nat.eq_or_lt_of_le (show j.val + 1 ≤ S₁.card - 1 by have hj := j.isLt; omega) with heq | hlt
        · have : (⟨(0, ⟨j.val + 1, by have hj := j.isLt; omega⟩),
                Or.inl ⟨rfl, by show 0 < j.val + 1; omega⟩⟩ : Cells n) =
              ⟨(0, ⟨S₁.card - 1, hcn2⟩), Or.inl ⟨rfl, hcpos⟩⟩ := by
            apply Subtype.ext; apply Prod.ext <;> simp [Fin.ext_iff]; exact heq
          rw [this]
        · exact le_of_lt (hT _ _ (Or.inl ⟨rfl, by simp [Fin.lt_def]; exact hlt⟩))
      have hdown : T ⟨(0, ⟨S₁.card - 1, hcn2⟩), Or.inl ⟨rfl, hcpos⟩⟩ <
          T ⟨(1, ⟨S₁.card - 1, hcn2⟩), Or.inr ⟨rfl, hcn⟩⟩ :=
        hT _ _ (Or.inr ⟨rfl, by simp [Fin.lt_def]⟩)
      exact lt_trans (lt_of_le_of_lt hcol hdown) hc_mem
    have hcard0 : S₁.card - 1 ≤ S₀.card := by
      have := Finset.card_le_card hsub0
      rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => by
        have h' := T.injective h
        have h2 := congrArg (fun c : Cells n => c.val.2.val) h'
        ext; dsimp at h2; omega), Finset.card_fin] at this
      exact this
    omega

private noncomputable def ofWordFun {n : ℕ} (w : List Bool) (hw : w ∈ ballotWords (2 * n) n) :
    Fin (3 * n) → Cells n := fun i =>
  have hw' := (ballotWords_iff (2 * n) n w).mp hw
  have hw_len : w.length = 2 * n + n := hw'.1
  have hw_f : w.count false = 2 * n := hw'.2.1
  have hw_t : w.count true = n := hw'.2.2.1
  if hb : w[i.val]'(by omega) = false then
    ⟨(0, ⟨(w.take i.val).count false + 1, by
      have := count_take_lt_count (by omega : i.val < w.length) false hb
      omega⟩), Or.inl ⟨rfl, by show 0 < (w.take i.val).count false + 1; omega⟩⟩
  else
    ⟨(1, ⟨(w.take i.val).count true, by
      have ht : w[i.val]'(by omega) = true := by cases h : w[i.val]'(by omega) <;> simp_all
      have := count_take_lt_count (by omega : i.val < w.length) true ht
      omega⟩), Or.inr ⟨rfl, by
        have ht : w[i.val]'(by omega) = true := by cases h : w[i.val]'(by omega) <;> simp_all
        have := count_take_lt_count (by omega : i.val < w.length) true ht
        show (w.take i.val).count true < n; omega⟩⟩

private lemma ofWordFun_bijective {n : ℕ} (w : List Bool) (hw : w ∈ ballotWords (2 * n) n) :
    Function.Bijective (ofWordFun w hw) := by
  have hw' := (ballotWords_iff (2 * n) n w).mp hw
  have hw_len : w.length = 2 * n + n := hw'.1
  have hlen : w.length = 3 * n := by omega
  have hinj : Function.Injective (ofWordFun w hw) := by
    intro i j hij
    by_contra hne
    wlog hlt : i.val < j.val generalizing i j
    · exact this hij.symm (Ne.symm hne) (by omega)
    have hr := congrArg (fun c : Cells n => c.val.1.val) hij
    have hc := congrArg (fun c : Cells n => c.val.2.val) hij
    by_cases hbi : w[i.val]'(by omega) = false <;> by_cases hbj : w[j.val]'(by omega) = false
    · simp [ofWordFun, hbi, hbj] at hc
      have hdrop : (w.take j.val) = w.take i.val ++ [w[i.val]'(by omega)] ++
          ((w.take j.val).drop (i.val + 1)) := by
        have hlen_take : (w.take j.val).length = j.val := by simp [show j.val ≤ w.length by omega]
        have hi_take : i.val < (w.take j.val).length := by omega
        have h1 : w.take j.val = (w.take j.val).take (i.val + 1) ++ (w.take j.val).drop (i.val + 1) :=
          (List.take_append_drop (i.val + 1) (w.take j.val)).symm
        have h2 : (w.take j.val).take (i.val + 1) =
            (w.take j.val).take i.val ++ [(w.take j.val)[i.val]] :=
          List.take_succ_eq_append_getElem hi_take
        conv_lhs => rw [h1, h2, List.take_take, Nat.min_eq_left (by omega), List.getElem_take]
      have hcnt : (w.take j.val).count false ≥ (w.take i.val).count false + 1 := by
        conv_lhs => rw [hdrop]
        rw [List.count_append, List.count_append, hbi, List.count_singleton]
        simp only [beq_self_eq_true, ↓reduceIte]
        omega
      omega
    · simp [ofWordFun, hbi, hbj] at hr
    · simp [ofWordFun, hbi, hbj] at hr
    · have hti : w[i.val]'(by omega) = true := by cases h : w[i.val]'(by omega) <;> simp_all
      have htj : w[j.val]'(by omega) = true := by cases h : w[j.val]'(by omega) <;> simp_all
      simp [ofWordFun, hbi, hbj] at hc
      have hdrop : (w.take j.val) = w.take i.val ++ [w[i.val]'(by omega)] ++
          ((w.take j.val).drop (i.val + 1)) := by
        have hlen_take : (w.take j.val).length = j.val := by simp [show j.val ≤ w.length by omega]
        have hi_take : i.val < (w.take j.val).length := by omega
        have h1 : w.take j.val = (w.take j.val).take (i.val + 1) ++ (w.take j.val).drop (i.val + 1) :=
          (List.take_append_drop (i.val + 1) (w.take j.val)).symm
        have h2 : (w.take j.val).take (i.val + 1) =
            (w.take j.val).take i.val ++ [(w.take j.val)[i.val]] :=
          List.take_succ_eq_append_getElem hi_take
        conv_lhs => rw [h1, h2, List.take_take, Nat.min_eq_left (by omega), List.getElem_take]
      have hcnt : (w.take j.val).count true ≥ (w.take i.val).count true + 1 := by
        conv_lhs => rw [hdrop]
        rw [List.count_append, List.count_append, hti, List.count_singleton]
        simp only [beq_self_eq_true, ↓reduceIte]
        omega
      omega
  exact (Fintype.bijective_iff_injective_and_card (ofWordFun w hw)).mpr ⟨hinj, by simp [cells_card]⟩

private noncomputable def ofWord {n : ℕ} (w : List Bool) (hw : w ∈ ballotWords (2 * n) n) :
    Cells n ≃ Fin (3 * n) :=
  (Equiv.ofBijective (ofWordFun w hw) (ofWordFun_bijective w hw)).symm

private lemma ofWord_symm_eq {n : ℕ} (w : List Bool) (hw : w ∈ ballotWords (2 * n) n)
    (i : Fin (3 * n)) :
    (ofWord w hw).symm i = ofWordFun w hw i := by
  unfold ofWord
  rw [Equiv.symm_symm]
  rfl

private lemma ofWord_symm_row_eq {n : ℕ} (w : List Bool) (hw : w ∈ ballotWords (2 * n) n)
    (i : Fin (3 * n)) :
    have hw' := (ballotWords_iff (2 * n) n w).mp hw
    ((ofWord w hw).symm i).val.1.val = if w[i.val]'(by have := hw'.1; omega) then 1 else 0 := by
  rw [ofWord_symm_eq]
  unfold ofWordFun
  dsimp only
  split_ifs <;> simp_all

private lemma ofWord_isStandard {n : ℕ} (w : List Bool) (hw : w ∈ ballotWords (2 * n) n) :
    isStandard (ofWord w hw) := by
  rcases (ballotWords_iff (2 * n) n w).mp hw with ⟨hw_len, hw_f, hw_t, hw_pref⟩
  have hlen : w.length = 3 * n := by omega
  intro a b hab
  set i := ofWord w hw a
  set j := ofWord w hw b
  have ha : (ofWord w hw).symm i = a := Equiv.symm_apply_apply _ _
  have hb : (ofWord w hw).symm j = b := Equiv.symm_apply_apply _ _
  by_contra hge
  have hji : j.val ≤ i.val := by omega
  rcases Nat.eq_or_lt_of_le hji with heq | hlt
  · have hjeq : j = i := Fin.ext heq
    rw [hjeq] at hb
    rw [← ha, hb] at hab
    rcases hab with ⟨_, h2⟩ | ⟨_, h1⟩ <;> exact lt_irrefl _ (by first | exact h2 | exact h1)
  · rcases hab with ⟨hr, hcol⟩ | ⟨hcol, hr⟩
    · have hri := ofWord_symm_row_eq w hw i
      have hrj := ofWord_symm_row_eq w hw j
      rw [ha] at hri; rw [hb] at hrj
      have hreq : a.val.1.val = b.val.1.val := congrArg Fin.val hr
      have hwb : w[i.val]'(by omega) = w[j.val]'(by omega) := by
        cases hiw : w[i.val]'(by omega) <;> cases hjw : w[j.val]'(by omega) <;> simp_all
      have hcnt_le : ∀ x : Bool, (w.take j.val).count x ≤ (w.take i.val).count x := by
        intro x
        have htd : w.take i.val = (w.take i.val).take j.val ++ (w.take i.val).drop j.val :=
          (List.take_append_drop j.val (w.take i.val)).symm
        rw [List.take_take, Nat.min_eq_left (by omega)] at htd
        have hc_app := congrArg (List.count x) htd
        rw [List.count_append] at hc_app
        omega
      by_cases hbw : w[i.val]'(by omega) = false
      · have hbj : w[j.val]'(by omega) = false := by rw [← hwb, hbw]
        have hci : a.val.2.val = (w.take i.val).count false + 1 := by
          rw [← ha, ofWord_symm_eq]; simp [ofWordFun, hbw]
        have hcj : b.val.2.val = (w.take j.val).count false + 1 := by
          rw [← hb, ofWord_symm_eq]; simp [ofWordFun, hbj]
        have hlt_col : a.val.2.val < b.val.2.val := hcol
        have := hcnt_le false
        omega
      · have hti : w[i.val]'(by omega) = true := by cases h : w[i.val]'(by omega) <;> simp_all
        have htj : w[j.val]'(by omega) = true := by rw [← hwb, hti]
        have hci : a.val.2.val = (w.take i.val).count true := by
          rw [← ha, ofWord_symm_eq]; simp [ofWordFun, hti]
        have hcj : b.val.2.val = (w.take j.val).count true := by
          rw [← hb, ofWord_symm_eq]; simp [ofWordFun, htj]
        have hlt_col : a.val.2.val < b.val.2.val := hcol
        have := hcnt_le true
        omega
    · have hri := ofWord_symm_row_eq w hw i
      have hrj := ofWord_symm_row_eq w hw j
      rw [ha] at hri; rw [hb] at hrj
      have hrlt : a.val.1.val < b.val.1.val := hr
      have ha0 : a.val.1.val = 0 := by omega
      have hb1 : b.val.1.val = 1 := by omega
      have hwi : w[i.val]'(by omega) = false := by
        cases h : w[i.val]'(by omega) <;> simp_all
      have hwj : w[j.val]'(by omega) = true := by
        cases h : w[j.val]'(by omega) <;> simp_all
      have hci : a.val.2.val = (w.take i.val).count false + 1 := by
        rw [← ha, ofWord_symm_eq]; simp [ofWordFun, hwi]
      have hcj : b.val.2.val = (w.take j.val).count true := by
        rw [← hb, ofWord_symm_eq]; simp [ofWordFun, hwj]
      have hceq : a.val.2.val = b.val.2.val := congrArg Fin.val hcol
      have hpref := hw_pref (j.val + 1) (by omega)
      have hj1 : w.take (j.val + 1) = w.take j.val ++ [true] := by
        rw [List.take_succ_eq_append_getElem (by omega), hwj]
      rw [hj1, List.count_append, List.count_append] at hpref
      simp at hpref
      have hcnt_le : (w.take j.val).count false ≤ (w.take i.val).count false := by
        have htd : w.take i.val = (w.take i.val).take j.val ++ (w.take i.val).drop j.val :=
          (List.take_append_drop j.val (w.take i.val)).symm
        rw [List.take_take, Nat.min_eq_left (by omega)] at htd
        have hc_app := congrArg (List.count false) htd
        rw [List.count_append] at hc_app
        omega
      omega

private lemma majorIndex_ofWord {n : ℕ} (w : List Bool) (hw : w ∈ ballotWords (2 * n) n) :
    majorIndex (ofWord w hw) = listMaj w := by
  rcases (ballotWords_iff (2 * n) n w).mp hw with ⟨hw_len, _, _, _⟩
  have hlen : w.length = 3 * n := by omega
  unfold majorIndex listMaj
  rw [hlen, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi_lt : i.val < w.length := by omega
  by_cases hi0 : 0 < i.val
  · have hi1 : i.val - 1 < w.length := by omega
    have hr1 := ofWord_symm_row_eq w hw ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
    have hr2 := ofWord_symm_row_eq w hw i
    have hw1 : w[i.val - 1]? = some (w[i.val - 1]'hi1) := List.getElem?_eq_getElem hi1
    have hw2 : w[i.val]? = some (w[i.val]'hi_lt) := List.getElem?_eq_getElem hi_lt
    simp only [hi0, true_and, hw1, hw2, Fin.lt_def, hr1, hr2]
    cases w[i.val - 1]'hi1 <;> cases w[i.val]'hi_lt <;> simp
  · simp [hi0]

private lemma toWord_ofWord {n : ℕ} (w : List Bool) (hw : w ∈ ballotWords (2 * n) n) :
    toWord (ofWord w hw) = w := by
  rcases (ballotWords_iff (2 * n) n w).mp hw with ⟨hw_len, _, _, _⟩
  apply List.ext_getElem
  · simp [toWord, hw_len]; omega
  · intro i hi1 _
    simp only [toWord, List.getElem_ofFn]
    rw [ofWord_symm_row_eq w hw ⟨i, by simp [toWord] at hi1; exact hi1⟩]
    cases w[i] <;> rfl

private lemma ofWord_toWord {n : ℕ} (T : Cells n ≃ Fin (3 * n)) (hT : isStandard T) :
    ofWord (toWord T) (toWord_in_ballot T hT) = T := by
  apply Equiv.symm_bijective.injective
  apply Equiv.ext
  intro i
  let w := toWord T
  have hwi : w[i.val]'(by simp [w, toWord]) = decide ((T.symm i).val.1.val = 1) := by
    simp [w, toWord]
  have hcnt_gen : ∀ (b : Bool),
      (w.take i.val).count b =
        (Finset.univ.filter fun j : Fin (3 * n) => j.val < i.val ∧
          decide ((T.symm j).val.1.val = 1) = b).card := by
    intro b
    exact count_take_ofFn (fun j : Fin (3 * n) => decide ((T.symm j).val.1.val = 1)) b i.val
      (by omega)
  rw [ofWord_symm_eq]
  unfold ofWordFun
  dsimp only
  by_cases h0 : (T.symm i).val.1.val = 0
  · have hwf : (toWord T)[i.val]'(by simp [toWord]) = false := by
      change w[i.val]'(by simp [w, toWord]) = false; rw [hwi]; simp [h0]
    rw [dif_pos hwf]
    apply Subtype.ext; apply Prod.ext
    · ext; exact h0.symm
    · ext
      change (w.take i.val).count false + 1 = (T.symm i).val.2.val
      rw [hcnt_gen false]
      have hcpos : 0 < (T.symm i).val.2.val := by
        rcases (T.symm i).property with ⟨_, hp2⟩ | ⟨h1, _⟩
        · exact hp2
        · omega
      have hset : Finset.univ.filter (fun j : Fin (3 * n) => j.val < i.val ∧
            decide ((T.symm j).val.1.val = 1) = false) =
          Finset.image (fun k : Fin ((T.symm i).val.2.val - 1) =>
            T ⟨(0, ⟨k.val + 1, by
              have := (T.symm i).val.2.isLt; have hk := k.isLt; omega⟩),
              Or.inl ⟨rfl, by show 0 < k.val + 1; omega⟩⟩) Finset.univ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not,
          Finset.mem_image]
        constructor
        · rintro ⟨hji, hj1⟩
          have hj0 : (T.symm j).val.1.val = 0 := by
            rcases (T.symm j).property with ⟨h, _⟩ | ⟨h, _⟩
            · exact h
            · exact absurd h hj1
          have hjpos : 0 < (T.symm j).val.2.val := by
            rcases (T.symm j).property with ⟨_, hp2⟩ | ⟨h1, _⟩
            · exact hp2
            · exact absurd h1 hj1
          have hcol_lt : (T.symm j).val.2.val < (T.symm i).val.2.val := by
            by_contra hge
            rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hlt
            · have : T.symm j = T.symm i := by
                apply Subtype.ext; apply Prod.ext <;> ext <;> omega
              have hjeq := T.symm.injective this
              subst hjeq
              exact lt_irrefl _ hji
            · have hord := hT (T.symm i) (T.symm j)
                (Or.inl ⟨by ext; omega, by exact hlt⟩)
              rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hord
              have : i.val < j.val := hord
              omega
          refine ⟨⟨(T.symm j).val.2.val - 1, by omega⟩, ?_⟩
          apply T.symm.injective
          rw [Equiv.symm_apply_apply]
          apply Subtype.ext; apply Prod.ext
          · ext; exact hj0.symm
          · ext; dsimp; omega
        · rintro ⟨k, rfl⟩
          rw [Equiv.symm_apply_apply]
          refine ⟨?_, by simp⟩
          have hord := hT ⟨(0, ⟨k.val + 1, by
              have := (T.symm i).val.2.isLt; have hk := k.isLt; omega⟩),
              Or.inl ⟨rfl, by show 0 < k.val + 1; omega⟩⟩ (T.symm i)
            (Or.inl ⟨by ext; exact h0.symm, by show k.val + 1 < (T.symm i).val.2.val; have hk := k.isLt; omega⟩)
          rw [Equiv.apply_symm_apply] at hord
          exact hord
      rw [hset, Finset.card_image_of_injective _ (fun k₁ k₂ h => by
        have h' := congrArg (fun c : Cells n => c.val.2.val) (T.injective h)
        ext; dsimp at h'; omega), Finset.card_fin]
      omega
  · have h1 : (T.symm i).val.1.val = 1 := by
      rcases (T.symm i).property with ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd h h0
      · exact h
    have hwt : (toWord T)[i.val]'(by simp [toWord]) = true := by
      change w[i.val]'(by simp [w, toWord]) = true; rw [hwi]; simp [h1]
    have hwf : ¬ ((toWord T)[i.val]'(by simp [toWord]) = false) := by rw [hwt]; simp
    rw [dif_neg hwf]
    apply Subtype.ext; apply Prod.ext
    · ext; exact h1.symm
    · ext
      change (w.take i.val).count true = (T.symm i).val.2.val
      rw [hcnt_gen true]
      have hc_lt : (T.symm i).val.2.val < n := by
        rcases (T.symm i).property with ⟨h, _⟩ | ⟨_, hp2⟩
        · exact absurd h h0
        · exact hp2
      have hset : Finset.univ.filter (fun j : Fin (3 * n) => j.val < i.val ∧
            decide ((T.symm j).val.1.val = 1) = true) =
          Finset.image (fun k : Fin (T.symm i).val.2.val =>
            T ⟨(1, ⟨k.val, by have hk := k.isLt; omega⟩),
              Or.inr ⟨rfl, by show k.val < n; have hk := k.isLt; omega⟩⟩) Finset.univ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
          Finset.mem_image]
        constructor
        · rintro ⟨hji, hj1⟩
          have hcol_lt : (T.symm j).val.2.val < (T.symm i).val.2.val := by
            by_contra hge
            rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hlt
            · have : T.symm j = T.symm i := by
                apply Subtype.ext; apply Prod.ext <;> ext <;> omega
              have hjeq := T.symm.injective this
              subst hjeq
              exact lt_irrefl _ hji
            · have hord := hT (T.symm i) (T.symm j)
                (Or.inl ⟨by ext; omega, by exact hlt⟩)
              rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hord
              have : i.val < j.val := hord
              omega
          refine ⟨⟨(T.symm j).val.2.val, hcol_lt⟩, ?_⟩
          apply T.symm.injective
          rw [Equiv.symm_apply_apply]
          apply Subtype.ext; apply Prod.ext
          · ext; exact hj1.symm
          · rfl
        · rintro ⟨k, rfl⟩
          rw [Equiv.symm_apply_apply]
          refine ⟨?_, rfl⟩
          have hord := hT ⟨(1, ⟨k.val, by have hk := k.isLt; omega⟩),
              Or.inr ⟨rfl, by show k.val < n; have hk := k.isLt; omega⟩⟩ (T.symm i)
            (Or.inl ⟨by ext; exact h1.symm, by show k.val < (T.symm i).val.2.val; exact k.isLt⟩)
          rw [Equiv.apply_symm_apply] at hord
          exact hord
      rw [hset, Finset.card_image_of_injective _ (fun k₁ k₂ h => by
        have h' := congrArg (fun c : Cells n => c.val.2.val) (T.injective h)
        ext; dsimp at h'; exact h'), Finset.card_fin]

private lemma tableauPolynomial_eq_formula (n : ℕ) (hn : 0 < n) :
    tableauPolynomial n =
      qChoose (3 * n) n - (if 2 ≤ n then qChoose (3 * n) (n - 2) else 0) := by
  classical
  rw [← ballotWords_sum_formula n hn]
  unfold tableauPolynomial
  refine Finset.sum_nbij' (fun T => toWord T) (fun w =>
      if hw : w ∈ ballotWords (2 * n) n then ofWord w hw else Fintype.equivFinOfCardEq (cells_card n))
    ?_ ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    exact toWord_in_ballot T hT
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, dif_pos hw]
    exact ofWord_isStandard w hw
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    simp only [dif_pos (toWord_in_ballot T hT)]
    exact ofWord_toWord T hT
  · intro w hw
    simp only [dif_pos hw]
    exact toWord_ofWord w hw
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    have hw := toWord_in_ballot T hT
    have h1 := majorIndex_ofWord (toWord T) hw
    rw [ofWord_toWord T hT] at h1
    rw [h1]

/-! ### Part 3: `q`-binomial theorem, `q`-Lucas theorem, and `forest` divisibility -/

private lemma tri_succ (k : ℕ) : k + k * (k - 1) / 2 = (k + 1) * k / 2 := by
  have hev : 2 ∣ k * (k - 1) := by
    cases k with
    | zero => simp
    | succ k =>
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨(k + 1) * m, by rw [Nat.add_sub_cancel, hm]; ring⟩
      · exact ⟨(m + 1) * k, by rw [Nat.add_sub_cancel, hm]; ring⟩
  have hev2 : 2 ∣ (k + 1) * k := by
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨(k + 1) * m, by rw [hm]; ring⟩
    · exact ⟨(m + 1) * k, by rw [hm]; ring⟩
  rcases hev with ⟨a, ha⟩
  rcases hev2 with ⟨b, hb⟩
  have ha' : k * (k - 1) / 2 = a := by omega
  have hb' : (k + 1) * k / 2 = b := by omega
  rw [ha', hb']
  cases k with
  | zero => omega
  | succ k =>
    have h : (k + 1) * (k + 1 - 1) + 2 * (k + 1) = (k + 1 + 1) * (k + 1) := by
      rw [Nat.add_sub_cancel]; ring
    omega

private lemma qBinomial_eval (z : ℂ) (N : ℕ) :
    ∏ j ∈ Finset.range N, (1 + C (z ^ j) * X) =
      ∑ k ∈ Finset.range (N + 1), C (z ^ (k * (k - 1) / 2) * (qChoose N k).eval z) * X ^ k := by
  induction N with
  | zero => simp [qChoose]
  | succ N ih =>
    rw [Finset.prod_range_succ, ih]
    rw [mul_add, mul_one]
    have hmul : (∑ k ∈ Finset.range (N + 1),
          C (z ^ (k * (k - 1) / 2) * (qChoose N k).eval z) * X ^ k) * (C (z ^ N) * X) =
        ∑ k ∈ Finset.range (N + 1),
          C (z ^ N * z ^ (k * (k - 1) / 2) * (qChoose N k).eval z) * X ^ (k + 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      calc
        C (z ^ (k * (k - 1) / 2) * (qChoose N k).eval z) * X ^ k * (C (z ^ N) * X)
          = (C (z ^ N) * C (z ^ (k * (k - 1) / 2) * (qChoose N k).eval z)) * (X ^ k * X) := by ring
        _ = C (z ^ N * z ^ (k * (k - 1) / 2) * (qChoose N k).eval z) * X ^ (k + 1) := by
            rw [← C_mul, ← pow_succ]; ring
    rw [hmul, Finset.sum_range_succ' (fun k => C (z ^ (k * (k - 1) / 2) * (qChoose N k).eval z) * X ^ k)]
    rw [Finset.sum_range_succ (fun k => C (z ^ N * z ^ (k * (k - 1) / 2) * (qChoose N k).eval z) * X ^ (k + 1))]
    rw [Finset.sum_range_succ' (fun k => C (z ^ (k * (k - 1) / 2) * (qChoose (N + 1) k).eval z) * X ^ k)]
    rw [Finset.sum_range_succ]
    simp only [Nat.zero_sub, Nat.zero_mul, Nat.zero_div, pow_zero, qChoose_zero_right, eval_one,
      mul_one, qChoose_self]
    have htop : z ^ N * z ^ (N * (N - 1) / 2) = z ^ ((N + 1) * N / 2) := by
      rw [← pow_add, tri_succ]
    rw [Nat.add_sub_cancel, htop]
    have hmid : ∑ k ∈ Finset.range N,
          C (z ^ ((k + 1) * k / 2) * (qChoose N (k + 1)).eval z) * X ^ (k + 1) +
        ∑ k ∈ Finset.range N,
          C (z ^ N * z ^ (k * (k - 1) / 2) * (qChoose N k).eval z) * X ^ (k + 1) =
        ∑ k ∈ Finset.range N,
          C (z ^ ((k + 1) * k / 2) * (qChoose (N + 1) (k + 1)).eval z) * X ^ (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkN : k < N := Finset.mem_range.mp hk
      have hexp : N + k * (k - 1) / 2 = (N - k) + (k + 1) * k / 2 := by
        have := tri_succ k
        omega
      have hzpow : z ^ N * z ^ (k * (k - 1) / 2) = z ^ (N - k) * z ^ ((k + 1) * k / 2) := by
        rw [← pow_add, ← pow_add, hexp]
      rw [hzpow, qChoose_succ_succ N k]
      simp only [eval_add, eval_mul, eval_pow, eval_X]
      rw [← add_mul, ← C_add]
      congr 1
      apply congrArg C
      ring
    calc
      (∑ k ∈ Finset.range N, C (z ^ ((k + 1) * k / 2) * (qChoose N (k + 1)).eval z) * X ^ (k + 1) + 1) +
          (∑ k ∈ Finset.range N, C (z ^ N * z ^ (k * (k - 1) / 2) * (qChoose N k).eval z) * X ^ (k + 1) +
            C (z ^ ((N + 1) * N / 2)) * X ^ (N + 1))
        = (∑ k ∈ Finset.range N, C (z ^ ((k + 1) * k / 2) * (qChoose N (k + 1)).eval z) * X ^ (k + 1) +
            ∑ k ∈ Finset.range N, C (z ^ N * z ^ (k * (k - 1) / 2) * (qChoose N k).eval z) * X ^ (k + 1)) +
            C (z ^ ((N + 1) * N / 2)) * X ^ (N + 1) + 1 := by ring
      _ = ∑ k ∈ Finset.range N, C (z ^ ((k + 1) * k / 2) * (qChoose (N + 1) (k + 1)).eval z) * X ^ (k + 1) +
            C (z ^ ((N + 1) * N / 2)) * X ^ (N + 1) + 1 := by rw [hmid]

private lemma X_pow_sub_one_eq_prod {z : ℂ} {d : ℕ} (hd : 1 ≤ d) (hz : IsPrimitiveRoot z d) :
    ∏ j ∈ Finset.range d, (X - C (z ^ j)) = X ^ d - 1 := by
  have hdvd : (∏ j ∈ Finset.range d, (X - C (z ^ j))) ∣ (X ^ d - 1) := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro i hi j hj hij
      rw [Finset.coe_range, Set.mem_Iio] at hi hj
      refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub ?_
      refine IsUnit.mk0 _ (sub_ne_zero.mpr ?_)
      intro heq
      have hne : z ^ i ≠ z ^ j := fun h => hij (hz.pow_inj hi hj h)
      exact hne heq
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Polynomial.dvd_iff_isRoot]
      simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_one]
      rw [← pow_mul, mul_comm j d, pow_mul, hz.pow_eq_one, one_pow, sub_self]
  rcases hdvd with ⟨q, hq⟩
  have hmonic_lhs : (∏ j ∈ Finset.range d, (X - C (z ^ j))).Monic :=
    monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hmonic_rhs : (X ^ d - 1 : Polynomial ℂ).Monic := monic_X_pow_sub_C _ (by omega)
  have hdeg_lhs : (∏ j ∈ Finset.range d, (X - C (z ^ j))).natDegree = d := by
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hdeg_rhs : (X ^ d - 1 : Polynomial ℂ).natDegree = d := natDegree_X_pow_sub_C
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq
    exact hmonic_rhs.ne_zero hq
  have hdeg_q : q.natDegree = 0 := by
    have hdeg := congrArg natDegree hq
    rw [hdeg_rhs, natDegree_mul hmonic_lhs.ne_zero hq0, hdeg_lhs] at hdeg
    omega
  have hq_monic : q.Monic := by
    have := congrArg leadingCoeff hq
    rw [hmonic_rhs.leadingCoeff, leadingCoeff_mul, hmonic_lhs.leadingCoeff, one_mul] at this
    exact this.symm
  have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hdeg_q
  rw [hq1, mul_one] at hq
  exact hq.symm

private lemma prod_one_add_pow {z : ℂ} {d : ℕ} (hd : 1 ≤ d) (hz : IsPrimitiveRoot z d) :
    ∏ j ∈ Finset.range d, (1 + C (z ^ j) * X) = 1 - (-X) ^ d := by
  apply Polynomial.funext
  intro y
  simp only [eval_prod, eval_add, eval_one, eval_mul, eval_C, eval_X, eval_sub, eval_pow, eval_neg]
  by_cases hy : y = 0
  · subst hy
    simp [show d ≠ 0 by omega]
  · have hprod_eval := congrArg (Polynomial.eval (-y⁻¹)) (X_pow_sub_one_eq_prod hd hz)
    simp only [eval_prod, eval_sub, eval_X, eval_C, eval_pow, eval_one] at hprod_eval
    have hfac : ∀ j ∈ Finset.range d, 1 + z ^ j * y = (-y) * (-y⁻¹ - z ^ j) := by
      intro j _
      field_simp
      ring
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      hprod_eval]
    have hny : -y ≠ 0 := neg_ne_zero.mpr hy
    have h1 : (-y) ^ d * ((-y⁻¹) ^ d - 1) = (-y * (-y⁻¹)) ^ d - (-y) ^ d := by
      rw [mul_sub, ← mul_pow, mul_one]
    rw [h1, show -y * (-y⁻¹) = 1 by field_simp, one_pow]

private lemma z_pow_tri_mul {z : ℂ} {d : ℕ} (hd : 2 ≤ d) (hz : IsPrimitiveRoot z d) (m : ℕ) :
    z ^ ((m * d) * (m * d - 1) / 2) = (-1 : ℂ) ^ (m * (d - 1)) := by
  cases m with
  | zero => simp
  | succ m =>
    rcases Nat.even_or_odd d with ⟨e, he⟩ | ⟨e, he⟩
    · have he_pos : 0 < e := by omega
      have he_lt : e < d := by omega
      have hze2 : (z ^ e) ^ 2 = 1 := by
        rw [← pow_mul, show e * 2 = d by omega, hz.pow_eq_one]
      have hze_ne : z ^ e ≠ 1 := hz.pow_ne_one_of_pos_of_lt he_pos.ne' he_lt
      have hze : z ^ e = -1 := (sq_eq_one_iff.mp hze2).resolve_left hze_ne
      have htri : ((m + 1) * d) * ((m + 1) * d - 1) / 2 = e * ((m + 1) * ((m + 1) * d - 1)) := by
        have : ((m + 1) * d) * ((m + 1) * d - 1) = 2 * (e * ((m + 1) * ((m + 1) * d - 1))) := by
          rw [he]; ring
        omega
      rw [htri, pow_mul, hze]
      have hmod : (m + 1) * ((m + 1) * d - 1) % 2 = (m + 1) * (d - 1) % 2 := by
        have hpos_d : 1 ≤ (m + 1) * d := by nlinarith
        have h1 : ((m + 1) * d - 1) % 2 = 1 := by
          have : (m + 1) * d = 2 * ((m + 1) * e) := by rw [he]; ring
          omega
        have h2 : (d - 1) % 2 = 1 := by rw [he]; omega
        rw [Nat.mul_mod, h1, Nat.mul_mod (m + 1) (d - 1), h2]
      rcases Nat.even_or_odd ((m + 1) * ((m + 1) * d - 1)) with ⟨a, ha⟩ | ⟨a, ha⟩
      · have hb : Even ((m + 1) * (d - 1)) := by rw [Nat.even_iff]; omega
        rw [Even.neg_one_pow ⟨a, ha⟩, hb.neg_one_pow]
      · have hb : Odd ((m + 1) * (d - 1)) := by rw [Nat.odd_iff]; omega
        rw [Odd.neg_one_pow ⟨a, ha⟩, hb.neg_one_pow]
    · have hev : Even ((m + 1) * ((m + 1) * d - 1)) := by
        rcases Nat.even_or_odd (m + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨k * ((m + 1) * d - 1), by rw [hk]; ring⟩
        · have hmd : (m + 1) * d = 2 * (2 * k * e + k + e) + 1 := by rw [hk, he]; ring
          have : (m + 1) * d - 1 = 2 * (2 * k * e + k + e) := by omega
          exact ⟨(m + 1) * (2 * k * e + k + e), by rw [this]; ring⟩
      rcases hev with ⟨a, ha⟩
      have htri : ((m + 1) * d) * ((m + 1) * d - 1) / 2 = d * a := by
        have : ((m + 1) * d) * ((m + 1) * d - 1) = 2 * (d * a) := by
          calc ((m + 1) * d) * ((m + 1) * d - 1) = d * ((m + 1) * ((m + 1) * d - 1)) := by ring
            _ = d * (a + a) := by rw [ha]
            _ = 2 * (d * a) := by ring
        omega
      rw [htri, pow_mul, hz.pow_eq_one, one_pow]
      have hev_rhs : Even ((m + 1) * (d - 1)) := by
        have hd1 : d - 1 = 2 * e := by rw [he]; omega
        exact ⟨(m + 1) * e, by rw [hd1]; ring⟩
      exact hev_rhs.neg_one_pow.symm

private lemma tri_add (u v : ℕ) :
    (u + v) * (u + v - 1) / 2 = u * (u - 1) / 2 + u * v + v * (v - 1) / 2 := by
  have hev : ∀ k : ℕ, 2 ∣ k * (k - 1) := by
    intro k
    cases k with
    | zero => simp
    | succ k =>
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨(k + 1) * m, by rw [Nat.add_sub_cancel, hm]; ring⟩
      · exact ⟨(m + 1) * k, by rw [Nat.add_sub_cancel, hm]; ring⟩
  cases u with
  | zero => simp
  | succ u =>
    cases v with
    | zero => simp
    | succ v =>
      rcases hev (u + 1 + (v + 1)) with ⟨a, ha⟩
      rcases hev (u + 1) with ⟨b, hb⟩
      rcases hev (v + 1) with ⟨c, hc⟩
      have ha' : (u + 1 + (v + 1)) * (u + 1 + (v + 1) - 1) / 2 = a := by omega
      have hb' : (u + 1) * (u + 1 - 1) / 2 = b := by omega
      have hc' : (v + 1) * (v + 1 - 1) / 2 = c := by omega
      rw [ha', hb', hc']
      have h1 : (u + 1 + (v + 1)) * (u + 1 + (v + 1) - 1) =
          (u + 1) * (u + 1 - 1) + 2 * ((u + 1) * (v + 1)) + (v + 1) * (v + 1 - 1) := by
        rw [show u + 1 + (v + 1) - 1 = u + v + 1 by omega, Nat.add_sub_cancel, Nat.add_sub_cancel]
        ring
      omega

private lemma qLucas {z : ℂ} {d : ℕ} (hd : 2 ≤ d) (hz : IsPrimitiveRoot z d)
    (q r Bq Br : ℕ) (hr : r < d) (hBr : Br < d) :
    (qChoose (q * d + r) (Bq * d + Br)).eval z =
      if Br ≤ r then (Nat.choose q Bq : ℂ) * (qChoose r Br).eval z else 0 := by
  have hpow_shift : ∀ m j : ℕ, z ^ (m * d + j) = z ^ j := by
    intro m j
    rw [pow_add, mul_comm m d, pow_mul, hz.pow_eq_one, one_pow, one_mul]
  have hind : ∀ m : ℕ, ∏ j ∈ Finset.range (m * d), (1 + C (z ^ j) * X) =
      (1 - (-X) ^ d) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Finset.prod_range_add, ih, pow_succ]
      congr 1
      rw [← prod_one_add_pow (by omega : 1 ≤ d) hz]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hpow_shift m j]
  have hprod : ∏ j ∈ Finset.range (q * d + r), (1 + C (z ^ j) * X) =
      (1 - (-X) ^ d) ^ q * ∏ j ∈ Finset.range r, (1 + C (z ^ j) * X) := by
    rw [Finset.prod_range_add, hind q]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hpow_shift q j]
  have hbase : (1 - (-X) ^ d : Polynomial ℂ) = 1 + C ((-1 : ℂ) ^ (d - 1)) * X ^ d := by
    rw [neg_eq_neg_one_mul, mul_pow]
    have hpow : (-1 : Polynomial ℂ) ^ d = -C ((-1 : ℂ) ^ (d - 1)) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
      rw [C_pow, C_neg, C_1]
      ring
    rw [hpow]
    ring
  have hexp : (1 - (-X) ^ d : Polynomial ℂ) ^ q =
      ∑ m ∈ Finset.range (q + 1),
        C ((Nat.choose q m : ℂ) * (-1 : ℂ) ^ (m * (d - 1))) * X ^ (m * d) := by
    rw [hbase, add_comm 1 _, add_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [one_pow, mul_one, mul_pow, ← C_pow, ← pow_mul, ← pow_mul, mul_comm d m, mul_comm (d - 1) m,
      show (Nat.choose q m : Polynomial ℂ) = C (Nat.choose q m : ℂ) from by simp]
    rw [show C ((-1 : ℂ) ^ (m * (d - 1))) * X ^ (m * d) * C (Nat.choose q m : ℂ) =
        (C (Nat.choose q m : ℂ) * C ((-1 : ℂ) ^ (m * (d - 1)))) * X ^ (m * d) by ring]
    rw [← C_mul]
  rw [qBinomial_eval z (q * d + r), hexp, qBinomial_eval z r] at hprod
  have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff (Bq * d + Br)) hprod
  have hL : (∑ k ∈ Finset.range (q * d + r + 1),
        C (z ^ (k * (k - 1) / 2) * (qChoose (q * d + r) k).eval z) * X ^ k).coeff (Bq * d + Br) =
      if Bq * d + Br ≤ q * d + r then
        z ^ ((Bq * d + Br) * (Bq * d + Br - 1) / 2) * (qChoose (q * d + r) (Bq * d + Br)).eval z
      else 0 := by
    rw [finsetSum_coeff]
    by_cases hle : Bq * d + Br ≤ q * d + r
    · rw [if_pos hle, Finset.sum_eq_single (Bq * d + Br)]
      · rw [coeff_C_mul_X_pow, if_pos rfl]
      · intro k _ hkne; rw [coeff_C_mul_X_pow, if_neg hkne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [if_neg hle, Finset.sum_eq_zero]
      intro k hk
      rw [Finset.mem_range] at hk
      rw [coeff_C_mul_X_pow, if_neg (by omega)]
  have hR : ((∑ m ∈ Finset.range (q + 1),
          C ((Nat.choose q m : ℂ) * (-1 : ℂ) ^ (m * (d - 1))) * X ^ (m * d)) *
        (∑ s ∈ Finset.range (r + 1),
          C (z ^ (s * (s - 1) / 2) * (qChoose r s).eval z) * X ^ s)).coeff (Bq * d + Br) =
      if Bq ≤ q ∧ Br ≤ r then
        (Nat.choose q Bq : ℂ) * (-1 : ℂ) ^ (Bq * (d - 1)) *
          (z ^ (Br * (Br - 1) / 2) * (qChoose r Br).eval z)
      else 0 := by
    rw [Finset.sum_mul, finsetSum_coeff]
    have hterm : ∀ m ∈ Finset.range (q + 1),
        ((C ((Nat.choose q m : ℂ) * (-1 : ℂ) ^ (m * (d - 1))) * X ^ (m * d)) *
          (∑ s ∈ Finset.range (r + 1),
            C (z ^ (s * (s - 1) / 2) * (qChoose r s).eval z) * X ^ s)).coeff (Bq * d + Br) =
        if m = Bq ∧ Br ≤ r then
          (Nat.choose q Bq : ℂ) * (-1 : ℂ) ^ (Bq * (d - 1)) *
            (z ^ (Br * (Br - 1) / 2) * (qChoose r Br).eval z)
        else 0 := by
      intro m _
      rw [Finset.mul_sum, finsetSum_coeff]
      by_cases hm : m = Bq ∧ Br ≤ r
      · rcases hm with ⟨hm_eq, hBrle⟩
        rw [if_pos ⟨hm_eq, hBrle⟩, Finset.sum_eq_single Br]
        · rw [hm_eq]
          rw [show C ((Nat.choose q Bq : ℂ) * (-1 : ℂ) ^ (Bq * (d - 1))) * X ^ (Bq * d) *
              (C (z ^ (Br * (Br - 1) / 2) * (qChoose r Br).eval z) * X ^ Br) =
              C ((Nat.choose q Bq : ℂ) * (-1 : ℂ) ^ (Bq * (d - 1)) *
                (z ^ (Br * (Br - 1) / 2) * (qChoose r Br).eval z)) * X ^ (Bq * d + Br) by
              rw [mul_mul_mul_comm, ← C_mul, ← pow_add]]
          rw [coeff_C_mul_X_pow, if_pos rfl]
        · intro s hs hsne
          rw [Finset.mem_range] at hs
          rw [hm_eq]
          rw [show C ((Nat.choose q Bq : ℂ) * (-1 : ℂ) ^ (Bq * (d - 1))) * X ^ (Bq * d) *
              (C (z ^ (s * (s - 1) / 2) * (qChoose r s).eval z) * X ^ s) =
              C ((Nat.choose q Bq : ℂ) * (-1 : ℂ) ^ (Bq * (d - 1)) *
                (z ^ (s * (s - 1) / 2) * (qChoose r s).eval z)) * X ^ (Bq * d + s) by
              rw [mul_mul_mul_comm, ← C_mul, ← pow_add]]
          rw [coeff_C_mul_X_pow, if_neg (by omega)]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [if_neg hm, Finset.sum_eq_zero]
        intro s hs
        rw [Finset.mem_range] at hs
        rw [show C ((Nat.choose q m : ℂ) * (-1 : ℂ) ^ (m * (d - 1))) * X ^ (m * d) *
            (C (z ^ (s * (s - 1) / 2) * (qChoose r s).eval z) * X ^ s) =
            C ((Nat.choose q m : ℂ) * (-1 : ℂ) ^ (m * (d - 1)) *
              (z ^ (s * (s - 1) / 2) * (qChoose r s).eval z)) * X ^ (m * d + s) by
            rw [mul_mul_mul_comm, ← C_mul, ← pow_add]]
        have hneq : m * d + s ≠ Bq * d + Br := by
          intro heq
          have : m = Bq ∧ s = Br := by
            have hd_pos : 0 < d := by omega
            have h1 : (m * d + s) / d = m := by
              rw [mul_comm m d, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt (by omega)]; omega
            have h2 : (Bq * d + Br) / d = Bq := by
              rw [mul_comm Bq d, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hBr]; omega
            have hm_eq' : m = Bq := by rw [← h1, heq, h2]
            subst hm_eq'
            exact ⟨rfl, by omega⟩
          exact hm ⟨this.1, by omega⟩
        rw [coeff_C_mul_X_pow, if_neg hneq.symm]
    rw [Finset.sum_congr rfl hterm]
    by_cases hcond : Bq ≤ q ∧ Br ≤ r
    · rw [if_pos hcond, Finset.sum_eq_single Bq]
      · simp [hcond.2]
      · intro m _ hmne; simp [hmne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [if_neg hcond, Finset.sum_eq_zero]
      intro m hm
      rw [Finset.mem_range] at hm
      split_ifs with h
      · exact absurd ⟨by omega, h.2⟩ hcond
      · rfl
  rw [hL, hR] at hcoeff
  by_cases hle : Bq * d + Br ≤ q * d + r
  · rw [if_pos hle] at hcoeff
    have hBq : Bq ≤ q := by
      by_contra hgt
      have : q + 1 ≤ Bq := by omega
      have : (q + 1) * d ≤ Bq * d := Nat.mul_le_mul_right d this
      rw [Nat.succ_mul] at this
      omega
    by_cases hBrle : Br ≤ r
    · rw [if_pos ⟨hBq, hBrle⟩] at hcoeff
      rw [if_pos hBrle]
      have htri : z ^ ((Bq * d + Br) * (Bq * d + Br - 1) / 2) =
          (-1 : ℂ) ^ (Bq * (d - 1)) * z ^ (Br * (Br - 1) / 2) := by
        have hz_mul : z ^ (Bq * d * Br) = 1 := by
          rw [show Bq * d * Br = d * (Bq * Br) by ring, pow_mul, hz.pow_eq_one, one_pow]
        rw [tri_add (Bq * d) Br, pow_add, pow_add, z_pow_tri_mul hd hz Bq, hz_mul, mul_one]
      rw [htri] at hcoeff
      have hnz1 : (-1 : ℂ) ^ (Bq * (d - 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hnz2 : z ^ (Br * (Br - 1) / 2) ≠ 0 := pow_ne_zero _ (hz.ne_zero (by omega))
      have hcoeff' : ((-1 : ℂ) ^ (Bq * (d - 1)) * z ^ (Br * (Br - 1) / 2)) *
            (qChoose (q * d + r) (Bq * d + Br)).eval z =
          ((-1 : ℂ) ^ (Bq * (d - 1)) * z ^ (Br * (Br - 1) / 2)) *
            ((Nat.choose q Bq : ℂ) * (qChoose r Br).eval z) := by
        linear_combination hcoeff
      exact mul_left_cancel₀ (mul_ne_zero hnz1 hnz2) hcoeff'
    · rw [if_neg (by tauto)] at hcoeff
      rw [if_neg hBrle]
      have hnz : z ^ ((Bq * d + Br) * (Bq * d + Br - 1) / 2) ≠ 0 :=
        pow_ne_zero _ (hz.ne_zero (by omega))
      exact (mul_eq_zero.mp hcoeff).resolve_left hnz
  · rw [qChoose_gt (by omega), eval_zero]
    by_cases hBrle : Br ≤ r
    · rw [if_pos hBrle]
      have hBq_gt : q < Bq := by
        by_contra hle_q
        have : Bq * d ≤ q * d := Nat.mul_le_mul_right d (by omega)
        omega
      rw [Nat.choose_eq_zero_of_lt hBq_gt]
      simp
    · rw [if_neg hBrle]

/-! ### Part 3b: Divisibility via squarefreeness and roots in `ℂ` -/

private lemma X_pow_sub_one_separable (m : ℕ) (hm : 0 < m) :
    (X ^ m - 1 : Polynomial ℂ).Separable := by
  rw [Polynomial.Separable]
  refine ⟨-(1 : Polynomial ℂ), C ((m : ℂ)⁻¹) * X, ?_⟩
  have hderiv : derivative (X ^ m - 1 : Polynomial ℂ) = C (m : ℂ) * X ^ (m - 1) := by
    simp [derivative_X_pow]
  rw [hderiv]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc
    -(1 : Polynomial ℂ) * (X ^ m - 1) + C (m : ℂ)⁻¹ * X * (C (m : ℂ) * X ^ (m - 1))
      = -(X ^ m) + 1 + (C (m : ℂ)⁻¹ * C (m : ℂ)) * (X * X ^ (m - 1)) := by ring
    _ = -(X ^ m) + 1 + 1 * X ^ m := by
        rw [← C_mul, inv_mul_cancel₀ hm0, C_1, ← pow_succ', show (m - 1) + 1 = m by omega]
    _ = 1 := by ring

private lemma dvd_of_squarefree_of_forall_root (p f : Polynomial ℂ) (hp : Squarefree p)
    (hroots : ∀ z : ℂ, p.IsRoot z → f.IsRoot z) : p ∣ f := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p f with
  | h deg ih =>
    rcases Nat.eq_zero_or_pos deg with rfl | hdeg
    · have hp0 : p ≠ 0 := hp.ne_zero
      have hC : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hn
      have hc0 : p.coeff 0 ≠ 0 := by
        intro hc
        rw [hc, C_0] at hC
        exact hp0 hC
      have hunit : IsUnit p := by
        rw [hC]
        exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hc0)
      exact hunit.dvd
    · have hdeg_ne : p.degree ≠ 0 := by
        intro h0
        have := congrArg natDegree (Polynomial.eq_C_of_degree_le_zero h0.le)
        simp at this
        omega
      obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_root p hdeg_ne
      have hz₀_f : f.IsRoot z₀ := hroots z₀ hz₀
      obtain ⟨p', hp'⟩ := Polynomial.dvd_iff_isRoot.mpr hz₀
      obtain ⟨f', hf'⟩ := Polynomial.dvd_iff_isRoot.mpr hz₀_f
      have hp'sq : Squarefree p' := hp.squarefree_of_dvd ⟨X - C z₀, by rw [hp', mul_comm]⟩
      have hp'_nz : ¬ p'.IsRoot z₀ := by
        intro hr
        obtain ⟨p'', hp''⟩ := Polynomial.dvd_iff_isRoot.mpr hr
        have hdvd2 : (X - C z₀) ^ 2 ∣ p := ⟨p'', by rw [hp', hp'']; ring⟩
        have hunit2 := hp (X - C z₀) (by rw [← sq]; exact hdvd2)
        have hdeg1 : (X - C z₀).natDegree = 1 := natDegree_X_sub_C z₀
        have := natDegree_eq_zero_of_isUnit hunit2
        omega
      have hp'_deg : p'.natDegree < deg := by
        have hp'0 : p' ≠ 0 := hp'sq.ne_zero
        have h1 : p.natDegree = (X - C z₀).natDegree + p'.natDegree := by
          rw [hp', natDegree_mul (X_sub_C_ne_zero z₀) hp'0]
        rw [natDegree_X_sub_C] at h1
        omega
      have hdvd' : p' ∣ f' := by
        refine ih p'.natDegree hp'_deg p' f' hp'sq ?_ rfl
        intro z hz
        have hzp : p.IsRoot z := by
          rw [IsRoot, hp', eval_mul, hz.eq_zero, mul_zero]
        have hzf := hroots z hzp
        rw [IsRoot, hf', eval_mul, eval_sub, eval_X, eval_C] at hzf
        have hne : z ≠ z₀ := by
          intro heq; subst heq; exact hp'_nz hz
        exact (mul_eq_zero.mp hzf).resolve_left (sub_ne_zero.mpr hne)
      rcases hdvd' with ⟨q, hq⟩
      exact ⟨q, by rw [hf', hp', hq]; ring⟩

private lemma qInteger_dvd_forest_num (n : ℕ) :
    qInteger (2 * n + 2) ∣ qInteger (n + 2) * qChoose (3 * n + 1) n := by
  have hsq : Squarefree (qInteger (2 * n + 2)) := by
    have hsep := X_pow_sub_one_separable (2 * n + 2) (by omega)
    exact hsep.squarefree.squarefree_of_dvd ⟨X - 1, by rw [← qInteger_mul_X_sub_one, mul_comm]⟩
  refine dvd_of_squarefree_of_forall_root _ _ hsq fun z hz => ?_
  rw [IsRoot] at hz
  have hz_ne : z ≠ 1 := by
    intro h1; subst h1
    rw [qInteger_eval_one] at hz
    norm_cast at hz
  have hzpow : z ^ (2 * n + 2) = 1 := (qInteger_eval_eq_zero_iff (2 * n + 2) hz_ne).mp hz
  set d := orderOf z
  have hd_pos : 0 < d := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * n + 2, by omega, hzpow⟩)
  have hd_ne1 : d ≠ 1 := by
    intro h1
    have : z ^ 1 = 1 := by rw [← h1]; exact pow_orderOf_eq_one z
    exact hz_ne (by simpa using this)
  have hd2 : 2 ≤ d := by omega
  have hprim : IsPrimitiveRoot z d := IsPrimitiveRoot.orderOf z
  have hd_dvd : d ∣ 2 * n + 2 := orderOf_dvd_of_pow_eq_one hzpow
  rw [IsRoot, eval_mul]
  by_cases hdvd_n1 : d ∣ n + 1
  · rcases hdvd_n1 with ⟨k, hk⟩
    have hk_pos : 1 ≤ k := by
      cases k with
      | zero => simp at hk
      | succ k => omega
    have hkd : k * d = n + 1 := by linarith
    have hq1 : 3 * n + 1 = (3 * k - 1) * d + (d - 2) := by
      have h3 : (3 * k - 1) * d = 3 * k * d - d := Nat.sub_mul (3 * k) 1 d |>.trans (by simp)
      have hge : d ≤ 3 * (n + 1) := by nlinarith
      rw [h3, show 3 * k * d = 3 * (n + 1) by rw [mul_assoc, hkd]]
      omega
    have hn1 : n = (k - 1) * d + (d - 1) := by
      have h1 : (k - 1) * d = k * d - d := Nat.sub_mul k 1 d |>.trans (by simp)
      have hge : d ≤ n + 1 := by nlinarith
      rw [h1, hkd]
      omega
    have hql := qLucas hd2 hprim (3 * k - 1) (d - 2) (k - 1) (d - 1) (by omega) (by omega)
    rw [← hq1, ← hn1] at hql
    rw [if_neg (by omega)] at hql
    rw [hql, mul_zero]
  · by_cases hd_eq2 : d = 2
    · rw [hd_eq2] at hprim
      have hn_even : Even n := by
        rw [Nat.even_iff]
        by_contra hodd
        have : 2 ∣ n + 1 := by omega
        exact hdvd_n1 (hd_eq2 ▸ this)
      have hn2_even : 2 ∣ n + 2 := by
        rcases hn_even with ⟨k, hk⟩
        exact ⟨k + 1, by omega⟩
      have hqint : (qInteger (n + 2)).eval z = 0 := by
        rw [qInteger_eval_eq_zero_iff (n + 2) hz_ne]
        rcases hn2_even with ⟨k, hk⟩
        rw [hk, pow_mul, hprim.pow_eq_one, one_pow]
      rw [hqint, zero_mul]
    · have hd_even : 2 ∣ d := by
        rcases hd_dvd with ⟨m, hm⟩
        rcases Nat.even_or_odd d with ⟨e, he⟩ | ⟨e, he⟩
        · exact ⟨e, by omega⟩
        · exfalso
          have hm_even : 2 ∣ m := by
            rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
            · exact ⟨k, by omega⟩
            · exfalso
              have hdm : d * m = 2 * (n + 1) := by linarith
              have hodd : Odd (d * m) := (Nat.odd_iff.mpr (by omega)).mul (Nat.odd_iff.mpr (by omega))
              have hev : Even (d * m) := ⟨n + 1, by omega⟩
              exact (Nat.not_odd_iff_even.mpr hev) hodd
          rcases hm_even with ⟨k, hk⟩
          have : n + 1 = d * k := by nlinarith
          exact hdvd_n1 ⟨k, this⟩
      rcases hd_even with ⟨e, he⟩
      have he2 : 2 ≤ e := by omega
      have he_dvd : e ∣ n + 1 := by
        rcases hd_dvd with ⟨m, hm⟩
        exact ⟨m, by nlinarith⟩
      rcases he_dvd with ⟨m, hm⟩
      have hm_odd : Odd m := by
        rw [Nat.odd_iff]
        by_contra hme
        have : 2 ∣ m := by omega
        rcases this with ⟨k, hk⟩
        exact hdvd_n1 ⟨k, by rw [hm, hk, he]; ring⟩
      rcases hm_odd with ⟨k, hk⟩
      have hmeq : (2 * k + 1) * e = n + 1 := by rw [hm, hk, mul_comm]
      have hed : 2 * e = d := by omega
      have hq1_aux : (3 * k + 1) * d + e = 3 * n + 3 := by nlinarith
      have hq1 : 3 * n + 1 = (3 * k + 1) * d + (e - 2) := by omega
      have hn1_aux : k * d + e = n + 1 := by nlinarith
      have hn1 : n = k * d + (e - 1) := by omega
      have hql := qLucas hd2 hprim (3 * k + 1) (e - 2) k (e - 1) (by omega) (by omega)
      rw [← hq1, ← hn1] at hql
      rw [if_neg (by omega)] at hql
      rw [hql, mul_zero]

/-! ### Part 4: Evaluation at `n`-th and `(n+2)`-th roots of unity -/

private lemma choose_mul_eq (n k : ℕ) :
    (k + 1) * Nat.choose n (k + 1) = (n - k) * Nat.choose n k := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      by_cases hkn : k + 1 ≤ n
      · have h1 := ih (k + 1)
        have h2 := ih k
        rw [Nat.choose_succ_succ n (k + 1), Nat.choose_succ_succ n k]
        rw [show n + 1 - (k + 1) = n - k by omega]
        zify [show k + 1 ≤ n by omega, show k ≤ n by omega] at h1 h2 ⊢
        linear_combination h1 + h2
      · by_cases hnk : n = k
        · subst hnk; simp
        · rw [Nat.choose_eq_zero_of_lt (by omega : n + 1 < k + 2),
            Nat.choose_eq_zero_of_lt (by omega : n + 1 < k + 1)]
          simp

private lemma succ_choose_mul (m k : ℕ) (hk : k ≤ m) :
    (m + 1) * Nat.choose m k = (k + 1) * Nat.choose (m + 1) (k + 1) := by
  have h := choose_mul_eq m k
  rw [Nat.choose_succ_succ m k, mul_add, h, ← add_mul, show k + 1 + (m - k) = m + 1 by omega]

private lemma nat_choose_ratio_one (n : ℕ) (hn : 2 ≤ n) :
    ((2 * n + 2 : ℂ) * ((Nat.choose (3 * n) n : ℂ) - (Nat.choose (3 * n) (n - 2) : ℂ))) =
      (n + 2 : ℂ) * (Nat.choose (3 * n + 1) n : ℂ) := by
  have h1 : (2 * n + 1) * Nat.choose (3 * n + 1) n = (3 * n + 1) * Nat.choose (3 * n) n := by
    have h := succ_choose_mul (3 * n) (2 * n) (by omega)
    rw [← Nat.choose_symm (by omega : 2 * n ≤ 3 * n), show 3 * n - 2 * n = n by omega] at h
    rw [← Nat.choose_symm (by omega : 2 * n + 1 ≤ 3 * n + 1),
      show 3 * n + 1 - (2 * n + 1) = n by omega] at h
    exact h.symm
  have h2 : n * Nat.choose (3 * n) n = (2 * n + 1) * Nat.choose (3 * n) (n - 1) := by
    have h := choose_mul_eq (3 * n) (n - 1)
    rw [show n - 1 + 1 = n by omega, show 3 * n - (n - 1) = 2 * n + 1 by omega] at h
    exact h
  have h3 : (n - 1) * Nat.choose (3 * n) (n - 1) = (2 * n + 2) * Nat.choose (3 * n) (n - 2) := by
    have h := choose_mul_eq (3 * n) (n - 2)
    rw [show n - 2 + 1 = n - 1 by omega, show 3 * n - (n - 2) = 2 * n + 2 by omega] at h
    exact h
  have h23 : n * (n - 1) * Nat.choose (3 * n) n =
      (2 * n + 1) * (2 * n + 2) * Nat.choose (3 * n) (n - 2) := by
    calc n * (n - 1) * Nat.choose (3 * n) n
        = (n - 1) * (n * Nat.choose (3 * n) n) := by ring
      _ = (n - 1) * ((2 * n + 1) * Nat.choose (3 * n) (n - 1)) := by rw [h2]
      _ = (2 * n + 1) * ((n - 1) * Nat.choose (3 * n) (n - 1)) := by ring
      _ = (2 * n + 1) * ((2 * n + 2) * Nat.choose (3 * n) (n - 2)) := by rw [h3]
      _ = (2 * n + 1) * (2 * n + 2) * Nat.choose (3 * n) (n - 2) := by ring
  have h1c : ((2 * n + 1 : ℂ)) * (Nat.choose (3 * n + 1) n : ℂ) =
      ((3 * n + 1 : ℂ)) * (Nat.choose (3 * n) n : ℂ) := by
    exact_mod_cast h1
  have h23c : ((n : ℂ) * ((n : ℂ) - 1)) * (Nat.choose (3 * n) n : ℂ) =
      ((2 * n + 1 : ℂ) * (2 * n + 2 : ℂ)) * (Nat.choose (3 * n) (n - 2) : ℂ) := by
    have hn1 : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← hn1]
    exact_mod_cast h23
  have h2n1_ne : (2 * (n : ℂ) + 1) ≠ 0 := by
    have : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
    exact_mod_cast this.ne'
  apply mul_left_cancel₀ h2n1_ne
  calc
    (2 * (n : ℂ) + 1) * ((2 * n + 2 : ℂ) * ((Nat.choose (3 * n) n : ℂ) - (Nat.choose (3 * n) (n - 2) : ℂ)))
      = (2 * n + 1) * (2 * n + 2) * (Nat.choose (3 * n) n : ℂ) -
          (2 * n + 1) * (2 * n + 2) * (Nat.choose (3 * n) (n - 2) : ℂ) := by ring
    _ = (2 * n + 1) * (2 * n + 2) * (Nat.choose (3 * n) n : ℂ) -
          (n * (n - 1)) * (Nat.choose (3 * n) n : ℂ) := by rw [h23c]
    _ = (n + 2) * ((3 * n + 1) * (Nat.choose (3 * n) n : ℂ)) := by ring
    _ = (n + 2) * ((2 * n + 1) * (Nat.choose (3 * n + 1) n : ℂ)) := by rw [← h1c]
    _ = (2 * n + 1) * ((n + 2 : ℂ) * (Nat.choose (3 * n + 1) n : ℂ)) := by ring

private lemma nat_choose_ratio_two (q : ℕ) (hq : 1 ≤ q) :
    (4 * q + 2 : ℂ) * ((Nat.choose (3 * q) q : ℂ) - (Nat.choose (3 * q) (q - 1) : ℂ)) =
      (2 * q + 2 : ℂ) * (Nat.choose (3 * q) q : ℂ) := by
  have h1 : q * Nat.choose (3 * q) q = (2 * q + 1) * Nat.choose (3 * q) (q - 1) := by
    have h := choose_mul_eq (3 * q) (q - 1)
    rw [show q - 1 + 1 = q by omega, show 3 * q - (q - 1) = 2 * q + 1 by omega] at h
    exact h
  have h1c : (q : ℂ) * (Nat.choose (3 * q) q : ℂ) =
      (2 * q + 1 : ℂ) * (Nat.choose (3 * q) (q - 1) : ℂ) := by
    exact_mod_cast h1
  calc
    (4 * (q : ℂ) + 2) * ((Nat.choose (3 * q) q : ℂ) - (Nat.choose (3 * q) (q - 1) : ℂ))
      = 2 * ((2 * q + 1) * (Nat.choose (3 * q) q : ℂ) -
          (2 * q + 1) * (Nat.choose (3 * q) (q - 1) : ℂ)) := by ring
    _ = 2 * ((2 * q + 1) * (Nat.choose (3 * q) q : ℂ) -
          q * (Nat.choose (3 * q) q : ℂ)) := by rw [h1c]
    _ = (2 * q + 2 : ℂ) * (Nat.choose (3 * q) q : ℂ) := by ring

private lemma solution_aux :
    ∀ n : ℕ, 0 < n →
      ∃ forest : Polynomial ℂ,
        qInteger (2 * n + 2) * forest = qInteger (n + 2) * qChoose (3 * n + 1) n ∧
        ∀ z : ℂ, (z ^ n = 1 ∨ z ^ (n + 2) = 1) →
          (tableauPolynomial n).eval z = forest.eval z := by
  intro n hn
  obtain ⟨forest, hforest⟩ := qInteger_dvd_forest_num n
  refine ⟨forest, hforest.symm, fun z hz => ?_⟩
  rw [tableauPolynomial_eq_formula n hn]
  by_cases hz1 : z = 1
  · subst hz1
    have hfe := congrArg (Polynomial.eval 1) hforest.symm
    simp only [eval_mul, qInteger_eval_one, qChoose_eval_one] at hfe
    push_cast at hfe
    have hden_ne : (2 * (n : ℂ) + 2) ≠ 0 := by
      have : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
      exact_mod_cast this.ne'
    apply mul_left_cancel₀ hden_ne
    rw [hfe]
    by_cases hn2 : 2 ≤ n
    · simp only [hn2, ↓reduceIte, eval_sub, qChoose_eval_one]
      exact nat_choose_ratio_one n hn2
    · have hn1 : n = 1 := by omega
      subst hn1
      simp [qChoose_eval_one]
      norm_num
  · by_cases hzm1 : z = -1
    · subst hzm1
      have hneven : Even n := by
        rw [Nat.even_iff]
        rcases hz with hzn | hzn2
        · by_contra hodd
          have h1 : (-1 : ℂ) ^ n = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
          rw [h1] at hzn
          norm_num at hzn
        · by_contra hodd
          have h1 : (-1 : ℂ) ^ (n + 2) = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
          rw [h1] at hzn2
          norm_num at hzn2
      rcases hneven with ⟨q, hq⟩
      have hq1 : 1 ≤ q := by omega
      have hmulX : (X ^ (2 * n + 2) - 1) * forest = (X ^ (n + 2) - 1) * qChoose (3 * n + 1) n := by
        calc
          (X ^ (2 * n + 2) - 1) * forest
            = ((X - 1) * qInteger (2 * n + 2)) * forest := by rw [qInteger_mul_X_sub_one]
          _ = (X - 1) * (qInteger (2 * n + 2) * forest) := by ring
          _ = (X - 1) * (qInteger (n + 2) * qChoose (3 * n + 1) n) := by rw [hforest.symm]
          _ = ((X - 1) * qInteger (n + 2)) * qChoose (3 * n + 1) n := by ring
          _ = (X ^ (n + 2) - 1) * qChoose (3 * n + 1) n := by rw [qInteger_mul_X_sub_one]
      have hderiv := congrArg (fun p : Polynomial ℂ => (derivative p).eval (-1)) hmulX
      have hdL : (derivative ((X ^ (2 * n + 2) - 1) * forest)).eval (-1) =
          -(2 * (n : ℂ) + 2) * forest.eval (-1) := by
        rw [derivative_mul, derivative_sub, derivative_X_pow, derivative_one, sub_zero]
        simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_C]
        have he1 : (-1 : ℂ) ^ (2 * n + 2) = 1 := Even.neg_one_pow ⟨n + 1, by ring⟩
        have he2 : (-1 : ℂ) ^ (2 * n + 2 - 1) = -1 := Odd.neg_one_pow ⟨n, by omega⟩
        rw [he1, he2]
        push_cast
        ring
      have hdR : (derivative ((X ^ (n + 2) - 1) * qChoose (3 * n + 1) n)).eval (-1) =
          -((n : ℂ) + 2) * (qChoose (3 * n + 1) n).eval (-1) := by
        rw [derivative_mul, derivative_sub, derivative_X_pow, derivative_one, sub_zero]
        simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_C]
        have he1 : (-1 : ℂ) ^ (n + 2) = 1 := Even.neg_one_pow ⟨q + 1, by omega⟩
        have he2 : (-1 : ℂ) ^ (n + 2 - 1) = -1 := Odd.neg_one_pow ⟨q, by omega⟩
        rw [he1, he2]
        push_cast
        ring
      rw [hdL, hdR] at hderiv
      have hprim2 : IsPrimitiveRoot (-1 : ℂ) 2 := by
        rw [IsPrimitiveRoot.iff_def]
        refine ⟨by norm_num, fun l hl => ?_⟩
        by_contra hnot
        have : l % 2 = 1 := by omega
        have hl' : (-1 : ℂ) ^ l = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr this)
        rw [hl'] at hl
        norm_num at hl
      have hql1 := qLucas (by omega : 2 ≤ 2) hprim2 (3 * q) 1 q 0 (by omega) (by omega)
      rw [show 3 * q * 2 + 1 = 3 * n + 1 by omega, show q * 2 + 0 = n by omega,
        if_pos (by omega), qChoose_zero_right, eval_one, mul_one] at hql1
      have hql2 := qLucas (by omega : 2 ≤ 2) hprim2 (3 * q) 0 q 0 (by omega) (by omega)
      rw [show 3 * q * 2 + 0 = 3 * n by omega, show q * 2 + 0 = n by omega,
        if_pos (by omega), qChoose_zero_right, eval_one, mul_one] at hql2
      have hql3 := qLucas (by omega : 2 ≤ 2) hprim2 (3 * q) 0 (q - 1) 0 (by omega) (by omega)
      rw [show 3 * q * 2 + 0 = 3 * n by omega, show (q - 1) * 2 + 0 = n - 2 by omega,
        if_pos (by omega), qChoose_zero_right, eval_one, mul_one] at hql3
      have hn2 : 2 ≤ n := by omega
      simp only [hn2, ↓reduceIte, eval_sub, hql2, hql3]
      rw [hql1] at hderiv
      have hden_ne : (4 * (q : ℂ) + 2) ≠ 0 := by
        have : (0 : ℝ) < 4 * (q : ℝ) + 2 := by positivity
        exact_mod_cast this.ne'
      apply mul_left_cancel₀ hden_ne
      rw [nat_choose_ratio_two q hq1]
      have hq_cast : (n : ℂ) = 2 * (q : ℂ) := by exact_mod_cast (show n = 2 * q by omega)
      rw [hq_cast] at hderiv
      linear_combination hderiv
    · set d := orderOf z
      have hd_pos : 0 < d := by
        rcases hz with hzn | hzn2
        · exact orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hzn⟩)
        · exact orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n + 2, by omega, hzn2⟩)
      have hd_ne1 : d ≠ 1 := by
        intro h1
        have : z ^ 1 = 1 := by rw [← h1]; exact pow_orderOf_eq_one z
        exact hz1 (by simpa using this)
      have hd_ne2 : d ≠ 2 := by
        intro h2
        have hsq : z ^ 2 = 1 := by rw [← h2]; exact pow_orderOf_eq_one z
        rcases sq_eq_one_iff.mp hsq with h | h
        · exact hz1 h
        · exact hzm1 h
      have hd3 : 3 ≤ d := by omega
      have hprim : IsPrimitiveRoot z d := IsPrimitiveRoot.orderOf z
      rcases hz with hzn | hzn2
      · have hd_dvd : d ∣ n := orderOf_dvd_of_pow_eq_one hzn
        rcases hd_dvd with ⟨q, hq⟩
        have hq1 : 1 ≤ q := by
          cases q with
          | zero => simp at hq; omega
          | succ q => omega
        have hqint1 : (qInteger (2 * n + 2)).eval z = z + 1 := by
          have hmul := congrArg (Polynomial.eval z) (qInteger_mul_X_sub_one (2 * n + 2))
          simp only [eval_mul, eval_sub, eval_X, eval_one, eval_pow] at hmul
          have hz2 : z ^ (2 * n + 2) = z ^ 2 := by
            rw [pow_add, mul_comm 2 n, pow_mul, hzn, one_pow, one_mul]
          rw [hz2, show z ^ 2 - 1 = (z - 1) * (z + 1) by ring] at hmul
          exact mul_left_cancel₀ (sub_ne_zero.mpr hz1) hmul
        have hqint2 : (qInteger (n + 2)).eval z = z + 1 := by
          have hmul := congrArg (Polynomial.eval z) (qInteger_mul_X_sub_one (n + 2))
          simp only [eval_mul, eval_sub, eval_X, eval_one, eval_pow] at hmul
          have hz2 : z ^ (n + 2) = z ^ 2 := by
            rw [pow_add, hzn, one_mul]
          rw [hz2, show z ^ 2 - 1 = (z - 1) * (z + 1) by ring] at hmul
          exact mul_left_cancel₀ (sub_ne_zero.mpr hz1) hmul
        have hfe := congrArg (Polynomial.eval z) hforest.symm
        simp only [eval_mul, hqint1, hqint2] at hfe
        have hz1p : z + 1 ≠ 0 := by
          intro h
          exact hzm1 (eq_neg_of_add_eq_zero_left h)
        have hf_eq : forest.eval z = (qChoose (3 * n + 1) n).eval z :=
          mul_left_cancel₀ hz1p hfe
        rw [hf_eq]
        have hqd : q * d = n := by linarith
        have hql_rhs := qLucas (by omega : 2 ≤ d) hprim (3 * q) 1 q 0 (by omega) (by omega)
        rw [show 3 * q * d + 1 = 3 * n + 1 by linarith, hqd, add_zero,
          if_pos (by omega), qChoose_zero_right, eval_one, mul_one] at hql_rhs
        have hql_a := qLucas (by omega : 2 ≤ d) hprim (3 * q) 0 q 0 (by omega) (by omega)
        rw [show 3 * q * d + 0 = 3 * n by linarith, hqd, add_zero,
          if_pos (by omega), qChoose_zero_right, eval_one, mul_one] at hql_a
        have hn2 : 2 ≤ n := by nlinarith
        have hql_b := qLucas (by omega : 2 ≤ d) hprim (3 * q) 0 (q - 1) (d - 2)
          (by omega) (by omega)
        have hsub_n2 : (q - 1) * d + (d - 2) = n - 2 := by
          rw [Nat.sub_mul, one_mul, hqd]; have : d ≤ n := by nlinarith
          omega
        rw [show 3 * q * d + 0 = 3 * n by linarith, hsub_n2,
          if_neg (by omega)] at hql_b
        simp only [hn2, ↓reduceIte, eval_sub, hql_a, hql_b, hql_rhs, sub_zero]
      · have hd_dvd : d ∣ n + 2 := orderOf_dvd_of_pow_eq_one hzn2
        obtain ⟨q, hq⟩ := hd_dvd
        have hq1 : 1 ≤ q := by
          cases q with
          | zero => simp at hq
          | succ q => omega
        have hqd : q * d = n + 2 := by linarith
        have hqint2 : (qInteger (n + 2)).eval z = 0 :=
          (qInteger_eval_eq_zero_iff (n + 2) hz1).mpr hzn2
        have hqint1_ne : (qInteger (2 * n + 2)).eval z ≠ 0 := by
          rw [ne_eq, qInteger_eval_eq_zero_iff (2 * n + 2) hz1]
          intro hpow
          have hd_dvd2 : d ∣ 2 * n + 2 := orderOf_dvd_of_pow_eq_one hpow
          have hd_dvd : d ∣ n + 2 := ⟨q, hq⟩
          have hd_dvd_two : d ∣ 2 := by
            have h := Nat.dvd_sub (dvd_mul_of_dvd_right hd_dvd 2) hd_dvd2
            rwa [show 2 * (n + 2) - (2 * n + 2) = 2 by omega] at h
          have : d ≤ 2 := Nat.le_of_dvd (by omega) hd_dvd_two
          omega
        have hfe := congrArg (Polynomial.eval z) hforest.symm
        simp only [eval_mul, hqint2, zero_mul] at hfe
        have hf0 : forest.eval z = 0 := (mul_eq_zero.mp hfe).resolve_left hqint1_ne
        rw [hf0]
        by_cases hd_eq3 : d = 3
        · rw [hd_eq3] at hprim
          have hq_eq : 3 * q = n + 2 := by nlinarith
          have h3n : (3 * q - 2) * 3 + 0 = 3 * n := by
            rw [Nat.sub_mul]; omega
          have hn_eq : (q - 1) * 3 + 1 = n := by
            rw [Nat.sub_mul]; omega
          have hql_a := qLucas (by omega : 2 ≤ 3) hprim (3 * q - 2) 0 (q - 1) 1
            (by omega) (by omega)
          rw [h3n, hn_eq, if_neg (by omega)] at hql_a
          by_cases hn2 : 2 ≤ n
          · have hq2 : 2 ≤ q := by omega
            have hn2_eq : (q - 2) * 3 + 2 = n - 2 := by
              rw [Nat.sub_mul]; omega
            have hql_b := qLucas (by omega : 2 ≤ 3) hprim (3 * q - 2) 0 (q - 2) 2
              (by omega) (by omega)
            rw [h3n, hn2_eq, if_neg (by omega)] at hql_b
            simp only [hn2, ↓reduceIte, eval_sub, hql_a, hql_b, sub_zero]
          · simp [hn2, hql_a]
        · by_cases hd_eq4 : d = 4
          · rw [hd_eq4] at hprim
            have hq_eq : 4 * q = n + 2 := by nlinarith
            have h3n : (3 * q - 2) * 4 + 2 = 3 * n := by
              rw [Nat.sub_mul]; omega
            have hn_eq : (q - 1) * 4 + 2 = n := by
              rw [Nat.sub_mul]; omega
            have hql_a := qLucas (by omega : 2 ≤ 4) hprim (3 * q - 2) 2 (q - 1) 2
              (by omega) (by omega)
            rw [h3n, hn_eq, if_pos (by omega), qChoose_self, eval_one, mul_one] at hql_a
            have hn2 : 2 ≤ n := by omega
            have hn2_eq : (q - 1) * 4 + 0 = n - 2 := by
              rw [Nat.sub_mul]; omega
            have hql_b := qLucas (by omega : 2 ≤ 4) hprim (3 * q - 2) 2 (q - 1) 0
              (by omega) (by omega)
            rw [h3n, hn2_eq, if_pos (by omega), qChoose_zero_right, eval_one, mul_one] at hql_b
            simp only [hn2, ↓reduceIte, eval_sub, hql_a, hql_b, sub_self]
          · by_cases hd_eq5 : d = 5
            · rw [hd_eq5] at hprim
              have hq_eq : 5 * q = n + 2 := by nlinarith
              have h3n : (3 * q - 2) * 5 + 4 = 3 * n := by
                rw [Nat.sub_mul]; omega
              have hn_eq : (q - 1) * 5 + 3 = n := by
                rw [Nat.sub_mul]; omega
              have hql_a := qLucas (by omega : 2 ≤ 5) hprim (3 * q - 2) 4 (q - 1) 3
                (by omega) (by omega)
              rw [h3n, hn_eq, if_pos (by omega)] at hql_a
              have hn2 : 2 ≤ n := by omega
              have hn2_eq : (q - 1) * 5 + 1 = n - 2 := by
                rw [Nat.sub_mul]; omega
              have hql_b := qLucas (by omega : 2 ≤ 5) hprim (3 * q - 2) 4 (q - 1) 1
                (by omega) (by omega)
              rw [h3n, hn2_eq, if_pos (by omega)] at hql_b
              have hsym : qChoose 4 3 = qChoose 4 1 := by
                have := qChoose_symm (n := 4) (k := 3) (by omega)
                simpa using this
              simp only [hn2, ↓reduceIte, eval_sub, hql_a, hql_b, hsym, sub_self]
            · by_cases hd_eq6 : d = 6
              · rw [hd_eq6] at hprim
                have hq_eq : 6 * q = n + 2 := by nlinarith
                have h3n : (3 * q - 1) * 6 + 0 = 3 * n := by
                  rw [Nat.sub_mul]; omega
                have hn_eq : (q - 1) * 6 + 4 = n := by
                  rw [Nat.sub_mul]; omega
                have hql_a := qLucas (by omega : 2 ≤ 6) hprim (3 * q - 1) 0 (q - 1) 4
                  (by omega) (by omega)
                rw [h3n, hn_eq, if_neg (by omega)] at hql_a
                have hn2 : 2 ≤ n := by omega
                have hn2_eq : (q - 1) * 6 + 2 = n - 2 := by
                  rw [Nat.sub_mul]; omega
                have hql_b := qLucas (by omega : 2 ≤ 6) hprim (3 * q - 1) 0 (q - 1) 2
                  (by omega) (by omega)
                rw [h3n, hn2_eq, if_neg (by omega)] at hql_b
                simp only [hn2, ↓reduceIte, eval_sub, hql_a, hql_b, sub_zero]
              · have hd7 : 7 ≤ d := by omega
                have hd_le : d ≤ n + 2 := by nlinarith
                have h3n : (3 * q - 1) * d + (d - 6) = 3 * n := by
                  rw [Nat.sub_mul, one_mul, show 3 * q * d = 3 * (n + 2) by rw [mul_assoc, hqd]]
                  omega
                have hn_eq : (q - 1) * d + (d - 2) = n := by
                  rw [Nat.sub_mul, one_mul, hqd]; omega
                have hql_a := qLucas (by omega : 2 ≤ d) hprim (3 * q - 1) (d - 6) (q - 1) (d - 2)
                  (by omega) (by omega)
                rw [h3n, hn_eq, if_neg (by omega)] at hql_a
                have hn2 : 2 ≤ n := by nlinarith
                have hn2_eq : (q - 1) * d + (d - 4) = n - 2 := by
                  rw [Nat.sub_mul, one_mul, hqd]; omega
                have hql_b := qLucas (by omega : 2 ≤ d) hprim (3 * q - 1) (d - 6) (q - 1) (d - 4)
                  (by omega) (by omega)
                rw [h3n, hn2_eq, if_neg (by omega)] at hql_b
                simp only [hn2, ↓reduceIte, eval_sub, hql_a, hql_b, sub_zero]

private lemma solution_bridge : type_of% @OMA.S_mo_424601.main := by
  intro n hn
  change ∃ forest : Polynomial ℂ,
    qInteger (2 * n + 2) * forest = qInteger (n + 2) * _ ∧
    ∀ z : ℂ, (z ^ n = 1 ∨ z ^ (n + 2) = 1) →
      (tableauPolynomial n).eval z = forest.eval z
  obtain ⟨forest, hf1, hf2⟩ := solution_aux n hn
  refine ⟨forest, ?_, hf2⟩
  apply lift_qChoose (P := fun x => qInteger (2 * n + 2) * forest = qInteger (n + 2) * x)
  · rfl
  · intro k; rfl
  · intro m; rfl
  · intro m k; rfl
  · exact hf1

end OMA.P_mo_424601

theorem OMA.solution : type_of% @OMA.S_mo_424601.main := OMA.P_mo_424601.solution_bridge

