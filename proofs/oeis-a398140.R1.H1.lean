import OMAReductions.R_oeis_a398140_R1
import Mathlib

namespace PtestCore

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [go, true_iff]
    intro m hm hmm
    have : d*d ≤ m*m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [go]
    by_cases h1 : n < d*d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d*d ≤ m*m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with e | e
          · subst e; intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact H m e hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff,
    go_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩

end PtestCore

namespace OMAFaddatA398140

open PtestCore OMA.S_oeis_a398140

def good (m : ℕ) : List ℕ → Bool
  | [p, q] => ptest p && ptest q && decide (q < p) &&
      (m * (m + 1) * (m + 2) * (m + 3) % p == 0) && (m * (m + 1) * (m + 2) * (m + 3) % q != 0)
  | _ => false

theorem good_sound (m : ℕ) (w : List ℕ) (h : good m w = true) : ¬ PC (m * (m + 1) * (m + 2) * (m + 3)) := by
  match w, h with
  | [p, q], h =>
    simp only [good, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨⟨hp, hq⟩, hlt⟩, hd⟩, hnd⟩ := h
    intro hpc
    exact hnd (Nat.mod_eq_zero_of_dvd (hpc p q ((ptest_iff p).mp hp) ((ptest_iff q).mp hq) hlt
      (Nat.dvd_of_mod_eq_zero hd)))

set_option maxRecDepth 100000 in
def W : List (List ℕ) := [[11,7], [11,7], [11,5], [17,11], [17,11], [23,11], [71,11], [37,5], [37,7], [19,7], [19,13], [19,17], [7,5], [79,17], [13,7], [41,7], [41,7], [7,5], [17,11], [17,11], [17,11], [11,7], [11,5], [11,7], [89,17], [13,11], [13,11], [7,5], [19,7], [19,7], [19,7], [19,11], [7,5], [97,13], [101,13], [11,7], [17,7], [13,5], [13,11], [13,11], [13,11], [53,11], [53,5], [11,7], [11,7], [37,13], [37,13], [7,5], [19,11], [19,7], [13,7], [13,7], [7,5], [13,11], [17,13], [17,13], [11,7], [11,5], [31,7], [31,11], [31,11], [127,11], [7,5], [13,7], [13,7], [11,7], [19,17], [7,5], [19,13], [17,11], [17,7], [17,7], [17,5], [23,11], [23,11], [47,11], [47,17], [11,5], [11,7], [11,7], [29,11], [29,11], [7,5], [37,11], [37,7], [19,7], [17,7], [7,5], [17,13], [31,19], [31,17], [13,7], [13,5], [53,7], [23,11], [23,11], [23,11], [7,5], [11,7], [11,7], [11,7], [83,13], [7,5], [13,11], [13,11], [13,7], [17,7], [19,5], [29,11], [29,13], [29,13], [59,13], [11,5], [59,7], [89,7], [13,11], [13,11], [7,5], [13,11], [23,7], [11,7], [11,7], [7,5], [17,13], [19,11], [19,11], [19,7], [97,5], [13,7], [13,11], [13,11], [197,17], [7,5], [11,7], [11,7], [67,7], [29,11]]

def checkList : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | n, x :: xs => good n x && checkList (n + 1) xs

theorem checkList_sound : ∀ (l : List (List ℕ)) (n : ℕ), checkList n l = true →
    ∀ i, i < l.length → ∃ x, good (n + i) x = true := by
  intro l
  induction l with
  | nil => intro n _ i hi; simp at hi
  | cons x xs ih =>
    intro n h i hi
    simp only [checkList, Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨x, by simpa using h.1⟩
    | succ i =>
      obtain ⟨y, hy⟩ := ih (n + 1) h.2 i (by simpa using hi)
      exact ⟨y, by rw [show n + (i + 1) = n + 1 + i by omega]; exact hy⟩

set_option maxRecDepth 100000 in
theorem W_len : W.length = 137 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem W_ok : checkList 64 W = true := by decide +kernel

end OMAFaddatA398140

open OMAFaddatA398140 in
theorem OMA.solution : OMA.R_oeis_a398140_R1.H1 := by
  intro m h1 h0 hpc
  by_contra hm
  obtain ⟨w, hw⟩ := checkList_sound W 64 W_ok (m - 64) (by rw [W_len]; omega)
  rw [show 64 + (m - 64) = m by omega] at hw
  exact good_sound m w hw hpc
