import OMAReductions.R_oeis_a202996_R1
import Mathlib

/-!
# oeis-a202996.R1.H1: witnesses for 6 < n <= 100

The first 100 primes are identified with Nat.nth Nat.Prime (trial-division test proved equal to
Nat.Prime, prime counts chained by the kernel); for each n an explicit prime q is checked.
-/

namespace A202996F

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

def cr (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => cr a d + if ptest (a+d) then 1 else 0

lemma count_eq (a d : ℕ) : Nat.count Nat.Prime (a+d) = Nat.count Nat.Prime a + cr a d := by
  induction d with
  | zero => simp [cr]
  | succ d ih =>
    rw [← add_assoc, Nat.count_succ, ih, cr, add_assoc]
    congr 2
    by_cases h : Nat.Prime (a+d)
    · simp [h, (ptest_iff _).mpr h]
    · have : ptest (a+d) = false := by
        cases e : ptest (a+d)
        · rfl
        · exact absurd ((ptest_iff _).mp e) h
      simp [h, this]

set_option maxRecDepth 100000 in
def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chain : ∀ k, k < 99 → ptest (P.getD k 0) = true ∧ P.getD k 0 < P.getD (k + 1) 0 ∧
    cr (P.getD k 0 + 1) (P.getD (k + 1) 0 - P.getD k 0 - 1) = 0 := by decide +kernel

set_option maxRecDepth 100000 in
lemma last : ptest (P.getD 99 0) = true ∧ P.getD 0 0 = 2 ∧ cr 0 2 = 0 := by decide +kernel

lemma cnt : ∀ k, k < 100 → Nat.count Nat.Prime (P.getD k 0) = k := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [last.2.1]
    have := count_eq 0 2
    rw [zero_add, Nat.count_zero, zero_add, last.2.2] at this
    exact this
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2, h3⟩ := chain k (by omega)
    have hp := (ptest_iff _).mp h1
    have e : P.getD (k + 1) 0 = (P.getD k 0 + 1) + (P.getD (k + 1) 0 - P.getD k 0 - 1) := by omega
    rw [e, count_eq, h3, add_zero, Nat.count_succ, ih (by omega), if_pos hp]

lemma isP (k : ℕ) (hk : k < 100) : (P.getD k 0).Prime := by
  rcases Nat.lt_or_ge k 99 with h | h
  · exact (ptest_iff _).mp (chain k h).1
  · rw [show k = 99 by omega]
    exact (ptest_iff _).mp last.1

lemma nthP (k : ℕ) (hk : k < 100) : Nat.nth Nat.Prime k = P.getD k 0 := by
  have h3 := Nat.nth_count (isP k hk)
  rwa [cnt k hk] at h3

def W : List ℕ := [0, 0, 0, 0, 0, 0, 0, 7, 7, 17, 23, 19, 7, 19, 19, 11, 11, 11, 7, 19, 37, 7, 19, 23, 19, 13, 31, 29, 17, 7, 23, 29, 23, 59, 113, 19, 23, 31, 151, 19, 7, 23, 37, 73, 7, 19, 19, 41, 19, 7, 31, 53, 41, 17, 43, 11, 17, 59, 73, 19, 173, 23, 47, 19, 53, 11, 31, 19, 23, 19, 13, 19, 7, 17, 59, 23, 13, 19, 7, 7, 151, 13, 23, 89, 19, 23, 149, 43, 37, 37, 19, 23, 23, 17, 37, 19, 83, 37, 37, 23, 47]

set_option maxRecDepth 100000 in
lemma wit : ∀ n, n < 101 → 6 < n → ptest (W.getD n 0) = true ∧
    ptest ((P.getD (n - 1) 0) ^ 2 - (W.getD n 0) ^ 2 - 1) = true ∧
    ptest ((P.getD (n - 1) 0) ^ 2 - (W.getD n 0) ^ 2 + 1) = true := by decide +kernel

end A202996F

open A202996F in
theorem OMA.solution : OMA.R_oeis_a202996_R1.H1 := by
  intro n hn hn2
  obtain ⟨h1, h2, h3⟩ := wit n (by omega) hn
  refine ⟨W.getD n 0, (ptest_iff _).mp h1, ?_, ?_⟩
  · rw [nthP (n - 1) (by omega)]; exact (ptest_iff _).mp h2
  · rw [nthP (n - 1) (by omega)]; exact (ptest_iff _).mp h3
