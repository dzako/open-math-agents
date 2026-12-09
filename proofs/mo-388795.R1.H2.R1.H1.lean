import OMAReductions.R_mo_388795_R1_H2_R1
import Mathlib

-- Step mo-388795.R1.H2.R1.H1: for a >= 50 and each listed width L, the window [a, a+L-1] holds at most C 1 L prime values.

/-!
A wheel argument. The value (n^2-n+4)/2 is divisible by 2, 3, 5 or 17 exactly on the residues marked by `bad`
(n mod 4 in {0, 1}, n mod 3 = 2, n mod 5 = 3, n mod 17 in {6, 12}); for n >= 50 the value exceeds 17, so a bad index
gives no prime (`not_prime_of_bad`). Hence the number of prime values in a window is at most the number `cnt a L` of
indices that are not bad (`count_le`), and `cnt` depends only on a mod 1020 (`cnt_mod`). The 22 indices n <= 83 with
a prime value are listed in `PIL` (`PIL_prime`), which bounds C 1 L from below (`cL_le`). The kernel compares the two
counts for the 1020 residues and the 23 widths in 20 blocks of 51 residues (`c0` to `c19`, joined by `chk_all`).
-/

namespace MO388795W

open OMA.S_mo_388795

/-- (n^2-n+4)/2 is divisible by 2, 3, 5 or 17 -/
def bad (n : ℕ) : Bool :=
  decide (n % 4 = 0 ∨ n % 4 = 1 ∨ n % 3 = 2 ∨ n % 5 = 3 ∨ n % 17 = 6 ∨ n % 17 = 12)

/-- the number of i < L with a + i not bad -/
def cnt (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => cnt a L + (bif bad (a + L) then 0 else 1)

/-- the indices n <= 83 with (n^2-n+4)/2 prime -/
def PIL : List ℕ := [1, 2, 3, 6, 7, 10, 15, 19, 22, 27, 31, 34, 39, 42, 51, 54, 55, 67, 70, 75, 79, 82]

def cL (L : ℕ) : ℕ := (PIL.filter (fun n => Nat.ble n L)).length

/-- the widths of the step -/
def inS (L : ℕ) : Bool :=
  decide (L = 49 ∨ L = 67 ∨ L = 75 ∨ L = 79 ∨ L = 82 ∨ L = 83 ∨ (51 ≤ L ∧ L ≤ 64) ∨ (70 ≤ L ∧ L ≤ 72))

def chkR (r : ℕ) : Bool := (List.range 84).all (fun L => !(inS L) || Nat.ble (cnt r L) (cL L))

def chkB (a : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => chkR (a + n) && chkB a n

theorem key (n p m : ℕ) (hp : 2 ≤ p) (hp17 : p ≤ 17) (hd : p ∣ m) (h50 : 50 ≤ n)
    (h1 : n ^ 2 + 4 = 2 * m + n) : ¬ ((n ^ 2 - n + 4) / 2).Prime := by
  intro hpr
  have h2 : 50 * n ≤ n ^ 2 := by nlinarith
  have e : (n ^ 2 - n + 4) / 2 = m := by omega
  rw [e] at hpr
  rcases (Nat.dvd_prime hpr).mp hd with h | h <;> omega

theorem not_prime_of_bad (n : ℕ) (h50 : 50 ≤ n) (hb : bad n = true) :
    ¬ ((n ^ 2 - n + 4) / 2).Prime := by
  unfold bad at hb
  have h := of_decide_eq_true hb
  rcases h with h | h | h | h | h | h
  · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 4 := ⟨n / 4 - 1, by omega⟩
    exact key _ 2 (2 * (4 * k ^ 2 + 7 * k + 4)) (by norm_num) (by norm_num) (Dvd.intro _ rfl) h50 (by ring)
  · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
    exact key _ 2 (2 * (4 * k ^ 2 + 1 * k + 1)) (by norm_num) (by norm_num) (Dvd.intro _ rfl) h50 (by ring)
  · have h' : n % 6 = 2 ∨ n % 6 = 5 := by omega
    rcases h' with h' | h'
    · obtain ⟨k, rfl⟩ : ∃ k, n = 6 * k + 2 := ⟨n / 6, by omega⟩
      exact key _ 3 (3 * (6 * k ^ 2 + 3 * k + 1)) (by norm_num) (by norm_num) (Dvd.intro _ rfl) h50 (by ring)
    · obtain ⟨k, rfl⟩ : ∃ k, n = 6 * k + 5 := ⟨n / 6, by omega⟩
      exact key _ 3 (3 * (6 * k ^ 2 + 9 * k + 4)) (by norm_num) (by norm_num) (Dvd.intro _ rfl) h50 (by ring)
  · have h' : n % 10 = 3 ∨ n % 10 = 8 := by omega
    rcases h' with h' | h'
    · obtain ⟨k, rfl⟩ : ∃ k, n = 10 * k + 3 := ⟨n / 10, by omega⟩
      exact key _ 5 (5 * (10 * k ^ 2 + 5 * k + 1)) (by norm_num) (by norm_num) (Dvd.intro _ rfl) h50 (by ring)
    · obtain ⟨k, rfl⟩ : ∃ k, n = 10 * k + 8 := ⟨n / 10, by omega⟩
      exact key _ 5 (5 * (10 * k ^ 2 + 15 * k + 6)) (by norm_num) (by norm_num) (Dvd.intro _ rfl) h50 (by ring)
  · have h' : n % 34 = 6 ∨ n % 34 = 23 := by omega
    rcases h' with h' | h'
    · obtain ⟨k, rfl⟩ : ∃ k, n = 34 * k + 6 := ⟨n / 34, by omega⟩
      exact key _ 17 (17 * (34 * k ^ 2 + 11 * k + 1)) (by norm_num) (by norm_num) (Dvd.intro _ rfl) h50 (by ring)
    · obtain ⟨k, rfl⟩ : ∃ k, n = 34 * k + 23 := ⟨n / 34, by omega⟩
      exact key _ 17 (17 * (34 * k ^ 2 + 45 * k + 15)) (by norm_num) (by norm_num) (Dvd.intro _ rfl) h50 (by ring)
  · have h' : n % 34 = 12 ∨ n % 34 = 29 := by omega
    rcases h' with h' | h'
    · obtain ⟨k, rfl⟩ : ∃ k, n = 34 * k + 12 := ⟨n / 34, by omega⟩
      exact key _ 17 (17 * (34 * k ^ 2 + 23 * k + 4)) (by norm_num) (by norm_num) (Dvd.intro _ rfl) h50 (by ring)
    · obtain ⟨k, rfl⟩ : ∃ k, n = 34 * k + 29 := ⟨n / 34, by omega⟩
      exact key _ 17 (17 * (34 * k ^ 2 + 57 * k + 24)) (by norm_num) (by norm_num) (Dvd.intro _ rfl) h50 (by ring)

theorem count_le (a : ℕ) (h50 : 50 ≤ a) (L : ℕ) :
    ((Finset.Ico a (a + L)).filter fun n => ((n ^ 2 - n + 4) / 2).Prime).card ≤ cnt a L := by
  induction L with
  | zero => simp [cnt]
  | succ L ih =>
    have hs : Finset.Ico a (a + (L + 1)) = Finset.Ico a (a + L) ∪ {a + L} := by
      ext n
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]
      omega
    rw [hs, Finset.filter_union]
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : (({a + L} : Finset ℕ).filter fun n => ((n ^ 2 - n + 4) / 2).Prime).card
        ≤ (bif bad (a + L) then 0 else 1) := by
      cases hb : bad (a + L)
      · exact (Finset.card_filter_le _ _).trans (by simp)
      · have hnp : ¬ (((a + L) ^ 2 - (a + L) + 4) / 2).Prime := not_prime_of_bad _ (by omega) hb
        simp [Finset.filter_singleton, hnp]
    rw [show cnt a (L + 1) = cnt a L + (bif bad (a + L) then 0 else 1) from rfl]
    exact Nat.add_le_add ih h1

theorem bad_mod (n : ℕ) : bad (n % 1020) = bad n := by
  unfold bad
  exact decide_eq_decide.mpr (by omega)

theorem cnt_mod (a L : ℕ) : cnt (a % 1020) L = cnt a L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [show cnt (a % 1020) (L + 1) = cnt (a % 1020) L + (bif bad (a % 1020 + L) then 0 else 1) from rfl,
      show cnt a (L + 1) = cnt a L + (bif bad (a + L) then 0 else 1) from rfl, ih]
    have hbb : bad (a % 1020 + L) = bad (a + L) := by
      rw [← bad_mod (a % 1020 + L), ← bad_mod (a + L)]
      congr 1
      omega
    rw [hbb]

theorem PIL_prime : ∀ n ∈ PIL, 1 ≤ n ∧ ((n ^ 2 - n + 4) / 2).Prime := by
  intro n hn
  simp [PIL] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem PIL_nodup : PIL.Nodup := by decide

theorem cL_le (L : ℕ) : cL L ≤ C 1 L := by
  unfold cL C
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ PIL_nodup)]
  apply Finset.card_le_card
  intro n hn
  rw [List.mem_toFinset, List.mem_filter] at hn
  obtain ⟨h1, h2⟩ := PIL_prime n hn.1
  have h3 : n ≤ L := Nat.le_of_ble_eq_true hn.2
  rw [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨h1, h3⟩, h2⟩

theorem chkB_spec (a n : ℕ) (h : chkB a n = true) (r : ℕ) (ha : a ≤ r) (hr : r < a + n) : chkR r = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [show chkB a (n + 1) = (chkR (a + n) && chkB a n) from rfl, Bool.and_eq_true] at h
    by_cases e : r = a + n
    · rw [e]
      exact h.1
    · exact ih h.2 (by omega)

def c0 : PLift (chkB 0 51 = true) := ⟨by decide +kernel⟩
def c1 : PLift (chkB 51 51 = true) := ⟨by decide +kernel⟩
def c2 : PLift (chkB 102 51 = true) := ⟨by decide +kernel⟩
def c3 : PLift (chkB 153 51 = true) := ⟨by decide +kernel⟩
def c4 : PLift (chkB 204 51 = true) := ⟨by decide +kernel⟩
def c5 : PLift (chkB 255 51 = true) := ⟨by decide +kernel⟩
def c6 : PLift (chkB 306 51 = true) := ⟨by decide +kernel⟩
def c7 : PLift (chkB 357 51 = true) := ⟨by decide +kernel⟩
def c8 : PLift (chkB 408 51 = true) := ⟨by decide +kernel⟩
def c9 : PLift (chkB 459 51 = true) := ⟨by decide +kernel⟩
def c10 : PLift (chkB 510 51 = true) := ⟨by decide +kernel⟩
def c11 : PLift (chkB 561 51 = true) := ⟨by decide +kernel⟩
def c12 : PLift (chkB 612 51 = true) := ⟨by decide +kernel⟩
def c13 : PLift (chkB 663 51 = true) := ⟨by decide +kernel⟩
def c14 : PLift (chkB 714 51 = true) := ⟨by decide +kernel⟩
def c15 : PLift (chkB 765 51 = true) := ⟨by decide +kernel⟩
def c16 : PLift (chkB 816 51 = true) := ⟨by decide +kernel⟩
def c17 : PLift (chkB 867 51 = true) := ⟨by decide +kernel⟩
def c18 : PLift (chkB 918 51 = true) := ⟨by decide +kernel⟩
def c19 : PLift (chkB 969 51 = true) := ⟨by decide +kernel⟩

theorem chk_all (r : ℕ) (hr : r < 1020) : chkR r = true := by
  have h : (0 ≤ r ∧ r < 51) ∨ (51 ≤ r ∧ r < 102) ∨ (102 ≤ r ∧ r < 153) ∨ (153 ≤ r ∧ r < 204) ∨ (204 ≤ r ∧ r < 255) ∨ (255 ≤ r ∧ r < 306) ∨ (306 ≤ r ∧ r < 357) ∨ (357 ≤ r ∧ r < 408) ∨ (408 ≤ r ∧ r < 459) ∨ (459 ≤ r ∧ r < 510) ∨ (510 ≤ r ∧ r < 561) ∨ (561 ≤ r ∧ r < 612) ∨ (612 ≤ r ∧ r < 663) ∨ (663 ≤ r ∧ r < 714) ∨ (714 ≤ r ∧ r < 765) ∨ (765 ≤ r ∧ r < 816) ∨ (816 ≤ r ∧ r < 867) ∨ (867 ≤ r ∧ r < 918) ∨ (918 ≤ r ∧ r < 969) ∨ (969 ≤ r ∧ r < 1020) := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact chkB_spec 0 51 c0.down r h.1 (by omega)
  · exact chkB_spec 51 51 c1.down r h.1 (by omega)
  · exact chkB_spec 102 51 c2.down r h.1 (by omega)
  · exact chkB_spec 153 51 c3.down r h.1 (by omega)
  · exact chkB_spec 204 51 c4.down r h.1 (by omega)
  · exact chkB_spec 255 51 c5.down r h.1 (by omega)
  · exact chkB_spec 306 51 c6.down r h.1 (by omega)
  · exact chkB_spec 357 51 c7.down r h.1 (by omega)
  · exact chkB_spec 408 51 c8.down r h.1 (by omega)
  · exact chkB_spec 459 51 c9.down r h.1 (by omega)
  · exact chkB_spec 510 51 c10.down r h.1 (by omega)
  · exact chkB_spec 561 51 c11.down r h.1 (by omega)
  · exact chkB_spec 612 51 c12.down r h.1 (by omega)
  · exact chkB_spec 663 51 c13.down r h.1 (by omega)
  · exact chkB_spec 714 51 c14.down r h.1 (by omega)
  · exact chkB_spec 765 51 c15.down r h.1 (by omega)
  · exact chkB_spec 816 51 c16.down r h.1 (by omega)
  · exact chkB_spec 867 51 c17.down r h.1 (by omega)
  · exact chkB_spec 918 51 c18.down r h.1 (by omega)
  · exact chkB_spec 969 51 c19.down r h.1 (by omega)

theorem main : ∀ a L : ℕ, 50 ≤ a →
    L ∈ (({49, 67, 75, 79, 82, 83} : Finset ℕ) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) →
    C a (a + L - 1) ≤ C 1 L := by
  intro a L h50 hL
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hL
  have hin : inS L = true := by
    unfold inS
    exact decide_eq_true (by omega)
  have hL84 : L < 84 := by omega
  have hr := chk_all (a % 1020) (Nat.mod_lt _ (by norm_num))
  have h1 := List.all_eq_true.mp hr L (List.mem_range.mpr hL84)
  rw [hin, Bool.not_true, Bool.false_or] at h1
  have h2 : cnt (a % 1020) L ≤ cL L := Nat.le_of_ble_eq_true h1
  rw [cnt_mod] at h2
  have h3 : C a (a + L - 1) ≤ cnt a L := by
    have hI : Finset.Icc a (a + L - 1) = Finset.Ico a (a + L) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    unfold C
    rw [hI]
    convert count_le a h50 L
  exact h3.trans (h2.trans (cL_le L))

end MO388795W

theorem OMA.solution : OMA.R_mo_388795_R1_H2_R1.H1 := MO388795W.main
