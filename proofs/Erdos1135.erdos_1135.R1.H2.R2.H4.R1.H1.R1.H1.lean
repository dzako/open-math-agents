import OMAReductions.R_Erdos1135_erdos_1135_R1_H2_R2_H4_R1_H1_R1
import Mathlib

/-! Both parts are computations for `collatzStep`.

* Residues modulo `65536`: for `n = 65536 q + r` the first steps have parities fixed by `r` as
  long as the coefficient of `q` stays even. `sstep` tracks the pair `(A, B)` with
  `n ↦ A q + B` (`iter_lin`), and for each listed `r` the kernel finds `k ≤ 30` steps after which
  `A < 65536` and `B < r`, so the orbit has dropped below `n`.
* The finite part: the kernel runs the orbit of each listed `n < 16384` until it drops below `n`
  (`descB`, with fuel `1000`). -/

namespace OMA.P_Erdos1135_erdos_1135_R1_H2_R2_H4_R1_H1_R1_H1

open CollatzConjecture

lemma se (m : ℕ) (h : m % 2 = 0) : collatzStep m = m / 2 := by
  have he : Even m := ⟨m / 2, by omega⟩
  simp [collatzStep, he]

lemma so (m : ℕ) (h : m % 2 = 1) : collatzStep m = 3 * m + 1 := by
  have hne : ¬ Even m := by
    rintro ⟨r, hr⟩
    omega
  simp [collatzStep, hne]

/-- One symbolic step on `A q + B`, valid when `A` is even. -/
def sstep (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2) else (3 * p.1, 3 * p.2 + 1)

/-- All coefficients met in the first `k` steps are even. -/
def ok : ℕ → ℕ × ℕ → Bool
  | 0, _ => true
  | k + 1, p => decide (p.1 % 2 = 0) && ok k (sstep p)

theorem sstep_even (A B : ℕ) (hb : B % 2 = 0) : sstep (A, B) = (A / 2, B / 2) := by
  simp [sstep, hb]

theorem sstep_odd (A B : ℕ) (hb : B % 2 = 1) : sstep (A, B) = (3 * A, 3 * B + 1) := by
  simp [sstep, hb]

theorem step_lin (p : ℕ × ℕ) (q : ℕ) (h : p.1 % 2 = 0) :
    collatzStep (p.1 * q + p.2) = (sstep p).1 * q + (sstep p).2 := by
  obtain ⟨A, B⟩ := p
  have h' : A % 2 = 0 := h
  obtain ⟨c, rfl⟩ : ∃ c, A = 2 * c := ⟨A / 2, by omega⟩
  have e1 : 2 * c * q = 2 * (c * q) := by ring
  rcases Nat.mod_two_eq_zero_or_one B with hb | hb
  · rw [sstep_even _ _ hb]
    dsimp only
    rw [e1, se _ (by omega)]
    have e2 : 2 * c / 2 = c := by omega
    rw [e2]
    omega
  · rw [sstep_odd _ _ hb]
    dsimp only
    rw [e1, so _ (by omega)]
    ring

theorem iter_lin : ∀ (k : ℕ) (p : ℕ × ℕ) (q : ℕ), ok k p = true →
    collatzStep^[k] (p.1 * q + p.2) = (sstep^[k] p).1 * q + (sstep^[k] p).2 := by
  intro k
  induction k with
  | zero => intro p q _; rfl
  | succ k ih =>
    intro p q h
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step_lin p q h.1]
    exact ih (sstep p) q h.2

theorem res_check : ([359, 479, 559, 603, 767, 859, 1179, 1183, 1351, 1519, 1535, 1627, 8263, 8551, 8671, 8863, 9119, 9199, 9319, 9543, 9599, 9819, 9935, 10151, 16411, 16431, 16455, 16511, 16635, 16831, 17055, 17127, 17135, 17223, 17311, 17391, 17479, 17511, 17659, 18159, 18343, 24703, 24731, 24815, 25371, 25415, 25471, 25599, 25671, 25851, 26015, 26063, 26343, 26351, 26367, 26439, 26459, 26619] : List ℕ).all (fun r => (List.range 31).any (fun k =>
    ok k (65536, r) && decide ((sstep^[k] (65536, r)).1 < 65536) &&
      decide ((sstep^[k] (65536, r)).2 < r))) = true := by
  decide +kernel

theorem res_part : ∀ n : ℕ, n % 65536 ∈ ([359, 479, 559, 603, 767, 859, 1179, 1183, 1351, 1519, 1535, 1627, 8263, 8551, 8671, 8863, 9119, 9199, 9319, 9543, 9599, 9819, 9935, 10151, 16411, 16431, 16455, 16511, 16635, 16831, 17055, 17127, 17135, 17223, 17311, 17391, 17479, 17511, 17659, 18159, 18343, 24703, 24731, 24815, 25371, 25415, 25471, 25599, 25671, 25851, 26015, 26063, 26343, 26351, 26367, 26439, 26459, 26619] : List ℕ) →
    ∃ k : ℕ, collatzStep^[k] n < n := by
  intro n hn
  have h := List.all_eq_true.mp res_check _ hn
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, -, ⟨hok, hA⟩, hB⟩ := h
  refine ⟨k, ?_⟩
  have e := iter_lin k (65536, n % 65536) (n / 65536) hok
  simp only at e
  rw [show 65536 * (n / 65536) + n % 65536 = n by omega] at e
  rw [e]
  have h1 : (sstep^[k] (65536, n % 65536)).1 * (n / 65536) ≤ 65536 * (n / 65536) :=
    Nat.mul_le_mul_right _ hA.le
  omega

/-- Run the orbit of `m` for at most `f` steps, looking for a value below `n`. -/
def descB : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, n, m => decide (m < n) || descB f n (collatzStep m)

theorem descB_spec : ∀ f n m, descB f n m = true → ∃ k, collatzStep^[k] m < n := by
  intro f
  induction f with
  | zero => intro n m h; simp [descB] at h
  | succ f ih =>
    intro n m h
    simp only [descB, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨k, hk⟩ := ih n _ h
      exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩

/-- The conditions of the finite part, as a Boolean. -/
def fc (n : ℕ) : Bool :=
  decide (1 < n) && decide (n % 9 = 5) && ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 223, 239, 251, 283, 319, 327, 359, 411, 415, 447, 479, 487, 495, 511, 559, 603, 639, 667, 671, 703, 743, 751, 763, 767, 795, 831, 839, 859, 871, 895, 927, 959, 991, 1007, 1023, 1051, 1055, 1095, 1115, 1127, 1151, 1179, 1183, 1255, 1263, 1275, 1279, 1307, 1343, 1351, 1383, 1407, 1439, 1471, 1487, 1503, 1511, 1519, 1535, 1583, 1627, 1639, 1663, 1691, 1695, 1743, 1767, 1775, 1791, 1819, 1863, 1883, 1895, 1903, 1919, 1951, 1959, 2043, 2047, 2111] : List ℕ).contains (n % 8192) &&
    !(([127, 411, 415, 831, 839, 1095, 1151, 1275, 1775, 1903, 8347, 8431, 8795, 9051, 9087, 9371, 9375, 9679, 9711, 9959, 10055, 10075, 16743, 16863, 16871, 17147, 17727, 17735, 17767, 18011, 24639, 24647, 24679, 25247, 25503, 25583, 25691, 25703, 25831, 26087, 26267, 26527, 26535] : List ℕ).contains (n % 32768))

theorem fin_check : (List.range 16384).all (fun n => !(fc n) || descB 1000 n n) = true := by
  decide +kernel

theorem fin_part : ∀ n : ℕ, 1 < n → n < 16384 → n % 9 = 5 →
    n % 8192 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 223, 239, 251, 283, 319, 327, 359, 411, 415, 447, 479, 487, 495, 511, 559, 603, 639, 667, 671, 703, 743, 751, 763, 767, 795, 831, 839, 859, 871, 895, 927, 959, 991, 1007, 1023, 1051, 1055, 1095, 1115, 1127, 1151, 1179, 1183, 1255, 1263, 1275, 1279, 1307, 1343, 1351, 1383, 1407, 1439, 1471, 1487, 1503, 1511, 1519, 1535, 1583, 1627, 1639, 1663, 1691, 1695, 1743, 1767, 1775, 1791, 1819, 1863, 1883, 1895, 1903, 1919, 1951, 1959, 2043, 2047, 2111] : List ℕ) →
    n % 32768 ∉ ([127, 411, 415, 831, 839, 1095, 1151, 1275, 1775, 1903, 8347, 8431, 8795, 9051, 9087, 9371, 9375, 9679, 9711, 9959, 10055, 10075, 16743, 16863, 16871, 17147, 17727, 17735, 17767, 18011, 24639, 24647, 24679, 25247, 25503, 25583, 25691, 25703, 25831, 26087, 26267, 26527, 26535] : List ℕ) →
    ∃ k : ℕ, collatzStep^[k] n < n := by
  intro n h1 h2 h3 h4 h5
  have hfc : fc n = true := by
    have hc : (([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 223, 239, 251, 283, 319, 327, 359, 411, 415, 447, 479, 487, 495, 511, 559, 603, 639, 667, 671, 703, 743, 751, 763, 767, 795, 831, 839, 859, 871, 895, 927, 959, 991, 1007, 1023, 1051, 1055, 1095, 1115, 1127, 1151, 1179, 1183, 1255, 1263, 1275, 1279, 1307, 1343, 1351, 1383, 1407, 1439, 1471, 1487, 1503, 1511, 1519, 1535, 1583, 1627, 1639, 1663, 1691, 1695, 1743, 1767, 1775, 1791, 1819, 1863, 1883, 1895, 1903, 1919, 1951, 1959, 2043, 2047, 2111] : List ℕ).contains (n % 8192)) = true := List.contains_iff_mem.mpr h4
    have hc2 : (([127, 411, 415, 831, 839, 1095, 1151, 1275, 1775, 1903, 8347, 8431, 8795, 9051, 9087, 9371, 9375, 9679, 9711, 9959, 10055, 10075, 16743, 16863, 16871, 17147, 17727, 17735, 17767, 18011, 24639, 24647, 24679, 25247, 25503, 25583, 25691, 25703, 25831, 26087, 26267, 26527, 26535] : List ℕ).contains (n % 32768)) = false := by
      rw [Bool.eq_false_iff]
      intro hh
      exact h5 (List.contains_iff_mem.mp hh)
    simp only [fc, hc, hc2]
    simp [h1, h3]
  have h := List.all_eq_true.mp fin_check n (List.mem_range.mpr h2)
  rw [hfc] at h
  simp only [Bool.not_true, Bool.false_or] at h
  exact descB_spec _ _ _ h

end OMA.P_Erdos1135_erdos_1135_R1_H2_R2_H4_R1_H1_R1_H1

open OMA.P_Erdos1135_erdos_1135_R1_H2_R2_H4_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H2_R2_H4_R1_H1_R1.H1 := ⟨res_part, fin_part⟩
