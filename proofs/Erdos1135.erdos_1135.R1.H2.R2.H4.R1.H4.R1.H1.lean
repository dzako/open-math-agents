import OMAReductions.R_Erdos1135_erdos_1135_R1_H2_R2_H4_R1_H4_R1
import Mathlib

/-! Both parts are computations for `collatzStep`.

* Residues modulo `65536`: for `n = 65536 q + r` the first steps have parities fixed by `r` as
  long as the coefficient of `q` stays even. `sstep` tracks the pair `(A, B)` with
  `n ↦ A q + B` (`iter_lin`), and for each listed `r` the kernel finds `k ≤ 30` steps after which
  `A < 65536` and `B < r`, so the orbit has dropped below `n`.
* The finite part: the kernel runs the orbit of each listed `n < 16384` until it drops below `n`
  (`descB`, with fuel `1000`). -/

namespace OMA.P_Erdos1135_erdos_1135_R1_H2_R2_H4_R1_H4_R1_H1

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

theorem res_check : ([6207, 6247, 6555, 6639, 6703, 6975, 7015, 7103, 7231, 7451, 7471, 7551, 7711, 7835, 7871, 7931, 8095, 14383, 14503, 14543, 14747, 15103, 15167, 15207, 15423, 15487, 15515, 15599, 15643, 15743, 15771, 15855, 16191, 22575, 22695, 22887, 23143, 23167, 23583, 23663, 23707, 23711, 23743, 23963, 24047, 24383, 24571, 30971, 30975, 31079, 31199, 31335, 31359, 31471, 31727, 31775, 32223, 32283, 32303, 32703, 32763] : List ℕ).all (fun r => (List.range 31).any (fun k =>
    ok k (65536, r) && decide ((sstep^[k] (65536, r)).1 < 65536) &&
      decide ((sstep^[k] (65536, r)).2 < r))) = true := by
  decide +kernel

theorem res_part : ∀ n : ℕ, n % 65536 ∈ ([6207, 6247, 6555, 6639, 6703, 6975, 7015, 7103, 7231, 7451, 7471, 7551, 7711, 7835, 7871, 7931, 8095, 14383, 14503, 14543, 14747, 15103, 15167, 15207, 15423, 15487, 15515, 15599, 15643, 15743, 15771, 15855, 16191, 22575, 22695, 22887, 23143, 23167, 23583, 23663, 23707, 23711, 23743, 23963, 24047, 24383, 24571, 30971, 30975, 31079, 31199, 31335, 31359, 31471, 31727, 31775, 32223, 32283, 32303, 32703, 32763] : List ℕ) →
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
  decide (1 < n) && decide (n % 9 = 5) && ([6191, 6207, 6235, 6247, 6255, 6271, 6303, 6311, 6351, 6367, 6383, 6395, 6399, 6427, 6463, 6471, 6503, 6527, 6555, 6591, 6623, 6639, 6655, 6703, 6759, 6767, 6783, 6811, 6823, 6847, 6863, 6887, 6895, 6907, 6911, 6939, 6943, 6975, 7015, 7039, 7103, 7135, 7151, 7163, 7167, 7195, 7199, 7231, 7271, 7279, 7295, 7323, 7327, 7335, 7359, 7407, 7419, 7423, 7451, 7471, 7487, 7527, 7551, 7579, 7583, 7615, 7647, 7663, 7679, 7707, 7711, 7727, 7783, 7807, 7835, 7839, 7871, 7887, 7919, 7931, 7935, 7963, 7999, 8027, 8039, 8063, 8095, 8127, 8175, 8187, 8191] : List ℕ).contains (n % 8192) &&
    !(([6255, 6503, 6759, 6783, 6907, 7163, 7199, 7487, 7783, 8063, 8187, 14399, 14439, 14895, 15295, 15343, 15839, 15919, 16027, 16123, 16287, 22655, 22751, 22811, 22911, 22939, 23231, 23359, 23399, 23615, 23803, 23835, 23935, 24303, 24559, 30767, 30887, 31711, 31771, 31899, 32155, 32239, 32575, 32603] : List ℕ).contains (n % 32768))

theorem fin_check : (List.range 16384).all (fun n => !(fc n) || descB 1000 n n) = true := by
  decide +kernel

theorem fin_part : ∀ n : ℕ, 1 < n → n < 16384 → n % 9 = 5 →
    n % 8192 ∈ ([6191, 6207, 6235, 6247, 6255, 6271, 6303, 6311, 6351, 6367, 6383, 6395, 6399, 6427, 6463, 6471, 6503, 6527, 6555, 6591, 6623, 6639, 6655, 6703, 6759, 6767, 6783, 6811, 6823, 6847, 6863, 6887, 6895, 6907, 6911, 6939, 6943, 6975, 7015, 7039, 7103, 7135, 7151, 7163, 7167, 7195, 7199, 7231, 7271, 7279, 7295, 7323, 7327, 7335, 7359, 7407, 7419, 7423, 7451, 7471, 7487, 7527, 7551, 7579, 7583, 7615, 7647, 7663, 7679, 7707, 7711, 7727, 7783, 7807, 7835, 7839, 7871, 7887, 7919, 7931, 7935, 7963, 7999, 8027, 8039, 8063, 8095, 8127, 8175, 8187, 8191] : List ℕ) →
    n % 32768 ∉ ([6255, 6503, 6759, 6783, 6907, 7163, 7199, 7487, 7783, 8063, 8187, 14399, 14439, 14895, 15295, 15343, 15839, 15919, 16027, 16123, 16287, 22655, 22751, 22811, 22911, 22939, 23231, 23359, 23399, 23615, 23803, 23835, 23935, 24303, 24559, 30767, 30887, 31711, 31771, 31899, 32155, 32239, 32575, 32603] : List ℕ) →
    ∃ k : ℕ, collatzStep^[k] n < n := by
  intro n h1 h2 h3 h4 h5
  have hfc : fc n = true := by
    have hc : (([6191, 6207, 6235, 6247, 6255, 6271, 6303, 6311, 6351, 6367, 6383, 6395, 6399, 6427, 6463, 6471, 6503, 6527, 6555, 6591, 6623, 6639, 6655, 6703, 6759, 6767, 6783, 6811, 6823, 6847, 6863, 6887, 6895, 6907, 6911, 6939, 6943, 6975, 7015, 7039, 7103, 7135, 7151, 7163, 7167, 7195, 7199, 7231, 7271, 7279, 7295, 7323, 7327, 7335, 7359, 7407, 7419, 7423, 7451, 7471, 7487, 7527, 7551, 7579, 7583, 7615, 7647, 7663, 7679, 7707, 7711, 7727, 7783, 7807, 7835, 7839, 7871, 7887, 7919, 7931, 7935, 7963, 7999, 8027, 8039, 8063, 8095, 8127, 8175, 8187, 8191] : List ℕ).contains (n % 8192)) = true := List.contains_iff_mem.mpr h4
    have hc2 : (([6255, 6503, 6759, 6783, 6907, 7163, 7199, 7487, 7783, 8063, 8187, 14399, 14439, 14895, 15295, 15343, 15839, 15919, 16027, 16123, 16287, 22655, 22751, 22811, 22911, 22939, 23231, 23359, 23399, 23615, 23803, 23835, 23935, 24303, 24559, 30767, 30887, 31711, 31771, 31899, 32155, 32239, 32575, 32603] : List ℕ).contains (n % 32768)) = false := by
      rw [Bool.eq_false_iff]
      intro hh
      exact h5 (List.contains_iff_mem.mp hh)
    simp only [fc, hc, hc2]
    simp [h1, h3]
  have h := List.all_eq_true.mp fin_check n (List.mem_range.mpr h2)
  rw [hfc] at h
  simp only [Bool.not_true, Bool.false_or] at h
  exact descB_spec _ _ _ h

end OMA.P_Erdos1135_erdos_1135_R1_H2_R2_H4_R1_H4_R1_H1

open OMA.P_Erdos1135_erdos_1135_R1_H2_R2_H4_R1_H4_R1_H1 in
theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H2_R2_H4_R1_H4_R1.H1 := ⟨res_part, fin_part⟩
