import OMAReductions.R_Erdos1135_erdos_1135_R1_H2_R2_H4_R1_H2_R1
import Mathlib

/-! Both parts are computations for `collatzStep`.

* Residues modulo `65536`: for `n = 65536 q + r` the first steps have parities fixed by `r` as
  long as the coefficient of `q` stays even. `sstep` tracks the pair `(A, B)` with
  `n ↦ A q + B` (`iter_lin`), and for each listed `r` the kernel finds `k ≤ 30` steps after which
  `A < 65536` and `B < r`, so the orbit has dropped below `n`.
* The finite part: the kernel runs the orbit of each listed `n < 16384` until it drops below `n`
  (`descB`, with fuel `1000`). -/

namespace OMA.P_Erdos1135_erdos_1135_R1_H2_R2_H4_R1_H2_R1_H1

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

theorem res_check : ([2367, 2407, 2495, 2671, 2687, 2791, 2887, 2927, 3103, 3239, 3487, 3535, 3695, 3815, 10559, 10727, 10907, 11035, 11247, 11431, 11727, 11823, 11887, 12007, 18523, 18559, 18919, 19099, 19111, 19135, 19151, 19231, 19367, 19547, 19687, 19707, 20127, 20207, 27039, 27119, 27303, 27343, 27423, 27559, 27675, 27739, 27879, 27903, 27951, 28095, 28191, 28319, 28327, 28351, 28447, 28507, 28527] : List ℕ).all (fun r => (List.range 31).any (fun k =>
    ok k (65536, r) && decide ((sstep^[k] (65536, r)).1 < 65536) &&
      decide ((sstep^[k] (65536, r)).2 < r))) = true := by
  decide +kernel

theorem res_part : ∀ n : ℕ, n % 65536 ∈ ([2367, 2407, 2495, 2671, 2687, 2791, 2887, 2927, 3103, 3239, 3487, 3535, 3695, 3815, 10559, 10727, 10907, 11035, 11247, 11431, 11727, 11823, 11887, 12007, 18523, 18559, 18919, 19099, 19111, 19135, 19151, 19231, 19367, 19547, 19687, 19707, 20127, 20207, 27039, 27119, 27303, 27343, 27423, 27559, 27675, 27739, 27879, 27903, 27951, 28095, 28191, 28319, 28327, 28351, 28447, 28507, 28527] : List ℕ) →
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
  decide (1 < n) && decide (n % 9 = 5) && ([2119, 2139, 2151, 2159, 2175, 2207, 2215, 2255, 2279, 2287, 2299, 2303, 2367, 2375, 2407, 2459, 2463, 2495, 2511, 2527, 2535, 2543, 2559, 2651, 2671, 2687, 2715, 2719, 2727, 2751, 2767, 2791, 2799, 2811, 2815, 2843, 2847, 2879, 2887, 2919, 2927, 2943, 2983, 3007, 3055, 3071, 3099, 3103, 3163, 3175, 3183, 3199, 3227, 3231, 3239, 3263, 3279, 3303, 3311, 3323, 3327, 3355, 3375, 3391, 3399, 3431, 3487, 3519, 3535, 3567, 3583, 3611, 3615, 3631, 3695, 3711, 3739, 3743, 3751, 3775, 3791, 3815, 3823, 3839, 3867, 3871, 3931, 3943, 3951, 3999, 4007, 4031] : List ℕ).contains (n % 8192) &&
    !(([2119, 2279, 2299, 2303, 2719, 2727, 2767, 2799, 2847, 2983, 3163, 3303, 3611, 3743, 4007, 4031, 10655, 10735, 10863, 11079, 11119, 11567, 11679, 11807, 11943, 11967, 12063, 12143, 18639, 18751, 18895, 19035, 19199, 19623, 19919, 20079, 20199, 27111, 27291, 27759, 27839, 27855, 27975] : List ℕ).contains (n % 32768))

theorem fin_check : (List.range 16384).all (fun n => !(fc n) || descB 1000 n n) = true := by
  decide +kernel

theorem fin_part : ∀ n : ℕ, 1 < n → n < 16384 → n % 9 = 5 →
    n % 8192 ∈ ([2119, 2139, 2151, 2159, 2175, 2207, 2215, 2255, 2279, 2287, 2299, 2303, 2367, 2375, 2407, 2459, 2463, 2495, 2511, 2527, 2535, 2543, 2559, 2651, 2671, 2687, 2715, 2719, 2727, 2751, 2767, 2791, 2799, 2811, 2815, 2843, 2847, 2879, 2887, 2919, 2927, 2943, 2983, 3007, 3055, 3071, 3099, 3103, 3163, 3175, 3183, 3199, 3227, 3231, 3239, 3263, 3279, 3303, 3311, 3323, 3327, 3355, 3375, 3391, 3399, 3431, 3487, 3519, 3535, 3567, 3583, 3611, 3615, 3631, 3695, 3711, 3739, 3743, 3751, 3775, 3791, 3815, 3823, 3839, 3867, 3871, 3931, 3943, 3951, 3999, 4007, 4031] : List ℕ) →
    n % 32768 ∉ ([2119, 2279, 2299, 2303, 2719, 2727, 2767, 2799, 2847, 2983, 3163, 3303, 3611, 3743, 4007, 4031, 10655, 10735, 10863, 11079, 11119, 11567, 11679, 11807, 11943, 11967, 12063, 12143, 18639, 18751, 18895, 19035, 19199, 19623, 19919, 20079, 20199, 27111, 27291, 27759, 27839, 27855, 27975] : List ℕ) →
    ∃ k : ℕ, collatzStep^[k] n < n := by
  intro n h1 h2 h3 h4 h5
  have hfc : fc n = true := by
    have hc : (([2119, 2139, 2151, 2159, 2175, 2207, 2215, 2255, 2279, 2287, 2299, 2303, 2367, 2375, 2407, 2459, 2463, 2495, 2511, 2527, 2535, 2543, 2559, 2651, 2671, 2687, 2715, 2719, 2727, 2751, 2767, 2791, 2799, 2811, 2815, 2843, 2847, 2879, 2887, 2919, 2927, 2943, 2983, 3007, 3055, 3071, 3099, 3103, 3163, 3175, 3183, 3199, 3227, 3231, 3239, 3263, 3279, 3303, 3311, 3323, 3327, 3355, 3375, 3391, 3399, 3431, 3487, 3519, 3535, 3567, 3583, 3611, 3615, 3631, 3695, 3711, 3739, 3743, 3751, 3775, 3791, 3815, 3823, 3839, 3867, 3871, 3931, 3943, 3951, 3999, 4007, 4031] : List ℕ).contains (n % 8192)) = true := List.contains_iff_mem.mpr h4
    have hc2 : (([2119, 2279, 2299, 2303, 2719, 2727, 2767, 2799, 2847, 2983, 3163, 3303, 3611, 3743, 4007, 4031, 10655, 10735, 10863, 11079, 11119, 11567, 11679, 11807, 11943, 11967, 12063, 12143, 18639, 18751, 18895, 19035, 19199, 19623, 19919, 20079, 20199, 27111, 27291, 27759, 27839, 27855, 27975] : List ℕ).contains (n % 32768)) = false := by
      rw [Bool.eq_false_iff]
      intro hh
      exact h5 (List.contains_iff_mem.mp hh)
    simp only [fc, hc, hc2]
    simp [h1, h3]
  have h := List.all_eq_true.mp fin_check n (List.mem_range.mpr h2)
  rw [hfc] at h
  simp only [Bool.not_true, Bool.false_or] at h
  exact descB_spec _ _ _ h

end OMA.P_Erdos1135_erdos_1135_R1_H2_R2_H4_R1_H2_R1_H1

open OMA.P_Erdos1135_erdos_1135_R1_H2_R2_H4_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H2_R2_H4_R1_H2_R1.H1 := ⟨res_part, fin_part⟩
