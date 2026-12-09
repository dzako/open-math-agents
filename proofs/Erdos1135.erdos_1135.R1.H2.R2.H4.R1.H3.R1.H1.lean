import OMAReductions.R_Erdos1135_erdos_1135_R1_H2_R2_H4_R1_H3_R1
import Mathlib

/-! Both parts are computations for `collatzStep`.

* Residues modulo `65536`: for `n = 65536 q + r` the first steps have parities fixed by `r` as
  long as the coefficient of `q` stays even. `sstep` tracks the pair `(A, B)` with
  `n ↦ A q + B` (`iter_lin`), and for each listed `r` the kernel finds `k ≤ 30` steps after which
  `A < 65536` and `B < r`, so the orbit has dropped below `n`.
* The finite part: the kernel runs the orbit of each listed `n < 16384` until it drops below `n`
  (`descB`, with fuel `1000`). -/

namespace OMA.P_Erdos1135_erdos_1135_R1_H2_R2_H4_R1_H3_R1_H1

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

theorem res_check : ([4319, 4335, 4379, 4635, 4775, 4799, 4815, 4895, 4991, 5087, 5343, 5375, 5423, 5583, 5663, 5823, 5863, 12319, 12495, 12615, 12775, 12799, 13279, 13339, 13535, 13615, 13671, 13855, 13927, 13951, 14015, 14207, 14303, 14363, 20511, 20591, 20687, 20807, 21039, 21595, 21615, 21695, 21735, 22015, 22119, 22399, 22495, 22555, 28927, 29087, 29231, 29631, 29807, 29823, 29887, 30079, 30207, 30235, 30415, 30575, 30655] : List ℕ).all (fun r => (List.range 31).any (fun k =>
    ok k (65536, r) && decide ((sstep^[k] (65536, r)).1 < 65536) &&
      decide ((sstep^[k] (65536, r)).2 < r))) = true := by
  decide +kernel

theorem res_part : ∀ n : ℕ, n % 65536 ∈ ([4319, 4335, 4379, 4635, 4775, 4799, 4815, 4895, 4991, 5087, 5343, 5375, 5423, 5583, 5663, 5823, 5863, 12319, 12495, 12615, 12775, 12799, 13279, 13339, 13535, 13615, 13671, 13855, 13927, 13951, 14015, 14207, 14303, 14363, 20511, 20591, 20687, 20807, 21039, 21595, 21615, 21695, 21735, 22015, 22119, 22399, 22495, 22555, 28927, 29087, 29231, 29631, 29807, 29823, 29887, 30079, 30207, 30235, 30415, 30575, 30655] : List ℕ) →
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
  decide (1 < n) && decide (n % 9 = 5) && ([4095, 4123, 4127, 4143, 4167, 4187, 4207, 4255, 4263, 4287, 4303, 4319, 4335, 4347, 4351, 4379, 4399, 4415, 4423, 4511, 4543, 4575, 4583, 4591, 4607, 4635, 4639, 4655, 4699, 4719, 4735, 4763, 4767, 4775, 4799, 4815, 4839, 4847, 4863, 4891, 4895, 4935, 4967, 4991, 5055, 5087, 5119, 5147, 5151, 5167, 5211, 5223, 5231, 5247, 5279, 5287, 5311, 5343, 5351, 5359, 5375, 5403, 5423, 5447, 5479, 5503, 5535, 5567, 5583, 5599, 5631, 5659, 5663, 5679, 5735, 5759, 5791, 5823, 5839, 5863, 5887, 5915, 5991, 5999, 6015, 6055, 6079, 6111, 6139, 6143, 6171, 6175] : List ℕ).contains (n % 8192) &&
    !(([4187, 4287, 4655, 5231, 5311, 5599, 5631, 6175, 12511, 12543, 12571, 12827, 12967, 13007, 13087, 13567, 13695, 13851, 14031, 14271, 20507, 20527, 20783, 20927, 21023, 21103, 21223, 21471, 21727, 21807, 22047, 22207, 28703, 28879, 28999, 29467, 29743, 29863, 30311, 30591, 30687, 30715, 30747] : List ℕ).contains (n % 32768))

theorem fin_check : (List.range 16384).all (fun n => !(fc n) || descB 1000 n n) = true := by
  decide +kernel

theorem fin_part : ∀ n : ℕ, 1 < n → n < 16384 → n % 9 = 5 →
    n % 8192 ∈ ([4095, 4123, 4127, 4143, 4167, 4187, 4207, 4255, 4263, 4287, 4303, 4319, 4335, 4347, 4351, 4379, 4399, 4415, 4423, 4511, 4543, 4575, 4583, 4591, 4607, 4635, 4639, 4655, 4699, 4719, 4735, 4763, 4767, 4775, 4799, 4815, 4839, 4847, 4863, 4891, 4895, 4935, 4967, 4991, 5055, 5087, 5119, 5147, 5151, 5167, 5211, 5223, 5231, 5247, 5279, 5287, 5311, 5343, 5351, 5359, 5375, 5403, 5423, 5447, 5479, 5503, 5535, 5567, 5583, 5599, 5631, 5659, 5663, 5679, 5735, 5759, 5791, 5823, 5839, 5863, 5887, 5915, 5991, 5999, 6015, 6055, 6079, 6111, 6139, 6143, 6171, 6175] : List ℕ) →
    n % 32768 ∉ ([4187, 4287, 4655, 5231, 5311, 5599, 5631, 6175, 12511, 12543, 12571, 12827, 12967, 13007, 13087, 13567, 13695, 13851, 14031, 14271, 20507, 20527, 20783, 20927, 21023, 21103, 21223, 21471, 21727, 21807, 22047, 22207, 28703, 28879, 28999, 29467, 29743, 29863, 30311, 30591, 30687, 30715, 30747] : List ℕ) →
    ∃ k : ℕ, collatzStep^[k] n < n := by
  intro n h1 h2 h3 h4 h5
  have hfc : fc n = true := by
    have hc : (([4095, 4123, 4127, 4143, 4167, 4187, 4207, 4255, 4263, 4287, 4303, 4319, 4335, 4347, 4351, 4379, 4399, 4415, 4423, 4511, 4543, 4575, 4583, 4591, 4607, 4635, 4639, 4655, 4699, 4719, 4735, 4763, 4767, 4775, 4799, 4815, 4839, 4847, 4863, 4891, 4895, 4935, 4967, 4991, 5055, 5087, 5119, 5147, 5151, 5167, 5211, 5223, 5231, 5247, 5279, 5287, 5311, 5343, 5351, 5359, 5375, 5403, 5423, 5447, 5479, 5503, 5535, 5567, 5583, 5599, 5631, 5659, 5663, 5679, 5735, 5759, 5791, 5823, 5839, 5863, 5887, 5915, 5991, 5999, 6015, 6055, 6079, 6111, 6139, 6143, 6171, 6175] : List ℕ).contains (n % 8192)) = true := List.contains_iff_mem.mpr h4
    have hc2 : (([4187, 4287, 4655, 5231, 5311, 5599, 5631, 6175, 12511, 12543, 12571, 12827, 12967, 13007, 13087, 13567, 13695, 13851, 14031, 14271, 20507, 20527, 20783, 20927, 21023, 21103, 21223, 21471, 21727, 21807, 22047, 22207, 28703, 28879, 28999, 29467, 29743, 29863, 30311, 30591, 30687, 30715, 30747] : List ℕ).contains (n % 32768)) = false := by
      rw [Bool.eq_false_iff]
      intro hh
      exact h5 (List.contains_iff_mem.mp hh)
    simp only [fc, hc, hc2]
    simp [h1, h3]
  have h := List.all_eq_true.mp fin_check n (List.mem_range.mpr h2)
  rw [hfc] at h
  simp only [Bool.not_true, Bool.false_or] at h
  exact descB_spec _ _ _ h

end OMA.P_Erdos1135_erdos_1135_R1_H2_R2_H4_R1_H3_R1_H1

open OMA.P_Erdos1135_erdos_1135_R1_H2_R2_H4_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H2_R2_H4_R1_H3_R1.H1 := ⟨res_part, fin_part⟩
