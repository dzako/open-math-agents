import OMAStatements.S_arxiv_2405_09741
import Mathlib

namespace OMA.P_arxiv_2405_09741

open scoped ENNReal NNReal
open OMA.S_arxiv_2405_09741

lemma inner_eq (μ : PMF ℕ) (m x : ℕ) :
    (∑' y, if m = x + y - 1 then μ y else 0) =
      ∑ y ∈ Finset.range (m + 2), if m = x + y - 1 then μ y else 0 := by
  apply tsum_eq_sum
  intro y hy
  simp only [Finset.mem_range, not_lt] at hy
  rw [if_neg]
  omega

lemma step_apply (μ : PMF ℕ) (m : ℕ) :
    binaryStep μ m = ∑ x ∈ Finset.range (m + 2),
      μ x * ∑ y ∈ Finset.range (m + 2), if m = x + y - 1 then μ y else 0 := by
  unfold binaryStep
  rw [PMF.bind_apply]
  simp only [PMF.map_apply]
  rw [tsum_eq_sum (s := Finset.range (m + 2))]
  · apply Finset.sum_congr rfl
    intro x _
    convert congrArg (fun t => μ x * t) (inner_eq μ m x)
  · intro x hx
    simp only [Finset.mem_range, not_lt] at hx
    have h0 : (∑ y ∈ Finset.range (m + 2), if m = x + y - 1 then μ y else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro y _
      rw [if_neg]
      omega
    have h1 := congrArg (fun t => μ x * t) ((inner_eq μ m x).trans h0)
    simp only [mul_zero] at h1
    convert h1

lemma mass_nonneg (μ : PMF ℕ) (k : ℕ) : 0 ≤ mass μ k := ENNReal.toReal_nonneg

lemma step_one (μ : PMF ℕ) :
    mass (binaryStep μ) 1 = mass μ 1 ^ 2 + 2 * mass μ 0 * mass μ 2 := by
  unfold mass
  rw [step_apply]
  simp [Finset.sum_range_succ, ENNReal.toReal_add, ENNReal.mul_ne_top, PMF.apply_ne_top]
  ring

lemma step_zero (μ : PMF ℕ) :
    mass (binaryStep μ) 0 = mass μ 0 ^ 2 + 2 * mass μ 0 * mass μ 1 := by
  unfold mass
  rw [step_apply]
  simp [Finset.sum_range_succ, ENNReal.toReal_add, ENNReal.mul_ne_top, PMF.apply_ne_top]
  ring

lemma three_le (μ : PMF ℕ) : mass μ 0 + mass μ 1 + mass μ 2 ≤ 1 := by
  have h := ENNReal.sum_le_tsum (f := fun k => μ k) (Finset.range 3)
  rw [PMF.tsum_coe] at h
  simp [Finset.sum_range_succ] at h
  unfold mass
  rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    ← ENNReal.toReal_add (by simp [ENNReal.add_eq_top, PMF.apply_ne_top]) (PMF.apply_ne_top _ _)]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h)

lemma mass_le_one (μ : PMF ℕ) (k : ℕ) : mass μ k ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one μ k)

lemma inv_step (μ : PMF ℕ) (h : mass μ 1 ≤ 2 / 3) : mass (binaryStep μ) 1 ≤ 1 / 2 := by
  rw [step_one]
  have h3 := three_le μ
  have n0 := mass_nonneg μ 0
  have n1 := mass_nonneg μ 1
  have n2 := mass_nonneg μ 2
  nlinarith [sq_nonneg (mass μ 0 - mass μ 2),
    mul_nonneg (show 0 ≤ 1 - mass μ 1 - (mass μ 0 + mass μ 2) by linarith)
      (show 0 ≤ 1 - mass μ 1 + (mass μ 0 + mass μ 2) by linarith),
    mul_nonneg n1 (show 0 ≤ 2 / 3 - mass μ 1 by linarith)]

noncomputable def tl (μ : PMF ℕ) : ℝ := 1 - mass μ 0 - mass μ 1

lemma grow_step (μ : PMF ℕ) (h : 2 / 3 < mass μ 1) : 5 / 4 * tl μ ≤ tl (binaryStep μ) := by
  unfold tl
  rw [step_one, step_zero]
  have h3 := three_le μ
  have n0 := mass_nonneg μ 0
  have n1 := mass_nonneg μ 1
  have n2 := mass_nonneg μ 2
  nlinarith [mul_nonneg (show 0 ≤ 1 - mass μ 0 - mass μ 1 by linarith)
      (show 0 ≤ 2 * mass μ 1 + (1 - mass μ 0 - mass μ 1) - 5 / 4 by linarith),
    mul_nonneg n0 (show 0 ≤ 1 - mass μ 0 - mass μ 1 - mass μ 2 by linarith)]

lemma all_big (μ0 : PMF ℕ) (m : ℕ) (h : 1 / 2 < mass (binaryStep^[m + 1] μ0) 1) :
    ∀ k ≤ m, 2 / 3 < mass (binaryStep^[k] μ0) 1 := by
  intro k hk
  by_contra hne
  rw [not_lt] at hne
  have key : ∀ j, mass (binaryStep^[k + 1 + j] μ0) 1 ≤ 1 / 2 := by
    intro j
    induction j with
    | zero =>
      rw [Nat.add_zero, Function.iterate_succ_apply']
      exact inv_step _ hne
    | succ j ih =>
      rw [show k + 1 + (j + 1) = (k + 1 + j) + 1 by ring, Function.iterate_succ_apply']
      exact inv_step _ (by linarith)
  have := key (m - k)
  rw [show k + 1 + (m - k) = m + 1 by omega] at this
  linarith

lemma growth (μ0 : PMF ℕ) (m : ℕ) (h : ∀ k ≤ m, 2 / 3 < mass (binaryStep^[k] μ0) 1) :
    ∀ k ≤ m, (5 / 4 : ℝ) ^ k * tl μ0 ≤ tl (binaryStep^[k] μ0) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := grow_step _ (h k (by omega))
    rw [Function.iterate_succ_apply', pow_succ]
    nlinarith

lemma floor_bound (c : ℝ) (hc : 0 < c) (m : ℕ)
    (hm : ⌊Real.logb (5 / 4) (1 / c)⌋₊ ≤ m) : 1 < (5 / 4 : ℝ) ^ (m + 1) * c := by
  have h1 := Nat.lt_floor_add_one (Real.logb (5 / 4) (1 / c))
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)] at h1
  have e : ((⌊Real.logb (5 / 4) (1 / c)⌋₊ : ℝ) + 1) = ((⌊Real.logb (5 / 4) (1 / c)⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast; ring
  rw [e, Real.rpow_natCast] at h1
  have h2 : (5 / 4 : ℝ) ^ (⌊Real.logb (5 / 4) (1 / c)⌋₊ + 1) ≤ (5 / 4 : ℝ) ^ (m + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : 1 / c < (5 / 4 : ℝ) ^ (m + 1) := lt_of_lt_of_le h1 h2
  rw [div_lt_iff₀ hc] at h3
  exact h3

lemma initial_apply (ν : PMF ℕ) (p : ℝ≥0) (hp : p ≤ 1) (k : ℕ) :
    initial ν p hp k = (p : ℝ≥0∞) * ν k + ((1 - p : ℝ≥0) : ℝ≥0∞) * (PMF.pure 0 : PMF ℕ) k := by
  simp [initial, PMF.bind_apply, tsum_fintype, PMF.ofFintype_apply]

lemma initial_one (ν : PMF ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    mass (initial ν p hp) 1 = (p : ℝ) * mass ν 1 := by
  unfold mass
  rw [initial_apply]
  simp

lemma initial_zero (ν : PMF ℕ) (p : ℝ≥0) (hp : p ≤ 1) (h0 : ν 0 = 0) :
    mass (initial ν p hp) 0 = 1 - (p : ℝ) := by
  unfold mass
  rw [initial_apply, h0]
  simp only [PMF.pure_apply, if_true, mul_one, mul_zero, zero_add]
  rw [ENNReal.coe_sub, ENNReal.coe_one,
    ENNReal.toReal_sub_of_le (by exact_mod_cast hp) ENNReal.one_ne_top]
  simp

lemma tail_le (ν : PMF ℕ) : mass ν 1 + tailMass ν ≤ 1 := by
  have h : ν.toMeasure {1} + ν.toMeasure (Set.Ici 2) ≤ 1 := by
    rw [← MeasureTheory.measure_union (Set.disjoint_singleton_left.mpr (by simp)) measurableSet_Ici]
    exact MeasureTheory.prob_le_one
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 1)] at h
  unfold mass tailMass
  rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (MeasureTheory.measure_ne_top _ _)]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h)

theorem solution_main : type_of% @OMA.S_arxiv_2405_09741.main := by
  intro ν p hp h0 hc n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  by_contra hcon
  rw [not_le] at hcon
  have hall := all_big _ m hcon
  have hg := growth _ m hall m le_rfl
  have hm := hall m le_rfl
  have ha0 := hall 0 (Nat.zero_le _)
  simp only [Function.iterate_zero, id] at ha0
  have hT : tl (binaryStep^[m] (initial ν p hp)) < 1 / 3 := by
    unfold tl
    have := mass_nonneg (binaryStep^[m] (initial ν p hp)) 0
    linarith
  have hT0 : tl (initial ν p hp) = (p : ℝ) * (1 - mass ν 1) := by
    unfold tl
    rw [initial_one, initial_zero ν p hp h0]
    ring
  rw [initial_one] at ha0
  have hν1 := mass_le_one ν 1
  have hν1n := mass_nonneg ν 1
  have hpn : (0 : ℝ) ≤ p := p.2
  have hp23 : (2 / 3 : ℝ) < p := by nlinarith
  have htl := tail_le ν
  have hfb := floor_bound (tailMass ν) hc m (by omega)
  set c := tailMass ν
  set P := (5 / 4 : ℝ) ^ m
  have hP : 0 < P := by positivity
  rw [pow_succ] at hfb
  have hPc : 4 / 5 < P * c := by nlinarith
  have hT0' : (p : ℝ) * c ≤ tl (initial ν p hp) := by
    rw [hT0]; exact mul_le_mul_of_nonneg_left (by linarith) hpn
  have : P * ((p : ℝ) * c) ≤ P * tl (initial ν p hp) := mul_le_mul_of_nonneg_left hT0' hP.le
  nlinarith

end OMA.P_arxiv_2405_09741

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_09741.main :=
  OMA.P_arxiv_2405_09741.solution_main
