import OMAStatements.S_mo_100254
import Mathlib

open OMA.S_mo_100254

private lemma likelihood_nonneg (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (w : List ℕ) :
    0 ≤ likelihood p w := by
  unfold likelihood
  induction w with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_nonneg (hp a) ih

private lemma likelihood_pos (p : ℕ → ℝ) (hp : ∀ n, 0 < p n) (w : List ℕ) :
    0 < likelihood p w := by
  unfold likelihood
  induction w with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_pos (hp a) ih

private lemma likelihood_mono (p₁ p₂ : ℕ → ℝ) (hp₁ : ∀ n, 0 ≤ p₁ n) (hle : ∀ n, p₁ n ≤ p₂ n)
    (w : List ℕ) : likelihood p₁ w ≤ likelihood p₂ w := by
  unfold likelihood
  induction w with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_le_mul (hle a) ih (likelihood_nonneg p₁ hp₁ t) (le_trans (hp₁ a) (hle a))

theorem OMA.solution : type_of% @OMA.S_mo_100254.main := by
  rintro ⟨c, hc_nonneg, hc_sum⟩
  let q : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ (n + 1)
  have hq_pos : ∀ n, 0 < q n := fun n => by positivity
  have hq_sum : HasSum q 1 := by
    have h := hasSum_geometric_two.mul_left (1 / 2 : ℝ)
    have hfun : (fun n : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) = q := by
      funext n
      simp [q, pow_succ']
    rw [hfun] at h
    norm_num at h
    exact h
  have hq_mean_summable : Summable (fun n : ℕ => -(n : ℝ) * q n) := by
    have hs := summable_pow_mul_geometric_of_norm_lt_one (k := 1) (r := (1 / 2 : ℝ)) (by norm_num)
    have hs2 := hs.mul_left (-1 / 2 : ℝ)
    have hfun : (fun n : ℕ => (-1 / 2 : ℝ) * ((n : ℝ) ^ 1 * (1 / 2 : ℝ) ^ n)) =
        (fun n : ℕ => -(n : ℝ) * q n) := by
      funext n
      simp [q, pow_succ']
      ring
    rwa [hfun] at hs2
  obtain ⟨μ₀, hμ₀⟩ := hq_mean_summable
  let p : ℕ → ℕ → ℝ := fun N n => (1 / 2 : ℝ) * q n + if n = N then (1 / 2 : ℝ) else 0
  let μ : ℕ → ℝ := fun N => (1 / 2 : ℝ) * μ₀ - (N : ℝ) / 2
  have hp_unbounded : ∀ N, UnboundedLaw (p N) (μ N) := by
    intro N
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n
      have := hq_pos n
      dsimp [p]
      split_ifs <;> positivity
    · have h1 := hq_sum.mul_left (1 / 2 : ℝ)
      have h2 := hasSum_ite_eq N (1 / 2 : ℝ)
      have h12 := h1.add h2
      have hfun : (fun n : ℕ => (1 / 2 : ℝ) * q n + (if n = N then (1 / 2 : ℝ) else 0)) = p N := rfl
      rw [hfun] at h12
      norm_num at h12
      exact h12
    · have h1 := hμ₀.mul_left (1 / 2 : ℝ)
      have h2 := hasSum_ite_eq N (-(N : ℝ) * (1 / 2 : ℝ))
      have h12 := h1.add h2
      have hfun : (fun n : ℕ => (1 / 2 : ℝ) * (-(n : ℝ) * q n) +
          (if n = N then -(N : ℝ) * (1 / 2 : ℝ) else 0)) =
          (fun n : ℕ => -(n : ℝ) * p N n) := by
        funext n
        simp only [p]
        split_ifs with h
        · subst h; ring
        · ring
      rw [hfun] at h12
      have hval : (1 / 2 : ℝ) * μ₀ + -(N : ℝ) * (1 / 2 : ℝ) = μ N := by
        dsimp [μ]; ring
      rwa [hval] at h12
    · intro K
      refine ⟨K, le_rfl, ?_⟩
      have := hq_pos K
      dsimp [p]
      split_ifs <;> positivity
  have hc_zero : ∀ w, c w = 0 := by
    intro w
    let r : ℕ → ℝ := fun n => (1 / 2 : ℝ) * q n
    have hr_pos : ∀ n, 0 < r n := fun n => by have := hq_pos n; dsimp [r]; positivity
    have hC_nonneg : 0 ≤ c w * likelihood r w :=
      mul_nonneg (hc_nonneg w) (likelihood_nonneg r (fun n => le_of_lt (hr_pos n)) w)
    have hC_le : ∀ N, c w * likelihood r w ≤ Real.exp (μ N) := by
      intro N
      have hsumN := hc_sum (p N) (μ N) (hp_unbounded N)
      have hle_sum : c w * likelihood (p N) w ≤ Real.exp (μ N) := by
        refine le_hasSum hsumN w (fun u _ => ?_)
        exact mul_nonneg (hc_nonneg u) (likelihood_nonneg (p N) (hp_unbounded N).1 u)
      have hlik : likelihood r w ≤ likelihood (p N) w := by
        refine likelihood_mono r (p N) (fun n => le_of_lt (hr_pos n)) (fun n => ?_) w
        dsimp [r, p]
        split_ifs <;> linarith
      exact le_trans (mul_le_mul_of_nonneg_left hlik (hc_nonneg w)) hle_sum
    have hC_zero : c w * likelihood r w = 0 := by
      by_contra hne
      have hC_pos : 0 < c w * likelihood r w := lt_of_le_of_ne hC_nonneg (Ne.symm hne)
      obtain ⟨N, hN⟩ := exists_nat_gt (μ₀ - 2 * Real.log (c w * likelihood r w))
      have hlt : μ N < Real.log (c w * likelihood r w) := by
        dsimp [μ]
        linarith
      have hexp : Real.exp (μ N) < c w * likelihood r w := by
        calc Real.exp (μ N) < Real.exp (Real.log (c w * likelihood r w)) := Real.exp_lt_exp.mpr hlt
          _ = c w * likelihood r w := Real.exp_log hC_pos
      linarith [hC_le N]
    rcases mul_eq_zero.mp hC_zero with h | h
    · exact h
    · exact absurd h (ne_of_gt (likelihood_pos r hr_pos w))
  have h0 := hc_sum (p 0) (μ 0) (hp_unbounded 0)
  have hfun0 : (fun w => c w * likelihood (p 0) w) = (fun _ => (0 : ℝ)) := by
    funext w
    simp [hc_zero w]
  rw [hfun0] at h0
  have heq0 : Real.exp (μ 0) = 0 := h0.unique hasSum_zero
  exact absurd heq0 (ne_of_gt (Real.exp_pos (μ 0)))
