import OMAStatements.S_arxiv_2602_05622
import Mathlib

namespace OMA.S_arxiv_2602_05622

private lemma harmonic_le_nat (n : ℕ) : (harmonic n : ℝ) ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ]
    push_cast
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    rw [one_div] at h1
    linarith

private lemma partial_sum_harmonic_geom (x : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, x ^ (n + 1) * (1 - x) * (harmonic (n + 1) : ℝ) =
      (∑ k ∈ Finset.range N, x ^ (k + 1) / ((k : ℝ) + 1)) - x ^ (N + 1) * (harmonic N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, harmonic_succ]
    push_cast
    rw [pow_succ (a := x) (N + 1)]
    ring

private lemma hasSum_geom_harmonic {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum (fun n : ℕ => x ^ (n + 1) * (1 - x) * (harmonic (n + 1) : ℝ)) (-Real.log (1 - x)) := by
  have hnonneg : ∀ n : ℕ, 0 ≤ x ^ (n + 1) * (1 - x) * (harmonic (n + 1) : ℝ) := by
    intro n
    have h1 : 0 ≤ (harmonic (n + 1) : ℝ) := by
      have : (0 : ℚ) ≤ harmonic (n + 1) := by
        unfold harmonic
        exact Finset.sum_nonneg fun i _ => by positivity
      exact_mod_cast this
    have h2 : 0 ≤ 1 - x := by linarith
    positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  simp_rw [partial_sum_harmonic_geom]
  have hlog : Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, x ^ (k + 1) / ((k : ℝ) + 1))
      Filter.atTop (nhds (-Real.log (1 - x))) := by
    have hs := Real.hasSum_pow_div_log_of_abs_lt_one (show |x| < 1 by rw [abs_of_pos hx0]; exact hx1)
    exact hs.tendsto_sum_nat
  have htail : Filter.Tendsto (fun N : ℕ => x ^ (N + 1) * (harmonic N : ℝ))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (g := fun N : ℕ => x * ((N : ℝ) * x ^ N)) ?_ ?_ ?_
    · intro N
      have h1 : 0 ≤ (harmonic N : ℝ) := by
        have : (0 : ℚ) ≤ harmonic N := by
          unfold harmonic
          exact Finset.sum_nonneg fun i _ => by positivity
        exact_mod_cast this
      positivity
    · intro N
      have hle := harmonic_le_nat N
      rw [pow_succ']
      calc x * x ^ N * (harmonic N : ℝ) ≤ x * x ^ N * (N : ℝ) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = x * ((N : ℝ) * x ^ N) := by ring
    · have h1 : Filter.Tendsto (fun N : ℕ => (N : ℝ) * x ^ N) Filter.atTop (nhds 0) :=
        tendsto_self_mul_const_pow_of_lt_one (le_of_lt hx0) hx1
      simpa using h1.const_mul x
  simpa using hlog.sub htail

lemma solution_aux : ∀ (p α τ : ℝ), 0 < p → p < 1 → 1 - α ≤ p → p ≤ α → α < 1 → 0 < τ →
    HasSum (fun n : ℕ =>
      τ * (p ^ (n + 1) * (1 - p) - (1 - p) ^ (n + 1) * p) * (harmonic (n + 1) : ℝ))
      (τ * Real.log (p / (1 - p))) ∧
    HasSum (fun n : ℕ => p ^ (n + 1) + (1 - p) ^ (n + 1))
      (p / (1 - p) + (1 - p) / p) ∧
    1 + (p / (1 - p) + (1 - p) / p) ≤ 1 + 1 / (1 - α) := by
  intro p α τ hp0 hp1 h1αp hpα hα1 _
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hasSum_geom_harmonic hp0 hp1
    have h2 := hasSum_geom_harmonic hq0 hq1
    have hsub := (h1.sub h2).mul_left τ
    have hfn : (fun n : ℕ => τ * (p ^ (n + 1) * (1 - p) * (harmonic (n + 1) : ℝ) -
        (1 - p) ^ (n + 1) * (1 - (1 - p)) * (harmonic (n + 1) : ℝ))) =
        (fun n : ℕ => τ * (p ^ (n + 1) * (1 - p) - (1 - p) ^ (n + 1) * p) * (harmonic (n + 1) : ℝ)) := by
      ext n; ring
    have hval : τ * (-Real.log (1 - p) - -Real.log (1 - (1 - p))) = τ * Real.log (p / (1 - p)) := by
      rw [sub_sub_cancel, Real.log_div (ne_of_gt hp0) (ne_of_gt hq0)]
      ring
    rwa [hfn, hval] at hsub
  · have hg1 : HasSum (fun n : ℕ => p ^ (n + 1)) (p / (1 - p)) := by
      have h := (hasSum_geometric_of_lt_one (le_of_lt hp0) hp1).mul_left p
      have hfn : (fun n : ℕ => p * p ^ n) = (fun n : ℕ => p ^ (n + 1)) := by
        ext n; rw [pow_succ']
      rw [hfn, ← div_eq_mul_inv] at h
      exact h
    have hg2 : HasSum (fun n : ℕ => (1 - p) ^ (n + 1)) ((1 - p) / p) := by
      have h := (hasSum_geometric_of_lt_one (le_of_lt hq0) hq1).mul_left (1 - p)
      have hfn : (fun n : ℕ => (1 - p) * (1 - p) ^ n) = (fun n : ℕ => (1 - p) ^ (n + 1)) := by
        ext n; rw [pow_succ']
      rw [hfn, sub_sub_cancel, ← div_eq_mul_inv] at h
      exact h
    exact hg1.add hg2
  · have hα_pos : 0 < 1 - α := by linarith
    have hα_half : 1 / 2 ≤ α := by linarith
    have hprod_le : α * (1 - α) ≤ p * (1 - p) := by nlinarith
    have h1 : p / (1 - p) + (1 - p) / p = 1 / (p * (1 - p)) - 2 := by
      field_simp [ne_of_gt hp0, ne_of_gt hq0]
      ring
    have h2 : 1 / (p * (1 - p)) ≤ 1 / (α * (1 - α)) :=
      one_div_le_one_div_of_le (by positivity) hprod_le
    have h3 : 1 / (α * (1 - α)) - 2 ≤ 1 / (1 - α) := by
      have hα_gt0 : 0 < α := by linarith
      rw [sub_le_iff_le_add]
      have hdiff : 1 / (1 - α) + 2 - 1 / (α * (1 - α)) = (2 * α - 1) / α := by
        field_simp [ne_of_gt hα_gt0, ne_of_gt hα_pos]
        ring
      have hnn : 0 ≤ (2 * α - 1) / α := div_nonneg (by linarith) (le_of_lt hα_gt0)
      linarith
    linarith

end OMA.S_arxiv_2602_05622

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_05622.main := OMA.S_arxiv_2602_05622.solution_aux
