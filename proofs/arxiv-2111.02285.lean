import OMAStatements.S_arxiv_2111_02285
import Mathlib

namespace P14arxiv211102285
open Filter Set
open scoped Topology

theorem ratio_le_two (l : ℝ) (hl : 0 < l) (R : ℝ) (hR : 2 * R ≤ l) (s : ℂ) (hs : ‖s‖ < R) :
    ‖(l : ℂ) / (s + l)‖ ≤ 2 := by
  have h1 : ‖(l : ℂ)‖ = l := by simp [abs_of_pos hl]
  have h2 : ‖(l : ℂ)‖ ≤ ‖s + l‖ + ‖s‖ := by
    calc ‖(l : ℂ)‖ = ‖(s + l) - s‖ := by ring_nf
      _ ≤ ‖s + l‖ + ‖s‖ := norm_sub_le _ _
  have hpos : 0 < ‖s + (l : ℂ)‖ := by linarith
  rw [norm_div, h1, div_le_iff₀ hpos]
  linarith

theorem ne_zero_ball (l : ℝ) (s : ℂ) (hs : ‖s‖ < l) : s + (l : ℂ) ≠ 0 := by
  intro h
  have hl : 0 ≤ l := (norm_nonneg s).trans hs.le
  have : s = -(l : ℂ) := by linear_combination h
  rw [this, norm_neg] at hs
  simp [abs_of_nonneg hl] at hs

theorem ratio_le_one (l : ℝ) (hl : 0 < l) (s : ℂ) (hs : 0 < s.re) : ‖(l : ℂ) / (s + l)‖ ≤ 1 := by
  have h1 : ‖(l : ℂ)‖ = l := by simp [abs_of_pos hl]
  have h2 : (s + l).re ≤ ‖s + (l : ℂ)‖ := Complex.re_le_norm _
  have h3 : (s + (l : ℂ)).re = s.re + l := by simp
  have hpos : 0 < ‖s + (l : ℂ)‖ := by linarith
  rw [norm_div, h1, div_le_iff₀ hpos]
  linarith

theorem ne_zero_re (l : ℝ) (hl : 0 < l) (s : ℂ) (hs : 0 < s.re) : s + (l : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

theorem term_diff (l : ℝ) (b : ℝ) (U : Set ℂ) (hU : ∀ s ∈ U, s + (l : ℂ) ≠ 0) :
    DifferentiableOn ℂ (fun s : ℂ => (b : ℂ) * ((l : ℂ) / (s + l))) U := by
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.const_mul
  fun_prop (disch := exact hU s hs)

/-- the tail-modified terms -/
noncomputable def tailTerm (lam : ℕ → ℝ) (b : ℕ → ℝ) (N n : ℕ) (s : ℂ) : ℂ :=
  if n < N then 0 else (b n : ℂ) * ((lam n : ℂ) / (s + lam n))

theorem tail_bound (lam : ℕ → ℝ) (b : ℕ → ℝ) (hpos : ∀ n, 0 < lam n) (R : ℝ) (N : ℕ)
    (hN : ∀ n ≥ N, 2 * R ≤ lam n) (n : ℕ) (s : ℂ) (hs : ‖s‖ < R) :
    ‖tailTerm lam b N n s‖ ≤ if n < N then 0 else 2 * ‖b n‖ := by
  unfold tailTerm
  split_ifs with h
  · simp
  · rw [norm_mul, Complex.norm_real, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (ratio_le_two _ (hpos n) R (hN n (not_lt.mp h)) s hs)
      (norm_nonneg _)

theorem summable_u (b : ℕ → ℝ) (hb : Summable (fun n => ‖b n‖)) (N : ℕ) :
    Summable (fun n : ℕ => if n < N then (0 : ℝ) else 2 * ‖b n‖) := by
  apply (hb.mul_left 2).of_nonneg_of_le
  · intro n; split_ifs <;> positivity
  · intro n; split_ifs <;> simp

theorem term_summable (lam : ℕ → ℝ) (b : ℕ → ℝ) (hpos : ∀ n, 0 < lam n) (hb : Summable (fun n => ‖b n‖))
    (R : ℝ) (N : ℕ) (hN : ∀ n ≥ N, 2 * R ≤ lam n) (s : ℂ) (hs : ‖s‖ < R) :
    Summable (fun n => tailTerm lam b N n s) :=
  Summable.of_norm_bounded (summable_u b hb N) (fun n => tail_bound lam b hpos R N hN n s hs)

theorem decomp (lam : ℕ → ℝ) (b : ℕ → ℝ) (hpos : ∀ n, 0 < lam n) (hb : Summable (fun n => ‖b n‖))
    (R : ℝ) (N : ℕ) (hN : ∀ n ≥ N, 2 * R ≤ lam n) (s : ℂ) (hs : ‖s‖ < R) :
    (∑' n, (b n : ℂ) * ((lam n : ℂ) / (s + lam n))) =
      (∑' n, tailTerm lam b N n s) + ∑ n ∈ Finset.range N, (b n : ℂ) * ((lam n : ℂ) / (s + lam n)) := by
  have hsplit : ∀ n, (b n : ℂ) * ((lam n : ℂ) / (s + lam n)) =
      tailTerm lam b N n s + (if n < N then (b n : ℂ) * ((lam n : ℂ) / (s + lam n)) else 0) := by
    intro n
    unfold tailTerm
    split_ifs <;> simp
  have hfin : Summable (fun n => if n < N then (b n : ℂ) * ((lam n : ℂ) / (s + lam n)) else 0) := by
    apply summable_of_ne_finset_zero (s := Finset.range N)
    intro n hn
    simp only [Finset.mem_range] at hn
    simp [hn]
  rw [tsum_congr hsplit, Summable.tsum_add (term_summable lam b hpos hb R N hN s hs) hfin]
  congr 1
  rw [tsum_eq_sum (s := Finset.range N)]
  · apply Finset.sum_congr rfl
    intro n hn
    simp only [Finset.mem_range] at hn
    simp [hn]
  · intro n hn
    simp only [Finset.mem_range] at hn
    simp [hn]

theorem partial_eq (lam : ℕ → ℝ) (b : ℕ → ℝ) (N M : ℕ) (hM : N ≤ M) (s : ℂ) :
    ∑ n ∈ Finset.range M, (b n : ℂ) * ((lam n : ℂ) / (s + lam n)) =
      (∑ n ∈ Finset.range M, tailTerm lam b N n s) +
        ∑ n ∈ Finset.range N, (b n : ℂ) * ((lam n : ℂ) / (s + lam n)) := by
  rw [← Finset.sum_range_add_sum_Ico _ hM, ← Finset.sum_range_add_sum_Ico _ hM]
  have h1 : ∑ n ∈ Finset.range N, tailTerm lam b N n s = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    simp only [Finset.mem_range] at hn
    simp [tailTerm, hn]
  have h2 : ∑ n ∈ Finset.Ico N M, tailTerm lam b N n s =
      ∑ n ∈ Finset.Ico N M, (b n : ℂ) * ((lam n : ℂ) / (s + lam n)) := by
    apply Finset.sum_congr rfl
    intro n hn
    simp only [Finset.mem_Ico] at hn
    simp [tailTerm, not_lt.mpr hn.1]
  rw [h1, h2]
  ring

theorem exists_N (lam : ℕ → ℝ) (hlim : Tendsto lam atTop atTop) (R : ℝ) :
    ∃ N, ∀ n ≥ N, 2 * R ≤ lam n :=
  eventually_atTop.mp (hlim.eventually_ge_atTop (2 * R))

theorem part1 (lam : ℕ → ℝ) (b : ℕ → ℝ) (hpos : ∀ n, 0 < lam n) (hlim : Tendsto lam atTop atTop)
    (hb : Summable (fun n => ‖b n‖)) (R : ℝ) (S : Set ℂ) (hS : S ⊆ Metric.ball 0 R) :
    TendstoUniformlyOn (fun M s => ∑ n ∈ Finset.range M, (b n : ℂ) * ((lam n : ℂ) / (s + lam n)))
      (fun s => ∑' n, (b n : ℂ) * ((lam n : ℂ) / (s + lam n))) atTop S := by
  obtain ⟨N, hN⟩ := exists_N lam hlim R
  have hs' : ∀ s ∈ S, ‖s‖ < R := fun s hs => by simpa using hS hs
  have hT := tendstoUniformlyOn_tsum_nat (summable_u b hb N) (s := S)
    (fun n s hs => tail_bound lam b hpos R N hN n s (hs' s hs))
  rw [Metric.tendstoUniformlyOn_iff] at hT ⊢
  intro ε hε
  filter_upwards [hT ε hε, eventually_ge_atTop N] with M hM hMN s hs
  rw [decomp lam b hpos hb R N hN s (hs' s hs), partial_eq lam b N M hMN s, dist_add_right]
  exact hM s hs

theorem part2 (lam : ℕ → ℝ) (b : ℕ → ℝ) (hpos : ∀ n, 0 < lam n) (hlim : Tendsto lam atTop atTop)
    (hb : Summable (fun n => ‖b n‖)) :
    DifferentiableOn ℂ (fun s => ∑' n, (b n : ℂ) * ((lam n : ℂ) / (s + lam n)))
      (range fun n => -(lam n : ℂ))ᶜ := by
  intro s0 hs0
  set R := ‖s0‖ + 1
  obtain ⟨N, hN⟩ := exists_N lam hlim R
  have hball : Metric.ball (0 : ℂ) R ∈ 𝓝 s0 :=
    Metric.isOpen_ball.mem_nhds (by simp [R])
  have heq : (fun s => ∑' n, (b n : ℂ) * ((lam n : ℂ) / (s + lam n))) =ᶠ[𝓝 s0]
      (fun s => (∑' n, tailTerm lam b N n s) +
        ∑ n ∈ Finset.range N, (b n : ℂ) * ((lam n : ℂ) / (s + lam n))) := by
    filter_upwards [hball] with s hs
    exact decomp lam b hpos hb R N hN s (by simpa using hs)
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.congr_of_eventuallyEq _ heq
  apply DifferentiableAt.add
  · have hd : DifferentiableOn ℂ (fun s => ∑' n, tailTerm lam b N n s) (Metric.ball 0 R) := by
      apply Complex.differentiableOn_tsum_of_summable_norm (summable_u b hb N) _ Metric.isOpen_ball
      · intro n s hs
        exact tail_bound lam b hpos R N hN n s (by simpa using hs)
      · intro n
        unfold tailTerm
        by_cases h : n < N
        · simp only [h, if_true]
          exact differentiableOn_const _
        · simp only [h, if_false]
          apply term_diff
          intro s hs
          apply ne_zero_ball
          have h1 : ‖s‖ < R := by simpa using hs
          have h2 := hN n (not_lt.mp h)
          have h3 : 0 < R := by positivity
          linarith
    exact hd.differentiableAt hball
  · apply DifferentiableAt.fun_sum
    intro n _
    apply DifferentiableAt.const_mul
    have hne : (s0 + (lam n : ℂ)) ≠ 0 := by
      intro h
      apply hs0
      exact ⟨n, by linear_combination -h⟩
    fun_prop (disch := exact hne)

end P14arxiv211102285

open P14arxiv211102285 OMA.S_arxiv_2111_02285 Filter Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_02285.main := by
  intro I _ lam a left right hpos hlim hlr hsum hsumk
  refine ⟨?_, ?_, ?_⟩
  · intro k R _
    exact part1 lam (a k) hpos hlim (hsum k) R _ inter_subset_left
  · intro k
    exact part2 lam (a k) hpos hlim (hsum k)
  · have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    apply DifferentiableOn.analyticOnNhd _ hU
    have hinner : ∀ k, DifferentiableOn ℂ (fun s => ∑' n, spectralTerm lam a k n s) {s : ℂ | 0 < s.re} := by
      intro k
      apply Complex.differentiableOn_tsum_of_summable_norm (hsum k) _ hU
      · intro n s hs
        unfold spectralTerm
        rw [norm_mul, Complex.norm_real]
        exact mul_le_of_le_one_right (norm_nonneg _) (ratio_le_one _ (hpos n) s hs)
      · intro n
        exact term_diff (lam n) (a k n) _ (fun s hs => ne_zero_re _ (hpos n) s hs)
    have hinner_le : ∀ k, ∀ s : ℂ, 0 < s.re → ‖∑' n, spectralTerm lam a k n s‖ ≤ ∑' n, ‖a k n‖ := by
      intro k s hs
      have hb : ∀ n, ‖spectralTerm lam a k n s‖ ≤ ‖a k n‖ := by
        intro n
        unfold spectralTerm
        rw [norm_mul, Complex.norm_real]
        exact mul_le_of_le_one_right (norm_nonneg _) (ratio_le_one _ (hpos n) s hs)
      have hs' : Summable (fun n => ‖spectralTerm lam a k n s‖) :=
        (hsum k).of_nonneg_of_le (fun n => norm_nonneg _) hb
      calc ‖∑' n, spectralTerm lam a k n s‖ ≤ ∑' n, ‖spectralTerm lam a k n s‖ := norm_tsum_le_tsum_norm hs'
        _ ≤ ∑' n, ‖a k n‖ := hs'.tsum_le_tsum hb (hsum k)
    have hexp : ∀ (l : ℝ), 0 ≤ l → ∀ s : ℂ, 0 < s.re → ‖Complex.exp (-(l : ℂ) * s)‖ ≤ 1 := by
      intro l hl s hs
      rw [Complex.norm_exp]
      apply Real.exp_le_one_iff.mpr
      have : (-(l : ℂ) * s).re = -l * s.re := by simp
      rw [this]
      nlinarith
    apply Complex.differentiableOn_tsum_of_summable_norm (hsumk.mul_left 2) _ hU
    · intro k s hs
      rw [norm_mul]
      have h1 : ‖Complex.exp (-(left k : ℂ) * s) - Complex.exp (-(right k : ℂ) * s)‖ ≤ 2 := by
        calc _ ≤ ‖Complex.exp (-(left k : ℂ) * s)‖ + ‖Complex.exp (-(right k : ℂ) * s)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (hexp _ (hlr k).1 s hs) (hexp _ (hlr k).2 s hs)
          _ = 2 := by norm_num
      exact mul_le_mul h1 (hinner_le k s hs) (norm_nonneg _) (by norm_num)
    · intro k
      apply DifferentiableOn.mul _ (hinner k)
      apply DifferentiableOn.sub <;> apply Differentiable.differentiableOn <;> fun_prop
