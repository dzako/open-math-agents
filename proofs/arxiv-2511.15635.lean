import OMAStatements.S_arxiv_2511_15635
import Mathlib

open Filter Topology

namespace OMA.HF2511

open OMA.S_arxiv_2511_15635

lemma not_summable_inv (p : ℕ → ℕ) (hp : Function.Injective p) (α : ℝ)
    (h : IsRegularOfDensity (Set.range p) α) :
    ¬ Summable (fun i => (1:ℝ) / (p i : ℝ)) := by
  intro hs
  obtain ⟨hα, hprime, θ, U, hU, hsub, hdiff, hsum⟩ := h
  have hp2 : ∀ i, 2 ≤ p i := fun i => (hprime _ ⟨i, rfl⟩).two_le
  have hbound : ∀ s : ℝ, 1 < s →
      ‖∑' q : Set.range p, ((q : ℕ) : ℂ) ^ (-(s:ℂ))‖ ≤ ∑' i, (1:ℝ) / (p i : ℝ) := by
    intro s hs1
    have e := Equiv.tsum_eq (Equiv.ofInjective p hp)
      (fun q : Set.range p => ((q : ℕ) : ℂ) ^ (-(s:ℂ)))
    rw [← e]
    refine tsum_of_norm_bounded hs.hasSum (fun i => ?_)
    have hpos : 0 < p i := by have := hp2 i; omega
    have h1 : (1:ℝ) ≤ (p i : ℝ) := by exact_mod_cast hpos
    simp only [Equiv.ofInjective_apply]
    rw [Complex.norm_natCast_cpow_of_pos hpos]
    simp only [Complex.neg_re, Complex.ofReal_re]
    calc (p i : ℝ) ^ (-s) ≤ (p i : ℝ) ^ (-1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      _ = 1 / (p i : ℝ) := by rw [Real.rpow_neg_one]; simp
  have hlog : Tendsto (fun s : ℝ => Real.log (1 / (s - 1))) (𝓝[>] 1) atTop := by
    apply Real.tendsto_log_atTop.comp
    have h0 : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have : Tendsto (fun s : ℝ => s - 1) (𝓝 1) (𝓝 (1 - 1)) :=
          (continuous_id.sub continuous_const).tendsto 1
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        simpa using hs
    have := tendsto_inv_nhdsGT_zero.comp h0
    refine this.congr (fun s => ?_)
    simp [one_div]
  have hθc : ContinuousAt θ 1 :=
    hdiff.continuousOn.continuousAt (hU.mem_nhds (hsub (by simp)))
  have hθre : Tendsto (fun s : ℝ => (θ (s:ℂ)).re) (𝓝[>] 1) (𝓝 (θ 1).re) := by
    have h1 : ContinuousAt (fun s : ℝ => (θ (s:ℂ)).re) 1 := by
      have : ContinuousAt (fun s : ℝ => θ (s:ℂ)) 1 := by
        have h2 : ContinuousAt θ ((1:ℝ):ℂ) := by simpa using hθc
        exact h2.comp Complex.continuous_ofReal.continuousAt
      exact Complex.continuous_re.continuousAt.comp this
    simpa using h1.tendsto.mono_left nhdsWithin_le_nhds
  have hbig : Tendsto (fun s : ℝ => α * Real.log (1 / (s - 1)) + (θ (s:ℂ)).re)
      (𝓝[>] 1) atTop :=
    (hlog.const_mul_atTop hα).atTop_add hθre
  have hev := hbig.eventually (eventually_gt_atTop (∑' i, (1:ℝ) / (p i : ℝ)))
  have hmem : ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s := self_mem_nhdsWithin
  obtain ⟨s, hs1, hs2⟩ := (hmem.and hev).exists
  have hb := hbound s hs1
  have := hsum (s:ℂ) (by simpa using hs1)
  have hre : (∑' q : Set.range p, ((q : ℕ) : ℂ) ^ (-(s:ℂ))).re =
      α * Real.log (1 / (s - 1)) + (θ (s:ℂ)).re := by
    rw [this]
    have hpos : (0:ℝ) ≤ 1 / (s - 1) := by
      have : 0 < s - 1 := by linarith
      positivity
    have hl : Complex.log (1 / ((s:ℂ) - 1)) = ((Real.log (1 / (s - 1)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_log hpos]
      push_cast
      rfl
    rw [hl]
    simp [Complex.add_re, Complex.mul_re]
  have := Complex.re_le_norm (∑' q : Set.range p, ((q : ℕ) : ℂ) ^ (-(s:ℂ)))
  linarith

lemma prod_tendsto (p : ℕ → ℕ) (hp : Function.Injective p)
    (hnot : ¬ Summable (fun i => (1:ℝ) / (p i : ℝ))) (hp2 : ∀ i, 2 ≤ p i)
    (f g : Polynomial ℝ) (hf : f.Monic) (hg : g.Monic) (hd : g.natDegree = f.natDegree + 1) :
    Tendsto (fun k : ℕ => ∏ i ∈ Finset.range k,
      (1 - f.eval (p i : ℝ) / g.eval (p i : ℝ))) atTop (𝓝 0) := by
  set a : ℕ → ℝ := fun i => f.eval (p i : ℝ) / g.eval (p i : ℝ) with ha
  have hf0 : f ≠ 0 := hf.ne_zero
  have hg0 : g ≠ 0 := hg.ne_zero
  have hfX0 : f * Polynomial.X ≠ 0 := mul_ne_zero hf0 Polynomial.X_ne_zero
  have hdeg : (f * Polynomial.X).degree = g.degree := by
    rw [Polynomial.degree_eq_natDegree hfX0, Polynomial.degree_eq_natDegree hg0,
      Polynomial.natDegree_mul_X hf0, hd]
  have hlim := Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq (f * Polynomial.X) g hdeg
  have hlc : (f * Polynomial.X).leadingCoeff / g.leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff_mul, hf.leadingCoeff, hg.leadingCoeff]; simp
  rw [hlc] at hlim
  have hpt : Tendsto p atTop atTop := by
    simpa [Nat.cofinite_eq_atTop] using hp.tendsto_cofinite
  have hpr : Tendsto (fun i => (p i : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hpt
  have hai : Tendsto (fun i => a i * (p i : ℝ)) atTop (𝓝 1) := by
    have := hlim.comp hpr
    refine this.congr (fun i => ?_)
    simp only [Function.comp, Polynomial.eval_mul, Polynomial.eval_X, ha]
    ring
  have hev := hai.eventually (Ioo_mem_nhds (show (1/2:ℝ) < 1 by norm_num)
    (show (1:ℝ) < 3/2 by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hpposR : ∀ i, (2:ℝ) ≤ (p i : ℝ) := fun i => by exact_mod_cast hp2 i
  have hlow : ∀ i, N ≤ i → 1 / (p i : ℝ) ≤ 2 * a i := by
    intro i hi
    have h := (hN i hi).1
    have hpp : 0 < (p i : ℝ) := by linarith [hpposR i]
    rw [div_le_iff₀ hpp]
    nlinarith
  have hnn : ∀ i, N ≤ i → 0 ≤ a i := by
    intro i hi
    have h := (hN i hi).1
    have hpp : 0 < (p i : ℝ) := by linarith [hpposR i]
    by_contra hneg
    push Not at hneg
    nlinarith
  have hle1 : ∀ i, N ≤ i → a i ≤ 1 := by
    intro i hi
    have h := (hN i hi).2
    have hpp := hpposR i
    by_contra hneg
    push Not at hneg
    nlinarith
  set b : ℕ → ℝ := fun j => a (N + j) with hb
  have hb0 : ∀ j, 0 ≤ b j := fun j => hnn _ (Nat.le_add_right _ _)
  have hbns : ¬ Summable b := by
    intro hsb
    apply hnot
    have h2 : Summable (fun j : ℕ => (1:ℝ) / (p (N + j) : ℝ)) := by
      refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) (hsb.mul_left 2)
      · have := hpposR (N + j); positivity
      · exact hlow _ (Nat.le_add_right _ _)
    have h3 : Summable (fun j : ℕ => (1:ℝ) / (p (j + N) : ℝ)) := by
      simpa [add_comm] using h2
    exact (summable_nat_add_iff N).mp h3
  have hS : Tendsto (fun n => ∑ i ∈ Finset.range n, b i) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hb0).mp hbns
  have hQ : Tendsto (fun m : ℕ => ∏ j ∈ Finset.range m, (1 - b j)) atTop (𝓝 0) := by
    have hup : ∀ m, ∏ j ∈ Finset.range m, (1 - b j) ≤ Real.exp (-∑ j ∈ Finset.range m, b j) := by
      intro m
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_le_prod (fun j _ => ?_) (fun j _ => ?_)
      · linarith [hle1 _ (Nat.le_add_right N j)]
      · have := Real.add_one_le_exp (-b j)
        linarith
    have hlo : ∀ m, 0 ≤ ∏ j ∈ Finset.range m, (1 - b j) := fun m =>
      Finset.prod_nonneg (fun j _ => by linarith [hle1 _ (Nat.le_add_right N j)])
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hS) hlo hup
  have key : Tendsto (fun m : ℕ => ∏ i ∈ Finset.range (m + N), (1 - a i)) atTop (𝓝 0) := by
    have := hQ.const_mul (∏ i ∈ Finset.range N, (1 - a i))
    rw [mul_zero] at this
    refine this.congr (fun m => ?_)
    rw [add_comm m N, Finset.prod_range_add]
  exact (tendsto_add_atTop_iff_nat N).mp key

end OMA.HF2511

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_15635.main := by
  intro p hp hreg f g hf hg hd hne
  obtain ⟨α, hα, hR⟩ := hreg
  have hnot := OMA.HF2511.not_summable_inv p hp α hR
  have hp2 : ∀ i, 2 ≤ p i := fun i => (hR.2.1 _ ⟨i, rfl⟩).two_le
  exact OMA.HF2511.prod_tendsto p hp hnot hp2 f g hf hg hd
