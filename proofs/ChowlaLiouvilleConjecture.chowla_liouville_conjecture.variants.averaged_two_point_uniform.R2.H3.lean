import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2

-- Step ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform.R2.H3: hypothesis H3 of reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform.R2
-- Credit: @longvvy

/-!
Elementary block-averaging principle (`H3` of `averaged_two_point_uniform.R2`):
uniform short-block upper bounds on `[0, 1]`-valued sequences imply convergence of
the average over `range (H N)` to `0` whenever `H N → ∞` with `H N ≤ N`.
-/

private lemma sum_range_mul_blocks (g : ℕ → ℝ) (q m : ℕ) :
    ∑ i ∈ Finset.range (q * m), g i =
      ∑ k ∈ Finset.range q, ∑ i ∈ Finset.range m, g (k * m + i) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.add_mul, one_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]

theorem OMA.solution :
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2.H3 := by
  intro f H hH hHN hf hblock
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ := hblock (ε / 2) (by positivity)
  let m : ℕ := max M 1
  have hMm : M ≤ m := le_max_left M 1
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_right M 1)
  obtain ⟨K, hK⟩ := exists_nat_gt ((m : ℝ) / (ε / 2))
  let K' : ℕ := max K 1
  have hK'_pos : 0 < K' := lt_of_lt_of_le Nat.zero_lt_one (le_max_right K 1)
  have hHK : ∀ᶠ N : ℕ in Filter.atTop, K' ≤ H N :=
    hH.eventually (Filter.eventually_ge_atTop K')
  have hNsq : ∀ᶠ N : ℕ in Filter.atTop, m * m ≤ N :=
    Filter.eventually_ge_atTop (m * m)
  filter_upwards [hM, hHN, hHK, hNsq] with N hMN hHleN hHgeK hmsq
  have hHpos : 0 < H N := lt_of_lt_of_le hK'_pos hHgeK
  have hHposR : (0 : ℝ) < (H N : ℝ) := by exact_mod_cast hHpos
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range (H N), f N i :=
    Finset.sum_nonneg (fun i _ => (hf N i).1)
  let q : ℕ := H N / m
  let r : ℕ := H N % m
  have hqr : q * m + r = H N := by
    dsimp [q, r]
    rw [mul_comm]
    exact Nat.div_add_mod (H N) m
  have hr_lt : r < m := Nat.mod_lt (H N) hm_pos
  have hblock_sum :
      ∑ k ∈ Finset.range q, ∑ i ∈ Finset.range m, f N (k * m + i) ≤
        (q : ℝ) * ((m : ℝ) * (ε / 2)) := by
    calc
      ∑ k ∈ Finset.range q, ∑ i ∈ Finset.range m, f N (k * m + i)
          ≤ ∑ _k ∈ Finset.range q, ((m : ℝ) * (ε / 2)) := by
            refine Finset.sum_le_sum (fun k hk => ?_)
            have hk_lt : k < q := Finset.mem_range.mp hk
            have hkm_le_qm : k * m + m ≤ q * m := by
              have h1 : k + 1 ≤ q := hk_lt
              calc
                k * m + m = (k + 1) * m := by ring
                _ ≤ q * m := Nat.mul_le_mul_right m h1
            have hkm_le_N : k * m + m ≤ N := by omega
            exact hMN m hMm hmsq (k * m) hkm_le_N
      _ = (q : ℝ) * ((m : ℝ) * (ε / 2)) := by
            simp [nsmul_eq_mul]
  have hrem_sum : ∑ i ∈ Finset.range r, f N (q * m + i) ≤ (r : ℝ) := by
    calc
      ∑ i ∈ Finset.range r, f N (q * m + i)
          ≤ ∑ _i ∈ Finset.range r, (1 : ℝ) :=
            Finset.sum_le_sum (fun i _ => (hf N (q * m + i)).2)
      _ = (r : ℝ) := by simp
  have hqm_le_H : (q * m : ℝ) ≤ (H N : ℝ) := by
    exact_mod_cast (show q * m ≤ H N by omega)
  have htotal :
      ∑ i ∈ Finset.range (H N), f N i < (H N : ℝ) * (ε / 2) + (m : ℝ) := by
    conv_lhs => rw [← hqr, Finset.sum_range_add, sum_range_mul_blocks]
    have hr_ltR : (r : ℝ) < (m : ℝ) := by exact_mod_cast hr_lt
    have hq_bound : (q : ℝ) * ((m : ℝ) * (ε / 2)) ≤ (H N : ℝ) * (ε / 2) := by
      have : (q : ℝ) * ((m : ℝ) * (ε / 2)) = (q * m : ℝ) * (ε / 2) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hqm_le_H (by positivity)
    linarith
  have hm_lt_half : (m : ℝ) < (H N : ℝ) * (ε / 2) := by
    have hK_le_H : (K : ℝ) ≤ (H N : ℝ) := by
      have : K ≤ H N := le_trans (le_max_left K 1) hHgeK
      exact_mod_cast this
    have hdiv_lt : (m : ℝ) / (ε / 2) < (H N : ℝ) := lt_of_lt_of_le hK hK_le_H
    have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε / 2)).mp hdiv_lt
    linarith
  have havg_lt : (∑ i ∈ Finset.range (H N), f N i) / (H N : ℝ) < ε := by
    rw [div_lt_iff₀ hHposR]
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hsum_nonneg hHposR.le)]
  exact havg_lt
