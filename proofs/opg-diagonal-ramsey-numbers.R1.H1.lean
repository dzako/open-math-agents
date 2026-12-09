import OMAReductions.R_opg_diagonal_ramsey_numbers_R1

/-! A Cauchy criterion for the roots of the diagonal Ramsey numbers.
Proof reconstructed from @Orion258's checked solution in desk note #948296. -/

open Filter Topology OMA.S_opg_diagonal_ramsey_numbers

private def ramseyProperty (k n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n),
    (⊤ : SimpleGraph (Fin k)).IsContained G ∨ (⊤ : SimpleGraph (Fin k)).IsContained Gᶜ

private theorem ramseyProperty_of_le {k l n : ℕ} (hkl : k ≤ l) (h : ramseyProperty l n) :
    ramseyProperty k n := by
  have inclusion : (⊤ : SimpleGraph (Fin k)).IsContained (⊤ : SimpleGraph (Fin l)) := by
    refine ⟨⟨⟨Fin.castLE hkl, ?_⟩, Fin.castLE_injective hkl⟩⟩
    intro x y hxy
    simp only [SimpleGraph.top_adj] at hxy ⊢
    exact (Fin.castLE_injective hkl).ne hxy
  intro G
  exact (h G).imp (inclusion.trans ·) (inclusion.trans ·)

private theorem ramseyProperty_size {k n : ℕ} (h : ramseyProperty k n) : k ≤ n := by
  rcases h (⊥ : SimpleGraph (Fin n)) with hf | hf
  all_goals
    obtain ⟨f⟩ := hf
    simpa using Fintype.card_le_of_injective f f.injective

theorem OMA.solution : OMA.R_opg_diagonal_ramsey_numbers_R1.H1 := by
  intro h
  by_cases hfinite : ∀ k : ℕ, ({n : ℕ | ramseyProperty k n} : Set ℕ).Nonempty
  · let logs (k : ℕ) := Real.log (diagonalRamsey k : ℝ) / (k : ℝ)
    have hc : CauchySeq logs := Metric.cauchySeq_iff.mpr (by
      intro ε hε
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
      have hb : 1 / ((m : ℝ) + 1) < ε := by
        apply (div_lt_iff₀ (by positivity)).mpr
        nlinarith [(div_lt_iff₀ hε).mp hm]
      obtain ⟨N, hN⟩ := h m
      refine ⟨N, fun i hi j hj => ?_⟩
      rw [Real.dist_eq]
      exact (hN i j hi hj).trans_lt hb)
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨Real.exp L, ((Real.continuous_exp.tendsto L).comp hL).congr' ?_⟩
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hR : ramseyProperty k (diagonalRamsey k) := Nat.sInf_mem (hfinite k)
    have hp : 0 < (diagonalRamsey k : ℝ) := by
      exact_mod_cast hk.trans (ramseyProperty_size hR)
    change Real.exp (logs k) = (diagonalRamsey k : ℝ) ^ (1 / (k : ℝ))
    rw [Real.rpow_def_of_pos hp]
    simp [logs, div_eq_mul_inv]
  · obtain ⟨l, hl⟩ := not_forall.mp hfinite
    refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop (max l 1)] with k hk
    have hempty : {n : ℕ | ramseyProperty k n} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro n hn
      exact hl ⟨n, ramseyProperty_of_le ((le_max_left l 1).trans hk) hn⟩
    have hzero : diagonalRamsey k = 0 := by
      change sInf {n : ℕ | ramseyProperty k n} = 0
      rw [hempty, Nat.sInf_empty]
    have hpos : 0 < (k : ℝ) := by exact_mod_cast (le_max_right l 1).trans hk
    rw [hzero, Nat.cast_zero, Real.zero_rpow (ne_of_gt (one_div_pos.mpr hpos))]
