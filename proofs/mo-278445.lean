import OMAStatements.S_mo_278445
import Mathlib

open Polynomial Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_278445.main := by
  refine ⟨?_, ?_⟩
  · intro K _ _ emb f hf ε hε
    set n := f.natDegree with hn
    let fC := f.map emb
    have hcoeff : ∀ (a : ℚ) (i : ℕ),
        emb ((f.comp (X + C (a : K))).coeff i) = (hasseDeriv i fC).eval (a : ℂ) := by
      intro a i
      rw [← Polynomial.coeff_map, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X,
        Polynomial.map_C, map_ratCast, ← taylor_apply, taylor_coeff]
    have hcoeff0 : ∀ i : ℕ, emb (f.coeff i) = (hasseDeriv i fC).eval 0 := by
      intro i
      rw [← taylor_coeff, taylor_zero, Polynomial.coeff_map]
    have hev : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ i ∈ Finset.range (n + 1),
        ‖(hasseDeriv i fC).eval z - (hasseDeriv i fC).eval 0‖ < ε := by
      rw [Filter.eventually_all_finset]
      intro i _
      have hcont : Continuous fun z => (hasseDeriv i fC).eval z := Polynomial.continuous _
      filter_upwards [Metric.tendsto_nhds.mp (hcont.tendsto 0) ε hε] with z hz
      rwa [dist_eq_norm] at hz
    have htend : Tendsto (fun m : ℕ => (((1 : ℚ) / ((m : ℚ) + 1) : ℚ) : ℂ)) atTop (𝓝 0) := by
      have h := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      rw [Complex.ofReal_zero] at h
      refine h.congr (fun m => ?_)
      simp
    obtain ⟨m, hm⟩ := (htend.eventually hev).exists
    set a : ℚ := 1 / ((m : ℚ) + 1) with ha
    have ha0 : a ≠ 0 := by rw [ha]; positivity
    refine ⟨a, ha0, ?_⟩
    intro g
    have hq1 : (X + C (a : K)).natDegree = 1 := natDegree_X_add_C _
    have hgdeg : g.natDegree = n := by
      show (f.comp (X + C (a : K))).natDegree = n
      rw [natDegree_comp, hq1, mul_one]
    have hf0 : f ≠ 0 := by
      intro h; rw [h, natDegree_zero] at hn; omega
    have hg0 : g ≠ 0 := by
      intro h; rw [h, natDegree_zero] at hgdeg; omega
    have haK : (a : K) ≠ 0 := by exact_mod_cast ha0
    refine ⟨?_, hgdeg, ?_, ?_, ?_⟩
    · intro hgf
      have hiter : ∀ k : ℕ, f.eval ((k : K) * (a : K)) = f.eval 0 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have := congrArg (fun p => p.eval ((k : K) * (a : K))) hgf
          simp only [g, eval_comp, eval_add, eval_X, eval_C] at this
          rw [Nat.cast_succ, add_mul, one_mul, this, ih]
      have hinf : Set.Infinite {x : K | f.eval x = (C (f.eval 0)).eval x} := by
        apply Set.Infinite.mono (s := Set.range fun k : ℕ => (k : K) * (a : K))
        · rintro _ ⟨k, rfl⟩
          simp [hiter k]
        · apply Set.infinite_range_of_injective
          intro k l hkl
          exact_mod_cast mul_right_cancel₀ haK hkl
      have := eq_of_infinite_eval_eq f (C (f.eval 0)) hinf
      rw [this, natDegree_C] at hn
      omega
    · show (f.comp (X + C (a : K))).leadingCoeff = f.leadingCoeff
      rw [leadingCoeff_comp (by rw [hq1]; norm_num), leadingCoeff_X_add_C, one_pow, mul_one]
    · intro i
      by_cases hi : i ≤ n
      · show ‖emb ((f.comp (X + C (a : K))).coeff i) - emb (f.coeff i)‖ < ε
        rw [hcoeff, hcoeff0]
        exact hm i (Finset.mem_range.mpr (by omega))
      · have h1 : g.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        have h2 : f.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        rw [h1, h2, sub_self, norm_zero]
        exact hε
    · have hsplit : IsSplittingField K f.SplittingField g := by
        constructor
        · show Splits ((f.comp (X + C (a : K))).map (algebraMap K f.SplittingField))
          rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
          exact (SplittingField.splits f).comp_X_add_C _
        · apply eq_top_iff.mpr
          rw [← SplittingField.adjoin_rootSet f]
          apply Algebra.adjoin_le
          intro r hr
          have hr' : r - algebraMap K f.SplittingField (a : K) ∈ g.rootSet f.SplittingField := by
            rw [mem_rootSet] at hr ⊢
            refine ⟨hg0, ?_⟩
            simp only [g, aeval_comp, map_add, aeval_X, aeval_C, sub_add_cancel]
            exact hr.2
          have : r = (r - algebraMap K f.SplittingField (a : K)) + algebraMap K f.SplittingField (a : K) := by ring
          rw [this]
          exact Subalgebra.add_mem _ (Algebra.subset_adjoin hr')
            (Subalgebra.algebraMap_mem _ _)
      let e : f.SplittingField ≃ₐ[K] g.SplittingField := IsSplittingField.algEquiv f.SplittingField g
      refine ⟨e, fun r => ?_⟩
      rw [mem_rootSet, mem_rootSet]
      simp only [g, aeval_comp, map_add, aeval_X, aeval_C, sub_add_cancel]
      have hae : aeval (e r) f = e (aeval r f) := aeval_algHom_apply e r f
      constructor
      · rintro ⟨-, h⟩
        refine ⟨hg0, ?_⟩
        rw [hae, h, map_zero]
      · rintro ⟨-, h⟩
        refine ⟨hf0, ?_⟩
        rw [hae] at h
        exact (map_eq_zero_iff e e.injective).mp h
  · intro f g hfg
    obtain ⟨i, hi⟩ : ∃ i, f.coeff i ≠ g.coeff i := by
      by_contra h
      push_neg at h
      exact hfg (Polynomial.ext h)
    refine ⟨i, ?_⟩
    have : f.coeff i - g.coeff i ≠ 0 := sub_ne_zero.mpr hi
    rcases lt_or_gt_of_ne this with h | h
    · rw [abs_of_neg h]; omega
    · rw [abs_of_pos h]; omega
