import OMAStatements.S_mo_105395
import Mathlib

open Filter Topology OMA.S_mo_105395
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_105395.main := by
  refine ⟨?_, ?_⟩
  · intro I H _ _ _ _ v n c hf hc
    obtain ⟨htop, hunit, hfac, -⟩ := hf
    set f : ℕ ↪ I := Infinite.natEmbedding I with hfdef
    set m : ℕ → H := fun N => ((N:ℝ)+1)⁻¹ • ∑ k ∈ Finset.range (N+1), n (f k) with hm
    have pair : ∀ k l, inner ℝ (n (f k)) (n (f l)) = c + (if k = l then 1 - c else 0) := by
      intro k l
      by_cases h : k = l
      · subst h
        rw [if_pos rfl, real_inner_self_eq_norm_sq, hunit]
        ring
      · rw [if_neg h, add_zero]
        exact hc _ _ (fun e => h (f.injective e))
    have c1 : c ≤ 1 := by
      have h := real_inner_le_norm (n (f 0)) (n (f 1))
      rw [pair, if_neg (by norm_num), add_zero, hunit, hunit, mul_one] at h
      exact h
    have ip : ∀ N M, N ≤ M → inner ℝ (m N) (m M) = c + (1-c) * ((M:ℝ)+1)⁻¹ := by
      intro N M h
      have s : ∑ k ∈ Finset.range (N+1), ∑ l ∈ Finset.range (M+1), inner ℝ (n (f k)) (n (f l))
          = ((N:ℝ)+1) * (((M:ℝ)+1) * c + (1-c)) := by
        have : ∀ k ∈ Finset.range (N+1),
            ∑ l ∈ Finset.range (M+1), inner ℝ (n (f k)) (n (f l)) = ((M:ℝ)+1) * c + (1-c) := by
          intro k hk
          have hk' : k ∈ Finset.range (M+1) := by
            rw [Finset.mem_range] at hk ⊢; omega
          simp only [pair]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hk', Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
        rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
      simp only [hm]
      rw [real_inner_smul_left, real_inner_smul_right, sum_inner]
      simp only [inner_sum]
      rw [s]
      have h1 : (N:ℝ)+1 ≠ 0 := by positivity
      have h2 : (M:ℝ)+1 ≠ 0 := by positivity
      field_simp
    have nsq : ∀ N, ‖m N‖^2 = c + (1-c) * ((N:ℝ)+1)⁻¹ := by
      intro N
      rw [← real_inner_self_eq_norm_sq, ip N N le_rfl]
    have lim0 : Tendsto (fun N : ℕ => (1-c) * ((N:ℝ)+1)⁻¹) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1-c)
      simpa [one_div] using this
    have cau : CauchySeq m := by
      refine cauchySeq_of_le_tendsto_0' (fun N : ℕ => Real.sqrt ((1-c) * ((N:ℝ)+1)⁻¹)) ?_ ?_
      · intro N M h
        rw [dist_eq_norm]
        apply Real.le_sqrt_of_sq_le
        rw [norm_sub_sq_real, nsq, nsq, ip N M h]
        have : 0 ≤ (1-c) * ((M:ℝ)+1)⁻¹ := mul_nonneg (by linarith) (by positivity)
        linarith
      · simpa using lim0.sqrt
    obtain ⟨e, he⟩ := cauchySeq_tendsto_of_complete cau
    have ec : ‖e‖^2 = c := by
      have h1 : Tendsto (fun N => ‖m N‖^2) atTop (𝓝 (‖e‖^2)) := (he.norm).pow 2
      have h2 : Tendsto (fun N => ‖m N‖^2) atTop (𝓝 c) := by
        simp only [nsq]
        simpa using lim0.const_add c
      exact tendsto_nhds_unique h1 h2
    have orth : ∀ i j : I, inner ℝ e (v i - v j) = 0 := by
      intro i j
      classical
      set x := v i - v j with hx
      have zero : ∀ k, k ≠ i → k ≠ j → inner ℝ (n k) x = 0 := by
        intro k hi hj
        apply (hfac k x).mp
        apply Submodule.le_topologicalClosure
        apply Submodule.subset_span
        exact ⟨i, Ne.symm hi, j, Ne.symm hj, rfl⟩
      have bd : ∀ N, ‖inner ℝ (m N) x‖ ≤ (2 * ‖x‖) * ((N:ℝ)+1)⁻¹ := by
        intro N
        have hs : ‖∑ k ∈ Finset.range (N+1), inner ℝ (n (f k)) x‖ ≤ 2 * ‖x‖ := by
          have each : ∀ k, ‖inner ℝ (n (f k)) x‖
              ≤ (if f k = i then ‖x‖ else 0) + (if f k = j then ‖x‖ else 0) := by
            intro k
            have le : ‖inner ℝ (n (f k)) x‖ ≤ ‖x‖ := by
              have := norm_inner_le_norm (𝕜 := ℝ) (n (f k)) x
              rwa [hunit, one_mul] at this
            have nn := norm_nonneg x
            by_cases h1 : f k = i
            · rw [if_pos h1]
              split_ifs <;> linarith
            by_cases h2 : f k = j
            · rw [if_neg h1, if_pos h2]; linarith
            rw [zero _ h1 h2, norm_zero, if_neg h1, if_neg h2, add_zero]
          have once : ∀ a : I, ∑ k ∈ Finset.range (N+1), (if f k = a then ‖x‖ else 0) ≤ ‖x‖ := by
            intro a
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have : ((Finset.range (N+1)).filter (fun k => f k = a)).card ≤ 1 := by
              rw [Finset.card_le_one]
              intro p hp q hq
              rw [Finset.mem_filter] at hp hq
              exact f.injective (hp.2.trans hq.2.symm)
            have : (((Finset.range (N+1)).filter (fun k => f k = a)).card : ℝ) ≤ 1 := by
              exact_mod_cast this
            nlinarith [norm_nonneg x]
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun k _ => each k)).trans ?_)
          rw [Finset.sum_add_distrib]
          have a := once i
          have b := once j
          linarith
        simp only [hm]
        rw [real_inner_smul_left, sum_inner, norm_mul, norm_inv,
          Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (N:ℝ)+1), mul_comm]
        exact mul_le_mul_of_nonneg_right hs (by positivity)
      have l1 : Tendsto (fun N => inner ℝ (m N) x) atTop (𝓝 (inner ℝ e x)) :=
        he.inner tendsto_const_nhds
      have l2 : Tendsto (fun N => inner ℝ (m N) x) atTop (𝓝 0) := by
        refine squeeze_zero_norm bd ?_
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * ‖x‖)
        simpa [one_div] using this
      exact tendsto_nhds_unique l1 l2
    have e0 : e = 0 := by
      have le : directions v Set.univ ≤ (innerSL ℝ e).ker := by
        refine Submodule.topologicalClosure_minimal _ ?_ (innerSL ℝ e).isClosed_ker
        rw [Submodule.span_le]
        rintro y ⟨i, -, j, -, rfl⟩
        exact orth i j
      rw [htop] at le
      have : inner ℝ e e = 0 := le (Submodule.mem_top (x := e))
      exact inner_self_eq_zero.mp this
    rw [← ec, e0, norm_zero]
    ring
  · set b : ℕ → Model := fun i => lp.single 2 i (1:ℝ) with hb
    have bin : ∀ (i : ℕ) (y : Model), inner ℝ (b i) y = y i := by
      intro i y
      simp only [hb]
      rw [lp.inner_single_left]
      simp
    have bb : ∀ i j, inner ℝ (b i) (b j) = if i = j then (1:ℝ) else 0 := by
      intro i j
      rw [bin]
      simp only [hb]
      by_cases h : i = j
      · subst h; simp
      · rw [if_neg h, lp.single_apply_ne]
        exact h
    have bn : ∀ i, ‖b i‖ = 1 := by
      intro i
      simp only [hb]
      rw [lp.norm_single (by norm_num)]
      simp
    have van : ∀ (y : Model) (a : ℝ) (i : ℕ), (∀ j, j ≠ i → y j = a) → a = 0 := by
      intro y a i h
      have s := (lp.memℓp y).summable (by norm_num : 0 < (2:ℝ≥0∞).toReal)
      have t := s.tendsto_atTop_zero
      have t2 : Tendsto (fun j => ‖y j‖ ^ (2:ℝ≥0∞).toReal) atTop (𝓝 (‖a‖ ^ (2:ℝ≥0∞).toReal)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop i] with j hj
        rw [h j (by omega)]
      have u := tendsto_nhds_unique t2 t
      simpa using u
    refine ⟨fun k i => ((k:ℝ)+1) • b i, fun _ i => b i, ?_, ?_⟩
    · intro k
      have kp : (0:ℝ) < (k:ℝ)+1 := by positivity
      have eqc : ∀ (s : Set ℕ) (y : Model), y ∈ (directions (fun i => ((k:ℝ)+1) • b i) s)ᗮ →
          ∀ j ∈ s, ∀ l ∈ s, y j = y l := by
        intro s y hy j hj l hl
        have mem : ((k:ℝ)+1) • b j - ((k:ℝ)+1) • b l
            ∈ directions (fun i => ((k:ℝ)+1) • b i) s := by
          apply Submodule.le_topologicalClosure
          apply Submodule.subset_span
          exact ⟨j, hj, l, hl, rfl⟩
        have h := Submodule.inner_right_of_mem_orthogonal mem hy
        rw [← smul_sub, real_inner_smul_left, inner_sub_left, bin, bin] at h
        rcases mul_eq_zero.mp h with h | h
        · linarith
        · linarith
      have closed : ∀ s : Set ℕ, IsClosed
          (directions (fun i => ((k:ℝ)+1) • b i) s : Set Model) :=
        fun s => Submodule.isClosed_topologicalClosure _
      refine ⟨⟨?_, bn, ?_, ?_⟩, ?_⟩
      · have : (directions (fun i => ((k:ℝ)+1) • b i) Set.univ)ᗮ = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro y hy
          have c := eqc _ y hy
          have y0 : y 0 = 0 := van y (y 0) 0 (fun j _ => c j trivial 0 trivial)
          apply lp.ext
          funext j
          rw [c j trivial 0 trivial, y0]
          rfl
        have cs : CompleteSpace (directions (fun i => ((k:ℝ)+1) • b i) Set.univ) :=
          (closed _).completeSpace_coe
        exact Submodule.orthogonal_eq_bot_iff.mp this
      · intro i x
        constructor
        · intro hx
          have le : directions (fun i => ((k:ℝ)+1) • b i) ({i}ᶜ : Set ℕ)
              ≤ (innerSL ℝ (b i)).ker := by
            refine Submodule.topologicalClosure_minimal _ ?_ (innerSL ℝ (b i)).isClosed_ker
            rw [Submodule.span_le]
            rintro y ⟨j, hj, l, hl, rfl⟩
            have hj' : i ≠ j := fun e => hj e.symm
            have hl' : i ≠ l := fun e => hl e.symm
            show inner ℝ (b i) (((k:ℝ)+1) • b j - ((k:ℝ)+1) • b l) = 0
            rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, bb, bb,
              if_neg hj', if_neg hl']
            ring
          exact le hx
        · intro hx
          have cs : CompleteSpace (directions (fun i => ((k:ℝ)+1) • b i) ({i}ᶜ : Set ℕ)) :=
            (closed _).completeSpace_coe
          rw [← Submodule.orthogonal_orthogonal
            (directions (fun i => ((k:ℝ)+1) • b i) ({i}ᶜ : Set ℕ)), Submodule.mem_orthogonal]
          intro y hy
          have c := eqc _ y hy
          have z : ∀ j, j ≠ i → y j = 0 := by
            intro j hj
            have a : y j = 0 := van y (y j) i (fun l hl => c l hl j hj)
            exact a
          have ys : y = y i • b i := by
            apply lp.ext
            funext j
            rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
            by_cases h : j = i
            · subst h
              simp [hb]
            · rw [z j h]
              simp only [hb]
              rw [lp.single_apply_ne, mul_zero]
              exact h
          rw [ys, real_inner_smul_left, hx, mul_zero]
      · intro i j h
        show 0 < inner ℝ (b i) (((k:ℝ)+1) • b i - ((k:ℝ)+1) • b j)
        rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, bb, bb,
          if_pos rfl, if_neg h]
        linarith
      · intro i j h
        show inner ℝ (b i) (b j) = 0
        rw [bb, if_neg h]
    · rintro k l hkl ⟨e, h⟩
      have d : ∀ (k : ℕ) (i j : ℕ), i ≠ j →
          dist (((k:ℝ)+1) • b i) (((k:ℝ)+1) • b j) = ((k:ℝ)+1) * Real.sqrt 2 := by
        intro k i j hij
        rw [dist_eq_norm, ← smul_sub, norm_smul,
          Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (k:ℝ)+1)]
        congr 1
        have : ‖b i - b j‖^2 = 2 := by
          rw [norm_sub_sq_real, bn, bn, bb, if_neg hij]
          norm_num
        rw [← this, Real.sqrt_sq (norm_nonneg _)]
      have h01 := h 0 1
      rw [d k 0 1 (by norm_num), d l (e 0) (e 1) (fun x => by simpa using e.injective x)] at h01
      have s2 : Real.sqrt 2 ≠ 0 := by positivity
      have := mul_right_cancel₀ s2 h01
      exact hkl (by exact_mod_cast (add_right_cancel this))
