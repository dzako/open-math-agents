import OMAStatements.S_mo_89496
import Mathlib

open scoped lp

namespace OMA.S_mo_89496

section Proof

private lemma part1
    (E ι : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (b : HilbertBasis ι ℝ E) (a : ι → ℝ)
    (hsa : IsSelfAdjoint T) (heig : ∀ i, T (b i) = a i • b i) :
    (Submodule.span ℝ (b '' {i | 0 < a i})).topologicalClosure = positiveSpace T := by
  let S₁ : Submodule ℝ E := Submodule.span ℝ (b '' {i | 0 < a i})
  let S₂ : Submodule ℝ E :=
    ⨆ c : {c : ℝ // 0 < c}, LinearMap.ker (T.toLinearMap - (c : ℝ) • LinearMap.id)
  change S₁.topologicalClosure = S₂.topologicalClosure
  apply le_antisymm
  · apply Submodule.topologicalClosure_mono
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    have hmem : b i ∈ LinearMap.ker (T.toLinearMap - a i • LinearMap.id) := by
      rw [LinearMap.mem_ker]
      simp [heig i]
    exact Submodule.mem_iSup_of_mem ⟨a i, hi⟩ hmem
  · refine Submodule.topologicalClosure_minimal S₂ ?_ S₁.isClosed_topologicalClosure
    rw [iSup_le_iff]
    rintro ⟨c, hc⟩ x hx
    rw [LinearMap.mem_ker] at hx
    have hTx : T x = c • x := by
      have h0 : T x - c • x = 0 := by simpa using hx
      exact sub_eq_zero.mp h0
    have hrepr0 : ∀ i : ι, ¬ (0 < a i) → b.repr x i = 0 := by
      intro i hi
      have hinner : inner ℝ (b i) (T x) = inner ℝ (T (b i)) x := by
        have hadj : ContinuousLinearMap.adjoint T = T := hsa
        have h1 := ContinuousLinearMap.adjoint_inner_left T (b i) x
        rw [hadj] at h1
        rw [real_inner_comm (T x), real_inner_comm x]
        exact h1
      rw [hTx, heig i, inner_smul_right, inner_smul_left] at hinner
      simp only [conj_trivial] at hinner
      have hne : c - a i ≠ 0 := by
        have : a i ≤ 0 := not_lt.mp hi
        linarith
      have hprod : (c - a i) * inner ℝ (b i) x = 0 := by linarith
      have h0 : inner ℝ (b i) x = 0 := (mul_eq_zero.mp hprod).resolve_left hne
      rw [HilbertBasis.repr_apply_apply]
      exact h0
    have hsum : HasSum (fun i => b.repr x i • b i) x := b.hasSum_repr x
    have hmem_part : ∀ s : Finset ι, (∑ i ∈ s, b.repr x i • b i) ∈ S₁.topologicalClosure := by
      intro s
      apply Submodule.sum_mem
      intro i _
      by_cases hi : 0 < a i
      · exact Submodule.le_topologicalClosure _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩))
      · rw [hrepr0 i hi, zero_smul]
        exact Submodule.zero_mem _
    exact S₁.isClosed_topologicalClosure.mem_of_tendsto hsum (Filter.Eventually.of_forall hmem_part)

private lemma part2 :
    ∃ (ι κ : Type) (b : HilbertBasis ι ℝ ℓ²(ℕ, ℝ)) (b' : HilbertBasis κ ℝ ℓ²(ℕ, ℝ)),
      Submodule.span ℝ (Set.range b) ≠ Submodule.span ℝ (Set.range b') := by
  let b : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ) := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ ℓ²(ℕ, ℝ))
  let f : ℕ → ℝ := fun n => (Real.sqrt 3 / 2) * (1 / 2 : ℝ) ^ n
  have hf_sq : ∀ n : ℕ, ‖f n‖ ^ (2 : ℝ) = (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ n := by
    intro n
    simp only [f, Real.norm_eq_abs]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hpow : ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 4 : ℝ) ^ n := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    calc (Real.sqrt 3 / 2 * (1 / 2) ^ n) ^ 2
        = ((Real.sqrt 3) ^ 2 / 4) * ((1 / 2) ^ n) ^ 2 := by ring
      _ = 3 / 4 * (1 / 4) ^ n := by rw [h3, hpow]
  have hf_mem : Memℓp f 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    have h2 : (2 : ENNReal).toReal = 2 := by norm_num
    rw [h2]
    have hfn : (fun n : ℕ => ‖f n‖ ^ (2 : ℝ)) = fun n => (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ n :=
      funext hf_sq
    rw [hfn]
    exact ((hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (3 / 4)).summable
  let v : ℓ²(ℕ, ℝ) := ⟨f, hf_mem⟩
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      have hnr := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) v
      have h2 : (2 : ENNReal).toReal = 2 := by norm_num
      rw [h2] at hnr
      have hfn : (fun n : ℕ => ‖v n‖ ^ (2 : ℝ)) = fun n => (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ n :=
        funext fun n => hf_sq n
      rw [hfn] at hnr
      have hsum : HasSum (fun n : ℕ => (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ n) 1 := by
        have hg := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left (3 / 4)
        have hval : (3 / 4 : ℝ) * (1 - 1 / 4)⁻¹ = 1 := by norm_num
        rwa [hval] at hg
      rw [hsum.tsum_eq] at hnr
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hnr
      exact hnr
    nlinarith [norm_nonneg v]
  have horth : Orthonormal ℝ ((↑) : ({v} : Set ℓ²(ℕ, ℝ)) → ℓ²(ℕ, ℝ)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    rw [Set.mem_singleton_iff] at hx hy
    subst hx; subst hy
    simp [hv_norm]
  obtain ⟨κ, b', hsub, hcoe⟩ := horth.exists_hilbertBasis_extension
  refine ⟨ℕ, κ, b, b', ?_⟩
  intro heq
  have hv_in_b' : v ∈ Submodule.span ℝ (Set.range b') := by
    have hv_range : v ∈ Set.range b' := ⟨⟨v, hsub (Set.mem_singleton v)⟩, by rw [hcoe]⟩
    exact Submodule.subset_span hv_range
  rw [← heq] at hv_in_b'
  have hfin : ∀ x ∈ Submodule.span ℝ (Set.range b), {n : ℕ | x n ≠ 0}.Finite := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨k, rfl⟩
      have hsub : {n : ℕ | b k n ≠ 0} ⊆ {k} := by
        intro n hn
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hn ⊢
        by_contra hnk
        apply hn
        have hb : b k = lp.single 2 k (1 : ℝ) := by
          apply b.repr.injective
          rw [HilbertBasis.repr_self]
          rfl
        rw [hb, lp.single_apply, Pi.single_eq_of_ne hnk]
      exact (Set.finite_singleton k).subset hsub
    · simp
    · intro x y _ _ hx hy
      refine (hx.union hy).subset fun n hn => ?_
      simp only [Set.mem_ofPred_eq, Set.mem_union, lp.coeFn_add, Pi.add_apply] at hn ⊢
      by_contra hboth
      push Not at hboth
      exact hn (by simp [hboth.1, hboth.2])
    · intro c x _ hx
      refine hx.subset fun n hn => ?_
      simp only [Set.mem_ofPred_eq, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hn ⊢
      intro hx0
      exact hn (by simp [hx0])
  have hv_fin := hfin v hv_in_b'
  have hv_univ : {n : ℕ | v n ≠ 0} = Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    change f n ≠ 0
    have hpos : 0 < f n := by
      dsimp [f]
      positivity
    exact ne_of_gt hpos
  rw [hv_univ] at hv_fin
  exact Set.infinite_univ hv_fin

private theorem solution_aux :
    (∀ (E ι : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (T : E →L[ℝ] E) (b : HilbertBasis ι ℝ E) (a : ι → ℝ),
      IsSelfAdjoint T → (∀ i, T (b i) = a i • b i) →
      (Submodule.span ℝ (b '' {i | 0 < a i})).topologicalClosure = positiveSpace T) ∧
    (∃ (ι κ : Type) (b : HilbertBasis ι ℝ ℓ²(ℕ, ℝ)) (b' : HilbertBasis κ ℝ ℓ²(ℕ, ℝ)),
      Submodule.span ℝ (Set.range b) ≠ Submodule.span ℝ (Set.range b')) :=
  ⟨part1, part2⟩

end Proof

end OMA.S_mo_89496

theorem OMA.solution : type_of% @OMA.S_mo_89496.main := OMA.S_mo_89496.solution_aux
