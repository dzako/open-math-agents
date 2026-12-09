import OMAStatements.S_arxiv_2309_14648

open scoped Matrix

private lemma exists_norm_eq_abs {n : ℕ} (v : Fin (n + 1) → ℝ) :
    ∃ i : Fin (n + 1), |v i| = ‖v‖ := by
  have hne : (Finset.univ : Finset (Fin (n + 1))).Nonempty := Finset.univ_nonempty
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne (fun j => ‖v j‖₊)
  refine ⟨i, ?_⟩
  rw [Pi.norm_def, ← Finset.sup'_eq_sup hne, hi, coe_nnnorm, Real.norm_eq_abs]

private noncomputable def argmaxAbs {n : ℕ} (v : Fin (n + 1) → ℝ) : Fin (n + 1) := by
  classical
  exact (Finset.univ.filter (fun i => |v i| = ‖v‖)).min' (by
    obtain ⟨i, hi⟩ := exists_norm_eq_abs v
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)

private lemma abs_argmaxAbs {n : ℕ} (v : Fin (n + 1) → ℝ) :
    |v (argmaxAbs v)| = ‖v‖ := by
  classical
  have hmem : argmaxAbs v ∈ Finset.univ.filter (fun i => |v i| = ‖v‖) := by
    apply Finset.min'_mem
  exact (Finset.mem_filter.mp hmem).2

private lemma argmaxAbs_eq_iff {n : ℕ} (v : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    argmaxAbs v = k ↔ |v k| = ‖v‖ ∧ ∀ i : Fin (n + 1), i < k → |v i| ≠ ‖v‖ := by
  classical
  let S := Finset.univ.filter (fun i => |v i| = ‖v‖)
  have hne : S.Nonempty := by
    obtain ⟨i, hi⟩ := exists_norm_eq_abs v
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  constructor
  · intro h
    have hk : k ∈ S := h ▸ Finset.min'_mem S hne
    refine ⟨(Finset.mem_filter.mp hk).2, ?_⟩
    intro i hik hvi
    have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩
    have hle : argmaxAbs v ≤ i := Finset.min'_le S i hi
    rw [h] at hle
    exact absurd hle (not_le.mpr hik)
  · rintro ⟨hk, hlt⟩
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    apply le_antisymm
    · exact Finset.min'_le S k hkS
    · apply Finset.le_min' S hne
      intro i hi
      by_contra hnot
      have hik : i < k := not_le.mp hnot
      exact hlt i hik (Finset.mem_filter.mp hi).2

private lemma measurable_argmaxAbs {n : ℕ} :
    Measurable (argmaxAbs (n := n)) := by
  apply measurable_to_countable'
  intro k
  have hset : argmaxAbs (n := n) ⁻¹' {k} =
      {v : Fin (n + 1) → ℝ | |v k| = ‖v‖} ∩
        ⋂ i : Fin (n + 1), ⋂ (_ : i < k), {v : Fin (n + 1) → ℝ | |v i| ≠ ‖v‖} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_setOf_eq,
      Set.mem_iInter, argmaxAbs_eq_iff]
  rw [hset]
  refine MeasurableSet.inter ?_ ?_
  · exact measurableSet_eq_fun (continuous_abs.comp (continuous_apply k)).measurable
      continuous_norm.measurable
  · refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
    exact (measurableSet_eq_fun (continuous_abs.comp (continuous_apply i)).measurable
      continuous_norm.measurable).compl

private lemma measurable_eval_argmaxAbs {n : ℕ} :
    Measurable (fun v : Fin (n + 1) → ℝ => v (argmaxAbs v)) := by
  intro s hs
  have hset : (fun v : Fin (n + 1) → ℝ => v (argmaxAbs v)) ⁻¹' s =
      ⋃ k : Fin (n + 1), (argmaxAbs ⁻¹' {k}) ∩ ((fun v : Fin (n + 1) → ℝ => v k) ⁻¹' s) := by
    ext v
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · intro hv
      exact ⟨argmaxAbs v, rfl, hv⟩
    · rintro ⟨k, hk, hv⟩
      rwa [hk]
  rw [hset]
  refine MeasurableSet.iUnion fun k => ?_
  exact MeasurableSet.inter (measurable_argmaxAbs (measurableSet_singleton k))
    ((continuous_apply k).measurable hs)

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_14648.main := by
  intro Ω nₓ n_z γ z
  let hz : @Measurable Ω (Fin n_z → ℝ) (MeasurableSpace.comap z inferInstance) inferInstance z :=
    fun s hs => ⟨s, hs, rfl⟩
  have hmul : Continuous (fun u : Fin n_z → ℝ => γ *ᵥ u) :=
    continuous_pi fun i => by
      change Continuous (fun u : Fin n_z → ℝ => ∑ k : Fin n_z, γ i k * u k)
      exact continuous_finset_sum _ fun k _ => continuous_const.mul (continuous_apply k)
  let b_fun : (Fin (nₓ + 1) → ℝ) → ℝ := fun v => if 0 ≤ v (argmaxAbs v) then 1 else -1
  have hb_meas : Measurable b_fun := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_le measurable_const measurable_eval_argmaxAbs
  refine ⟨fun ω => b_fun (γ *ᵥ z ω), fun ω => argmaxAbs (γ *ᵥ z ω), ?_, ?_, ?_⟩
  · exact hb_meas.comp (hmul.measurable.comp hz)
  · exact measurable_argmaxAbs.comp (hmul.measurable.comp hz)
  · intro ω
    let v := γ *ᵥ z ω
    change (b_fun v = -1 ∨ b_fun v = 1) ∧ ‖v‖ = b_fun v * v (argmaxAbs v)
    dsimp only [b_fun]
    split_ifs with h
    · refine ⟨Or.inr rfl, ?_⟩
      rw [one_mul, ← abs_argmaxAbs v, abs_of_nonneg h]
    · refine ⟨Or.inl rfl, ?_⟩
      rw [neg_one_mul, ← abs_argmaxAbs v, abs_of_neg (lt_of_not_ge h)]
