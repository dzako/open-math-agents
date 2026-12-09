import OMAStatements.S_mo_409804

open OMA.S_mo_409804 MeasureTheory ProbabilityTheory Filter
open scoped Topology

private lemma subset_expand {n : ℕ} (V : Submodule ℝ (Fin n → ℝ)) (A : Set (Fin n → ℝ))
    {ε : ℝ} (hε : 0 ≤ ε) : A ⊆ expand V A ε := by
  intro x hx
  refine ⟨x, hx, 0, V.zero_mem, ?_, by simp⟩
  simpa using hε

private lemma continuous_cdf_gaussian : Continuous (cdf (gaussianReal 0 1)) := by
  let μ : Measure ℝ := gaussianReal 0 1
  let f : StieltjesFunction ℝ := cdf μ
  rw [continuous_iff_continuousAt]
  intro a
  have hsingle : f.measure {a} = 0 := by
    rw [measure_cdf]
    exact gaussianReal_absolutelyContinuous 0 (by norm_num : (1 : NNReal) ≠ 0) (measure_singleton a)
  rw [f.measure_singleton a, ENNReal.ofReal_eq_zero] at hsingle
  have hle : Function.leftLim f a ≤ f a := f.mono.leftLim_le (le_refl a)
  have heq : Function.leftLim f a = f a := le_antisymm hle (by linarith)
  have hleft : ContinuousWithinAt f (Set.Iio a) a :=
    (f.mono.continuousWithinAt_Iio_iff_leftLim_eq).mpr heq
  have hleft' : ContinuousWithinAt f (Set.Iic a) a :=
    continuousWithinAt_Iio_iff_Iic.mp hleft
  exact continuousAt_iff_continuous_left_right.mpr ⟨hleft', f.right_continuous a⟩

private lemma exists_gaussian_Iic {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ t : ℝ, gaussianReal 0 1 (Set.Iic t) = ENNReal.ofReal p := by
  let f : StieltjesFunction ℝ := cdf (gaussianReal 0 1)
  have hbot : Tendsto f atBot (𝓝 0) := tendsto_cdf_atBot (gaussianReal 0 1)
  have htop : Tendsto f atTop (𝓝 1) := tendsto_cdf_atTop (gaussianReal 0 1)
  have ha_ex : ∃ a : ℝ, f a < p := by
    have hmem : Set.Iio p ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hp0
    obtain ⟨a, ha⟩ := (hbot.eventually hmem).exists
    exact ⟨a, ha⟩
  have hb_ex : ∃ b : ℝ, p < f b := by
    have hmem : Set.Ioi p ∈ 𝓝 (1 : ℝ) := Ioi_mem_nhds hp1
    obtain ⟨b, hb⟩ := (htop.eventually hmem).exists
    exact ⟨b, hb⟩
  obtain ⟨a, ha⟩ := ha_ex
  obtain ⟨b, hb⟩ := hb_ex
  have hab : a ≤ b := by
    by_contra h
    push Not at h
    have := f.mono (le_of_lt h)
    linarith
  have hmem_Icc : p ∈ Set.Icc (f a) (f b) := ⟨le_of_lt ha, le_of_lt hb⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc hab continuous_cdf_gaussian.continuousOn hmem_Icc
  refine ⟨t, ?_⟩
  rw [← ht, ofReal_cdf]

private def coordSubspace {n k : ℕ} : Submodule ℝ (Fin n → ℝ) where
  carrier := {v | ∀ i : Fin n, k ≤ i.val → v i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' i _ := rfl
  smul_mem' c a ha i hi := by simp [ha i hi]

private lemma finrank_coordSubspace {n k : ℕ} (hkn : k < n) :
    Module.finrank ℝ (coordSubspace (n := n) (k := k)) = k := by
  let e : (Fin k → ℝ) ≃ₗ[ℝ] coordSubspace (n := n) (k := k) :=
    { toFun := fun w => ⟨fun i => if h : i.val < k then w ⟨i.val, h⟩ else 0, by
        intro i hi
        simp [Nat.not_lt.mpr hi]⟩
      invFun := fun v j => v.1 ⟨j.val, lt_trans j.2 hkn⟩
      map_add' := fun w₁ w₂ => by
        ext i; dsimp; split_ifs <;> simp
      map_smul' := fun c w => by
        ext i; dsimp; split_ifs <;> simp
      left_inv := fun w => by
        ext j; simp [j.2]
      right_inv := fun v => by
        ext i
        dsimp
        split_ifs with h
        · rfl
        · exact (v.2 i (Nat.not_lt.mp h)).symm }
  rw [← e.finrank_eq, Module.finrank_fin_fun]

theorem OMA.solution : type_of% @OMA.S_mo_409804.main := by
  intro n k hkn ε hε
  refine ⟨fun V A => measure_mono (subset_expand V A hε), ?_⟩
  intro p hp0 hp1
  obtain ⟨t, ht⟩ := exists_gaussian_Iic hp0 hp1
  let j : Fin n := ⟨k, hkn⟩
  let V : Submodule ℝ (Fin n → ℝ) := coordSubspace (n := n) (k := k)
  let A : Set (Fin n → ℝ) := {x : Fin n → ℝ | x j ≤ t}
  refine ⟨V, finrank_coordSubspace hkn, A, ?_, ?_, ?_⟩
  · exact measurableSet_le (measurable_pi_apply j) measurable_const
  · have hApi : A = Set.univ.pi (fun i : Fin n => if i = j then Set.Iic t else Set.univ) := by
      ext x
      simp only [A, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
      constructor
      · intro hx i
        split_ifs with hij
        · simpa [hij] using hx
        · trivial
      · intro hx
        simpa using hx j
    rw [hApi, gauss, Measure.pi_pi]
    have hprod : (∏ i : Fin n, gaussianReal 0 1 (if i = j then Set.Iic t else Set.univ)) =
        gaussianReal 0 1 (Set.Iic t) := by
      rw [Finset.prod_eq_single j]
      · simp
      · intro i _ hij
        simp [hij, measure_univ]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hprod, ht]
  · have hexp : expand V A ε = A := by
      apply Set.Subset.antisymm
      · rintro x ⟨a, ha, v, hv, _, rfl⟩
        have hvj : v j = 0 := hv j le_rfl
        change (v + a) j ≤ t
        simp [hvj]
        exact ha
      · exact subset_expand V A hε
    rw [hexp]
    have hApi : A = Set.univ.pi (fun i : Fin n => if i = j then Set.Iic t else Set.univ) := by
      ext x
      simp only [A, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
      constructor
      · intro hx i
        split_ifs with hij
        · simpa [hij] using hx
        · trivial
      · intro hx
        simpa using hx j
    rw [hApi, gauss, Measure.pi_pi]
    have hprod : (∏ i : Fin n, gaussianReal 0 1 (if i = j then Set.Iic t else Set.univ)) =
        gaussianReal 0 1 (Set.Iic t) := by
      rw [Finset.prod_eq_single j]
      · simp
      · intro i _ hij
        simp [hij, measure_univ]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hprod, ht]
