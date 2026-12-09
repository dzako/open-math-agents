import OMAStatements.S_arxiv_1911_03687

open Set Filter Topology
open OMA.S_arxiv_1911_03687

namespace OMA.LyapunovCounterexample

noncomputable def network : Network 1 2 where
  input := fun _ _ => 1
  output := fun i _ => if i = 0 then 2 else 0
  rate := fun _ => 1
  rate_pos := fun _ => zero_lt_one
  changes := by
    intro i hi
    have he := congrFun hi (0 : Fin 1)
    fin_cases i <;> norm_num at he

lemma field_zero (x : State 1) : field network x = 0 := by
  ext j
  fin_cases j
  norm_num [field, flux, change, network, Fin.sum_univ_two, Fin.prod_univ_one]

lemma stoich_all (x : State 1) : x ∈ stoich network := by
  have hc : change network 0 ∈ stoich network := Submodule.subset_span ⟨0, rfl⟩
  have hs := (stoich network).smul_mem (x 0) hc
  convert! hs using 1
  ext j
  fin_cases j
  norm_num [change, network]

lemma finite_solution_constant {T : ℝ} (hT : 0 ≤ T) {u : ℝ → State 1}
    (hu : IsFiniteSolution network T u) : ∀ t ∈ Icc 0 T, u t = u 0 := by
  rcases eq_or_lt_of_le hT with hT0 | hTpos
  · subst T
    intro t ht
    have : t = 0 := by simpa using ht
    simp [this]
  have hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt u 0 (Icc 0 T) t := by
    intro t ht
    simpa only [field_zero] using (hu t ht).2
  apply constant_of_derivWithin_zero
    (fun t ht => (hd t ht).differentiableWithinAt)
  intro t ht
  exact (hd t ⟨ht.1, ht.2.le⟩).derivWithin
    (uniqueDiffOn_Icc hTpos t ⟨ht.1, ht.2.le⟩)

lemma stable (a : State 1) : IsStable network a := by
  intro ε hε
  refine ⟨ε, hε, fun T hT u hu _ hinit t ht => ?_⟩
  simpa only [finite_solution_constant hT hu t ht] using hinit

lemma not_attracting : ¬ IsLocallyAttracting network (fun _ => 1) := by
  intro hattr
  obtain ⟨δ, hδ, ha⟩ := hattr
  let x : State 1 := fun _ => 1 + δ / 2
  have hx : x ∈ positiveClass network (fun _ => 1) := by
    constructor
    · intro j
      dsimp [x]
      linarith
    · exact stoich_all _
  have hnorm : ‖x - (fun _ => 1)‖ < δ := by
    have heq : x - (fun _ => 1) = (fun _ : Fin 1 => δ / 2) := by
      ext j
      dsimp [x]
      ring
    rw [heq, pi_norm_const, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < δ / 2)]
    linarith
  have hconst : IsForwardSolution network x (fun _ => x) := by
    refine ⟨rfl, fun t _ => ⟨hx.1, ?_⟩⟩
    simpa only [field_zero] using (hasDerivWithinAt_const t (Ici 0) x)
  have htend := (ha x hx hnorm).2 (fun _ => x) hconst
  have he : x = (fun _ => (1 : ℝ)) := tendsto_nhds_unique tendsto_const_nhds htend
  have he0 := congrFun he 0
  dsimp [x] at he0
  linarith

end OMA.LyapunovCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1911_03687.main) := by
  intro h
  have hpos : (fun _ : Fin 1 => (1 : ℝ)) ∈ positive 1 := fun _ => zero_lt_one
  obtain ⟨f, B, _, _, _, hattr⟩ := h 1 2 (by norm_num) (by norm_num)
    OMA.LyapunovCounterexample.network (fun _ => 1) hpos
    (OMA.LyapunovCounterexample.field_zero _) (OMA.LyapunovCounterexample.stable _)
  exact OMA.LyapunovCounterexample.not_attracting hattr
