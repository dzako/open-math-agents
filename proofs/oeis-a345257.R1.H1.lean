import OMAReductions.R_oeis_a345257_R1

/-! `tiefenbruck` is measurable. `ℕ` is countable and discrete, so it suffices that every fibre
`tiefenbruck ⁻¹' {n}` is measurable. Each `blockCode · k` reads three coordinates, so it is
measurable and every set `{h | blockCode h k ∈ S}` is measurable; in particular so is
`{h | mixedBlock h k}`. The fibre over `n` is the union over `k` of "block `k` is the first mixed
block and `3k + positionInBlock (blockCode h k) = n`", together with "no block is mixed and
`n = 0`" — countable unions and intersections of those sets. -/

open OMA.S_oeis_a345257 MeasureTheory in
theorem OMA.solution : OMA.R_oeis_a345257_R1.H1 := by
  unfold OMA.R_oeis_a345257_R1.H1
  classical
  have hcode : ∀ k, Measurable (fun h : Hats => blockCode h k) := by
    intro k
    have hg : Measurable (fun h : Hats => (h (3 * k), h (3 * k + 1), h (3 * k + 2))) :=
      (measurable_pi_apply (3 * k)).prodMk
        ((measurable_pi_apply (3 * k + 1)).prodMk (measurable_pi_apply (3 * k + 2)))
    exact (measurable_of_countable (fun t : Bool × Bool × Bool =>
        (if t.1 then 1 else 0) + (if t.2.1 then 2 else 0) + (if t.2.2 then 4 else 0))).comp hg
  have hpre : ∀ k (S : Set ℕ), MeasurableSet {h : Hats | blockCode h k ∈ S} :=
    fun k _ => hcode k MeasurableSet.of_discrete
  have hmix : ∀ k, MeasurableSet {h : Hats | mixedBlock h k} := fun k =>
    hpre k {c | c ≠ 0 ∧ c ≠ 7}
  apply measurable_to_countable'
  intro n
  have heq : tiefenbruck ⁻¹' {n} =
      (⋃ k, ({h | mixedBlock h k} ∩ (⋂ j, ⋂ (_ : j < k), {h | mixedBlock h j}ᶜ)) ∩
          {h | blockCode h k ∈ {c | 3 * k + positionInBlock c = n}}) ∪
        ((⋂ k, {h | mixedBlock h k}ᶜ) ∩ {_h | 0 = n}) := by
    ext h
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_compl_iff]
    unfold tiefenbruck
    split_ifs with hex
    · constructor
      · intro hn
        left
        exact ⟨Nat.find hex, ⟨Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩, hn⟩
      · rintro (⟨k, ⟨hk, hmin⟩, hn⟩ | ⟨hno, _⟩)
        · have hk' : Nat.find hex = k := (Nat.find_eq_iff hex).mpr ⟨hk, fun j hj => hmin j hj⟩
          show 3 * Nat.find hex + positionInBlock (blockCode h (Nat.find hex)) = n
          rw [hk']
          exact hn
        · exact absurd (Nat.find_spec hex) (hno _)
    · constructor
      · intro hn
        right
        exact ⟨fun k hk => hex ⟨k, hk⟩, hn⟩
      · rintro (⟨k, ⟨hk, _⟩, _⟩ | ⟨_, hn⟩)
        · exact absurd ⟨k, hk⟩ hex
        · exact hn
  rw [heq]
  refine MeasurableSet.union ?_ ?_
  · refine MeasurableSet.iUnion fun k => ?_
    refine ((hmix k).inter ?_).inter (hpre k _)
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hmix j).compl
  · exact (MeasurableSet.iInter fun k => (hmix k).compl).inter (MeasurableSet.const _)
