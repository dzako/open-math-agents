import OMAStatements.S_mo_140686
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_140686.main := by
  intro Ω _ P _ n k X hX hInd c
  classical
  set S := Finset.univ.filter
    (fun a : Fin n → Fin k => ∀ j, (Finset.univ.filter fun i => a i = j).card = c j) with hS
  have hE : {ω | ∀ j, (Finset.univ.filter fun i => X i ω = j).card = c j} =
      ⋃ a ∈ S, ⋂ i, X i ⁻¹' {a i} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, hS, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    constructor
    · intro h
      exact ⟨fun i => X i ω, h, fun i => rfl⟩
    · rintro ⟨a, ha, hXa⟩
      have e : (fun i => X i ω) = a := funext hXa
      intro j
      have := ha j
      rw [← e] at this
      exact this
  rw [hE, measure_biUnion_finset]
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    have h := hInd.measure_inter_preimage_eq_mul (Finset.univ) (sets := fun i => {a i})
      (fun i _ => measurableSet_singleton _)
    rw [show (⋂ i, X i ⁻¹' {a i}) = ⋂ i ∈ (Finset.univ : Finset (Fin n)), X i ⁻¹' {a i} by simp, h]
    rfl
  · intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff] at h1 h2
    exact hab (funext fun i => (h1 i).symm.trans (h2 i))
  · intro a _
    exact MeasurableSet.iInter (fun i => hX i (measurableSet_singleton _))
