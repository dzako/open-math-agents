import OMAStatements.S_mo_180654
import Mathlib

namespace P180654
open OMA.S_mo_180654 TopologicalSpace

theorem mem_inj {X : Type*} [TopologicalSpace X] :
    Function.Injective (membership (X := X)) := by
  intro s t h
  apply Closeds.ext
  ext x
  have := congrFun h x
  unfold membership at this
  simpa using this

theorem mem_inf {X : Type*} [TopologicalSpace X] (s t : Closeds X) (x : X) :
    membership (s ⊓ t) x = (membership s x && membership t x) := by
  unfold membership
  rw [Closeds.coe_inf]
  by_cases hs : x ∈ (s : Set X) <;> by_cases ht : x ∈ (t : Set X) <;> simp [hs, ht]

theorem mem_sup {X : Type*} [TopologicalSpace X] (s t : Closeds X) (x : X) :
    membership (s ⊔ t) x = (membership s x || membership t x) := by
  unfold membership
  rw [Closeds.coe_sup]
  by_cases hs : x ∈ (s : Set X) <;> by_cases ht : x ∈ (t : Set X) <;> simp [hs, ht]

end P180654

open OMA.S_mo_180654 TopologicalSpace P180654 in
theorem OMA.solution : type_of% @OMA.S_mo_180654.main := by
  intro X _ τ
  have hc : Continuous (membership (X := X)) := continuous_induced_dom
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact T2Space.of_injective_continuous mem_inj hc
  · apply continuous_induced_rng.2
    apply continuous_pi
    intro x
    have h1 : Continuous (fun st : Closeds X × Closeds X => membership st.1 x) :=
      (continuous_apply x).comp (hc.comp continuous_fst)
    have h2 : Continuous (fun st : Closeds X × Closeds X => membership st.2 x) :=
      (continuous_apply x).comp (hc.comp continuous_snd)
    have h3 : Continuous (fun b : Bool × Bool => b.1 && b.2) := continuous_of_discreteTopology
    have := h3.comp (h1.prodMk h2)
    refine this.congr ?_
    intro st
    simp only [Function.comp_apply]
    rw [mem_inf]
  · apply continuous_induced_rng.2
    apply continuous_pi
    intro x
    have h1 : Continuous (fun st : Closeds X × Closeds X => membership st.1 x) :=
      (continuous_apply x).comp (hc.comp continuous_fst)
    have h2 : Continuous (fun st : Closeds X × Closeds X => membership st.2 x) :=
      (continuous_apply x).comp (hc.comp continuous_snd)
    have h3 : Continuous (fun b : Bool × Bool => b.1 || b.2) := continuous_of_discreteTopology
    have := h3.comp (h1.prodMk h2)
    refine this.congr ?_
    intro st
    simp only [Function.comp_apply]
    rw [mem_sup]
  · intro hT1
    constructor
    · intro h
      rw [discreteTopology_iff_isOpen_singleton]
      intro x
      have := h ⟨{x}, isClosed_singleton⟩
      exact isClosed_compl_iff.1 this
    · intro hd s
      exact isClosed_discrete _
