import OMAReductions.R_Erdos207_erdos_207_R2
import Mathlib

/-!
With j triples and j+2 vertices the total deficit of the degrees
from three is six. If all degrees are at least two, at least six
vertices have degree exactly two.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos207_erdos_207_R2.H3 := by
  intro n E hE he hd
  let V := E.biUnion id
  have hdeg (v : Fin n) : E.hypergraphDegree v =
      ∑ e ∈ E, if v ∈ e then (1:ℕ) else 0 := by
    rw [← sum_filter]
    simp [hypergraphDegree]
  have hsum : ∑ v ∈ V, E.hypergraphDegree v = E.card * 3 := by
    simp_rw [hdeg]
    rw [sum_comm]
    have hrow (e : Finset (Fin n)) (he : e ∈ E) :
        (∑ v ∈ V, if v ∈ e then (1:ℕ) else 0) = 3 := by
      have hf : V.filter (fun v => v ∈ e) = e := by
        ext v
        exact mem_filter.trans ⟨And.right,fun hv => ⟨mem_biUnion.mpr ⟨e,he,hv⟩,hv⟩⟩
      rw [← sum_filter,hf,sum_const,smul_eq_mul,mul_one,hE e he]
    rw [sum_congr rfl hrow]
    simp
  have hbound : ∑ _v ∈ V, (3:ℕ) ≤ ∑ v ∈ V,
      (E.hypergraphDegree v + if E.hypergraphDegree v = 2 then 1 else 0) := by
    refine sum_le_sum fun v hv => ?_
    have := hd v hv
    split <;> omega
  rw [sum_add_distrib,hsum,← sum_filter] at hbound
  simp only [sum_const,smul_eq_mul,mul_one] at hbound
  change V.card = E.card+2 at he
  change 6 ≤ (V.filter fun v => E.hypergraphDegree v = 2).card
  omega
