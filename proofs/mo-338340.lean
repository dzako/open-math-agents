import OMAStatements.S_mo_338340
import Mathlib

namespace P338340
open OMA.S_mo_338340

lemma sub_step {V : Type*} (G : SimpleGraph V) (t : ℕ) (A : Set V) : A ⊆ bootstrapStep G t A :=
  Set.subset_union_left

lemma mono_iter {V : Type*} (G : SimpleGraph V) (t : ℕ) (A : Set V) :
    Monotone (fun n => (bootstrapStep G t)^[n] A) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [Function.iterate_succ_apply']
  exact sub_step G t _

lemma not_le_iff {x : ℕ∞} {t : ℕ} : ¬ ((t + 1 : ℕ) : ℕ∞) ≤ x ↔ x ≤ t := by
  rw [not_le, Nat.cast_add, Nat.cast_one, ENat.lt_add_one_iff (ENat.natCast_ne_top t)]

lemma step_eq {V : Type*} (G : SimpleGraph V) (t : ℕ) (A : Set V) (h : BoundsOutside G t A) :
    bootstrapStep G t A = A := by
  apply Set.Subset.antisymm _ (sub_step G t A)
  rintro v (hv | hv)
  · exact hv
  · by_contra hA
    exact (not_le_iff.2 (h v hA)) hv

end P338340

open OMA.S_mo_338340 P338340 in
theorem OMA.solution : type_of% @OMA.S_mo_338340.main := by
  intro V G t A
  have sub0 : A ⊆ bootstrapClosure G t A := by
    intro x hx
    exact Set.mem_iUnion.2 ⟨0, hx⟩
  have minimal : ∀ B : Set V, A ⊆ B → BoundsOutside G t B → bootstrapClosure G t A ⊆ B := by
    intro B hAB hB
    have : ∀ n, (bootstrapStep G t)^[n] A ⊆ B := by
      intro n
      induction n with
      | zero => exact hAB
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        rintro v (hv | hv)
        · exact ih hv
        · by_contra hvB
          have h1 := hB v hvB
          have h2 : (G.neighborSet v ∩ (bootstrapStep G t)^[n] A).encard ≤
              (G.neighborSet v ∩ B).encard :=
            Set.encard_le_encard (Set.inter_subset_inter_right _ ih)
          exact not_le_iff.2 (h2.trans h1) hv
    exact Set.iUnion_subset this
  have closed : BoundsOutside G t (bootstrapClosure G t A) := by
    intro v hv
    by_contra hlt
    have hle : ((t + 1 : ℕ) : ℕ∞) ≤ (G.neighborSet v ∩ bootstrapClosure G t A).encard := by
      by_contra h'
      exact hlt (not_le_iff.1 h')
    obtain ⟨S, hS, hSc⟩ := Set.exists_subset_encard_eq hle
    have hfin : S.Finite := Set.finite_of_encard_eq_coe hSc
    have hsub : ((hfin.toFinset : Finset V) : Set V) ⊆ ⋃ n, (bootstrapStep G t)^[n] A := by
      rw [Set.Finite.coe_toFinset]
      exact hS.trans Set.inter_subset_right
    obtain ⟨n, hn⟩ := Directed.exists_mem_subset_of_finset_subset_biUnion
      (mono_iter G t A).directed_le hsub
    rw [Set.Finite.coe_toFinset] at hn
    apply hv
    refine Set.mem_iUnion.2 ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    right
    show ((t + 1 : ℕ) : ℕ∞) ≤ _
    rw [← hSc]
    exact Set.encard_le_encard (Set.subset_inter (hS.trans Set.inter_subset_left) hn)
  refine ⟨?_, sub0, closed, minimal, ?_⟩
  · constructor
    · intro h
      apply Set.Subset.antisymm _ sub0
      apply Set.iUnion_subset
      intro n
      rw [Function.iterate_fixed (step_eq G t A h) n]
    · intro h
      rw [← h]
      exact closed
  · intro d hd
    have key : ∀ v, (G.neighborSet v ∩ A).encard ≤ t ↔
        ((d - t : ℕ) : ℕ∞) ≤ (G.neighborSet v ∩ Aᶜ).encard := by
      intro v
      have hsum : (G.neighborSet v ∩ A).encard + (G.neighborSet v ∩ Aᶜ).encard = d := by
        rw [← Set.encard_union_eq ((disjoint_compl_right (a := A)).mono Set.inter_subset_right
          Set.inter_subset_right), Set.inter_union_compl, hd v]
      have h1 : (G.neighborSet v ∩ A).encard ≠ ⊤ := by
        intro h; rw [h, top_add] at hsum; exact ENat.natCast_ne_top d hsum.symm
      have h2 : (G.neighborSet v ∩ Aᶜ).encard ≠ ⊤ := by
        intro h; rw [h, add_top] at hsum; exact ENat.natCast_ne_top d hsum.symm
      obtain ⟨x, hx⟩ : ∃ x : ℕ, (G.neighborSet v ∩ A).encard = x := ⟨_, (ENat.natCast_toNat h1).symm⟩
      obtain ⟨y, hy⟩ : ∃ y : ℕ, (G.neighborSet v ∩ Aᶜ).encard = y := ⟨_, (ENat.natCast_toNat h2).symm⟩
      rw [hx, hy] at hsum ⊢
      have hxy : x + y = d := by exact_mod_cast hsum
      rw [Nat.cast_le, Nat.cast_le]
      omega
    unfold BoundsOutside
    exact forall_congr' (fun v => imp_congr_right (fun _ => key v))
