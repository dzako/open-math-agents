import OMAStatements.S_mo_364816
import Mathlib

/-!
# Correctness of canonical representative enumeration for lattices

We prove `OMA.S_mo_364816.main`:
1. `tuples` exhausts all functions `Fin n → α` over a complete value list,
   so `candidates R` contains every valid table.
2. `Isomorphic R respectData` is an equivalence relation, so `P t = P u`
   whenever `Isomorphic R respectData t u`.
3. Every valid table `t` maps via `valid.find? (P t)` to a valid canonical
   representative `u₀` satisfying `valid.find? (P u₀) = some u₀`, and any two
   isomorphic representatives share the same `find?` predicate and are equal.
-/

namespace OMA.P_mo_364816

open OMA.S_mo_364816

lemma mem_tuples {α : Type} {values : List α} (hval : ∀ a : α, a ∈ values) :
    ∀ (n : ℕ) (f : Fin n → α), f ∈ tuples values n
  | 0, f => by
    have hf : f = Fin.elim0 := funext fun i => Fin.elim0 i
    subst hf
    simp [tuples]
  | n + 1, f => by
    let f' : Fin n → α := fun i => f i.succ
    have hcons : Fin.cons (f 0) f' = f := by
      ext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · rfl
      · rfl
    rw [tuples, List.mem_flatMap]
    refine ⟨f 0, hval (f 0), ?_⟩
    rw [List.mem_map]
    exact ⟨f', mem_tuples hval n f', hcons⟩

lemma mem_candidates_iff {n : ℕ} (R : Relation n) (t : Table n) :
    t ∈ candidates R ↔ Valid R t := by
  have hbool : ∀ b : Bool, b ∈ [false, true] := by
    intro b
    cases b <;> simp
  have hrow : ∀ r : Fin n → Bool, r ∈ tuples [false, true] n :=
    mem_tuples hbool n
  have ht : t ∈ tuples (tuples [false, true] n) n :=
    mem_tuples hrow n t
  simp [candidates, ht]

lemma isomorphic_refl {n : ℕ} (R : Relation n) (respectData : Bool) (t : Table n) :
    Isomorphic R respectData t t := by
  refine ⟨Equiv.refl (Fin n), ?_, ?_⟩
  · intro a b; rfl
  · intro _ a b j m; rfl

lemma isomorphic_symm {n : ℕ} {R : Relation n} {respectData : Bool} {t u : Table n}
    (h : Isomorphic R respectData t u) : Isomorphic R respectData u t := by
  rcases h with ⟨σ, htab, hR⟩
  refine ⟨σ.symm, ?_, ?_⟩
  · intro a b
    have := htab (σ.symm a) (σ.symm b)
    simpa using this.symm
  · intro hr a b j m
    simpa using (hR hr (σ.symm a) (σ.symm b) (σ.symm j) (σ.symm m)).symm

lemma isomorphic_trans {n : ℕ} {R : Relation n} {respectData : Bool} {t u v : Table n}
    (h1 : Isomorphic R respectData t u) (h2 : Isomorphic R respectData u v) :
    Isomorphic R respectData t v := by
  rcases h1 with ⟨σ₁, htab₁, hR₁⟩
  rcases h2 with ⟨σ₂, htab₂, hR₂⟩
  refine ⟨σ₁.trans σ₂, ?_, ?_⟩
  · intro a b
    rw [htab₁ a b, htab₂ (σ₁ a) (σ₁ b)]
    rfl
  · intro hr a b j m
    exact (hR₁ hr a b j m).trans (hR₂ hr (σ₁ a) (σ₁ b) (σ₁ j) (σ₁ m))

lemma main_proof : ∀ (n : ℕ) (R : Relation n) (respectData : Bool),
    let representatives := enumerate R respectData
    representatives.Nodup ∧
    (∀ t ∈ representatives, Valid R t) ∧
    (∀ t, Valid R t → ∃ u ∈ representatives, Isomorphic R respectData t u) ∧
    (∀ t ∈ representatives, ∀ u ∈ representatives, Isomorphic R respectData t u → t = u) := by
  intro n R respectData
  dsimp only
  set valid : List (Table n) := candidates R
  let pred : Table n → Table n → Bool := fun t u => decide (Isomorphic R respectData t u)
  have hpred_eq : ∀ t u : Table n, Isomorphic R respectData t u → pred t = pred u := by
    intro t u htu
    funext w
    simp only [pred, decide_eq_decide]
    exact ⟨fun htw => isomorphic_trans (isomorphic_symm htu) htw,
      fun huw => isomorphic_trans htu huw⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact List.nodup_dedup _
  · intro t ht
    rw [enumerate, List.mem_dedup, List.mem_filter] at ht
    exact (mem_candidates_iff R t).mp ht.1
  · intro t ht
    have ht_mem : t ∈ valid := (mem_candidates_iff R t).mpr ht
    have hnot_none : valid.find? (pred t) ≠ none := by
      intro hnone
      have hfalse := List.find?_eq_none.mp hnone t ht_mem
      have htrue : pred t t = true := decide_eq_true (isomorphic_refl R respectData t)
      rw [htrue] at hfalse
      exact absurd rfl hfalse
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hnot_none
    have hu_mem : u ∈ valid := List.mem_of_find?_eq_some hu
    have hpu : pred t u = true := List.find?_some hu
    have htu : Isomorphic R respectData t u := of_decide_eq_true hpu
    have hpred : pred u = pred t := (hpred_eq t u htu).symm
    have hu_rep : u ∈ enumerate R respectData := by
      rw [enumerate, List.mem_dedup, List.mem_filter]
      refine ⟨hu_mem, decide_eq_true ?_⟩
      change valid.find? (pred u) = some u
      rw [hpred]
      exact hu
    exact ⟨u, hu_rep, htu⟩
  · intro t ht u hu htu
    rw [enumerate, List.mem_dedup, List.mem_filter] at ht hu
    have hft : valid.find? (pred t) = some t := of_decide_eq_true ht.2
    have hfu : valid.find? (pred u) = some u := of_decide_eq_true hu.2
    rw [hpred_eq t u htu] at hft
    have hsome : some t = some u := hft.symm.trans hfu
    exact Option.some.inj hsome

end OMA.P_mo_364816

theorem OMA.solution : type_of% @OMA.S_mo_364816.main :=
  OMA.P_mo_364816.main_proof
