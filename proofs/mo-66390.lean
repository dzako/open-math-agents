import OMAStatements.S_mo_66390
import Mathlib

open Set

namespace OMA.P_mo_66390

open OMA.S_mo_66390

theorem sig_succ {α : Type*} [TopologicalSpace α] (k : ℕ) (s : Set α) :
    IsSigma (k + 1) s ↔ ∃ A : ℕ → Set α, (∀ i, IsSigma k (A i)ᶜ) ∧ s = ⋃ i, A i := Iff.rfl

theorem sig_empty_univ {α : Type*} [TopologicalSpace α] :
    ∀ k : ℕ, IsSigma k (∅ : Set α) ∧ IsSigma k (univ : Set α)
  | 0 => ⟨isOpen_empty, isOpen_univ⟩
  | k + 1 => by
    obtain ⟨h0, h1⟩ := sig_empty_univ (α := α) k
    refine ⟨(sig_succ k _).2 ⟨fun _ => ∅, fun _ => by simpa using h1, by simp⟩,
      (sig_succ k _).2 ⟨fun _ => univ, fun _ => by simpa using h0, (Set.iUnion_const _).symm⟩⟩

theorem sig_union_inter {α : Type*} [TopologicalSpace α] :
    ∀ k : ℕ, (∀ s t : Set α, IsSigma k s → IsSigma k t → IsSigma k (s ∪ t)) ∧
      (∀ s t : Set α, IsSigma k s → IsSigma k t → IsSigma k (s ∩ t))
  | 0 => ⟨fun _ _ hs ht => IsOpen.union hs ht, fun _ _ hs ht => IsOpen.inter hs ht⟩
  | k + 1 => by
    obtain ⟨hu, hi⟩ := sig_union_inter (α := α) k
    refine ⟨?_, ?_⟩
    · intro s t hs ht
      obtain ⟨A, hA, rfl⟩ := (sig_succ k s).1 hs
      obtain ⟨B, hB, rfl⟩ := (sig_succ k t).1 ht
      refine (sig_succ k _).2 ⟨fun n => A n ∪ B n, fun n => ?_, ?_⟩
      · rw [compl_union]; exact hi _ _ (hA n) (hB n)
      · rw [Set.iUnion_union_distrib]
    · intro s t hs ht
      obtain ⟨A, hA, rfl⟩ := (sig_succ k s).1 hs
      obtain ⟨B, hB, rfl⟩ := (sig_succ k t).1 ht
      refine (sig_succ k _).2 ⟨fun n => A (Nat.unpair n).1 ∩ B (Nat.unpair n).2,
        fun n => ?_, ?_⟩
      · rw [compl_inter]; exact hu _ _ (hA _) (hB _)
      · ext x
        simp only [mem_inter_iff, mem_iUnion]
        constructor
        · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
          exact ⟨Nat.pair i j, by simpa [Nat.unpair_pair] using hi,
            by simpa [Nat.unpair_pair] using hj⟩
        · rintro ⟨n, h1, h2⟩
          exact ⟨⟨_, h1⟩, ⟨_, h2⟩⟩

variable {α : Type*} [TopologicalSpace α] {n : ℕ}

theorem D_compl {s : Set α} (h : IsDelta n s) : IsDelta n sᶜ :=
  ⟨h.2, by simpa using h.1⟩

theorem D_inter {s t : Set α} (hs : IsDelta n s) (ht : IsDelta n t) : IsDelta n (s ∩ t) :=
  ⟨(sig_union_inter (n - 1)).2 _ _ hs.1 ht.1, by
    rw [compl_inter]; exact (sig_union_inter (n - 1)).1 _ _ hs.2 ht.2⟩

theorem D_union {s t : Set α} (hs : IsDelta n s) (ht : IsDelta n t) : IsDelta n (s ∪ t) :=
  ⟨(sig_union_inter (n - 1)).1 _ _ hs.1 ht.1, by
    rw [compl_union]; exact (sig_union_inter (n - 1)).2 _ _ hs.2 ht.2⟩

theorem D_univ : IsDelta n (univ : Set α) :=
  ⟨(sig_empty_univ (n - 1)).2, by simpa using (sig_empty_univ (n - 1)).1⟩

theorem D_empty : IsDelta n (∅ : Set α) :=
  ⟨(sig_empty_univ (n - 1)).1, by simpa using (sig_empty_univ (n - 1)).2⟩

theorem D_biInter (s : Finset ℕ) (f : ℕ → Set α) (h : ∀ j, IsDelta n (f j)) :
    IsDelta n (⋂ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => simpa using (D_univ (α := α) (n := n))
  | insert a s ha ih => rw [Finset.set_biInter_insert]; exact D_inter (h a) ih

theorem D_biUnion (s : Finset ℕ) (f : ℕ → Set α) (h : ∀ j, IsDelta n (f j)) :
    IsDelta n (⋃ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => simpa using (D_empty (α := α) (n := n))
  | insert a s ha ih => rw [Finset.set_biUnion_insert]; exact D_union (h a) ih

/-- The approximating sets: a race between the two representations up to stage `k`. -/
def Sk {β : Type*} (X Y : ℕ → ℕ → Set β) (k : ℕ) : Set β :=
  ⋃ i ∈ Finset.range (k + 1), ((⋂ j ∈ Finset.range (k + 1), X i j) ∩
    ⋂ i' ∈ Finset.range (i + 1), (⋂ j ∈ Finset.range (k + 1), (Y i' j)ᶜ)ᶜ)

theorem mem_Sk {β : Type*} (X Y : ℕ → ℕ → Set β) (k : ℕ) (x : β) :
    x ∈ Sk X Y k ↔ ∃ i, i < k + 1 ∧ (∀ j, j < k + 1 → x ∈ X i j) ∧
      ∀ i', i' < i + 1 → ∃ j, j < k + 1 ∧ x ∈ Y i' j := by
  simp only [Sk, mem_iUnion, mem_inter_iff, mem_iInter, mem_compl_iff, Finset.mem_range,
    exists_prop, not_forall, not_not]

theorem ev_in {β : Type*} (S : Set β) (X Y : ℕ → ℕ → Set β)
    (h1 : S = ⋃ i, ⋂ j, X i j) (h2 : S = ⋂ i, ⋃ j, Y i j) (x : β) (hx : x ∈ S) :
    ∃ K, ∀ k, K ≤ k → x ∈ Sk X Y k := by
  have hx1 := hx
  rw [h1] at hx1
  rw [h2] at hx
  simp only [mem_iUnion, mem_iInter] at hx1 hx
  obtain ⟨i0, hi0⟩ := hx1
  choose g hg using hx
  refine ⟨i0 + ∑ i ∈ Finset.range (i0 + 1), g i, fun k hk => ?_⟩
  rw [mem_Sk]
  refine ⟨i0, by omega, fun j _ => hi0 j, fun i' hi' => ⟨g i', ?_, hg i'⟩⟩
  have : g i' ≤ ∑ i ∈ Finset.range (i0 + 1), g i :=
    Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi')
  omega

theorem ev_out {β : Type*} (S : Set β) (X Y : ℕ → ℕ → Set β)
    (h1 : S = ⋃ i, ⋂ j, X i j) (h2 : S = ⋂ i, ⋃ j, Y i j) (x : β) (hx : x ∉ S) :
    ∃ K, ∀ k, K ≤ k → x ∉ Sk X Y k := by
  have hx1 := hx
  rw [h1] at hx1
  rw [h2] at hx
  simp only [mem_iUnion, mem_iInter, not_exists, not_forall] at hx1 hx
  obtain ⟨c0, hc0⟩ := hx
  choose g hg using hx1
  refine ⟨∑ i ∈ Finset.range c0, g i, fun k hk hmem => ?_⟩
  rw [mem_Sk] at hmem
  obtain ⟨i, _, hX, hY⟩ := hmem
  by_cases hci : c0 < i + 1
  · obtain ⟨j, _, hj⟩ := hY c0 hci
    exact hc0 j hj
  · have : g i ≤ ∑ i ∈ Finset.range c0, g i :=
      Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (by omega))
    exact hg i (hX (g i) (by omega))

end OMA.P_mo_66390

open OMA.P_mo_66390 in
theorem OMA.solution : type_of% @OMA.S_mo_66390.main := by
  intro n _ S X Y hX hY h1 h2
  refine ⟨fun i j => Sk X Y (i + j), fun i j => ?_, ?_, ?_⟩
  · refine D_biUnion _ _ (fun i' => D_inter (D_biInter _ _ (fun j' => hX i' j')) ?_)
    exact D_biInter _ _ (fun i'' => D_compl (D_biInter _ _ (fun j' => D_compl (hY i'' j'))))
  · ext x
    simp only [Set.mem_iUnion, Set.mem_iInter]
    constructor
    · intro hx
      obtain ⟨K, hK⟩ := ev_in S X Y h1 h2 x hx
      exact ⟨K, fun j => hK (K + j) (by omega)⟩
    · rintro ⟨i, hi⟩
      by_contra hx
      obtain ⟨K, hK⟩ := ev_out S X Y h1 h2 x hx
      exact hK (i + K) (by omega) (hi K)
  · ext x
    simp only [Set.mem_iUnion, Set.mem_iInter]
    constructor
    · intro hx i
      obtain ⟨K, hK⟩ := ev_in S X Y h1 h2 x hx
      exact ⟨K, hK (i + K) (by omega)⟩
    · intro h
      by_contra hx
      obtain ⟨K, hK⟩ := ev_out S X Y h1 h2 x hx
      obtain ⟨j, hj⟩ := h K
      exact hK (K + j) (by omega) hj
