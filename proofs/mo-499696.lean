import OMAStatements.S_mo_499696
import Mathlib

namespace MO499696D

inductive P where
  | x : P
  | y : P
  | pt : ℕ → ℕ → P

def Op (O : Set P) : Prop :=
  (P.x ∈ O → ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → P.pt n m ∈ O) ∧
  (P.y ∈ O → ∃ M : ℕ, ∀ n m : ℕ, M ≤ m → P.pt n m ∈ O)

instance topP : TopologicalSpace P where
  IsOpen := Op
  isOpen_univ := ⟨fun _ => ⟨0, fun _ _ _ => Set.mem_univ _⟩, fun _ => ⟨0, fun _ _ _ => Set.mem_univ _⟩⟩
  isOpen_inter := by
    intro s t hs ht
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨N1, h1⟩ := hs.1 h.1
      obtain ⟨N2, h2⟩ := ht.1 h.2
      exact ⟨max N1 N2, fun n m hn => ⟨h1 n m (le_of_max_le_left hn), h2 n m (le_of_max_le_right hn)⟩⟩
    · obtain ⟨N1, h1⟩ := hs.2 h.1
      obtain ⟨N2, h2⟩ := ht.2 h.2
      exact ⟨max N1 N2, fun n m hn => ⟨h1 n m (le_of_max_le_left hn), h2 n m (le_of_max_le_right hn)⟩⟩
  isOpen_sUnion := by
    intro S hS
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨s, hsS, hxs⟩ := h
      obtain ⟨N, hN⟩ := (hS s hsS).1 hxs
      exact ⟨N, fun n m hn => ⟨s, hsS, hN n m hn⟩⟩
    · obtain ⟨s, hsS, hxs⟩ := h
      obtain ⟨N, hN⟩ := (hS s hsS).2 hxs
      exact ⟨N, fun n m hn => ⟨s, hsS, hN n m hn⟩⟩

lemma isOpen_iff (O : Set P) : IsOpen O ↔ Op O := Iff.rfl

lemma open_single (n m : ℕ) : IsOpen ({P.pt n m} : Set P) := by
  rw [isOpen_iff]; constructor <;> intro h <;> simp at h

lemma compact_univ : IsCompact (Set.univ : Set P) := by
  apply isCompact_of_finite_subcover
  intro ι U hU hcov
  classical
  have hmem : ∀ p : P, ∃ i, p ∈ U i := fun p => Set.mem_iUnion.mp (hcov (Set.mem_univ p))
  choose f hf using hmem
  obtain ⟨N, hN⟩ := (hU (f P.x)).1 (hf P.x)
  obtain ⟨M, hM⟩ := (hU (f P.y)).2 (hf P.y)
  refine ⟨insert (f P.x) (insert (f P.y) ((Finset.range N ×ˢ Finset.range M).image
    (fun nm => f (P.pt nm.1 nm.2)))), ?_⟩
  intro p _
  simp only [Set.mem_iUnion]
  cases p with
  | x => exact ⟨f P.x, by simp, hf P.x⟩
  | y => exact ⟨f P.y, by simp, hf P.y⟩
  | pt n m =>
    by_cases hn : N ≤ n
    · exact ⟨f P.x, by simp, hN n m hn⟩
    by_cases hm : M ≤ m
    · exact ⟨f P.y, by simp, hM n m hm⟩
    refine ⟨f (P.pt n m), ?_, hf _⟩
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_product, Finset.mem_range]
    right; right
    exact ⟨(n, m), ⟨by omega, by omega⟩, rfl⟩

instance : CompactSpace P := ⟨compact_univ⟩

lemma not_compact_x (K : Set P) (hy : P.y ∉ K) (N : ℕ) (hcol : ∀ m, P.pt N m ∈ K) :
    ¬ IsCompact K := by
  intro hK
  classical
  let U : Option ℕ → Set P := fun o => match o with
    | none => {p | p ≠ P.y ∧ ∀ m, p ≠ P.pt N m}
    | some m => {P.pt N m}
  have hUo : ∀ o, IsOpen (U o) := by
    intro o
    cases o with
    | none =>
      rw [isOpen_iff]
      refine ⟨fun _ => ⟨N + 1, fun n m hn => ?_⟩, fun h => ?_⟩
      · refine ⟨by simp, fun m' h' => ?_⟩
        simp only [P.pt.injEq] at h'
        omega
      · exact absurd rfl h.1
    | some m => exact open_single N m
  have hcov : K ⊆ ⋃ o, U o := by
    intro p hp
    simp only [Set.mem_iUnion]
    by_cases hc : ∃ m, p = P.pt N m
    · obtain ⟨m, rfl⟩ := hc
      exact ⟨some m, rfl⟩
    · push Not at hc
      exact ⟨none, fun h => hy (h ▸ hp), hc⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hUo hcov
  set m0 := t.sup (fun o => o.getD 0) + 1 with hm0
  have hmem := ht (hcol m0)
  simp only [Set.mem_iUnion] at hmem
  obtain ⟨o, ho, hpo⟩ := hmem
  cases o with
  | none => exact hpo.2 m0 rfl
  | some m =>
    have hle : (some m).getD 0 ≤ t.sup (fun o => o.getD 0) := Finset.le_sup (f := fun o => o.getD 0) ho
    simp only [Option.getD_some] at hle
    have : P.pt N m0 = P.pt N m := hpo
    simp only [P.pt.injEq] at this
    omega

lemma not_compact_y (K : Set P) (hx : P.x ∉ K) (M : ℕ) (hrow : ∀ n, P.pt n M ∈ K) :
    ¬ IsCompact K := by
  intro hK
  classical
  let U : Option ℕ → Set P := fun o => match o with
    | none => {p | p ≠ P.x ∧ ∀ n, p ≠ P.pt n M}
    | some n => {P.pt n M}
  have hUo : ∀ o, IsOpen (U o) := by
    intro o
    cases o with
    | none =>
      rw [isOpen_iff]
      refine ⟨fun h => ?_, fun _ => ⟨M + 1, fun n m hm => ?_⟩⟩
      · exact absurd rfl h.1
      · refine ⟨by simp, fun n' h' => ?_⟩
        simp only [P.pt.injEq] at h'
        omega
    | some n => exact open_single n M
  have hcov : K ⊆ ⋃ o, U o := by
    intro p hp
    simp only [Set.mem_iUnion]
    by_cases hc : ∃ n, p = P.pt n M
    · obtain ⟨n, rfl⟩ := hc
      exact ⟨some n, rfl⟩
    · push Not at hc
      exact ⟨none, fun h => hx (h ▸ hp), hc⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hUo hcov
  set n0 := t.sup (fun o => o.getD 0) + 1 with hn0
  have hmem := ht (hrow n0)
  simp only [Set.mem_iUnion] at hmem
  obtain ⟨o, ho, hpo⟩ := hmem
  cases o with
  | none => exact hpo.2 n0 rfl
  | some n =>
    have hle : (some n).getD 0 ≤ t.sup (fun o => o.getD 0) := Finset.le_sup (f := fun o => o.getD 0) ho
    simp only [Option.getD_some] at hle
    have : P.pt n0 M = P.pt n M := hpo
    simp only [P.pt.injEq] at this
    omega

lemma gc_compact {X : Type} [TopologicalSpace X] [CompactSpace X] (C : Set X)
    (h : OMA.S_mo_499696.GloballyConstructible C) : IsCompact C := by
  obtain ⟨n, U, V, hU, hV, rfl⟩ := h
  apply isCompact_iUnion
  intro i
  have h1 : IsCompact (U i ∩ Set.univ) := (hU i).2 Set.univ isOpen_univ isCompact_univ
  rw [Set.inter_univ] at h1
  have : U i ∩ (Set.univ \ V i) = U i \ V i := by ext; simp
  rw [this]
  exact h1.diff (hV i).1

lemma gc_univ (Y : Type) [TopologicalSpace Y] :
    OMA.S_mo_499696.GloballyConstructible (Set.univ : Set Y) :=
  ⟨1, fun _ => Set.univ, fun _ => ∅,
    fun _ => ⟨isOpen_univ, fun K _ hK => by simpa using hK⟩,
    fun _ => ⟨isOpen_empty, fun K _ _ => by simp⟩, by ext; simp⟩

def C : Set P := {p | p ≠ P.y}

lemma not_gc : ¬ OMA.S_mo_499696.GloballyConstructible C := by
  intro h
  exact not_compact_x C (by simp [C]) 0 (fun m => by simp [C]) (gc_compact C h)

lemma constructible_C : OMA.S_mo_499696.Constructible C := by
  intro p
  cases p with
  | x =>
    refine ⟨{p | p ≠ P.y}, ?_, by simp, ?_⟩
    · rw [isOpen_iff]
      refine ⟨fun _ => ⟨0, fun n m _ => by simp⟩, fun h => absurd rfl h⟩
    · have : (Subtype.val : ({p | p ≠ P.y} : Set P) → P) ⁻¹' C = Set.univ := by
        ext ⟨q, hq⟩; simpa [C] using hq
      rw [this]; exact gc_univ _
  | pt n m =>
    refine ⟨{P.pt n m}, open_single n m, rfl, ?_⟩
    have : (Subtype.val : ({P.pt n m} : Set P) → P) ⁻¹' C = Set.univ := by
      ext ⟨q, hq⟩
      simp only [Set.mem_singleton_iff] at hq
      subst hq
      simp [C]
    rw [this]; exact gc_univ _
  | y =>
    have hW : IsOpen ({p | p ≠ P.x} : Set P) := by
      rw [isOpen_iff]
      exact ⟨fun h => absurd rfl h, fun _ => ⟨0, fun n m _ => by simp⟩⟩
    refine ⟨{p | p ≠ P.x}, hW, by simp, ?_⟩
    have hCo : IsOpen C := by
      rw [isOpen_iff]
      exact ⟨fun _ => ⟨0, fun n m _ => by simp [C]⟩, fun h => absurd rfl h⟩
    refine ⟨1, fun _ => Subtype.val ⁻¹' C, fun _ => ∅,
      fun _ => ⟨continuous_subtype_val.isOpen_preimage _ hCo, ?_⟩,
      fun _ => ⟨isOpen_empty, fun K _ _ => by simp⟩, by ext; simp⟩
    intro K hKo hK
    by_cases hyK : (⟨P.y, by simp⟩ : ({p | p ≠ P.x} : Set P)) ∈ K
    · exfalso
      have hK' : IsCompact ((Subtype.val : ({p | p ≠ P.x} : Set P) → P) '' K) :=
        hK.image continuous_subtype_val
      have hKo' : IsOpen ((Subtype.val : ({p | p ≠ P.x} : Set P) → P) '' K) :=
        hW.isOpenMap_subtype_val K hKo
      have hyK' : P.y ∈ (Subtype.val : ({p | p ≠ P.x} : Set P) → P) '' K := ⟨_, hyK, rfl⟩
      obtain ⟨M, hM⟩ := ((isOpen_iff _).mp hKo').2 hyK'
      refine not_compact_y _ ?_ M (fun n => hM n M le_rfl) hK'
      rintro ⟨w, _, hw⟩
      exact w.2 hw
    · have : Subtype.val ⁻¹' C ∩ K = K := by
        ext w
        constructor
        · exact fun h => h.2
        · intro hw
          refine ⟨?_, hw⟩
          intro hwy
          apply hyK
          have : w = ⟨P.y, by simp⟩ := Subtype.ext (by simpa [C] using hwy)
          exact this ▸ hw
      rw [this]; exact hK

end MO499696D

open MO499696D in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499696.main) := by
  intro h
  exact not_gc ((h P inferInstance C).mp constructible_C)
