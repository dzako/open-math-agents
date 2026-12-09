import OMAStatements.S_arxiv_2607_06808
import Mathlib

open OMA.S_arxiv_2607_06808
open Filter Set TopologicalSpace
open scoped Topology

private theorem oma_copy_closed {X : Type*} [TopologicalSpace X] [T2Space X]
    {S A : Set X} (hS : IsCompact S) (e : S ≃ₜ A) : IsClosed A := by
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hc := isCompact_range (continuous_subtype_val.comp e.continuous)
  have he : range ((Subtype.val : A → X) ∘ e) = A := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (e y).property
    · intro hx
      obtain ⟨y, hy⟩ := e.surjective (⟨x, hx⟩ : A)
      exact ⟨y, congrArg Subtype.val hy⟩
  rw [he] at hc
  exact hc.isClosed

private theorem oma_finite_of_compact_metrizable {X : Type*} [TopologicalSpace X]
    (hseq : ∀ (u : ℕ → X) (x : X), Function.Injective u → ¬ Tendsto u atTop (𝓝 x))
    {S : Set X} (hS : IsCompact S) [MetrizableSpace S] : Finite S := by
  by_contra h
  let _ : Infinite S := not_finite_iff_infinite.mp h
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let u := Infinite.natEmbedding S
  obtain ⟨x, φ, hφ, hlim⟩ := SeqCompactSpace.tendsto_subseq u
  exact hseq _ (x : X) (Subtype.val_injective.comp (u.injective.comp hφ.injective))
    ((continuous_subtype_val.tendsto x).comp hlim)

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06808.main := by
  classical
  intro X _ _ _ hseq hno hcopies
  obtain ⟨K, hK, hcopies⟩ := hcopies
  choose A B hA hB hd heA heB using hcopies
  let eA (n : ℕ) := Classical.choice (heA n)
  let eB (n : ℕ) := Classical.choice (heB n)
  have hmet : MetrizableSpace (K 1) := by
    by_contra h
    have ha : ¬ MetrizableSpace (A 0) := by
      intro hm
      let _ := hm
      exact h (eA 0).isEmbedding.metrizableSpace
    have hb : ¬ MetrizableSpace (B 0) := by
      intro hm
      let _ := hm
      exact h (eB 0).isEmbedding.metrizableSpace
    have hempty := hno (A 0) (B 0)
      (oma_copy_closed (hK 1).2 (eA 0)) (oma_copy_closed (hK 1).2 (eB 0)) (hd 0) ha hb
    exact hempty.false ((eA 0).symm.trans (eB 0))
  let f (n : ℕ) (x : K (n + 1)) : K n := ⟨eA n x, hA n (eA n x).property⟩
  have hf (n : ℕ) : Function.Injective (f n) := by
    intro x y h
    apply (eA n).injective
    apply Subtype.ext
    exact congrArg (fun z : K n => (z : X)) h
  have hns (n : ℕ) : ¬ Function.Surjective (f n) := by
    intro hs
    obtain ⟨x, hx⟩ := (hK (n + 1)).1
    let y := eB n ⟨x, hx⟩
    obtain ⟨z, hz⟩ := hs ⟨y, hB n y.property⟩
    have hz' : (eA n z : X) = (y : X) := congrArg Subtype.val hz
    exact Set.disjoint_left.mp (hd n) (hz' ▸ (eA n z).property) y.property
  have hfinite (n : ℕ) : Finite (K (n + 1)) := by
    induction n with
    | zero =>
      let _ := hmet
      exact oma_finite_of_compact_metrizable hseq (hK 1).2
    | succ n ih =>
      let _ := ih
      exact Finite.of_injective (f (n + 1)) (hf (n + 1))
  have hlt (n : ℕ) : Nat.card (K (n + 2)) < Nat.card (K (n + 1)) := by
    let _ : Finite (K (n + 1)) := hfinite n
    let _ : Finite (K (n + 2)) := hfinite (n + 1)
    let _ := Fintype.ofFinite (K (n + 1))
    let _ := Fintype.ofFinite (K (n + 2))
    simpa only [Nat.card_eq_fintype_card] using
      Fintype.card_lt_of_injective_not_surjective (f (n + 1)) (hf (n + 1)) (hns (n + 1))
  have hbound (n : ℕ) : Nat.card (K (n + 1)) + n ≤ Nat.card (K 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hlt n
      change Nat.card (K (n + 2)) + (n + 1) ≤ Nat.card (K 1)
      omega
  have h := hbound (Nat.card (K 1) + 1)
  omega
