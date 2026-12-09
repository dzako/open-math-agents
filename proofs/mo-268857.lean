import OMAStatements.S_mo_268857
import Mathlib.Tactic

namespace OMA.Proof_mo_268857

open OMA.S_mo_268857

private lemma const_on_irreducible {X Y : Type*} [TopologicalSpace X] [PreirreducibleSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f) (x₁ x₂ : X) :
    f x₁ = f x₂ := by
  by_contra hne
  obtain ⟨U, V, hU, hV, hxU, hxV, hUV⟩ := t2_separation hne
  obtain ⟨x', hx'U, hx'V⟩ := nonempty_preirreducible_inter
    (hU.preimage hf) (hV.preimage hf) ⟨x₁, hxU⟩ ⟨x₂, hxV⟩
  exact Set.disjoint_left.mp hUV hx'U hx'V

private lemma hausdorffExponentials_of_irreducible (X : Type*) [TopologicalSpace X]
    [IrreducibleSpace X] : HausdorffExponentials X := by
  intro Y _ _
  refine ⟨⟨Prod.fst, continuous_fst⟩, fun Z _ f => ?_⟩
  obtain ⟨x₀⟩ := (inferInstance : IrreducibleSpace X).toNonempty
  refine ⟨⟨fun z => f (z, x₀), f.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    ?_, ?_⟩
  · intro z x
    change f (z, x₀) = f (z, x)
    exact const_on_irreducible (f.continuous.comp (continuous_const.prodMk continuous_id)) x₀ x
  · intro g hg
    ext z
    exact hg z x₀

private lemma irreducibleSpace_cocountable_real :
    @IrreducibleSpace ℝ (cocountable ℝ) := by
  letI : TopologicalSpace ℝ := cocountable ℝ
  have hpre : PreirreducibleSpace ℝ := by
    refine PreirreducibleSpace.of_forall_nonempty_inter fun U V hU hV hUne hVne => ?_
    have hUc : Uᶜ.Countable := hU.resolve_left hUne.ne_empty
    have hVc : Vᶜ.Countable := hV.resolve_left hVne.ne_empty
    have hUVc : (U ∩ V)ᶜ.Countable := by
      rw [Set.compl_inter]
      exact hUc.union hVc
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    rw [hEmpty, Set.compl_empty] at hUVc
    exact Cardinal.not_countable_real hUVc
  exact ⟨⟨0⟩⟩

private lemma not_coreCompact_cocountable_real :
    ¬ @CoreCompact ℝ (cocountable ℝ) := by
  letI : TopologicalSpace ℝ := cocountable ℝ
  intro hcc
  obtain ⟨V, hVopen, hV0, hVprop⟩ := hcc Set.univ isOpen_univ 0 trivial
  have hVne : V ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨0, hV0⟩
  have hVc : Vᶜ.Countable := hVopen.resolve_left hVne
  have hVinf : V.Infinite := by
    intro hVfin
    have hU : (Set.univ : Set ℝ).Countable := by
      rw [← Set.union_compl_self V]
      exact hVfin.countable.union hVc
    exact Cardinal.not_countable_real hU
  haveI : Infinite ↥V := hVinf.to_subtype
  let emb : ℕ ↪ ↥V := Infinite.natEmbedding ↥V
  let a : ℕ → ℝ := fun k => (emb k : ℝ)
  have ha_mem : ∀ k, a k ∈ V := fun k => (emb k).2
  have ha_inj : Function.Injective a := Subtype.coe_injective.comp emb.injective
  let W : ℕ → Set ℝ := fun n => (Set.range (fun k : {k : ℕ // n ≤ k} => a k))ᶜ
  have hWdir : Directed (· ⊆ ·) W := fun m n =>
    ⟨max m n,
      fun x hx ⟨⟨k, hk⟩, hkeq⟩ => hx ⟨⟨k, le_trans (le_max_left m n) hk⟩, hkeq⟩,
      fun x hx ⟨⟨k, hk⟩, hkeq⟩ => hx ⟨⟨k, le_trans (le_max_right m n) hk⟩, hkeq⟩⟩
  have hWopen : ∀ n, IsOpen (W n) := fun n => Or.inr (by
    change (W n)ᶜ.Countable
    rw [compl_compl]
    exact Set.countable_range _)
  have hWcover : Set.univ ⊆ ⋃ n, W n := by
    intro y _
    rw [Set.mem_iUnion]
    by_cases hy : ∃ k₀, a k₀ = y
    · obtain ⟨k₀, hk₀⟩ := hy
      refine ⟨k₀ + 1, fun ⟨⟨k, hk⟩, hkeq⟩ => ?_⟩
      have heqk : k = k₀ := ha_inj (hkeq.trans hk₀.symm)
      omega
    · exact ⟨0, fun ⟨⟨k, _⟩, hkeq⟩ => hy ⟨k, hkeq⟩⟩
  obtain ⟨n, hn⟩ := hVprop ℕ W hWdir hWopen hWcover
  exact hn (ha_mem n) ⟨⟨n, le_rfl⟩, rfl⟩

end OMA.Proof_mo_268857

theorem OMA.solution : type_of% @OMA.S_mo_268857.main := by
  refine ⟨fun X _ _ => OMA.Proof_mo_268857.hausdorffExponentials_of_irreducible X, ?_, ?_⟩
  · exact @OMA.Proof_mo_268857.hausdorffExponentials_of_irreducible ℝ
      (OMA.S_mo_268857.cocountable ℝ) OMA.Proof_mo_268857.irreducibleSpace_cocountable_real
  · exact OMA.Proof_mo_268857.not_coreCompact_cocountable_real
