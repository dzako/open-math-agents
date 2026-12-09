import OMAStatements.S_mo_454325
import Mathlib
open OMA.S_mo_454325 in
def PF_454325 {X : Type} (G : GTop X) (T : Set (Set X)) (U : Set X) (F : Set (Set X)) : Prop :=
  F ⊆ G.adm ∧ U ∈ F ∧ (∀ A ∈ F, ∀ W ∈ G.adm, A ⊆ W → W ∈ F) ∧
    (∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F) ∧ Disjoint F T

open OMA.S_mo_454325 in
theorem chain_454325 {X : Type} (G : GTop X) (T : Set (Set X)) (U : Set X) :
    ∀ c ⊆ {F | PF_454325 G T U F}, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ {F | PF_454325 G T U F}, ∀ s ∈ c, s ⊆ ub := by
  intro c hc hch hne
  refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
  obtain ⟨F0, hF0⟩ := hne
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro A ⟨F, hF, hA⟩
    exact (hc hF).1 hA
  · exact ⟨F0, hF0, (hc hF0).2.1⟩
  · rintro A ⟨F, hF, hA⟩ W hW hAW
    exact ⟨F, hF, (hc hF).2.2.1 A hA W hW hAW⟩
  · rintro A ⟨F1, hF1, hA⟩ B ⟨F2, hF2, hB⟩
    rcases hch.total hF1 hF2 with h | h
    · exact ⟨F2, hF2, (hc hF2).2.2.2.1 A (h hA) B hB⟩
    · exact ⟨F1, hF1, (hc hF1).2.2.2.1 A hA B (h hB)⟩
  · rw [Set.disjoint_sUnion_left]
    intro F hF
    exact (hc hF).2.2.2.2

open OMA.S_mo_454325 in
theorem ext_454325 {X : Type} (G : GTop X) (T : Set (Set X)) (hT : G.IsClosedSieve T)
    (U : Set X) (M : Set (Set X)) (hM : PF_454325 G T U M)
    (hmax : ∀ F, PF_454325 G T U F → M ⊆ F → F ⊆ M)
    (W : Set X) (hW : W ∈ G.adm) (hWM : W ∉ M) : ∃ Z ∈ M, Z ∩ W ∈ T := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hMa, hUM, hMup, hMint, hMT⟩ := hM
  let MW : Set (Set X) := {Y | Y ∈ G.adm ∧ ∃ Z ∈ M, Z ∩ W ⊆ Y}
  have hP : PF_454325 G T U MW := by
    refine ⟨fun Y hY => hY.1, ⟨hMa hUM, U, hUM, Set.inter_subset_left⟩, ?_, ?_, ?_⟩
    · rintro A ⟨_, Z, hZ, hZA⟩ Y hY hAY
      exact ⟨hY, Z, hZ, hZA.trans hAY⟩
    · rintro A ⟨hA, Z1, hZ1, h1⟩ B ⟨hB, Z2, hZ2, h2⟩
      refine ⟨G.inter_mem A B hA hB, Z1 ∩ Z2, hMint Z1 hZ1 Z2 hZ2, ?_⟩
      intro x hx
      exact ⟨h1 ⟨hx.1.1, hx.2⟩, h2 ⟨hx.1.2, hx.2⟩⟩
    · rw [Set.disjoint_left]
      rintro Y ⟨hY, Z, hZ, hZY⟩ hYT
      have : Z ∩ W ∈ T := hT.2.1 Y hYT (Z ∩ W) (G.inter_mem Z W (hMa hZ) hW) hZY
      exact hcon Z hZ this
  have hsub : M ⊆ MW := fun Y hY => ⟨hMa hY, Y, hY, Set.inter_subset_left⟩
  have := hmax MW hP hsub
  exact hWM (this ⟨hW, U, hUM, Set.inter_subset_right⟩)

open OMA.S_mo_454325 in
theorem fin_454325 {X : Type} (G : GTop X) (T : Set (Set X)) (hT : G.IsClosedSieve T)
    (M : Set (Set X)) (hMa : M ⊆ G.adm) (hMint : ∀ A ∈ M, ∀ B ∈ M, A ∩ B ∈ M)
    (V : Set X) (hV : V ∈ M) (C : Set (Set X)) (hC : C ⊆ G.adm)
    (h : ∀ W ∈ C, ∃ Z ∈ M, Z ∩ W ∈ T) :
    ∀ D : Finset (Set X), ↑D ⊆ C → ∃ Z ∈ M, Z ⊆ V ∧ ∀ W ∈ D, Z ∩ W ∈ T := by
  intro D
  induction D using Finset.induction_on with
  | empty => intro _; exact ⟨V, hV, le_rfl, by simp⟩
  | insert W D _ ih =>
    intro hD
    simp only [Finset.coe_insert, Set.insert_subset_iff] at hD
    obtain ⟨Z, hZ, hZV, hZD⟩ := ih hD.2
    obtain ⟨Z', hZ', hZ'W⟩ := h W hD.1
    refine ⟨Z ∩ Z', hMint Z hZ Z' hZ', Set.inter_subset_left.trans hZV, ?_⟩
    intro W' hW'
    have hadm : Z ∩ Z' ∩ W' ∈ G.adm := by
      rcases Finset.mem_insert.1 hW' with rfl | hW'
      · exact G.inter_mem _ _ (hMa (hMint Z hZ Z' hZ')) (hC hD.1)
      · exact G.inter_mem _ _ (hMa (hMint Z hZ Z' hZ')) (hC (hD.2 hW'))
    rcases Finset.mem_insert.1 hW' with rfl | hW'
    · exact hT.2.1 _ hZ'W _ hadm (fun x hx => ⟨hx.1.2, hx.2⟩)
    · exact hT.2.1 _ (hZD W' hW') _ hadm (fun x hx => ⟨hx.1.1, hx.2⟩)

open OMA.S_mo_454325 in
theorem OMA.solution : type_of% @OMA.S_mo_454325.main := by
  intro X G hfin S T hS hT hST
  obtain ⟨U, hUS, hUT⟩ := Set.not_subset.1 hST
  have hUa : U ∈ G.adm := hS.1 hUS
  have h0 : PF_454325 G T U {W | W ∈ G.adm ∧ U ⊆ W} := by
    refine ⟨fun W hW => hW.1, ⟨hUa, le_rfl⟩, ?_, ?_, ?_⟩
    · rintro A ⟨_, hA⟩ W hW hAW
      exact ⟨hW, hA.trans hAW⟩
    · rintro A ⟨hA, hUA⟩ B ⟨hB, hUB⟩
      exact ⟨G.inter_mem A B hA hB, Set.subset_inter hUA hUB⟩
    · rw [Set.disjoint_left]
      rintro W ⟨_, hUW⟩ hWT
      exact hUT (hT.2.1 W hWT U hUa hUW)
  obtain ⟨M, -, hM⟩ := zorn_subset_nonempty {F | PF_454325 G T U F}
    (chain_454325 G T U) _ h0
  have hMP : PF_454325 G T U M := hM.1
  have hmax : ∀ F, PF_454325 G T U F → M ⊆ F → F ⊆ M := fun F hF hMF => hM.2 hF hMF
  obtain ⟨hMa, hUM, hMup, hMint, hMT⟩ := hMP
  refine ⟨M, ⟨hMa, ⟨U, hUM⟩, hMup, hMint, ?_⟩, ⟨U, hUS, hUM⟩, hMT⟩
  intro V C hV hcov
  by_contra hcon
  push Not at hcon
  have hCa : C ⊆ G.adm := G.cov_sub V C hcov
  have h : ∀ W ∈ C, ∃ Z ∈ M, Z ∩ W ∈ T := fun W hW =>
    ext_454325 G T hT U M hM.1 hmax W (hCa hW) (hcon W hW)
  have hCf := hfin V C hcov
  obtain ⟨Z, hZ, hZV, hZC⟩ := fin_454325 G T hT M hMa hMint V hV C hCa h hCf.toFinset
    (by simp)
  have hcovZ := G.cov_pullback V Z C hcov (hMa hZ) hZV
  have hZT : Z ∈ T := by
    apply hT.2.2 Z _ hcovZ
    rintro _ ⟨W, hW, rfl⟩
    exact hZC W (by simpa using hW)
  exact Set.disjoint_left.1 hMT hZ hZT
