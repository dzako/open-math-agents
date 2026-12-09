import OMAStatements.S_mo_181754
import Mathlib

namespace P181754

universe u v w

section
variable {k : Type u} [Field k] {G : Type v} [Group G] (N : Subgroup G) [hN : N.Normal]
  {V : Type w} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  (ρ : Representation k G V)

/-- `N`-stable subspaces. -/
def Stable (U : Submodule k V) : Prop := ∀ n ∈ N, ∀ v ∈ U, ρ n v ∈ U

lemma rho_inv_apply (g : G) (x : V) : ρ g⁻¹ (ρ g x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

lemma rho_injective (g : G) : Function.Injective (ρ g) := fun x y h => by
  have := congrArg (ρ g⁻¹) h
  rwa [rho_inv_apply, rho_inv_apply] at this

lemma stable_map {U : Submodule k V} (hU : Stable N ρ U) (g : G) :
    Stable N ρ (U.map (ρ g)) := by
  intro n hn v hv
  obtain ⟨u, hu, rfl⟩ := hv
  have hc : g⁻¹ * n * g ∈ N := by
    have := hN.conj_mem n hn g⁻¹
    simpa using this
  refine ⟨ρ (g⁻¹ * n * g) u, hU _ hc u hu, ?_⟩
  rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
  congr 2
  group

lemma finrank_map_rho (U : Submodule k V) (g : G) :
    Module.finrank k (U.map (ρ g)) = Module.finrank k U :=
  (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (rho_injective ρ g) U)).symm

lemma stable_inf {U U' : Submodule k V} (h : Stable N ρ U) (h' : Stable N ρ U') :
    Stable N ρ (U ⊓ U') := fun n hn v hv => ⟨h n hn v hv.1, h' n hn v hv.2⟩

lemma stable_sup {U U' : Submodule k V} (h : Stable N ρ U) (h' : Stable N ρ U') :
    Stable N ρ (U ⊔ U') := by
  intro n hn v hv
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  rw [map_add]
  exact Submodule.add_mem_sup (h n hn a ha) (h' n hn b hb)

lemma stable_bot : Stable N ρ (⊥ : Submodule k V) := by
  intro n _ v hv
  rw [Submodule.mem_bot] at hv ⊢
  rw [hv, map_zero]

end

theorem clifford (k : Type u) [Field k] (G : Type v) [Group G] (N : Subgroup G) [hN : N.Normal]
    (V : Type w) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) (hirr : ρ.IsIrreducible) :
    ∃ (n : ℕ) (W : Fin n → Subrepresentation (ρ.comp N.subtype)),
      DirectSum.IsInternal (fun i => (W i).toSubmodule) ∧
      (∀ i, (W i).toRepresentation.IsIrreducible) ∧
      ∀ i j, Module.finrank k (W i).toSubmodule = Module.finrank k (W j).toSubmodule := by
  classical
  -- V is nontrivial
  have htop : (⊤ : Submodule k V) ≠ ⊥ := by
    intro h
    apply (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤)
    apply Subrepresentation.toSubmodule_injective
    exact h.symm
  -- minimal stable nonzero subspace
  have hP : ∃ d, ∃ U : Submodule k V, Stable N ρ U ∧ U ≠ ⊥ ∧ Module.finrank k U = d :=
    ⟨_, ⊤, fun n _ v _ => Submodule.mem_top, htop, rfl⟩
  set d := Nat.find hP with hd
  obtain ⟨W0, hW0s, hW0b, hW0d⟩ := Nat.find_spec hP
  have hmin : ∀ U : Submodule k V, Stable N ρ U → U ≠ ⊥ → d ≤ Module.finrank k U :=
    fun U hs hb => Nat.find_min' hP ⟨U, hs, hb, rfl⟩
  have atom : ∀ U U' : Submodule k V, Stable N ρ U → Module.finrank k U = d →
      Stable N ρ U' → U' ≤ U → U' = ⊥ ∨ U' = U := by
    intro U U' _ hUd hs' hle
    by_cases hb : U' = ⊥
    · exact Or.inl hb
    · right
      apply Submodule.eq_of_le_of_finrank_eq hle
      have h1 := hmin U' hs' hb
      have h2 := Submodule.finrank_mono hle
      omega
  -- translates
  let f : G → Submodule k V := fun g => W0.map (ρ g)
  have hfs : ∀ g, Stable N ρ (f g) := fun g => stable_map N ρ hW0s g
  have hfd : ∀ g, Module.finrank k (f g) = d := fun g => by
    simp only [f]; rw [finrank_map_rho, hW0d]
  have hfb : ∀ g, f g ≠ ⊥ := by
    intro g h
    have := hfd g
    rw [h, finrank_bot] at this
    have h0 : 0 < Module.finrank k W0 :=
      Module.finrank_pos_iff.2 (Submodule.nontrivial_iff_ne_bot.2 hW0b)
    omega
  -- the sum of translates is everything
  have hsum : (⨆ g, f g) = ⊤ := by
    let S : Subrepresentation ρ := ⟨⨆ g, f g, by
      intro h v hv
      induction hv using Submodule.iSup_induction' with
      | mem g x hx =>
        obtain ⟨u, hu, rfl⟩ := hx
        apply Submodule.mem_iSup_of_mem (h * g)
        refine ⟨u, hu, ?_⟩
        rw [map_mul, Module.End.mul_apply]
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy⟩
    rcases hirr.eq_bot_or_eq_top S with h | h
    · exfalso
      have h1 : f 1 ≤ ⨆ g, f g := le_iSup f 1
      have h2 : (⨆ g, f g) = ⊥ := congrArg Subrepresentation.toSubmodule h
      rw [h2, le_bot_iff] at h1
      exact hfb 1 h1
    · exact congrArg Subrepresentation.toSubmodule h
  -- a maximal independent family of translates
  let Q : ℕ → Prop := fun m => ∃ s : Finset G, s.SupIndep f ∧ Module.finrank k ↥(s.sup f) = m
  have hQ0 : Q 0 := ⟨∅, Finset.supIndep_empty _, by simp⟩
  set m := Nat.findGreatest Q (Module.finrank k V) with hm
  obtain ⟨s, hsi, hsm⟩ : Q m := Nat.findGreatest_spec (Nat.zero_le _) hQ0
  have hstab : Stable N ρ (s.sup f) := by
    apply Finset.sup_induction (p := Stable N ρ)
    · exact stable_bot N ρ
    · intro a ha b hb; exact stable_sup N ρ ha hb
    · intro g _; exact hfs g
  have hfull : s.sup f = ⊤ := by
    by_contra hne
    have : ∃ g, ¬ f g ≤ s.sup f := by
      by_contra hc
      push Not at hc
      apply hne
      rw [eq_top_iff, ← hsum]
      exact iSup_le hc
    obtain ⟨g, hg⟩ := this
    have hdis : Disjoint (f g) (s.sup f) := by
      rw [disjoint_iff]
      rcases atom (f g) (f g ⊓ s.sup f) (hfs g) (hfd g) (stable_inf N ρ (hfs g) hstab)
          inf_le_left with h | h
      · exact h
      · exfalso; apply hg; rw [← h]; exact inf_le_right
    have hgs : g ∉ s := fun hgs => hg (Finset.le_sup hgs)
    have hins : (insert g s).SupIndep f := hsi.insert hdis
    have hfr : Module.finrank k ↥((insert g s).sup f) = d + m := by
      rw [Finset.sup_insert]
      have := Submodule.finrank_sup_add_finrank_inf_eq (f g) (s.sup f)
      rw [disjoint_iff.1 hdis, finrank_bot, hfd g, hsm] at this
      omega
    have hle : d + m ≤ m := by
      apply Nat.le_findGreatest
      · rw [← hfr]; exact Submodule.finrank_le _
      · exact ⟨insert g s, hins, hfr⟩
    have h0 : 0 < d := by
      rw [← hfd 1]
      exact Module.finrank_pos_iff.2 (Submodule.nontrivial_iff_ne_bot.2 (hfb 1))
    omega
  -- index by Fin n
  set n := s.card
  let e : s ≃ Fin n := s.equivFin
  let Wsub : Fin n → Submodule k V := fun i => f (e.symm i).1
  have hWs : ∀ i, Stable N ρ (Wsub i) := fun i => hfs _
  let W : Fin n → Subrepresentation (ρ.comp N.subtype) := fun i =>
    ⟨Wsub i, fun x v hv => hWs i x.1 x.2 v hv⟩
  refine ⟨n, W, ?_, ?_, ?_⟩
  · apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · have h1 : iSupIndep (f ∘ ((↑) : s → G)) := hsi.independent
      exact h1.comp e.symm.injective
    · rw [eq_top_iff, ← hfull]
      apply Finset.sup_le
      intro g hg
      exact le_iSup_of_le (e ⟨g, hg⟩) (by simp [W, Wsub])
  · intro i
    have hWb : Wsub i ≠ ⊥ := hfb _
    haveI : Nontrivial (Wsub i) := Submodule.nontrivial_iff_ne_bot.2 hWb
    refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := ?_ }
    · intro h
      have h2 := congrArg Subrepresentation.toSubmodule h
      exact (bot_ne_top : (⊥ : Submodule k (Wsub i)) ≠ ⊤) h2
    · intro X
      let U' : Submodule k V := X.toSubmodule.map (Wsub i).subtype
      have hU's : Stable N ρ U' := by
        intro x hx v hv
        obtain ⟨y, hy, rfl⟩ := hv
        refine ⟨(W i).toRepresentation ⟨x, hx⟩ y, X.apply_mem_toSubmodule ⟨x, hx⟩ hy, ?_⟩
        rfl
      have hle : U' ≤ Wsub i := by
        intro x hx
        obtain ⟨y, _, rfl⟩ := hx
        exact y.2
      rcases atom (Wsub i) U' (hWs i) (hfd _) hU's hle with h | h
      · left
        apply Subrepresentation.toSubmodule_injective
        show X.toSubmodule = ⊥
        have : X.toSubmodule.map (Wsub i).subtype = (⊥ : Submodule k (Wsub i)).map (Wsub i).subtype := by
          rw [Submodule.map_bot]; exact h
        exact Submodule.map_injective_of_injective (Wsub i).injective_subtype this
      · right
        apply Subrepresentation.toSubmodule_injective
        show X.toSubmodule = ⊤
        have : X.toSubmodule.map (Wsub i).subtype = (⊤ : Submodule k (Wsub i)).map (Wsub i).subtype := by
          rw [Submodule.map_subtype_top]; exact h
        exact Submodule.map_injective_of_injective (Wsub i).injective_subtype this
  · intro i j
    show Module.finrank k (Wsub i) = Module.finrank k (Wsub j)
    rw [hfd, hfd]

end P181754

theorem OMA.solution : type_of% @OMA.S_mo_181754.main := by
  intro k _ G _ N _ V _ _ _ ρ hirr
  exact P181754.clifford k G N V ρ hirr
