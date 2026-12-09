import OMAStatements.S_arxiv_2112_01268
import Mathlib

namespace OMA.P_arxiv_2112_01268

noncomputable def avg {H V : Type} [Group H] [Fintype H] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ H V) (x : V) : V :=
  ((Fintype.card H : ℂ))⁻¹ • ∑ g : H, ρ g x

lemma avg_mem {H V : Type} [Group H] [Fintype H] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ H V) (x : V) : avg ρ x ∈ ρ.invariants := by
  rw [Representation.mem_invariants]
  intro h
  unfold avg
  rw [map_smul, map_sum]
  congr 1
  simp_rw [← Module.End.mul_apply, ← map_mul]
  exact Equiv.sum_comp (Equiv.mulLeft h) (fun g => ρ g x)

lemma avg_mem_of_inv {H V : Type} [Group H] [Fintype H] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ H V) (W' : Submodule ℂ V)
    (hW' : ∀ (g : H) (x : V), x ∈ W' → ρ g x ∈ W') (x : V) (hx : x ∈ W') :
    avg ρ x ∈ W' := by
  unfold avg
  exact W'.smul_mem _ (W'.sum_mem fun g _ => hW' g x hx)

lemma omega_avg {H V : Type} [Group H] [Fintype H] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ H V) (ω : LinearMap.BilinForm ℂ V)
    (hω : ∀ g x y, ω (ρ g x) (ρ g y) = ω x y) (u : V) (hu : u ∈ ρ.invariants) (x : V) :
    ω u (avg ρ x) = ω u x := by
  have key : ∀ g : H, ω u (ρ g x) = ω u x := by
    intro g
    calc ω u (ρ g x) = ω (ρ g u) (ρ g x) := by rw [hu g]
      _ = ω u x := hω g u x
  unfold avg
  rw [map_smul, map_sum]
  simp only [key, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
  have hc : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

theorem solution_main : type_of% @OMA.S_arxiv_2112_01268.main := by
  intro H V _ _ _ _ _ ρ ω halt hnd hinv U W
  have hsk : ∀ x y, ω x y = 0 → ω y x = 0 := fun x y h => by
    rw [← halt.neg_eq, h, neg_zero]
  have hU : ∀ n, avg ρ n ∈ U := fun n => avg_mem ρ n
  have hWdef : ∀ v, v ∈ W ↔ ∀ u ∈ U, ω u v = 0 := fun v => Iff.rfl
  -- elements of U orthogonal to U vanish
  have hUnd : ∀ v, v ∈ U → (∀ u ∈ U, ω v u = 0) → v = 0 := by
    intro v hv h
    apply hnd.1 v
    intro n
    rw [← omega_avg ρ ω hinv v hv n]
    exact h _ (hU n)
  have hUW : ∀ v, v ∈ U → v ∈ W → v = 0 := by
    intro v hv hw
    exact hUnd v hv fun u hu => hsk _ _ ((hWdef v).1 hw u hu)
  have hdiff : ∀ n, n - avg ρ n ∈ W := by
    intro n
    rw [hWdef]
    intro u hu
    rw [map_sub, omega_avg ρ ω hinv u hu n, sub_self]
  have hcompl : IsCompl U W := by
    constructor
    · rw [Submodule.disjoint_def]
      exact hUW
    · rw [codisjoint_iff, eq_top_iff]
      intro n _
      have : n = avg ρ n + (n - avg ρ n) := by abel
      rw [this]
      exact Submodule.add_mem_sup (hU n) (hdiff n)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hcompl, ?_, ?_⟩
  · intro m hm
    apply Subtype.ext
    exact hUnd m m.2 fun u hu => hm ⟨u, hu⟩
  · intro m hm
    apply Subtype.ext
    exact hUnd m m.2 fun u hu => hsk _ _ (hm ⟨u, hu⟩)
  · intro m hm
    apply Subtype.ext
    apply hnd.1 (m : V)
    intro n
    have e1 : ω m (avg ρ n) = 0 := hsk _ _ ((hWdef m).1 m.2 _ (hU n))
    have e2 : ω m (n - avg ρ n) = 0 := hm ⟨_, hdiff n⟩
    rw [map_sub, e1, sub_zero] at e2
    exact e2
  · intro m hm
    apply Subtype.ext
    apply hnd.1 (m : V)
    intro n
    have e1 : ω m (avg ρ n) = 0 := hsk _ _ ((hWdef m).1 m.2 _ (hU n))
    have e2 : ω m (n - avg ρ n) = 0 := hsk _ _ (hm ⟨_, hdiff n⟩)
    rw [map_sub, e1, sub_zero] at e2
    exact e2
  · intro g x hx
    rw [hWdef]
    intro u hu
    calc ω u (ρ g x) = ω (ρ g u) (ρ g x) := by rw [hu g]
      _ = ω u x := hinv g u x
      _ = 0 := (hWdef x).1 hx u hu
  · intro W' hc hW'
    have hle : W' ≤ W := by
      intro w hw
      have h1 : avg ρ w = 0 := by
        have hd := hc.1
        rw [Submodule.disjoint_def] at hd
        exact hd _ (hU w) (avg_mem_of_inv ρ W' hW' w hw)
      rw [hWdef]
      intro u hu
      rw [← omega_avg ρ ω hinv u hu w, h1, map_zero]
    apply le_antisymm hle
    intro v hv
    have htop : v ∈ U ⊔ W' := by
      rw [hc.2.eq_top]
      exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 htop
    have haW : a ∈ W := by
      have : a = v - b := by rw [← hab]; abel
      rw [this]
      exact W.sub_mem hv (hle hb)
    have ha0 : a = 0 := hUW a ha haW
    rw [← hab, ha0, zero_add]
    exact hb

end OMA.P_arxiv_2112_01268

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_01268.main :=
  OMA.P_arxiv_2112_01268.solution_main
