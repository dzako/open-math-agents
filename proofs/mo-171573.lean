import OMAStatements.S_mo_171573
import Mathlib

namespace H171573

open OMA.S_mo_171573

universe u

variable (k : Type u) [Field k]

theorem rep_to_shift (f : ℤ → k) (hf : RepFun k f) : ShiftFinite k f := by
  obtain ⟨V, _, _, _, r, v, l, h0, hadd, hfv⟩ := hf
  let Φ : V →ₗ[k] (ℤ → k) :=
    { toFun := fun w n => l (r n w)
      map_add' := by intro a b; funext n; simp
      map_smul' := by intro c a; funext n; simp }
  refine ⟨LinearMap.range Φ, inferInstance, ⟨v, ?_⟩, ?_⟩
  · funext n; exact (hfv n).symm
  · rintro g ⟨w, rfl⟩ a
    refine ⟨r a w, ?_⟩
    funext n
    show l (r n (r a w)) = l (r (n + a) w)
    rw [hadd]
    rfl

theorem shift_to_rep (f : ℤ → k) (hf : ShiftFinite k f) : RepFun k f := by
  obtain ⟨W, hW, hfW, hsh⟩ := hf
  let r : ℤ → W →ₗ[k] W := fun a =>
    { toFun := fun g => ⟨fun n => g.1 (n + a), hsh g.1 g.2 a⟩
      map_add' := by intro g h; rfl
      map_smul' := by intro c g; rfl }
  let l : W →ₗ[k] k :=
    { toFun := fun g => g.1 0
      map_add' := by intro g h; rfl
      map_smul' := by intro c g; rfl }
  refine ⟨W, inferInstance, inferInstance, hW, r, ⟨f, hfW⟩, l, ?_, ?_, ?_⟩
  · apply LinearMap.ext; intro g
    apply Subtype.ext; funext n
    simp [r]
  · intro a b
    apply LinearMap.ext; intro g
    apply Subtype.ext; funext n
    show g.1 (n + (a + b)) = g.1 (n + a + b)
    rw [add_assoc]
  · intro n
    simp [l, r]

theorem shiftFinite_add (f g : ℤ → k) (hf : ShiftFinite k f) (hg : ShiftFinite k g) :
    ShiftFinite k (f + g) := by
  obtain ⟨W1, h1, hf1, s1⟩ := hf
  obtain ⟨W2, h2, hg2, s2⟩ := hg
  refine ⟨W1 ⊔ W2, inferInstance, Submodule.add_mem_sup hf1 hg2, ?_⟩
  intro x hx a
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  have : (fun n => (y + z) (n + a)) = (fun n => y (n + a)) + (fun n => z (n + a)) := rfl
  rw [this]
  exact Submodule.add_mem_sup (s1 y hy a) (s2 z hz a)

theorem shiftFinite_mul (f g : ℤ → k) (hf : ShiftFinite k f) (hg : ShiftFinite k g) :
    ShiftFinite k (f * g) := by
  obtain ⟨W1, h1, hf1, s1⟩ := hf
  obtain ⟨W2, h2, hg2, s2⟩ := hg
  have hfg : (W1 * W2).FG :=
    ((Submodule.fg_iff_finiteDimensional W1).mpr h1).mul
      ((Submodule.fg_iff_finiteDimensional W2).mpr h2)
  refine ⟨W1 * W2, (Submodule.fg_iff_finiteDimensional _).mp hfg,
    Submodule.mul_mem_mul hf1 hg2, ?_⟩
  intro x hx a
  refine Submodule.mul_induction_on (C := fun x => (fun n => x (n + a)) ∈ W1 * W2) hx ?_ ?_
  · intro m hm n hn
    have : (fun i => (m * n) (i + a)) = (fun i => m (i + a)) * (fun i => n (i + a)) := rfl
    rw [this]
    exact Submodule.mul_mem_mul (s1 m hm a) (s2 n hn a)
  · intro x y hx hy
    have : (fun i => (x + y) (i + a)) = (fun i => x (i + a)) + (fun i => y (i + a)) := rfl
    rw [this]
    exact Submodule.add_mem _ hx hy

theorem shiftFinite_const (c : k) : ShiftFinite k (fun _ => c) := by
  refine ⟨Submodule.span k {(1 : ℤ → k)}, FiniteDimensional.span_singleton k _, ?_, ?_⟩
  · rw [Submodule.mem_span_singleton]
    exact ⟨c, by funext n; simp⟩
  · intro g hg a
    rw [Submodule.mem_span_singleton] at hg ⊢
    obtain ⟨d, rfl⟩ := hg
    exact ⟨d, by funext n; simp⟩

theorem main_proof : (∀ f, RepFun k f ↔ ShiftFinite k f) ∧
    (∃ A : Subalgebra k (ℤ → k), ∀ f, f ∈ A ↔ RepFun k f) ∧
    (∀ f, RepFun k f → RepFun k (fun n => f (-n))) ∧
    (∀ f, RepFun k f → ∃ (d : ℕ) (p q : Fin d → ℤ → k), (∀ i, RepFun k (p i) ∧ RepFun k (q i)) ∧
      ∀ a b, f (a + b) = ∑ i, p i a * q i b) := by
  refine ⟨fun f => ⟨rep_to_shift k f, shift_to_rep k f⟩, ?_, ?_, ?_⟩
  · let A : Subalgebra k (ℤ → k) :=
      { carrier := {f | ShiftFinite k f}
        mul_mem' := fun {a b} ha hb => shiftFinite_mul k a b ha hb
        add_mem' := fun {a b} ha hb => shiftFinite_add k a b ha hb
        algebraMap_mem' := fun c => shiftFinite_const k c }
    refine ⟨A, fun f => ⟨fun hf => shift_to_rep k f hf, fun hf => rep_to_shift k f hf⟩⟩
  · intro f hf
    obtain ⟨V, i1, i2, i3, r, v, l, h0, hadd, hfv⟩ := hf
    refine ⟨V, i1, i2, i3, fun a => r (-a), v, l, ?_, ?_, ?_⟩
    · simpa using h0
    · intro a b
      show r (-(a + b)) = r (-a) ∘ₗ r (-b)
      rw [neg_add]; exact hadd _ _
    · intro n; exact hfv (-n)
  · intro f hf
    obtain ⟨V, i1, i2, i3, r, v, l, h0, hadd, hfv⟩ := hf
    let B := Module.finBasis k V
    refine ⟨Module.finrank k V, fun i a => l (r a (B i)), fun i b => B.coord i (r b v), ?_, ?_⟩
    · intro i
      exact ⟨⟨V, i1, i2, i3, r, B i, l, h0, hadd, fun n => rfl⟩,
        ⟨V, i1, i2, i3, r, v, B.coord i, h0, hadd, fun n => rfl⟩⟩
    · intro a b
      rw [hfv, hadd, LinearMap.comp_apply]
      conv_lhs => rw [← B.sum_repr (r b v)]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_smul, map_smul, smul_eq_mul, mul_comm]
      rfl

end H171573

theorem OMA.solution : type_of% @OMA.S_mo_171573.main := fun k _ => H171573.main_proof k
