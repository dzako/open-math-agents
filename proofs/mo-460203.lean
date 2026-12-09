import OMAStatements.S_mo_460203
import Mathlib

/-!
# Proof of mo-460203: Kreisel-Putnam and Mints rule have no natural transformation in finite sets

We refute both `KPNatural η` and `MintsNatural η`:
1. For Kreisel-Putnam, naturality in `b` and `c` from empty types `(a, b, c) = (0, 1, 0)` and
   `(0, 0, 1)` forces `η 0 1 1` to send constant `inl 0` to `inl _` and constant `inr 0` to
   `inr _`. Pushing forward along `Fin 0 → Fin 1` collapses `Fin 1 → Fin 0` to the empty type,
   identifying the two inputs and yielding `inl _ = inr _`.
2. For the Mints rule, naturality in `c` from `(1, 1, 0)` forces `η 1 1 1 (fun _ => inl 0)` into
   the left summand, while covariant naturality in `a` from `(0, 1, 1)` along `Fin 0 → Fin 1`
   forces `η 1 1 1 (fun _ => inr 0)` into the right summand. Contravariant naturality in `b` along
   `Fin 0 → Fin 1` pulls both back to the unique function out of the empty type `Fin 1 → Fin 0`,
   yielding `inl _ = inr _`.
-/

namespace OMA.P_mo_460203

open OMA.S_mo_460203

theorem not_kpNatural (η : KPType) (hη : KPNatural η) : False := by
  rcases hη with ⟨ha, hb, hc⟩
  let gL0 : (Fin 0 → Fin 0) → Fin 1 ⊕ Fin 0 := fun _ => Sum.inl 0
  have hk1 : ∃ k1, η 0 1 0 gL0 = Sum.inl k1 := by
    cases h : η 0 1 0 gL0 with
    | inl k1 => exact ⟨k1, rfl⟩
    | inr k0 => exact (k0 Fin.elim0).elim0
  rcases hk1 with ⟨k1, hk1⟩
  have hL : η 0 1 1 (fun _ => Sum.inl 0) = Sum.inl k1 := by
    have hc1 := hc 0 1 0 1 Fin.elim0 gL0
    rw [hk1] at hc1
    exact hc1
  let g0R : (Fin 0 → Fin 0) → Fin 0 ⊕ Fin 1 := fun _ => Sum.inr 0
  have hk2 : ∃ k2, η 0 0 1 g0R = Sum.inr k2 := by
    cases h : η 0 0 1 g0R with
    | inl k0 => exact (k0 Fin.elim0).elim0
    | inr k2 => exact ⟨k2, rfl⟩
  rcases hk2 with ⟨k2, hk2⟩
  have hR : η 0 1 1 (fun _ => Sum.inr 0) = Sum.inr k2 := by
    have hb1 := hb 0 0 1 1 Fin.elim0 g0R
    rw [hk2] at hb1
    exact hb1
  have haL := ha 0 1 1 1 Fin.elim0 (fun _ => Sum.inl 0)
  have haR := ha 0 1 1 1 Fin.elim0 (fun _ => Sum.inr 0)
  rw [hL] at haL
  rw [hR] at haR
  have heq : (fun h : Fin 1 → Fin 0 => Sum.inl (0 : Fin 1)) =
      (fun h : Fin 1 → Fin 0 => Sum.inr (0 : Fin 1)) := by
    funext h
    exact (h 0).elim0
  have hcon := haL.symm.trans (congrArg (η 1 1 1) heq |>.trans haR)
  cases hcon

theorem not_mintsNatural (η : MintsType) (hη : MintsNatural η) : False := by
  rcases hη with ⟨ha, hb, hc⟩
  let gL0 : (Fin 1 → Fin 1) → Fin 1 ⊕ Fin 0 := fun _ => Sum.inl 0
  have hk1 : ∃ k1, η 1 1 0 gL0 = Sum.inl k1 := by
    cases h : η 1 1 0 gL0 with
    | inl k1 => exact ⟨k1, rfl⟩
    | inr k0 => exact (k0 id).elim0
  rcases hk1 with ⟨k1, hk1⟩
  have hL : η 1 1 1 (fun _ => Sum.inl 0) = Sum.inl k1 := by
    have hc1 := hc 1 1 0 1 Fin.elim0 gL0
    rw [hk1] at hc1
    exact hc1
  let g0R : (Fin 0 → Fin 1) → Fin 0 ⊕ Fin 1 := fun _ => Sum.inr 0
  have hk2 : ∃ k2, η 0 1 1 g0R = Sum.inr k2 := by
    cases h : η 0 1 1 g0R with
    | inl k0 => exact (k0 Fin.elim0).elim0
    | inr k2 => exact ⟨k2, rfl⟩
  rcases hk2 with ⟨k2, hk2⟩
  have hR : η 1 1 1 (fun _ => Sum.inr 0) = Sum.inr (fun h => k2 (h ∘ Fin.elim0)) := by
    have ha1 := ha 0 1 1 1 Fin.elim0 g0R
    rw [hk2] at ha1
    exact ha1
  have hbL := hb 1 0 1 1 Fin.elim0 (fun _ => Sum.inl 0)
  have hbR := hb 1 0 1 1 Fin.elim0 (fun _ => Sum.inr 0)
  rw [hL] at hbL
  rw [hR] at hbR
  have heq : (fun h : Fin 1 → Fin 0 => Sum.inl (0 : Fin 1)) =
      (fun h : Fin 1 → Fin 0 => Sum.inr (0 : Fin 1)) := by
    funext h
    exact (h 0).elim0
  have hcon := hbL.symm.trans (congrArg (η 1 0 1) heq |>.trans hbR)
  cases hcon

end OMA.P_mo_460203

theorem OMA.solution : type_of% @OMA.S_mo_460203.main :=
  ⟨OMA.P_mo_460203.not_kpNatural, OMA.P_mo_460203.not_mintsNatural⟩
