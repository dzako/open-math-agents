import OMAStatements.S_mo_269516
import Mathlib

/-!
# Proof of primality of `w - x^2` in `ℂ[x][w]/(w^2 - x^4 - x)` (`mo-269516`)

Let `w = AdjoinRoot.root P` and `x = AdjoinRoot.of P X`. From `w^2 = x^4 + x` we
have `(w - x^2) * (w + x^2) = x`, so `Ideal.span {w - x^2} = Ideal.span {x, w}`.
Evaluating at `(x, w) = (1, √2)` shows `w - x^2 ≠ 0`, and evaluating at
`(x, w) = (0, 0)` gives a ring homomorphism `AdjoinRoot P →+* ℂ` whose kernel
equals `Ideal.span {x, w} = Ideal.span {w - x^2}`, whence `Ideal.span {w - x^2}`
is prime and `Prime (w - x^2)`.
-/

namespace OMA.P_mo_269516

open OMA.S_mo_269516
open Polynomial

private noncomputable def w : AdjoinRoot P := AdjoinRoot.root P
private noncomputable def x : AdjoinRoot P := AdjoinRoot.of P X
private noncomputable def pi : AdjoinRoot P := w - AdjoinRoot.of P (X ^ 2)

private lemma w_sq_eq : w ^ 2 = x ^ 4 + x := by
  have hev : P.eval₂ (AdjoinRoot.of P) w = 0 := AdjoinRoot.eval₂_root P
  dsimp [P] at hev
  rw [eval₂_sub, eval₂_X_pow, eval₂_C] at hev
  have h1 : w ^ 2 = AdjoinRoot.of P (X ^ 4 + X) := sub_eq_zero.mp hev
  rw [h1, map_add, map_pow]
  rfl

private lemma pi_eq_sub_sq : pi = w - x ^ 2 := by
  dsimp [pi, w, x]
  rw [map_pow]

private lemma span_eq :
    Ideal.span {pi} = Ideal.span {x, w} := by
  rw [pi_eq_sub_sq]
  apply le_antisymm
  · rw [Ideal.span_le]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    have hx : x ∈ Ideal.span ({x, w} : Set (AdjoinRoot P)) :=
      Ideal.subset_span (Set.mem_insert x {w})
    have hw : w ∈ Ideal.span ({x, w} : Set (AdjoinRoot P)) :=
      Ideal.subset_span (Set.mem_insert_of_mem x rfl)
    have hx2 : x ^ 2 ∈ Ideal.span ({x, w} : Set (AdjoinRoot P)) := by
      rw [sq]
      exact Ideal.mul_mem_right x _ hx
    exact Ideal.sub_mem _ hw hx2
  · rw [Ideal.span_le]
    intro z hz
    let I : Ideal (AdjoinRoot P) := Ideal.span {w - x ^ 2}
    have hmul : (w - x ^ 2) * (w + x ^ 2) = x := by
      calc
        (w - x ^ 2) * (w + x ^ 2) = w ^ 2 - (x ^ 2) ^ 2 := by ring
        _ = (x ^ 4 + x) - x ^ 4 := by rw [w_sq_eq]; ring
        _ = x := by ring
    have hx : x ∈ I := by
      change x ∈ Ideal.span ({w - x ^ 2} : Set (AdjoinRoot P))
      rw [Ideal.mem_span_singleton]
      exact ⟨w + x ^ 2, hmul.symm⟩
    rcases hz with rfl | rfl
    · exact hx
    · have hpi : w - x ^ 2 ∈ I := Ideal.subset_span rfl
      have hx2 : x ^ 2 ∈ I := by
        rw [sq]
        exact I.mul_mem_right x hx
      have hadd : (w - x ^ 2) + x ^ 2 ∈ I := I.add_mem hpi hx2
      rwa [sub_add_cancel] at hadd

private lemma pi_ne_zero : pi ≠ 0 := by
  have hev : P.eval₂ (Polynomial.evalRingHom (-1 : ℂ)) (0 : ℂ) = 0 := by
    dsimp [P]
    rw [eval₂_sub, eval₂_X_pow, eval₂_C]
    simp only [coe_evalRingHom, eval_add, eval_pow, eval_X]
    norm_num
  intro hzero
  have hval := congr_arg
    (AdjoinRoot.lift (Polynomial.evalRingHom (-1 : ℂ)) (0 : ℂ) hev) hzero
  rw [map_zero, pi_eq_sub_sq, map_sub, map_pow] at hval
  have hliftw :
      AdjoinRoot.lift (Polynomial.evalRingHom (-1 : ℂ)) (0 : ℂ) hev w = 0 := by
    dsimp [w]
    exact AdjoinRoot.lift_root hev
  have hliftofx :
      AdjoinRoot.lift (Polynomial.evalRingHom (-1 : ℂ)) (0 : ℂ) hev x = -1 := by
    dsimp [x]
    rw [AdjoinRoot.lift_of]
    simp
  rw [hliftw, hliftofx] at hval
  norm_num at hval

private lemma solve_main :
    Prime (AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)) ∧
      Ideal.span {AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)} =
        Ideal.span {AdjoinRoot.of P X, AdjoinRoot.root P} := by
  change Prime pi ∧ Ideal.span {pi} = Ideal.span {x, w}
  refine ⟨?_, span_eq⟩
  have hev0 : P.eval₂ (Polynomial.evalRingHom (0 : ℂ)) (0 : ℂ) = 0 := by
    dsimp [P]
    rw [eval₂_sub, eval₂_X_pow, eval₂_C]
    simp
  let φ : AdjoinRoot P →+* ℂ := AdjoinRoot.lift (Polynomial.evalRingHom (0 : ℂ)) (0 : ℂ) hev0
  have hker : RingHom.ker φ = Ideal.span {x, w} := by
    apply le_antisymm
    · intro z hz
      rw [RingHom.mem_ker] at hz
      induction z using AdjoinRoot.induction_on with
      | ih g =>
        have hg : g = X * g.divX + C (g.coeff 0) := (Polynomial.X_mul_divX_add g).symm
        have hz_eq : AdjoinRoot.mk P g =
            w * AdjoinRoot.mk P g.divX + AdjoinRoot.of P (g.coeff 0) := by
          conv_lhs => rw [hg]
          rw [map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
          rfl
        have hcoeff0 : (g.coeff 0).eval 0 = 0 := by
          have h1 := congr_arg φ hz_eq
          rw [hz, map_add, map_mul] at h1
          have hφw : φ w = 0 := AdjoinRoot.lift_root hev0
          have hφof : φ (AdjoinRoot.of P (g.coeff 0)) = (g.coeff 0).eval 0 := by
            dsimp [φ]
            rw [AdjoinRoot.lift_of]
            rfl
          rw [hφw, zero_mul, zero_add, hφof] at h1
          exact h1.symm
        have hc0 : (g.coeff 0).coeff 0 = 0 := by
          rw [Polynomial.coeff_zero_eq_eval_zero]
          exact hcoeff0
        have hgc : g.coeff 0 = X * (g.coeff 0).divX := by
          have h2 := (Polynomial.X_mul_divX_add (g.coeff 0)).symm
          rw [hc0, map_zero, add_zero] at h2
          exact h2
        rw [hz_eq, hgc, map_mul]
        have hx : x ∈ Ideal.span ({x, w} : Set (AdjoinRoot P)) :=
          Ideal.subset_span (Set.mem_insert x {w})
        have hw : w ∈ Ideal.span ({x, w} : Set (AdjoinRoot P)) :=
          Ideal.subset_span (Set.mem_insert_of_mem x rfl)
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hw) (Ideal.mul_mem_right _ _ hx)
    · rw [Ideal.span_le]
      intro z hz
      rw [SetLike.mem_coe, RingHom.mem_ker]
      rcases hz with rfl | rfl
      · dsimp [x, φ]
        rw [AdjoinRoot.lift_of]
        simp
      · exact AdjoinRoot.lift_root hev0
  have hprime_ideal : (Ideal.span {pi}).IsPrime := by
    rw [span_eq, ← hker]
    exact RingHom.ker_isPrime φ
  exact (Ideal.span_singleton_prime pi_ne_zero).mp hprime_ideal

end OMA.P_mo_269516

theorem OMA.solution : type_of% @OMA.S_mo_269516.main :=
  OMA.P_mo_269516.solve_main
