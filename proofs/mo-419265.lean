import OMAStatements.S_mo_419265
import Mathlib

/-!
# Proof of mo-419265

Proves that for an adjoint-stable left coideal subalgebra `A ⊆ H`, the
induced compatibility condition forces the `A`-action and restricted `H`-action
to coincide on every compatible module iff `A = ⊥`. The `→` direction tests
on `V = H` with `p a = counit a • id` and `q h = Algebra.lmul k H h`.
-/

namespace OMA.P_mo_419265

open OMA.S_mo_419265 Coalgebra
open scoped TensorProduct BigOperators

universe u

private lemma counit_left_sum {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (h : H) :
    ∑ i ∈ (Repr.arbitrary k h).index,
        counit (R := k) ((Repr.arbitrary k h).left i) • (Repr.arbitrary k h).right i = h := by
  have hax := congrArg (fun f : H →ₗ[k] k ⊗[k] H => TensorProduct.lid k H (f h))
    (Coalgebra.rTensor_counit_comp_comul (R := k) (A := H))
  simp only [LinearMap.comp_apply] at hax
  rw [← (Repr.arbitrary k h).eq, map_sum, map_sum] at hax
  simpa only [LinearMap.rTensor_tmul, TensorProduct.mk_apply, TensorProduct.lid_tmul,
    one_smul] using hax

private lemma counit_adj {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (h a : H) :
    counit (R := k) (adj (k := k) h a) = counit (R := k) h * counit (R := k) a := by
  unfold adj
  dsimp only
  let ε : H →ₐ[k] k := Bialgebra.counitAlgHom k H
  have hanti : ∀ y : H, ε (HopfAlgebra.antipode k y) = ε y :=
    fun y => HopfAlgebra.counit_antipode y
  change ε (∑ i ∈ (Repr.arbitrary k h).index,
      (Repr.arbitrary k h).left i * a * HopfAlgebra.antipode k ((Repr.arbitrary k h).right i)) =
    ε h * ε a
  simp only [map_sum, map_mul, hanti]
  have hsum :
      ∑ i ∈ (Repr.arbitrary k h).index,
          ε ((Repr.arbitrary k h).left i) * ε a * ε ((Repr.arbitrary k h).right i) =
        ε (∑ i ∈ (Repr.arbitrary k h).index,
          ε ((Repr.arbitrary k h).left i) • (Repr.arbitrary k h).right i) * ε a := by
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  have hleft :
      ∑ i ∈ (Repr.arbitrary k h).index,
          ε ((Repr.arbitrary k h).left i) • (Repr.arbitrary k h).right i = h :=
    counit_left_sum h
  rw [hleft]

theorem main_proof : ∀ {k : Type*} {H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
    (A : Subalgebra k H),
    (∀ a : A, ∃ t : H ⊗[k] A,
      TensorProduct.map (LinearMap.id (R := k) (M := H)) A.val.toLinearMap t = comul (a : H)) →
    ∀ stable : ∀ (h : H) (a : A), adj (k := k) h (a : H) ∈ A,
    (∀ (V : Type u) [AddCommGroup V] [Module k V]
       (p : A →ₐ[k] Module.End k V) (q : H →ₐ[k] Module.End k V),
       (∀ (h : H) (a : A) (v : V), q h (p a v) =
         ∑ i ∈ (Repr.arbitrary k h).index,
           p ⟨_, stable ((Repr.arbitrary k h).left i) a⟩ (q ((Repr.arbitrary k h).right i) v)) →
       ∀ a : A, p a = q (a : H)) ↔ A = ⊥ := by
  intro k H _ _ _ A _ stable
  constructor
  · intro hall
    let p : A →ₐ[k] Module.End k H :=
      (Algebra.ofId k (Module.End k H)).comp ((Bialgebra.counitAlgHom k H).comp A.val)
    let q : H →ₐ[k] Module.End k H := Algebra.lmul k H
    have hcompat : ∀ (h : H) (a : A) (v : H), q h (p a v) =
        ∑ i ∈ (Repr.arbitrary k h).index,
          p ⟨_, stable ((Repr.arbitrary k h).left i) a⟩ (q ((Repr.arbitrary k h).right i) v) := by
      intro h a v
      have hp : ∀ (x : A) (w : H), p x w = counit (R := k) (x : H) • w := fun x w => by
        simp [p, Algebra.ofId_apply, Module.algebraMap_end_apply]
      have hq : ∀ (x : H) (w : H), q x w = x * w := fun _ _ => rfl
      simp only [hp, hq]
      have hlhs : h * (counit (R := k) (a : H) • v) =
          counit (R := k) (a : H) • (h * v) := by
        simp [Algebra.mul_smul_comm]
      rw [hlhs]
      simp_rw [counit_adj]
      have hrhs :
          ∑ i ∈ (Repr.arbitrary k h).index,
              (counit (R := k) ((Repr.arbitrary k h).left i) * counit (R := k) (a : H)) •
                ((Repr.arbitrary k h).right i * v) =
            counit (R := k) (a : H) •
              ((∑ i ∈ (Repr.arbitrary k h).index,
                counit (R := k) ((Repr.arbitrary k h).left i) • (Repr.arbitrary k h).right i) * v) := by
        rw [Finset.sum_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm, ← smul_eq_mul, smul_assoc, Algebra.smul_mul_assoc]
      rw [hrhs, counit_left_sum]
    have hact := hall H p q hcompat
    rw [eq_bot_iff]
    intro x hx
    have hx1 := congrArg (fun f : Module.End k H => f (1 : H)) (hact ⟨x, hx⟩)
    have hp1 : p ⟨x, hx⟩ (1 : H) = algebraMap k H (counit (R := k) x) := by
      simp [p, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
    have hq1 : q x (1 : H) = x := by simp [q]
    rw [hp1, hq1] at hx1
    rw [← hx1]
    exact algebraMap_mem (⊥ : Subalgebra k H) (counit (R := k) x)
  · intro hbot V _ _ p q _ a
    subst hbot
    rcases Algebra.mem_bot.mp a.2 with ⟨c, hc⟩
    have ha : a = algebraMap k (⊥ : Subalgebra k H) c := Subtype.ext hc.symm
    rw [ha, AlgHom.commutes]
    change algebraMap k (Module.End k V) c = q (algebraMap k H c)
    exact (AlgHom.commutes q c).symm

end OMA.P_mo_419265

theorem OMA.solution : type_of% @OMA.S_mo_419265.main := fun A hc hs =>
  OMA.P_mo_419265.main_proof A hc hs
