import OMAStatements.S_arxiv_1904_13284
import Mathlib

universe u

namespace OMA.S_arxiv_1904_13284

open Polynomial

private theorem w_main : ∀ (A : Type u) [CommRing A],
    Nonempty (TrivSqZeroExt A A ≃+* (A[X] ⧸ Ideal.span {(X : A[X]) ^ 2})) := by
  intro A _
  let I : Ideal A[X] := Ideal.span {(X : A[X]) ^ 2}
  let mk : A[X] →+* A[X] ⧸ I := Ideal.Quotient.mk I
  have hX2 : mk ((X : A[X]) ^ 2) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  let toFun : TrivSqZeroExt A A →+* A[X] ⧸ I :=
    { toFun := fun z => mk (C z.fst + C z.snd * X)
      map_one' := by
        simp [mk]
      map_mul' := fun z w => by
        have hmul : C (z * w).fst + C (z * w).snd * X -
            (C z.fst + C z.snd * X) * (C w.fst + C w.snd * X) =
            -(C (z.snd * w.snd) * X ^ 2) := by
          simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, smul_eq_mul,
            op_smul_eq_mul, map_mul, map_add]
          ring
        have hdiff : mk (C (z * w).fst + C (z * w).snd * X) -
            mk (C z.fst + C z.snd * X) * mk (C w.fst + C w.snd * X) = 0 := by
          rw [← map_mul, ← map_sub, hmul, map_neg, map_mul, hX2, mul_zero, neg_zero]
        exact sub_eq_zero.mp hdiff
      map_zero' := by
        simp [mk]
      map_add' := fun z w => by
        have hadd : C (z + w).fst + C (z + w).snd * X =
            (C z.fst + C z.snd * X) + (C w.fst + C w.snd * X) := by
          simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, map_add]
          ring
        rw [hadd, map_add] }
  let φ : A[X] →+* TrivSqZeroExt A A :=
    Polynomial.eval₂RingHom (TrivSqZeroExt.inlHom A A) (TrivSqZeroExt.inr (1 : A))
  have hker : ∀ p ∈ I, φ p = 0 := by
    intro p hp
    rw [Ideal.mem_span_singleton] at hp
    rcases hp with ⟨q, rfl⟩
    rw [map_mul]
    have h0 : φ ((X : A[X]) ^ 2) = 0 := by
      rw [map_pow]
      simp [φ, sq]
    rw [h0, zero_mul]
  let invFun : A[X] ⧸ I →+* TrivSqZeroExt A A := Ideal.Quotient.lift I φ hker
  have hleft : Function.LeftInverse invFun toFun := by
    intro z
    show φ (C z.fst + C z.snd * X) = z
    ext <;> simp [φ]
  have hright : Function.RightInverse invFun toFun := by
    intro q
    have hcomp : toFun.comp invFun = RingHom.id (A[X] ⧸ I) := by
      apply Ideal.Quotient.ringHom_ext
      apply Polynomial.ringHom_ext'
      · ext a
        show mk (C (φ (C a)).fst + C (φ (C a)).snd * X) = mk (C a)
        simp [φ]
      · show mk (C (φ X).fst + C (φ X).snd * X) = mk X
        simp [φ]
    exact RingHom.congr_fun hcomp q
  exact ⟨{ toFun := toFun
           invFun := invFun
           left_inv := hleft
           right_inv := hright
           map_mul' := toFun.map_mul
           map_add' := toFun.map_add }⟩

end OMA.S_arxiv_1904_13284

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_13284.main := OMA.S_arxiv_1904_13284.w_main
