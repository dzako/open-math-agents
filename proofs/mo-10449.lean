import OMAStatements.S_mo_10449
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_10449.main := by
  intro A B _ _ _ _ _ _
  obtain ⟨s, hs⟩ := ‹Module.Finite A B›.fg_top
  have hsurj : Function.Surjective (fun f : s → A => ∑ x : s, f x • (x : B)) := by
    intro b
    have hb : b ∈ Submodule.span A (s : Set B) := hs ▸ trivial
    rw [Submodule.mem_span_finset] at hb
    obtain ⟨g, _, hg⟩ := hb
    refine ⟨fun x => g x.1, ?_⟩
    simp only [Finset.univ_eq_attach]
    rw [Finset.sum_attach s (fun a => g a • a), hg]
  haveI : Finite B := Finite.of_surjective _ hsurj
  haveI : Fintype B := Fintype.ofFinite B
  let q : Polynomial B := ∏ b : B, (Polynomial.X - Polynomial.C b)
  have hq : q.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun b _ => Polynomial.monic_X_sub_C b)
  have hdeg : (1 : Polynomial B).degree < q.degree := by
    have hqdeg : q.degree = (Fintype.card B : WithBot ℕ) := by
      rw [Polynomial.degree_prod_of_monic _ _ (fun b _ => Polynomial.monic_X_sub_C b)]
      simp [Polynomial.degree_X_sub_C]
    rw [hqdeg]
    have hpos : 0 < Fintype.card B := Fintype.card_pos
    exact lt_of_le_of_lt Polynomial.degree_one_le (Nat.cast_pos.mpr hpos)
  refine ⟨q + 1, hq.add_of_left hdeg, fun b => ?_⟩
  have hzero : q.eval b = 0 := by
    simp only [q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ b) (sub_self b)
  simp [hzero]
