import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1_H3_R2_H2_R1
/- References:
Open Math Agents contributors, lineRestriction_eval and lineRestriction_degree (2026), https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Kaplansky.direct_finiteness_conjecture.lean
-/

open scoped Classical Affine
open EuclideanGeometry

namespace CubicLineRestriction

variable {Q σ : Type*} [Field Q]

noncomputable def lineRestriction (u v : σ → Q) (P : MvPolynomial σ Q) : Polynomial Q :=
  MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (u i) + Polynomial.C (v i) * Polynomial.X) P
lemma lineRestriction_eval (u v : σ → Q) (P : MvPolynomial σ Q) (t : Q) :
    (lineRestriction u v P).eval t = MvPolynomial.eval (fun i => u i + t * v i) P := by
  unfold lineRestriction
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P R hP hR => simp [hP, hR]
  | mul_X P i hP => simp [hP, mul_comm t]
lemma lineRestriction_degree (u v : σ → Q) (P : MvPolynomial σ Q) :
    (lineRestriction u v P).natDegree ≤ P.totalDegree := by
  rw [lineRestriction, MvPolynomial.eval₂_eq]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  apply (Polynomial.natDegree_mul_le).trans
  simp only [Polynomial.natDegree_C, zero_add]
  apply (Polynomial.natDegree_prod_le _ _).trans
  apply le_trans _ (MvPolynomial.le_totalDegree hd)
  change (∑ i ∈ d.support, _) ≤ ∑ i ∈ d.support, d i
  apply Finset.sum_le_sum
  intro i _
  apply (Polynomial.natDegree_pow_le).trans
  have hc : (Polynomial.C (u i) + Polynomial.C (v i) * Polynomial.X).natDegree ≤ 1 := by
    apply (Polynomial.natDegree_add_le _ _).trans
    simp only [Polynomial.natDegree_C, max_le_iff, zero_le, true_and]
    simpa using Polynomial.natDegree_C_mul_X_pow_le (v i) 1
  simpa using Nat.mul_le_mul_left (d i) hc

end CubicLineRestriction

open CubicLineRestriction

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1_H3_R2_H2_R1.H3 := by
  classical
  intro f hf x y _ p₁ p₂ p₃ p₄ l₁ l₂ l₃ l₄ h12 h13 h14 h23 h24 h34 z₁ z₂ z₃ z₄ q lq
  obtain ⟨a, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp l₁
  obtain ⟨b, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp l₂
  obtain ⟨c, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp l₃
  obtain ⟨d, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp l₄
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp lq
  let g := lineRestriction (fun i => x i) (fun i => y i - x i) f
  have heval (s : ℝ) : g.eval s =
      MvPolynomial.eval (fun i => (AffineMap.lineMap x y s) i) f := by
    dsimp only [g]
    rw [lineRestriction_eval, AffineMap.lineMap_apply]
    simp [vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, add_comm]
  have hdeg := (lineRestriction_degree (fun i => x i) (fun i => y i - x i) f).trans hf
  change g.natDegree ≤ 3 at hdeg
  have hab : a ≠ b := fun h => h12 (congrArg _ h)
  have hac : a ≠ c := fun h => h13 (congrArg _ h)
  have had : a ≠ d := fun h => h14 (congrArg _ h)
  have hbc : b ≠ c := fun h => h23 (congrArg _ h)
  have hbd : b ≠ d := fun h => h24 (congrArg _ h)
  have hcd : c ≠ d := fun h => h34 (congrArg _ h)
  have hg : g = 0 := by
    apply g.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' {a, b, c, d}
    · intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rw [heval]
      rcases hs with h | h | h | h <;> subst s <;> assumption
    · simpa [hab, hac, had, hbc, hbd, hcd] using (Nat.lt_succ_of_le hdeg)
  rw [← heval, hg, Polynomial.eval_zero]
