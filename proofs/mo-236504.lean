import OMAStatements.S_mo_236504
import Mathlib

namespace OMA.X_mo_236504

open Set MvPolynomial

private theorem specialize (P : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    (eval₂ Polynomial.C ![Polynomial.X, Polynomial.C y] P).eval x = eval ![x,y] P := by
  change Polynomial.evalRingHom x (eval₂ Polynomial.C ![Polynomial.X, Polynomial.C y] P) = _
  rw [eval₂_comp_left]
  have hC : (Polynomial.evalRingHom x).comp Polynomial.C = RingHom.id ℝ := by
    ext r
    simp
  have hv : (Polynomial.evalRingHom x) ∘ ![Polynomial.X, Polynomial.C y] = ![x,y] := by
    funext i
    fin_cases i <;> simp
  rw [hC, hv]
  rfl

private theorem identity (P : MvPolynomial (Fin 2) ℝ)
    (h : ∀ x : ℝ, eval ![x, Real.cos x] P = 0) : P = 0 := by
  classical
  have hline (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) :
      ∀ x : ℝ, eval ![x,y] P = 0 := by
    let Q : Polynomial ℝ := eval₂ Polynomial.C ![Polynomial.X, Polynomial.C y] P
    have hQ : Q = 0 := by
      by_contra hne
      let r (n : ℕ) := Real.arccos y + (n : ℝ) * (2 * Real.pi)
      have hr : StrictMono r := by
        intro i j hij
        have hijR : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
        dsimp [r]
        linarith [mul_lt_mul_of_pos_right hijR (mul_pos zero_lt_two Real.pi_pos)]
      have hfin : (Set.range r).Finite := by
        apply (Q.roots.toFinset.finite_toSet).subset
        rintro _ ⟨n, rfl⟩
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
        change Q.eval (r n) = 0
        rw [specialize]
        have hc : Real.cos (r n) = y := by
          rw [Real.cos_add_nat_mul_two_pi, Real.cos_arccos hy.1 hy.2]
        simpa only [hc] using h (r n)
      exact (Set.infinite_range_of_injective hr.injective) hfin
    intro x
    rw [← specialize, show eval₂ Polynomial.C ![Polynomial.X, Polynomial.C y] P = Q from rfl,
      hQ, Polynomial.eval_zero]
  let box : Fin 2 → Set ℝ := ![Set.univ, Icc (-1 : ℝ) 1]
  have hinf : ∀ i, (box i).Infinite := by
    intro i
    fin_cases i
    · exact Set.infinite_univ
    · exact Icc_infinite (by norm_num)
  apply MvPolynomial.funext_set box hinf
  intro v hv
  have hmem : v 1 ∈ Icc (-1 : ℝ) 1 := hv 1 (mem_univ 1)
  have hvv : ![v 0, v 1] = v := by
    funext i
    fin_cases i <;> rfl
  simpa only [map_zero, hvv] using hline (v 1) hmem (v 0)

end OMA.X_mo_236504

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_236504.main := by
  refine ⟨OMA.X_mo_236504.identity, ?_⟩
  rintro ⟨P, hP⟩
  have hzero := OMA.X_mo_236504.identity P (fun x ↦ (hP x (Real.cos x)).2 rfl)
  have hh := (hP 0 0).1 (by simp [hzero])
  norm_num at hh
