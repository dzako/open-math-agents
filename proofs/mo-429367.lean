import OMAStatements.S_mo_429367
import Mathlib

abbrev Mat429367 (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

open Equiv in
theorem mo429367_detDeriv {n : ℕ} (M : ℝ → Mat429367 n) (D : Mat429367 n) (s0 : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => M s i j) (D i j) s0) :
    HasDerivAt (fun s => (M s).det)
      (∑ σ : Perm (Fin n), ((Perm.sign σ : ℤ) : ℝ) *
        ∑ i, (∏ j ∈ Finset.univ.erase i, M s0 (σ j) j) * D (σ i) i) s0 := by
  simp_rw [Matrix.det_apply']
  apply HasDerivAt.fun_sum
  intro σ _
  apply HasDerivAt.const_mul
  have := HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun i s => M s (σ i) i)
    (f' := fun i => D (σ i) i) (x := s0) (fun i _ => h (σ i) i)
  simpa [smul_eq_mul] using this

theorem OMA.solution : type_of% @OMA.S_mo_429367.main := by
  intro n A B t hA
  refine ⟨Matrix.det ((Polynomial.X : Polynomial ℝ) • B.map Polynomial.C + (A t).map Polynomial.C),
    ?_, ?_, ?_, ?_⟩
  · intro u
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [RingHom.mapMatrix_apply]; ring
  · exact Polynomial.coeff_det_X_add_C_zero _ _
  · set P := Matrix.det ((Polynomial.X : Polynomial ℝ) • B.map Polynomial.C + (A t).map Polynomial.C)
    have hP : ∀ u : ℝ, P.eval u = (A t + u • B).det := by
      intro u
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1
      ext i j
      simp [RingHom.mapMatrix_apply]; ring
    have h1 := mo429367_detDeriv A B t hA
    have h2 := mo429367_detDeriv (fun u => A t + u • B) B 0 (by
      intro i j
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (B i j)).const_add (A t i j))
    simp only [zero_smul, add_zero] at h2
    have h3 : HasDerivAt (fun u => P.eval u) (P.derivative.eval 0) 0 := P.hasDerivAt 0
    have e : (fun u => P.eval u) = fun u => (A t + u • B).det := funext hP
    rw [e] at h3
    rw [h1.deriv, h2.unique h3, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp
  · have := Polynomial.coeff_det_X_add_C_card B (A t)
    simpa using this
