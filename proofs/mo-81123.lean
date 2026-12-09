import OMAStatements.S_mo_81123
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_81123.main := by
  intro G _ _
  classical
  set bG : Module.Basis G ℂ (MonoidAlgebra ℂ G) := MonoidAlgebra.basis G ℂ
  have : FiniteDimensional ℂ (MonoidAlgebra ℂ G) := Module.Finite.of_basis bG
  obtain ⟨n, d, hd_nz, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (MonoidAlgebra ℂ G)
  have hd_pos : ∀ i, 0 < d i := fun i => Nat.pos_of_ne_zero (hd_nz i).out
  refine ⟨n, d, e, hd_pos, fun a => ?_⟩
  set M : Matrix G G ℂ := LinearMap.toMatrix bG bG (Algebra.lmul ℂ (MonoidAlgebra ℂ G) a)
  have hdetM : (Algebra.lmul ℂ (MonoidAlgebra ℂ G) a).det = M.det :=
    (LinearMap.det_toMatrix bG _).symm
  rw [hdetM, ← Matrix.exists_mulVec_eq_zero_iff]
  have hker : (∃ v : G → ℂ, v ≠ 0 ∧ M.mulVec v = 0) ↔
      ∃ x : MonoidAlgebra ℂ G, x ≠ 0 ∧ a * x = 0 := by
    constructor
    · rintro ⟨v, hv0, hMv⟩
      refine ⟨bG.equivFun.symm v, ?_, ?_⟩
      · intro hx0
        have h := congrArg bG.equivFun hx0
        rw [bG.equivFun.apply_symm_apply, map_zero] at h
        exact hv0 h
      · apply bG.equivFun.injective
        rw [map_zero]
        have h := LinearMap.toMatrix_mulVec_repr bG bG
          (Algebra.lmul ℂ (MonoidAlgebra ℂ G) a) (bG.equivFun.symm v)
        change M.mulVec (bG.equivFun (bG.equivFun.symm v)) =
          bG.equivFun (a * bG.equivFun.symm v) at h
        rw [bG.equivFun.apply_symm_apply, hMv] at h
        exact h.symm
    · rintro ⟨x, hx0, hax⟩
      refine ⟨bG.equivFun x, ?_, ?_⟩
      · intro hv0
        exact hx0 (bG.equivFun.injective (by rw [hv0, map_zero]))
      · have h := LinearMap.toMatrix_mulVec_repr bG bG
          (Algebra.lmul ℂ (MonoidAlgebra ℂ G) a) x
        change M.mulVec (bG.equivFun x) = bG.equivFun (a * x) at h
        rw [h, hax, map_zero]
  rw [hker]
  constructor
  · rintro ⟨x, hx0, hax⟩
    have hex0 : e x ≠ 0 := fun h => hx0 (e.injective (by simpa using h))
    have ⟨i, hi⟩ : ∃ i, e x i ≠ 0 := by
      by_contra hall
      exact hex0 (funext fun i => not_not.mp (fun h => hall ⟨i, h⟩))
    refine ⟨i, ?_⟩
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    have hmul : e a i * e x i = 0 := by
      have := congrFun (congrArg e hax) i
      simpa using this
    have ⟨p, q, hpq⟩ : ∃ p q, e x i p q ≠ 0 := by
      by_contra hall
      exact hi (Matrix.ext fun p q => not_not.mp (fun h => hall ⟨p, q, h⟩))
    refine ⟨fun r => e x i r q, fun h => hpq (congrFun h p), ?_⟩
    ext r
    have hrq := congrFun (congrFun hmul r) q
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hrq
  · rintro ⟨i, hdet⟩
    rw [← Matrix.exists_mulVec_eq_zero_iff] at hdet
    obtain ⟨v, hv0, hav⟩ := hdet
    set K : Matrix (Fin (d i)) (Fin (d i)) ℂ := Matrix.of fun r _ => v r
    have hK0 : K ≠ 0 := by
      intro hK
      apply hv0
      ext r
      exact congrFun (congrFun hK r) ⟨0, hd_pos i⟩
    have haK : e a i * K = 0 := by
      ext r c
      have hr := congrFun hav r
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, K] using hr
    set y : (j : Fin n) → Matrix (Fin (d j)) (Fin (d j)) ℂ :=
      fun j => if h : j = i then h ▸ K else 0
    refine ⟨e.symm y, ?_, ?_⟩
    · intro h0
      have hy0 : y = 0 := by simpa using congrArg e h0
      have hyi := congrFun hy0 i
      exact hK0 (by simpa [y] using hyi)
    · apply e.injective
      ext j r c
      simp only [map_mul, AlgEquiv.apply_symm_apply, map_zero, Pi.mul_apply, Pi.zero_apply]
      by_cases hj : j = i
      · subst hj
        simpa [y] using congrFun (congrFun haK r) c
      · simp [y, hj]
