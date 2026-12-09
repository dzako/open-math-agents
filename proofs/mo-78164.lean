import OMAStatements.S_mo_78164
import Mathlib

namespace OMA.MO78164

open Polynomial

section Algebraic

variable {E : Type*} [Ring E] [Algebra ℂ E]

/-- A linear dependence between the first powers of `x` gives a nonzero annihilating polynomial. -/
lemma exists_poly_of_not_li (x : E) (N : ℕ)
    (h : ¬ LinearIndependent ℂ (fun j : Fin (N + 1) => x ^ (j : ℕ))) :
    ∃ q : ℂ[X], q ≠ 0 ∧ aeval x q = 0 := by
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨g, hg, i, hi⟩ := h
  refine ⟨∑ j : Fin (N + 1), C (g j) * X ^ (j : ℕ), ?_, ?_⟩
  · intro h0
    have h1 := congrArg (fun p : ℂ[X] => p.coeff (i : ℕ)) h0
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_inj, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, coeff_zero] at h1
    exact hi h1
  · rw [map_sum, ← hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def]

/-- A nonzero annihilating polynomial of degree at most `N` gives a linear dependence between
the powers `x ^ 0, ..., x ^ N`. -/
lemma not_li_of_poly (x : E) (N : ℕ) (q : ℂ[X]) (hq : q ≠ 0) (hdeg : q.natDegree ≤ N)
    (h0 : aeval x q = 0) : ¬ LinearIndependent ℂ (fun j : Fin (N + 1) => x ^ (j : ℕ)) := by
  rw [Fintype.linearIndependent_iff]
  push Not
  refine ⟨fun j => q.coeff j, ?_, ⟨q.natDegree, by omega⟩, ?_⟩
  · rw [Fin.sum_univ_eq_sum_range (fun j => q.coeff j • x ^ j) (N + 1),
      ← aeval_eq_sum_range' (by omega), h0]
  · simpa using hq

/-- The pencil argument: if the powers of `S + t K` up to `N` are linearly dependent for
infinitely many scalars `t`, they are dependent for every scalar. -/
lemma pencil (S K : E) (N : ℕ) (T : Set ℂ) (hT : T.Infinite)
    (h : ∀ t ∈ T, ¬ LinearIndependent ℂ (fun j : Fin (N + 1) => (S + t • K) ^ (j : ℕ))) (τ : ℂ) :
    ¬ LinearIndependent ℂ (fun j : Fin (N + 1) => (S + τ • K) ^ (j : ℕ)) := by
  intro hli
  obtain ⟨F, hF⟩ := LinearMap.exists_extend (hli.repr : _ →ₗ[ℂ] (Fin (N + 1) →₀ ℂ))
  have hFv : ∀ j : Fin (N + 1), F ((S + τ • K) ^ (j : ℕ)) = Finsupp.single j 1 := by
    intro j
    have hmem : (S + τ • K) ^ (j : ℕ) ∈
        Submodule.span ℂ (Set.range fun j : Fin (N + 1) => (S + τ • K) ^ (j : ℕ)) :=
      Submodule.subset_span ⟨j, rfl⟩
    have h1 := LinearMap.congr_fun hF ⟨_, hmem⟩
    rw [LinearMap.comp_apply] at h1
    rw [← hli.repr_eq_single j ⟨_, hmem⟩ rfl, ← h1]
    rfl
  let ev : ℂ → E[X] →+* E := fun t =>
    eval₂RingHom' (RingHom.id E) (algebraMap ℂ E t) (fun a => (Algebra.commutes t a).symm)
  let P : E[X] := C S + C K * X
  have hev : ∀ t, ev t P = S + t • K := by
    intro t
    show eval₂ (RingHom.id E) (algebraMap ℂ E t) (C S + C K * X) = S + t • K
    rw [eval₂_add, eval₂_C, eval₂_mul_X, eval₂_C, RingHom.id_apply, RingHom.id_apply,
      Algebra.smul_def, Algebra.commutes]
  let Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ[X] := fun i j =>
    ∑ k ∈ Finset.range ((P ^ (j : ℕ)).natDegree + 1),
      C (F ((P ^ (j : ℕ)).coeff k) i) * X ^ k
  have hQ : ∀ (t : ℂ) (i j : Fin (N + 1)), (Q i j).eval t = F ((S + t • K) ^ (j : ℕ)) i := by
    intro t i j
    have h1 : (S + t • K) ^ (j : ℕ) =
        ∑ k ∈ Finset.range ((P ^ (j : ℕ)).natDegree + 1), t ^ k • (P ^ (j : ℕ)).coeff k := by
      rw [← hev t, ← map_pow]
      show eval₂ (RingHom.id E) (algebraMap ℂ E t) (P ^ (j : ℕ)) = _
      rw [eval₂_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.smul_def, RingHom.id_apply, ← map_pow]
      exact (Algebra.commutes (t ^ k) _).symm
    rw [h1, map_sum]
    simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, map_smul,
      Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hdet : ∀ t : ℂ, (Q.det).eval t =
      (Matrix.of fun i j : Fin (N + 1) => F ((S + t • K) ^ (j : ℕ)) i).det := by
    intro t
    have h1 := RingHom.map_det (evalRingHom t) Q
    rw [coe_evalRingHom] at h1
    rw [h1]
    congr 1
    ext i j
    simp [hQ]
  have hτ : (Q.det).eval τ = 1 := by
    rw [hdet]
    have h1 : (Matrix.of fun i j : Fin (N + 1) => F ((S + τ • K) ^ (j : ℕ)) i) =
        (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) := by
      ext i j
      simp [hFv, Finsupp.single_apply, Matrix.one_apply, eq_comm]
    rw [h1, Matrix.det_one]
  have hroots : ∀ t ∈ T, (Q.det).IsRoot t := by
    intro t ht
    rw [IsRoot, hdet]
    have hdep := h t ht
    rw [Fintype.linearIndependent_iff] at hdep
    push Not at hdep
    obtain ⟨g, hg, i0, hi0⟩ := hdep
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨g, fun h0 => hi0 (congrFun h0 i0), ?_⟩
    ext i
    have h2 := congrArg (fun z => F z i) hg
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h2
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h0 : Q.det = 0 := eq_zero_of_infinite_isRoot _ (hT.mono hroots)
  rw [h0] at hτ
  simp at hτ

/-- An algebraic element whose spectrum is contained in `{0}` is nilpotent. -/
lemma nilpotent_of_poly (a : E) (ha : spectrum ℂ a ⊆ {0}) (q : ℂ[X]) (hq : q ≠ 0)
    (h0 : aeval a q = 0) : IsNilpotent a := by
  obtain ⟨r, hqr, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq 0
  have hr0 : r.eval 0 ≠ 0 := fun h => hnd (dvd_iff_isRoot.mpr h)
  have hunit : IsUnit (aeval a r) := by
    rw [← spectrum.zero_notMem_iff ℂ]
    intro hz
    by_cases hdeg : 0 < r.degree
    · rw [spectrum.map_polynomial_aeval_of_degree_pos a r hdeg] at hz
      obtain ⟨z, hz1, hz2⟩ := hz
      have hz0 : z = 0 := ha hz1
      rw [hz0] at hz2
      exact hr0 hz2
    · have hC : r = C (r.coeff 0) := eq_C_of_degree_le_zero (not_lt.mp hdeg)
      have hc : r.coeff 0 ≠ 0 := by
        rw [hC, eval_C] at hr0
        exact hr0
      rw [hC, aeval_C] at hz
      exact (spectrum.zero_notMem_iff ℂ).mpr ((isUnit_iff_ne_zero.mpr hc).map (algebraMap ℂ E)) hz
  have h1 : a ^ (rootMultiplicity 0 q) * aeval a r = 0 := by
    rw [hqr] at h0
    simpa using h0
  exact ⟨rootMultiplicity 0 q, hunit.mul_left_eq_zero.mp h1⟩

end Algebraic

section Hilbert

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A self-adjoint operator with finite spectrum is annihilated by the monic polynomial whose
roots are the points of its spectrum. -/
lemma selfadjoint_poly (x : H →L[ℂ] H) (hx : IsSelfAdjoint x) (hfin : (spectrum ℂ x).Finite) :
    ∃ q : ℂ[X], q ≠ 0 ∧ q.natDegree = hfin.toFinset.card ∧ aeval x q = 0 := by
  have := hx.isStarNormal
  refine ⟨∏ z ∈ hfin.toFinset, (X - C z),
    (monic_prod_of_monic _ _ fun z _ => monic_X_sub_C z).ne_zero,
    natDegree_finsetProd_X_sub_C_eq_card _ _, ?_⟩
  rw [← cfc_polynomial _ x]
  have h1 : Set.EqOn (fun z : ℂ => eval z (∏ z ∈ hfin.toFinset, (X - C z))) 0 (spectrum ℂ x) := by
    intro z hz
    simp only [eval_prod, eval_sub, eval_X, eval_C, Pi.zero_apply]
    exact Finset.prod_eq_zero (hfin.mem_toFinset.mpr hz) (sub_self z)
  rw [cfc_congr h1, cfc_zero]

end Hilbert

end OMA.MO78164

open OMA.MO78164 in
theorem OMA.solution : type_of% @OMA.S_mo_78164.main := by
  intro H _ _ _ A hA hfin
  have hAmem : A ∈ NonUnitalAlgebra.adjoin ℂ
      ({A, ContinuousLinearMap.adjoint A} : Set (H →L[ℂ] H)) :=
    NonUnitalAlgebra.subset_adjoin ℂ (by simp)
  have hAsmem : star A ∈ NonUnitalAlgebra.adjoin ℂ
      ({A, ContinuousLinearMap.adjoint A} : Set (H →L[ℂ] H)) :=
    NonUnitalAlgebra.subset_adjoin ℂ (by simp [ContinuousLinearMap.star_eq_adjoint])
  set S : H →L[ℂ] H := (1 / 2 : ℂ) • (A + star A) with hSdef
  set K : H →L[ℂ] H := (Complex.I / 2) • (A - star A) with hKdef
  have hS : IsSelfAdjoint S := by
    rw [IsSelfAdjoint, hSdef, star_smul, star_add, star_star, add_comm]
    congr 1
    simp
  have hK : IsSelfAdjoint K := by
    rw [IsSelfAdjoint, hKdef, star_smul, star_sub, star_star]
    have h1 : star (Complex.I / 2) = -(Complex.I / 2) := by
      simp [neg_div]
    rw [h1, neg_smul, ← smul_neg, neg_sub]
  have hSmem : S ∈ NonUnitalAlgebra.adjoin ℂ
      ({A, ContinuousLinearMap.adjoint A} : Set (H →L[ℂ] H)) :=
    SMulMemClass.smul_mem _ (add_mem hAmem hAsmem)
  have hKmem : K ∈ NonUnitalAlgebra.adjoin ℂ
      ({A, ContinuousLinearMap.adjoint A} : Set (H →L[ℂ] H)) :=
    SMulMemClass.smul_mem _ (sub_mem hAmem hAsmem)
  have hxfin : ∀ t : ℝ, (spectrum ℂ (S + (t : ℂ) • K)).Finite := fun t =>
    hfin _ (add_mem hSmem (SMulMemClass.smul_mem _ hKmem))
  have hxsa : ∀ t : ℝ, IsSelfAdjoint (S + (t : ℂ) • K) := fun t =>
    hS.add (IsSelfAdjoint.smul (show star (t : ℂ) = t from Complex.conj_ofReal t) hK)
  -- some cardinality of the spectrum occurs for infinitely many `t`
  obtain ⟨N, hN⟩ : ∃ N : ℕ, {t : ℝ | (hxfin t).toFinset.card = N}.Infinite := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ N : ℕ, {t : ℝ | (hxfin t).toFinset.card = N}.Finite := hcon
    have hcover : (Set.univ : Set ℝ) = ⋃ N : ℕ, {t : ℝ | (hxfin t).toFinset.card = N} := by
      ext t
      simp
    apply Cardinal.not_countable_real
    rw [hcover]
    exact Set.countable_iUnion fun N => (hall N).countable
  have hT : ((fun t : ℝ => (t : ℂ)) '' {t : ℝ | (hxfin t).toFinset.card = N}).Infinite :=
    hN.image Complex.ofReal_injective.injOn
  have hdep : ∀ t ∈ (fun t : ℝ => (t : ℂ)) '' {t : ℝ | (hxfin t).toFinset.card = N},
      ¬ LinearIndependent ℂ (fun j : Fin (N + 1) => (S + t • K) ^ (j : ℕ)) := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨q, hq0, hqdeg, hqx⟩ := selfadjoint_poly _ (hxsa t) (hxfin t)
    have ht' : (hxfin t).toFinset.card = N := ht
    exact not_li_of_poly _ N q hq0 (by omega) hqx
  have hA2 : S + (-Complex.I) • K = A := by
    rw [hSdef, hKdef, smul_smul]
    have h1 : -Complex.I * (Complex.I / 2) = 1 / 2 := by
      rw [neg_mul, ← mul_div_assoc, Complex.I_mul_I]
      norm_num
    rw [h1]
    module
  have hfinal := pencil S K N _ hT hdep (-Complex.I)
  rw [hA2] at hfinal
  obtain ⟨q, hq0, hq⟩ := exists_poly_of_not_li A N hfinal
  exact nilpotent_of_poly A hA q hq0 hq
