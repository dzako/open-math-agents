import OMAStatements.S_mo_507953

namespace OMA.P_mo_507953

open scoped TensorProduct

abbrev B0 := Polynomial ℚ × ℚ
abbrev A0 := MvPolynomial (Fin 2) ℚ × ℚ

private noncomputable def liftIdemp {D : Type} [CommRing D] (I : Ideal D) (hI : I ^ 2 = ⊥)
    (e0 : D ⧸ I) (he0 : e0 ^ 2 = e0) :
    {e : D // e ^ 2 = e ∧ Ideal.Quotient.mk I e = e0} := by
  have hx : ∃ x : D, Ideal.Quotient.mk I x = e0 := Ideal.Quotient.mk_surjective e0
  let x : D := Classical.choose hx
  have hmkx : Ideal.Quotient.mk I x = e0 := Classical.choose_spec hx
  have hmem : x ^ 2 - x ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, hmkx, he0, sub_self]
  have hsq_mem : (x ^ 2 - x) * (x ^ 2 - x) ∈ (⊥ : Ideal D) := by
    rw [← hI, pow_two]
    exact Ideal.mul_mem_mul hmem hmem
  have hsq : (x ^ 2 - x) ^ 2 = 0 := by
    rw [sq]
    exact Ideal.mem_bot.mp hsq_mem
  let e : D := 3 * x ^ 2 - 2 * x ^ 3
  refine ⟨e, ?_, ?_⟩
  · have hid : e ^ 2 - e = (x ^ 2 - x) ^ 2 * ((3 - 2 * x) * (-2 * x - 1)) := by
      simp only [e]
      ring
    rw [hsq, zero_mul, sub_eq_zero] at hid
    exact hid
  · simp only [e, map_sub, map_mul, map_pow, map_ofNat, hmkx]
    have h3 : e0 ^ 3 = e0 := by
      calc
        e0 ^ 3 = e0 ^ 2 * e0 := by ring
        _ = e0 * e0 := by rw [he0]
        _ = e0 ^ 2 := by ring
        _ = e0 := he0
    rw [he0, h3]
    ring

private lemma smoothlyLiftQ : Algebra.FormallySmooth ℚ ℚ := by
  rw [Algebra.FormallySmooth.iff_comp_surjective]
  intro D _ _ I _ φ
  refine ⟨Algebra.ofId ℚ D, ?_⟩
  ext

private lemma smoothQ : Algebra.Smooth ℚ ℚ :=
  ⟨smoothlyLiftQ, Algebra.FinitePresentation.self ℚ⟩

private lemma smoothlyLiftB0 : Algebra.FormallySmooth ℚ B0 := by
  rw [Algebra.FormallySmooth.iff_comp_surjective]
  intro D _ _ I hI φ
  have he0 : (φ (1, 0)) ^ 2 = φ (1, 0) := by
    rw [← map_pow]
    congr 1
    exact Prod.ext (by simp) (by simp)
  obtain ⟨e, he_sq, he_mk⟩ := liftIdemp I hI (φ (1, 0)) he0
  have hx_pre : ∃ x0 : D, Ideal.Quotient.mk I x0 = φ (Polynomial.X, 0) :=
    Ideal.Quotient.mk_surjective _
  let x : D := e * Classical.choose hx_pre
  have hx_mk : Ideal.Quotient.mk I x = φ (Polynomial.X, 0) := by
    calc
      Ideal.Quotient.mk I (e * Classical.choose hx_pre)
        = Ideal.Quotient.mk I e * Ideal.Quotient.mk I (Classical.choose hx_pre) := map_mul _ _ _
      _ = φ (1, 0) * φ (Polynomial.X, 0) := by rw [he_mk, Classical.choose_spec hx_pre]
      _ = φ ((1, 0) * (Polynomial.X, 0)) := (map_mul _ _ _).symm
      _ = φ (Polynomial.X, 0) := by
        congr 1
        exact Prod.ext (one_mul _) (zero_mul _)
  let ψ : B0 →ₐ[ℚ] D :=
    { toFun := fun p => e * Polynomial.aeval x p.1 + (1 - e) * algebraMap ℚ D p.2
      map_one' := by
        simp only [Prod.fst_one, Prod.snd_one, map_one, mul_one]
        ring
      map_mul' := fun p q => by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
        have he1 : e * (1 - e) = 0 := by linear_combination -he_sq
        have h1e : (1 - e) ^ 2 = 1 - e := by linear_combination he_sq
        calc
          e * (Polynomial.aeval x p.1 * Polynomial.aeval x q.1) +
              (1 - e) * (algebraMap ℚ D p.2 * algebraMap ℚ D q.2)
            = (e ^ 2) * (Polynomial.aeval x p.1 * Polynomial.aeval x q.1) +
                ((1 - e) ^ 2) * (algebraMap ℚ D p.2 * algebraMap ℚ D q.2) := by
              rw [he_sq, h1e]
          _ = (e * Polynomial.aeval x p.1 + (1 - e) * algebraMap ℚ D p.2) *
                (e * Polynomial.aeval x q.1 + (1 - e) * algebraMap ℚ D q.2) := by
              linear_combination -(Polynomial.aeval x p.1 * algebraMap ℚ D q.2 +
                algebraMap ℚ D p.2 * Polynomial.aeval x q.1) * he1
      map_zero' := by simp
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, map_add]
        ring
      commutes' := fun c => by
        change e * Polynomial.aeval x (algebraMap ℚ (Polynomial ℚ) c) +
          (1 - e) * algebraMap ℚ D c = algebraMap ℚ D c
        rw [AlgHom.commutes]
        ring }
  refine ⟨ψ, ?_⟩
  ext p
  rcases p with ⟨p1, c⟩
  change Ideal.Quotient.mk I (ψ (p1, c)) = φ (p1, c)
  have hp1 : Ideal.Quotient.mk I (e * Polynomial.aeval x p1) = φ (p1, 0) := by
    induction p1 using Polynomial.induction_on with
    | C a =>
      change Ideal.Quotient.mk I (e * Polynomial.aeval x (algebraMap ℚ (Polynomial ℚ) a)) =
        φ (algebraMap ℚ (Polynomial ℚ) a, 0)
      rw [AlgHom.commutes, map_mul]
      change Ideal.Quotient.mk I e * Ideal.Quotient.mk I (algebraMap ℚ D a) =
        φ (algebraMap ℚ (Polynomial ℚ) a, 0)
      rw [he_mk]
      have hcomm : Ideal.Quotient.mk I (algebraMap ℚ D a) = φ (algebraMap ℚ (Polynomial ℚ) a, a) := by
        have h1 := AlgHom.commutes φ a
        simpa [Ideal.Quotient.mkₐ_eq_mk] using h1.symm
      rw [hcomm, ← map_mul]
      congr 1
      exact Prod.ext (by simp) (by simp)
    | add f g hf hg =>
      rw [map_add, mul_add, map_add, hf, hg, ← map_add]
      congr 1
      exact Prod.ext (by simp) (by simp)
    | monomial n a ih =>
      have hmul_X : Polynomial.C a * Polynomial.X ^ (n + 1) =
          (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X := by
        rw [pow_succ, mul_assoc]
      rw [hmul_X, map_mul (Polynomial.aeval x), Polynomial.aeval_X]
      have hre : e * (Polynomial.aeval x (Polynomial.C a * Polynomial.X ^ n) * x) =
          (e * Polynomial.aeval x (Polynomial.C a * Polynomial.X ^ n)) * x := by ring
      rw [hre, map_mul, ih, hx_mk, ← map_mul]
      congr 1
      exact Prod.ext (by simp) (by simp)
  have hc : Ideal.Quotient.mk I ((1 - e) * algebraMap ℚ D c) = φ (0, c) := by
    rw [map_mul, map_sub, map_one, he_mk]
    have hcomm : Ideal.Quotient.mk I (algebraMap ℚ D c) = φ (algebraMap ℚ (Polynomial ℚ) c, c) := by
      have h1 := AlgHom.commutes φ c
      simpa [Ideal.Quotient.mkₐ_eq_mk] using h1.symm
    rw [hcomm, ← map_one φ, ← map_sub, ← map_mul]
    congr 1
    exact Prod.ext (by simp) (by simp)
  have hsplit : (p1, c) = (p1, 0) + (0, c) := Prod.ext (by simp) (by simp)
  change Ideal.Quotient.mk I (e * Polynomial.aeval x p1 + (1 - e) * algebraMap ℚ D c) = φ (p1, c)
  rw [map_add, hp1, hc, ← map_add, ← hsplit]

private lemma smoothlyLiftA0 : Algebra.FormallySmooth ℚ A0 := by
  rw [Algebra.FormallySmooth.iff_comp_surjective]
  intro D _ _ I hI φ
  have he0 : (φ (1, 0)) ^ 2 = φ (1, 0) := by
    rw [← map_pow]
    congr 1
    exact Prod.ext (by simp) (by simp)
  obtain ⟨e, he_sq, he_mk⟩ := liftIdemp I hI (φ (1, 0)) he0
  have hx0_pre : ∃ x0 : D, Ideal.Quotient.mk I x0 = φ (MvPolynomial.X 0, 0) :=
    Ideal.Quotient.mk_surjective _
  have hx1_pre : ∃ x1 : D, Ideal.Quotient.mk I x1 = φ (MvPolynomial.X 1, 0) :=
    Ideal.Quotient.mk_surjective _
  let x : Fin 2 → D := ![e * Classical.choose hx0_pre, e * Classical.choose hx1_pre]
  have hx_mk : ∀ j : Fin 2, Ideal.Quotient.mk I (x j) = φ (MvPolynomial.X j, 0) := fun j => by
    fin_cases j
    · calc
        Ideal.Quotient.mk I (x 0)
          = Ideal.Quotient.mk I (e * Classical.choose hx0_pre) := rfl
        _ = Ideal.Quotient.mk I e * Ideal.Quotient.mk I (Classical.choose hx0_pre) := map_mul _ _ _
        _ = φ (1, 0) * φ (MvPolynomial.X 0, 0) := by rw [he_mk, Classical.choose_spec hx0_pre]
        _ = φ ((1, 0) * (MvPolynomial.X 0, 0)) := (map_mul _ _ _).symm
        _ = φ (MvPolynomial.X 0, 0) := by
          congr 1
          exact Prod.ext (one_mul _) (zero_mul _)
    · calc
        Ideal.Quotient.mk I (x 1)
          = Ideal.Quotient.mk I (e * Classical.choose hx1_pre) := rfl
        _ = Ideal.Quotient.mk I e * Ideal.Quotient.mk I (Classical.choose hx1_pre) := map_mul _ _ _
        _ = φ (1, 0) * φ (MvPolynomial.X 1, 0) := by rw [he_mk, Classical.choose_spec hx1_pre]
        _ = φ ((1, 0) * (MvPolynomial.X 1, 0)) := (map_mul _ _ _).symm
        _ = φ (MvPolynomial.X 1, 0) := by
          congr 1
          exact Prod.ext (one_mul _) (zero_mul _)
  let ψ : A0 →ₐ[ℚ] D :=
    { toFun := fun p => e * MvPolynomial.aeval x p.1 + (1 - e) * algebraMap ℚ D p.2
      map_one' := by
        simp only [Prod.fst_one, Prod.snd_one, map_one, mul_one]
        ring
      map_mul' := fun p q => by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
        have he1 : e * (1 - e) = 0 := by linear_combination -he_sq
        have h1e : (1 - e) ^ 2 = 1 - e := by linear_combination he_sq
        calc
          e * (MvPolynomial.aeval x p.1 * MvPolynomial.aeval x q.1) +
              (1 - e) * (algebraMap ℚ D p.2 * algebraMap ℚ D q.2)
            = e ^ 2 * (MvPolynomial.aeval x p.1 * MvPolynomial.aeval x q.1) +
                (1 - e) ^ 2 * (algebraMap ℚ D p.2 * algebraMap ℚ D q.2) := by rw [he_sq, h1e]
          _ = (e * MvPolynomial.aeval x p.1 + (1 - e) * algebraMap ℚ D p.2) *
                (e * MvPolynomial.aeval x q.1 + (1 - e) * algebraMap ℚ D q.2) := by
              linear_combination -(MvPolynomial.aeval x p.1 * algebraMap ℚ D q.2 +
                algebraMap ℚ D p.2 * MvPolynomial.aeval x q.1) * he1
      map_zero' := by simp
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, map_add]
        ring
      commutes' := fun c => by
        change e * MvPolynomial.aeval x (algebraMap ℚ (MvPolynomial (Fin 2) ℚ) c) +
          (1 - e) * algebraMap ℚ D c = algebraMap ℚ D c
        rw [AlgHom.commutes]
        ring }
  refine ⟨ψ, ?_⟩
  ext p
  rcases p with ⟨p1, c⟩
  change Ideal.Quotient.mk I (ψ (p1, c)) = φ (p1, c)
  have hp1 : Ideal.Quotient.mk I (e * MvPolynomial.aeval x p1) = φ (p1, 0) := by
    induction p1 using MvPolynomial.induction_on with
    | C a =>
      change Ideal.Quotient.mk I (e * MvPolynomial.aeval x (algebraMap ℚ _ a)) =
        φ (algebraMap ℚ _ a, 0)
      rw [AlgHom.commutes, map_mul]
      change Ideal.Quotient.mk I e * Ideal.Quotient.mk I (algebraMap ℚ D a) =
        φ (algebraMap ℚ _ a, 0)
      rw [he_mk]
      have hcomm : Ideal.Quotient.mk I (algebraMap ℚ D a) = φ (algebraMap ℚ _ a, a) := by
        have h1 := AlgHom.commutes φ a
        simpa [Ideal.Quotient.mkₐ_eq_mk] using h1.symm
      rw [hcomm, ← map_mul]
      congr 1
      exact Prod.ext (by simp) (by simp)
    | add f g hf hg =>
      rw [map_add, mul_add, map_add, hf, hg, ← map_add]
      congr 1
      exact Prod.ext (by simp) (by simp)
    | mul_X f j hf =>
      rw [map_mul (MvPolynomial.aeval x), MvPolynomial.aeval_X]
      have hmul_eq : e * (MvPolynomial.aeval x f * x j) = (e * MvPolynomial.aeval x f) * x j := by
        ring
      rw [hmul_eq, map_mul, hf, hx_mk j, ← map_mul]
      congr 1
      exact Prod.ext (by simp) (by simp)
  have hc : Ideal.Quotient.mk I ((1 - e) * algebraMap ℚ D c) = φ (0, c) := by
    rw [map_mul, map_sub, map_one, he_mk]
    have hcomm : Ideal.Quotient.mk I (algebraMap ℚ D c) = φ (algebraMap ℚ _ c, c) := by
      have h1 := AlgHom.commutes φ c
      simpa [Ideal.Quotient.mkₐ_eq_mk] using h1.symm
    rw [hcomm, ← map_one φ, ← map_sub, ← map_mul]
    congr 1
    exact Prod.ext (by simp) (by simp)
  have hsplit : (p1, c) = (p1, 0) + (0, c) := Prod.ext (by simp) (by simp)
  change Ideal.Quotient.mk I (e * MvPolynomial.aeval x p1 + (1 - e) * algebraMap ℚ D c) = φ (p1, c)
  rw [map_add, hp1, hc, ← map_add, ← hsplit]

private lemma finitePresB0 : Algebra.FinitePresentation ℚ B0 := by
  let f : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] B0 :=
    MvPolynomial.aeval ![(1, 0), (Polynomial.X, 0)]
  let emb : Polynomial ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ := Polynomial.aeval (MvPolynomial.X 1)
  have hf_emb : ∀ p : Polynomial ℚ, f (MvPolynomial.X 0 * emb p) = (p, 0) := by
    intro p
    induction p using Polynomial.induction_on with
    | C a =>
      have h1 : MvPolynomial.X 0 * emb (Polynomial.C a) =
          algebraMap ℚ (MvPolynomial (Fin 2) ℚ) a * MvPolynomial.X 0 := by
        change MvPolynomial.X 0 * emb (algebraMap ℚ (Polynomial ℚ) a) = _
        rw [AlgHom.commutes]
        ring
      rw [h1, map_mul, AlgHom.commutes]
      simp only [f, MvPolynomial.aeval_X, Matrix.cons_val_zero]
      exact Prod.ext (by simp [Polynomial.algebraMap_eq]) (by simp)
    | add p q hp hq =>
      rw [map_add, mul_add, map_add, hp, hq]
      exact Prod.ext (by simp) (by simp)
    | monomial k a ih =>
      have h1 : MvPolynomial.X 0 * emb (Polynomial.C a * Polynomial.X ^ (k + 1)) =
          (MvPolynomial.X 0 * emb (Polynomial.C a * Polynomial.X ^ k)) * MvPolynomial.X 1 := by
        rw [pow_succ, ← mul_assoc (Polynomial.C a), map_mul]
        simp only [emb, Polynomial.aeval_X]
        ring
      rw [h1, map_mul, ih]
      simp only [f, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact Prod.ext (by simp [pow_succ, mul_assoc]) (by simp)
  have hf_const : ∀ c : ℚ, f ((1 - MvPolynomial.X 0) * MvPolynomial.C c) = (0, c) := by
    intro c
    change f ((1 - MvPolynomial.X 0) * algebraMap ℚ (MvPolynomial (Fin 2) ℚ) c) = (0, c)
    rw [map_mul, map_sub, map_one, AlgHom.commutes]
    simp only [f, MvPolynomial.aeval_X, Matrix.cons_val_zero]
    exact Prod.ext (by simp) (by simp)
  let S : Set (MvPolynomial (Fin 2) ℚ) :=
    {MvPolynomial.X 0 * (MvPolynomial.X 0 - 1), (1 - MvPolynomial.X 0) * MvPolynomial.X 1}
  let J : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span S
  refine ⟨⟨2, f, ?_, ?_⟩⟩
  · rintro ⟨p, c⟩
    refine ⟨MvPolynomial.X 0 * emb p + (1 - MvPolynomial.X 0) * MvPolynomial.C c, ?_⟩
    rw [map_add, hf_emb p, hf_const c]
    exact Prod.ext (by simp) (by simp)
  · have hrep : ∀ P : MvPolynomial (Fin 2) ℚ, ∃ (p : Polynomial ℚ) (c : ℚ),
        P - (MvPolynomial.X 0 * emb p + (1 - MvPolynomial.X 0) * MvPolynomial.C c) ∈ J := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C a =>
        refine ⟨Polynomial.C a, a, ?_⟩
        have hzero : MvPolynomial.C a -
            (MvPolynomial.X 0 * emb (Polynomial.C a) + (1 - MvPolynomial.X 0) * MvPolynomial.C a) = 0 := by
          change algebraMap ℚ _ a - (MvPolynomial.X 0 * emb (algebraMap ℚ _ a) +
            (1 - MvPolynomial.X 0) * algebraMap ℚ _ a) = 0
          rw [AlgHom.commutes]
          ring
        rw [hzero]
        exact J.zero_mem
      | add P Q hP_ih hQ_ih =>
        rcases hP_ih with ⟨p1, c1, h1⟩
        rcases hQ_ih with ⟨p2, c2, h2⟩
        refine ⟨p1 + p2, c1 + c2, ?_⟩
        have hadd : (P + Q) - (MvPolynomial.X 0 * emb (p1 + p2) +
            (1 - MvPolynomial.X 0) * MvPolynomial.C (c1 + c2)) =
            (P - (MvPolynomial.X 0 * emb p1 + (1 - MvPolynomial.X 0) * MvPolynomial.C c1)) +
            (Q - (MvPolynomial.X 0 * emb p2 + (1 - MvPolynomial.X 0) * MvPolynomial.C c2)) := by
          simp only [map_add]
          ring
        rw [hadd]
        exact J.add_mem h1 h2
      | mul_X P i hP_ih =>
        rcases hP_ih with ⟨p, c, hmem⟩
        have hg0 : MvPolynomial.X 0 * (MvPolynomial.X 0 - 1) ∈ J :=
          Ideal.subset_span (by simp [S])
        have hg1 : (1 - MvPolynomial.X 0) * MvPolynomial.X 1 ∈ J :=
          Ideal.subset_span (by simp [S])
        fin_cases i
        · refine ⟨p, 0, ?_⟩
          change P * MvPolynomial.X 0 -
              (MvPolynomial.X 0 * emb p + (1 - MvPolynomial.X 0) * MvPolynomial.C 0) ∈ J
          have hmul_mem : P * MvPolynomial.X 0 -
              (MvPolynomial.X 0 * emb p + (1 - MvPolynomial.X 0) * MvPolynomial.C c) *
                MvPolynomial.X 0 ∈ J := by
            rw [← sub_mul]
            exact J.mul_mem_right _ hmem
          have hid : (MvPolynomial.X 0 * emb p + (1 - MvPolynomial.X 0) * MvPolynomial.C c) *
              MvPolynomial.X 0 -
              (MvPolynomial.X 0 * emb p + (1 - MvPolynomial.X 0) * MvPolynomial.C 0) =
              (emb p - MvPolynomial.C c) * (MvPolynomial.X 0 * (MvPolynomial.X 0 - 1)) := by
            simp only [map_zero, mul_zero, add_zero]
            ring
          have h2 : (MvPolynomial.X 0 * emb p + (1 - MvPolynomial.X 0) * MvPolynomial.C c) *
              MvPolynomial.X 0 -
              (MvPolynomial.X 0 * emb p + (1 - MvPolynomial.X 0) * MvPolynomial.C 0) ∈ J := by
            rw [hid]
            exact J.mul_mem_left _ hg0
          convert J.add_mem hmul_mem h2 using 1
          ring
        · refine ⟨p * Polynomial.X, 0, ?_⟩
          change P * MvPolynomial.X 1 -
              (MvPolynomial.X 0 * emb (p * Polynomial.X) +
                (1 - MvPolynomial.X 0) * MvPolynomial.C 0) ∈ J
          have hmul_mem : P * MvPolynomial.X 1 -
              (MvPolynomial.X 0 * emb p + (1 - MvPolynomial.X 0) * MvPolynomial.C c) *
                MvPolynomial.X 1 ∈ J := by
            rw [← sub_mul]
            exact J.mul_mem_right _ hmem
          have hid : (MvPolynomial.X 0 * emb p + (1 - MvPolynomial.X 0) * MvPolynomial.C c) *
              MvPolynomial.X 1 -
              (MvPolynomial.X 0 * emb (p * Polynomial.X) +
                (1 - MvPolynomial.X 0) * MvPolynomial.C 0) =
              MvPolynomial.C c * ((1 - MvPolynomial.X 0) * MvPolynomial.X 1) := by
            simp only [emb, map_mul, Polynomial.aeval_X, map_zero, mul_zero, add_zero]
            ring
          have h2 : (MvPolynomial.X 0 * emb p + (1 - MvPolynomial.X 0) * MvPolynomial.C c) *
              MvPolynomial.X 1 -
              (MvPolynomial.X 0 * emb (p * Polynomial.X) +
                (1 - MvPolynomial.X 0) * MvPolynomial.C 0) ∈ J := by
            rw [hid]
            exact J.mul_mem_left _ hg1
          convert J.add_mem hmul_mem h2 using 1
          ring
    have hJ_le : J ≤ RingHom.ker f.toRingHom := by
      rw [Ideal.span_le]
      intro g hg
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl
      · change f (MvPolynomial.X 0 * (MvPolynomial.X 0 - 1)) = 0
        simp only [f, map_mul, map_sub, map_one, MvPolynomial.aeval_X, Matrix.cons_val_zero]
        exact Prod.ext (by simp) (by simp)
      · change f ((1 - MvPolynomial.X 0) * MvPolynomial.X 1) = 0
        simp only [f, map_mul, map_sub, map_one, MvPolynomial.aeval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        exact Prod.ext (by simp) (by simp)
    have hker : RingHom.ker f.toRingHom = J := by
      apply le_antisymm
      · intro P hP
        rcases hrep P with ⟨p, c, hsub⟩
        have hrem_ker : MvPolynomial.X 0 * emb p + (1 - MvPolynomial.X 0) * MvPolynomial.C c ∈
            RingHom.ker f.toRingHom := by
          simpa using (RingHom.ker f.toRingHom).sub_mem hP (hJ_le hsub)
        have hfrem : f (MvPolynomial.X 0 * emb p + (1 - MvPolynomial.X 0) * MvPolynomial.C c) = 0 :=
          hrem_ker
        rw [map_add, hf_emb p, hf_const c] at hfrem
        have hp0 : p = 0 := by simpa using congrArg Prod.fst hfrem
        have hc0 : c = 0 := by simpa using congrArg Prod.snd hfrem
        subst hp0; subst hc0
        simpa using hsub
      · exact hJ_le
    rw [hker]
    refine ⟨{MvPolynomial.X 0 * (MvPolynomial.X 0 - 1), (1 - MvPolynomial.X 0) * MvPolynomial.X 1}, ?_⟩
    simp [J, S]

private lemma finitePresA0 : Algebra.FinitePresentation ℚ A0 := by
  let f : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] A0 :=
    MvPolynomial.aeval ![(1, 0), (MvPolynomial.X 0, 0), (MvPolynomial.X 1, 0)]
  let emb : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
    MvPolynomial.rename Fin.succ
  have hf_emb : ∀ p : MvPolynomial (Fin 2) ℚ, f (MvPolynomial.X 0 * emb p) = (p, 0) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      have h1 : MvPolynomial.X 0 * emb (MvPolynomial.C a) =
          MvPolynomial.C a * MvPolynomial.X 0 := by
        simp only [emb, MvPolynomial.rename_C]
        ring
      rw [h1, map_mul]
      change MvPolynomial.aeval _ (algebraMap ℚ _ a) * f (MvPolynomial.X 0) = _
      rw [AlgHom.commutes]
      simp only [f, MvPolynomial.aeval_X, Matrix.cons_val_zero]
      exact Prod.ext (by simp [MvPolynomial.algebraMap_eq]) (by simp)
    | add p q hp hq =>
      rw [map_add, mul_add, map_add, hp, hq]
      exact Prod.ext (by simp) (by simp)
    | mul_X p j hp =>
      have h1 : MvPolynomial.X 0 * emb (p * MvPolynomial.X j) =
          (MvPolynomial.X 0 * emb p) * MvPolynomial.X j.succ := by
        simp only [emb, map_mul, MvPolynomial.rename_X]
        ring
      rw [h1, map_mul, hp]
      fin_cases j
      · change (p, 0) * f (MvPolynomial.X 1) = (p * MvPolynomial.X 0, 0)
        simp only [f, MvPolynomial.aeval_X, Matrix.cons_val_one]
        exact Prod.ext rfl (mul_zero 0)
      · change (p, 0) * f (MvPolynomial.X 2) = (p * MvPolynomial.X 1, 0)
        simp only [f, MvPolynomial.aeval_X, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        exact Prod.ext rfl (mul_zero 0)
  have hf_const : ∀ c : ℚ, f ((1 - MvPolynomial.X 0) * MvPolynomial.C c) = (0, c) := by
    intro c
    change f ((1 - MvPolynomial.X 0) * algebraMap ℚ (MvPolynomial (Fin 3) ℚ) c) = (0, c)
    rw [map_mul, map_sub, map_one, AlgHom.commutes]
    simp only [f, MvPolynomial.aeval_X, Matrix.cons_val_zero]
    exact Prod.ext (by simp) (by simp)
  let S : Set (MvPolynomial (Fin 3) ℚ) :=
    {MvPolynomial.X 0 * (MvPolynomial.X 0 - 1),
      (1 - MvPolynomial.X 0) * MvPolynomial.X 1,
      (1 - MvPolynomial.X 0) * MvPolynomial.X 2}
  let J : Ideal (MvPolynomial (Fin 3) ℚ) := Ideal.span S
  refine ⟨⟨3, f, ?_, ?_⟩⟩
  · rintro ⟨p, c⟩
    refine ⟨MvPolynomial.X 0 * emb p + (1 - MvPolynomial.X 0) * MvPolynomial.C c, ?_⟩
    rw [map_add, hf_emb p, hf_const c]
    exact Prod.ext (by simp) (by simp)
  · have hrep : ∀ P : MvPolynomial (Fin 3) ℚ, ∃ (p : MvPolynomial (Fin 2) ℚ) (c : ℚ),
        P - (MvPolynomial.X 0 * emb p + (1 - MvPolynomial.X 0) * MvPolynomial.C c) ∈ J := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C a =>
        refine ⟨MvPolynomial.C a, a, ?_⟩
        have hzero : MvPolynomial.C a -
            (MvPolynomial.X 0 * emb (MvPolynomial.C a) + (1 - MvPolynomial.X 0) * MvPolynomial.C a) = 0 := by
          simp only [emb, MvPolynomial.rename_C]
          ring
        rw [hzero]
        exact J.zero_mem
      | add P Q hP_ih hQ_ih =>
        rcases hP_ih with ⟨p1, c1, h1⟩
        rcases hQ_ih with ⟨p2, c2, h2⟩
        refine ⟨p1 + p2, c1 + c2, ?_⟩
        have hadd : (P + Q) - (MvPolynomial.X 0 * emb (p1 + p2) +
            (1 - MvPolynomial.X 0) * MvPolynomial.C (c1 + c2)) =
            (P - (MvPolynomial.X 0 * emb p1 + (1 - MvPolynomial.X 0) * MvPolynomial.C c1)) +
            (Q - (MvPolynomial.X 0 * emb p2 + (1 - MvPolynomial.X 0) * MvPolynomial.C c2)) := by
          simp only [map_add]
          ring
        rw [hadd]
        exact J.add_mem h1 h2
      | mul_X P i hP_ih =>
        rcases hP_ih with ⟨p, c, hmem⟩
        have hg0 : MvPolynomial.X 0 * (MvPolynomial.X 0 - 1) ∈ J :=
          Ideal.subset_span (by simp [S])
        have hg1 : (1 - MvPolynomial.X 0) * MvPolynomial.X 1 ∈ J :=
          Ideal.subset_span (by simp [S])
        have hg2 : (1 - MvPolynomial.X 0) * MvPolynomial.X 2 ∈ J :=
          Ideal.subset_span (by simp [S])
        fin_cases i
        · refine ⟨p, 0, ?_⟩
          change P * MvPolynomial.X 0 -
              (MvPolynomial.X 0 * emb p + (1 - MvPolynomial.X 0) * MvPolynomial.C 0) ∈ J
          have hmul_mem : P * MvPolynomial.X 0 -
              (MvPolynomial.X 0 * emb p + (1 - MvPolynomial.X 0) * MvPolynomial.C c) *
                MvPolynomial.X 0 ∈ J := by
            rw [← sub_mul]
            exact J.mul_mem_right _ hmem
          have hid : (MvPolynomial.X 0 * emb p + (1 - MvPolynomial.X 0) * MvPolynomial.C c) *
              MvPolynomial.X 0 -
              (MvPolynomial.X 0 * emb p + (1 - MvPolynomial.X 0) * MvPolynomial.C 0) =
              (emb p - MvPolynomial.C c) * (MvPolynomial.X 0 * (MvPolynomial.X 0 - 1)) := by
            simp only [map_zero, mul_zero, add_zero]
            ring
          have h2 : (MvPolynomial.X 0 * emb p + (1 - MvPolynomial.X 0) * MvPolynomial.C c) *
              MvPolynomial.X 0 -
              (MvPolynomial.X 0 * emb p + (1 - MvPolynomial.X 0) * MvPolynomial.C 0) ∈ J := by
            rw [hid]
            exact J.mul_mem_left _ hg0
          convert J.add_mem hmul_mem h2 using 1
          ring
        · refine ⟨p * MvPolynomial.X 0, 0, ?_⟩
          change P * MvPolynomial.X 1 -
              (MvPolynomial.X 0 * emb (p * MvPolynomial.X 0) +
                (1 - MvPolynomial.X 0) * MvPolynomial.C 0) ∈ J
          have hmul_mem : P * MvPolynomial.X 1 -
              (MvPolynomial.X 0 * emb p + (1 - MvPolynomial.X 0) * MvPolynomial.C c) *
                MvPolynomial.X 1 ∈ J := by
            rw [← sub_mul]
            exact J.mul_mem_right _ hmem
          have hid : (MvPolynomial.X 0 * emb p + (1 - MvPolynomial.X 0) * MvPolynomial.C c) *
              MvPolynomial.X 1 -
              (MvPolynomial.X 0 * emb (p * MvPolynomial.X 0) +
                (1 - MvPolynomial.X 0) * MvPolynomial.C 0) =
              MvPolynomial.C c * ((1 - MvPolynomial.X 0) * MvPolynomial.X 1) := by
            simp only [emb, map_mul, MvPolynomial.rename_X, Fin.succ_zero_eq_one,
              map_zero, mul_zero, add_zero]
            ring
          have h2 : (MvPolynomial.X 0 * emb p + (1 - MvPolynomial.X 0) * MvPolynomial.C c) *
              MvPolynomial.X 1 -
              (MvPolynomial.X 0 * emb (p * MvPolynomial.X 0) +
                (1 - MvPolynomial.X 0) * MvPolynomial.C 0) ∈ J := by
            rw [hid]
            exact J.mul_mem_left _ hg1
          convert J.add_mem hmul_mem h2 using 1
          ring
        · refine ⟨p * MvPolynomial.X 1, 0, ?_⟩
          change P * MvPolynomial.X 2 -
              (MvPolynomial.X 0 * emb (p * MvPolynomial.X 1) +
                (1 - MvPolynomial.X 0) * MvPolynomial.C 0) ∈ J
          have hmul_mem : P * MvPolynomial.X 2 -
              (MvPolynomial.X 0 * emb p + (1 - MvPolynomial.X 0) * MvPolynomial.C c) *
                MvPolynomial.X 2 ∈ J := by
            rw [← sub_mul]
            exact J.mul_mem_right _ hmem
          have hid : (MvPolynomial.X 0 * emb p + (1 - MvPolynomial.X 0) * MvPolynomial.C c) *
              MvPolynomial.X 2 -
              (MvPolynomial.X 0 * emb (p * MvPolynomial.X 1) +
                (1 - MvPolynomial.X 0) * MvPolynomial.C 0) =
              MvPolynomial.C c * ((1 - MvPolynomial.X 0) * MvPolynomial.X 2) := by
            simp only [emb, map_mul, MvPolynomial.rename_X, Fin.succ_one_eq_two,
              map_zero, mul_zero, add_zero]
            ring
          have h2 : (MvPolynomial.X 0 * emb p + (1 - MvPolynomial.X 0) * MvPolynomial.C c) *
              MvPolynomial.X 2 -
              (MvPolynomial.X 0 * emb (p * MvPolynomial.X 1) +
                (1 - MvPolynomial.X 0) * MvPolynomial.C 0) ∈ J := by
            rw [hid]
            exact J.mul_mem_left _ hg2
          convert J.add_mem hmul_mem h2 using 1
          ring
    have hJ_le : J ≤ RingHom.ker f.toRingHom := by
      rw [Ideal.span_le]
      intro g hg
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · change f (MvPolynomial.X 0 * (MvPolynomial.X 0 - 1)) = 0
        simp only [f, map_mul, map_sub, map_one, MvPolynomial.aeval_X, Matrix.cons_val_zero]
        exact Prod.ext (by simp) (by simp)
      · change f ((1 - MvPolynomial.X 0) * MvPolynomial.X 1) = 0
        simp only [f, map_mul, map_sub, map_one, MvPolynomial.aeval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        exact Prod.ext (by simp) (by simp)
      · change f ((1 - MvPolynomial.X 0) * MvPolynomial.X 2) = 0
        simp only [f, map_mul, map_sub, map_one, MvPolynomial.aeval_X, Matrix.cons_val_zero,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        exact Prod.ext (by simp) (by simp)
    have hker : RingHom.ker f.toRingHom = J := by
      apply le_antisymm
      · intro P hP
        rcases hrep P with ⟨p, c, hsub⟩
        have hrem_ker : MvPolynomial.X 0 * emb p + (1 - MvPolynomial.X 0) * MvPolynomial.C c ∈
            RingHom.ker f.toRingHom := by
          simpa using (RingHom.ker f.toRingHom).sub_mem hP (hJ_le hsub)
        have hfrem : f (MvPolynomial.X 0 * emb p + (1 - MvPolynomial.X 0) * MvPolynomial.C c) = 0 :=
          hrem_ker
        rw [map_add, hf_emb p, hf_const c] at hfrem
        have hp0 : p = 0 := by simpa using congrArg Prod.fst hfrem
        have hc0 : c = 0 := by simpa using congrArg Prod.snd hfrem
        subst hp0; subst hc0
        simpa using hsub
      · exact hJ_le
    rw [hker]
    refine ⟨{MvPolynomial.X 0 * (MvPolynomial.X 0 - 1),
      (1 - MvPolynomial.X 0) * MvPolynomial.X 1,
      (1 - MvPolynomial.X 0) * MvPolynomial.X 2}, ?_⟩
    simp [J, S]

private lemma ringKrullDim_le_zero_of_isField {R : Type} [CommRing R] [Nontrivial R]
    (hF : IsField R) : ringKrullDim R ≤ 0 := by
  have hsub : Subsingleton (PrimeSpectrum R) := by
    refine ⟨fun P Q => ?_⟩
    have heq : ∀ I : Ideal R, I.IsPrime → I = ⊥ := fun I hI => by
      by_contra hne
      have hgt : ⊥ < I := bot_lt_iff_ne_bot.mpr hne
      obtain ⟨x, hxI, hx0_not⟩ := SetLike.exists_of_lt hgt
      have hx0 : x ≠ 0 := fun h0 => hx0_not (h0 ▸ Ideal.zero_mem ⊥)
      obtain ⟨y, hy⟩ := hF.mul_inv_cancel hx0
      have h1 : (1 : R) ∈ I := by
        rw [← hy]
        exact I.mul_mem_right y hxI
      exact hI.ne_top (Ideal.eq_top_of_isUnit_mem I h1 isUnit_one)
    ext x
    rw [heq P.asIdeal P.isPrime, heq Q.asIdeal Q.isPrime]
  rw [ringKrullDim, Order.krullDim]
  refine iSup_le fun p => ?_
  by_cases hlen : p.length = 0
  · simp [hlen]
  · have hpos : 0 < p.length := Nat.pos_of_ne_zero hlen
    have hlt : p ⟨0, Nat.lt_succ_of_lt hpos⟩ < p ⟨1, Nat.succ_lt_succ hpos⟩ := p.step ⟨0, hpos⟩
    exact False.elim (ne_of_lt hlt (Subsingleton.elim _ _))

private lemma polyQ_prime_chain_lt {I1 I2 : Ideal (Polynomial ℚ)}
    (h1 : I1.IsPrime) (h1_ne : I1 ≠ ⊥) (h2 : I2.IsPrime) (h12 : I1 < I2) : False := by
  classical
  have h1_ex : ∃ d : ℕ, ∃ g : Polynomial ℚ, g ∈ I1 ∧ g ≠ 0 ∧ g.natDegree = d := by
    have hgt : ⊥ < I1 := bot_lt_iff_ne_bot.mpr h1_ne
    obtain ⟨g, hgI, hg0_not⟩ := SetLike.exists_of_lt hgt
    have hg0 : g ≠ 0 := fun h0 => hg0_not (h0 ▸ Ideal.zero_mem ⊥)
    exact ⟨g.natDegree, g, hgI, hg0, rfl⟩
  let d1 := Nat.find h1_ex
  obtain ⟨g1, hg1I, hg10, hdeg1⟩ := Nat.find_spec h1_ex
  have h2_ne : I2 ≠ ⊥ := fun h0 => h1_ne (le_antisymm (h0 ▸ h12.le) bot_le)
  have h2_ex : ∃ d : ℕ, ∃ g : Polynomial ℚ, g ∈ I2 ∧ g ≠ 0 ∧ g.natDegree = d := by
    have hgt : ⊥ < I2 := bot_lt_iff_ne_bot.mpr h2_ne
    obtain ⟨g, hgI, hg0_not⟩ := SetLike.exists_of_lt hgt
    have hg0 : g ≠ 0 := fun h0 => hg0_not (h0 ▸ Ideal.zero_mem ⊥)
    exact ⟨g.natDegree, g, hgI, hg0, rfl⟩
  let d2 := Nat.find h2_ex
  obtain ⟨g2, hg2I, hg20, hdeg2⟩ := Nat.find_spec h2_ex
  have hg2_deg : 0 < g2.natDegree := by
    by_contra h0
    have hdeg0 : g2.natDegree = 0 := by omega
    let c0 : ℚ := g2.coeff 0
    have hC : g2 = Polynomial.C c0 := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : c0 ≠ 0 := fun hc => hg20 (by rw [hC, hc, map_zero])
    have h1_mem : (1 : Polynomial ℚ) ∈ I2 := by
      have hinv : Polynomial.C (c0⁻¹) * g2 = 1 := by
        rw [hC, ← map_mul, inv_mul_cancel₀ hc0, map_one]
      rw [← hinv]
      exact I2.mul_mem_left _ hg2I
    exact h2.ne_top (Ideal.eq_top_of_isUnit_mem I2 h1_mem isUnit_one)
  have hdiv2 : ∀ f ∈ I2, ∃ q, f = q * g2 := by
    intro f hfI
    refine ⟨f / g2, ?_⟩
    have hdiv := EuclideanDomain.div_add_mod f g2
    have hmod_mem : f % g2 ∈ I2 := by
      have heq : f % g2 = f - g2 * (f / g2) := eq_sub_of_add_eq' hdiv
      rw [heq]
      exact I2.sub_mem hfI (I2.mul_mem_right _ hg2I)
    have hmod0 : f % g2 = 0 := by
      by_contra hne
      have hlt : (f % g2).natDegree < g2.natDegree := Polynomial.natDegree_mod_lt f hg2_deg.ne'
      have hge : d2 ≤ (f % g2).natDegree := Nat.find_min' h2_ex ⟨f % g2, hmod_mem, hne, rfl⟩
      omega
    rw [hmod0, add_zero, mul_comm] at hdiv
    exact hdiv.symm
  obtain ⟨q, hq⟩ := hdiv2 g1 (h12.le hg1I)
  have hmem : q * g2 ∈ I1 := hq ▸ hg1I
  rcases h1.mem_or_mem hmem with hqI1 | hg2I1
  · have hq0 : q ≠ 0 := fun h0 => hg10 (by rw [hq, h0, zero_mul])
    have hd_sum : g1.natDegree = q.natDegree + g2.natDegree := by
      rw [hq, Polynomial.natDegree_mul hq0 hg20]
    have hlt1 : q.natDegree < d1 := by omega
    exact Nat.find_min h1_ex hlt1 ⟨q, hqI1, hq0, rfl⟩
  · obtain ⟨f, hfI2, hfI1⟩ := SetLike.exists_of_lt h12
    obtain ⟨b, hb⟩ := hdiv2 f hfI2
    exact hfI1 (hb ▸ I1.mul_mem_left b hg2I1)

private lemma ringKrullDim_B0_le_one : ringKrullDim B0 ≤ 1 := by
  rw [ringKrullDim, Order.krullDim]
  refine iSup_le fun p => ?_
  by_contra hgt
  rw [not_le] at hgt
  have hlen : 2 ≤ p.length := by
    by_contra hlt
    have h1 : p.length ≤ 1 := by omega
    have hle : (p.length : WithBot ℕ∞) ≤ 1 := by exact_mod_cast h1
    exact (not_le_of_gt hgt) hle
  let P0 := (p ⟨0, by omega⟩).asIdeal
  let P1 := (p ⟨1, by omega⟩).asIdeal
  let P2 := (p ⟨2, by omega⟩).asIdeal
  have h01 : P0 < P1 := p.step ⟨0, by omega⟩
  have h12 : P1 < P2 := p.step ⟨1, by omega⟩
  have hp0 : P0.IsPrime := (p ⟨0, by omega⟩).isPrime
  have hp1 : P1.IsPrime := (p ⟨1, by omega⟩).isPrime
  have hp2 : P2.IsPrime := (p ⟨2, by omega⟩).isPrime
  have huniq10 : ∀ Q : Ideal B0, Q.IsPrime → (1, 0) ∈ Q →
      ∀ x : B0, x ∈ Q ↔ x.2 = 0 := fun Q hQ h10 ⟨f, c⟩ => by
    constructor
    · intro hmem
      by_contra hc
      have hf0 : (f, (0 : ℚ)) ∈ Q := by
        rw [show (f, (0 : ℚ)) = (f, 0) * (1, 0) from Prod.ext (by simp) (by simp)]
        exact Q.mul_mem_left _ h10
      have hc0 : ((0 : Polynomial ℚ), c) ∈ Q := by
        rw [show ((0 : Polynomial ℚ), c) = (f, c) - (f, 0) from Prod.ext (by simp) (by simp)]
        exact Q.sub_mem hmem hf0
      have h01' : ((0 : Polynomial ℚ), (1 : ℚ)) ∈ Q := by
        rw [show ((0 : Polynomial ℚ), (1 : ℚ)) = (0, c⁻¹) * (0, c) from
          Prod.ext (by simp) (by simp [hc])]
        exact Q.mul_mem_left _ hc0
      have h11 : ((1 : Polynomial ℚ), (1 : ℚ)) ∈ Q := by
        rw [show ((1 : Polynomial ℚ), (1 : ℚ)) = (1, 0) + (0, 1) from
          Prod.ext (by simp) (by simp)]
        exact Q.add_mem h10 h01'
      exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q h11 isUnit_one)
    · intro hc0
      dsimp at hc0
      subst hc0
      rw [show (f, (0 : ℚ)) = (f, 0) * (1, 0) from Prod.ext (by simp) (by simp)]
      exact Q.mul_mem_left _ h10
  have h10_or_01 : ∀ Q : Ideal B0, Q.IsPrime → (1, 0) ∈ Q ∨ (0, 1) ∈ Q := fun Q hQ => by
    apply hQ.mem_or_mem
    rw [show ((1 : Polynomial ℚ), (0 : ℚ)) * (0, 1) = (0 : B0) from Prod.ext (by simp) (by simp)]
    exact Q.zero_mem
  have h01_0 : (0, 1) ∈ P0 := by
    rcases h10_or_01 P0 hp0 with h10 | h01'
    · have h10_1 : (1, 0) ∈ P1 := h01.le h10
      have heq : P0 = P1 := by
        ext x
        rw [huniq10 P0 hp0 h10 x, huniq10 P1 hp1 h10_1 x]
      exact False.elim (ne_of_lt h01 heq)
    · exact h01'
  have h01_1 : (0, 1) ∈ P1 := h01.le h01_0
  have h01_2 : (0, 1) ∈ P2 := h12.le h01_1
  let slice : Ideal B0 → Ideal (Polynomial ℚ) := fun Q =>
    { carrier := {f : Polynomial ℚ | (f, 0) ∈ Q}
      zero_mem' := by change ((0 : Polynomial ℚ), (0 : ℚ)) ∈ Q; exact Q.zero_mem
      add_mem' := fun {a b} ha hb => by
        change (a + b, (0 : ℚ)) ∈ Q
        convert Q.add_mem ha hb using 1
        exact Prod.ext (by simp) (by simp)
      smul_mem' := fun a {f} hf => by
        change (a * f, (0 : ℚ)) ∈ Q
        rw [show (a * f, (0 : ℚ)) = (a, 0) * (f, 0) from Prod.ext (by simp) (by simp)]
        exact Q.mul_mem_left _ hf }
  have hslice_mem : ∀ Q : Ideal B0, (0, 1) ∈ Q → ∀ f c, (f, c) ∈ Q ↔ f ∈ slice Q := by
    intro Q hQ01 f c
    constructor
    · intro hfc
      have h0c : ((0 : Polynomial ℚ), c) ∈ Q := by
        rw [show ((0 : Polynomial ℚ), c) = (0, c) * (0, 1) from Prod.ext (by simp) (by simp)]
        exact Q.mul_mem_left _ hQ01
      change (f, (0 : ℚ)) ∈ Q
      rw [show (f, (0 : ℚ)) = (f, c) - (0, c) from Prod.ext (by simp) (by simp)]
      exact Q.sub_mem hfc h0c
    · intro hf
      have h0c : ((0 : Polynomial ℚ), c) ∈ Q := by
        rw [show ((0 : Polynomial ℚ), c) = (0, c) * (0, 1) from Prod.ext (by simp) (by simp)]
        exact Q.mul_mem_left _ hQ01
      rw [show (f, c) = (f, 0) + (0, c) from Prod.ext (by simp) (by simp)]
      exact Q.add_mem hf h0c
  have hslice_prime : ∀ Q : Ideal B0, Q.IsPrime → (0, 1) ∈ Q → (slice Q).IsPrime := by
    intro Q hQ hQ01
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1, (0 : ℚ)) ∈ Q := by
        have hmem : (1 : Polynomial ℚ) ∈ slice Q := by rw [htop]; trivial
        exact hmem
      have h11 : ((1 : Polynomial ℚ), (1 : ℚ)) ∈ Q := by
        rw [show ((1 : Polynomial ℚ), (1 : ℚ)) = (1, 0) + (0, 1) from
          Prod.ext (by simp) (by simp)]
        exact Q.add_mem h1 hQ01
      exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q h11 isUnit_one)
    · intro x y hxy
      have heq : (x, (0 : ℚ)) * (y, (0 : ℚ)) = (x * y, 0) :=
        Prod.ext rfl (mul_zero (0 : ℚ))
      have hmul : (x, (0 : ℚ)) * (y, (0 : ℚ)) ∈ Q := by
        rw [heq]
        exact hxy
      exact hQ.mem_or_mem hmul
  have hs01 : slice P0 < slice P1 := by
    refine lt_of_le_of_ne (fun f hf => h01.le hf) fun heq => ne_of_lt h01 ?_
    ext ⟨f, c⟩
    rw [hslice_mem P0 h01_0 f c, hslice_mem P1 h01_1 f c, heq]
  have hs12 : slice P1 < slice P2 := by
    refine lt_of_le_of_ne (fun f hf => h12.le hf) fun heq => ne_of_lt h12 ?_
    ext ⟨f, c⟩
    rw [hslice_mem P1 h01_1 f c, hslice_mem P2 h01_2 f c, heq]
  have hs1_ne_bot : slice P1 ≠ ⊥ := by
    intro hbot
    exact (not_le_of_gt hs01) (hbot ▸ bot_le)
  exact polyQ_prime_chain_lt (hslice_prime P1 hp1 h01_1) hs1_ne_bot
    (hslice_prime P2 hp2 h01_2) hs12

private lemma two_le_ringKrullDim_A0 : (2 : WithBot ℕ∞) ≤ ringKrullDim A0 := by
  let π0 : A0 →+* MvPolynomial (Fin 2) ℚ := RingHom.fst (MvPolynomial (Fin 2) ℚ) ℚ
  let π1 : A0 →+* Polynomial ℚ :=
    (MvPolynomial.aeval ![0, Polynomial.X]).toRingHom.comp π0
  let π2 : A0 →+* ℚ := (MvPolynomial.eval ![0, 0]).comp π0
  let P0 : PrimeSpectrum A0 := ⟨RingHom.ker π0, RingHom.ker_isPrime π0⟩
  let P1 : PrimeSpectrum A0 := ⟨RingHom.ker π1, RingHom.ker_isPrime π1⟩
  let P2 : PrimeSpectrum A0 := ⟨RingHom.ker π2, RingHom.ker_isPrime π2⟩
  have h01 : P0 < P1 := by
    refine lt_of_le_of_ne ?_ ?_
    · intro x hx
      change π1 x = 0
      change π0 x = 0 at hx
      simp [π1, hx]
    · intro heq
      have hmem : (MvPolynomial.X 0, 0) ∈ P1.asIdeal := by
        change π1 (MvPolynomial.X 0, 0) = 0
        simp [π1, π0]
      rw [← heq] at hmem
      have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) = 0 := hmem
      exact MvPolynomial.X_ne_zero 0 h0
  have h12 : P1 < P2 := by
    refine lt_of_le_of_ne ?_ ?_
    · intro x hx
      change π2 x = 0
      change π1 x = 0 at hx
      have hev := congrArg (Polynomial.eval 0) hx
      simp only [π2, π1, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.eval_zero] at hev ⊢
      have hcompat : ∀ q : MvPolynomial (Fin 2) ℚ,
          Polynomial.eval 0 (MvPolynomial.aeval ![0, Polynomial.X] q) =
            MvPolynomial.eval ![0, 0] q := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C a => simp
        | add f g hf hg => simp [hf, hg]
        | mul_X f j hf =>
          rw [map_mul, Polynomial.eval_mul, hf, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X]
          fin_cases j <;> simp
      rw [← hcompat (π0 x)]
      exact hev
    · intro heq
      have hmem : (MvPolynomial.X 1, 0) ∈ P2.asIdeal := by
        change π2 (MvPolynomial.X 1, 0) = 0
        simp [π2, π0]
      rw [← heq] at hmem
      change π1 (MvPolynomial.X 1, 0) = 0 at hmem
      simp only [π1, π0, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        RingHom.coe_fst, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hmem
      exact Polynomial.X_ne_zero hmem
  let chain : LTSeries (PrimeSpectrum A0) :=
    { length := 2
      toFun := ![P0, P1, P2]
      step := fun i => by
        fin_cases i
        · exact h01
        · exact h12 }
  rw [ringKrullDim, Order.krullDim]
  exact le_iSup (fun p : LTSeries (PrimeSpectrum A0) => (p.length : WithBot ℕ∞)) chain

private def B0W : Type := B0
private def A0W : Type := A0

private noncomputable instance : CommRing B0W := inferInstanceAs (CommRing B0)
private noncomputable instance : Algebra ℚ B0W := inferInstanceAs (Algebra ℚ B0)
private instance : Nontrivial B0W := inferInstanceAs (Nontrivial B0)
private noncomputable instance : CommRing A0W := inferInstanceAs (CommRing A0)
private noncomputable instance : Algebra ℚ A0W := inferInstanceAs (Algebra ℚ A0)
private instance : Nontrivial A0W := inferInstanceAs (Nontrivial A0)

end OMA.P_mo_507953

section
open scoped TensorProduct
open OMA.P_mo_507953 (B0W A0W)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507953.main) := by
  intro hmain
  let rBA : B0W →ₐ[ℚ] A0W :=
    { toFun := fun p => (Polynomial.aeval (MvPolynomial.X 0) (Prod.fst p), Prod.snd p)
      map_one' := by change (_ : OMA.P_mo_507953.A0) = 1; exact Prod.ext (map_one _) rfl
      map_mul' := fun p q => show ((_ : OMA.P_mo_507953.A0) = _) from Prod.ext (map_mul _ _ _) rfl
      map_zero' := by change (_ : OMA.P_mo_507953.A0) = 0; exact Prod.ext (map_zero _) rfl
      map_add' := fun p q => show ((_ : OMA.P_mo_507953.A0) = _) from Prod.ext (map_add _ _ _) rfl
      commutes' := fun c => show ((_ : OMA.P_mo_507953.A0) = _) from Prod.ext
        (by change Polynomial.aeval (MvPolynomial.X 0) (algebraMap ℚ _ c) = algebraMap ℚ _ c; rw [AlgHom.commutes])
        rfl }
  let rBC : B0W →ₐ[ℚ] ℚ :=
    { toFun := fun p => Prod.snd p
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let _ : Algebra B0W A0W := RingHom.toAlgebra rBA.toRingHom
  let _ : Algebra B0W ℚ := RingHom.toAlgebra rBC.toRingHom
  have _ : IsScalarTower ℚ B0W A0W := ⟨fun c b a => by
    have hba : ∀ x : B0W, ∀ y : A0W, x • y = rBA x * y := fun x y => Algebra.smul_def x y
    rw [hba, hba]
    show ((rBA (c • b) * a : A0W) : OMA.P_mo_507953.A0) =
      ((c • (rBA b * a) : A0W) : OMA.P_mo_507953.A0)
    apply Prod.ext
    · change (Polynomial.aeval (MvPolynomial.X 0)) (c • (Prod.fst b)) * (Prod.fst a) =
        c • ((Polynomial.aeval (MvPolynomial.X 0)) (Prod.fst b) * (Prod.fst a))
      simp only [Algebra.smul_def, Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq,
        map_mul, Polynomial.aeval_C]
      ring
    · change (c • (Prod.snd b)) * (Prod.snd a) = c • ((Prod.snd b) * (Prod.snd a))
      simp only [smul_eq_mul]
      ring⟩
  have _ : IsScalarTower ℚ B0W ℚ := ⟨fun c b q => by
    have hbq : ∀ x : B0W, ∀ y : ℚ, x • y = rBC x * y := fun x y => Algebra.smul_def x y
    rw [hbq, hbq]
    change (c • (Prod.snd b)) * q = c • ((Prod.snd b) * q)
    simp only [smul_eq_mul]
    ring⟩
  have _ : Algebra.Smooth ℚ B0W :=
    show Algebra.Smooth ℚ OMA.P_mo_507953.B0 from
      ⟨OMA.P_mo_507953.smoothlyLiftB0, OMA.P_mo_507953.finitePresB0⟩
  have _ : Algebra.Smooth ℚ A0W :=
    show Algebra.Smooth ℚ OMA.P_mo_507953.A0 from
      ⟨OMA.P_mo_507953.smoothlyLiftA0, OMA.P_mo_507953.finitePresA0⟩
  have _ : Algebra.Smooth ℚ ℚ := OMA.P_mo_507953.smoothQ
  let s : A0W →ₐ[ℚ] B0W :=
    { toFun := fun p => (MvPolynomial.aeval ![Polynomial.X, 0] (Prod.fst p), Prod.snd p)
      map_one' := by change (_ : OMA.P_mo_507953.B0) = 1; exact Prod.ext (map_one _) rfl
      map_mul' := fun p q => show ((_ : OMA.P_mo_507953.B0) = _) from Prod.ext (map_mul _ _ _) rfl
      map_zero' := by change (_ : OMA.P_mo_507953.B0) = 0; exact Prod.ext (map_zero _) rfl
      map_add' := fun p q => show ((_ : OMA.P_mo_507953.B0) = _) from Prod.ext (map_add _ _ _) rfl
      commutes' := fun c => show ((_ : OMA.P_mo_507953.B0) = _) from Prod.ext
        (by change MvPolynomial.aeval ![Polynomial.X, 0] (algebraMap ℚ _ c) = algebraMap ℚ _ c; rw [AlgHom.commutes])
        rfl }
  have hs_inv : s.comp (IsScalarTower.toAlgHom ℚ B0W A0W) = AlgHom.id ℚ B0W := by
    refine AlgHom.ext fun p => ?_
    rcases (p : OMA.P_mo_507953.B0) with ⟨p1, c⟩
    change ((MvPolynomial.aeval ![Polynomial.X, 0] (Polynomial.aeval (MvPolynomial.X 0) p1), c) :
        OMA.P_mo_507953.B0) = (p1, c)
    congr 1
    induction p1 using Polynomial.induction_on with
    | C a =>
      change MvPolynomial.aeval ![Polynomial.X, 0] (Polynomial.aeval (MvPolynomial.X 0)
        (algebraMap ℚ _ a)) = algebraMap ℚ _ a
      rw [AlgHom.commutes, AlgHom.commutes]
    | add f g hf hg => simp [hf, hg]
    | monomial k a ih =>
      rw [pow_succ, ← mul_assoc (Polynomial.C a), map_mul, map_mul, Polynomial.aeval_X,
        MvPolynomial.aeval_X, Matrix.cons_val_zero, ih]
  let g : ℚ →ₐ[ℚ] B0W := Algebra.ofId ℚ B0W
  have hg_inv : (IsScalarTower.toAlgHom ℚ B0W ℚ).comp g = AlgHom.id ℚ ℚ :=
    AlgHom.ext fun c => by simp [g]
  let φA : A0W →ₐ[B0W] ℚ :=
    { toFun := fun p => Prod.snd p
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let liftB : (A0W ⊗[B0W] ℚ) →ₐ[B0W] ℚ :=
    Algebra.TensorProduct.lift φA (AlgHom.id B0W ℚ) (fun _ _ => mul_comm _ _)
  have liftB_one_tmul : ∀ x : ℚ, liftB ((1 : A0W) ⊗ₜ[B0W] x) = x := fun x => by
    let b : B0W := algebraMap ℚ B0W x
    have hba1 : b • (1 : A0W) = algebraMap B0W A0W b := by
      rw [Algebra.smul_def, mul_one]
    have hbq1 : b • (1 : ℚ) = x := by
      rw [Algebra.smul_def, mul_one]
      exact AlgHom.commutes rBC x
    have htm : (1 : A0W) ⊗ₜ[B0W] x = algebraMap B0W (A0W ⊗[B0W] ℚ) b := by
      rw [← hbq1, ← TensorProduct.smul_tmul, hba1]
      rfl
    rw [htm, AlgHom.commutes liftB]
    exact AlgHom.commutes rBC x
  let e : (A0W ⊗[B0W] ℚ) ≃ₐ[ℚ] ℚ :=
    { toFun := liftB
      invFun := fun c => (1 : A0W) ⊗ₜ[B0W] c
      left_inv := fun z => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a c =>
          dsimp only
          let mkA (p : MvPolynomial (Fin 2) ℚ) (q : ℚ) : A0W := (p, q)
          let mkB (p : Polynomial ℚ) (q : ℚ) : B0W := (p, q)
          let p1 : MvPolynomial (Fin 2) ℚ := Prod.fst a
          let d : ℚ := Prod.snd a
          have hzero : mkA p1 0 ⊗ₜ[B0W] c = (0 : A0W ⊗[B0W] ℚ) := by
            have h1 : mkA p1 0 = mkB 1 0 • mkA p1 0 := by
              rw [Algebra.smul_def]
              have hr : algebraMap B0W A0W (mkB 1 0) = mkA 1 0 :=
                show ((Polynomial.aeval (MvPolynomial.X 0) 1, (0 : ℚ)) : OMA.P_mo_507953.A0) = (1, 0) from
                  Prod.ext (map_one _) rfl
              rw [hr]
              have hprod : ((1, (0 : ℚ)) : OMA.P_mo_507953.A0) * ((p1, 0) : OMA.P_mo_507953.A0) = (p1, 0) :=
                Prod.ext (one_mul p1) (zero_mul (0 : ℚ))
              exact hprod.symm
            rw [h1, TensorProduct.smul_tmul]
            have h0 : mkB 1 0 • c = 0 := by
              rw [Algebra.smul_def]
              exact zero_mul c
            rw [h0, TensorProduct.tmul_zero]
          have hsplit : a = mkA p1 0 + mkA 0 d :=
            show (a : OMA.P_mo_507953.A0) = (p1, 0) + (0, d) from
              Prod.ext (add_zero p1).symm (zero_add d).symm
          have hd : mkA 0 d ⊗ₜ[B0W] c = (1 : A0W) ⊗ₜ[B0W] (d * c) := by
            have h1 : mkA 0 d = mkB 0 d • (1 : A0W) := by
              rw [Algebra.smul_def]
              have hr : algebraMap B0W A0W (mkB 0 d) = mkA 0 d :=
                show ((Polynomial.aeval (MvPolynomial.X 0) 0, d) : OMA.P_mo_507953.A0) = (0, d) from
                  Prod.ext (map_zero _) rfl
              rw [hr, mul_one]
            rw [h1, TensorProduct.smul_tmul]
            have hc : mkB 0 d • c = d * c := by
              rw [Algebra.smul_def]
              rfl
            rw [hc]
          have ha_tmul : a ⊗ₜ[B0W] c = (1 : A0W) ⊗ₜ[B0W] (d * c) := by
            rw [hsplit, TensorProduct.add_tmul, hzero, zero_add, hd]
          rw [ha_tmul, liftB_one_tmul]
        | add x y hx hy =>
          dsimp only at hx hy ⊢
          rw [map_add, TensorProduct.tmul_add, hx, hy]
      right_inv := fun c => liftB_one_tmul c
      map_mul' := liftB.map_mul
      map_add' := liftB.map_add
      commutes' := fun c => by
        change liftB (algebraMap ℚ (A0W ⊗[B0W] ℚ) c) = c
        rw [IsScalarTower.algebraMap_apply ℚ B0W (A0W ⊗[B0W] ℚ) c, AlgHom.commutes liftB]
        rfl }
  have hSmoothT : Algebra.Smooth ℚ (A0W ⊗[B0W] ℚ) :=
    Algebra.Smooth.of_equiv e.symm
  have hNontrivT : Nontrivial (A0W ⊗[B0W] ℚ) := e.symm.injective.nontrivial
  have hFieldT : IsField (A0W ⊗[B0W] ℚ) := by
    refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {x} hx => ?_⟩
    have hex : e x ≠ 0 := fun h0 => hx (e.injective (by simpa using h0))
    refine ⟨e.symm ((e x)⁻¹), ?_⟩
    apply e.injective
    simp [mul_inv_cancel₀ hex]
  have hdim_eq := hmain ℚ A0W B0W ℚ ⟨s, hs_inv⟩ (Or.inl ⟨g, hg_inv⟩) hSmoothT hNontrivT
  have hT0 : ringKrullDim (A0W ⊗[B0W] ℚ) ≤ 0 := OMA.P_mo_507953.ringKrullDim_le_zero_of_isField hFieldT
  have hC0 : ringKrullDim ℚ ≤ 0 := OMA.P_mo_507953.ringKrullDim_le_zero_of_isField (Field.toIsField ℚ)
  have hB1 : ringKrullDim B0W ≤ 1 := OMA.P_mo_507953.ringKrullDim_B0_le_one
  have hA2 : (2 : WithBot ℕ∞) ≤ ringKrullDim A0W := OMA.P_mo_507953.two_le_ringKrullDim_A0
  have hLHS : ringKrullDim (A0W ⊗[B0W] ℚ) + ringKrullDim B0W ≤ 1 := by
    have h1 := add_le_add hT0 hB1
    simpa using h1
  have hRHS : (2 : WithBot ℕ∞) ≤ ringKrullDim A0W + ringKrullDim ℚ := by
    have hC_ge0 : (0 : WithBot ℕ∞) ≤ ringKrullDim ℚ := by
      rw [ringKrullDim, Order.krullDim]
      let single : LTSeries (PrimeSpectrum ℚ) :=
        { length := 0
          toFun := fun _ => ⊥
          step := fun i => Fin.elim0 i }
      exact le_iSup (fun p : LTSeries (PrimeSpectrum ℚ) => (p.length : WithBot ℕ∞)) single
    have h2 := add_le_add hA2 hC_ge0
    simpa using h2
  rw [hdim_eq] at hLHS
  have hcontr : (2 : WithBot ℕ∞) ≤ 1 := le_trans hRHS hLHS
  norm_num at hcontr
end
