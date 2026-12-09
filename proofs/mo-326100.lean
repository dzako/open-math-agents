import OMAStatements.S_mo_326100
import Mathlib

-- Disproof of mo-326100, following the counterexample named in the statement's docstring
-- (there Spec Q(i) over Spec Q; here the same phenomenon with A = R, B = C):
-- every fiber C ⊗ K is nontrivial and reduced (C is separable over R), C is a field so its
-- only proper ideal is ⊥, and (C/⊥) ⊗ C has the nontrivial idempotent (1 + i ⊗ i)/2,
-- so its prime spectrum is disconnected.

namespace OMA.P_mo_326100

open scoped TensorProduct

theorem hyp (K : Type) [Field K] [Algebra ℝ K] :
    Nontrivial (ℂ ⊗[ℝ] K) ∧ IsReduced (ℂ ⊗[ℝ] K) := by
  refine ⟨Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain ℝ ℂ K
    (algebraMap ℝ ℂ).injective (algebraMap ℝ K).injective, ?_⟩
  have : Algebra.IsSeparable ℝ ℂ := inferInstance
  have : Algebra.FormallyUnramified ℝ ℂ := Algebra.FormallyUnramified.of_isSeparable ℝ ℂ
  have : Algebra.FormallyUnramified K (K ⊗[ℝ] ℂ) := inferInstance
  have : Module.Finite K (K ⊗[ℝ] ℂ) := inferInstance
  have : Algebra.EssFiniteType K (K ⊗[ℝ] ℂ) := inferInstance
  have : IsReduced (K ⊗[ℝ] ℂ) := Algebra.FormallyUnramified.isReduced_of_field K (K ⊗[ℝ] ℂ)
  exact isReduced_of_injective (Algebra.TensorProduct.comm ℝ ℂ K).toRingHom
    (Algebra.TensorProduct.comm ℝ ℂ K).injective

theorem not_conn (I : Ideal ℂ) (hI : I ≠ ⊤) :
    ¬ IsConnected (Set.univ : Set (PrimeSpectrum ((ℂ ⧸ I) ⊗[ℝ] ℂ))) := by
  have hbot : I = ⊥ := (Ideal.eq_bot_or_top I).resolve_right hI
  subst hbot
  let Q := ℂ ⧸ (⊥ : Ideal ℂ)
  let gPlus : Q →ₐ[ℝ] ℂ :=
    Ideal.Quotient.liftₐ ⊥ (AlgHom.id ℝ ℂ) (fun a ha => by
      rw [Ideal.mem_bot] at ha; simp [ha])
  let gMinus : Q →ₐ[ℝ] ℂ :=
    Ideal.Quotient.liftₐ ⊥ Complex.conjAe.toAlgHom (fun a ha => by
      rw [Ideal.mem_bot] at ha; simp [ha])
  let φp : Q ⊗[ℝ] ℂ →ₐ[ℝ] ℂ := Algebra.TensorProduct.lift gPlus (AlgHom.id ℝ ℂ)
    (fun _ _ => Commute.all _ _)
  let φm : Q ⊗[ℝ] ℂ →ₐ[ℝ] ℂ := Algebra.TensorProduct.lift gMinus (AlgHom.id ℝ ℂ)
    (fun _ _ => Commute.all _ _)
  let r : Q := Ideal.Quotient.mk ⊥ Complex.I
  let u : Q ⊗[ℝ] ℂ := r ⊗ₜ Complex.I
  let e : Q ⊗[ℝ] ℂ := (1 / 2 : ℝ) • (1 + u)
  have hr2 : r * r = -1 := by
    simp only [r, ← map_mul, Complex.I_mul_I, map_neg, map_one]
  have hu2 : u * u = 1 := by
    change (r ⊗ₜ[ℝ] Complex.I) * (r ⊗ₜ[ℝ] Complex.I) = 1
    rw [Algebra.TensorProduct.tmul_mul_tmul, hr2, Complex.I_mul_I, TensorProduct.neg_tmul,
      TensorProduct.tmul_neg, neg_neg]
    rfl
  have he : IsIdempotentElem e := by
    unfold IsIdempotentElem
    simp only [e, smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hu2]
    rw [show (1 : Q ⊗[ℝ] ℂ) + u + (u + 1) = (2 : ℝ) • (1 + u) by
      rw [two_smul]; abel]
    rw [smul_smul]; norm_num
  have hgp : gPlus r = Complex.I := by
    simp only [gPlus, r, Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk]
    rfl
  have hgm : gMinus r = -Complex.I := by
    simp only [gMinus, r, Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk]
    change Complex.conjAe Complex.I = -Complex.I
    simp
  have hφp : φp e = 0 := by
    have h1 : φp u = Complex.I * Complex.I := by
      simp only [u, φp, Algebra.TensorProduct.lift_tmul, hgp, AlgHom.id_apply]
    simp only [e, map_smul, map_add, map_one, h1, Complex.I_mul_I]
    norm_num
  have hφm : φm e = 1 := by
    have h1 : φm u = -Complex.I * Complex.I := by
      simp only [u, φm, Algebra.TensorProduct.lift_tmul, hgm, AlgHom.id_apply]
    simp only [e, map_smul, map_add, map_one, h1, neg_mul, Complex.I_mul_I, neg_neg]
    norm_num
  intro hconn
  have hclopen : IsClopen (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum (Q ⊗[ℝ] ℂ))) :=
    PrimeSpectrum.isClopen_iff.mpr ⟨e, he, rfl⟩
  let Pm : PrimeSpectrum (Q ⊗[ℝ] ℂ) := ⟨RingHom.ker φm.toRingHom, RingHom.ker_isPrime _⟩
  let Pp : PrimeSpectrum (Q ⊗[ℝ] ℂ) := ⟨RingHom.ker φp.toRingHom, RingHom.ker_isPrime _⟩
  have hPm : Pm ∈ (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum (Q ⊗[ℝ] ℂ))) := by
    change e ∉ RingHom.ker φm.toRingHom
    rw [RingHom.mem_ker]
    change φm e ≠ 0
    rw [hφm]; exact one_ne_zero
  have hsub := hconn.2.subset_isClopen hclopen ⟨Pm, Set.mem_univ _, hPm⟩
  have hPp := hsub (Set.mem_univ Pp)
  change e ∉ RingHom.ker φp.toRingHom at hPp
  apply hPp
  rw [RingHom.mem_ker]
  exact hφp

end OMA.P_mo_326100

open OMA.P_mo_326100 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326100.main) := by
  intro h
  obtain ⟨I, hI, -, hconn⟩ := h ℝ ℂ (fun K _ _ => hyp K)
  exact not_conn I hI (hconn ℂ)
