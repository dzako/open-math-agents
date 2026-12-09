import OMAStatements.S_mo_250396

open OMA.S_mo_250396

namespace OMA.P_mo_250396

theorem inj : Module.Injective A A := by
  apply Module.Baer.injective
  intro I g
  rcases DualNumber.ideal_trichotomy I with rfl | rfl | rfl
  · refine ⟨0, fun x hx => ?_⟩
    have h : (⟨x, hx⟩ : (⊥ : Ideal A)) = 0 := Subtype.ext (by simpa using hx)
    rw [h]; simp
  · have he : (DualNumber.eps : A) ∈ Ideal.span {(DualNumber.eps : A)} := Ideal.subset_span rfl
    have h0 : (DualNumber.eps : A) * g ⟨DualNumber.eps, he⟩ = 0 := by
      have h1 : (DualNumber.eps : A) • (⟨DualNumber.eps, he⟩ : Ideal.span {(DualNumber.eps : A)}) = 0 :=
        Subtype.ext (by simp)
      have h2 := congrArg g h1
      rw [map_smul, map_zero] at h2
      simpa using h2
    have hf : (g ⟨DualNumber.eps, he⟩).fst = 0 := by
      have h3 := congrArg TrivSqZeroExt.snd h0
      simpa using h3
    refine ⟨LinearMap.toSpanSingleton A A (TrivSqZeroExt.inl (g ⟨DualNumber.eps, he⟩).snd), ?_⟩
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    have h4 : (⟨r * DualNumber.eps, hx⟩ : Ideal.span {(DualNumber.eps : A)}) = r • ⟨DualNumber.eps, he⟩ :=
      Subtype.ext (by simp)
    rw [h4, map_smul]
    simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul]
    ext
    · simp [hf]
    · simp [hf, mul_comm]
  · refine ⟨LinearMap.toSpanSingleton A A (g ⟨1, Submodule.mem_top⟩), fun x hx => ?_⟩
    have h : (⟨x, hx⟩ : (⊤ : Ideal A)) = x • ⟨1, Submodule.mem_top⟩ := Subtype.ext (by simp)
    rw [h, map_smul]
    simp [LinearMap.toSpanSingleton_apply]

theorem nss : ¬ IsSemisimpleRing A := by
  intro h
  have hr : IsReduced A := inferInstance
  have h1 : (DualNumber.eps : A) = 0 :=
    hr.eq_zero _ ⟨2, by rw [pow_two, DualNumber.eps_mul_eps]⟩
  have h2 := congrArg TrivSqZeroExt.snd h1
  simp at h2

def LL : A →ₗ[ℚ] A := (TrivSqZeroExt.inrHom ℚ ℚ).comp (TrivSqZeroExt.sndHom ℚ ℚ)

theorem LL_apply (x : A) : LL x = TrivSqZeroExt.inr x.snd := rfl

def dd : Derivation ℚ A A :=
  Derivation.mk' LL (by
    intro a b
    ext
    · simp [LL_apply]
    · simp [LL_apply, mul_comm])

theorem dd_ne : dd ≠ 0 := by
  intro h
  have h1 := congrArg (fun d : Derivation ℚ A A => (d DualNumber.eps).snd) h
  simp [dd, LL_apply] at h1

theorem dfst (d : Derivation ℚ A A) (a : A) : (d a).fst = 0 := by
  have h0 : (DualNumber.eps : A) * d DualNumber.eps = 0 := by
    have h1 : d ((DualNumber.eps : A) * DualNumber.eps) = 0 := by
      rw [DualNumber.eps_mul_eps, map_zero]
    rw [Derivation.leibniz] at h1
    have h2 := congrArg TrivSqZeroExt.snd h1
    ext
    · simp
    · simp at h2
      simpa using h2
  have hf : (d DualNumber.eps).fst = 0 := by
    have h3 := congrArg TrivSqZeroExt.snd h0
    simpa using h3
  have ha : a = a.fst • (1 : A) + a.snd • (DualNumber.eps : A) := by
    ext <;> simp
  rw [ha, map_add, Derivation.map_smul, Derivation.map_smul, Derivation.map_one_eq_zero]
  simp [hf]

end OMA.P_mo_250396

theorem OMA.solution : type_of% @OMA.S_mo_250396.main := by
  letI : Algebra A ℚ := TrivSqZeroExt.algebraBase ℚ ℚ
  have surj : Function.Surjective (Algebra.linearMap A ℚ) :=
    fun q => ⟨TrivSqZeroExt.inl q, rfl⟩
  refine ⟨inferInstance, ?_, OMA.P_mo_250396.inj, OMA.P_mo_250396.nss, ?_, ?_,
    ⟨OMA.P_mo_250396.dd, OMA.P_mo_250396.dd_ne⟩, OMA.P_mo_250396.dfst⟩
  · exact (inferInstance : Module.Finite ℚ (ℚ × ℚ))
  · exact Module.Finite.of_surjective (Algebra.linearMap A ℚ) surj
  · intro hp
    obtain ⟨s, hs⟩ := Module.projective_lifting_property (Algebra.linearMap A ℚ)
      (LinearMap.id : ℚ →ₗ[A] ℚ) surj
    have h1 : (s 1).fst = 1 := LinearMap.congr_fun hs 1
    have h2 : (DualNumber.eps : A) • (1 : ℚ) = 0 := by
      show (DualNumber.eps : A).fst * (1 : ℚ) = 0
      simp
    have h3 := congrArg s h2
    rw [map_smul, map_zero] at h3
    have h4 := congrArg TrivSqZeroExt.snd h3
    simp [h1] at h4
