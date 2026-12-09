import OMAStatements.S_mo_488521
import Mathlib

open AlgebraicGeometry CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_488521.main := by
  have hsurj : ∀ a : ℂ, Function.Surjective (Polynomial.evalRingHom a) :=
    fun a c => ⟨Polynomial.C c, by simp⟩
  refine ⟨?_, ?_, ?_, ?_, by simp, by simp, ?_⟩
  · show ConnectedSpace (PrimeSpectrum (Polynomial ℂ))
    infer_instance
  · intro h
    have h2 := congrArg (fun q : PrimeSpectrum (Polynomial ℂ) => q.asIdeal) h
    have hX : (Polynomial.X : Polynomial ℂ) ∈ RingHom.ker (Polynomial.evalRingHom (0:ℂ)) := by simp
    have hX' : (Polynomial.X : Polynomial ℂ) ∉ RingHom.ker (Polynomial.evalRingHom (1:ℂ)) := by simp
    have h3 : (OMA.S_mo_488521.point 0).asIdeal = RingHom.ker (Polynomial.evalRingHom (0:ℂ)) := rfl
    have h4 : (OMA.S_mo_488521.point 1).asIdeal = RingHom.ker (Polynomial.evalRingHom (1:ℂ)) := rfl
    try simp only at h2
    rw [h3, h4] at h2
    exact hX' (h2 ▸ hX)
  · exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2
      (RingHom.ker_isMaximal_of_surjective _ (hsurj 0))
  · exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2
      (RingHom.ker_isMaximal_of_surjective _ (hsurj 1))
  · rintro ⟨U, p, _, hU, u₀, u₁, _, _, t, ht, h0, h1⟩
    have hv : ∀ u : U, (U.Γevaluation u t) ^ 2 = U.Γevaluation u t := by
      intro u; rw [← map_pow, ht]
    have hopen : ∀ s : Γ(U, ⊤), IsOpen {u : U | U.Γevaluation u s ≠ 0} := by
      intro s
      have e : {u : U | U.Γevaluation u s ≠ 0} = (U.toRingedSpace.basicOpen s : Set U) := by
        ext u
        exact LocallyRingedSpace.Γevaluation_ne_zero_iff_mem_basicOpen _ u s
      rw [e]; exact (U.toRingedSpace.basicOpen s).isOpen
    have hcompl : {u : U | U.Γevaluation u t ≠ 0}ᶜ = {u : U | U.Γevaluation u (1 - t) ≠ 0} := by
      ext u
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, map_sub, map_one]
      have := hv u
      constructor
      · intro h; rw [h, sub_zero]; exact one_ne_zero
      · intro h
        have h2 : U.Γevaluation u t * (1 - U.Γevaluation u t) = 0 := by
          rw [mul_sub, mul_one, ← sq, this, sub_self]
        exact (mul_eq_zero.1 h2).resolve_right h
    have hclopen : IsClopen {u : U | U.Γevaluation u t ≠ 0} :=
      ⟨by rw [← isOpen_compl_iff, hcompl]; exact hopen _, hopen t⟩
    rcases isClopen_iff.1 hclopen with he | he
    · have : u₁ ∈ {u : U | U.Γevaluation u t ≠ 0} := by
        simp only [Set.mem_ofPred_eq, h1]; exact one_ne_zero
      rw [he] at this; exact this
    · have : u₀ ∈ {u : U | U.Γevaluation u t ≠ 0} := by rw [he]; trivial
      exact this h0
