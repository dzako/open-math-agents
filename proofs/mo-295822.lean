import OMAStatements.S_mo_295822
import Mathlib

theorem OMA.helper295822 {K : Type*} [Field K] [Algebra ℚ K] (z w : K)
    (h : OMA.S_mo_295822.ProportionalToRational ![1, z, w]) :
    ∃ q : ℚ, z = algebraMap ℚ K q := by
  obtain ⟨c, r, hr⟩ := h
  have h0 : (1 : K) = c * algebraMap ℚ K (r 0) := hr 0
  have h1 : z = c * algebraMap ℚ K (r 1) := hr 1
  have hr0 : algebraMap ℚ K (r 0) ≠ 0 := by
    intro h
    rw [h, mul_zero] at h0
    exact one_ne_zero h0
  refine ⟨r 1 / r 0, ?_⟩
  rw [h1, map_div₀, eq_div_iff hr0]
  linear_combination (-(algebraMap ℚ K (r 1))) * h0

theorem OMA.solution : type_of% @OMA.S_mo_295822.main := by
  intro K _ _ _ _ hK
  have hcard : Nat.card (K ≃ₐ[ℚ] K) = 3 := by rw [IsGalois.card_aut_eq_finrank, hK]
  haveI : Nontrivial (K ≃ₐ[ℚ] K) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨σ, hσ⟩ := exists_ne (1 : K ≃ₐ[ℚ] K)
  have h3 : ∀ z, σ (σ (σ z)) = z := by
    intro z
    have hp : σ ^ 3 = 1 := by rw [← hcard]; exact pow_card_eq_one'
    have := congrArg (fun f : K ≃ₐ[ℚ] K => f z) hp
    simpa [pow_succ, AlgEquiv.mul_apply] using this
  obtain ⟨s, hs⟩ : ∃ s, σ s ≠ s := by
    by_contra h
    push Not at h
    exact hσ (AlgEquiv.ext h)
  obtain ⟨q, hq⟩ : ∃ q : K, q = s * σ s / 2 := ⟨_, rfl⟩
  obtain ⟨t, htd⟩ : ∃ t : K, t = (q - σ q + σ (σ q)) / 2 := ⟨_, rfl⟩
  have ht : σ t = (σ q - σ (σ q) + q) / 2 := by
    rw [htd, map_div₀, map_add, map_sub, h3]
    congr 1
    exact map_ofNat σ 2
  refine ⟨σ, hσ, ![1, σ s, σ t], ![1, s, t], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp
  · show 2 * σ t * 1 - σ s * s + 2 * 1 * t = 0
    have h2 : (2 : K) ≠ 0 := by
      have := (algebraMap ℚ K).injective.ne (show (2 : ℚ) ≠ 0 by norm_num)
      simpa using this
    have hq' : 2 * q = s * σ s := by rw [hq]; field_simp
    have htd' : 2 * t = q - σ q + σ (σ q) := by rw [htd]; field_simp
    have ht' : 2 * σ t = σ q - σ (σ q) + q := by rw [ht]; field_simp
    linear_combination ht' + htd' + hq'
  · intro h
    obtain ⟨r, hr⟩ := OMA.helper295822 _ _ h
    apply hs
    apply σ.injective
    rw [hr, AlgEquiv.commutes]
  · intro h
    obtain ⟨r, hr⟩ := OMA.helper295822 _ _ h
    apply hs
    rw [hr, AlgEquiv.commutes]
