import OMAStatements.S_mo_193757
import Mathlib

-- Proof of mo-193757: k-linear automorphisms of k((X)) preserve the X-adic valuation ring.
-- 1 + x with v x < 1 has l-th roots for all primes l other than p (Hensel), and only
-- elements of valuation one have roots of unboundedly many prime orders; so the image of
-- the maximal ideal lies in the valuation ring, the composed valuation is equivalent, and
-- the map is continuous at zero.

namespace OMA.P193757

open LaurentSeries PowerSeries Filter Topology WithZero

universe u

variable {K : Type u} [Field K]

lemma lt_one_le_exp (γ : ℤᵐ⁰) (h : γ < 1) : γ ≤ exp (-1 : ℤ) := by
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_le
  · rw [← exp_log h0] at h ⊢
    rw [← exp_zero, exp_lt_exp] at h
    rw [exp_le_exp]; omega

/-- a Laurent series of valuation below one is a power series without constant term -/
lemma lt_one_coe (x : K⸨X⸩) (hx : Valued.v x < 1) :
    ∃ F : K⟦X⟧, (F : K⸨X⸩) = x ∧ constantCoeff F = 0 := by
  obtain ⟨F, hF⟩ := (val_le_one_iff_eq_coe K x).1 hx.le
  refine ⟨F, hF, ?_⟩
  have h1 : Valued.v x ≤ exp (-(1 : ℤ)) := lt_one_le_exp _ hx
  have h2 := (valuation_le_iff_coeff_lt_eq_zero K).1 h1 0 (by norm_num)
  rw [← hF] at h2
  have h3 := coeff_coe_powerSeries F 0
  simp only [Nat.cast_zero] at h3
  rw [h3] at h2
  simpa using h2

lemma coe_lt_one (F : K⟦X⟧) (hF : constantCoeff F = 0) : Valued.v (F : K⸨X⸩) < 1 := by
  obtain ⟨G, rfl⟩ : PowerSeries.X ∣ F := PowerSeries.X_dvd_iff.mpr hF
  have hX : Valued.v (((PowerSeries.X : K⟦X⟧) : K⸨X⸩)) = exp (-1 : ℤ) := by
    simpa using valuation_X_pow K 1
  have hG : Valued.v ((G : K⟦X⟧) : K⸨X⸩) ≤ 1 := (val_le_one_iff_eq_coe K _).2 ⟨G, rfl⟩
  rw [PowerSeries.coe_mul, map_mul, hX]
  calc exp (-1 : ℤ) * Valued.v _ ≤ exp (-1 : ℤ) * 1 := by gcongr
    _ < 1 := by rw [mul_one, ← exp_zero, exp_lt_exp]; norm_num

/-- Hensel: n-th roots of 1 + F for F without constant term, n invertible. -/
lemma exists_root (n : ℕ) (hn : (n : K) ≠ 0) (F : K⟦X⟧) (hF : constantCoeff F = 0) :
    ∃ G : K⟦X⟧, G ^ n = 1 + F := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  let f : Polynomial K⟦X⟧ := Polynomial.X ^ n - Polynomial.C (1 + F)
  have hmon : f.Monic := Polynomial.monic_X_pow_sub_C _ hn0
  have h1 : f.eval 1 ∈ Ideal.span {(PowerSeries.X : K⟦X⟧)} := by
    rw [Ideal.mem_span_singleton]
    simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
      Polynomial.eval_C, sub_add_cancel_left]
    rw [dvd_neg]; exact PowerSeries.X_dvd_iff.mpr hF
  have h2 : IsUnit (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : K⟦X⟧)})
      (f.derivative.eval 1)) := by
    apply IsUnit.map
    simp only [f, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_C, sub_zero, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, mul_one]
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simpa using hn
  obtain ⟨G, hG, -⟩ := HenselianRing.is_henselian f hmon 1 h1 h2
  refine ⟨G, ?_⟩
  have := hG.eq_zero
  simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at this
  exact sub_eq_zero.mp this

/-- elements with roots of all prime orders except p have valuation one -/
lemma val_eq_one_of_roots (p : ℕ) (u : K⸨X⸩) (hu : u ≠ 0)
    (H : ∀ l : ℕ, l.Prime → l ≠ p → ∃ w : K⸨X⸩, w ^ l = u) : Valued.v u = 1 := by
  have hv : Valued.v u ≠ 0 := by simpa using hu
  set e := log (Valued.v u) with he
  obtain ⟨l, hl1, hl2⟩ := Nat.exists_infinite_primes (p + e.natAbs + 1)
  obtain ⟨w, hw⟩ := H l hl2 (by omega)
  have hw0 : w ≠ 0 := by rintro rfl; rw [zero_pow hl2.ne_zero] at hw; exact hu hw.symm
  have hvw : Valued.v w ≠ 0 := by simpa using hw0
  have : e = l • log (Valued.v w) := by
    rw [he, ← hw, map_pow, log_pow]
  have hdvd : (l : ℤ) ∣ e := ⟨log (Valued.v w), by rw [this, nsmul_eq_mul]⟩
  have he0 : e = 0 := by
    by_contra hne
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    simp only [Int.natAbs_natCast] at this
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) this
    omega
  rw [← exp_log hv, ← he, he0, exp_zero]

lemma sigma_one_add (p : ℕ) [Fact p.Prime] [CharP K p] (σ : K⸨X⸩ ≃ₐ[K] K⸨X⸩) (x : K⸨X⸩) (hx : Valued.v x < 1) :
    Valued.v (σ x) ≤ 1 := by
  obtain ⟨F, rfl, hF⟩ := lt_one_coe x hx
  have hroots : ∀ l : ℕ, l.Prime → l ≠ p → ∃ w : K⸨X⸩, w ^ l = σ (1 + (F : K⸨X⸩)) := by
    intro l hl hlp
    have hlK : (l : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      intro hd
      exact hlp ((Nat.prime_dvd_prime_iff_eq (Fact.out) hl).mp hd).symm
    obtain ⟨G, hG⟩ := exists_root l hlK F hF
    refine ⟨σ (G : K⸨X⸩), ?_⟩
    rw [← map_pow, ← map_pow, hG, map_add, map_one]
  have hne : σ (1 + (F : K⸨X⸩)) ≠ 0 := by
    rw [Ne, map_eq_zero_iff σ σ.injective]
    intro h0
    have := Valuation.map_one_add_of_lt Valued.v hx
    rw [h0, map_zero] at this
    exact zero_ne_one this
  have h1 := val_eq_one_of_roots p _ hne hroots
  rw [map_add, map_one] at h1
  by_contra hc
  push Not at hc
  have : Valued.v (1 + σ (F : K⸨X⸩)) = Valued.v (σ (F : K⸨X⸩)) :=
    Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact hc)
  rw [this] at h1
  rw [h1] at hc
  exact lt_irrefl _ hc

lemma sigma_le_one (p : ℕ) [Fact p.Prime] [CharP K p] (σ : K⸨X⸩ ≃ₐ[K] K⸨X⸩) (f : K⸨X⸩) (hf : Valued.v f ≤ 1) :
    Valued.v (σ f) ≤ 1 := by
  obtain ⟨F, rfl⟩ := (val_le_one_iff_eq_coe K f).1 hf
  set c := constantCoeff F with hc
  have hA : algebraMap K K⸨X⸩ c = ((PowerSeries.C c : K⟦X⟧) : K⸨X⸩) := by
    rw [HahnSeries.algebraMap_apply']
    congr 1
  have hdec : (F : K⸨X⸩) = algebraMap K K⸨X⸩ c + ((F - PowerSeries.C c : K⟦X⟧) : K⸨X⸩) := by
    rw [hA, map_sub]; abel
  rw [hdec, map_add, AlgEquiv.commutes]
  apply Valuation.map_add_le
  · rw [hA]; exact (val_le_one_iff_eq_coe K _).2 ⟨_, rfl⟩
  · apply sigma_one_add p σ
    apply coe_lt_one
    simp [hc]

lemma sigma_le_one_iff (p : ℕ) [Fact p.Prime] [CharP K p] (σ : K⸨X⸩ ≃ₐ[K] K⸨X⸩) (f : K⸨X⸩) :
    Valued.v (σ f) ≤ 1 ↔ Valued.v f ≤ 1 := by
  constructor
  · intro h
    have := sigma_le_one p σ.symm (σ f) h
    simpa using this
  · exact sigma_le_one p σ f

theorem main' (p : ℕ) [Fact p.Prime] [CharP K p] (σ : K⸨X⸩ ≃ₐ[K] K⸨X⸩) : Continuous σ := by
  have hequiv : (Valued.v.comap (σ : K⸨X⸩ →+* K⸨X⸩)).IsEquiv (Valued.v : Valuation K⸨X⸩ ℤᵐ⁰) := by
    apply Valuation.isEquiv_of_val_le_one
    intro x
    simp only [Valuation.comap_apply]
    exact sigma_le_one_iff p σ x
  apply continuous_of_tendsto_nhds_zero σ
  intro s hs
  rw [Valued.mem_nhds_zero] at hs
  obtain ⟨γ, hγ⟩ := hs
  rw [Filter.mem_map, Valued.mem_nhds_zero]
  obtain ⟨y, hy⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective
    (f := MonoidWithZeroHom.ofClass (Valued.v : Valuation K⸨X⸩ ℤᵐ⁰)) γ.1
  rw [← Valuation.restrict_def] at hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at hy
    exact γ.ne_zero hy.symm
  set g := σ.symm y with hg
  have hg0 : Valued.v.restrict g ≠ 0 := by
    rw [Ne, Valuation.zero_iff, hg, map_eq_zero_iff _ σ.symm.injective]; exact hy0
  refine ⟨Units.mk0 _ hg0, ?_⟩
  intro x hx
  simp only [Set.mem_ofPred_eq, Units.val_mk0, Valuation.restrict_lt_iff] at hx
  rw [Set.mem_preimage]
  apply hγ
  simp only [Set.mem_ofPred_eq]
  rw [← hy, Valuation.restrict_lt_iff]
  have := (hequiv.lt_iff_lt (x := x) (y := g)).2 hx
  simp only [Valuation.comap_apply, hg] at this
  simpa using this

end OMA.P193757

theorem OMA.solution : type_of% @OMA.S_mo_193757.main := by
  intro p _ k _ _ _ σ
  exact OMA.P193757.main' p σ
