import OMAStatements.S_mo_403787
import Mathlib

-- Problem: Degree of parametrization of $\textrm{SO}_n$?
-- Upstream: formal-conjectures statements/mo-403787.lean:0 (declaration OMA.S_mo_403787.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_403787.main := by
  have hC : ∀ (n : ℕ) (p q : MvPolynomial (Fin n) ℂ), p ^ 2 + q ^ 2 = 1 →
      p = MvPolynomial.C (p.coeff 0) ∧ q = MvPolynomial.C (q.coeff 0) := by
    intro n p q h
    have hI : (MvPolynomial.C Complex.I : MvPolynomial (Fin n) ℂ) ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    set a : MvPolynomial (Fin n) ℂ := p + MvPolynomial.C Complex.I * q with ha
    set b : MvPolynomial (Fin n) ℂ := p - MvPolynomial.C Complex.I * q with hb
    have hab : a * b = 1 := by rw [ha, hb]; linear_combination h - q ^ 2 * hI
    have hua : IsUnit a := IsUnit.of_mul_eq_one b hab
    have hub : IsUnit b := IsUnit.of_mul_eq_one_right a hab
    obtain ⟨ra, -, hra⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hua
    obtain ⟨rb, -, hrb⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hub
    have hfix : ∀ (f : MvPolynomial (Fin n) ℂ) (c : ℂ), f = MvPolynomial.C c →
        f = MvPolynomial.C (f.coeff 0) := by
      intro f c hf
      rw [hf]
      simp
    have h2 : (MvPolynomial.C (1 / 2 : ℂ) : MvPolynomial (Fin n) ℂ) * 2 = 1 := by
      rw [← map_ofNat MvPolynomial.C 2, ← map_mul]
      norm_num
    have h2I : (MvPolynomial.C (1 / (2 * Complex.I)) : MvPolynomial (Fin n) ℂ) * 2 *
        MvPolynomial.C Complex.I = 1 := by
      rw [← map_ofNat MvPolynomial.C 2, ← map_mul, ← map_mul]
      rw [show 1 / (2 * Complex.I) * 2 * Complex.I = 1 by field_simp, map_one]
    constructor
    · apply hfix p ((ra + rb) / 2)
      calc p = MvPolynomial.C (1 / 2 : ℂ) * 2 * p := by rw [h2, one_mul]
        _ = MvPolynomial.C (1 / 2 : ℂ) * (a + b) := by rw [ha, hb]; ring
        _ = MvPolynomial.C ((ra + rb) / 2) := by
          rw [hra, hrb, ← map_add, ← map_mul]; congr 1; ring
    · apply hfix q ((ra - rb) / (2 * Complex.I))
      calc q = MvPolynomial.C (1 / (2 * Complex.I)) * 2 * MvPolynomial.C Complex.I * q := by
            rw [h2I, one_mul]
        _ = MvPolynomial.C (1 / (2 * Complex.I)) * (a - b) := by rw [ha, hb]; ring
        _ = MvPolynomial.C ((ra - rb) / (2 * Complex.I)) := by
          rw [hra, hrb, ← map_sub, ← map_mul]; congr 1; ring
  refine ⟨hC, ?_⟩
  intro n p q h
  set φ : MvPolynomial (Fin n) ℝ →+* MvPolynomial (Fin n) ℂ := MvPolynomial.map (algebraMap ℝ ℂ) with hφ
  have hinj : Function.Injective φ :=
    MvPolynomial.map_injective _ (algebraMap ℝ ℂ).injective
  have h' : φ p ^ 2 + φ q ^ 2 = 1 := by
    rw [← map_pow, ← map_pow, ← map_add, h, map_one]
  obtain ⟨hp, hq⟩ := hC n (φ p) (φ q) h'
  constructor
  · apply hinj
    calc φ p = MvPolynomial.C ((φ p).coeff 0) := hp
      _ = MvPolynomial.C (algebraMap ℝ ℂ (p.coeff 0)) := by rw [hφ, MvPolynomial.coeff_map]
      _ = φ (MvPolynomial.C (p.coeff 0)) := (MvPolynomial.map_C _ _).symm
  · apply hinj
    calc φ q = MvPolynomial.C ((φ q).coeff 0) := hq
      _ = MvPolynomial.C (algebraMap ℝ ℂ (q.coeff 0)) := by rw [hφ, MvPolynomial.coeff_map]
      _ = φ (MvPolynomial.C (q.coeff 0)) := (MvPolynomial.map_C _ _).symm

