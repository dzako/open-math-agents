import OMAStatements.S_mo_248014

/-!
For gamma equal to one, Gaussian Fourier inversion bounds the theta
ratio by an integral of a periodic function of the column sums.
Exponential decay of its mean permits a direct first moment argument.
-/

namespace OMA.R_mo_248014_R1

open MeasureTheory Filter Finset OMA.S_mo_248014

/-- Turn an exponential mean bound into a median bound. -/
def H1 : Prop :=
  ∀ (d n : ℕ) (f : (Fin d → Bool) → ℝ) (b : ℝ), 0 < b →
    (∀ x, 0 ≤ f x) →
    (∑ x, f x) ≤ (Fintype.card (Fin d → Bool) : ℝ) * b ^ n →
    1 / 2 ≤ signProbability d (fun x => f x ≤ 2 * b ^ n)

/-- Normalized Haar measure and the zero lattice point lower bound. -/
def H2 : Prop :=
  letI (n : ℕ) : MeasurableSpace (Orthogonal n) := borel _
  ∃ haar : (n : ℕ) → Measure (Orthogonal n),
    (∀ n, (haar n).IsHaarMeasure ∧ IsProbabilityMeasure (haar n)) ∧
    ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
      1 ≤ orthogonalAverage (haar n) (1 + M.transpose * M)

/-- Gaussian majorant via the atoms at zero and one of the discrete Gaussian. -/
def H3 : Prop :=
  let f := fun (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) =>
    ∫ t : Fin m → ℝ, (∏ i, (Real.sqrt Real.pi * Real.exp (-(Real.pi * t i)^2))) *
      Real.exp (- ∑ j : Fin n, Real.sin (Real.pi * ∑ i, t i * M i j)^2 / 10)
  0 < a₀ ∧ ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
    0 ≤ f m n M ∧ theta (1 + M.transpose * M) ≤ a₀ ^ n * f m n M

/-- Small probability of near-integral overlapping sums, in Laplace form. -/
def H4 : Prop :=
  let f := fun (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) =>
    ∫ t : Fin m → ℝ, (∏ i, (Real.sqrt Real.pi * Real.exp (-(Real.pi * t i)^2))) *
      Real.exp (- ∑ j : Fin n, Real.sin (Real.pi * ∑ i, t i * M i j)^2 / 10)
    ∀ (η ξ : ℝ), 0 < η → η < ξ →
    ∀ (ensemble : Ensemble) (m n : ℕ → ℕ),
      Monotone n → Tendsto n atTop atTop →
      (∀ t, m t < n t ∧ η ≤ (m t : ℝ) * Real.log (n t) / n t ∧
        (m t : ℝ) * Real.log (n t) / n t ≤ ξ) →
      ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ᶠ t in atTop,
        (∑ seed, f (m t) (n t) (signMatrix ensemble seed)) ≤
          (Fintype.card (Fin (seedCount ensemble (m t) (n t)) → Bool) : ℝ) * b ^ n t

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_248014.main := by
  let (n : ℕ) : MeasurableSpace (Orthogonal n) := borel _
  intro median haarBound fourier decay
  obtain ⟨haar,prob,lower⟩ := haarBound
  refine ⟨haar,prob,?_⟩
  intro η ξ hη hξ ens m n mono hn dims
  let f := fun (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) =>
    ∫ t : Fin m → ℝ, (∏ i, (Real.sqrt Real.pi * Real.exp (-(Real.pi * t i)^2))) *
      Real.exp (- ∑ j : Fin n, Real.sin (Real.pi * ∑ i, t i * M i j)^2 / 10)
  obtain ⟨ha,major⟩ := fourier
  obtain ⟨b,hb,hb1,mean⟩ := decay η ξ hη hξ ens m n mono hn dims
  obtain ⟨c,hbc,hc⟩ := exists_between hb1
  have hc0 := hb.trans hbc
  have hlim := (tendsto_pow_atTop_atTop_of_one_lt
    (show 1 < c / b from (one_lt_div hb).2 hbc)).comp hn
  obtain ⟨N,hN⟩ := eventually_atTop.1 (mean.and (hlim.eventually_ge_atTop 2))
  refine ⟨1,a₀*c,1/2,by norm_num,mul_pos ha hc0,by nlinarith,by norm_num,by norm_num,n N + 1,?_⟩
  intro t hnt
  have ht : N ≤ t := le_of_not_gt fun h => (Nat.not_lt_of_ge (mono h.le)) hnt
  let d := seedCount ens (m t) (n t)
  let F := fun s : Fin d → Bool => f (m t) (n t) (signMatrix ens s)
  have bound := median d (n t) F b hb (fun s => (major _ _ _).1) (hN t ht).1
  have pow : 2 ≤ (c / b) ^ n t := (hN t ht).2
  rw [div_pow,le_div_iff₀ (pow_pos hb _)] at pow
  apply bound.trans
  unfold signProbability
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro s hs
  obtain ⟨hu,hs⟩ := mem_filter.mp hs
  refine mem_filter.mpr ⟨hu,?_⟩
  let M : Matrix (Fin (m t)) (Fin (n t)) ℝ := signMatrix ens s
  simp only [one_smul]
  calc
    _ ≤ a₀ ^ n t * F s := (major _ _ M).2
    _ ≤ a₀ ^ n t * c ^ n t := mul_le_mul_of_nonneg_left (hs.trans pow) (by positivity)
    _ = (a₀ * c) ^ n t * 1 := by rw [mul_pow,mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (lower _ _ M) (by positivity)

end OMA.R_mo_248014_R1
