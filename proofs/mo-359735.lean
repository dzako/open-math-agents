import OMAStatements.S_mo_359735

/-!
# Proof of MathOverflow 359735

We verify the one-dimensional quadrature formula `OMA.S_mo_359735.areaFromSides` for the area of
the intersection of the three focal ellipses of a nondegenerate triangle with side lengths
`a, b, c`.

For any `Oval` whose major sum strictly exceeds its focal distance, we characterize each vertical
section `{y | filled e (x, y)}` as the closed interval between the two components of `bounds e x`,
and then apply Tonelli's theorem (`Measure.prod_apply`) together with `Real.volume_Icc`.
-/

namespace OMA.S_mo_359735_proof

open MeasureTheory Set
open OMA.S_mo_359735

private lemma filled_measurableSet (e : Oval) :
    MeasurableSet {p : Pt | filled e p} := by
  have h1 : Continuous fun p : Pt =>
      Real.sqrt ((p.1 - e.mx + e.hx / 2) ^ 2 + (p.2 - e.my + e.hy / 2) ^ 2) :=
    Real.continuous_sqrt.comp (by fun_prop)
  have h2 : Continuous fun p : Pt =>
      Real.sqrt ((p.1 - e.mx - e.hx / 2) ^ 2 + (p.2 - e.my - e.hy / 2) ^ 2) :=
    Real.continuous_sqrt.comp (by fun_prop)
  exact (isClosed_le (h1.add h2) continuous_const).measurableSet

private lemma common_measurableSet (e f g : Oval) :
    MeasurableSet (common e f g) :=
  (filled_measurableSet e).inter ((filled_measurableSet f).inter (filled_measurableSet g))

private lemma focus_diff_sq_le (e : Oval) (x y : ℝ) :
    (Real.sqrt ((x - e.mx + e.hx / 2) ^ 2 + (y - e.my + e.hy / 2) ^ 2) -
      Real.sqrt ((x - e.mx - e.hx / 2) ^ 2 + (y - e.my - e.hy / 2) ^ 2)) ^ 2 ≤
      e.hx ^ 2 + e.hy ^ 2 := by
  set X := x - e.mx
  set Y := y - e.my
  set u := (X + e.hx / 2) ^ 2 + (Y + e.hy / 2) ^ 2
  set v := (X - e.hx / 2) ^ 2 + (Y - e.hy / 2) ^ 2
  set r₁ := Real.sqrt u
  set r₂ := Real.sqrt v
  set d := e.hx ^ 2 + e.hy ^ 2
  have hu : 0 ≤ u := by positivity
  have hv : 0 ≤ v := by positivity
  have hr1_sq : r₁ ^ 2 = u := Real.sq_sqrt hu
  have hr2_sq : r₂ ^ 2 = v := Real.sq_sqrt hv
  have hsq : (u + v - d) ^ 2 ≤ (2 * r₁ * r₂) ^ 2 := by
    have hid : (2 * r₁ * r₂) ^ 2 - (u + v - d) ^ 2 = 4 * (e.hx * Y - e.hy * X) ^ 2 := by
      calc (2 * r₁ * r₂) ^ 2 - (u + v - d) ^ 2
          = 4 * r₁ ^ 2 * r₂ ^ 2 - (u + v - d) ^ 2 := by ring
        _ = 4 * u * v - (u + v - d) ^ 2 := by rw [hr1_sq, hr2_sq]
        _ = 4 * (e.hx * Y - e.hy * X) ^ 2 := by dsimp [u, v, d]; ring
    linarith [sq_nonneg (e.hx * Y - e.hy * X)]
  have hle : u + v - d ≤ 2 * r₁ * r₂ := by
    by_cases hneg : u + v - d ≤ 0
    · linarith [show 0 ≤ 2 * r₁ * r₂ by positivity]
    · have hnonneg : 0 ≤ u + v - d := le_of_not_ge hneg
      exact (sq_le_sq₀ hnonneg (by positivity)).mp hsq
  calc (r₁ - r₂) ^ 2
      = r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ := by ring
    _ = u + v - 2 * r₁ * r₂ := by rw [hr1_sq, hr2_sq]
    _ ≤ d := by linarith

private lemma filled_iff_bounds (e : Oval) (hmaj : 0 < e.major)
    (hfoc : e.hx ^ 2 + e.hy ^ 2 < e.major ^ 2) (x y : ℝ) :
    filled e (x, y) ↔ (bounds e x).1 ≤ y ∧ y ≤ (bounds e x).2 := by
  set X := x - e.mx
  set Y := y - e.my
  set u := (X + e.hx / 2) ^ 2 + (Y + e.hy / 2) ^ 2
  set v := (X - e.hx / 2) ^ 2 + (Y - e.hy / 2) ^ 2
  set r₁ := Real.sqrt u
  set r₂ := Real.sqrt v
  set L := e.major
  set A := L ^ 2 - e.hy ^ 2
  set K := L ^ 2 - e.hx ^ 2 - e.hy ^ 2
  set D := L ^ 2 * K * (A / 4 - X ^ 2)
  have hu : 0 ≤ u := by positivity
  have hv : 0 ≤ v := by positivity
  have hr1_sq : r₁ ^ 2 = u := Real.sq_sqrt hu
  have hr2_sq : r₂ ^ 2 = v := Real.sq_sqrt hv
  have hK : 0 < K := by dsimp [K, L]; linarith
  have hA : 0 < A := by dsimp [A, L]; linarith [sq_nonneg e.hx]
  have hdiff : 0 < L ^ 2 - (r₁ - r₂) ^ 2 := by
    have hle := focus_diff_sq_le e x y
    change (r₁ - r₂) ^ 2 ≤ e.hx ^ 2 + e.hy ^ 2 at hle
    dsimp [L]
    linarith
  have hpos_fac : 0 < A * (L ^ 2 - (r₁ - r₂) ^ 2) := mul_pos hA hdiff
  have hid : A * (L ^ 2 - (r₁ - r₂) ^ 2) * (L ^ 2 - (r₁ + r₂) ^ 2) =
      4 * (D - (A * Y - e.hx * e.hy * X) ^ 2) := by
    calc A * (L ^ 2 - (r₁ - r₂) ^ 2) * (L ^ 2 - (r₁ + r₂) ^ 2)
        = A * ((L ^ 2 - r₁ ^ 2 - r₂ ^ 2) ^ 2 - 4 * r₁ ^ 2 * r₂ ^ 2) := by ring
      _ = A * ((L ^ 2 - u - v) ^ 2 - 4 * u * v) := by rw [hr1_sq, hr2_sq]
      _ = 4 * (D - (A * Y - e.hx * e.hy * X) ^ 2) := by
          dsimp [D, K, A, L, u, v]; ring
  have hfill_sq : filled e (x, y) ↔ (A * Y - e.hx * e.hy * X) ^ 2 ≤ D := by
    have hsum_nonneg : 0 ≤ r₁ + r₂ := by positivity
    have h1 : filled e (x, y) ↔ (r₁ + r₂) ^ 2 ≤ L ^ 2 := by
      change r₁ + r₂ ≤ L ↔ (r₁ + r₂) ^ 2 ≤ L ^ 2
      exact (sq_le_sq₀ hsum_nonneg hmaj.le).symm
    have h2 : (r₁ + r₂) ^ 2 ≤ L ^ 2 ↔
        0 ≤ A * (L ^ 2 - (r₁ - r₂) ^ 2) * (L ^ 2 - (r₁ + r₂) ^ 2) := by
      constructor
      · intro h
        exact mul_nonneg hpos_fac.le (sub_nonneg.mpr h)
      · intro h
        exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h hpos_fac)
    rw [h1, h2, hid]
    constructor <;> intro h <;> linarith
  rw [hfill_sq]
  dsimp [bounds]
  change (A * Y - e.hx * e.hy * X) ^ 2 ≤ D ↔
    (if D < 0 then ((1 : ℝ), (0 : ℝ)) else
      (e.my + (e.hx * e.hy * X - Real.sqrt D) / A,
       e.my + (e.hx * e.hy * X + Real.sqrt D) / A)).1 ≤ y ∧
    y ≤ (if D < 0 then ((1 : ℝ), (0 : ℝ)) else
      (e.my + (e.hx * e.hy * X - Real.sqrt D) / A,
       e.my + (e.hx * e.hy * X + Real.sqrt D) / A)).2
  split_ifs with hD
  · constructor <;> intro h <;> linarith [sq_nonneg (A * Y - e.hx * e.hy * X)]
  · have hD' : 0 ≤ D := not_lt.mp hD
    have hsqrt : (A * Y - e.hx * e.hy * X) ^ 2 ≤ D ↔
        |A * Y - e.hx * e.hy * X| ≤ Real.sqrt D := by
      have hsq := sq_le_sq₀ (abs_nonneg (A * Y - e.hx * e.hy * X)) (Real.sqrt_nonneg D)
      rw [sq_abs, Real.sq_sqrt hD'] at hsq
      exact hsq
    rw [hsqrt, abs_le]
    dsimp [Y]
    have hlo : e.my + (e.hx * e.hy * X - Real.sqrt D) / A ≤ y ↔
        -Real.sqrt D ≤ A * (y - e.my) - e.hx * e.hy * X := by
      have hsub : e.my + (e.hx * e.hy * X - Real.sqrt D) / A ≤ y ↔
          (e.hx * e.hy * X - Real.sqrt D) / A ≤ y - e.my := by
        constructor <;> intro h <;> linarith
      have hdiv : (e.hx * e.hy * X - Real.sqrt D) / A ≤ y - e.my ↔
          e.hx * e.hy * X - Real.sqrt D ≤ (y - e.my) * A := div_le_iff₀ hA
      rw [hsub, hdiv]
      constructor <;> intro h <;> linarith
    have hhi : y ≤ e.my + (e.hx * e.hy * X + Real.sqrt D) / A ↔
        A * (y - e.my) - e.hx * e.hy * X ≤ Real.sqrt D := by
      have hsub : y ≤ e.my + (e.hx * e.hy * X + Real.sqrt D) / A ↔
          y - e.my ≤ (e.hx * e.hy * X + Real.sqrt D) / A := by
        constructor <;> intro h <;> linarith
      have hdiv : y - e.my ≤ (e.hx * e.hy * X + Real.sqrt D) / A ↔
          (y - e.my) * A ≤ e.hx * e.hy * X + Real.sqrt D := le_div_iff₀ hA
      rw [hsub, hdiv]
      constructor <;> intro h <;> linarith
    rw [hlo, hhi]

private lemma common_eq_integral (e f g : Oval)
    (he₁ : 0 < e.major) (he₂ : e.hx ^ 2 + e.hy ^ 2 < e.major ^ 2)
    (hf₁ : 0 < f.major) (hf₂ : f.hx ^ 2 + f.hy ^ 2 < f.major ^ 2)
    (hg₁ : 0 < g.major) (hg₂ : g.hx ^ 2 + g.hy ^ 2 < g.major ^ 2) :
    volume (common e f g) = ∫⁻ x : ℝ, width e f g x := by
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply (common_measurableSet e f g)]
  refine lintegral_congr fun x => ?_
  have hsec : Prod.mk x ⁻¹' common e f g =
      Icc (max (bounds e x).1 (max (bounds f x).1 (bounds g x).1))
          (min (bounds e x).2 (min (bounds f x).2 (bounds g x).2)) := by
    ext y
    change (filled e (x, y) ∧ filled f (x, y) ∧ filled g (x, y)) ↔
      max (bounds e x).1 (max (bounds f x).1 (bounds g x).1) ≤ y ∧
      y ≤ min (bounds e x).2 (min (bounds f x).2 (bounds g x).2)
    rw [filled_iff_bounds e he₁ he₂, filled_iff_bounds f hf₁ hf₂,
      filled_iff_bounds g hg₁ hg₂]
    simp only [max_le_iff, le_min_iff]
    tauto
  rw [hsec, Real.volume_Icc]
  rfl

private lemma apex_sq_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hcab : c < a + b) (habc : a < b + c) (hbca : b < c + a) :
    (apexX a b c) ^ 2 + (apexY a b c) ^ 2 = b ^ 2 := by
  have hnonneg : 0 ≤ b ^ 2 - (apexX a b c) ^ 2 := by
    have h1 : 0 < b + c - a := by linarith
    have h2 : 0 < a + c - b := by linarith
    have h3 : 0 < a + b - c := by linarith
    have hnum : 0 < (a + b + c) * (b + c - a) * (a + c - b) * (a + b - c) := by positivity
    have hden : (0 : ℝ) < 4 * c ^ 2 := by positivity
    have hid : b ^ 2 - (apexX a b c) ^ 2 =
        (a + b + c) * (b + c - a) * (a + c - b) * (a + b - c) / (4 * c ^ 2) := by
      dsimp [apexX]
      field_simp [hc.ne']
      ring
    rw [hid]
    exact (div_pos hnum hden).le
  dsimp [apexY]
  rw [Real.sq_sqrt hnonneg]
  ring

private lemma abOval_valid {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hcab : c < a + b) :
    0 < (abOval a b c).major ∧
      (abOval a b c).hx ^ 2 + (abOval a b c).hy ^ 2 < (abOval a b c).major ^ 2 := by
  dsimp [abOval, oval]
  refine ⟨by linarith, ?_⟩
  nlinarith

private lemma bcOval_valid {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hcab : c < a + b) (habc : a < b + c) (hbca : b < c + a) :
    0 < (bcOval a b c).major ∧
      (bcOval a b c).hx ^ 2 + (bcOval a b c).hy ^ 2 < (bcOval a b c).major ^ 2 := by
  have hapex := apex_sq_eq ha hb hc hcab habc hbca
  have h2c : 2 * c * apexX a b c = b ^ 2 + c ^ 2 - a ^ 2 := by
    dsimp [apexX]
    field_simp [hc.ne']
  dsimp [bcOval, oval]
  refine ⟨by linarith, ?_⟩
  have hsq : (apexX a b c - c) ^ 2 + (apexY a b c - 0) ^ 2 = a ^ 2 := by
    calc (apexX a b c - c) ^ 2 + (apexY a b c - 0) ^ 2
        = ((apexX a b c) ^ 2 + (apexY a b c) ^ 2) - 2 * c * apexX a b c + c ^ 2 := by ring
      _ = b ^ 2 - (b ^ 2 + c ^ 2 - a ^ 2) + c ^ 2 := by rw [hapex, h2c]
      _ = a ^ 2 := by ring
  rw [hsq]
  nlinarith

private lemma caOval_valid {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hcab : c < a + b) (habc : a < b + c) (hbca : b < c + a) :
    0 < (caOval a b c).major ∧
      (caOval a b c).hx ^ 2 + (caOval a b c).hy ^ 2 < (caOval a b c).major ^ 2 := by
  have hapex := apex_sq_eq ha hb hc hcab habc hbca
  dsimp [caOval, oval]
  refine ⟨by linarith, ?_⟩
  have hsq : (0 - apexX a b c) ^ 2 + (0 - apexY a b c) ^ 2 = b ^ 2 := by
    calc (0 - apexX a b c) ^ 2 + (0 - apexY a b c) ^ 2
        = (apexX a b c) ^ 2 + (apexY a b c) ^ 2 := by ring
      _ = b ^ 2 := hapex
  rw [hsq]
  nlinarith

private lemma main_proof : type_of% @OMA.S_mo_359735.main := by
  intro a b c ha hb hc hcab habc hbca
  have hab := abOval_valid ha hb hc hcab
  have hbc := bcOval_valid ha hb hc hcab habc hbca
  have hca := caOval_valid ha hb hc hcab habc hbca
  exact common_eq_integral (abOval a b c) (bcOval a b c) (caOval a b c)
    hab.1 hab.2 hbc.1 hbc.2 hca.1 hca.2

end OMA.S_mo_359735_proof

open OMA.S_mo_359735_proof in
theorem OMA.solution : type_of% @OMA.S_mo_359735.main := main_proof
