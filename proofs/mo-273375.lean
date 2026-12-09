import OMAStatements.S_mo_273375
import Mathlib

namespace OMA.P_mo_273375
open Set MeasureTheory intervalIntegral

noncomputable def g (x : ℝ) : ℝ := (Real.pi * x / 2) / Real.sin (Real.pi * x / 2)

theorem g_meas : Measurable g := by unfold g; fun_prop

theorem g_bounds {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) : 1 ≤ g x ∧ g x ≤ Real.pi / 2 := by
  obtain ⟨h0, h1⟩ := hx
  have hpi := Real.pi_pos
  set t := Real.pi * x / 2 with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ Real.pi / 2 := by rw [ht]; nlinarith
  have hs0 : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith)
  have hs1 : Real.sin t ≤ t := Real.sin_le ht0.le
  have hs2 : 2 / Real.pi * t ≤ Real.sin t := Real.mul_le_sin ht0.le ht1
  unfold g
  rw [← ht]
  constructor
  · rw [le_div_iff₀ hs0]; linarith
  · rw [div_le_iff₀ hs0]
    have : 2 / Real.pi * t * (Real.pi / 2) = t := by field_simp
    nlinarith

theorem ii_of_bounded {φ : ℝ → ℝ} (hφ : Measurable φ) (M : ℝ) (hM : ∀ x ∈ Ioc (0:ℝ) 1, |φ x| ≤ M) :
    IntervalIntegrable φ volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine Measure.integrableOn_of_bounded (M := M) (by simp) hφ.aestronglyMeasurable ?_
  exact (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall (fun x hx => by
    simpa [Real.norm_eq_abs] using hM x hx))

theorem geom_int {a : ℝ → ℝ} (ha : Measurable a) (m c : ℝ) (hm : 0 < m) (hc : 0 ≤ c)
    (hab : ∀ x ∈ Ioc (0:ℝ) 1, m ≤ a x ∧ a x ≤ 1) :
    HasSum (fun k : ℕ => ∫ x in (0:ℝ)..1, c * (1 - a x) ^ k) (∫ x in (0:ℝ)..1, c / a x) := by
  have hsum : ∀ x ∈ Ioc (0:ℝ) 1, HasSum (fun k : ℕ => c * (1 - a x) ^ k) (c / a x) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hab x hx
    have := (hasSum_geometric_of_lt_one (by linarith : 0 ≤ 1 - a x) (by linarith : 1 - a x < 1)).mul_left c
    have e : c / a x = c * (1 - (1 - a x))⁻¹ := by rw [sub_sub_cancel, div_eq_mul_inv]
    rw [e]; exact this
  have hI : ∀ x, x ∈ Set.uIoc (0:ℝ) 1 ↔ x ∈ Ioc (0:ℝ) 1 := fun x => by
    rw [uIoc_of_le zero_le_one]
  apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun k x => c * (1 - a x) ^ k)
  · intro k; exact (Measurable.aestronglyMeasurable (by fun_prop))
  · intro k
    refine Filter.Eventually.of_forall (fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg]
    have := (hab x ((hI x).1 hx)).2
    exact mul_nonneg hc (pow_nonneg (by linarith) _)
  · exact Filter.Eventually.of_forall (fun x hx => (hsum x ((hI x).1 hx)).summable)
  · have h1 : IntervalIntegrable (fun x => c / a x) volume 0 1 := by
      apply ii_of_bounded (by fun_prop) (c / m)
      intro x hx
      obtain ⟨h1, h2⟩ := hab x hx
      rw [abs_of_nonneg (div_nonneg hc (by linarith))]
      exact div_le_div_of_nonneg_left hc hm h1
    apply h1.congr
    rw [uIoc_of_le zero_le_one]
    intro x hx
    exact (hsum x hx).tsum_eq.symm
  · exact Filter.Eventually.of_forall (fun x hx => hsum x ((hI x).1 hx))

theorem binom (a : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (-1:ℝ) ^ j * (k.choose j) * a ^ j = (1 - a) ^ k := by
  rw [show (1 - a) = -a + 1 by ring, add_pow]
  apply Finset.sum_congr rfl
  intro j _
  rw [neg_pow]; ring

theorem zpos (a : ℝ) (n j : ℕ) : a ^ (2 * ((n:ℤ) * (j:ℤ))) = (a ^ (2 * n)) ^ j := by
  rw [show (2 * ((n:ℤ) * (j:ℤ))) = ((2 * n * j : ℕ) : ℤ) by push_cast; ring, zpow_natCast, ← pow_mul]

theorem zneg (a : ℝ) (n j : ℕ) : a ^ (2 * (-(n:ℤ) * (j:ℤ))) = ((a ^ (2 * n))⁻¹) ^ j := by
  rw [show (2 * (-(n:ℤ) * (j:ℤ))) = -((2 * n * j : ℕ) : ℤ) by push_cast; ring, zpow_neg,
    zpow_natCast, pow_mul, inv_pow]

end OMA.P_mo_273375

open OMA.P_mo_273375 Set in
theorem OMA.solution : type_of% @OMA.S_mo_273375.main := by
  intro n
  simp only
  have hfdef : ∀ m : ℤ, OMA.S_mo_273375.f m = ∫ x in (0:ℝ)..1, g x ^ (2 * m) := fun m => rfl
  have hpi := Real.pi_pos
  set G : ℝ → ℝ := fun x => g x ^ (2 * n) with hG
  have hGm : Measurable G := by rw [hG]; exact g_meas.pow_const _
  have hGb : ∀ x ∈ Ioc (0:ℝ) 1, 1 ≤ G x ∧ G x ≤ (Real.pi / 2) ^ (2 * n) := by
    intro x hx
    obtain ⟨h1, h2⟩ := g_bounds hx
    exact ⟨one_le_pow₀ h1, pow_le_pow_left₀ (by linarith) h2 _⟩
  have hfpos : ∀ j : ℕ, OMA.S_mo_273375.f ((n:ℤ) * j) = ∫ x in (0:ℝ)..1, G x ^ j := by
    intro j; rw [hfdef]; simp only [zpos, hG]
  have hfneg : ∀ j : ℕ, OMA.S_mo_273375.f (-(n:ℤ) * j) = ∫ x in (0:ℝ)..1, (G x)⁻¹ ^ j := by
    intro j; rw [hfdef]; simp only [zneg, hG]
  have hfn : OMA.S_mo_273375.f n = ∫ x in (0:ℝ)..1, G x := by
    have := hfpos 1; simpa using this
  have hfmn : OMA.S_mo_273375.f (-(n:ℤ)) = ∫ x in (0:ℝ)..1, (G x)⁻¹ := by
    have := hfneg 1; simpa using this
  have hii : ∀ (φ : ℝ → ℝ), Measurable φ → (∃ M, ∀ x ∈ Ioc (0:ℝ) 1, |φ x| ≤ M) →
      IntervalIntegrable φ MeasureTheory.volume 0 1 := fun φ hφ ⟨M, hM⟩ => ii_of_bounded hφ M hM
  set w : ℝ := (2 / Real.pi) ^ (2 * n) with hw
  have hw0 : 0 < w := by positivity
  have hwG : ∀ x ∈ Ioc (0:ℝ) 1, w ≤ w * G x ∧ w * G x ≤ 1 := by
    intro x hx
    obtain ⟨h1, h2⟩ := hGb x hx
    refine ⟨le_mul_of_one_le_right hw0.le h1, ?_⟩
    calc w * G x ≤ w * (Real.pi / 2) ^ (2 * n) := mul_le_mul_of_nonneg_left h2 hw0.le
      _ = 1 := by rw [hw, ← mul_pow]; field_simp; simp
  constructor
  · -- first identity
    have key := geom_int (a := fun x => (G x)⁻¹) hGm.inv (((Real.pi / 2) ^ (2 * n))⁻¹) 1
      (by positivity) zero_le_one (fun x hx => by
        obtain ⟨h1, h2⟩ := hGb x hx
        exact ⟨inv_anti₀ (by linarith) h2, inv_le_one_of_one_le₀ h1⟩)
    rw [hfn]
    have e2 : (∫ x in (0:ℝ)..1, 1 / (G x)⁻¹) = ∫ x in (0:ℝ)..1, G x := by simp
    rw [← e2]
    convert key using 1
    funext k
    simp only [hfneg, one_mul]
    simp_rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum]
    · apply intervalIntegral.integral_congr
      intro x _
      simp only
      rw [← binom]
    · intro j _
      apply IntervalIntegrable.const_mul
      apply hii _ (by fun_prop)
      refine ⟨1, fun x hx => ?_⟩
      obtain ⟨h1, h2⟩ := hGb x hx
      rw [abs_of_nonneg (by positivity)]
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h1)
  · have key2 := geom_int (a := fun x => w * G x) (hGm.const_mul w) w w hw0 hw0.le hwG
    rw [hfmn]
    have e2 : (∫ x in (0:ℝ)..1, w / (w * G x)) = ∫ x in (0:ℝ)..1, (G x)⁻¹ := by
      apply intervalIntegral.integral_congr
      intro x _
      simp only
      rw [div_mul_eq_div_div, div_self hw0.ne', one_div]
    rw [← e2]
    convert key2 using 1
    funext k
    simp only [hfpos]
    simp_rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum, ← intervalIntegral.integral_const_mul]
    · apply intervalIntegral.integral_congr
      intro x _
      simp only
      rw [← binom]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_pow]; ring
    · intro j _
      apply IntervalIntegrable.const_mul
      apply hii _ (by fun_prop)
      refine ⟨((Real.pi / 2) ^ (2 * n)) ^ j, fun x hx => ?_⟩
      obtain ⟨h1, h2⟩ := hGb x hx
      rw [abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (by positivity) h2 _
