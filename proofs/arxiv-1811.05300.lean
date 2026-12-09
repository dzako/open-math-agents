import OMAStatements.S_arxiv_1811_05300
import Mathlib

namespace OMA.S_arxiv_1811_05300.Proof

open OMA.S_arxiv_1811_05300

private lemma one_le_frequency (n : ℕ) : (1 : ℝ) ≤ frequency n := by
  unfold frequency
  have h1 : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le (2 * n))
  have h2 : (1 : ℝ) ≤ Real.pi / 2 := by
    linarith [Real.pi_gt_three]
  nlinarith

private lemma nat_le_frequency (n : ℕ) : (n : ℝ) ≤ frequency n := by
  unfold frequency
  have h1 : (n : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by
    exact_mod_cast show n ≤ 2 * n + 1 by omega
  have h2 : (1 : ℝ) ≤ Real.pi / 2 := by
    linarith [Real.pi_gt_three]
  nlinarith

private lemma summable_heatWeight {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    Summable (heatWeight δ t) := by
  set s : ℝ := t * δ
  have hs : 0 < s := mul_pos ht hδ
  have hr0 : 0 ≤ Real.exp (-s) := le_of_lt (Real.exp_pos _)
  have hr1 : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) * (Real.exp (-s)) ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left (1 / 2)
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hgeom
  · unfold heatWeight
    positivity
  · unfold heatWeight
    have hfreq1 : (1 : ℝ) ≤ frequency n := one_le_frequency n
    have hfreqn : (n : ℝ) ≤ frequency n := nat_le_frequency n
    have hsq : (n : ℝ) ≤ frequency n ^ 2 := by nlinarith
    have hexp : Real.exp (-s * frequency n ^ 2) ≤ (Real.exp (-s)) ^ n := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hmul : (n : ℝ) * (-s) = -s * (n : ℝ) := by ring
      rw [hmul]
      exact mul_le_mul_of_nonpos_left hsq (by linarith)
    linarith

private lemma summable_heatWeight_mul_freq {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    Summable (fun n => heatWeight δ t n * frequency n) := by
  set s : ℝ := t * δ
  have hs : 0 < s := mul_pos ht hδ
  have hr0 : 0 ≤ Real.exp (-(s / 2)) := le_of_lt (Real.exp_pos _)
  have hr1 : Real.exp (-(s / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun n : ℕ => (1 / s) * (Real.exp (-(s / 2))) ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left (1 / s)
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hgeom
  · have hfreq1 : (1 : ℝ) ≤ frequency n := one_le_frequency n
    unfold heatWeight
    positivity
  · set a : ℝ := frequency n
    have ha1 : (1 : ℝ) ≤ a := one_le_frequency n
    have han : (n : ℝ) ≤ a := nat_le_frequency n
    have ha_pos : 0 < a := by linarith
    have hsq : (n : ℝ) ≤ a ^ 2 := by nlinarith
    have hsplit : Real.exp (-s * a ^ 2) =
        Real.exp (-(s / 2) * a ^ 2) * Real.exp (-(s / 2) * a ^ 2) := by
      rw [← Real.exp_add]
      ring_nf
    have hle1 : a * Real.exp (-(s / 2) * a ^ 2) ≤ 2 / s := by
      have hexp_ge : (s / 2) * a ≤ Real.exp ((s / 2) * a ^ 2) := by
        have hlin : (s / 2) * a ^ 2 + 1 ≤ Real.exp ((s / 2) * a ^ 2) :=
          Real.add_one_le_exp _
        have ha2 : a ≤ a ^ 2 := by nlinarith
        nlinarith
      have hpos_denom : 0 < (s / 2) * a := by positivity
      have hinv : Real.exp (-(s / 2) * a ^ 2) ≤ 1 / ((s / 2) * a) := by
        rw [show -(s / 2) * a ^ 2 = -((s / 2) * a ^ 2) by ring, Real.exp_neg, one_div]
        exact inv_anti₀ hpos_denom hexp_ge
      calc a * Real.exp (-(s / 2) * a ^ 2)
          ≤ a * (1 / ((s / 2) * a)) := mul_le_mul_of_nonneg_left hinv (le_of_lt ha_pos)
        _ = 2 / s := by field_simp [ne_of_gt hs, ne_of_gt ha_pos]
    have hle2 : Real.exp (-(s / 2) * a ^ 2) ≤ (Real.exp (-(s / 2))) ^ n := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hmul : (n : ℝ) * (-(s / 2)) = -(s / 2) * (n : ℝ) := by ring
      rw [hmul]
      exact mul_le_mul_of_nonpos_left hsq (by linarith)
    unfold heatWeight
    change Real.exp (-s * a ^ 2) / 2 * a ≤ 1 / s * Real.exp (-(s / 2)) ^ n
    rw [hsplit]
    calc Real.exp (-(s / 2) * a ^ 2) * Real.exp (-(s / 2) * a ^ 2) / 2 * a
        = (a * Real.exp (-(s / 2) * a ^ 2)) * Real.exp (-(s / 2) * a ^ 2) / 2 := by ring
      _ ≤ (2 / s) * (Real.exp (-(s / 2))) ^ n / 2 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact mul_le_mul hle1 hle2 (le_of_lt (Real.exp_pos _)) (by positivity)
      _ = 1 / s * Real.exp (-(s / 2)) ^ n := by ring

private lemma hasDerivAt_kernel_generic {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t)
    (trig trig' : ℝ → ℝ)
    (htrig : ∀ u : ℝ, HasDerivAt trig (trig' u) u)
    (hbnd : ∀ u : ℝ, |trig u| ≤ 1)
    (hbnd' : ∀ u : ℝ, |trig' u| ≤ 1)
    (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1) (x : ℝ) :
    HasDerivAt (fun z => ∑' n : ℕ, heatWeight δ t n * trig (frequency n * z) * c n)
      (∑' n : ℕ, heatWeight δ t n * (frequency n * trig' (frequency n * x)) * c n) x := by
  have hg : ∀ (n : ℕ) (z : ℝ), z ∈ (Set.univ : Set ℝ) →
      HasDerivAt (fun w => heatWeight δ t n * trig (frequency n * w) * c n)
        (heatWeight δ t n * (frequency n * trig' (frequency n * z)) * c n) z := by
    intro n z _
    have hmul : HasDerivAt (fun w : ℝ => frequency n * w) (frequency n) z := by
      simpa using (hasDerivAt_id z).const_mul (frequency n)
    have ht' : HasDerivAt (fun w : ℝ => trig (frequency n * w))
        (trig' (frequency n * z) * frequency n) z :=
      (htrig (frequency n * z)).comp z hmul
    exact ((ht'.const_mul (heatWeight δ t n)).mul_const (c n)).congr_deriv (by ring)
  have hg' : ∀ (n : ℕ) (z : ℝ), z ∈ (Set.univ : Set ℝ) →
      ‖heatWeight δ t n * (frequency n * trig' (frequency n * z)) * c n‖ ≤
        heatWeight δ t n * frequency n := by
    intro n z _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have hhw : 0 ≤ heatWeight δ t n := by unfold heatWeight; positivity
    have hfr : 0 ≤ frequency n := by linarith [one_le_frequency n]
    rw [abs_of_nonneg hhw, abs_of_nonneg hfr]
    calc heatWeight δ t n * (frequency n * |trig' (frequency n * z)|) * |c n|
        ≤ heatWeight δ t n * (frequency n * 1) * 1 := by
          gcongr
          · exact hbnd' _
          · exact hc n
      _ = heatWeight δ t n * frequency n := by ring
  have hg0 : Summable (fun n : ℕ => heatWeight δ t n * trig (frequency n * 0) * c n) := by
    refine Summable.of_norm_bounded (summable_heatWeight hδ ht) (fun n => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hhw : 0 ≤ heatWeight δ t n := by unfold heatWeight; positivity
    rw [abs_of_nonneg hhw]
    calc heatWeight δ t n * |trig (frequency n * 0)| * |c n|
        ≤ heatWeight δ t n * 1 * 1 := by
          gcongr
          · exact hbnd _
          · exact hc n
      _ = heatWeight δ t n := by ring
  exact hasDerivAt_tsum_of_isPreconnected (summable_heatWeight_mul_freq hδ ht)
    isOpen_univ isPreconnected_univ hg hg' (Set.mem_univ (0 : ℝ)) hg0 (Set.mem_univ x)

private lemma hasDerivAt_kernel_sin_fst {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun z => kernel Real.sin δ t z y)
      (∑' n : ℕ, heatWeight δ t n * (frequency n * Real.cos (frequency n * x)) *
        Real.sin (frequency n * y)) x :=
  hasDerivAt_kernel_generic hδ ht Real.sin Real.cos Real.hasDerivAt_sin
    Real.abs_sin_le_one Real.abs_cos_le_one (fun n => Real.sin (frequency n * y))
    (fun _ => Real.abs_sin_le_one _) x

private lemma hasDerivAt_kernel_cos_snd {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun z => kernel Real.cos δ t x z)
      (∑' n : ℕ, heatWeight δ t n * Real.cos (frequency n * x) *
        (-(frequency n * Real.sin (frequency n * y)))) y := by
  have h := hasDerivAt_kernel_generic hδ ht Real.cos (fun u => -Real.sin u)
    Real.hasDerivAt_cos Real.abs_cos_le_one (fun u => by rw [abs_neg]; exact Real.abs_sin_le_one u)
    (fun n => Real.cos (frequency n * x)) (fun _ => Real.abs_cos_le_one _) y
  have hfun : (fun z => kernel Real.cos δ t x z) =
      (fun z => ∑' n : ℕ, heatWeight δ t n * Real.cos (frequency n * z) *
        Real.cos (frequency n * x)) := by
    ext z; simp only [kernel]; congr 1; ext n; ring
  rw [hfun]
  refine h.congr_deriv ?_
  congr 1; ext n; ring

private lemma hasDerivAt_kernel_cos_fst {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun z => kernel Real.cos δ t z y)
      (∑' n : ℕ, heatWeight δ t n * (-(frequency n * Real.sin (frequency n * x))) *
        Real.cos (frequency n * y)) x := by
  have h := hasDerivAt_kernel_generic hδ ht Real.cos (fun u => -Real.sin u)
    Real.hasDerivAt_cos Real.abs_cos_le_one (fun u => by rw [abs_neg]; exact Real.abs_sin_le_one u)
    (fun n => Real.cos (frequency n * y)) (fun _ => Real.abs_cos_le_one _) x
  refine h.congr_deriv ?_
  congr 1; ext n; ring

private lemma hasDerivAt_kernel_sin_snd {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun z => kernel Real.sin δ t x z)
      (∑' n : ℕ, heatWeight δ t n * Real.sin (frequency n * x) *
        (frequency n * Real.cos (frequency n * y))) y := by
  have h := hasDerivAt_kernel_generic hδ ht Real.sin Real.cos Real.hasDerivAt_sin
    Real.abs_sin_le_one Real.abs_cos_le_one (fun n => Real.sin (frequency n * x))
    (fun _ => Real.abs_sin_le_one _) y
  have hfun : (fun z => kernel Real.sin δ t x z) =
      (fun z => ∑' n : ℕ, heatWeight δ t n * Real.sin (frequency n * z) *
        Real.sin (frequency n * x)) := by
    ext z; simp only [kernel]; congr 1; ext n; ring
  rw [hfun]
  refine h.congr_deriv ?_
  congr 1; ext n; ring

end OMA.S_arxiv_1811_05300.Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_05300.main := by
  intro δ t x y hδ ht _ _
  constructor
  · rw [(OMA.S_arxiv_1811_05300.Proof.hasDerivAt_kernel_sin_fst hδ ht x y).deriv,
        (OMA.S_arxiv_1811_05300.Proof.hasDerivAt_kernel_cos_snd hδ ht x y).deriv, ← tsum_neg]
    congr 1
    ext n
    ring
  · rw [(OMA.S_arxiv_1811_05300.Proof.hasDerivAt_kernel_cos_fst hδ ht x y).deriv,
        (OMA.S_arxiv_1811_05300.Proof.hasDerivAt_kernel_sin_snd hδ ht x y).deriv, ← tsum_neg]
    congr 1
    ext n
    ring
