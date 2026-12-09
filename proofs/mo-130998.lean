import OMAStatements.S_mo_130998
import Mathlib

namespace OMA.P_mo_130998

open Metric Set Filter
open scoped ComplexConjugate Topology

noncomputable def mobius (a z : ℂ) : ℂ := (z + a) / (1 + conj a * z)

lemma norm_identity (a z : ℂ) :
    ‖1 + conj a * z‖ ^ 2 - ‖z + a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  have hsq (w : ℂ) : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * conj w :=
    (by rw [Complex.mul_conj, Complex.sq_norm] : w * conj w = ((‖w‖ ^ 2 : ℝ) : ℂ)).symm
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one, hsq,
    map_add, map_mul, map_one, Complex.conj_conj]
  ring

lemma denom_ne {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : 1 + conj a * z ≠ 0 := by
  have hmul : ‖conj a * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg a, norm_nonneg z]
  intro h
  have h1 : conj a * z = -1 := eq_neg_of_add_eq_zero_right h
  have h2 : ‖conj a * z‖ = 1 := by rw [h1, norm_neg, norm_one]
  linarith

lemma norm_mobius_sq {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1 - ‖mobius a z‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 + conj a * z‖ ^ 2 := by
  have hd : 0 < ‖1 + conj a * z‖ := norm_pos_iff.mpr (denom_ne ha hz)
  rw [mobius, norm_div, div_pow, one_sub_div (sq_pos_of_pos hd).ne', norm_identity]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7f562a39709bab0df3141a8f0a91ac3f126eed0/proofs/Bloch.blochConstant_lower_bound.lean#L45-L53 (via LTS Wiki)
theorem maps_mobius {a : ℂ} (ha : ‖a‖ < 1) :
    MapsTo (mobius a) (ball 0 1) (ball 0 1) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz ⊢
  rw [mobius, norm_div, div_lt_one (norm_pos_iff.mpr (denom_ne ha hz))]
  have hap : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hzp : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hsq : ‖z + a‖ ^ 2 < ‖1 + conj a * z‖ ^ 2 := by
    linarith [norm_identity a z, mul_pos hap hzp]
  nlinarith [norm_nonneg (z + a), norm_nonneg (1 + conj a * z)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7f562a39709bab0df3141a8f0a91ac3f126eed0/proofs/Bloch.blochConstant_lower_bound.lean#L57-L78 (via LTS Wiki)
theorem mobius_inverse {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    mobius (-a) (mobius a z) = z := by
  have hd := denom_ne ha hz
  have hza : ‖mobius a z‖ < 1 := mem_ball_zero_iff.mp
    (maps_mobius ha (mem_ball_zero_iff.mpr hz))
  have hdi := denom_ne (a := -a) (by simpa using ha) hza
  unfold mobius at *
  simp only [map_neg] at hdi ⊢
  apply (div_eq_iff hdi).mpr
  have hnum : z + a - a * (1 + conj a * z) =
      z * ((1 + conj a * z) - conj a * (z + a)) := by ring
  have hleft : (z + a) / (1 + conj a * z) + -a =
      (z + a - a * (1 + conj a * z)) / (1 + conj a * z) := by
    apply (eq_div_iff hd).mpr
    rw [add_mul, div_mul_cancel₀ _ hd]
    ring
  have hright : 1 + -conj a * ((z + a) / (1 + conj a * z)) =
      ((1 + conj a * z) - conj a * (z + a)) / (1 + conj a * z) := by
    apply (eq_div_iff hd).mpr
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hd]
    ring
  rw [hleft, hright, hnum, mul_div_assoc]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7f562a39709bab0df3141a8f0a91ac3f126eed0/proofs/Bloch.blochConstant_lower_bound.lean#L80-L94 (via LTS Wiki)
theorem hasDerivAt_mobius {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    HasDerivAt (mobius a)
      ((1 - (‖a‖ ^ 2 : ℝ) : ℂ) / (1 + conj a * z) ^ 2) z := by
  have hd := denom_ne ha hz
  have h := ((hasDerivAt_id z).add_const a).div
    (((hasDerivAt_id z).const_mul (conj a)).const_add 1) hd
  have he : conj a * a = (‖a‖ ^ 2 : ℝ) := by
    rw [mul_comm, Complex.mul_conj, Complex.sq_norm]
  have hv : 1 * (1 + conj a * id z) - (id z + a) * (conj a * 1) =
      1 - ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [← he]
    simp only [id_eq]
    ring
  rw [hv] at h
  exact h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7f562a39709bab0df3141a8f0a91ac3f126eed0/proofs/Bloch.blochConstant_lower_bound.lean#L278-L317 (via LTS Wiki)
theorem schwarzPick_cross {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (hgmap : MapsTo g (ball 0 1) (ball 0 1))
    {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    (1 - ‖g x‖ ^ 2) * (1 - ‖g y‖ ^ 2) * ‖1 - conj x * y‖ ^ 2 ≥
      (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) * ‖1 - conj (g x) * g y‖ ^ 2 := by
  have hx' : ‖g x‖ < 1 := mem_ball_zero_iff.mp (hgmap (mem_ball_zero_iff.mpr hx))
  have hy' : ‖g y‖ < 1 := mem_ball_zero_iff.mp (hgmap (mem_ball_zero_iff.mpr hy))
  let G : ℂ → ℂ := fun z => mobius (-(g x)) (g (mobius x z))
  have hd : DifferentiableOn ℂ G (ball 0 1) := by
    intro z hz
    have ht := hasDerivAt_mobius hx (mem_ball_zero_iff.mp hz)
    have htm := maps_mobius hx hz
    have hgt := hg.differentiableAt (isOpen_ball.mem_nhds htm)
    have hM := hasDerivAt_mobius (a := -(g x)) (by simpa using hx')
      (mem_ball_zero_iff.mp (hgmap htm))
    exact (hM.differentiableAt.comp z (hgt.comp z ht.differentiableAt)).differentiableWithinAt
  have hmap : MapsTo G (ball 0 1) (closedBall 0 1) :=
    fun z hz => ball_subset_closedBall
      (maps_mobius (a := -(g x)) (by simpa using hx')
        (hgmap (maps_mobius hx hz)))
  have h0 : G 0 = 0 := by simp [G, mobius]
  let u := mobius (-x) y
  have hu : u ∈ ball 0 1 := maps_mobius (a := -x) (by simpa using hx)
    (mem_ball_zero_iff.mpr hy)
  have hcomp : mobius x u = y := by
    simpa only [u, neg_neg] using
      mobius_inverse (a := -x) (by simpa using hx) hy
  have hn := Complex.norm_le_norm_of_mapsTo_ball hd hmap h0 (mem_ball_zero_iff.mp hu)
  have hs : 1 - ‖u‖ ^ 2 ≤ 1 - ‖mobius (-(g x)) (g y)‖ ^ 2 := by
    change ‖mobius (-(g x)) (g (mobius x u))‖ ≤ ‖u‖ at hn
    rw [hcomp] at hn
    nlinarith [norm_nonneg u, norm_nonneg (mobius (-(g x)) (g y))]
  dsimp [u] at hs
  rw [norm_mobius_sq (by simpa using hx) hy, norm_mobius_sq (by simpa using hx') hy'] at hs
  simp only [norm_neg, map_neg, neg_mul, ← sub_eq_add_neg] at hs
  have hp₁ : 0 < ‖1 - conj x * y‖ := norm_pos_iff.mpr <| by
    simpa [sub_eq_add_neg] using denom_ne (a := -x) (by simpa using hx) hy
  have hp₂ : 0 < ‖1 - conj (g x) * g y‖ := norm_pos_iff.mpr <| by
    simpa [sub_eq_add_neg] using denom_ne (a := -(g x)) (by simpa using hx') hy'
  exact (div_le_div_iff₀ (sq_pos_of_pos hp₁) (sq_pos_of_pos hp₂)).mp hs

lemma schwarzPick_closedBall {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1))
    (hφmap : MapsTo φ (ball 0 1) (closedBall 0 1))
    {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) * ‖φ x - φ y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  have hcross : (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) * ‖1 - conj (φ x) * φ y‖ ^ 2 ≤
      (1 - ‖φ x‖ ^ 2) * (1 - ‖φ y‖ ^ 2) * ‖1 - conj x * y‖ ^ 2 := by
    let r : ℕ → ℝ := fun n => 1 - 1 / ((n + 2 : ℝ))
    have hr_tend : Tendsto r atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      simpa [r] using tendsto_const_nhds.sub h0
    have hle_n : ∀ n : ℕ,
        (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) * ‖1 - conj ((r n : ℂ) * φ x) * ((r n : ℂ) * φ y)‖ ^ 2 ≤
          (1 - ‖(r n : ℂ) * φ x‖ ^ 2) * (1 - ‖(r n : ℂ) * φ y‖ ^ 2) * ‖1 - conj x * y‖ ^ 2 := by
      intro n
      have hrpos : 0 < r n := by
        dsimp [r]
        have : (1 : ℝ) / (n + 2 : ℝ) ≤ 1 / 2 := by gcongr; linarith
        linarith
      have hrlt : r n < 1 := by
        dsimp [r]
        have : 0 < (1 : ℝ) / (n + 2 : ℝ) := by positivity
        linarith
      have hd : DifferentiableOn ℂ (fun z => (r n : ℂ) * φ z) (ball 0 1) :=
        (differentiableOn_const _).mul hφ
      have hmap : MapsTo (fun z => (r n : ℂ) * φ z) (ball 0 1) (ball 0 1) := by
        intro z hz
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le]
        have hzle : ‖φ z‖ ≤ 1 := mem_closedBall_zero_iff.mp (hφmap hz)
        nlinarith
      exact schwarzPick_cross hd hmap hx hy
    have hc : Tendsto (fun n : ℕ => (r n : ℂ)) atTop (𝓝 (1 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 1).comp hr_tend
    have hx_t0 : Tendsto (fun n : ℕ => (r n : ℂ) * φ x) atTop (𝓝 (φ x)) := by
      simpa using hc.mul (tendsto_const_nhds (x := φ x))
    have hy_t0 : Tendsto (fun n : ℕ => (r n : ℂ) * φ y) atTop (𝓝 (φ y)) := by
      simpa using hc.mul (tendsto_const_nhds (x := φ y))
    have hlim_lhs : Tendsto (fun n : ℕ =>
        (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) * ‖1 - conj ((r n : ℂ) * φ x) * ((r n : ℂ) * φ y)‖ ^ 2)
        atTop (𝓝 ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) * ‖1 - conj (φ x) * φ y‖ ^ 2)) := by
      have hsub : Tendsto (fun n : ℕ => 1 - conj ((r n : ℂ) * φ x) * ((r n : ℂ) * φ y))
          atTop (𝓝 (1 - conj (φ x) * φ y)) :=
        (tendsto_const_nhds (x := (1 : ℂ))).sub
          (((Complex.continuous_conj.tendsto (φ x)).comp hx_t0).mul hy_t0)
      exact (tendsto_const_nhds (x := (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2))).mul (hsub.norm.pow 2)
    have hlim_rhs : Tendsto (fun n : ℕ =>
        (1 - ‖(r n : ℂ) * φ x‖ ^ 2) * (1 - ‖(r n : ℂ) * φ y‖ ^ 2) * ‖1 - conj x * y‖ ^ 2)
        atTop (𝓝 ((1 - ‖φ x‖ ^ 2) * (1 - ‖φ y‖ ^ 2) * ‖1 - conj x * y‖ ^ 2)) := by
      have hx_t : Tendsto (fun n : ℕ => 1 - ‖(r n : ℂ) * φ x‖ ^ 2) atTop (𝓝 (1 - ‖φ x‖ ^ 2)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).sub ((hx_t0.norm).pow 2)
      have hy_t : Tendsto (fun n : ℕ => 1 - ‖(r n : ℂ) * φ y‖ ^ 2) atTop (𝓝 (1 - ‖φ y‖ ^ 2)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).sub ((hy_t0.norm).pow 2)
      exact (hx_t.mul hy_t).mul (tendsto_const_nhds (x := ‖1 - conj x * y‖ ^ 2))
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hle_n)
  have hid1 : ‖1 - conj x * y‖ ^ 2 = ‖x - y‖ ^ 2 + (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) := by
    have h := norm_identity (-x) y
    simp only [map_neg, neg_mul, norm_neg, ← sub_eq_add_neg] at h
    rw [norm_sub_rev y x] at h
    linarith
  have hid2 : ‖1 - conj (φ x) * φ y‖ ^ 2 =
      ‖φ x - φ y‖ ^ 2 + (1 - ‖φ x‖ ^ 2) * (1 - ‖φ y‖ ^ 2) := by
    have h := norm_identity (-(φ x)) (φ y)
    simp only [map_neg, neg_mul, norm_neg, ← sub_eq_add_neg] at h
    rw [norm_sub_rev (φ y) (φ x)] at h
    linarith
  rw [hid1, hid2, mul_add, mul_add] at hcross
  have h1 : (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) * ‖φ x - φ y‖ ^ 2 ≤
      (1 - ‖φ x‖ ^ 2) * (1 - ‖φ y‖ ^ 2) * ‖x - y‖ ^ 2 := by
    linarith
  have hφx : ‖φ x‖ ≤ 1 := mem_closedBall_zero_iff.mp (hφmap (mem_ball_zero_iff.mpr hx))
  have hφy : ‖φ y‖ ≤ 1 := mem_closedBall_zero_iff.mp (hφmap (mem_ball_zero_iff.mpr hy))
  have hcx : 0 ≤ 1 - ‖φ x‖ ^ 2 := by nlinarith [norm_nonneg (φ x)]
  have hcy : 0 ≤ 1 - ‖φ y‖ ^ 2 := by nlinarith [norm_nonneg (φ y)]
  have hcx1 : 1 - ‖φ x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (φ x)]
  have hcy1 : 1 - ‖φ y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (φ y)]
  have hprod : (1 - ‖φ x‖ ^ 2) * (1 - ‖φ y‖ ^ 2) ≤ 1 := by nlinarith
  have h2 : (1 - ‖φ x‖ ^ 2) * (1 - ‖φ y‖ ^ 2) * ‖x - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    nlinarith [sq_nonneg ‖x - y‖]
  exact h1.trans h2

lemma differentiableAt_zero_of_three_point {F : ℂ → ℂ} (h0 : F 0 = 0)
    (hmap : MapsTo F (ball 0 1) (ball 0 1))
    (h3 : ∀ z ∈ ball (0 : ℂ) 1, ∀ u ∈ ball (0 : ℂ) 1, ∀ v ∈ ball (0 : ℂ) 1,
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧
        MapsTo g (ball 0 1) (ball 0 1) ∧ g z = F z ∧ g u = F u ∧ g v = F v) :
    DifferentiableAt ℂ F 0 := by
  let h : ℂ → ℂ := fun u => F u / u
  have hlips : ∀ u ∈ ball (0 : ℂ) (1 / 2) \ {0}, ∀ v ∈ ball (0 : ℂ) (1 / 2) \ {0},
      ‖h u - h v‖ ≤ (4 / 3 : ℝ) * ‖u - v‖ := by
    rintro u ⟨hu, hu0⟩ v ⟨hv, hv0⟩
    have hu1 : u ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hu
    have hv1 : v ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hv
    rcases h3 0 (mem_ball_self zero_lt_one) u hu1 v hv1 with
      ⟨g, hg, hgmap, hg0, hgu, hgv⟩
    rw [h0] at hg0
    let φ : ℂ → ℂ := dslope g 0
    have hφ : DifferentiableOn ℂ φ (ball 0 1) :=
      (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).2 hg
    have hφmap : MapsTo φ (ball 0 1) (closedBall 0 1) := by
      intro z hz
      rw [mem_closedBall_zero_iff]
      by_cases hz0 : z = 0
      · subst hz0
        have hcont : ContinuousAt φ 0 :=
          (hφ.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)))
        let seq : ℕ → ℂ := fun n => ((1 / ((n : ℝ) + 2) : ℝ) : ℂ)
        have hseq_tend : Tendsto seq atTop (𝓝 0) := by
          have h0' : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
          exact (Complex.continuous_ofReal.tendsto 0).comp h0'
        have hseq_le : ∀ n : ℕ, ‖φ (seq n)‖ ≤ 1 := by
          intro n
          have hsn : seq n ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
          have hsb : seq n ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff]
            dsimp [seq]
            rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_lt_one (by positivity)]
            linarith
          have hg_bd : ‖g (seq n)‖ ≤ ‖seq n‖ :=
            Complex.norm_le_norm_of_mapsTo_ball hg
              (fun w hw => ball_subset_closedBall (hgmap hw)) hg0 (mem_ball_zero_iff.mp hsb)
          rw [show φ (seq n) = g (seq n) / seq n by
            simp [φ, dslope_of_ne _ hsn, slope, hg0, smul_eq_mul, div_eq_inv_mul]]
          rw [norm_div, div_le_one (norm_pos_iff.mpr hsn)]
          exact hg_bd
        exact le_of_tendsto (hcont.norm.tendsto.comp hseq_tend) (Eventually.of_forall hseq_le)
      · have hg_bd : ‖g z‖ ≤ ‖z‖ :=
          Complex.norm_le_norm_of_mapsTo_ball hg
            (fun w hw => ball_subset_closedBall (hgmap hw)) hg0 (mem_ball_zero_iff.mp hz)
        rw [show φ z = g z / z by simp [φ, dslope_of_ne _ hz0, slope, hg0, smul_eq_mul, div_eq_inv_mul]]
        rw [norm_div, div_le_one (norm_pos_iff.mpr hz0)]
        exact hg_bd
    have hsp := schwarzPick_closedBall hφ hφmap
      (mem_ball_zero_iff.mp hu1) (mem_ball_zero_iff.mp hv1)
    have hφu : φ u = h u := by
      simp [φ, h, dslope_of_ne _ hu0, slope, hg0, hgu, smul_eq_mul, div_eq_inv_mul]
    have hφv : φ v = h v := by
      simp [φ, h, dslope_of_ne _ hv0, slope, hg0, hgv, smul_eq_mul, div_eq_inv_mul]
    rw [hφu, hφv] at hsp
    have hu_half : ‖u‖ < 1 / 2 := mem_ball_zero_iff.mp hu
    have hv_half : ‖v‖ < 1 / 2 := mem_ball_zero_iff.mp hv
    have hu_lb : (3 / 4 : ℝ) ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
    have hv_lb : (3 / 4 : ℝ) ≤ 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
    have hsq : (9 / 16 : ℝ) * ‖h u - h v‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
      have : (9 / 16 : ℝ) ≤ (1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2) := by nlinarith
      nlinarith [sq_nonneg ‖h u - h v‖]
    have hsq' : ‖h u - h v‖ ^ 2 ≤ ((4 / 3 : ℝ) * ‖u - v‖) ^ 2 := by linarith
    nlinarith [norm_nonneg (h u - h v), norm_nonneg (u - v)]
  have hcauchy : Cauchy (Filter.map h (𝓝[≠] (0 : ℂ))) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.NeBot.map inferInstance h, fun ε hε => ?_⟩
    let δ := min (1 / 2 : ℝ) (3 * ε / 8)
    have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
    refine ⟨h '' (ball (0 : ℂ) δ \ {0}), ?_, ?_⟩
    · exact Filter.image_mem_map
        (inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hδ))
          self_mem_nhdsWithin)
    · rintro a ⟨u, ⟨hu, hu0⟩, rfl⟩ b ⟨v, ⟨hv, hv0⟩, rfl⟩
      have hu' : u ∈ ball (0 : ℂ) (1 / 2) \ {0} :=
        ⟨ball_subset_ball (min_le_left _ _) hu, hu0⟩
      have hv' : v ∈ ball (0 : ℂ) (1 / 2) \ {0} :=
        ⟨ball_subset_ball (min_le_left _ _) hv, hv0⟩
      have h1 : ‖u‖ < 3 * ε / 8 := lt_of_lt_of_le (mem_ball_zero_iff.mp hu) (min_le_right _ _)
      have h2 : ‖v‖ < 3 * ε / 8 := lt_of_lt_of_le (mem_ball_zero_iff.mp hv) (min_le_right _ _)
      have huv : ‖u - v‖ < 3 * ε / 4 := by
        calc ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
          _ < 3 * ε / 8 + 3 * ε / 8 := add_lt_add h1 h2
          _ = 3 * ε / 4 := by ring
      rw [dist_eq_norm]
      calc ‖h u - h v‖ ≤ (4 / 3 : ℝ) * ‖u - v‖ := hlips u hu' v hv'
        _ < (4 / 3 : ℝ) * (3 * ε / 4) := by gcongr
        _ = ε := by ring
  rcases CompleteSpace.complete hcauchy with ⟨L, hL⟩
  have hslope : Tendsto (slope F 0) (𝓝[≠] (0 : ℂ)) (𝓝 L) := by
    have heq : slope F 0 = h := by
      ext u
      simp [slope, h, h0, smul_eq_mul, div_eq_inv_mul]
    rw [heq]
    exact hL
  exact (hasDerivAt_iff_tendsto_slope.mpr hslope).differentiableAt

end OMA.P_mo_130998

open Metric Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_130998.main := by
  intro F hFmap hF3 z0 hz0
  have hz0' : ‖z0‖ < 1 := mem_ball_zero_iff.mp hz0
  let w0 := F z0
  have hw0' : ‖w0‖ < 1 := mem_ball_zero_iff.mp (hFmap hz0)
  let Ftilde : ℂ → ℂ := fun z =>
    OMA.P_mo_130998.mobius (-w0) (F (OMA.P_mo_130998.mobius z0 z))
  have h0 : Ftilde 0 = 0 := by
    simp [Ftilde, OMA.P_mo_130998.mobius, w0]
  have hmap : MapsTo Ftilde (ball 0 1) (ball 0 1) := fun z hz =>
    OMA.P_mo_130998.maps_mobius (a := -w0) (by simpa using hw0')
      (hFmap (OMA.P_mo_130998.maps_mobius hz0' hz))
  have h3 : ∀ z ∈ ball (0 : ℂ) 1, ∀ u ∈ ball (0 : ℂ) 1, ∀ v ∈ ball (0 : ℂ) 1,
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧
        MapsTo g (ball 0 1) (ball 0 1) ∧ g z = Ftilde z ∧ g u = Ftilde u ∧ g v = Ftilde v := by
    intro z hz u hu v hv
    rcases hF3 _ (OMA.P_mo_130998.maps_mobius hz0' hz)
        _ (OMA.P_mo_130998.maps_mobius hz0' hu)
        _ (OMA.P_mo_130998.maps_mobius hz0' hv) with
      ⟨g, hg, hgmap, hgz, hgu, hgv⟩
    refine ⟨fun w => OMA.P_mo_130998.mobius (-w0) (g (OMA.P_mo_130998.mobius z0 w)), ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw
      have ht := OMA.P_mo_130998.hasDerivAt_mobius hz0' (mem_ball_zero_iff.mp hw)
      have htm := OMA.P_mo_130998.maps_mobius hz0' hw
      have hgt := hg.differentiableAt (isOpen_ball.mem_nhds htm)
      have hM := OMA.P_mo_130998.hasDerivAt_mobius (a := -w0) (by simpa using hw0')
        (mem_ball_zero_iff.mp (hgmap htm))
      exact (hM.differentiableAt.comp w (hgt.comp w ht.differentiableAt)).differentiableWithinAt
    · intro w hw
      exact OMA.P_mo_130998.maps_mobius (a := -w0) (by simpa using hw0')
        (hgmap (OMA.P_mo_130998.maps_mobius hz0' hw))
    · simp [Ftilde, hgz]
    · simp [Ftilde, hgu]
    · simp [Ftilde, hgv]
  have hdiff0 : DifferentiableAt ℂ Ftilde 0 :=
    OMA.P_mo_130998.differentiableAt_zero_of_three_point h0 hmap h3
  have hev : (fun ζ => OMA.P_mo_130998.mobius w0 (Ftilde (OMA.P_mo_130998.mobius (-z0) ζ)))
      =ᶠ[𝓝 z0] F := by
    filter_upwards [isOpen_ball.mem_nhds hz0] with ζ hζ
    have hζ' : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
    have h1 : ‖OMA.P_mo_130998.mobius (-z0) ζ‖ < 1 :=
      mem_ball_zero_iff.mp (OMA.P_mo_130998.maps_mobius (a := -z0) (by simpa using hz0') hζ)
    have h2 : OMA.P_mo_130998.mobius z0 (OMA.P_mo_130998.mobius (-z0) ζ) = ζ := by
      simpa using OMA.P_mo_130998.mobius_inverse (a := -z0) (by simpa using hz0') hζ'
    have h3' : ‖F ζ‖ < 1 := mem_ball_zero_iff.mp (hFmap hζ)
    dsimp [Ftilde]
    rw [h2]
    simpa using OMA.P_mo_130998.mobius_inverse (a := -w0) (by simpa using hw0') h3'
  have hmob_inv : DifferentiableAt ℂ (OMA.P_mo_130998.mobius (-z0)) z0 :=
    (OMA.P_mo_130998.hasDerivAt_mobius (a := -z0) (by simpa using hz0') hz0').differentiableAt
  have hmob_inv0 : OMA.P_mo_130998.mobius (-z0) z0 = 0 := by
    simp [OMA.P_mo_130998.mobius]
  have hmob_w : DifferentiableAt ℂ (OMA.P_mo_130998.mobius w0) (Ftilde (OMA.P_mo_130998.mobius (-z0) z0)) := by
    rw [hmob_inv0, h0]
    exact (OMA.P_mo_130998.hasDerivAt_mobius hw0' (by simp)).differentiableAt
  have hcomp : DifferentiableAt ℂ
      (fun ζ => OMA.P_mo_130998.mobius w0 (Ftilde (OMA.P_mo_130998.mobius (-z0) ζ))) z0 :=
    hmob_w.comp z0 ((hmob_inv0 ▸ hdiff0).comp z0 hmob_inv)
  exact (hcomp.congr_of_eventuallyEq hev.symm).differentiableWithinAt
