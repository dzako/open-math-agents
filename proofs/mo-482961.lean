import OMAStatements.S_mo_482961

/-!
Proof of `OMA.S_mo_482961.main`:
Shimorin's Lemma 2.3 holds even without assuming uniform equivalence of the norms `‖·‖_n`
to `‖·‖`: equivalence of `‖·‖_0` to `‖·‖` (`a₀ ‖x‖ ≤ ‖x‖_0`) together with
`|‖x‖_n² - ‖x‖_0²| ≤ ε_n ‖x‖²` (`ε_n → 0`) already implies `‖x‖_n² ≥ (a₀²/2) ‖x‖²` for
large `n`. Via the polarization identity on unit vectors,
`‖⟨u, v⟩_n - ⟨u, v⟩_0‖ ≤ 2 ε_n ‖u‖ ‖v‖`. Applying this to
`d_n = kn n w - kn 0 w` and testing against `kn 0 w` gives `‖d_n‖ ≤ (4/a₀²) ‖kn 0 w‖ ε_n → 0`,
and Cauchy-Schwarz for `c` against `k z` yields pointwise convergence `k^n(z, w) → k^0(z, w)`.
-/

namespace OMA.P_mo_482961

open OMA.S_mo_482961
open Filter Topology Complex

lemma nrm_nonneg {E : Type} [AddCommGroup E] [Module ℂ E]
    (c : InnerProductSpace.Core ℂ E) (x : E) : 0 ≤ nrm c x :=
  Real.sqrt_nonneg _

lemma nrm_sq {E : Type} [AddCommGroup E] [Module ℂ E]
    (c : InnerProductSpace.Core ℂ E) (x : E) :
    nrm c x ^ 2 = (c.inner x x).re :=
  Real.sq_sqrt (c.re_inner_nonneg x)

lemma inner_add_right' {E : Type} [AddCommGroup E] [Module ℂ E]
    (c : InnerProductSpace.Core ℂ E) (x y z : E) :
    c.inner x (y + z) = c.inner x y + c.inner x z := by
  rw [← c.conj_inner_symm x (y + z), c.add_left, map_add, c.conj_inner_symm,
    c.conj_inner_symm]

lemma inner_sub_left' {E : Type} [AddCommGroup E] [Module ℂ E]
    (c : InnerProductSpace.Core ℂ E) (x y z : E) :
    c.inner (x - y) z = c.inner x z - c.inner y z := by
  have h := c.add_left (x - y) y z
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma inner_sub_right' {E : Type} [AddCommGroup E] [Module ℂ E]
    (c : InnerProductSpace.Core ℂ E) (x y z : E) :
    c.inner x (y - z) = c.inner x y - c.inner x z := by
  have h := inner_add_right' c x (y - z) z
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma inner_smul_right' {E : Type} [AddCommGroup E] [Module ℂ E]
    (c : InnerProductSpace.Core ℂ E) (x y : E) (r : ℂ) :
    c.inner x (r • y) = r * c.inner x y := by
  rw [← c.conj_inner_symm x (r • y), c.smul_left, map_mul, Complex.conj_conj,
    c.conj_inner_symm]

lemma nrm_smul {E : Type} [AddCommGroup E] [Module ℂ E]
    (c : InnerProductSpace.Core ℂ E) (r : ℂ) (x : E) :
    nrm c (r • x) = ‖r‖ * nrm c x := by
  have hr2 : nrm c (r • x) ^ 2 = (‖r‖ * nrm c x) ^ 2 := by
    rw [nrm_sq, c.smul_left, inner_smul_right', mul_pow, nrm_sq]
    have hmul : starRingEnd ℂ r * r = ((‖r‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    rw [← mul_assoc, hmul, Complex.re_ofReal_mul]
  have h1 : 0 ≤ nrm c (r • x) := nrm_nonneg c _
  have h2 : 0 ≤ ‖r‖ * nrm c x := mul_nonneg (norm_nonneg _) (nrm_nonneg c _)
  nlinarith

/-- Polarization identity for real part. -/
lemma four_mul_re_inner {E : Type} [AddCommGroup E] [Module ℂ E]
    (c : InnerProductSpace.Core ℂ E) (u v : E) :
    4 * (c.inner u v).re = nrm c (u + v) ^ 2 - nrm c (u - v) ^ 2 := by
  rw [nrm_sq, nrm_sq]
  have hp : c.inner (u + v) (u + v) = c.inner u u + c.inner u v + c.inner v u + c.inner v v := by
    rw [c.add_left, inner_add_right', inner_add_right']
    ring
  have hm : c.inner (u - v) (u - v) = c.inner u u - c.inner u v - c.inner v u + c.inner v v := by
    rw [inner_sub_left', inner_sub_right', inner_sub_right']
    ring
  have hconj : (c.inner v u).re = (c.inner u v).re := by
    rw [← c.conj_inner_symm u v]
    simp
  rw [hp, hm]
  simp only [Complex.add_re, Complex.sub_re]
  linarith

/-- Polarization identity for imaginary part. -/
lemma four_mul_im_inner {E : Type} [AddCommGroup E] [Module ℂ E]
    (c : InnerProductSpace.Core ℂ E) (u v : E) :
    4 * (c.inner u v).im =
      nrm c (u - Complex.I • v) ^ 2 - nrm c (u + Complex.I • v) ^ 2 := by
  have hre := four_mul_re_inner c u (-Complex.I • v)
  have heq1 : u + (-Complex.I) • v = u - Complex.I • v := by
    rw [neg_smul, ← sub_eq_add_neg]
  have heq2 : u - (-Complex.I) • v = u + Complex.I • v := by
    rw [neg_smul, sub_neg_eq_add]
  rw [heq1, heq2] at hre
  have hin : (c.inner u ((-Complex.I) • v)).re = (c.inner u v).im := by
    rw [inner_smul_right']
    simp
  linarith

/-- Parallelogram identity for `nrm c`. -/
lemma parallelogram_nrm {E : Type} [AddCommGroup E] [Module ℂ E]
    (c : InnerProductSpace.Core ℂ E) (u v : E) :
    nrm c (u + v) ^ 2 + nrm c (u - v) ^ 2 = 2 * (nrm c u ^ 2 + nrm c v ^ 2) := by
  rw [nrm_sq, nrm_sq, nrm_sq, nrm_sq]
  have hp : c.inner (u + v) (u + v) = c.inner u u + c.inner u v + c.inner v u + c.inner v v := by
    rw [c.add_left, inner_add_right', inner_add_right']
    ring
  have hm : c.inner (u - v) (u - v) = c.inner u u - c.inner u v - c.inner v u + c.inner v v := by
    rw [inner_sub_left', inner_sub_right', inner_sub_right']
    ring
  rw [hp, hm]
  simp only [Complex.add_re, Complex.sub_re]
  ring

/-- Cauchy-Schwarz inequality directly from `InnerProductSpace.Core ℂ E`. -/
lemma norm_inner_le_nrm_mul {E : Type} [AddCommGroup E] [Module ℂ E]
    (c : InnerProductSpace.Core ℂ E) (u v : E) :
    ‖c.inner u v‖ ≤ nrm c u * nrm c v := by
  set z : ℂ := c.inner u v
  have hquad : ∀ t : ℝ,
      0 ≤ t ^ 2 * (‖z‖ ^ 2 * nrm c u ^ 2) - 2 * t * ‖z‖ ^ 2 + nrm c v ^ 2 := by
    intro t
    have hnonneg := c.re_inner_nonneg ((t : ℂ) • z • u - v)
    have hexp : c.inner ((t : ℂ) • z • u - v) ((t : ℂ) • z • u - v) =
        ((t ^ 2 * ‖z‖ ^ 2 * nrm c u ^ 2 - 2 * t * ‖z‖ ^ 2 + nrm c v ^ 2 : ℝ) : ℂ) := by
      have hconj_z : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul', Complex.ofReal_pow]
      have hself_u : c.inner u u = ((nrm c u ^ 2 : ℝ) : ℂ) := by
        have him : (c.inner u u).im = 0 := by
          have := congrArg Complex.im (c.conj_inner_symm u u)
          simp only [Complex.conj_im] at this
          linarith
        apply Complex.ext
        · simp [nrm_sq]
        · rw [Complex.ofReal_im]; exact him
      have hself_v : c.inner v v = ((nrm c v ^ 2 : ℝ) : ℂ) := by
        have him : (c.inner v v).im = 0 := by
          have := congrArg Complex.im (c.conj_inner_symm v v)
          simp only [Complex.conj_im] at this
          linarith
        apply Complex.ext
        · simp [nrm_sq]
        · rw [Complex.ofReal_im]; exact him
      have hvu : c.inner v u = starRingEnd ℂ z := (c.conj_inner_symm v u).symm
      have hz' : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, hconj_z]
      have huv : c.inner u v = z := rfl
      simp only [inner_sub_left', inner_sub_right', c.smul_left, inner_smul_right',
        Complex.conj_ofReal, hself_u, hself_v, hvu, huv]
      push_cast
      rw [Complex.ofReal_pow] at hz'
      linear_combination (-2 * (t : ℂ) + (t : ℂ) ^ 2 * ((nrm c u : ℝ) : ℂ) ^ 2) * hz'
    rw [hexp] at hnonneg
    change 0 ≤ ((t ^ 2 * ‖z‖ ^ 2 * nrm c u ^ 2 - 2 * t * ‖z‖ ^ 2 + nrm c v ^ 2 : ℝ) : ℂ).re at hnonneg
    rw [Complex.ofReal_re] at hnonneg
    linarith
  have hsq : ‖z‖ ^ 2 ≤ nrm c u ^ 2 * nrm c v ^ 2 := by
    by_cases hu : nrm c u = 0
    · by_cases hz : ‖z‖ = 0
      · simp [hz, hu]
      · have hz_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_ne_zero hz
        have hbad := hquad ((nrm c v ^ 2 + 1) / (2 * ‖z‖ ^ 2))
        rw [hu] at hbad
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hbad
        have hsimp : 2 * ((nrm c v ^ 2 + 1) / (2 * ‖z‖ ^ 2)) * ‖z‖ ^ 2 = nrm c v ^ 2 + 1 := by
          field_simp [hz_pos.ne']
        linarith
    · have hu_pos : 0 < nrm c u ^ 2 := sq_pos_of_ne_zero hu
      have hmin := hquad (1 / nrm c u ^ 2)
      have hsimp : (1 / nrm c u ^ 2) ^ 2 * (‖z‖ ^ 2 * nrm c u ^ 2) -
          2 * (1 / nrm c u ^ 2) * ‖z‖ ^ 2 = -(‖z‖ ^ 2 / nrm c u ^ 2) := by
        field_simp [hu_pos.ne']
        ring
      have hle : ‖z‖ ^ 2 / nrm c u ^ 2 ≤ nrm c v ^ 2 := by linarith
      exact (div_le_iff₀ hu_pos).mp hle |>.trans_eq (mul_comm _ _)
  have hprod_nonneg : 0 ≤ nrm c u * nrm c v := mul_nonneg (nrm_nonneg c u) (nrm_nonneg c v)
  rw [← mul_pow] at hsq
  nlinarith [norm_nonneg z]

/-- Bound on inner product difference `‖(cn n).inner u v - (cn 0).inner u v‖` from
quadratic-form bound `|nrm (cn n) x ^ 2 - nrm (cn 0) x ^ 2| ≤ ε n * nrm c x ^ 2`. -/
lemma inner_diff_le {E : Type} [AddCommGroup E] [Module ℂ E]
    (c c₀ cₙ : InnerProductSpace.Core ℂ E) (r : ℝ)
    (hr : ∀ x : E, |nrm cₙ x ^ 2 - nrm c₀ x ^ 2| ≤ r * nrm c x ^ 2)
    (heq0 : ∃ b : ℝ, 0 < b ∧ ∀ x : E, nrm c₀ x ≤ b * nrm c x)
    (heqn : ∃ b : ℝ, 0 < b ∧ ∀ x : E, nrm cₙ x ≤ b * nrm c x)
    (u v : E) :
    ‖cₙ.inner u v - c₀.inner u v‖ ≤ 2 * r * nrm c u * nrm c v := by
  by_cases hu : nrm c u = 0
  · obtain ⟨b₀, _, hb₀⟩ := heq0
    obtain ⟨bn, _, hbn⟩ := heqn
    have h0u : nrm c₀ u = 0 := le_antisymm ((hb₀ u).trans (by simp [hu])) (nrm_nonneg _ _)
    have hnu : nrm cₙ u = 0 := le_antisymm ((hbn u).trans (by simp [hu])) (nrm_nonneg _ _)
    have h1 : ‖cₙ.inner u v‖ = 0 :=
      le_antisymm ((norm_inner_le_nrm_mul cₙ u v).trans (by simp [hnu])) (norm_nonneg _)
    have h2 : ‖c₀.inner u v‖ = 0 :=
      le_antisymm ((norm_inner_le_nrm_mul c₀ u v).trans (by simp [h0u])) (norm_nonneg _)
    have hz1 : cₙ.inner u v = 0 := norm_eq_zero.mp h1
    have hz2 : c₀.inner u v = 0 := norm_eq_zero.mp h2
    simp [hz1, hz2, hu]
  · by_cases hv : nrm c v = 0
    · obtain ⟨b₀, _, hb₀⟩ := heq0
      obtain ⟨bn, _, hbn⟩ := heqn
      have h0v : nrm c₀ v = 0 := le_antisymm ((hb₀ v).trans (by simp [hv])) (nrm_nonneg _ _)
      have hnv : nrm cₙ v = 0 := le_antisymm ((hbn v).trans (by simp [hv])) (nrm_nonneg _ _)
      have h1 : ‖cₙ.inner u v‖ = 0 :=
        le_antisymm ((norm_inner_le_nrm_mul cₙ u v).trans (by simp [hnv])) (norm_nonneg _)
      have h2 : ‖c₀.inner u v‖ = 0 :=
        le_antisymm ((norm_inner_le_nrm_mul c₀ u v).trans (by simp [h0v])) (norm_nonneg _)
      have hz1 : cₙ.inner u v = 0 := norm_eq_zero.mp h1
      have hz2 : c₀.inner u v = 0 := norm_eq_zero.mp h2
      simp [hz1, hz2, hv]
    · have hu_pos : 0 < nrm c u := lt_of_le_of_ne (nrm_nonneg c u) (Ne.symm hu)
      have hv_pos : 0 < nrm c v := lt_of_le_of_ne (nrm_nonneg c v) (Ne.symm hv)
      let u' : E := (Complex.ofReal (nrm c u)⁻¹) • u
      let v' : E := (Complex.ofReal (nrm c v)⁻¹) • v
      have hu'_norm : nrm c u' = 1 := by
        rw [show u' = (Complex.ofReal (nrm c u)⁻¹) • u from rfl, nrm_smul,
          Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu]
      have hv'_norm : nrm c v' = 1 := by
        rw [show v' = (Complex.ofReal (nrm c v)⁻¹) • v from rfl, nrm_smul,
          Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv]
      have hre : |(cₙ.inner u' v' - c₀.inner u' v').re| ≤ r := by
        rw [Complex.sub_re]
        have hpar : nrm c (u' + v') ^ 2 + nrm c (u' - v') ^ 2 = 4 := by
          rw [parallelogram_nrm c u' v', hu'_norm, hv'_norm]
          norm_num
        have hbound : 4 * |(cₙ.inner u' v').re - (c₀.inner u' v').re| ≤ 4 * r := by
          calc
            4 * |(cₙ.inner u' v').re - (c₀.inner u' v').re|
              = |4 * (cₙ.inner u' v').re - 4 * (c₀.inner u' v').re| := by
                rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
            _ = |(nrm cₙ (u' + v') ^ 2 - nrm c₀ (u' + v') ^ 2) -
                  (nrm cₙ (u' - v') ^ 2 - nrm c₀ (u' - v') ^ 2)| := by
                rw [four_mul_re_inner cₙ u' v', four_mul_re_inner c₀ u' v']
                congr 1
                ring
            _ ≤ |nrm cₙ (u' + v') ^ 2 - nrm c₀ (u' + v') ^ 2| +
                  |nrm cₙ (u' - v') ^ 2 - nrm c₀ (u' - v') ^ 2| := abs_sub _ _
            _ ≤ r * nrm c (u' + v') ^ 2 + r * nrm c (u' - v') ^ 2 :=
                add_le_add (hr _) (hr _)
            _ = r * (nrm c (u' + v') ^ 2 + nrm c (u' - v') ^ 2) := by ring
            _ = 4 * r := by rw [hpar]; ring
        linarith
      have him : |(cₙ.inner u' v' - c₀.inner u' v').im| ≤ r := by
        rw [Complex.sub_im]
        have hIv : nrm c (Complex.I • v') = 1 := by
          rw [nrm_smul, norm_I, one_mul, hv'_norm]
        have hpar : nrm c (u' - Complex.I • v') ^ 2 + nrm c (u' + Complex.I • v') ^ 2 = 4 := by
          have := parallelogram_nrm c u' (Complex.I • v')
          rw [hu'_norm, hIv] at this
          linarith
        have hbound : 4 * |(cₙ.inner u' v').im - (c₀.inner u' v').im| ≤ 4 * r := by
          calc
            4 * |(cₙ.inner u' v').im - (c₀.inner u' v').im|
              = |4 * (cₙ.inner u' v').im - 4 * (c₀.inner u' v').im| := by
                rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
            _ = |(nrm cₙ (u' - Complex.I • v') ^ 2 - nrm c₀ (u' - Complex.I • v') ^ 2) -
                  (nrm cₙ (u' + Complex.I • v') ^ 2 - nrm c₀ (u' + Complex.I • v') ^ 2)| := by
                rw [four_mul_im_inner cₙ u' v', four_mul_im_inner c₀ u' v']
                congr 1
                ring
            _ ≤ |nrm cₙ (u' - Complex.I • v') ^ 2 - nrm c₀ (u' - Complex.I • v') ^ 2| +
                  |nrm cₙ (u' + Complex.I • v') ^ 2 - nrm c₀ (u' + Complex.I • v') ^ 2| :=
                abs_sub _ _
            _ ≤ r * nrm c (u' - Complex.I • v') ^ 2 + r * nrm c (u' + Complex.I • v') ^ 2 :=
                add_le_add (hr _) (hr _)
            _ = r * (nrm c (u' - Complex.I • v') ^ 2 + nrm c (u' + Complex.I • v') ^ 2) := by
                ring
            _ = 4 * r := by rw [hpar]; ring
        linarith
      have hnorm_unit : ‖cₙ.inner u' v' - c₀.inner u' v'‖ ≤ 2 * r :=
        (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
      have hu_eq : u = (Complex.ofReal (nrm c u)) • u' := by
        rw [show u' = (Complex.ofReal (nrm c u)⁻¹) • u from rfl, smul_smul, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hu, Complex.ofReal_one, one_smul]
      have hv_eq : v = (Complex.ofReal (nrm c v)) • v' := by
        rw [show v' = (Complex.ofReal (nrm c v)⁻¹) • v from rfl, smul_smul, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hv, Complex.ofReal_one, one_smul]
      have hscale : cₙ.inner u v - c₀.inner u v =
          ((nrm c u * nrm c v : ℝ) : ℂ) * (cₙ.inner u' v' - c₀.inner u' v') := by
        conv_lhs => rw [hu_eq, hv_eq]
        simp only [cₙ.smul_left, inner_smul_right', c₀.smul_left, Complex.conj_ofReal]
        push_cast
        ring
      rw [hscale, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hu_pos.le hv_pos.le)]
      calc
        nrm c u * nrm c v * ‖cₙ.inner u' v' - c₀.inner u' v'‖
          ≤ nrm c u * nrm c v * (2 * r) :=
            mul_le_mul_of_nonneg_left hnorm_unit (mul_nonneg hu_pos.le hv_pos.le)
        _ = 2 * r * nrm c u * nrm c v := by ring

end OMA.P_mo_482961

/-- Solution to `OMA.S_mo_482961.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_482961.main := by
  intro X H c cn k kn ε _ hk hkn hequiv hquad hε z w
  obtain ⟨a₀, b₀, ha₀_pos, hb₀_pos, h0_equiv⟩ := hequiv 0
  have hε_small : ∃ N₀ : ℕ, ∀ n ≥ N₀, ε n ≤ a₀ ^ 2 / 2 := by
    have hev := Metric.tendsto_atTop.mp hε (a₀ ^ 2 / 2) (by positivity)
    obtain ⟨N₀, hN₀⟩ := hev
    refine ⟨N₀, fun n hn => ?_⟩
    have := hN₀ n hn
    rw [Real.dist_eq, sub_zero, abs_lt] at this
    linarith [this.2]
  obtain ⟨N₀, hN₀⟩ := hε_small
  let C : ℝ := (4 / a₀ ^ 2) * OMA.S_mo_482961.nrm c (k z) * OMA.S_mo_482961.nrm c (kn 0 w)
  have hbound : ∀ n ≥ N₀,
      dist (((kn n w : H) : X → ℂ) z) (((kn 0 w : H) : X → ℂ) z) ≤ C * |ε n| := by
    intro n hn
    let d : H := kn n w - kn 0 w
    have hlow : (a₀ ^ 2 / 2) * OMA.S_mo_482961.nrm c d ^ 2 ≤
        OMA.S_mo_482961.nrm (cn n) d ^ 2 := by
      have h0d := h0_equiv d
      have h0sq : a₀ ^ 2 * OMA.S_mo_482961.nrm c d ^ 2 ≤ OMA.S_mo_482961.nrm (cn 0) d ^ 2 := by
        have hsq := pow_le_pow_left₀
          (mul_nonneg ha₀_pos.le (OMA.P_mo_482961.nrm_nonneg c d)) h0d.1 2
        rwa [mul_pow] at hsq
      have hqd := (abs_le.mp (hquad n d)).1
      have heps := hN₀ n hn
      have hnsq : 0 ≤ OMA.S_mo_482961.nrm c d ^ 2 := sq_nonneg _
      have hmul : ε n * OMA.S_mo_482961.nrm c d ^ 2 ≤
          (a₀ ^ 2 / 2) * OMA.S_mo_482961.nrm c d ^ 2 :=
        mul_le_mul_of_nonneg_right heps hnsq
      linarith
    have hinner_d : OMA.S_mo_482961.nrm (cn n) d ^ 2 =
        ((cn 0).inner d (kn 0 w) - (cn n).inner d (kn 0 w)).re := by
      rw [OMA.P_mo_482961.nrm_sq]
      have h1 : (cn n).inner d d = (cn n).inner d (kn n w) - (cn n).inner d (kn 0 w) :=
        OMA.P_mo_482961.inner_sub_right' (cn n) d (kn n w) (kn 0 w)
      have h2 : (cn n).inner d (kn n w) = (cn 0).inner d (kn 0 w) := by
        rw [← (cn n).conj_inner_symm d (kn n w), hkn n w d, ← hkn 0 w d,
          (cn 0).conj_inner_symm d (kn 0 w)]
      rw [h1, h2]
    have hdiff_bound : ‖(cn 0).inner d (kn 0 w) - (cn n).inner d (kn 0 w)‖ ≤
        2 * |ε n| * OMA.S_mo_482961.nrm c d * OMA.S_mo_482961.nrm c (kn 0 w) := by
      obtain ⟨an, bn, _, hbn_pos, hbn⟩ := hequiv n
      rw [norm_sub_rev]
      exact OMA.P_mo_482961.inner_diff_le c (cn 0) (cn n) |ε n|
        (fun x => (hquad n x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)))
        ⟨b₀, hb₀_pos, fun x => (h0_equiv x).2⟩ ⟨bn, hbn_pos, fun x => (hbn x).2⟩ d (kn 0 w)
    have hd_sq_le : (a₀ ^ 2 / 2) * OMA.S_mo_482961.nrm c d ^ 2 ≤
        2 * |ε n| * OMA.S_mo_482961.nrm c d * OMA.S_mo_482961.nrm c (kn 0 w) := by
      have hre_le : ((cn 0).inner d (kn 0 w) - (cn n).inner d (kn 0 w)).re ≤
          ‖(cn 0).inner d (kn 0 w) - (cn n).inner d (kn 0 w)‖ := Complex.re_le_norm _
      linarith
    have hd_le : OMA.S_mo_482961.nrm c d ≤
        (4 / a₀ ^ 2) * OMA.S_mo_482961.nrm c (kn 0 w) * |ε n| := by
      by_cases hd0 : OMA.S_mo_482961.nrm c d = 0
      · rw [hd0]
        exact mul_nonneg
          (mul_nonneg (by positivity) (OMA.P_mo_482961.nrm_nonneg c (kn 0 w)))
          (abs_nonneg _)
      · have hd_pos : 0 < OMA.S_mo_482961.nrm c d :=
          lt_of_le_of_ne (OMA.P_mo_482961.nrm_nonneg c d) (Ne.symm hd0)
        have ha_pos : 0 < a₀ ^ 2 := sq_pos_of_ne_zero ha₀_pos.ne'
        have hcancel : OMA.S_mo_482961.nrm c d * (a₀ ^ 2 / 2) ≤
            2 * |ε n| * OMA.S_mo_482961.nrm c (kn 0 w) := by
          nlinarith
        have hdiv := (le_div_iff₀ (by positivity : 0 < a₀ ^ 2 / 2)).mpr hcancel
        calc
          OMA.S_mo_482961.nrm c d
            ≤ (2 * |ε n| * OMA.S_mo_482961.nrm c (kn 0 w)) / (a₀ ^ 2 / 2) := hdiv
          _ = (4 / a₀ ^ 2) * OMA.S_mo_482961.nrm c (kn 0 w) * |ε n| := by
              field_simp [ha_pos.ne']; ring
    have hdist_eq : dist (((kn n w : H) : X → ℂ) z) (((kn 0 w : H) : X → ℂ) z) =
        ‖c.inner (k z) d‖ := by
      rw [Complex.dist_eq, hk z d]
      congr 1
    rw [hdist_eq]
    calc
      ‖c.inner (k z) d‖ ≤ OMA.S_mo_482961.nrm c (k z) * OMA.S_mo_482961.nrm c d :=
        OMA.P_mo_482961.norm_inner_le_nrm_mul c (k z) d
      _ ≤ OMA.S_mo_482961.nrm c (k z) *
            ((4 / a₀ ^ 2) * OMA.S_mo_482961.nrm c (kn 0 w) * |ε n|) :=
          mul_le_mul_of_nonneg_left hd_le (OMA.P_mo_482961.nrm_nonneg c (k z))
      _ = C * |ε n| := by dsimp [C]; ring
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hC_lim : Filter.Tendsto (fun n => C * |ε n|) Filter.atTop (nhds 0) := by
    have hε_abs : Filter.Tendsto (fun n => |ε n|) Filter.atTop (nhds 0) := by
      simpa using hε.abs
    simpa using (tendsto_const_nhds.mul hε_abs)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hC_lim δ hδ
  refine ⟨max N₀ N₁, fun n hn => ?_⟩
  have h1 := hbound n ((le_max_left N₀ N₁).trans hn)
  have h2 := hN₁ n ((le_max_right N₀ N₁).trans hn)
  rw [Real.dist_eq, sub_zero] at h2
  have h3 : C * |ε n| < δ := (le_abs_self _).trans_lt h2
  linarith
