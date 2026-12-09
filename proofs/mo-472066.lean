import OMAStatements.S_mo_472066

open OMA.S_mo_472066
open Set Filter Topology
open scoped ContDiff Interval InnerProductSpace

namespace OMA.P_mo_472066

noncomputable def qHyp (x : Plane) : ℝ :=
  4 / (1 - ‖x‖ ^ 2) ^ 2

noncomputable def uSeq (n : ℕ) (x : Plane) : ℝ :=
  Real.cos ((n + 1 : ℝ) * x 0) / ((n + 1 : ℝ) ^ 2)

noncomputable def qSeq (n : ℕ) (x : Plane) : ℝ :=
  qHyp x * Real.exp (uSeq n x)

noncomputable def mVal : ℝ := Real.exp (-1) / 2

noncomputable def MVal : ℝ := 3 * Real.exp 1 / 2

noncomputable def e0 : Plane := EuclideanSpace.basisFun (Fin 2) ℝ 0

lemma norm_lt_one_of_mem_disk {x : Plane} (hx : x ∈ disk) : ‖x‖ < 1 := by
  simpa [disk, Metric.mem_ball, dist_zero_right] using hx

lemma norm_sq_lt_one_of_mem_disk {x : Plane} (hx : x ∈ disk) : ‖x‖ ^ 2 < 1 := by
  have h1 : ‖x‖ < 1 := norm_lt_one_of_mem_disk hx
  nlinarith [norm_nonneg x]

lemma one_sub_norm_sq_pos {x : Plane} (hx : x ∈ disk) : 0 < 1 - ‖x‖ ^ 2 := by
  linarith [norm_sq_lt_one_of_mem_disk hx]

lemma qHyp_pos {x : Plane} (hx : x ∈ disk) : 0 < qHyp x := by
  unfold qHyp
  have h := one_sub_norm_sq_pos hx
  positivity

lemma four_le_qHyp {x : Plane} (hx : x ∈ disk) : 4 ≤ qHyp x := by
  unfold qHyp
  have hpos : 0 < 1 - ‖x‖ ^ 2 := one_sub_norm_sq_pos hx
  have hle : (1 - ‖x‖ ^ 2) ^ 2 ≤ 1 := by
    have h1 : 1 - ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    nlinarith
  rw [le_div_iff₀ (sq_pos_of_pos hpos)]
  linarith

lemma abs_uSeq_le_one (n : ℕ) (x : Plane) : |uSeq n x| ≤ 1 := by
  unfold uSeq
  have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith
  have h2 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by nlinarith
  rw [abs_div, abs_of_nonneg (sq_nonneg ((n : ℝ) + 1)), div_le_one (by linarith)]
  exact (Real.abs_cos_le_one _).trans h2

lemma qSeq_pos (n : ℕ) {x : Plane} (hx : x ∈ disk) : 0 < qSeq n x :=
  mul_pos (qHyp_pos hx) (Real.exp_pos _)

lemma contDiffOn_qHyp : ContDiffOn ℝ ∞ qHyp disk := by
  unfold qHyp
  refine ContDiffOn.div contDiffOn_const ?_ ?_
  · exact ((contDiff_const.sub (contDiff_norm_sq ℝ)).pow 2).contDiffOn
  · intro x hx
    exact pow_ne_zero 2 (ne_of_gt (one_sub_norm_sq_pos hx))

lemma contDiff_uSeq (n : ℕ) : ContDiff ℝ ∞ (uSeq n) := by
  unfold uSeq
  have hproj : ContDiff ℝ ∞ (fun x : Plane => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  exact (Real.contDiff_cos.comp (contDiff_const.mul hproj)).div_const _

lemma contDiffOn_qSeq (n : ℕ) : ContDiffOn ℝ ∞ (qSeq n) disk :=
  contDiffOn_qHyp.mul (Real.contDiff_exp.comp (contDiff_uSeq n)).contDiffOn


def seg (x y : Plane) (t : ℝ) : Plane := (1 - t) • x + t • y

lemma contDiffOn_seg (x y : Plane) : ContDiffOn ℝ 1 (seg x y) (Icc 0 1) := by
  unfold seg
  exact (((contDiff_const.sub contDiff_id).smul contDiff_const).add
    (contDiff_id.smul contDiff_const)).contDiffOn

lemma seg_mapsTo_disk {x y : Plane} (hx : x ∈ disk) (hy : y ∈ disk) :
    MapsTo (seg x y) (Icc 0 1) disk := by
  intro t ht
  have hx' : ‖x‖ < 1 := norm_lt_one_of_mem_disk hx
  have hy' : ‖y‖ < 1 := norm_lt_one_of_mem_disk hy
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  simp only [disk, Metric.mem_ball, dist_zero_right, seg]
  calc
    ‖(1 - t) • x + t • y‖ ≤ ‖(1 - t) • x‖ + ‖t • y‖ := norm_add_le _ _
    _ = (1 - t) * ‖x‖ + t * ‖y‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht0]
    _ < (1 - t) * 1 + t * 1 := by
      rcases eq_or_lt_of_le ht0 with rfl | hpos
      · linarith
      · nlinarith
    _ = 1 := by ring

lemma seg_mapsTo_closedBall {x y : Plane} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖seg x y t‖ ≤ r := by
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  calc
    ‖(1 - t) • x + t • y‖ ≤ ‖(1 - t) • x‖ + ‖t • y‖ := norm_add_le _ _
    _ = (1 - t) * ‖x‖ + t * ‖y‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht0]
    _ ≤ (1 - t) * r + t * r := by nlinarith
    _ = r := by ring

lemma hasDerivAt_seg (x y : Plane) (t : ℝ) : HasDerivAt (seg x y) (y - x) t := by
  unfold seg
  have h1 : HasDerivAt (fun s : ℝ => (1 - s) • x) ((-1 : ℝ) • x) t :=
    ((hasDerivAt_id t).const_sub (1 : ℝ)).smul_const x
  have h2 : HasDerivAt (fun s : ℝ => s • y) ((1 : ℝ) • y) t :=
    (hasDerivAt_id t).smul_const y
  have h3 : HasDerivAt (fun s : ℝ => (1 - s) • x + s • y) ((-1 : ℝ) • x + (1 : ℝ) • y) t :=
    h1.add h2
  have h4 : (-1 : ℝ) • x + (1 : ℝ) • y = y - x := by
    rw [neg_one_smul, one_smul]; abel
  rw [h4] at h3
  exact h3

lemma derivWithin_seg (x y : Plane) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin (seg x y) (Icc 0 1) t = y - x := by
  have h := (hasDerivAt_seg x y t).hasDerivWithinAt (s := Icc 0 1)
  exact h.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

lemma lengthSet_bddBelow (q : Plane → ℝ) (x y : Plane) :
    BddBelow {l : ℝ | ∃ γ : ℝ → Plane,
      ContDiffOn ℝ 1 γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) disk ∧ γ 0 = x ∧ γ 1 = y ∧
      l = ∫ t in (0 : ℝ)..1, Real.sqrt (q (γ t)) * ‖derivWithin γ (Icc 0 1) t‖} := by
  refine ⟨0, ?_⟩
  rintro l ⟨γ, _, _, _, _, rfl⟩
  exact intervalIntegral.integral_nonneg zero_le_one (fun t _ => by positivity)

lemma lengthSet_nonempty (q : Plane → ℝ) {x y : Plane} (hx : x ∈ disk) (hy : y ∈ disk) :
    {l : ℝ | ∃ γ : ℝ → Plane,
      ContDiffOn ℝ 1 γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) disk ∧ γ 0 = x ∧ γ 1 = y ∧
      l = ∫ t in (0 : ℝ)..1, Real.sqrt (q (γ t)) * ‖derivWithin γ (Icc 0 1) t‖}.Nonempty := by
  refine ⟨_, seg x y, contDiffOn_seg x y, seg_mapsTo_disk hx hy, ?_, ?_, rfl⟩ <;>
    simp [seg]

lemma lengthDistance_nonneg (q : Plane → ℝ) {x y : Plane} (hx : x ∈ disk) (hy : y ∈ disk) :
    0 ≤ lengthDistance q x y := by
  unfold lengthDistance
  refine le_csInf (lengthSet_nonempty q hx hy) ?_
  rintro l ⟨γ, _, _, _, _, rfl⟩
  exact intervalIntegral.integral_nonneg zero_le_one (fun t _ => by positivity)

lemma path_hasDerivAt_on_Ioo {γ : ℝ → Plane} (hγ : ContDiffOn ℝ 1 γ (Icc 0 1))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt γ (derivWithin γ (Icc 0 1) t) t := by
  have hmem : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  have hdiff : DifferentiableWithinAt ℝ γ (Icc 0 1) t :=
    hγ.differentiableOn one_ne_zero t hmem
  have hdw : HasDerivWithinAt γ (derivWithin γ (Icc 0 1) t) (Icc 0 1) t :=
    hdiff.hasDerivWithinAt
  exact hdw.hasDerivAt (Icc_mem_nhds ht.1 ht.2)

lemma path_continuousOn_derivWithin {γ : ℝ → Plane} (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) :
    ContinuousOn (derivWithin γ (Icc 0 1)) (Icc 0 1) :=
  hγ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl

lemma euclidean_le_lengthDistance (n : ℕ) {x y : Plane} (hx : x ∈ disk) (hy : y ∈ disk) :
    2 * Real.sqrt (Real.exp (-1)) * ‖y - x‖ ≤ lengthDistance (qSeq n) x y := by
  unfold lengthDistance
  refine le_csInf (lengthSet_nonempty (qSeq n) hx hy) ?_
  rintro l ⟨γ, hγ, hmaps, hγ0, hγ1, rfl⟩
  have hcont_d : ContinuousOn (derivWithin γ (Icc 0 1)) (Icc 0 1) :=
    path_continuousOn_derivWithin hγ
  have hint_d : IntervalIntegrable (derivWithin γ (Icc 0 1)) MeasureTheory.volume 0 1 :=
    hcont_d.intervalIntegrable_of_Icc zero_le_one
  have hftc : ∫ t in (0 : ℝ)..1, derivWithin γ (Icc 0 1) t = y - x := by
    rw [← hγ0, ← hγ1]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      hγ.continuousOn (fun t ht => path_hasDerivAt_on_Ioo hγ ht) hint_d
  have hnorm_le : ‖y - x‖ ≤ ∫ t in (0 : ℝ)..1, ‖derivWithin γ (Icc 0 1) t‖ := by
    rw [← hftc]
    exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
  have hcont_q : ContinuousOn (fun t => Real.sqrt (qSeq n (γ t))) (Icc 0 1) :=
    (((contDiffOn_qSeq n).continuousOn.comp hγ.continuousOn hmaps)).sqrt
  have hint_rhs : IntervalIntegrable
      (fun t => Real.sqrt (qSeq n (γ t)) * ‖derivWithin γ (Icc 0 1) t‖)
      MeasureTheory.volume 0 1 :=
    (hcont_q.mul hcont_d.norm).intervalIntegrable_of_Icc zero_le_one
  have hint_lhs : IntervalIntegrable
      (fun t => 2 * Real.sqrt (Real.exp (-1)) * ‖derivWithin γ (Icc 0 1) t‖)
      MeasureTheory.volume 0 1 :=
    (continuousOn_const.mul hcont_d.norm).intervalIntegrable_of_Icc zero_le_one
  calc
    2 * Real.sqrt (Real.exp (-1)) * ‖y - x‖
        ≤ 2 * Real.sqrt (Real.exp (-1)) * ∫ t in (0 : ℝ)..1, ‖derivWithin γ (Icc 0 1) t‖ := by
          gcongr
    _ = ∫ t in (0 : ℝ)..1, 2 * Real.sqrt (Real.exp (-1)) * ‖derivWithin γ (Icc 0 1) t‖ := by
          rw [intervalIntegral.integral_const_mul]
    _ ≤ ∫ t in (0 : ℝ)..1, Real.sqrt (qSeq n (γ t)) * ‖derivWithin γ (Icc 0 1) t‖ := by
          refine intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs ?_
          intro t ht
          have hmem : γ t ∈ disk := hmaps ht
          have hq4 : 4 ≤ qHyp (γ t) := four_le_qHyp hmem
          have hu : -1 ≤ uSeq n (γ t) := neg_le_of_abs_le (abs_uSeq_le_one n (γ t))
          have hexp : Real.exp (-1) ≤ Real.exp (uSeq n (γ t)) := Real.exp_le_exp.mpr hu
          have hqle : 4 * Real.exp (-1) ≤ qSeq n (γ t) := by
            unfold qSeq
            exact mul_le_mul hq4 hexp (Real.exp_nonneg _) (by positivity)
          have hsqrt : 2 * Real.sqrt (Real.exp (-1)) ≤ Real.sqrt (qSeq n (γ t)) := by
            calc
              2 * Real.sqrt (Real.exp (-1)) = Real.sqrt 4 * Real.sqrt (Real.exp (-1)) := by
                norm_num
              _ = Real.sqrt (4 * Real.exp (-1)) := (Real.sqrt_mul (by norm_num) _).symm
              _ ≤ Real.sqrt (qSeq n (γ t)) := Real.sqrt_le_sqrt hqle
          exact mul_le_mul_of_nonneg_right hsqrt (norm_nonneg _)

noncomputable def radialPotential (z : Plane) : ℝ := -Real.log (1 - ‖z‖ ^ 2)

lemma radialPotential_diff_le_lengthDistance (n : ℕ) {x y : Plane}
    (hx : x ∈ disk) (hy : y ∈ disk) :
    |radialPotential y - radialPotential x| ≤
      Real.sqrt (Real.exp 1) * lengthDistance (qSeq n) x y := by
  have hpos_e : 0 < Real.sqrt (Real.exp 1) := Real.sqrt_pos.mpr (Real.exp_pos 1)
  rw [← div_le_iff₀' hpos_e]
  unfold lengthDistance
  refine le_csInf (lengthSet_nonempty (qSeq n) hx hy) ?_
  rintro l ⟨γ, hγ, hmaps, hγ0, hγ1, rfl⟩
  rw [div_le_iff₀' hpos_e]
  let g : ℝ → ℝ := fun t => 2 * inner ℝ (γ t) (derivWithin γ (Icc 0 1) t) / (1 - ‖γ t‖ ^ 2)
  have hcont_d : ContinuousOn (derivWithin γ (Icc 0 1)) (Icc 0 1) :=
    path_continuousOn_derivWithin hγ
  have hcont_phi : ContinuousOn (fun t => radialPotential (γ t)) (Icc 0 1) := by
    unfold radialPotential
    refine ContinuousOn.neg ?_
    refine ContinuousOn.log ?_ (fun t ht => ne_of_gt (one_sub_norm_sq_pos (hmaps ht)))
    exact continuousOn_const.sub (hγ.continuousOn.norm.pow 2)
  have hcont_g : ContinuousOn g (Icc 0 1) := by
    refine ContinuousOn.div ?_ ?_ (fun t ht => ne_of_gt (one_sub_norm_sq_pos (hmaps ht)))
    · exact continuousOn_const.mul (hγ.continuousOn.inner hcont_d)
    · exact continuousOn_const.sub (hγ.continuousOn.norm.pow 2)
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s => radialPotential (γ s)) (g t) t := by
    intro t ht
    have hmem : γ t ∈ disk := hmaps (Ioo_subset_Icc_self ht)
    have hγt : HasDerivAt γ (derivWithin γ (Icc 0 1) t) t := path_hasDerivAt_on_Ioo hγ ht
    have hnsq : HasDerivAt (fun s => ‖γ s‖ ^ 2)
        (2 * inner ℝ (γ t) (derivWithin γ (Icc 0 1) t)) t := by
      simpa [real_inner_comm] using hγt.norm_sq
    have hsub : HasDerivAt (fun s => 1 - ‖γ s‖ ^ 2)
        (-(2 * inner ℝ (γ t) (derivWithin γ (Icc 0 1) t))) t := hnsq.const_sub 1
    have hlog := hsub.log (ne_of_gt (one_sub_norm_sq_pos hmem))
    have hneg : HasDerivAt (fun s => -Real.log (1 - ‖γ s‖ ^ 2))
        (-(-(2 * inner ℝ (γ t) (derivWithin γ (Icc 0 1) t)) / (1 - ‖γ t‖ ^ 2))) t := hlog.neg
    have hgt : -(-(2 * inner ℝ (γ t) (derivWithin γ (Icc 0 1) t)) / (1 - ‖γ t‖ ^ 2)) = g t := by
      simp only [g]; ring
    rw [hgt] at hneg
    exact hneg
  have hint_g : IntervalIntegrable g MeasureTheory.volume 0 1 :=
    hcont_g.intervalIntegrable_of_Icc zero_le_one
  have hftc : ∫ t in (0 : ℝ)..1, g t = radialPotential y - radialPotential x := by
    rw [← hγ0, ← hγ1]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      hcont_phi hderiv hint_g
  have hcont_q : ContinuousOn (fun t => Real.sqrt (qSeq n (γ t))) (Icc 0 1) :=
    (((contDiffOn_qSeq n).continuousOn.comp hγ.continuousOn hmaps)).sqrt
  have hint_rhs : IntervalIntegrable
      (fun t => Real.sqrt (Real.exp 1) * (Real.sqrt (qSeq n (γ t)) * ‖derivWithin γ (Icc 0 1) t‖))
      MeasureTheory.volume 0 1 :=
    (continuousOn_const.mul (hcont_q.mul hcont_d.norm)).intervalIntegrable_of_Icc zero_le_one
  calc
    |radialPotential y - radialPotential x| = ‖∫ t in (0 : ℝ)..1, g t‖ := by
      rw [hftc, Real.norm_eq_abs]
    _ ≤ ∫ t in (0 : ℝ)..1, ‖g t‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1,
          Real.sqrt (Real.exp 1) * (Real.sqrt (qSeq n (γ t)) * ‖derivWithin γ (Icc 0 1) t‖) := by
      refine intervalIntegral.integral_mono_on zero_le_one hint_g.norm hint_rhs ?_
      intro t ht
      have hmem : γ t ∈ disk := hmaps ht
      have hpos : 0 < 1 - ‖γ t‖ ^ 2 := one_sub_norm_sq_pos hmem
      have hlt : ‖γ t‖ < 1 := norm_lt_one_of_mem_disk hmem
      have hcs : |inner ℝ (γ t) (derivWithin γ (Icc 0 1) t)| ≤
          ‖γ t‖ * ‖derivWithin γ (Icc 0 1) t‖ := abs_real_inner_le_norm _ _
      have hg_le : ‖g t‖ ≤ 2 / (1 - ‖γ t‖ ^ 2) * ‖derivWithin γ (Icc 0 1) t‖ := by
        rw [Real.norm_eq_abs]
        simp only [g, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hpos]
        calc
          2 * |inner ℝ (γ t) (derivWithin γ (Icc 0 1) t)| / (1 - ‖γ t‖ ^ 2)
              ≤ 2 * (‖γ t‖ * ‖derivWithin γ (Icc 0 1) t‖) / (1 - ‖γ t‖ ^ 2) := by gcongr
          _ ≤ 2 * (1 * ‖derivWithin γ (Icc 0 1) t‖) / (1 - ‖γ t‖ ^ 2) := by gcongr
          _ = 2 / (1 - ‖γ t‖ ^ 2) * ‖derivWithin γ (Icc 0 1) t‖ := by ring
      have hsqrt_hyp : 2 / (1 - ‖γ t‖ ^ 2) = Real.sqrt (qHyp (γ t)) := by
        unfold qHyp
        rw [Real.sqrt_div (by norm_num), Real.sqrt_sq (le_of_lt hpos)]
        norm_num
      have hu : -1 ≤ uSeq n (γ t) := neg_le_of_abs_le (abs_uSeq_le_one n (γ t))
      have hexp : 1 ≤ Real.exp 1 * Real.exp (uSeq n (γ t)) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      have hq_le : 2 / (1 - ‖γ t‖ ^ 2) ≤ Real.sqrt (Real.exp 1) * Real.sqrt (qSeq n (γ t)) := by
        rw [hsqrt_hyp, ← Real.sqrt_mul (Real.exp_nonneg 1)]
        refine Real.sqrt_le_sqrt ?_
        unfold qSeq
        have hqp := le_of_lt (qHyp_pos hmem)
        calc
          qHyp (γ t) = qHyp (γ t) * 1 := (mul_one _).symm
          _ ≤ qHyp (γ t) * (Real.exp 1 * Real.exp (uSeq n (γ t))) :=
            mul_le_mul_of_nonneg_left hexp hqp
          _ = Real.exp 1 * (qHyp (γ t) * Real.exp (uSeq n (γ t))) := by ring
      calc
        ‖g t‖ ≤ 2 / (1 - ‖γ t‖ ^ 2) * ‖derivWithin γ (Icc 0 1) t‖ := hg_le
        _ ≤ Real.sqrt (Real.exp 1) * Real.sqrt (qSeq n (γ t)) * ‖derivWithin γ (Icc 0 1) t‖ :=
          mul_le_mul_of_nonneg_right hq_le (norm_nonneg _)
        _ = Real.sqrt (Real.exp 1) * (Real.sqrt (qSeq n (γ t)) * ‖derivWithin γ (Icc 0 1) t‖) := by
          ring
    _ = Real.sqrt (Real.exp 1) *
          ∫ t in (0 : ℝ)..1, Real.sqrt (qSeq n (γ t)) * ‖derivWithin γ (Icc 0 1) t‖ := by
      rw [intervalIntegral.integral_const_mul]

lemma lengthDistance_le_on_closedBall (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {x y : Plane} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    lengthDistance (qSeq n) x y ≤ (2 * Real.sqrt (Real.exp 1) / (1 - r ^ 2)) * ‖y - x‖ := by
  have hx_d : x ∈ disk := by
    simp only [disk, Metric.mem_ball, dist_zero_right]; linarith
  have hy_d : y ∈ disk := by
    simp only [disk, Metric.mem_ball, dist_zero_right]; linarith
  have hmem_set : (∫ t in (0 : ℝ)..1,
      Real.sqrt (qSeq n (seg x y t)) * ‖derivWithin (seg x y) (Icc 0 1) t‖) ∈
      {l : ℝ | ∃ γ : ℝ → Plane,
        ContDiffOn ℝ 1 γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) disk ∧ γ 0 = x ∧ γ 1 = y ∧
        l = ∫ t in (0 : ℝ)..1, Real.sqrt (qSeq n (γ t)) * ‖derivWithin γ (Icc 0 1) t‖} :=
    ⟨seg x y, contDiffOn_seg x y, seg_mapsTo_disk hx_d hy_d, by simp [seg], by simp [seg], rfl⟩
  refine (csInf_le (lengthSet_bddBelow (qSeq n) x y) hmem_set).trans ?_
  have hcont_seg := (contDiffOn_seg x y).continuousOn
  have hcont_q : ContinuousOn (fun t => Real.sqrt (qSeq n (seg x y t))) (Icc 0 1) :=
    (((contDiffOn_qSeq n).continuousOn.comp hcont_seg (seg_mapsTo_disk hx_d hy_d))).sqrt
  have hcont_d := path_continuousOn_derivWithin (contDiffOn_seg x y)
  have hint_lhs : IntervalIntegrable
      (fun t => Real.sqrt (qSeq n (seg x y t)) * ‖derivWithin (seg x y) (Icc 0 1) t‖)
      MeasureTheory.volume 0 1 :=
    (hcont_q.mul hcont_d.norm).intervalIntegrable_of_Icc zero_le_one
  have hrpos : 0 < 1 - r ^ 2 := by nlinarith
  calc
    ∫ t in (0 : ℝ)..1, Real.sqrt (qSeq n (seg x y t)) * ‖derivWithin (seg x y) (Icc 0 1) t‖
        ≤ ∫ _t in (0 : ℝ)..1, (2 * Real.sqrt (Real.exp 1) / (1 - r ^ 2)) * ‖y - x‖ := by
      refine intervalIntegral.integral_mono_on zero_le_one hint_lhs
        intervalIntegrable_const ?_
      intro t ht
      rw [derivWithin_seg x y ht]
      have hnorm : ‖seg x y t‖ ≤ r := seg_mapsTo_closedBall hx hy ht
      have h1 : 1 - r ^ 2 ≤ 1 - ‖seg x y t‖ ^ 2 := by nlinarith [norm_nonneg (seg x y t)]
      have hqhyp : qHyp (seg x y t) ≤ 4 / (1 - r ^ 2) ^ 2 := by
        unfold qHyp
        gcongr
      have hu : uSeq n (seg x y t) ≤ 1 := le_of_abs_le (abs_uSeq_le_one n (seg x y t))
      have hq : qSeq n (seg x y t) ≤ (4 / (1 - r ^ 2) ^ 2) * Real.exp 1 := by
        unfold qSeq
        exact mul_le_mul hqhyp (Real.exp_le_exp.mpr hu) (Real.exp_nonneg _) (by positivity)
      have hsqrt : Real.sqrt (qSeq n (seg x y t)) ≤ 2 * Real.sqrt (Real.exp 1) / (1 - r ^ 2) := by
        calc
          Real.sqrt (qSeq n (seg x y t))
              ≤ Real.sqrt ((4 / (1 - r ^ 2) ^ 2) * Real.exp 1) := Real.sqrt_le_sqrt hq
          _ = Real.sqrt (4 / (1 - r ^ 2) ^ 2) * Real.sqrt (Real.exp 1) :=
            Real.sqrt_mul (by positivity) _
          _ = (2 / (1 - r ^ 2)) * Real.sqrt (Real.exp 1) := by
            rw [Real.sqrt_div (by norm_num), Real.sqrt_sq (le_of_lt hrpos)]
            norm_num
          _ = 2 * Real.sqrt (Real.exp 1) / (1 - r ^ 2) := by ring
      exact mul_le_mul_of_nonneg_right hsqrt (norm_nonneg _)
    _ = (2 * Real.sqrt (Real.exp 1) / (1 - r ^ 2)) * ‖y - x‖ := by
      simp

lemma completeOnDisk_qSeq (n : ℕ) : completeOnDisk (qSeq n) := by
  intro u hu hcauchy
  have hc_pos : 0 < 2 * Real.sqrt (Real.exp (-1)) := by positivity
  have hu_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy (2 * Real.sqrt (Real.exp (-1)) * ε) (mul_pos hc_pos hε)
    refine ⟨N, fun i hi j hj => ?_⟩
    have hle := euclidean_le_lengthDistance n (hu j) (hu i)
    have hlt := hN j hj i hi
    rw [dist_eq_norm]
    nlinarith
  obtain ⟨x, hx_lim⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hx_disk : x ∈ disk := by
    obtain ⟨N, hN⟩ := hcauchy 1 zero_lt_one
    let C : ℝ := radialPotential (u N) + Real.sqrt (Real.exp 1)
    have hbd : ∀ j ≥ N, ‖u j‖ ^ 2 ≤ 1 - Real.exp (-C) := by
      intro j hj
      have h1 := radialPotential_diff_le_lengthDistance n (hu N) (hu j)
      have h2 := hN N le_rfl j hj
      have h3 : radialPotential (u j) ≤ C := by
        have habs : radialPotential (u j) - radialPotential (u N) ≤
            |radialPotential (u j) - radialPotential (u N)| := le_abs_self _
        have hmul : Real.sqrt (Real.exp 1) * lengthDistance (qSeq n) (u N) (u j) ≤
            Real.sqrt (Real.exp 1) := by
          nlinarith [Real.sqrt_nonneg (Real.exp 1)]
        linarith
      have h4 : -C ≤ Real.log (1 - ‖u j‖ ^ 2) := by
        unfold radialPotential at h3; linarith
      have h5 : Real.exp (-C) ≤ 1 - ‖u j‖ ^ 2 := by
        calc
          Real.exp (-C) ≤ Real.exp (Real.log (1 - ‖u j‖ ^ 2)) := Real.exp_le_exp.mpr h4
          _ = 1 - ‖u j‖ ^ 2 := Real.exp_log (one_sub_norm_sq_pos (hu j))
      linarith
    have hlim_sq : Tendsto (fun j => ‖u j‖ ^ 2) atTop (nhds (‖x‖ ^ 2)) :=
      (hx_lim.norm).pow 2
    have hx_sq : ‖x‖ ^ 2 ≤ 1 - Real.exp (-C) :=
      le_of_tendsto hlim_sq (eventually_atTop.mpr ⟨N, hbd⟩)
    have hx_lt1 : ‖x‖ < 1 := by
      have hpos : 0 < Real.exp (-C) := Real.exp_pos (-C)
      nlinarith [norm_nonneg x]
    simpa [disk, Metric.mem_ball, dist_zero_right] using hx_lt1
  refine ⟨x, hx_disk, ?_⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (1 + ‖x‖) / 2 := ⟨_, rfl⟩
  have hx_lt1 : ‖x‖ < 1 := norm_lt_one_of_mem_disk hx_disk
  have hr0 : 0 ≤ r := by linarith [norm_nonneg x]
  have hr1 : r < 1 := by linarith
  have hxr : ‖x‖ ≤ r := by linarith
  have hev : ∀ᶠ i in atTop, ‖u i‖ ≤ r := by
    have hlt : ‖x‖ < r := by linarith
    exact (hx_lim.norm).eventually (ge_mem_nhds hlt)
  have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0) := tendsto_const_nhds
  have hupper : Tendsto (fun i => (2 * Real.sqrt (Real.exp 1) / (1 - r ^ 2)) * ‖x - u i‖)
      atTop (nhds 0) := by
    have hdiff : Tendsto (fun i => ‖x - u i‖) atTop (nhds 0) := by
      simpa [dist_eq_norm'] using hx_lim.dist (tendsto_const_nhds (x := x))
    simpa using hdiff.const_mul (2 * Real.sqrt (Real.exp 1) / (1 - r ^ 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero hupper ?_ ?_
  · exact Eventually.of_forall (fun i => lengthDistance_nonneg (qSeq n) (hu i) hx_disk)
  · filter_upwards [hev] with i hi
    exact lengthDistance_le_on_closedBall n hr0 hr1 hi hxr


lemma isOpen_disk : IsOpen disk := Metric.isOpen_ball

lemma uniqueDiffOn_disk : UniqueDiffOn ℝ disk :=
  isOpen_disk.uniqueDiffOn

lemma laplacian_neg_two_log_one_sub_norm_sq {x : Plane} (hx : x ∈ disk) :
    (Δ[disk] (fun y : Plane => -2 * Real.log (1 - ‖y‖ ^ 2))) x = 2 * qHyp x := by
  let f : Plane → ℝ := fun y => -2 * Real.log (1 - ‖y‖ ^ 2)
  have hf1 : ∀ y ∈ disk, HasFDerivAt f ((4 / (1 - ‖y‖ ^ 2)) • innerSL ℝ y) y := by
    intro y hy
    have hnsq : HasFDerivAt (fun z : Plane => ‖z‖ ^ 2) (2 • innerSL ℝ y) y :=
      (hasStrictFDerivAt_norm_sq y).hasFDerivAt
    have hsub : HasFDerivAt (fun z : Plane => 1 - ‖z‖ ^ 2) (-(2 • innerSL ℝ y)) y :=
      hnsq.const_sub 1
    have hlog := hsub.log (ne_of_gt (one_sub_norm_sq_pos hy))
    have hmul := hlog.const_mul (-2 : ℝ)
    refine hmul.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply,
      smul_eq_mul, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hfderiv_eq : fderiv ℝ f =ᶠ[𝓝 x] fun y => (4 / (1 - ‖y‖ ^ 2)) • innerSL ℝ y := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    exact (hf1 y hy).fderiv
  have hcoeff : HasFDerivAt (fun y : Plane => 4 / (1 - ‖y‖ ^ 2))
      ((8 / (1 - ‖x‖ ^ 2) ^ 2) • innerSL ℝ x) x := by
    have hnsq : HasFDerivAt (fun z : Plane => ‖z‖ ^ 2) (2 • innerSL ℝ x) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have hsub : HasFDerivAt (fun z : Plane => 1 - ‖z‖ ^ 2) (-(2 • innerSL ℝ x)) x :=
      hnsq.const_sub 1
    have hne : 1 - ‖x‖ ^ 2 ≠ 0 := ne_of_gt (one_sub_norm_sq_pos hx)
    have hinv := (hasDerivAt_inv hne).comp_hasFDerivAt x hsub
    have hmul : HasFDerivAt (fun y : Plane => 4 / (1 - ‖y‖ ^ 2)) _ x :=
      (hinv.const_mul (4 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall (fun y => by simp [div_eq_mul_inv]))
    refine hmul.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, smul_eq_mul,
      innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp
    ring
  have hf2 := hcoeff.smul (innerSL ℝ (E := Plane)).hasFDerivAt
  have hf2' := hf2.congr_of_eventuallyEq hfderiv_eq
  rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis
    _ uniqueDiffOn_disk hx (EuclideanSpace.basisFun (Fin 2) ℝ)]
  have hterm : ∀ i : Fin 2,
      iteratedFDerivWithin ℝ 2 (fun y : Plane => -2 * Real.log (1 - ‖y‖ ^ 2)) disk x
        ![EuclideanSpace.basisFun (Fin 2) ℝ i, EuclideanSpace.basisFun (Fin 2) ℝ i] =
      8 / (1 - ‖x‖ ^ 2) ^ 2 * (x i) ^ 2 + 4 / (1 - ‖x‖ ^ 2) := by
    intro i
    change iteratedFDerivWithin ℝ 2 f disk x
        ![EuclideanSpace.basisFun (Fin 2) ℝ i, EuclideanSpace.basisFun (Fin 2) ℝ i] = _
    rw [iteratedFDerivWithin_of_isOpen 2 isOpen_disk hx, iteratedFDeriv_two_apply,
      hf2'.fderiv]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply]
    have hinner : innerSL ℝ x (EuclideanSpace.basisFun (Fin 2) ℝ i) = x i := by
      rw [innerSL_apply_apply, EuclideanSpace.inner_basisFun_real]
    have hself : innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ i)
        (EuclideanSpace.basisFun (Fin 2) ℝ i) = 1 := by
      rw [innerSL_apply_apply, real_inner_self_eq_norm_sq,
        (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 i, one_pow]
    have hinner' : inner ℝ x (EuclideanSpace.basisFun (Fin 2) ℝ i) = x i := by
      rw [EuclideanSpace.inner_basisFun_real]
    have hself' : inner ℝ (EuclideanSpace.basisFun (Fin 2) ℝ i)
        (EuclideanSpace.basisFun (Fin 2) ℝ i) = 1 := by
      rw [real_inner_self_eq_norm_sq,
        (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 i, one_pow]
    simp only [hinner, hself, hinner', hself']
    ring
  simp_rw [hterm, Fin.sum_univ_two]
  have hnorm_sq : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  unfold qHyp
  have hne : 1 - ‖x‖ ^ 2 ≠ 0 := ne_of_gt (one_sub_norm_sq_pos hx)
  field_simp [hne]
  rw [hnorm_sq]
  ring

lemma laplacian_uSeq (n : ℕ) {x : Plane} (hx : x ∈ disk) :
    (Δ[disk] (uSeq n)) x = -Real.cos ((n + 1 : ℝ) * x 0) := by
  let a : ℝ := (n + 1 : ℝ)
  have ha : a ≠ 0 := by positivity
  let p0 : Plane →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  have hu1 : ∀ y : Plane, HasFDerivAt (uSeq n)
      ((-(Real.sin (a * y 0) / a)) • p0) y := by
    intro y
    have h1 : HasFDerivAt (fun z : Plane => a * z 0) (a • p0) y :=
      p0.hasFDerivAt.const_mul a
    have hcos : HasDerivAt (fun t : ℝ => Real.cos t / a ^ 2)
        (-Real.sin (a * y 0) / a ^ 2) (a * y 0) :=
      (Real.hasDerivAt_cos (a * y 0)).div_const (a ^ 2)
    have h2 := hcos.comp_hasFDerivAt y h1
    refine h2.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    field_simp [ha]
  have hfderiv_eq : fderiv ℝ (uSeq n) = fun y => (-(Real.sin (a * y 0) / a)) • p0 := by
    ext y v
    rw [(hu1 y).fderiv]
  have hcoeff : HasFDerivAt (fun y : Plane => -(Real.sin (a * y 0) / a))
      ((-Real.cos (a * x 0)) • p0) x := by
    have h1 : HasFDerivAt (fun z : Plane => a * z 0) (a • p0) x :=
      p0.hasFDerivAt.const_mul a
    have hsin : HasDerivAt (fun t : ℝ => -(Real.sin t / a))
        (-(Real.cos (a * x 0) / a)) (a * x 0) :=
      ((Real.hasDerivAt_sin (a * x 0)).div_const a).neg
    have h2 := hsin.comp_hasFDerivAt x h1
    refine h2.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    field_simp [ha]
  have hu2 : HasFDerivAt (fderiv ℝ (uSeq n))
      (((-Real.cos (a * x 0)) • p0).smulRight p0) x := by
    rw [hfderiv_eq]
    exact hcoeff.smul_const p0
  rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis
    _ uniqueDiffOn_disk hx (EuclideanSpace.basisFun (Fin 2) ℝ), Fin.sum_univ_two]
  have hterm : ∀ i : Fin 2,
      iteratedFDerivWithin ℝ 2 (uSeq n) disk x
        ![EuclideanSpace.basisFun (Fin 2) ℝ i, EuclideanSpace.basisFun (Fin 2) ℝ i] =
      -Real.cos (a * x 0) * (p0 (EuclideanSpace.basisFun (Fin 2) ℝ i)) ^ 2 := by
    intro i
    rw [iteratedFDerivWithin_of_isOpen 2 isOpen_disk hx, iteratedFDeriv_two_apply,
      hu2.fderiv]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  rw [hterm 0, hterm 1]
  have hp00 : p0 (EuclideanSpace.basisFun (Fin 2) ℝ 0) = 1 := by
    simp [p0, EuclideanSpace.basisFun_apply]
  have hp01 : p0 (EuclideanSpace.basisFun (Fin 2) ℝ 1) = 0 := by
    simp [p0, EuclideanSpace.basisFun_apply]
  rw [hp00, hp01]
  ring

lemma laplacian_log_qSeq (n : ℕ) {x : Plane} (hx : x ∈ disk) :
    (Δ[disk] (fun y => Real.log (qSeq n y))) x = 2 * qHyp x - Real.cos ((n + 1 : ℝ) * x 0) := by
  have heq : (fun y => Real.log (qSeq n y)) =ᶠ[𝓝[disk] x]
      ((fun _ : Plane => Real.log 4) +
        (fun y : Plane => -2 * Real.log (1 - ‖y‖ ^ 2))) + uSeq n := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hpos : 0 < 1 - ‖y‖ ^ 2 := one_sub_norm_sq_pos hy
    simp only [Pi.add_apply, qSeq, qHyp]
    rw [Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)), Real.log_exp,
      Real.log_div (by norm_num) (pow_ne_zero 2 (ne_of_gt hpos)), Real.log_pow]
    ring
  have hcongr := (InnerProductSpace.laplacianWithin_congr_nhdsWithin heq uniqueDiffOn_disk).self_of_nhdsWithin hx
  rw [hcongr]
  have hc1 : ContDiffWithinAt ℝ 2 (fun _ : Plane => Real.log 4) disk x := contDiffWithinAt_const
  have hc2 : ContDiffWithinAt ℝ 2 (fun y : Plane => -2 * Real.log (1 - ‖y‖ ^ 2)) disk x := by
    refine contDiffWithinAt_const.mul ?_
    refine ContDiffWithinAt.log ?_ (ne_of_gt (one_sub_norm_sq_pos hx))
    exact (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffWithinAt
  have hc3 : ContDiffWithinAt ℝ 2 (uSeq n) disk x :=
    ((contDiff_uSeq n).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
  have hc12 : ContDiffWithinAt ℝ 2
      ((fun _ : Plane => Real.log 4) + fun y : Plane => -2 * Real.log (1 - ‖y‖ ^ 2)) disk x :=
    hc1.add hc2
  rw [hc12.laplacianWithin_add hc3 uniqueDiffOn_disk hx,
    hc1.laplacianWithin_add hc2 uniqueDiffOn_disk hx]
  have hconst : (Δ[disk] (fun _ : Plane => Real.log 4)) x = 0 := by
    rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis
      _ uniqueDiffOn_disk hx (EuclideanSpace.basisFun (Fin 2) ℝ)]
    simp [iteratedFDerivWithin_of_isOpen 2 isOpen_disk hx,
      iteratedFDeriv_const_of_ne two_ne_zero]
  rw [hconst, zero_add, laplacian_neg_two_log_one_sub_norm_sq hx, laplacian_uSeq n hx]
  ring

lemma curvature_qSeq_bounds (n : ℕ) {x : Plane} (hx : x ∈ disk) :
    -MVal ≤ curvature (qSeq n) x ∧ curvature (qSeq n) x ≤ -mVal := by
  unfold curvature
  rw [laplacian_log_qSeq n hx]
  have hq4 : 4 ≤ qHyp x := four_le_qHyp hx
  have hqpos : 0 < qHyp x := qHyp_pos hx
  have hcos : |Real.cos ((n + 1 : ℝ) * x 0)| ≤ 1 := Real.abs_cos_le_one _
  have hu : |uSeq n x| ≤ 1 := abs_uSeq_le_one n x
  have h1 : qHyp x ≤ 2 * qHyp x - Real.cos ((n + 1 : ℝ) * x 0) := by
    linarith [le_of_abs_le hcos]
  have h2 : 2 * qHyp x - Real.cos ((n + 1 : ℝ) * x 0) ≤ 3 * qHyp x := by
    linarith [neg_le_of_abs_le hcos]
  have hexp_lo : Real.exp (-1) ≤ Real.exp (-uSeq n x) :=
    Real.exp_le_exp.mpr (by linarith [le_of_abs_le hu])
  have hexp_hi : Real.exp (-uSeq n x) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr (by linarith [neg_le_of_abs_le hu])
  have hrewrite : -(2 * qHyp x - Real.cos ((n + 1 : ℝ) * x 0)) / (2 * qSeq n x) =
      -((2 * qHyp x - Real.cos ((n + 1 : ℝ) * x 0)) / (2 * qHyp x)) * Real.exp (-uSeq n x) := by
    unfold qSeq
    rw [Real.exp_neg]
    field_simp [ne_of_gt hqpos, ne_of_gt (Real.exp_pos (uSeq n x))]
  rw [hrewrite]
  have hratio_lo : (1 / 2 : ℝ) ≤ (2 * qHyp x - Real.cos ((n + 1 : ℝ) * x 0)) / (2 * qHyp x) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hratio_hi : (2 * qHyp x - Real.cos ((n + 1 : ℝ) * x 0)) / (2 * qHyp x) ≤ 3 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  unfold MVal mVal
  constructor
  · have : ((2 * qHyp x - Real.cos ((n + 1 : ℝ) * x 0)) / (2 * qHyp x)) * Real.exp (-uSeq n x) ≤
        (3 / 2) * Real.exp 1 :=
      mul_le_mul hratio_hi hexp_hi (Real.exp_nonneg _) (by norm_num)
    linarith
  · have : (1 / 2) * Real.exp (-1) ≤
        ((2 * qHyp x - Real.cos ((n + 1 : ℝ) * x 0)) / (2 * qHyp x)) * Real.exp (-uSeq n x) :=
      mul_le_mul hratio_lo hexp_lo (Real.exp_nonneg _) (by linarith)
    linarith


lemma iteratedFDeriv_two_apply_self {f : Plane → ℝ} (hf : ContDiffAt ℝ 2 f 0) (v : Plane) :
    iteratedFDeriv ℝ 2 f 0 ![v, v] = deriv (deriv (fun t : ℝ => f (t • v))) 0 := by
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s • v) v t := fun t => by
    simpa using (hasDerivAt_id t).smul_const v
  have hfd_nhds : ∀ᶠ y in 𝓝 (0 : Plane), DifferentiableAt ℝ f y :=
    (hf.eventually (by decide)).mono (fun y hy => hy.differentiableAt (by decide))
  have hderiv1 : deriv (fun t : ℝ => f (t • v)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ => fderiv ℝ f (t • v) v := by
    have hcont : ContinuousAt (fun t : ℝ => t • v) 0 := (hline 0).continuousAt
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f (t • v) := by
      have : (0 : ℝ) • v = 0 := zero_smul ℝ v
      exact hcont.tendsto.eventually (by rwa [this])
    filter_upwards [hmem] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) 0 := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) 0 := by
      simpa using hf.fderiv_right (m := 1) (by decide)
    exact h1.differentiableAt one_ne_zero
  have hderiv2 : HasDerivAt (fun t : ℝ => fderiv ℝ f (t • v) v)
      (fderiv ℝ (fderiv ℝ f) 0 v v) 0 := by
    have hfd_at : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) 0) ((0 : ℝ) • v) := by
      simpa [zero_smul] using hfd_diff.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ => fderiv ℝ f (t • v))
        (fderiv ℝ (fderiv ℝ f) 0 v) 0 :=
      hfd_at.comp_hasDerivAt 0 (hline 0)
    simpa using hcomp.clm_apply (hasDerivAt_const 0 v)
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hderiv1.deriv_eq, hderiv2.deriv]

lemma norm_smul_e0 (t : ℝ) : ‖t • e0‖ = |t| := by
  rw [norm_smul, Real.norm_eq_abs]
  have he0 : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one 0
  rw [he0, mul_one]

lemma e0_apply_zero : e0 0 = 1 := by
  simp [e0, EuclideanSpace.basisFun_apply]

lemma hasDerivAt_f1 (t : ℝ) (ht : |t| < 1) :
    HasDerivAt (fun s : ℝ => 4 / (1 - s ^ 2) ^ 2) (16 * t / (1 - t ^ 2) ^ 3) t := by
  have hne : 1 - t ^ 2 ≠ 0 := by
    have : t ^ 2 < 1 := by nlinarith [abs_lt.mp ht]
    linarith
  have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-2 * t) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ => (1 - s ^ 2) ^ 2) (2 * (1 - t ^ 2) ^ 1 * (-2 * t)) t :=
    (h1.pow 2).congr_deriv (by ring)
  have h3 : HasDerivAt (fun s : ℝ => 4 / (1 - s ^ 2) ^ 2)
      (4 * (-(2 * (1 - t ^ 2) ^ 1 * (-2 * t)) / ((1 - t ^ 2) ^ 2) ^ 2)) t := by
    have h4 := (h2.inv (pow_ne_zero 2 hne)).const_mul 4
    exact h4.congr_of_eventuallyEq (Eventually.of_forall (fun s => by simp [div_eq_mul_inv]))
  exact h3.congr_deriv (by field_simp [hne]; ring)

lemma hasDerivAt_f1_deriv_zero :
    HasDerivAt (fun t : ℝ => 16 * t / (1 - t ^ 2) ^ 3) 16 0 := by
  have hnum : HasDerivAt (fun t : ℝ => 16 * t) 16 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_mul 16).congr_deriv (by norm_num)
  have hden : HasDerivAt (fun t : ℝ => (1 - t ^ 2) ^ 3) 0 0 := by
    have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) 0 0 :=
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_pow 2 (0 : ℝ))).congr_deriv (by norm_num)
    exact (h1.pow 3).congr_deriv (by norm_num)
  exact (hnum.div hden (by norm_num)).congr_deriv (by norm_num)

lemma second_deriv_qHyp_line :
    deriv (deriv (fun t : ℝ => qHyp (t • e0))) 0 = 16 := by
  have heq : (fun t : ℝ => qHyp (t • e0)) = fun t : ℝ => 4 / (1 - t ^ 2) ^ 2 := by
    ext t
    simp [qHyp, norm_smul_e0, sq_abs]
  rw [heq]
  have hd1_eq : deriv (fun s : ℝ => 4 / (1 - s ^ 2) ^ 2) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ => 16 * t / (1 - t ^ 2) ^ 3 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
    have hlt : |t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    exact (hasDerivAt_f1 t hlt).deriv
  rw [hd1_eq.deriv_eq, hasDerivAt_f1_deriv_zero.deriv]

lemma second_deriv_qSeq_line (m : ℕ) :
    deriv (deriv (fun t : ℝ => qSeq m (t • e0))) 0 =
      12 * Real.exp (1 / ((m + 1 : ℝ) ^ 2)) := by
  let a : ℝ := (m + 1 : ℝ)
  have ha : a ≠ 0 := by positivity
  let f1 : ℝ → ℝ := fun t => 4 / (1 - t ^ 2) ^ 2
  let f2 : ℝ → ℝ := fun t => Real.exp (Real.cos (a * t) / a ^ 2)
  have heq : (fun t : ℝ => qSeq m (t • e0)) = fun t => f1 t * f2 t := by
    ext t
    simp [qSeq, qHyp, uSeq, f1, f2, a, norm_smul_e0, sq_abs, e0_apply_zero]
  rw [heq]
  have hf2_d : ∀ t : ℝ, HasDerivAt f2 (f2 t * (-Real.sin (a * t) / a)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => a * s) a t :=
      ((hasDerivAt_id t).const_mul a).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ => Real.cos (a * s)) (-Real.sin (a * t) * a) t :=
      (Real.hasDerivAt_cos (a * t)).comp t h1
    have h3 : HasDerivAt (fun s : ℝ => Real.cos (a * s) / a ^ 2)
        (-Real.sin (a * t) / a) t :=
      (h2.div_const (a ^ 2)).congr_deriv (by field_simp [ha])
    simpa [f2] using h3.exp
  have hd1_eq : deriv (fun t => f1 t * f2 t) =ᶠ[𝓝 (0 : ℝ)]
      fun t => (16 * t / (1 - t ^ 2) ^ 3) * f2 t + f1 t * (f2 t * (-Real.sin (a * t) / a)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
    have hlt : |t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    exact ((hasDerivAt_f1 t hlt).mul (hf2_d t)).deriv
  rw [hd1_eq.deriv_eq]
  have hB : HasDerivAt (fun t : ℝ => -Real.sin (a * t) / a) (-1) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => a * s) a 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul a).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ => Real.sin (a * s)) (Real.cos (a * 0) * a) 0 :=
      (Real.hasDerivAt_sin (a * 0)).comp 0 h1
    have h3 := (h2.neg).div_const a
    exact h3.congr_deriv (by rw [mul_zero, Real.cos_zero, one_mul, neg_div, div_self ha])
  have hf1_0 : HasDerivAt f1 0 0 := (hasDerivAt_f1 0 (by norm_num)).congr_deriv (by norm_num)
  have hf2_0 : HasDerivAt f2 0 0 := (hf2_d 0).congr_deriv (by simp)
  have hterm1 : HasDerivAt (fun t => (16 * t / (1 - t ^ 2) ^ 3) * f2 t)
      (16 * f2 0 + (16 * 0 / (1 - 0 ^ 2) ^ 3) * 0) 0 := hasDerivAt_f1_deriv_zero.mul hf2_0
  have hterm2 : HasDerivAt (fun t => f1 t * (f2 t * (-Real.sin (a * t) / a)))
      (0 * (f2 0 * (-Real.sin (a * 0) / a)) + f1 0 * (0 * (-Real.sin (a * 0) / a) + f2 0 * (-1))) 0 :=
    hf1_0.mul (hf2_0.mul hB)
  have hsum : HasDerivAt (fun t => (16 * t / (1 - t ^ 2) ^ 3) * f2 t +
      f1 t * (f2 t * (-Real.sin (a * t) / a)))
      ((16 * f2 0 + (16 * 0 / (1 - 0 ^ 2) ^ 3) * 0) +
        (0 * (f2 0 * (-Real.sin (a * 0) / a)) + f1 0 * (0 * (-Real.sin (a * 0) / a) + f2 0 * (-1)))) 0 :=
    hterm1.add hterm2
  rw [hsum.deriv]
  simp only [f1, f2, mul_zero, zero_mul, Real.cos_zero, Real.sin_zero, zero_div,
    neg_zero, sub_zero, one_pow, div_one, zero_add, add_zero]
  ring

end OMA.P_mo_472066

open OMA.P_mo_472066

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472066.main) := by
  intro h
  have hm_pos : 0 < mVal := by unfold mVal; positivity
  have hm_le : mVal ≤ MVal := by
    unfold mVal MVal
    have h1 : Real.exp (-1) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
    linarith [Real.exp_pos 1]
  have hsmooth : ∀ n, smoothMetric (qSeq n) := fun n =>
    ⟨contDiffOn_qSeq n, fun x hx => qSeq_pos n hx, completeOnDisk_qSeq n⟩
  have hcurv : ∀ n, ∀ x ∈ disk, -MVal ≤ curvature (qSeq n) x ∧ curvature (qSeq n) x ≤ -mVal :=
    fun n x hx => curvature_qSeq_bounds n hx
  obtain ⟨φ, q₀, hφ, _, hlim⟩ := h mVal MVal hm_pos hm_le qSeq hsmooth hcurv
  let K : Set Plane := Metric.closedBall 0 (1 / 2)
  have hK_comp : IsCompact K := isCompact_closedBall 0 (1 / 2)
  have hK_sub : K ⊆ disk := by
    intro x hx
    simp only [K, Metric.mem_closedBall, dist_zero_right] at hx
    simp only [disk, Metric.mem_ball, dist_zero_right]
    linarith
  have hlim0 := hlim 0 K hK_comp hK_sub
  have hq0_eq : ∀ x ∈ K, q₀ x = qHyp x := by
    intro x hx
    have h1 := hlim0.tendsto_at hx
    have h2 : Tendsto (fun n => qSeq (φ n) x) atTop (nhds (q₀ x)) := by
      have heval : Continuous (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Plane) ℝ =>
          L Fin.elim0) := continuous_eval_const Fin.elim0
      simpa [Function.comp_def, iteratedFDerivWithin_zero_apply] using (heval.tendsto _).comp h1
    have hu_zero : Tendsto (fun n => uSeq (φ n) x) atTop (nhds 0) := by
      refine squeeze_zero_norm (a := fun n => 1 / ((φ n : ℝ) + 1) ^ 2) (fun n => ?_) ?_
      · rw [Real.norm_eq_abs]
        unfold uSeq
        rw [abs_div, abs_of_nonneg (sq_nonneg ((φ n : ℝ) + 1))]
        exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (sq_nonneg _)
      · have hcast : Tendsto (fun n : ℕ => ((φ n : ℝ) + 1) ^ 2) atTop atTop := by
          have h1 : Tendsto (fun n : ℕ => (φ n : ℝ)) atTop atTop :=
            tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
          have h2 : Tendsto (fun n : ℕ => (φ n : ℝ) + 1) atTop atTop :=
            h1.atTop_add tendsto_const_nhds
          exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h2
        exact tendsto_const_nhds.div_atTop hcast
    have h3 : Tendsto (fun n => qSeq (φ n) x) atTop (nhds (qHyp x)) := by
      simpa [qSeq] using (Real.continuous_exp.tendsto 0 |>.comp hu_zero).const_mul (qHyp x)
    exact tendsto_nhds_unique h2 h3
  have h0_mem_K : (0 : Plane) ∈ K := Metric.mem_closedBall_self (by norm_num)
  have h0_mem_disk : (0 : Plane) ∈ disk := hK_sub h0_mem_K
  have hq0_nhds : q₀ =ᶠ[𝓝 (0 : Plane)] qHyp := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : Plane) (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    exact hq0_eq x hx
  have hlim2 := (hlim 2 K hK_comp hK_sub).tendsto_at h0_mem_K
  have hlim2_eval : Tendsto
      (fun n => iteratedFDerivWithin ℝ 2 (qSeq (φ n)) disk 0 ![e0, e0])
      atTop (nhds (iteratedFDerivWithin ℝ 2 q₀ disk 0 ![e0, e0])) := by
    have heval : Continuous (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Plane) ℝ =>
        L ![e0, e0]) := continuous_eval_const ![e0, e0]
    exact (heval.tendsto _).comp hlim2
  have hdisk_open : IsOpen disk := Metric.isOpen_ball
  have hq0_d2 : iteratedFDerivWithin ℝ 2 q₀ disk 0 ![e0, e0] = 16 := by
    rw [iteratedFDerivWithin_of_isOpen 2 hdisk_open h0_mem_disk,
      (hq0_nhds.iteratedFDeriv ℝ 2).self_of_nhds]
    have hcd : ContDiffAt ℝ 2 qHyp 0 :=
      (contDiffOn_qHyp.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
        (hdisk_open.mem_nhds h0_mem_disk)
    rw [iteratedFDeriv_two_apply_self hcd e0, second_deriv_qHyp_line]
  have hqseq_d2 : ∀ n, iteratedFDerivWithin ℝ 2 (qSeq (φ n)) disk 0 ![e0, e0] =
      12 * Real.exp (1 / ((φ n + 1 : ℝ) ^ 2)) := by
    intro n
    rw [iteratedFDerivWithin_of_isOpen 2 hdisk_open h0_mem_disk]
    have hcd : ContDiffAt ℝ 2 (qSeq (φ n)) 0 :=
      ((contDiffOn_qSeq (φ n)).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
        (hdisk_open.mem_nhds h0_mem_disk)
    rw [iteratedFDeriv_two_apply_self hcd e0, second_deriv_qSeq_line (φ n)]
  rw [hq0_d2] at hlim2_eval
  simp_rw [hqseq_d2] at hlim2_eval
  have hlim12 : Tendsto (fun n => 12 * Real.exp (1 / ((φ n + 1 : ℝ) ^ 2))) atTop (nhds 12) := by
    have hcast : Tendsto (fun n : ℕ => ((φ n : ℝ) + 1) ^ 2) atTop atTop := by
      have h1 : Tendsto (fun n : ℕ => (φ n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
      have h2 : Tendsto (fun n : ℕ => (φ n : ℝ) + 1) atTop atTop :=
        h1.atTop_add tendsto_const_nhds
      exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h2
    have hinv : Tendsto (fun n => 1 / ((φ n + 1 : ℝ) ^ 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hcast
    simpa using (Real.continuous_exp.tendsto 0 |>.comp hinv).const_mul 12
  have hcontra : (12 : ℝ) = 16 := tendsto_nhds_unique hlim12 hlim2_eval
  norm_num at hcontra
