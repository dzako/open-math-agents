import OMAStatements.S_mo_101589

-- Problem: Convexified threshold of a function (MathOverflow 101589)
-- Upstream: statements/mo-101589.lean
-- Credit: @StarSelena

open MeasureTheory Set Filter Topology
open scoped Classical

namespace Mo101589Proof

open OMA.S_mo_101589

private def disc (R : ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < R}

private def closedDisc (R : ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ R}

private def dot (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.1 + u.2 * v.2

private def normSq (u : ℝ × ℝ) : ℝ :=
  u.1 ^ 2 + u.2 ^ 2

private noncomputable def indOf (C : Set (ℝ × ℝ)) : ℝ × ℝ → ℝ :=
  fun q => if q ∈ C then 1 else 0

private abbrev S1 : Type :=
  {u : ℝ × ℝ // normSq u = 1}

private lemma normSq_nonneg (u : ℝ × ℝ) : 0 ≤ normSq u := by
  unfold normSq
  positivity

private lemma isOpen_disc (R : ℝ) : IsOpen (disc R) := by
  have hcont : Continuous (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) :=
    (continuous_fst.pow 2).add (continuous_snd.pow 2)
  exact isOpen_Iio.preimage hcont

private lemma isClosed_closedDisc (R : ℝ) : IsClosed (closedDisc R) := by
  have hcont : Continuous (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) :=
    (continuous_fst.pow 2).add (continuous_snd.pow 2)
  exact isClosed_Iic.preimage hcont

private lemma disc_subset_closedDisc (R : ℝ) : disc R ⊆ closedDisc R :=
  fun _ hq => le_of_lt (show _ < R from hq)

private lemma coord_abs_le_of_mem_closedDisc {R : ℝ} (hR : 0 ≤ R) {q : ℝ × ℝ}
    (hq : q ∈ closedDisc R) : |q.1| ≤ Real.sqrt R ∧ |q.2| ≤ Real.sqrt R := by
  have hsq : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR
  have hr : 0 ≤ Real.sqrt R := Real.sqrt_nonneg R
  have h1 : q.1 ^ 2 ≤ Real.sqrt R ^ 2 := by
    have : q.1 ^ 2 + q.2 ^ 2 ≤ R := hq
    nlinarith [sq_nonneg q.2]
  have h2 : q.2 ^ 2 ≤ Real.sqrt R ^ 2 := by
    have : q.1 ^ 2 + q.2 ^ 2 ≤ R := hq
    nlinarith [sq_nonneg q.1]
  constructor
  · rw [← sq_abs] at h1
    nlinarith [abs_nonneg q.1]
  · rw [← sq_abs] at h2
    nlinarith [abs_nonneg q.2]

private lemma isCompact_closedDisc {R : ℝ} (hR : 0 ≤ R) : IsCompact (closedDisc R) := by
  let r := Real.sqrt R
  have hsub : closedDisc R ⊆ Icc (-r) r ×ˢ Icc (-r) r := by
    intro q hq
    have ⟨h1, h2⟩ := coord_abs_le_of_mem_closedDisc hR hq
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_closedDisc R) hsub

private lemma convex_disc (R : ℝ) : Convex ℝ (disc R) := by
  intro x hx y hy a b ha hb hab
  show (a * x.1 + b * y.1) ^ 2 + (a * x.2 + b * y.2) ^ 2 < R
  have hx' : x.1 ^ 2 + x.2 ^ 2 < R := hx
  have hy' : y.1 ^ 2 + y.2 ^ 2 < R := hy
  have h1 : (a * x.1 + b * y.1) ^ 2 ≤ a * x.1 ^ 2 + b * y.1 ^ 2 := by
    have : a * x.1 ^ 2 + b * y.1 ^ 2 - (a * x.1 + b * y.1) ^ 2 = a * b * (x.1 - y.1) ^ 2 := by
      calc a * x.1 ^ 2 + b * y.1 ^ 2 - (a * x.1 + b * y.1) ^ 2
          = a * (a + b) * x.1 ^ 2 + b * (a + b) * y.1 ^ 2 - (a * x.1 + b * y.1) ^ 2 := by
              rw [hab]; ring
        _ = a * b * (x.1 - y.1) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.1 - y.1))]
  have h2 : (a * x.2 + b * y.2) ^ 2 ≤ a * x.2 ^ 2 + b * y.2 ^ 2 := by
    have : a * x.2 ^ 2 + b * y.2 ^ 2 - (a * x.2 + b * y.2) ^ 2 = a * b * (x.2 - y.2) ^ 2 := by
      calc a * x.2 ^ 2 + b * y.2 ^ 2 - (a * x.2 + b * y.2) ^ 2
          = a * (a + b) * x.2 ^ 2 + b * (a + b) * y.2 ^ 2 - (a * x.2 + b * y.2) ^ 2 := by
              rw [hab]; ring
        _ = a * b * (x.2 - y.2) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.2 - y.2))]
  have h3 : a * (x.1 ^ 2 + x.2 ^ 2) + b * (y.1 ^ 2 + y.2 ^ 2) < a * R + b * R := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · have hlt1 : a * (x.1 ^ 2 + x.2 ^ 2) < a * R := mul_lt_mul_of_pos_left hx' ha'
      have hle2 : b * (y.1 ^ 2 + y.2 ^ 2) ≤ b * R := mul_le_mul_of_nonneg_left (le_of_lt hy') hb
      linarith
  have hR_eq : a * R + b * R = R := by rw [← add_mul, hab, one_mul]
  linarith

private lemma isConvexBinary_indOf {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) :
    IsConvexBinary (indOf C) := by
  refine ⟨fun p => ?_, ?_⟩
  · unfold indOf
    split_ifs <;> simp
  · have hsupp : Function.support (indOf C) = C := by
      ext q
      simp [Function.mem_support, indOf]
    rw [hsupp]
    exact hC

private lemma eq_indOf_support {t : ℝ × ℝ → ℝ} (ht : IsConvexBinary t) (q : ℝ × ℝ) :
    t q = indOf (Function.support t) q := by
  unfold indOf
  by_cases hq : q ∈ Function.support t
  · simp only [if_pos hq]
    rcases ht.1 q with h0 | h1
    · exfalso; exact hq h0
    · exact h1
  · simp only [if_neg hq]
    exact Function.notMem_support.mp hq

private lemma objective_nonneg (R : ℝ) (f c : ℝ × ℝ → ℝ) : 0 ≤ objective R f c := by
  unfold objective
  exact integral_nonneg fun _ => abs_nonneg _

private lemma convex_volume_frontier_zero {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) :
    volume (frontier C) = 0 := by
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  exact hC.addHaar_frontier volume

private lemma objective_eq_closure_inter (R : ℝ) (f t : ℝ × ℝ → ℝ) (ht : IsConvexBinary t) :
    objective R f (indOf (closure (Function.support t ∩ disc R))) = objective R f t := by
  set A : Set (ℝ × ℝ) := Function.support t ∩ disc R
  have hA_conv : Convex ℝ A := ht.2.inter (convex_disc R)
  have hfront : volume (frontier A) = 0 := convex_volume_frontier_zero hA_conv
  have hnull : volume (closure A \ A) = 0 := by
    refine measure_mono_null ?_ hfront
    intro q ⟨hqc, hqn⟩
    exact ⟨hqc, fun hqi => hqn (interior_subset hqi)⟩
  have hae : ∀ᵐ q ∂(volume.restrict (disc R)),
      |f q - indOf (closure A) q| = |f q - t q| := by
    have hnotmem : ∀ᵐ q ∂volume, q ∉ closure A \ A := by
      rw [ae_iff]
      have hset : {a | ¬ a ∉ closure A \ A} = closure A \ A := by
        ext a; simp
      rw [hset]
      exact hnull
    filter_upwards [ae_restrict_of_ae hnotmem, ae_restrict_mem (isOpen_disc R).measurableSet] with q hq hqD
    have heq : indOf (closure A) q = t q := by
      rw [eq_indOf_support ht q]
      unfold indOf
      by_cases hqt : q ∈ Function.support t
      · have hqA : q ∈ A := ⟨hqt, hqD⟩
        rw [if_pos (subset_closure hqA), if_pos hqt]
      · have hqA : q ∉ A := fun h => hqt h.1
        have hqC : q ∉ closure A := fun hc => hq ⟨hc, hqA⟩
        rw [if_neg hqC, if_neg hqt]
    rw [heq]
  exact integral_congr_ae hae

private lemma isCompact_S1 : IsCompact {u : ℝ × ℝ | normSq u = 1} := by
  have hcl : IsClosed {u : ℝ × ℝ | normSq u = 1} := by
    have hcont : Continuous normSq := (continuous_fst.pow 2).add (continuous_snd.pow 2)
    exact isClosed_singleton.preimage hcont
  have hsub : {u : ℝ × ℝ | normSq u = 1} ⊆ closedDisc 1 := fun _ hu => le_of_eq hu
  exact (isCompact_closedDisc zero_le_one).of_isClosed_subset hcl hsub

private instance : CompactSpace S1 :=
  isCompact_iff_compactSpace.mp isCompact_S1

private lemma unit_coord_abs_le_one (u : S1) : |u.1.1| ≤ 1 ∧ |u.1.2| ≤ 1 := by
  have hu : u.1 ∈ closedDisc 1 := le_of_eq u.2
  have h := coord_abs_le_of_mem_closedDisc zero_le_one hu
  simpa using h

private lemma exists_unit_sep {C : Set (ℝ × ℝ)} (hC_conv : Convex ℝ C)
    (hC_comp : IsCompact C) (hC_ne : C.Nonempty) {x : ℝ × ℝ} (hx : x ∉ C) :
    ∃ u : S1, ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ C, dot u.1 y + δ ≤ dot u.1 x := by
  have hcont : Continuous (fun y : ℝ × ℝ => normSq (x - y)) := by
    unfold normSq
    exact ((continuous_const.sub continuous_fst).pow 2).add
      ((continuous_const.sub continuous_snd).pow 2)
  obtain ⟨y0, hy0C, hmin⟩ := hC_comp.exists_isMinOn hC_ne hcont.continuousOn
  set d : ℝ × ℝ := x - y0
  have hd_ne : d ≠ 0 := by
    intro h0
    have hxy : x = y0 := sub_eq_zero.mp h0
    exact hx (hxy ▸ hy0C)
  have hd_pos : 0 < normSq d := by
    unfold normSq
    have hne : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hd_ne (Prod.ext h.1 h.2)
    rcases hne with h1 | h2
    · linarith [sq_pos_of_ne_zero h1, sq_nonneg d.2]
    · linarith [sq_nonneg d.1, sq_pos_of_ne_zero h2]
  have hdot_le : ∀ y ∈ C, dot d (y - y0) ≤ 0 := by
    intro y hyC
    by_contra hpos
    push Not at hpos
    set w : ℝ × ℝ := y - y0
    set t : ℝ := min (1 / 2 : ℝ) (dot d w / (normSq w + 1))
    have ht_pos : 0 < t := by
      refine lt_min (by norm_num) ?_
      exact div_pos hpos (by linarith [normSq_nonneg w])
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_le_div : t ≤ dot d w / (normSq w + 1) := min_le_right _ _
    have hzC : (1 - t) • y0 + t • y ∈ C :=
      hC_conv hy0C hyC (by linarith) (le_of_lt ht_pos) (by ring)
    have hle : normSq d ≤ normSq (x - ((1 - t) • y0 + t • y)) := hmin hzC
    have hexpand :
        normSq (x - ((1 - t) • y0 + t • y)) =
          normSq d - 2 * t * dot d w + t ^ 2 * normSq w := by
      simp only [normSq, dot, d, w, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hmul : t * (normSq w + 1) ≤ dot d w :=
      (le_div_iff₀ (by linarith [normSq_nonneg w])).mp ht_le_div
    have hstrict : t ^ 2 * normSq w < 2 * t * dot d w := by
      have h1 : t * normSq w ≤ dot d w := by nlinarith [normSq_nonneg w]
      nlinarith
    linarith
  set L : ℝ := Real.sqrt (normSq d)
  have hL_pos : 0 < L := Real.sqrt_pos.mpr hd_pos
  have hL_sq : L ^ 2 = normSq d := Real.sq_sqrt (le_of_lt hd_pos)
  let u : S1 := ⟨(d.1 / L, d.2 / L), by
    unfold normSq at hL_sq ⊢
    have hLne : L ≠ 0 := ne_of_gt hL_pos
    field_simp
    linarith [hL_sq]⟩
  refine ⟨u, L, hL_pos, fun y hyC => ?_⟩
  have hle0 := hdot_le y hyC
  have hrel : dot d y + normSq d ≤ dot d x := by
    have : dot d (y - y0) = dot d y - dot d y0 := by
      simp only [dot, Prod.fst_sub, Prod.snd_sub]; ring
    have : dot d x - dot d y0 = normSq d := by
      simp only [dot, normSq, d, Prod.fst_sub, Prod.snd_sub]; ring
    linarith
  have hdiv : (dot d y + normSq d) / L ≤ dot d x / L :=
    div_le_div_of_nonneg_right hrel (le_of_lt hL_pos)
  have hu_y : dot u.1 y = dot d y / L := by
    simp only [dot, u]; ring
  have hu_x : dot u.1 x = dot d x / L := by
    simp only [dot, u]; ring
  have hL_div : normSq d / L = L := by
    rw [← hL_sq, sq, mul_div_cancel_right₀ _ (ne_of_gt hL_pos)]
  rw [hu_y, hu_x]
  linarith [add_div (dot d y) (normSq d) L]

private noncomputable def suppFn (C : Set (ℝ × ℝ)) (u : S1) : ℝ :=
  sSup ((fun y => dot u.1 y) '' C)

private lemma dot_abs_le {R : ℝ} (hR : 0 ≤ R) (u : S1) {y : ℝ × ℝ} (hy : y ∈ closedDisc R) :
    |dot u.1 y| ≤ 2 * Real.sqrt R := by
  have ⟨hu1, hu2⟩ := unit_coord_abs_le_one u
  have ⟨hy1, hy2⟩ := coord_abs_le_of_mem_closedDisc hR hy
  have h1 : |u.1.1 * y.1| ≤ Real.sqrt R := by
    rw [abs_mul]
    calc |u.1.1| * |y.1| ≤ 1 * Real.sqrt R :=
          mul_le_mul hu1 hy1 (abs_nonneg _) zero_le_one
      _ = Real.sqrt R := one_mul _
  have h2 : |u.1.2 * y.2| ≤ Real.sqrt R := by
    rw [abs_mul]
    calc |u.1.2| * |y.2| ≤ 1 * Real.sqrt R :=
          mul_le_mul hu2 hy2 (abs_nonneg _) zero_le_one
      _ = Real.sqrt R := one_mul _
  calc |dot u.1 y| = |u.1.1 * y.1 + u.1.2 * y.2| := rfl
    _ ≤ |u.1.1 * y.1| + |u.1.2 * y.2| := abs_add_le _ _
    _ ≤ Real.sqrt R + Real.sqrt R := add_le_add h1 h2
    _ = 2 * Real.sqrt R := by ring

private lemma dot_sub_abs_le {R : ℝ} (hR : 0 ≤ R) (u v : S1) {y : ℝ × ℝ}
    (hy : y ∈ closedDisc R) :
    |dot u.1 y - dot v.1 y| ≤ 2 * Real.sqrt R * dist u v := by
  have ⟨hy1, hy2⟩ := coord_abs_le_of_mem_closedDisc hR hy
  have hd1 : |u.1.1 - v.1.1| ≤ dist u v := by
    calc |u.1.1 - v.1.1| = dist u.1.1 v.1.1 := (Real.dist_eq _ _).symm
      _ ≤ max (dist u.1.1 v.1.1) (dist u.1.2 v.1.2) := le_max_left _ _
      _ = dist u v := rfl
  have hd2 : |u.1.2 - v.1.2| ≤ dist u v := by
    calc |u.1.2 - v.1.2| = dist u.1.2 v.1.2 := (Real.dist_eq _ _).symm
      _ ≤ max (dist u.1.1 v.1.1) (dist u.1.2 v.1.2) := le_max_right _ _
      _ = dist u v := rfl
  have hrew : dot u.1 y - dot v.1 y = (u.1.1 - v.1.1) * y.1 + (u.1.2 - v.1.2) * y.2 := by
    unfold dot; ring
  rw [hrew]
  have h1 : |(u.1.1 - v.1.1) * y.1| ≤ Real.sqrt R * dist u v := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul hy1 hd1 (abs_nonneg _) (Real.sqrt_nonneg R)
  have h2 : |(u.1.2 - v.1.2) * y.2| ≤ Real.sqrt R * dist u v := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul hy2 hd2 (abs_nonneg _) (Real.sqrt_nonneg R)
  calc |(u.1.1 - v.1.1) * y.1 + (u.1.2 - v.1.2) * y.2|
      ≤ |(u.1.1 - v.1.1) * y.1| + |(u.1.2 - v.1.2) * y.2| := abs_add_le _ _
    _ ≤ Real.sqrt R * dist u v + Real.sqrt R * dist u v := add_le_add h1 h2
    _ = 2 * Real.sqrt R * dist u v := by ring

private lemma suppFn_bddAbove {R : ℝ} (hR : 0 ≤ R) {C : Set (ℝ × ℝ)}
    (hC_sub : C ⊆ closedDisc R) (u : S1) :
    BddAbove ((fun y => dot u.1 y) '' C) := by
  refine ⟨2 * Real.sqrt R, ?_⟩
  rintro _ ⟨y, hyC, rfl⟩
  exact (abs_le.mp (dot_abs_le hR u (hC_sub hyC))).2

private lemma dot_le_suppFn {R : ℝ} (hR : 0 ≤ R) {C : Set (ℝ × ℝ)}
    (hC_sub : C ⊆ closedDisc R) (u : S1) {y : ℝ × ℝ} (hy : y ∈ C) :
    dot u.1 y ≤ suppFn C u :=
  le_csSup (suppFn_bddAbove hR hC_sub u) ⟨y, hy, rfl⟩

private lemma suppFn_abs_le {R : ℝ} (hR : 0 ≤ R) {C : Set (ℝ × ℝ)}
    (hC_ne : C.Nonempty) (hC_sub : C ⊆ closedDisc R) (u : S1) :
    |suppFn C u| ≤ 2 * Real.sqrt R := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · obtain ⟨y, hyC⟩ := hC_ne
    have hlow := (abs_le.mp (dot_abs_le hR u (hC_sub hyC))).1
    exact le_trans hlow (dot_le_suppFn hR hC_sub u hyC)
  · refine csSup_le (hC_ne.image _) ?_
    rintro _ ⟨y, hyC, rfl⟩
    exact (abs_le.mp (dot_abs_le hR u (hC_sub hyC))).2

private lemma suppFn_lipschitz {R : ℝ} (hR : 0 ≤ R) {C : Set (ℝ × ℝ)}
    (hC_ne : C.Nonempty) (hC_sub : C ⊆ closedDisc R) (u v : S1) :
    |suppFn C u - suppFn C v| ≤ 2 * Real.sqrt R * dist u v := by
  have h1 : suppFn C u - suppFn C v ≤ 2 * Real.sqrt R * dist u v := by
    have hle : suppFn C u ≤ suppFn C v + 2 * Real.sqrt R * dist u v := by
      refine csSup_le (hC_ne.image _) ?_
      rintro _ ⟨y, hyC, rfl⟩
      have hd := (abs_le.mp (dot_sub_abs_le hR u v (hC_sub hyC))).2
      have hvy := dot_le_suppFn hR hC_sub v hyC
      linarith
    linarith
  have h2 : suppFn C v - suppFn C u ≤ 2 * Real.sqrt R * dist u v := by
    have hle : suppFn C v ≤ suppFn C u + 2 * Real.sqrt R * dist u v := by
      refine csSup_le (hC_ne.image _) ?_
      rintro _ ⟨y, hyC, rfl⟩
      have hd := (abs_le.mp (dot_sub_abs_le hR v u (hC_sub hyC))).2
      rw [dist_comm] at hd
      have huy := dot_le_suppFn hR hC_sub u hyC
      linarith
    linarith
  rw [abs_le]
  exact ⟨by linarith, h1⟩

private lemma exists_uniform_subseq_suppFn {R : ℝ} (hR : 0 < R)
    (C : ℕ → Set (ℝ × ℝ)) (hC_ne : ∀ n, (C n).Nonempty)
    (hC_sub : ∀ n, C n ⊆ closedDisc R) :
    ∃ (φ : ℕ → ℕ) (h : S1 → ℝ), StrictMono φ ∧
      ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, ∀ u : S1, |suppFn (C (φ k)) u - h u| ≤ ε := by
  have hR0 : 0 ≤ R := le_of_lt hR
  set M : ℝ := 2 * Real.sqrt R
  have hM_pos : 0 < M := by positivity
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense S1
  have : Countable D := hD_count.to_subtype
  have : CompactSpace (Icc (-M) M) := isCompact_iff_compactSpace.mp isCompact_Icc
  let seq : ℕ → (D → Icc (-M) M) := fun n d =>
    ⟨suppFn (C n) d.1, abs_le.mp (suppFn_abs_le hR0 (hC_ne n) (hC_sub n) d.1)⟩
  obtain ⟨g, -, φ, hφ_mono, hφ_tend⟩ := isCompact_univ.tendsto_subseq (fun n => mem_univ (seq n))
  have hpt_D : ∀ d : D, Tendsto (fun k => suppFn (C (φ k)) d.1) atTop (𝓝 (g d).1) := by
    intro d
    have h1 := (tendsto_pi_nhds.mp hφ_tend) d
    exact continuous_subtype_val.continuousAt.tendsto.comp h1
  have hucauchy : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, ∀ l ≥ K, ∀ u : S1,
      |suppFn (C (φ k)) u - suppFn (C (φ l)) u| < ε := by
    intro ε hε
    set δ : ℝ := ε / (4 * M)
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    have hcov : (univ : Set S1) ⊆ ⋃ d : D, Metric.ball d.1 δ := by
      intro u _
      obtain ⟨y, hyB, hyD⟩ := Metric.dense_iff.mp hD_dense u δ hδ_pos
      exact mem_iUnion.mpr ⟨⟨y, hyD⟩, by simpa [Metric.mem_ball, dist_comm] using hyB⟩
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun d : D => Metric.ball d.1 δ)
      (fun _ => Metric.isOpen_ball) hcov
    have hF_cauchy : ∀ d : D, ∃ Kd : ℕ, ∀ k ≥ Kd, ∀ l ≥ Kd,
        |suppFn (C (φ k)) d.1 - suppFn (C (φ l)) d.1| < ε / 2 := by
      intro d
      have hcau := (hpt_D d).cauchySeq
      obtain ⟨Kd, hKd⟩ := Metric.cauchySeq_iff.mp hcau (ε / 2) (by linarith)
      exact ⟨Kd, fun k hk l hl => by simpa [Real.dist_eq] using hKd k hk l hl⟩
    choose Kfn hKfn using hF_cauchy
    let K : ℕ := F.sup Kfn
    refine ⟨K, fun k hk l hl u => ?_⟩
    have huF : u ∈ ⋃ d ∈ F, Metric.ball d.1 δ := hF (mem_univ u)
    simp only [mem_iUnion] at huF
    obtain ⟨d, hdF, hud⟩ := huF
    have hk' : Kfn d ≤ k := le_trans (Finset.le_sup hdF) hk
    have hl' : Kfn d ≤ l := le_trans (Finset.le_sup hdF) hl
    have hmid : |suppFn (C (φ k)) d.1 - suppFn (C (φ l)) d.1| < ε / 2 := hKfn d k hk' l hl'
    have hdist : dist u d.1 < δ := Metric.mem_ball.mp hud
    have hlip_k : |suppFn (C (φ k)) u - suppFn (C (φ k)) d.1| ≤ M * dist u d.1 :=
      suppFn_lipschitz hR0 (hC_ne (φ k)) (hC_sub (φ k)) u d.1
    have hlip_l : |suppFn (C (φ l)) d.1 - suppFn (C (φ l)) u| ≤ M * dist u d.1 := by
      rw [abs_sub_comm]
      exact suppFn_lipschitz hR0 (hC_ne (φ l)) (hC_sub (φ l)) u d.1
    have hMδ : M * dist u d.1 < ε / 4 := by
      have h1 : M * dist u d.1 < M * δ := mul_lt_mul_of_pos_left hdist hM_pos
      have h2 : M * δ = ε / 4 := by
        unfold δ
        field_simp
      linarith
    have htri : |suppFn (C (φ k)) u - suppFn (C (φ l)) u| ≤
        |suppFn (C (φ k)) u - suppFn (C (φ k)) d.1| +
        |suppFn (C (φ k)) d.1 - suppFn (C (φ l)) d.1| +
        |suppFn (C (φ l)) d.1 - suppFn (C (φ l)) u| := by
      have hsub : suppFn (C (φ k)) u - suppFn (C (φ l)) u =
          (suppFn (C (φ k)) u - suppFn (C (φ k)) d.1) +
          (suppFn (C (φ k)) d.1 - suppFn (C (φ l)) d.1) +
          (suppFn (C (φ l)) d.1 - suppFn (C (φ l)) u) := by ring
      rw [hsub]
      calc |(suppFn (C (φ k)) u - suppFn (C (φ k)) d.1) +
            (suppFn (C (φ k)) d.1 - suppFn (C (φ l)) d.1) +
            (suppFn (C (φ l)) d.1 - suppFn (C (φ l)) u)|
          ≤ |(suppFn (C (φ k)) u - suppFn (C (φ k)) d.1) +
            (suppFn (C (φ k)) d.1 - suppFn (C (φ l)) d.1)| +
            |suppFn (C (φ l)) d.1 - suppFn (C (φ l)) u| := abs_add_le _ _
        _ ≤ |suppFn (C (φ k)) u - suppFn (C (φ k)) d.1| +
            |suppFn (C (φ k)) d.1 - suppFn (C (φ l)) d.1| +
            |suppFn (C (φ l)) d.1 - suppFn (C (φ l)) u| := by linarith [abs_add_le (suppFn (C (φ k)) u - suppFn (C (φ k)) d.1) (suppFn (C (φ k)) d.1 - suppFn (C (φ l)) d.1)]
    linarith
  have hconv : ∀ u : S1, ∃ L : ℝ, Tendsto (fun k => suppFn (C (φ k)) u) atTop (𝓝 L) := by
    intro u
    have hcau : CauchySeq (fun k => suppFn (C (φ k)) u) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨K, hK⟩ := hucauchy ε hε
      exact ⟨K, fun k hk l hl => by simpa [Real.dist_eq] using hK k hk l hl u⟩
    exact cauchySeq_tendsto_of_complete hcau
  choose h hh using hconv
  refine ⟨φ, h, hφ_mono, fun ε hε => ?_⟩
  obtain ⟨K, hK⟩ := hucauchy ε hε
  refine ⟨K, fun k hk u => ?_⟩
  have hlim : Tendsto (fun l => |suppFn (C (φ k)) u - suppFn (C (φ l)) u|) atTop
      (𝓝 |suppFn (C (φ k)) u - h u|) :=
    ((continuous_const.sub continuous_id).abs.continuousAt.tendsto).comp (hh u)
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop K] with l hl
  exact le_of_lt (hK k hk l hl u)

private lemma continuous_part :
    ∀ (R : ℝ) (f : ℝ × ℝ → ℝ), Integrable f → (∀ q, 0 ≤ f q ∧ f q ≤ 1) →
      (∀ q : ℝ × ℝ, R ≤ q.1 ^ 2 + q.2 ^ 2 → f q = 0) →
      ∃ c : ℝ × ℝ → ℝ, IsConvexBinary c ∧
        ∀ t : ℝ × ℝ → ℝ, IsConvexBinary t → objective R f c ≤ objective R f t := by
  intro R f hf_int hf01 _
  by_cases hR : R ≤ 0
  · refine ⟨fun _ => 0, ⟨fun _ => Or.inl rfl, by simp [convex_empty]⟩, fun t _ => ?_⟩
    have hD_empty : disc R = ∅ := by
      ext q
      simp only [disc, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      nlinarith [sq_nonneg q.1, sq_nonneg q.2]
    have hobj0 : ∀ g : ℝ × ℝ → ℝ, objective R f g = 0 := by
      intro g
      unfold objective
      change ∫ q in disc R, |f q - g q| = 0
      rw [hD_empty]
      simp
    rw [hobj0, hobj0]
  push Not at hR
  have hR0 : 0 ≤ R := le_of_lt hR
  let Sval : Set ℝ :=
    {v | ∃ C : Set (ℝ × ℝ), Convex ℝ C ∧ IsCompact C ∧ C ⊆ closedDisc R ∧
      v = objective R f (indOf C)}
  have hSval_ne : Sval.Nonempty :=
    ⟨objective R f (indOf ∅), ∅, convex_empty, isCompact_empty, empty_subset _, rfl⟩
  have hSval_bdd : BddBelow Sval := by
    refine ⟨0, ?_⟩
    rintro v ⟨C, -, -, -, rfl⟩
    exact objective_nonneg R f (indOf C)
  set m : ℝ := sInf Sval
  have hle_all : ∀ t : ℝ × ℝ → ℝ, IsConvexBinary t → m ≤ objective R f t := by
    intro t ht
    rw [← objective_eq_closure_inter R f t ht]
    refine csInf_le hSval_bdd ?_
    set A := Function.support t ∩ disc R
    have hA_conv : Convex ℝ A := ht.2.inter (convex_disc R)
    have hsub : closure A ⊆ closedDisc R :=
      closure_minimal (inter_subset_right.trans (disc_subset_closedDisc R)) (isClosed_closedDisc R)
    exact ⟨closure A, hA_conv.closure,
      (isCompact_closedDisc hR0).of_isClosed_subset isClosed_closure hsub, hsub, rfl⟩
  by_cases hemp : objective R f (indOf ∅) ≤ m
  · exact ⟨indOf ∅, isConvexBinary_indOf convex_empty, fun t ht => le_trans hemp (hle_all t ht)⟩
  push Not at hemp
  have hex_seq : ∀ n : ℕ, ∃ C : Set (ℝ × ℝ),
      Convex ℝ C ∧ IsCompact C ∧ C.Nonempty ∧ C ⊆ closedDisc R ∧
      objective R f (indOf C) < m + min ((objective R f (indOf ∅) - m) / 2) (1 / ((n : ℝ) + 1)) := by
    intro n
    set eps : ℝ := min ((objective R f (indOf ∅) - m) / 2) (1 / ((n : ℝ) + 1))
    have heps : 0 < eps := lt_min (by linarith) (by positivity)
    obtain ⟨v, hvS, hvlt⟩ := exists_lt_of_csInf_lt hSval_ne (by linarith : m < m + eps)
    obtain ⟨C, hCc, hCcomp, hCsub, rfl⟩ := hvS
    have hCne : C.Nonempty := by
      by_contra hnot
      rw [Set.not_nonempty_iff_eq_empty] at hnot
      subst hnot
      have : eps ≤ (objective R f (indOf ∅) - m) / 2 := min_le_left _ _
      linarith
    exact ⟨C, hCc, hCcomp, hCne, hCsub, hvlt⟩
  choose C hC_conv hC_comp hC_ne hC_sub hC_lt using hex_seq
  obtain ⟨φ, h, hφ_mono, hφ_unif⟩ := exists_uniform_subseq_suppFn hR C hC_ne hC_sub
  let Clim : Set (ℝ × ℝ) := ⋂ u : S1, {q : ℝ × ℝ | dot u.1 q ≤ h u}
  have hClim_conv : Convex ℝ Clim := by
    refine convex_iInter fun u => ?_
    intro x hx y hy a b ha hb hab
    show dot u.1 (a • x + b • y) ≤ h u
    have hx' : dot u.1 x ≤ h u := hx
    have hy' : dot u.1 y ≤ h u := hy
    have hlin : dot u.1 (a • x + b • y) = a * dot u.1 x + b * dot u.1 y := by
      simp only [dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [hlin]
    have h1 : a * dot u.1 x ≤ a * h u := mul_le_mul_of_nonneg_left hx' ha
    have h2 : b * dot u.1 y ≤ b * h u := mul_le_mul_of_nonneg_left hy' hb
    linarith [show a * h u + b * h u = h u by rw [← add_mul, hab, one_mul]]
  have hClim_closed : IsClosed Clim := by
    refine isClosed_iInter fun u => ?_
    have hcont : Continuous (fun q : ℝ × ℝ => dot u.1 q) :=
      (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)
    exact isClosed_Iic.preimage hcont
  have hpt_ae : ∀ᵐ q ∂(volume.restrict (disc R)),
      Tendsto (fun k => |f q - indOf (C (φ k)) q|) atTop (𝓝 |f q - indOf Clim q|) := by
    have hfront : volume (frontier Clim) = 0 := convex_volume_frontier_zero hClim_conv
    have hnotfront : ∀ᵐ q ∂volume, q ∉ frontier Clim := by
      rw [ae_iff]
      simpa using hfront
    filter_upwards [ae_restrict_of_ae hnotfront] with q hqf
    have hind_ev : ∀ᶠ k in atTop, indOf (C (φ k)) q = indOf Clim q := by
      by_cases hqC : q ∈ Clim
      · have hqint : q ∈ interior Clim := by
          by_contra hni
          exact hqf ⟨subset_closure hqC, hni⟩
        obtain ⟨δ, hδ_pos, hball0⟩ := Metric.isOpen_iff.mp isOpen_interior q hqint
        have hball : Metric.ball q δ ⊆ Clim := hball0.trans interior_subset
        have hmargin : ∀ u : S1, dot u.1 q + δ / 2 ≤ h u := by
          intro u
          let q' : ℝ × ℝ := (q.1 + (δ / 2) * u.1.1, q.2 + (δ / 2) * u.1.2)
          have hq'_ball : q' ∈ Metric.ball q δ := by
            rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
            have ⟨hu1, hu2⟩ := unit_coord_abs_le_one u
            constructor
            · rw [Real.dist_eq]
              have : q'.1 - q.1 = (δ / 2) * u.1.1 := by simp [q']
              rw [this, abs_mul, abs_of_pos (by linarith : 0 < δ / 2)]
              nlinarith
            · rw [Real.dist_eq]
              have : q'.2 - q.2 = (δ / 2) * u.1.2 := by simp [q']
              rw [this, abs_mul, abs_of_pos (by linarith : 0 < δ / 2)]
              nlinarith
          have hq'_mem : q' ∈ Clim := hball hq'_ball
          have hq'_le : dot u.1 q' ≤ h u := mem_iInter.mp hq'_mem u
          have heq : dot u.1 q' = dot u.1 q + (δ / 2) * normSq u.1 := by
            simp only [dot, normSq, q']; ring
          rw [heq, u.2, mul_one] at hq'_le
          exact hq'_le
        obtain ⟨K, hK⟩ := hφ_unif (δ / 4) (by linarith)
        filter_upwards [eventually_ge_atTop K] with k hk
        have hqCk : q ∈ C (φ k) := by
          by_contra hnot
          obtain ⟨u, η, hη_pos, hsep⟩ := exists_unit_sep (hC_conv (φ k)) (hC_comp (φ k))
            (hC_ne (φ k)) hnot
          have hsup_le : suppFn (C (φ k)) u ≤ dot u.1 q - η := by
            refine csSup_le ((hC_ne (φ k)).image _) ?_
            rintro _ ⟨y, hy, rfl⟩
            linarith [hsep y hy]
          have hunif := (abs_le.mp (hK k hk u)).1
          have hmar := hmargin u
          linarith
        simp [indOf, hqC, hqCk]
      · simp only [Clim, mem_iInter, mem_ofPred_eq, not_forall, not_le] at hqC
        obtain ⟨u, hu_lt⟩ := hqC
        have hqC' : q ∉ Clim := fun hm => not_lt_of_ge (mem_iInter.mp hm u) hu_lt
        obtain ⟨K, hK⟩ := hφ_unif ((dot u.1 q - h u) / 2) (by linarith)
        filter_upwards [eventually_ge_atTop K] with k hk
        have hqCk : q ∉ C (φ k) := by
          intro hmem
          have hle := dot_le_suppFn hR0 (hC_sub (φ k)) u hmem
          have hunif := (abs_le.mp (hK k hk u)).2
          linarith
        simp [indOf, hqC', hqCk]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hind_ev] with k hk
    rw [hk]
  have hmeas_seq : ∀ k, AEStronglyMeasurable (fun q => |f q - indOf (C (φ k)) q|)
      (volume.restrict (disc R)) := by
    intro k
    have hind_meas : Measurable (indOf (C (φ k))) := by
      have : indOf (C (φ k)) = (C (φ k)).indicator (fun _ => (1 : ℝ)) := by
        ext q; simp [indOf, Set.indicator]
      rw [this]
      exact measurable_const.indicator (hC_comp (φ k)).isClosed.measurableSet
    exact continuous_abs.comp_aestronglyMeasurable
      (hf_int.aestronglyMeasurable.restrict.sub hind_meas.aestronglyMeasurable)
  have hvol_lt : volume (disc R) < ⊤ :=
    lt_of_le_of_lt (measure_mono (disc_subset_closedDisc R)) (isCompact_closedDisc hR0).measure_lt_top
  have hbound_int : Integrable (fun _ : ℝ × ℝ => (2 : ℝ)) (volume.restrict (disc R)) :=
    integrableOn_const hvol_lt.ne
  have hbound : ∀ k, ∀ᵐ q ∂(volume.restrict (disc R)),
      ‖|f q - indOf (C (φ k)) q|‖ ≤ (2 : ℝ) := by
    intro k
    refine Eventually.of_forall fun q => ?_
    rw [Real.norm_eq_abs, abs_abs]
    have ⟨hf0, hf1⟩ := hf01 q
    have hind01 : 0 ≤ indOf (C (φ k)) q ∧ indOf (C (φ k)) q ≤ 1 := by
      unfold indOf
      split_ifs <;> norm_num
    rw [abs_le]
    constructor <;> linarith
  have hobj_tend : Tendsto (fun k => objective R f (indOf (C (φ k)))) atTop
      (𝓝 (objective R f (indOf Clim))) :=
    tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ)) hmeas_seq hbound_int hbound hpt_ae
  have hClim_le : objective R f (indOf Clim) ≤ m := by
    have hupper : Tendsto (fun k : ℕ => m + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 m) := by
      have hdiv : Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
      simpa using tendsto_const_nhds.add hdiv
    refine le_of_tendsto_of_tendsto' hobj_tend hupper fun k => ?_
    have h1 := hC_lt (φ k)
    have h2 : min ((objective R f (indOf ∅) - m) / 2) (1 / ((φ k : ℝ) + 1)) ≤
        1 / ((φ k : ℝ) + 1) := min_le_right _ _
    linarith
  exact ⟨indOf Clim, isConvexBinary_indOf hClim_conv, fun t ht => le_trans hClim_le (hle_all t ht)⟩

private lemma discrete_part :
    ∀ (N : ℕ) (p : Fin N → ℝ × ℝ) (v : Fin N → ℝ), Function.Injective p →
      (∀ i, 0 ≤ v i ∧ v i ≤ 1) →
      ∃ S : Finset (ℝ × ℝ), ∀ T : Finset (ℝ × ℝ),
        discreteCost p v (convexHull ℝ (S : Set (ℝ × ℝ))) ≤
          discreteCost p v (convexHull ℝ (T : Set (ℝ × ℝ))) := by
  intro N p v _ _
  let trace : Finset (ℝ × ℝ) → Finset (Fin N) :=
    fun T => Finset.univ.filter (fun i => p i ∈ convexHull ℝ (T : Set (ℝ × ℝ)))
  let traceCost : Finset (Fin N) → ℝ :=
    fun A => (∑ i ∈ A, (1 - v i)) + ∑ i ∈ Finset.univ \ A, v i
  have hcost_eq : ∀ T : Finset (ℝ × ℝ),
      discreteCost p v (convexHull ℝ (T : Set (ℝ × ℝ))) = traceCost (trace T) := by
    intro T
    unfold discreteCost
    have hcomp : Finset.univ.filter (fun i => p i ∉ convexHull ℝ (T : Set (ℝ × ℝ))) =
        Finset.univ \ trace T := by
      ext i
      simp [trace]
    rw [hcomp]
  let realizable : Finset (Finset (Fin N)) :=
    Finset.univ.filter (fun A => ∃ T : Finset (ℝ × ℝ), trace T = A)
  have hne : realizable.Nonempty :=
    ⟨trace ∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ∅, rfl⟩⟩
  obtain ⟨A0, hA0_mem, hA0_min⟩ := Finset.exists_min_image realizable traceCost hne
  obtain ⟨S, hS⟩ := (Finset.mem_filter.mp hA0_mem).2
  refine ⟨S, fun T => ?_⟩
  rw [hcost_eq S, hcost_eq T, hS]
  exact hA0_min (trace T) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, T, rfl⟩)

end Mo101589Proof

theorem OMA.solution : type_of% @OMA.S_mo_101589.main :=
  ⟨Mo101589Proof.continuous_part, Mo101589Proof.discrete_part⟩
