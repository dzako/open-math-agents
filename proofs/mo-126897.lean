import OMAStatements.S_mo_126897
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #188680 by xor2k.

open OMA.S_mo_126897
open Set Topology

namespace Mo126897Counterexample

abbrev Ambient := BoundedContinuousFunction ℕ ℝ

def axes : Set Ambient :=
  {x | ∀ i j : ℕ, i ≠ j → x i = 0 ∨ x j = 0}

abbrev X := ↥axes

lemma closed_axes : IsClosed axes := by
  have hc (i : ℕ) : Continuous (fun x : Ambient => x i) :=
    (BoundedContinuousFunction.lipschitz_eval_const i).continuous
  have hz (i : ℕ) : IsClosed {x : Ambient | x i = 0} :=
    isClosed_eq (hc i) continuous_const
  have he : axes = ⋂ i : ℕ, ⋂ j : ℕ, ⋂ (_ : i ≠ j),
      ({x : Ambient | x i = 0} ∪ {x : Ambient | x j = 0}) := by
    ext x
    simp only [axes, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_union]
  rw [he]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_iInter fun _ => (hz i).union (hz j)

instance : CompleteSpace X := closed_axes.isComplete.completeSpace_coe

noncomputable def axis (i : ℕ) (a : ℝ) : Ambient :=
  BoundedContinuousFunction.mkOfDiscrete (fun j => if j = i then a else 0) |a| (by
    intro j k
    by_cases hj : j = i <;> by_cases hk : k = i <;>
      simp [hj, hk, Real.dist_eq, abs_nonneg])

noncomputable def spoke (i : ℕ) (a : ℝ) : X := by
  refine ⟨axis i a, ?_⟩
  change ∀ j k : ℕ, j ≠ k →
    (if j = i then a else 0) = 0 ∨ (if k = i then a else 0) = 0
  intro j k hjk
  by_cases hj : j = i
  · exact Or.inr (if_neg (fun hk => hjk (hj.trans hk.symm)))
  · exact Or.inl (if_neg hj)

def coord (i : ℕ) (x : X) : ℝ := x.val i

@[simp] lemma coord_spoke (i j : ℕ) (a : ℝ) :
    coord j (spoke i a) = if j = i then a else 0 := rfl

noncomputable def root : X := spoke 0 0

@[simp] lemma coord_root (i : ℕ) : coord i root = 0 := by
  simp [root]

lemma point_ext {x y : X} (h : ∀ i, coord i x = coord i y) : x = y :=
  Subtype.ext (BoundedContinuousFunction.ext h)

@[simp] lemma spoke_zero (i : ℕ) : spoke i 0 = root := by
  apply point_ext
  intro j
  simp

lemma eq_spoke_of_coord_ne {x : X} {i : ℕ} (hi : coord i x ≠ 0) :
    spoke i (coord i x) = x := by
  apply point_ext
  intro j
  by_cases h : j = i
  · subst j
    simp
  · rw [coord_spoke, if_neg h]
    exact ((x.property i j (Ne.symm h)).resolve_left hi).symm

lemma exists_spoke (x : X) : ∃ i a, spoke i a = x := by
  classical
  by_cases h : ∃ i, coord i x ≠ 0
  · obtain ⟨i, hi⟩ := h
    exact ⟨i, coord i x, eq_spoke_of_coord_ne hi⟩
  · refine ⟨0, 0, point_ext ?_⟩
    intro j
    have hj : coord j x = 0 := by
      by_contra hn
      exact h ⟨j, hn⟩
    simp [hj]

lemma continuous_coord (i : ℕ) : Continuous (coord i) :=
  (BoundedContinuousFunction.lipschitz_eval_const (β := ℝ) i).continuous.comp
    continuous_subtype_val

lemma coord_dist_le (i : ℕ) (x y : X) :
    dist (coord i x) (coord i y) ≤ dist x y :=
  BoundedContinuousFunction.dist_coe_le_dist i

lemma spoke_dist (i : ℕ) (a b : ℝ) :
    dist (spoke i a) (spoke i b) = dist a b := by
  apply le_antisymm
  · change dist (axis i a) (axis i b) ≤ dist a b
    apply (BoundedContinuousFunction.dist_le (dist_nonneg : 0 ≤ dist a b)).2
    intro j
    change dist (coord j (spoke i a)) (coord j (spoke i b)) ≤ dist a b
    by_cases h : j = i <;> simp [h, dist_nonneg]
  · simpa using coord_dist_le i (spoke i a) (spoke i b)

lemma isometry_spoke (i : ℕ) : Isometry (spoke i) :=
  Isometry.of_dist_eq (spoke_dist i)

instance : ConnectedSpace X := by
  apply connectedSpace_iff_univ.mpr
  refine ⟨⟨root, Set.mem_univ _⟩, isPreconnected_of_forall root ?_⟩
  intro x _
  obtain ⟨i, a, rfl⟩ := exists_spoke x
  exact ⟨Set.range (spoke i), Set.subset_univ _, ⟨0, spoke_zero i⟩,
    ⟨a, rfl⟩, isPreconnected_range (isometry_spoke i).continuous⟩

lemma real_ball_preconnected (a r : ℝ) : IsPreconnected (Metric.ball a r) := by
  rw [Real.ball_eq_Ioo]
  exact isPreconnected_Ioo

lemma root_ball_preconnected (r : ℝ) (hr : 0 < r) :
    IsPreconnected (Metric.ball root r) := by
  apply isPreconnected_of_forall root
  intro x hx
  obtain ⟨i, a, rfl⟩ := exists_spoke x
  have ha : a ∈ Metric.ball (0 : ℝ) r := by
    change dist (spoke i a) root < r at hx
    rw [← spoke_zero i, spoke_dist] at hx
    exact hx
  refine ⟨spoke i '' Metric.ball (0 : ℝ) r, ?_,
    ⟨0, Metric.mem_ball_self hr, spoke_zero i⟩, ⟨a, ha, rfl⟩,
    (real_ball_preconnected 0 r).image _ (isometry_spoke i).continuous.continuousOn⟩
  rintro _ ⟨b, hb, rfl⟩
  rw [Metric.mem_ball, ← spoke_zero i, spoke_dist]
  exact hb

lemma ball_spoke_eq {i : ℕ} {a r : ℝ} (hr : r ≤ dist (0 : ℝ) a) :
    Metric.ball (spoke i a) r = spoke i '' Metric.ball a r := by
  ext x
  constructor
  · intro hx
    have hne : coord i x ≠ 0 := by
      intro hz
      have hb := coord_dist_le i x (spoke i a)
      rw [hz, coord_spoke, if_pos rfl] at hb
      exact (not_lt_of_ge (hr.trans hb)) (Metric.mem_ball.mp hx)
    have he := eq_spoke_of_coord_ne hne
    refine ⟨coord i x, ?_, he⟩
    rw [Metric.mem_ball, ← spoke_dist i, he]
    exact hx
  · rintro ⟨b, hb, rfl⟩
    rw [Metric.mem_ball, spoke_dist]
    exact hb

instance : LocallyConnectedSpace X := by
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro x U hU
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨i, a, rfl⟩ := exists_spoke x
  by_cases ha : a = 0
  · subst a
    rw [spoke_zero] at hsub ⊢
    exact ⟨Metric.ball root ε, Metric.ball_mem_nhds root hε,
      root_ball_preconnected ε hε, hsub⟩
  · let r := min ε (dist (0 : ℝ) a)
    have hr : 0 < r := lt_min_iff.mpr ⟨hε, dist_pos.mpr (Ne.symm ha)⟩
    have hrd : r ≤ dist (0 : ℝ) a := min_le_right _ _
    have hre : r ≤ ε := min_le_left _ _
    refine ⟨Metric.ball (spoke i a) r, Metric.ball_mem_nhds _ hr, ?_,
      (Metric.ball_subset_ball hre).trans hsub⟩
    rw [ball_spoke_eq hrd]
    exact (real_ball_preconnected a r).image _ (isometry_spoke i).continuous.continuousOn

lemma support_open (i : ℕ) : IsOpen {x : X | coord i x ≠ 0} := by
  have h : IsClosed {x : X | coord i x = 0} :=
    isClosed_eq (continuous_coord i) continuous_const
  exact h.isOpen_compl

lemma connected_support {s : Set X} (hs : IsConnected s) (h0 : root ∉ s) :
    ∃ i : ℕ, ∀ x ∈ s, coord i x ≠ 0 := by
  obtain ⟨x, hx⟩ := hs.nonempty
  obtain ⟨i, a, rfl⟩ := exists_spoke x
  have ha : a ≠ 0 := by
    intro ha
    apply h0
    simpa [ha] using hx
  let U : Set X := {y | coord i y ≠ 0}
  let V : Set X := ⋃ j : ℕ, ⋃ (_ : j ≠ i), {y : X | coord j y ≠ 0}
  have hV : IsOpen V :=
    isOpen_iUnion fun j => isOpen_iUnion fun _ => support_open j
  have hcover : s ⊆ U ∪ V := by
    intro y hy
    obtain ⟨j, b, rfl⟩ := exists_spoke y
    have hb : b ≠ 0 := by
      intro hb
      apply h0
      simpa [hb] using hy
    by_cases hji : j = i
    · subst j
      exact Or.inl (show spoke i b ∈ U by simpa [U] using hb)
    · right
      simp only [V, Set.mem_iUnion, Set.mem_setOf_eq]
      exact ⟨j, hji, by simpa using hb⟩
  have huv : Disjoint U V := by
    rw [Set.disjoint_left]
    intro y hyu hyv
    simp only [V, Set.mem_iUnion, Set.mem_setOf_eq] at hyv
    obtain ⟨j, hji, hj⟩ := hyv
    exact (y.property i j (Ne.symm hji)).elim hyu hj
  have hxU : (s ∩ U).Nonempty :=
    ⟨spoke i a, hx, show spoke i a ∈ U by simpa [U] using ha⟩
  have hsub : s ⊆ U :=
    hs.isPreconnected.subset_left_of_subset_union (support_open i) hV huv hcover hxU
  exact ⟨i, fun y hy => hsub hy⟩

noncomputable def rescale (c : ℕ → ℝ) (x : X) : X :=
  let h := exists_spoke x
  spoke h.choose (c h.choose * h.choose_spec.choose)

lemma rescale_spoke (c : ℕ → ℝ) (i : ℕ) (a : ℝ) :
    rescale c (spoke i a) = spoke i (c i * a) := by
  let h := exists_spoke (spoke i a)
  let j := h.choose
  let b := h.choose_spec.choose
  have hb : spoke j b = spoke i a := h.choose_spec.choose_spec
  change spoke j (c j * b) = spoke i (c i * a)
  by_cases hij : j = i
  · have he : b = a := by
      simpa [hij] using congrArg (coord i) hb
    rw [hij, he]
  · have ha : a = 0 := by
      simpa [Ne.symm hij] using congrArg (coord i) hb.symm
    have hz : b = 0 := by
      simpa [hij] using congrArg (coord j) hb
    simp [ha, hz]

lemma rescale_root (c : ℕ → ℝ) : rescale c root = root := by
  unfold root
  rw [rescale_spoke, mul_zero]

lemma rescale_connected (c : ℕ → ℝ) {s : Set X} (hs : IsConnected s) :
    IsConnected (rescale c '' s) := by
  have hc (i : ℕ) : Continuous (fun x : X => rescale c (spoke i (coord i x))) := by
    have hm : Continuous (fun t : ℝ => c i * t) :=
      continuous_const.mul continuous_id
    simpa only [Function.comp_def, rescale_spoke] using
      ((isometry_spoke i).continuous.comp hm).comp (continuous_coord i)
  refine ⟨hs.nonempty.image _, ?_⟩
  by_cases h0 : root ∈ s
  · apply isPreconnected_of_forall (rescale c root)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, a, rfl⟩ := exists_spoke x
    refine ⟨(fun y : X => rescale c (spoke i (coord i y))) '' s, ?_, ?_, ?_,
      hs.isPreconnected.image _ (hc i).continuousOn⟩
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨spoke i (coord i y), ?_, rfl⟩
      by_cases hz : coord i y = 0
      · simpa [hz] using h0
      · rw [eq_spoke_of_coord_ne hz]
        exact hy
    · exact ⟨root, h0, by simp⟩
    · exact ⟨spoke i a, hx, by simp⟩
  · obtain ⟨i, hi⟩ := connected_support hs h0
    have he : rescale c '' s = (fun y : X => rescale c (spoke i (coord i y))) '' s := by
      apply Set.image_congr
      intro y hy
      rw [eq_spoke_of_coord_ne (hi y hy)]
    rw [he]
    exact hs.isPreconnected.image _ (hc i).continuousOn

noncomputable def weight (i : ℕ) : ℝ := (i : ℝ) + 1

lemma weight_pos (i : ℕ) : 0 < weight i := by
  unfold weight
  positivity

noncomputable def scale : X ≃ X where
  toFun := rescale weight
  invFun := rescale (fun i => (weight i)⁻¹)
  left_inv := by
    intro x
    obtain ⟨i, a, rfl⟩ := exists_spoke x
    simp only [rescale_spoke, ← mul_assoc, inv_mul_cancel₀ (weight_pos i).ne', one_mul]
  right_inv := by
    intro x
    obtain ⟨i, a, rfl⟩ := exists_spoke x
    simp only [rescale_spoke, ← mul_assoc, mul_inv_cancel₀ (weight_pos i).ne', one_mul]

lemma scale_connected_iff (s : Set X) :
    IsConnected s ↔ IsConnected (scale '' s) := by
  constructor
  · intro hs
    exact rescale_connected weight hs
  · intro hs
    have h : IsConnected (scale.symm '' (scale '' s)) :=
      rescale_connected (fun i => (weight i)⁻¹) hs
    simpa only [Set.image_image, Equiv.symm_apply_apply, Set.image_id'] using h

lemma scale_not_continuous : ¬ Continuous (fun x : X => scale x) := by
  intro hc
  obtain ⟨δ, hδ, hd⟩ := Metric.continuous_iff.mp hc root 1 zero_lt_one
  obtain ⟨i, hi⟩ := exists_nat_gt ((1 : ℝ) / δ)
  let a : ℝ := 1 / weight i
  have ha : 0 ≤ a := div_nonneg zero_le_one (weight_pos i).le
  have hsmall : a < δ := by
    apply (div_lt_iff₀ (weight_pos i)).2
    have hle : (i : ℝ) ≤ weight i := by
      unfold weight
      linarith
    calc
      (1 : ℝ) < (i : ℝ) * δ := (div_lt_iff₀ hδ).1 hi
      _ ≤ weight i * δ := mul_le_mul_of_nonneg_right hle hδ.le
      _ = δ * weight i := mul_comm _ _
  have hnear : dist (spoke i a) root < δ := by
    rw [← spoke_zero i, spoke_dist, Real.dist_0_eq_abs, abs_of_nonneg ha]
    exact hsmall
  have hfar := hd (spoke i a) hnear
  change dist (rescale weight (spoke i a)) (rescale weight root) < 1 at hfar
  have hmul : weight i * a = 1 := by
    change weight i * (1 / weight i) = 1
    rw [one_div, mul_inv_cancel₀ (weight_pos i).ne']
  simp only [rescale_spoke, rescale_root, hmul] at hfar
  rw [← spoke_zero i, spoke_dist] at hfar
  norm_num [Real.dist_eq] at hfar

lemma pullback_properties {α β : Type} [m : MetricSpace β] [CompleteSpace β]
    [ConnectedSpace β] [LocallyConnectedSpace β] (e : α ≃ β) :
    letI : MetricSpace α := MetricSpace.induced e e.injective m
    CompleteSpace α ∧ ConnectedSpace α ∧ LocallyConnectedSpace α ∧
      (∀ s : Set α, IsConnected s ↔ IsConnected (e '' s)) ∧
      Continuous (fun x => e x) := by
  letI : MetricSpace α := MetricSpace.induced e e.injective m
  let E : α ≃ᵢ β :=
    { toEquiv := e
      isometry_toFun := Isometry.of_dist_eq fun _ _ => rfl }
  let H : α ≃ₜ β := E.toHomeomorph
  refine ⟨E.completeSpace, H.connectedSpace_iff.mpr inferInstance,
    H.symm.isQuotientMap.isCoinducing.locallyConnectedSpace, ?_, E.continuous⟩
  intro s
  constructor
  · intro hs
    exact hs.image e E.continuous.continuousOn
  · intro hs
    have h : IsConnected (e.symm '' (e '' s)) :=
      hs.image e.symm E.symm.continuous.continuousOn
    simpa only [Set.image_image, Equiv.symm_apply_apply, Set.image_id'] using h

end Mo126897Counterexample

open Mo126897Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_126897.main) := by
  intro h
  have hcomplete : CompleteSpace X := inferInstance
  have hconnected : ConnectedSpace X := inferInstance
  have hlocallyConnected : LocallyConnectedSpace X := inferInstance
  let d : MetricSpace X := inferInstance
  let d' : MetricSpace X := MetricSpace.induced scale scale.injective d
  have hp := @pullback_properties X X d hcomplete hconnected hlocallyConnected scale
  have he := h X d d' hcomplete hconnected hlocallyConnected
    hp.1 hp.2.1 hp.2.2.1
    (fun s => (scale_connected_iff s).trans (hp.2.2.2.1 s).symm)
  have hc := hp.2.2.2.2
  change @Continuous X X d'.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace (fun x => scale x) at hc
  rw [← he] at hc
  exact scale_not_continuous hc
