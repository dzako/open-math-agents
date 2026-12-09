import OMAStatements.S_mo_310647
import Mathlib

open scoped ContinuousMap BigOperators
open Set Filter Topology

namespace BlockExample

abbrev Point := Option (Σ n : ℕ, Fin (n + 1))

noncomputable def avg (n : ℕ) (f : Fin (n + 1) → ℝ) : ℝ :=
  (∑ i, f i) / ((n : ℝ) + 1)

lemma avg_mono (n : ℕ) {f g : Fin (n + 1) → ℝ} (h : ∀ i, f i ≤ g i) :
    avg n f ≤ avg n g := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum fun i _ => h i

@[simp] lemma avg_const (n : ℕ) (a : ℝ) : avg n (fun _ => a) = a := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  simp [avg, Finset.sum_const, nsmul_eq_mul, Nat.cast_add, hn]

lemma avg_add (n : ℕ) (f g : Fin (n + 1) → ℝ) :
    avg n (fun i => f i + g i) = avg n f + avg n g := by
  simp [avg, Finset.sum_add_distrib, add_div]

lemma avg_mul (n : ℕ) (c : ℝ) (f : Fin (n + 1) → ℝ) :
    avg n (fun i => c * f i) = c * avg n f := by
  rw [avg, avg, ← Finset.mul_sum, mul_div_assoc]

lemma avg_nonneg (n : ℕ) {f : Fin (n + 1) → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ avg n f := by
  simpa only [avg_const] using avg_mono n h

lemma term_le_avg (n : ℕ) {f : Fin (n + 1) → ℝ} (h : ∀ i, 0 ≤ f i) (i : Fin (n + 1)) :
    f i ≤ ((n : ℝ) + 1) * avg n f := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [avg, mul_comm, div_mul_cancel₀ _ hn]
  exact Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ i)

def Vanish (f : ℕ → ℝ) : Prop := ∀ ε > 0, ∀ᶠ n in atTop, f n < ε

lemma Vanish.mono {f g : ℕ → ℝ} (h : Vanish g) (hle : ∀ᶠ n in atTop, f n ≤ g n) :
    Vanish f := by
  intro ε hε
  filter_upwards [h ε hε, hle] with n hn hm using hm.trans_lt hn

lemma Vanish.add {f g : ℕ → ℝ} (h : Vanish f) (hg : Vanish g) :
    Vanish (fun n => f n + g n) := by
  intro ε hε
  filter_upwards [h (ε / 2) (by positivity), hg (ε / 2) (by positivity)] with n hn hm
  linarith

noncomputable def bad (s : Set Point) (n : ℕ) : ℝ :=
  avg n (fun i => by classical exact if some ⟨n, i⟩ ∈ s then 0 else 1)

lemma bad_mono {s t : Set Point} (h : s ⊆ t) (n : ℕ) : bad t n ≤ bad s n := by
  classical
  apply avg_mono
  intro i
  by_cases hi : some ⟨n, i⟩ ∈ s
  · simp [hi, h hi]
  · simp only [hi, if_false]
    split <;> norm_num

lemma bad_inter_le (s t : Set Point) (n : ℕ) : bad (s ∩ t) n ≤ bad s n + bad t n := by
  classical
  unfold bad
  rw [← avg_add]
  apply avg_mono
  intro i
  by_cases hs : some ⟨n, i⟩ ∈ s <;> by_cases ht : some ⟨n, i⟩ ∈ t <;>
    norm_num [hs, ht]

instance pointTopology : TopologicalSpace Point where
  IsOpen s := none ∈ s → Vanish (bad s)
  isOpen_univ := by
    intro _ ε hε
    simp [bad, hε]
  isOpen_inter s t hs ht h :=
    ((hs h.1).add (ht h.2)).mono (Eventually.of_forall (bad_inter_le s t))
  isOpen_sUnion S hS h := by
    obtain ⟨s, hs, hp⟩ := mem_sUnion.mp h
    exact (hS s hs hp).mono (Eventually.of_forall (bad_mono (subset_sUnion_of_mem hs)))

lemma open_point {s : Set Point} : IsOpen s ↔ (none ∈ s → Vanish (bad s)) := Iff.rfl

lemma open_isolated (a : Σ n : ℕ, Fin (n + 1)) : IsOpen ({some a} : Set Point) := by
  rw [open_point]
  simp

lemma bad_zero_after {s : Set Point} {N : ℕ}
    (h : ∀ n ≥ N, ∀ i : Fin (n + 1), some ⟨n, i⟩ ∈ s) : Vanish (bad s) := by
  intro ε hε
  exact eventually_atTop.2 ⟨N, fun n hn => by simp [bad, h n hn, hε]⟩

lemma closed_isolated (a : Σ n : ℕ, Fin (n + 1)) : IsClosed ({some a} : Set Point) := by
  rw [← isOpen_compl_iff, open_point]
  intro _
  apply bad_zero_after (N := a.1 + 1)
  intro n hn i
  simp only [mem_compl_iff, mem_singleton_iff, Option.some.injEq]
  intro h
  have he : n = a.1 := congrArg Sigma.fst h
  omega

lemma has_clopen (x : Point) {s : Set Point} (hs : IsOpen s) (hx : x ∈ s) :
    ∃ t : Set Point, IsOpen t ∧ IsClosed t ∧ x ∈ t ∧ t ⊆ s := by
  cases x with
  | none =>
    exact ⟨s, hs, isOpen_compl_iff.mp (open_point.mpr (by intro hn; exact (hn hx).elim)), hx, Subset.rfl⟩
  | some a =>
    exact ⟨{some a}, open_isolated a, closed_isolated a, rfl, singleton_subset_iff.mpr hx⟩

instance : T2Space Point := by
  constructor
  intro x y hxy
  have aux : ∀ a : Σ n : ℕ, Fin (n + 1), ∀ z : Point, some a ≠ z →
      ∃ s t : Set Point, IsOpen s ∧ IsOpen t ∧ some a ∈ s ∧ z ∈ t ∧ Disjoint s t :=
    fun a z h => ⟨_, _, open_isolated a, (closed_isolated a).isOpen_compl,
      rfl, by simpa [eq_comm] using h, disjoint_compl_right⟩
  cases x with
  | some a => exact aux a y hxy
  | none =>
    cases y with
    | none => exact (hxy rfl).elim
    | some a =>
      obtain ⟨s, t, hs, ht, h1, h2, hd⟩ := aux a none hxy.symm
      exact ⟨t, s, ht, hs, h2, h1, hd.symm⟩

instance : CompletelyRegularSpace Point := by
  constructor
  intro x K hK hx
  obtain ⟨s, hs, hsc, hxs, hsub⟩ := has_clopen x hK.isOpen_compl hx
  classical
  let f : Point → Set.Icc (0 : ℝ) 1 := fun y => if y ∈ s then 0 else 1
  refine ⟨f, ?_, by simp [f, hxs], ?_⟩
  · apply continuous_const.piecewise _ continuous_const
    have hc : IsClopen s := ⟨hsc, hs⟩
    rw [hc.frontier_eq]
    simp
  · intro y hy
    have hys : y ∉ s := fun h => hsub h hy
    simp [f, hys]

instance : T35Space Point := ⟨⟩

lemma bad_sparse {A : Set Point}
    (h : ∀ (n : ℕ) (i j : Fin (n + 1)), some ⟨n, i⟩ ∈ A → some ⟨n, j⟩ ∈ A → i = j) :
    Vanish (bad Aᶜ) := by
  classical
  have hb (n : ℕ) : bad Aᶜ n ≤ ((n : ℝ) + 1)⁻¹ := by
    unfold bad avg
    rw [inv_eq_one_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    by_cases H : ∃ i : Fin (n + 1), some ⟨n, i⟩ ∈ A
    · obtain ⟨i, hi⟩ := H
      calc
        _ ≤ ∑ j : Fin (n + 1), if i = j then (1 : ℝ) else 0 := by
          apply Finset.sum_le_sum
          intro j _
          by_cases hj : some ⟨n, j⟩ ∈ A
          · simp [hj, h n i j hi hj]
          · simp only [mem_compl_iff, hj, not_false_eq_true, if_true]
            split <;> norm_num
        _ = 1 := by rw [Finset.sum_ite_eq]; simp
    · have h' (i : Fin (n + 1)) : some ⟨n, i⟩ ∉ A := fun hi => H ⟨i, hi⟩
      simp [h']
  apply Vanish.mono _ (Eventually.of_forall hb)
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  rw [inv_lt_comm₀ (by positivity) hε]
  linarith

lemma compact_finite (K : Set Point) (hK : IsCompact K) : K.Finite := by
  classical
  let J : Set ℕ := {n | ∃ i : Fin (n + 1), some ⟨n, i⟩ ∈ K}
  let choice (n : J) : Fin (n.val + 1) := Classical.choose n.property
  let rep (n : J) : Point := some ⟨n.val, choice n⟩
  let A := range rep
  have hAK : A ⊆ K := by
    rintro _ ⟨n, rfl⟩
    exact Classical.choose_spec n.property
  have hA : IsClosed A := by
    rw [← isOpen_compl_iff, open_point]
    intro _
    apply bad_sparse
    rintro n i j ⟨a, ha⟩ ⟨b, hb⟩
    have han : a.val = n := congrArg Sigma.fst (Option.some.inj ha)
    have hbn : b.val = n := congrArg Sigma.fst (Option.some.inj hb)
    have hab : a = b := Subtype.ext (han.trans hbn.symm)
    subst b
    exact (Sigma.mk.inj_iff.mp (Option.some.inj (ha.symm.trans hb))).2.eq
  have hAc : IsCompact A := hK.of_isClosed_subset hA hAK
  let : DiscreteTopology A := discreteTopology_iff_isOpen_singleton.mpr (by
    rintro ⟨_, n, rfl⟩
    have hpre : ({⟨rep n, mem_range_self n⟩} : Set A) = Subtype.val ⁻¹' {rep n} := by
      ext a
      simp [Subtype.ext_iff]
    rw [hpre]
    exact (open_isolated _).preimage continuous_subtype_val)
  have hAf : A.Finite := by
    let : CompactSpace A := isCompact_iff_compactSpace.mp hAc
    have hU : (univ : Set A).Finite := isCompact_iff_finite.mp isCompact_univ
    exact finite_coe_iff.mp (Finite.of_finite_univ hU)
  let : Finite A := hAf.to_subtype
  have hJ : J.Finite := finite_coe_iff.mp (Finite.of_injective
    (fun n : J => (⟨rep n, mem_range_self n⟩ : A)) (by
      intro a b hab
      apply Subtype.ext
      exact congrArg Sigma.fst (Option.some.inj (congrArg Subtype.val hab))))
  apply (finite_singleton (none : Point)).union
    (hJ.biUnion (t := fun n => range (fun i : Fin (n + 1) => (some ⟨n, i⟩ : Point)))
      (fun n _ => finite_range _)) |>.subset
  intro x hx
  cases x with
  | none => exact Or.inl rfl
  | some a =>
    rcases a with ⟨n, i⟩
    exact Or.inr (mem_iUnion₂.mpr ⟨n, ⟨i, hx⟩, i, rfl⟩)

noncomputable def trim (x : ℝ) : ℝ := min 1 |x|

@[simp] lemma trim_zero : trim 0 = 0 := by simp [trim]

lemma trim_nonneg (x : ℝ) : 0 ≤ trim x := le_min (by norm_num) (abs_nonneg _)

lemma trim_le_one (x : ℝ) : trim x ≤ 1 := min_le_left _ _

lemma trim_le_abs (x : ℝ) : trim x ≤ |x| := min_le_right _ _

@[simp] lemma trim_neg (x : ℝ) : trim (-x) = trim x := by simp [trim]

lemma trim_add_le (x y : ℝ) : trim (x + y) ≤ trim x + trim y := by
  by_cases hx : 1 ≤ |x|
  · rw [show trim x = 1 from min_eq_left hx]
    linarith [trim_le_one (x + y), trim_nonneg y]
  by_cases hy : 1 ≤ |y|
  · rw [show trim y = 1 from min_eq_left hy]
    linarith [trim_le_one (x + y), trim_nonneg x]
  rw [show trim x = |x| from min_eq_right (le_of_not_ge hx),
    show trim y = |y| from min_eq_right (le_of_not_ge hy)]
  exact (trim_le_abs _).trans (abs_add_le ..)

lemma continuous_trim : Continuous trim := continuous_const.min continuous_abs

noncomputable def centered (f : Point → ℝ) (x : Point) : ℝ := f x - f none

noncomputable def block (f g : Point → ℝ) (n : ℕ) : ℝ :=
  avg n (fun i => trim (centered f (some ⟨n, i⟩) - centered g (some ⟨n, i⟩)))

lemma block_nonneg (f g : Point → ℝ) (n : ℕ) : 0 ≤ block f g n :=
  avg_nonneg n fun _ => trim_nonneg _

lemma block_le_one (f g : Point → ℝ) (n : ℕ) : block f g n ≤ 1 := by
  simpa only [block, avg_const] using avg_mono n (fun i => trim_le_one
    (centered f (some ⟨n, i⟩) - centered g (some ⟨n, i⟩)))

@[simp] lemma block_self (f : Point → ℝ) (n : ℕ) : block f f n = 0 := by simp [block]

lemma block_comm (f g : Point → ℝ) (n : ℕ) : block f g n = block g f n := by
  unfold block
  congr 1
  funext i
  rw [← trim_neg (centered g _ - centered f _), neg_sub]

lemma block_triangle (f g h : Point → ℝ) (n : ℕ) :
    block f h n ≤ block f g n + block g h n := by
  unfold block
  rw [← avg_add]
  apply avg_mono
  intro i
  convert trim_add_le (centered f (some ⟨n, i⟩) - centered g (some ⟨n, i⟩))
    (centered g (some ⟨n, i⟩) - centered h (some ⟨n, i⟩)) using 2
  ring

lemma continuous_point_iff (f : Point → ℝ) :
    Continuous f ↔ Vanish (block f 0) := by
  classical
  constructor
  · intro hf ε hε
    let s := f ⁻¹' Metric.ball (f none) (ε / 2)
    have hs : Vanish (bad s) := open_point.mp ((Metric.isOpen_ball).preimage hf) (by
      change dist (f none) (f none) < ε / 2
      simpa using half_pos hε)
    filter_upwards [hs (ε / 2) (half_pos hε)] with n hn
    have H : block f 0 n ≤ ε / 2 + bad s n := by
      unfold block bad
      rw [← avg_const n (ε / 2), ← avg_add]
      apply avg_mono
      intro i
      simp only [centered, Pi.zero_apply, sub_self, sub_zero]
      by_cases hi : some ⟨n, i⟩ ∈ s
      · have hi' : |f (some ⟨n, i⟩) - f none| < ε / 2 := hi
        simp only [hi, if_true, add_zero]
        exact (trim_le_abs _).trans hi'.le
      · simp only [hi, if_false]
        linarith [trim_le_one (f (some ⟨n, i⟩) - f none)]
    linarith
  · intro hf
    rw [continuous_iff_continuousAt]
    intro x
    cases x with
    | some a =>
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [(open_isolated a).mem_nhds (show some a ∈ ({some a} : Set Point) from rfl)] with y hy
      exact congrArg f hy
    | none =>
      change Tendsto f (𝓝 (none : Point)) (𝓝 (f none))
      rw [Metric.tendsto_nhds]
      intro ε hε
      let s := f ⁻¹' Metric.ball (f none) ε
      have hn : none ∈ s := by simpa [s] using hε
      have hs : IsOpen s := open_point.mpr (fun _ => by
        intro δ hδ
        have hp : 0 < min 1 ε := lt_min (by norm_num) hε
        filter_upwards [hf (min 1 ε * δ) (mul_pos hp hδ)] with n hn'
        have H : min 1 ε * bad s n ≤ block f 0 n := by
          unfold block bad
          rw [← avg_mul]
          apply avg_mono
          intro i
          simp only [centered, Pi.zero_apply, sub_self, sub_zero]
          by_cases hi : some ⟨n, i⟩ ∈ s
          · simpa [hi] using trim_nonneg (f (some ⟨n, i⟩) - f none)
          · have hi' : ε ≤ |f (some ⟨n, i⟩) - f none| := le_of_not_gt hi
            simpa [hi, trim] using min_le_min_left (1 : ℝ) hi'
        exact lt_of_mul_lt_mul_left (H.trans_lt hn') hp.le)
      exact hs.mem_nhds hn

noncomputable def gap (f g : Point → ℝ) : ℝ :=
  dist (f none) (g none) + ⨆ n, block f g n

lemma block_bdd (f g : Point → ℝ) : BddAbove (range (block f g)) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact block_le_one f g n⟩

lemma block_le_sup (f g : Point → ℝ) (n : ℕ) : block f g n ≤ ⨆ j, block f g j :=
  le_ciSup (block_bdd f g) n

lemma sup_nonneg (f g : Point → ℝ) : 0 ≤ ⨆ n, block f g n :=
  (block_nonneg f g 0).trans (block_le_sup f g 0)

lemma block_le_gap (f g : Point → ℝ) (n : ℕ) : block f g n ≤ gap f g :=
  (block_le_sup f g n).trans (le_add_of_nonneg_left dist_nonneg)

lemma base_le_gap (f g : Point → ℝ) : dist (f none) (g none) ≤ gap f g :=
  le_add_of_nonneg_right (sup_nonneg f g)

lemma trim_le_gap (f g : Point → ℝ) (n : ℕ) (i : Fin (n + 1)) :
    trim (centered f (some ⟨n, i⟩) - centered g (some ⟨n, i⟩)) ≤
      ((n : ℝ) + 1) * gap f g :=
  (term_le_avg n (f := fun j => trim (centered f (some ⟨n, j⟩) - centered g (some ⟨n, j⟩)))
    (fun _ => trim_nonneg _) i).trans
    (mul_le_mul_of_nonneg_left (block_le_gap f g n) (by positivity))

lemma gap_self (f : Point → ℝ) : gap f f = 0 := by simp [gap]

lemma gap_comm (f g : Point → ℝ) : gap f g = gap g f := by
  simp only [gap, block_comm f g, dist_comm (f none) (g none)]

lemma gap_triangle (f g h : Point → ℝ) : gap f h ≤ gap f g + gap g h := by
  have H : (⨆ n, block f h n) ≤ (⨆ n, block f g n) + ⨆ n, block g h n :=
    ciSup_le fun n => (block_triangle f g h n).trans
      (add_le_add (block_le_sup f g n) (block_le_sup g h n))
  unfold gap
  linarith [dist_triangle (f none) (g none) (h none)]

lemma eq_of_gap_zero {f g : Point → ℝ} (h : gap f g = 0) : f = g := by
  have hb : f none = g none := dist_le_zero.mp (h ▸ base_le_gap f g)
  funext x
  cases x with
  | none => exact hb
  | some a =>
    rcases a with ⟨n, i⟩
    have hh := trim_le_gap f g n i
    rw [h, mul_zero] at hh
    unfold trim at hh
    rcases min_le_iff.mp hh with hh | hh
    · norm_num at hh
    · rw [abs_le] at hh
      unfold centered at hh
      linarith

noncomputable abbrev fineMetric : MetricSpace C(Point, ℝ) where
  dist f g := gap f g
  dist_self f := gap_self f
  dist_comm f g := gap_comm f g
  dist_triangle f g h := gap_triangle f g h
  eq_of_dist_eq_zero h := ContinuousMap.ext fun x => congrFun (eq_of_gap_zero h) x

noncomputable abbrev fineUniform : UniformSpace C(Point, ℝ) :=
  fineMetric.toPseudoMetricSpace.toUniformSpace

noncomputable abbrev fineTopology : TopologicalSpace C(Point, ℝ) :=
  fineUniform.toTopologicalSpace

section Fine

noncomputable local instance : MetricSpace C(Point, ℝ) := fineMetric
noncomputable local instance : UniformSpace C(Point, ℝ) := fineUniform
noncomputable local instance : TopologicalSpace C(Point, ℝ) := fineTopology

lemma fine_distance (f g : C(Point, ℝ)) : dist f g = gap f g := rfl

lemma fine_centered (n : ℕ) (i : Fin (n + 1)) :
    UniformContinuous (fun f : C(Point, ℝ) => centered f (some ⟨n, i⟩)) := by
  refine (Metric.uniformContinuous_iff (α := C(Point, ℝ)) (β := ℝ)).mpr ?_
  intro ε hε
  refine ⟨min 1 ε / ((n : ℝ) + 1), by positivity, ?_⟩
  intro g f hg
  rw [fine_distance] at hg
  have h' := (lt_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mp hg
  rw [mul_comm] at h'
  have h := (trim_le_gap g f n i).trans_lt h'
  rw [Real.dist_eq]
  unfold trim at h
  exact lt_of_not_ge (fun hn => (not_lt_of_ge (min_le_min_left 1 hn)) h)

lemma fine_eval (x : Point) : UniformContinuous (fun f : C(Point, ℝ) => f x) := by
  have hb : UniformContinuous (fun f : C(Point, ℝ) => f none) := by
    refine (Metric.uniformContinuous_iff (α := C(Point, ℝ)) (β := ℝ)).mpr ?_
    intro ε hε
    exact ⟨ε, hε, fun {g f} hg => (base_le_gap g f).trans_lt hg⟩
  cases x with
  | none => exact hb
  | some a =>
    rcases a with ⟨n, i⟩
    convert (fine_centered n i).add hb using 1
    ext f
    simp [centered]

end Fine

lemma tendsto_block {u : ℕ → Point → ℝ} {f : Point → ℝ}
    (hu : ∀ x, Tendsto (fun j => u j x) atTop (𝓝 (f x))) (g : Point → ℝ) (n : ℕ) :
    Tendsto (fun j => block g (u j) n) atTop (𝓝 (block g f n)) := by
  unfold block avg
  apply Filter.Tendsto.div_const
  apply tendsto_finsetSum
  intro i _
  apply continuous_trim.continuousAt.tendsto.comp
  exact tendsto_const_nhds.sub ((hu _).sub (hu none))

section Fine

noncomputable local instance : MetricSpace C(Point, ℝ) := fineMetric
noncomputable local instance : UniformSpace C(Point, ℝ) := fineUniform
noncomputable local instance : TopologicalSpace C(Point, ℝ) := fineTopology

lemma fine_complete : @CompleteSpace C(Point, ℝ) fineUniform := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have H (x : Point) : ∃ a : ℝ, Tendsto (fun j => u j x) atTop (𝓝 a) := by
    apply cauchySeq_tendsto_of_complete
    unfold CauchySeq
    rw [show (fun j => u j x) = (fun g : C(Point, ℝ) => g x) ∘ u from rfl, ← Filter.map_map]
    exact hu.map (fine_eval x)
  choose f hf using H
  have hb (g : C(Point, ℝ)) :
      Tendsto (fun j => dist (g none) (u j none)) atTop (𝓝 (dist (g none) (f none))) :=
    tendsto_const_nhds.dist (hf none)
  have hc : ∀ ε > 0, ∃ N, ∀ i ≥ N, gap (u i) f ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun i hi => ?_⟩
    have Hn (n : ℕ) :
        dist (u i none) (f none) + block (u i) f n ≤ ε := by
      apply le_of_tendsto ((hb (u i)).add (tendsto_block (u := fun j => u j) hf (u i) n))
      filter_upwards [eventually_ge_atTop N] with j hj
      have hh := hN i hi j hj
      rw [fine_distance] at hh
      exact (add_le_add_right (block_le_sup (u i) (u j) n) _).trans hh.le
    unfold gap
    have HH : (⨆ n, block (u i) f n) ≤ ε - dist (u i none) (f none) :=
      ciSup_le fun n => by linarith [Hn n]
    linarith
  have hfcont : Continuous f := (continuous_point_iff f).mpr (by
    intro ε hε
    obtain ⟨N, hN⟩ := hc (ε / 2) (half_pos hε)
    have HN : Vanish (block (u N) 0) := (continuous_point_iff (u N)).mp (u N).continuous
    filter_upwards [HN (ε / 2) (half_pos hε)] with n hn
    have he := (block_le_gap (u N) f n).trans (hN N le_rfl)
    rw [block_comm (u N) f] at he
    linarith [block_triangle f (u N) 0 n])
  refine ⟨⟨f, hfcont⟩, Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := hc (ε / 2) (half_pos hε)
  exact ⟨N, fun i hi => (hN i hi).trans_lt (by linarith)⟩

end Fine

noncomputable def rationalMap (N : ℕ) (q : ℚ × (∀ n : Fin N, Fin (n.val + 1) → ℚ)) :
    C(Point, ℝ) := by
  let f : Point → ℝ := fun
    | none => q.1
    | some ⟨n, i⟩ => (q.1 : ℝ) + if h : n < N then (q.2 ⟨n, h⟩ i : ℝ) else 0
  refine ⟨f, (continuous_point_iff f).mpr ?_⟩
  intro ε hε
  apply eventually_atTop.mpr
  refine ⟨N, fun n hn => ?_⟩
  simp [block, centered, f, Nat.not_lt.mpr hn, hε]

lemma rational_near (x ε : ℝ) (hε : 0 < ε) : ∃ q : ℚ, |x - (q : ℝ)| < ε := by
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show x - ε < x + ε by linarith)
  exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

section Fine

noncomputable local instance : MetricSpace C(Point, ℝ) := fineMetric
noncomputable local instance : UniformSpace C(Point, ℝ) := fineUniform
noncomputable local instance : TopologicalSpace C(Point, ℝ) := fineTopology

lemma fine_separable : @TopologicalSpace.SeparableSpace C(Point, ℝ) fineTopology := by
  classical
  refine ⟨⟨⋃ N, range (rationalMap N), countable_iUnion (fun N => countable_range _), ?_⟩⟩
  apply Metric.dense_iff.mpr
  intro f ε hε
  have he : 0 < ε / 4 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((continuous_point_iff f).mp f.continuous (ε / 4) he)
  obtain ⟨a, ha⟩ := rational_near (f none) (ε / 4) he
  have hchoose (n : Fin N) (i : Fin (n.val + 1)) :
      ∃ q : ℚ, |centered f (some ⟨n.val, i⟩) - (q : ℝ)| < ε / 4 :=
    rational_near _ _ he
  choose q hq using hchoose
  let g := rationalMap N (a, q)
  have hg (n : ℕ) : block f g n ≤ ε / 4 := by
    by_cases hn : n < N
    · have h : block f g n ≤ avg n (fun _ => ε / 4) := by
        apply avg_mono
        intro i
        have hg' : centered g (some ⟨n, i⟩) = (q ⟨n, hn⟩ i : ℝ) := by
          simp [g, rationalMap, centered, hn]
        rw [hg']
        exact (trim_le_abs _).trans (hq ⟨n, hn⟩ i).le
      simpa only [avg_const] using h
    · have h : block f g n = block f 0 n := by
        simp [block, g, rationalMap, centered, hn]
      exact h ▸ (hN n (Nat.le_of_not_lt hn)).le
  refine ⟨g, ?_, mem_iUnion.mpr ⟨N, (a, q), rfl⟩⟩
  change dist g f < ε
  rw [fine_distance, gap_comm g f, gap]
  have hb : dist (f none) (g none) < ε / 4 := by simpa [g, rationalMap, Real.dist_eq] using ha
  linarith [ciSup_le hg]

lemma fine_polish : @PolishSpace C(Point, ℝ) fineTopology := by
  let : CompleteSpace C(Point, ℝ) := fine_complete
  let : TopologicalSpace.SeparableSpace C(Point, ℝ) := fine_separable
  infer_instance

end Fine

lemma block_add (f g h k : Point → ℝ) (n : ℕ) :
    block (f + g) (h + k) n ≤ block f h n + block g k n := by
  unfold block
  rw [← avg_add]
  apply avg_mono
  intro i
  have H := trim_add_le (centered f (some ⟨n, i⟩) - centered h (some ⟨n, i⟩))
    (centered g (some ⟨n, i⟩) - centered k (some ⟨n, i⟩))
  convert H using 2
  simp only [centered, Pi.add_apply]
  ring

lemma gap_add (f g h k : Point → ℝ) : gap (f + g) (h + k) ≤ gap f h + gap g k := by
  have H : (⨆ n, block (f + g) (h + k) n) ≤ (⨆ n, block f h n) + ⨆ n, block g k n :=
    ciSup_le fun n => (block_add f g h k n).trans
      (add_le_add (block_le_sup f h n) (block_le_sup g k n))
  have hd : dist ((f + g) none) ((h + k) none) ≤ dist (f none) (h none) + dist (g none) (k none) := by
    simp only [Pi.add_apply, Real.dist_eq]
    rw [show f none + g none - (h none + k none) =
      (f none - h none) + (g none - k none) by ring]
    exact abs_add_le ..
  unfold gap
  linarith

lemma gap_neg (f g : Point → ℝ) : gap (-f) (-g) = gap f g := by
  have H (a b c d : ℝ) : -a - -b - (-c - -d) = -(a - b - (c - d)) := by ring
  simp only [gap, block, centered, Pi.neg_apply, H, trim_neg, dist_neg_neg]

section Fine

noncomputable local instance : MetricSpace C(Point, ℝ) := fineMetric
noncomputable local instance : UniformSpace C(Point, ℝ) := fineUniform
noncomputable local instance : TopologicalSpace C(Point, ℝ) := fineTopology

lemma fine_add : @IsTopologicalAddGroup C(Point, ℝ) fineTopology inferInstance := by
  have ha : Continuous (fun p : C(Point, ℝ) × C(Point, ℝ) => p.1 + p.2) := by
    apply Metric.continuous_iff.mpr
    intro b ε hε
    refine ⟨ε / 2, by positivity, fun a ha => ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at ha
    rw [fine_distance]
    exact (gap_add a.1 a.2 b.1 b.2).trans_lt (by
      rw [fine_distance, fine_distance] at ha
      linarith [ha.1, ha.2])
  have hn : Continuous (fun f : C(Point, ℝ) => -f) := by
    apply Metric.continuous_iff.mpr
    intro b ε hε
    exact ⟨ε, hε, fun a ha => by
      change gap (- (a : Point → ℝ)) (- (b : Point → ℝ)) < ε
      exact (gap_neg (a : Point → ℝ) (b : Point → ℝ)).symm ▸ ha⟩
  exact @IsTopologicalAddGroup.mk _ fineTopology _ ⟨ha⟩ ⟨hn⟩

lemma fine_le : fineTopology ≤ (ContinuousMap.compactOpen : TopologicalSpace C(Point, ℝ)) := by
  rw [ContinuousMap.compactOpen_eq, TopologicalSpace.le_generateFrom_iff_subset_isOpen]
  rintro _ ⟨K, hK, U, hU, rfl⟩
  have hfinite := compact_finite K hK
  have h : {f : C(Point, ℝ) | MapsTo (⇑f) K U} = ⋂ x ∈ K, (fun f : C(Point, ℝ) => f x) ⁻¹' U := by
    ext f
    simp [MapsTo]
  change @IsOpen _ fineTopology {f : C(Point, ℝ) | MapsTo (⇑f) K U}
  rw [h]
  exact hfinite.isOpen_biInter fun x _ => hU.preimage (fine_eval x).continuous

end Fine

lemma ck_eval (x : Point) : Continuous (fun f : C(Point, ℝ) => f x) := by
  apply continuous_def.mpr
  intro U hU
  change IsOpen {f : C(Point, ℝ) | f x ∈ U}
  have H := ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_singleton (x := x)) hU
  simpa only [MapsTo, mem_singleton_iff, forall_eq] using H

lemma ck_block (n : ℕ) : Continuous (fun f : C(Point, ℝ) => block f 0 n) := by
  unfold block avg
  apply Continuous.div_const
  apply continuous_finsetSum
  intro i _
  simp only [centered, Pi.zero_apply, sub_self, sub_zero]
  exact continuous_trim.comp ((ck_eval (some ⟨n, i⟩)).sub (ck_eval none))

noncomputable def replaced (f : C(Point, ℝ)) (n : ℕ) : C(Point, ℝ) := by
  let g : Point → ℝ := fun
    | none => f none
    | some ⟨j, i⟩ => if j = n then f none + 1 else f (some ⟨j, i⟩)
  refine ⟨g, (continuous_point_iff g).mpr ?_⟩
  apply ((continuous_point_iff f).mp f.continuous).mono
  filter_upwards [eventually_ge_atTop (n + 1)] with j hj
  have hj' : j ≠ n := by omega
  simp [block, centered, g, hj']

@[simp] lemma replaced_none (f : C(Point, ℝ)) (n : ℕ) : replaced f n none = f none := rfl

lemma replaced_other (f : C(Point, ℝ)) (n j : ℕ) (i : Fin (j + 1)) (h : j ≠ n) :
    replaced f n (some ⟨j, i⟩) = f (some ⟨j, i⟩) := by simp [replaced, h]

lemma replaced_block (f : C(Point, ℝ)) (n : ℕ) : block (replaced f n) 0 n = 1 := by
  simp [block, centered, replaced, trim]

def tail (N : ℕ) : Set C(Point, ℝ) := ⋂ n ≥ N, {f | block f 0 n ≤ 1 / 2}

lemma tail_closed (N : ℕ) : IsClosed (tail N) :=
  isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_le (ck_block n) continuous_const

lemma tail_cover : ⋃ N, tail N = univ := by
  apply eq_univ_of_forall
  intro f
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((continuous_point_iff f).mp f.continuous (1 / 2) (by norm_num))
  exact mem_iUnion.mpr ⟨N, mem_iInter₂.mpr fun n hn => (hN n hn).le⟩

lemma tail_interior (N : ℕ) : ¬ (interior (tail N)).Nonempty := by
  classical
  rintro ⟨f, hf⟩
  obtain ⟨S, hS, hsub⟩ := (ContinuousMap.hasBasis_nhds f).mem_iff.mp
    (mem_interior_iff_mem_nhds.mp hf)
  let K := ⋃₀ (Prod.fst '' S)
  have hK : K.Finite := (hS.1.image Prod.fst).sUnion (by
    rintro _ ⟨⟨A, U⟩, hAU, rfl⟩
    exact compact_finite A (hS.2 A U hAU).1)
  let idx : Point → ℕ := fun
    | none => 0
    | some ⟨j, _⟩ => j
  obtain ⟨n, hn⟩ := ((hK.image idx).union (finite_lt_nat N)).exists_notMem
  have hnN : N ≤ n := le_of_not_gt (fun h => hn (Or.inr h))
  have heq : EqOn (⇑(replaced f n)) (⇑f) K := by
    intro x hx
    cases x with
    | none => exact replaced_none f n
    | some a =>
      rcases a with ⟨j, i⟩
      exact replaced_other f n j i (fun h => hn (Or.inl ⟨some ⟨j, i⟩, hx, h⟩))
  have hg : replaced f n ∈ tail N := hsub (mem_iInter₂.mpr fun p hp => by
    intro x hx
    have hxK : x ∈ K := mem_sUnion.mpr ⟨p.1, ⟨p, hp, rfl⟩, hx⟩
    rw [heq hxK]
    exact (hS.2 p.1 p.2 hp).2.2 hx)
  have HH := mem_iInter₂.mp hg n hnN
  change block (replaced f n) 0 n ≤ 1 / 2 at HH
  rw [replaced_block] at HH
  norm_num at HH

lemma not_ck_polish : ¬ PolishSpace C(Point, ℝ) := by
  intro h
  have : PolishSpace C(Point, ℝ) := h
  obtain ⟨N, hN⟩ := nonempty_interior_of_iUnion_of_closed tail_closed tail_cover
  exact tail_interior N hN

end BlockExample

open BlockExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_310647.main) := by
  intro h
  let E : ULift Point ≃ₜ Point := Homeomorph.ulift
  let e : C(ULift Point, ℝ) ≃ C(Point, ℝ) :=
    E.continuousMapCongr (Homeomorph.refl ℝ)
  have he : Continuous e := ContinuousMap.continuous_precomp ⟨E.symm, E.symm.continuous⟩
  have hei : Continuous e.symm := ContinuousMap.continuous_precomp ⟨E, E.continuous⟩
  let ecoarse : C(ULift Point, ℝ) ≃ₜ C(Point, ℝ) := ⟨e, he, hei⟩
  let τ : Unit → TopologicalSpace C(ULift Point, ℝ) :=
    fun _ => TopologicalSpace.induced e fineTopology
  have hτ : τ () ≤ ContinuousMap.compactOpen :=
    (induced_mono (g := e) fine_le).trans_eq ecoarse.isInducing.eq_induced.symm
  have hgroup : @IsTopologicalAddGroup C(ULift Point, ℝ) (τ ()) inferInstance := by
    let : TopologicalSpace C(Point, ℝ) := fineTopology
    let : TopologicalSpace C(ULift Point, ℝ) := τ ()
    have : IsTopologicalAddGroup C(Point, ℝ) := fine_add
    have hc : Continuous e := continuous_induced_dom
    have hadd (f g : C(ULift Point, ℝ)) : e (f + g) = e f + e g := by
      ext x
      rfl
    have hn (f : C(ULift Point, ℝ)) : e (-f) = -e f := by
      ext x
      rfl
    refine @IsTopologicalAddGroup.mk _ (τ ()) _ ?_ ?_
    · refine ⟨continuous_induced_rng.mpr ?_⟩
      change Continuous (fun p : C(ULift Point, ℝ) × C(ULift Point, ℝ) => e (p.1 + p.2))
      simp only [hadd]
      exact (hc.comp continuous_fst).add (hc.comp continuous_snd)
    · refine ⟨continuous_induced_rng.mpr ?_⟩
      change Continuous (fun f : C(ULift Point, ℝ) => e (-f))
      simp only [hn]
      exact hc.neg
  have hp : @PolishSpace C(ULift Point, ℝ) (τ ()) := by
    let : TopologicalSpace C(Point, ℝ) := fineTopology
    let : TopologicalSpace C(ULift Point, ℝ) := τ ()
    have : PolishSpace C(Point, ℝ) := fine_polish
    let home : C(ULift Point, ℝ) ≃ₜ C(Point, ℝ) := e.toHomeomorphOfIsInducing ⟨rfl⟩
    exact home.isClosedEmbedding.polishSpace
  have hco : @PolishSpace C(ULift Point, ℝ) ContinuousMap.compactOpen :=
    h (ULift Point) ⟨τ (), hτ, hgroup, hp⟩
  exact not_ck_polish (@IsClosedEmbedding.polishSpace _ _ ContinuousMap.compactOpen
    ContinuousMap.compactOpen hco _ ecoarse.symm.isClosedEmbedding)

