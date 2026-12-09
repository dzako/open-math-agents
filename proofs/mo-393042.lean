import OMAStatements.S_mo_393042

/-!
# Proof of the 1-Wasserstein closure characterization (`mo-393042`)

We prove that in any metric space `X` equipped with its Borel σ-algebra, a Borel
probability measure `μ` with finite first moment lies in the `W₁`-closure of
finitely supported probability measures if and only if `μ` is concentrated on a
closed separable subset of `X`.
-/

namespace OMA.P_mo_393042

open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal Topology Classical

private noncomputable def approxMap {X : Type*} [EDist X] (x₀ : X) (c : ℕ → X) (r : ℝ≥0∞) :
    ℕ → X → X
  | 0, _ => x₀
  | k + 1, x => if x ∈ Metric.eball (c k) r then c k else approxMap x₀ c r k x

private lemma approxMap_measurable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (x₀ : X) (c : ℕ → X) (r : ℝ≥0∞) (N : ℕ) :
    Measurable (approxMap x₀ c r N) := by
  induction N with
  | zero =>
    simp [approxMap]
  | succ k ih =>
    dsimp only [approxMap]
    exact Measurable.ite Metric.isOpen_eball.measurableSet measurable_const ih

private lemma approxMap_mem_finset {X : Type*} [EDist X]
    (x₀ : X) (c : ℕ → X) (r : ℝ≥0∞) (N : ℕ) (x : X) :
    approxMap x₀ c r N x ∈ insert x₀ ((Finset.range N).image c) := by
  induction N with
  | zero =>
    simp [approxMap]
  | succ k ih =>
    dsimp only [approxMap]
    split_ifs with hx
    · refine Finset.mem_insert_of_mem ?_
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), rfl⟩
    · refine Finset.mem_insert.mpr ?_
      rcases Finset.mem_insert.mp ih with h0 | hk
      · exact Or.inl h0
      · refine Or.inr ?_
        rcases Finset.mem_image.mp hk with ⟨j, hj, hcj⟩
        exact Finset.mem_image.mpr
          ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)), hcj⟩

private lemma approxMap_edist_lt {X : Type*} [MetricSpace X]
    (x₀ : X) (c : ℕ → X) (r : ℝ≥0∞) (N : ℕ) {x : X}
    (hx : x ∈ ⋃ k ∈ Finset.range N, Metric.eball (c k) r) :
    edist x (approxMap x₀ c r N x) < r := by
  induction N with
  | zero =>
    simp at hx
  | succ k ih =>
    dsimp only [approxMap]
    split_ifs with hck
    · simpa [Metric.mem_eball] using hck
    · apply ih
      simp only [Set.mem_iUnion, Finset.mem_range] at hx ⊢
      rcases hx with ⟨j, hj, hxj⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | rfl
      · exact ⟨j, hj_lt, hxj⟩
      · exact (hck hxj).elim

private lemma approxMap_eq_base {X : Type*} [EDist X]
    (x₀ : X) (c : ℕ → X) (r : ℝ≥0∞) (N : ℕ) {x : X}
    (hx : x ∉ ⋃ k ∈ Finset.range N, Metric.eball (c k) r) :
    approxMap x₀ c r N x = x₀ := by
  induction N with
  | zero =>
    rfl
  | succ k ih =>
    dsimp only [approxMap]
    have hck : x ∉ Metric.eball (c k) r := fun h =>
      hx (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), h⟩)
    rw [if_neg hck]
    refine ih fun hk => hx ?_
    simp only [Set.mem_iUnion, Finset.mem_range] at hk ⊢
    rcases hk with ⟨j, hj, hxj⟩
    exact ⟨j, Nat.lt_succ_of_lt hj, hxj⟩

private lemma forward_dir {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ (F : Finset X) (π : Measure (X × X)),
      π.map Prod.fst = μ ∧ (∀ᵐ p ∂π, p.2 ∈ F) ∧
        (∫⁻ p, edist p.1 p.2 ∂π) < ε) :
    ∃ S : Set X, IsClosed S ∧ IsSeparable S ∧ (∀ᵐ x ∂μ, x ∈ S) := by
  have hn : ∀ n : ℕ, ∃ Fπ : Finset X × Measure (X × X),
      Fπ.2.map Prod.fst = μ ∧ (∀ᵐ p ∂Fπ.2, p.2 ∈ Fπ.1) ∧
        (∫⁻ p, edist p.1 p.2 ∂Fπ.2) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro n
    have hpos : (0 : ℝ≥0∞) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      simp [ENNReal.inv_pos]
    rcases h _ hpos with ⟨F, π, h1, h2, h3⟩
    exact ⟨⟨F, π⟩, h1, h2, h3⟩
  choose Fπ hFπ using hn
  let F : ℕ → Finset X := fun n => (Fπ n).1
  let π : ℕ → Measure (X × X) := fun n => (Fπ n).2
  let D : Set X := ⋃ n : ℕ, (F n : Set X)
  have hD_count : D.Countable := Set.countable_iUnion fun n => (F n).countable_toSet
  refine ⟨closure D, isClosed_closure, hD_count.isSeparable.closure, ?_⟩
  rw [ae_iff]
  let A : ℕ → Set X := fun m => {x : X | ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ Metric.infEDist x D}
  have hsub : (closure D)ᶜ ⊆ ⋃ m : ℕ, A m := by
    intro x hx
    change x ∉ closure D at hx
    have hpos : 0 < Metric.infEDist x D := by
      rw [pos_iff_ne_zero]
      intro h0
      exact hx ((Metric.mem_closure_iff_infEDist_zero).mpr h0)
    rcases ENNReal.exists_inv_nat_lt (ne_of_gt hpos) with ⟨m, hm⟩
    cases m with
    | zero =>
      simp at hm
    | succ m' =>
      exact Set.mem_iUnion.mpr ⟨m', le_of_lt hm⟩
  have hzero : ∀ m : ℕ, μ (A m) = 0 := by
    intro m
    let c : ℝ≥0∞ := ((m + 1 : ℕ) : ℝ≥0∞)⁻¹
    have hc_pos : 0 < c := by simp [c, ENNReal.inv_pos]
    have hA_meas : MeasurableSet (A m) :=
      (isClosed_le continuous_const Metric.continuous_infEDist).measurableSet
    have hle : ∀ n : ℕ, c * μ (A m) ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      intro n
      have h1 : (π n).map Prod.fst = μ := (hFπ n).1
      have h2 : ∀ᵐ p ∂(π n), p.2 ∈ F n := (hFπ n).2.1
      have h3 : ∫⁻ p, edist p.1 p.2 ∂(π n) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := (hFπ n).2.2
      have hfst : c * μ (A m) = ∫⁻ p, (A m).indicator (fun _ => c) p.1 ∂(π n) := by
        have hind : (fun p : X × X => (A m).indicator (fun _ => c) p.1) =
            (Prod.fst ⁻¹' A m).indicator (fun _ => c) := by
          ext p
          simp [Set.indicator]
        rw [hind, lintegral_indicator (measurable_fst hA_meas)]
        rw [setLIntegral_const, ← h1, Measure.map_apply measurable_fst hA_meas, mul_comm]
      have hpt : ∀ᵐ p ∂(π n), (A m).indicator (fun _ => c) p.1 ≤ edist p.1 p.2 := by
        filter_upwards [h2] with p hp
        by_cases hp1 : p.1 ∈ A m
        · rw [Set.indicator_of_mem hp1]
          have hpD : p.2 ∈ D := Set.mem_iUnion.mpr ⟨n, hp⟩
          exact le_trans hp1 (Metric.infEDist_le_edist_of_mem hpD)
        · rw [Set.indicator_of_notMem hp1]
          exact bot_le
      calc
        c * μ (A m) = ∫⁻ p, (A m).indicator (fun _ => c) p.1 ∂(π n) := hfst
        _ ≤ ∫⁻ p, edist p.1 p.2 ∂(π n) := lintegral_mono_ae hpt
        _ ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := le_of_lt h3
    have hprod_zero : c * μ (A m) = 0 := by
      rw [← le_zero_iff]
      refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
      rcases ENNReal.exists_inv_nat_lt (ne_of_gt (ENNReal.coe_pos.mpr hδ)) with ⟨n, hn⟩
      have hn' : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ < δ :=
        lt_of_le_of_lt (ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (Nat.le_succ n))) hn
      exact le_trans (hle n) (le_trans (le_of_lt hn') le_add_self)
    exact (mul_eq_zero.mp hprod_zero).resolve_left (ne_of_gt hc_pos)
  exact measure_mono_null hsub (measure_iUnion_null hzero)

private lemma backward_dir {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (x₀ : X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmom : (∫⁻ x, edist x x₀ ∂μ) < ∞)
    (hS : ∃ S : Set X, IsClosed S ∧ IsSeparable S ∧ (∀ᵐ x ∂μ, x ∈ S)) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ (F : Finset X) (π : Measure (X × X)),
      π.map Prod.fst = μ ∧ (∀ᵐ p ∂π, p.2 ∈ F) ∧
        (∫⁻ p, edist p.1 p.2 ∂π) < ε := by
  rcases hS with ⟨S, _, hS_sep, hS_ae⟩
  have hS_ne : S.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    subst h_empty
    have h0 : μ = 0 := by simpa using hS_ae
    have h1 : μ Set.univ = 1 := measure_univ
    rw [h0] at h1
    simp at h1
  rcases hS_sep with ⟨D, hD_count, hD_dense⟩
  have hD_ne : D.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have hcl : closure D = ∅ := by simp [h_empty]
    rcases hS_ne with ⟨x, hx⟩
    have hmem := hD_dense hx
    rw [hcl] at hmem
    exact hmem
  rcases hD_count.exists_eq_range hD_ne with ⟨c, rfl⟩
  intro ε hε
  let δ : ℝ≥0∞ := min (ε / 2) 1
  have hδ_pos : 0 < δ := lt_min (ENNReal.half_pos (ne_of_gt hε)) one_pos
  have hδ_ne_top : δ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  let r : ℝ≥0∞ := δ / 2
  have hr_pos : 0 < r := ENNReal.half_pos (ne_of_gt hδ_pos)
  have hr_ne_top : r ≠ ∞ := ENNReal.div_ne_top hδ_ne_top two_ne_zero
  have hr_add : r + r < ε := by
    have hrr : r + r = δ := ENNReal.add_halves δ
    rw [hrr]
    by_cases htop : ε = ∞
    · simp [δ, htop]
    · exact lt_of_le_of_lt (min_le_left _ _) (ENNReal.half_lt_self (ne_of_gt hε) htop)
  let B : ℕ → Set X := fun N => ⋃ k ∈ Finset.range N, Metric.eball (c k) r
  have hB_meas : ∀ N, MeasurableSet (B N) := fun N =>
    Finset.measurableSet_biUnion _ fun k _ => Metric.isOpen_eball.measurableSet
  let f : ℕ → X → ℝ≥0∞ := fun N => (B N)ᶜ.indicator (fun x => edist x x₀)
  have hf_meas : ∀ N, Measurable (f N) := fun N =>
    Measurable.indicator
      (continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable
      (hB_meas N).compl
  have hf_le : ∀ N x, f N x ≤ edist x x₀ := fun N x =>
    Set.indicator_le (fun _ _ => le_rfl) x
  have h_ae_tendsto : ∀ᵐ x ∂μ, Tendsto (fun N => f N x) atTop (𝓝 0) := by
    filter_upwards [hS_ae] with x hxS
    have hx_cl : x ∈ closure (Set.range c) := hD_dense hxS
    have hinf_lt : Metric.infEDist x (Set.range c) < r := by
      rw [(Metric.mem_closure_iff_infEDist_zero).mp hx_cl]
      exact hr_pos
    rcases (Metric.infEDist_lt_iff).mp hinf_lt with ⟨y, ⟨k, rfl⟩, hxy⟩
    have hxy_ball : x ∈ Metric.eball (c k) r := by
      simpa [Metric.mem_eball, edist_comm] using hxy
    refine tendsto_atTop_of_eventually_const (i₀ := k + 1) fun N hN => ?_
    have hxBN : x ∈ B N := Set.mem_iUnion₂.mpr
      ⟨k, Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self k) hN), hxy_ball⟩
    simp [f, hxBN]
  have htend : Tendsto (fun N => ∫⁻ x, f N x ∂μ) atTop (𝓝 0) := by
    have hlim := MeasureTheory.tendsto_lintegral_of_dominated_convergence
      (fun x => edist x x₀) hf_meas
      (fun N => Filter.Eventually.of_forall (hf_le N))
      hmom.ne h_ae_tendsto
    simpa using hlim
  have h_ev_lt : ∀ᶠ N in atTop, ∫⁻ x, f N x ∂μ < r :=
    htend (Iio_mem_nhds hr_pos)
  rcases h_ev_lt.exists with ⟨N, hN_lt⟩
  let F : Finset X := insert x₀ ((Finset.range N).image c)
  let g : X → X := approxMap x₀ c r N
  have hg_meas : Measurable g := approxMap_measurable x₀ c r N
  let φ : X → X × X := fun x => (x, g x)
  have hφ_meas : Measurable φ := measurable_id.prodMk hg_meas
  let π : Measure (X × X) := μ.map φ
  have hπ_fst : π.map Prod.fst = μ := by
    dsimp only [π]
    rw [Measure.map_map measurable_fst hφ_meas]
    have hcomp : Prod.fst ∘ φ = id := rfl
    rw [hcomp, Measure.map_id]
  have hπ_F : ∀ᵐ p ∂π, p.2 ∈ F := by
    dsimp only [π]
    exact (ae_map_iff hφ_meas.aemeasurable
      (F.finite_toSet.measurableSet.preimage measurable_snd)).mpr
      (Filter.Eventually.of_forall fun x => approxMap_mem_finset x₀ c r N x)
  refine ⟨F, π, hπ_fst, hπ_F, ?_⟩
  let hF : X × X → ℝ≥0∞ :=
    fun p => ∑ y ∈ F, (Prod.snd ⁻¹' ({y} : Set X)).indicator (fun q => edist q.1 y) p
  have hhF_meas : Measurable hF := by
    refine Finset.measurable_sum F fun y _ => ?_
    refine Measurable.indicator ?_ (measurable_snd (measurableSet_singleton y))
    exact (continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable.comp
      measurable_fst
  have hhF_eq : ∀ p : X × X, p.2 ∈ F → edist p.1 p.2 = hF p := by
    intro p hp
    dsimp only [hF]
    rw [Finset.sum_eq_single p.2]
    · simp [Set.indicator]
    · intro y _ hy
      simp [Set.indicator, hy.symm]
    · intro hnot
      exact (hnot hp).elim
  have h_ae_eq : ∀ᵐ p ∂π, edist p.1 p.2 = hF p := by
    filter_upwards [hπ_F] with p hp
    exact hhF_eq p hp
  have h_int_eq : ∫⁻ p, edist p.1 p.2 ∂π = ∫⁻ x, edist x (g x) ∂μ := by
    rw [lintegral_congr_ae h_ae_eq]
    dsimp only [π]
    rw [lintegral_map hhF_meas hφ_meas]
    refine lintegral_congr fun x => ?_
    exact (hhF_eq (x, g x) (approxMap_mem_finset x₀ c r N x)).symm
  rw [h_int_eq]
  have hpt : ∀ x, edist x (g x) ≤ r + f N x := by
    intro x
    by_cases hx : x ∈ B N
    · have h1 : edist x (g x) ≤ r := le_of_lt (approxMap_edist_lt x₀ c r N hx)
      exact le_trans h1 le_self_add
    · have h1 : g x = x₀ := approxMap_eq_base x₀ c r N hx
      simp [f, hx, h1]
  calc
    ∫⁻ x, edist x (g x) ∂μ ≤ ∫⁻ x, (r + f N x) ∂μ := lintegral_mono hpt
    _ = (∫⁻ _ : X, r ∂μ) + ∫⁻ x, f N x ∂μ :=
      lintegral_add_left measurable_const (f N)
    _ = r + ∫⁻ x, f N x ∂μ := by simp
    _ < r + r := ENNReal.add_lt_add_left hr_ne_top hN_lt
    _ < ε := hr_add

end OMA.P_mo_393042

theorem OMA.solution : type_of% @OMA.S_mo_393042.main := by
  intro X _ _ _ x₀ μ _ hmom
  exact ⟨OMA.P_mo_393042.forward_dir μ, OMA.P_mo_393042.backward_dir x₀ μ hmom⟩
