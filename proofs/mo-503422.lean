import OMAStatements.S_mo_503422
import Mathlib

-- Proof of mo-503422. The transfer holds for a purely measure-theoretic reason: the set of points
-- where the Wiener-Wintner averages fail to converge for some phase is the preimage, under the
-- measurable orbit map y ↦ (g (T^[n+1] y))ₙ, of an analytic subset C of ℂ^ℕ (a projection of a
-- Borel set along the phase). Analytic sets are universally measurable (Lusin; proved below by
-- the usual compact-exhaustion argument), so C has a Borel kernel B with the same measure, and
-- μ (π⁻¹ B) = ∫ κ x (π⁻¹ B) dμ = 0 by the decomposition formula κ ∘ₘ μ = μ.
-- (Here g is a strongly measurable version of f; they agree along μ-almost every orbit.)

namespace OMA.P_mo_503422

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- Sequences bounded by `β` in the first `k` coordinates. -/
def D (β : ℕ → ℕ) (k : ℕ) : Set (ℕ → ℕ) := {x | ∀ i < k, x i ≤ β i}

theorem D_zero (β : ℕ → ℕ) : D β 0 = univ := by
  ext x; simp [D]

theorem D_succ_eq (β : ℕ → ℕ) (k m : ℕ) :
    D (Function.update β k m) (k + 1) = D β k ∩ {x | x k ≤ m} := by
  ext x
  simp only [D, Function.update_apply, mem_setOf_eq, mem_inter_iff]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · have hik : i ≠ k := by omega
      have := h i (by omega)
      rwa [if_neg hik] at this
    · have := h k (by omega)
      rwa [if_pos rfl] at this
  · rintro ⟨h1, h2⟩ i hi
    by_cases hik : i = k
    · subst hik; rw [if_pos rfl]; exact h2
    · rw [if_neg hik]; exact h1 i (by omega)

theorem D_eq_iUnion (β : ℕ → ℕ) (k : ℕ) : D β k = ⋃ m, (D β k ∩ {x | x k ≤ m}) := by
  ext x
  simp only [mem_iUnion, mem_inter_iff, mem_setOf_eq]
  exact ⟨fun h => ⟨x k, h, le_rfl⟩, fun ⟨_, h, _⟩ => h⟩

theorem D_antitone (β : ℕ → ℕ) : Antitone (D β) := by
  intro k l hkl x hx i hi
  exact hx i (by omega)

theorem D_congr (β β' : ℕ → ℕ) (k : ℕ) (h : ∀ i < k, β i = β' i) : D β k = D β' k := by
  ext x
  simp only [D, mem_setOf_eq]
  constructor
  · intro hx i hi; rw [← h i hi]; exact hx i hi
  · intro hx i hi; rw [h i hi]; exact hx i hi

section Lusin

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]

/-- One step of the exhaustion: a bound for coordinate `k` keeping the measure large. -/
noncomputable def step (ν : Measure α) (f : (ℕ → ℕ) → α) (ε : ℝ≥0∞) (β : ℕ → ℕ) (k : ℕ) : ℕ := by
  classical
  exact if h : ∃ m, ν (range f) < ν (f '' (D β k ∩ {x | x k ≤ m})) + ε then h.choose else 0

/-- The bounds chosen in the first `k` steps. -/
noncomputable def stage (ν : Measure α) (f : (ℕ → ℕ) → α) (ε : ℝ≥0∞) : ℕ → (ℕ → ℕ)
  | 0 => fun _ => 0
  | k + 1 => Function.update (stage ν f ε k) k (step ν f ε (stage ν f ε k) k)

theorem stage_eq (ν : Measure α) (f : (ℕ → ℕ) → α) (ε : ℝ≥0∞) :
    ∀ j i, i < j → stage ν f ε j i = stage ν f ε (i + 1) i := by
  intro j
  induction j with
  | zero => intro i hi; omega
  | succ j ih =>
    intro i hi
    by_cases hij : i = j
    · subst hij; rfl
    · have hlt : i < j := by omega
      show Function.update (stage ν f ε j) j (step ν f ε (stage ν f ε j) j) i = _
      rw [Function.update_apply, if_neg hij]
      exact ih i hlt

theorem stage_inv (ν : Measure α) [IsFiniteMeasure ν] (f : (ℕ → ℕ) → α) (ε : ℝ≥0∞)
    (hε : ε ≠ 0) : ∀ k, ν (range f) < ν (f '' D (stage ν f ε k) k) + ε := by
  intro k
  induction k with
  | zero =>
    rw [D_zero, image_univ]
    exact ENNReal.lt_add_right (measure_ne_top _ _) hε
  | succ k ih =>
    have hsup : ν (f '' D (stage ν f ε k) k) =
        ⨆ m, ν (f '' (D (stage ν f ε k) k ∩ {x | x k ≤ m})) := by
      conv_lhs => rw [D_eq_iUnion, image_iUnion]
      apply Monotone.measure_iUnion
      intro m m' hmm'
      apply image_mono
      intro x hx
      exact ⟨hx.1, le_trans hx.2 hmm'⟩
    rw [hsup, ENNReal.iSup_add, lt_iSup_iff] at ih
    have hex : ∃ m, ν (range f) < ν (f '' (D (stage ν f ε k) k ∩ {x | x k ≤ m})) + ε := ih
    have hstep : step ν f ε (stage ν f ε k) k = hex.choose := by
      rw [step, dif_pos hex]
    show ν (range f) < ν (f '' D (Function.update (stage ν f ε k) k
      (step ν f ε (stage ν f ε k) k)) (k + 1)) + ε
    rw [D_succ_eq, hstep]
    exact hex.choose_spec

theorem inter_closure_subset [T2Space α] [FirstCountableTopology α] (f : (ℕ → ℕ) → α)
    (hf : Continuous f) (b : ℕ → ℕ) :
    (⋂ k, closure (f '' D b k)) ⊆ f '' {x | ∀ i, x i ≤ b i} := by
  intro y hy
  rw [mem_iInter] at hy
  obtain ⟨V, hV⟩ := (𝓝 y).exists_antitone_basis
  have hchoose : ∀ k, ∃ x ∈ D b k, f x ∈ V k := by
    intro k
    obtain ⟨_, hzV, ⟨x, hx, rfl⟩⟩ :=
      mem_closure_iff_nhds.mp (hy k) (V k) (hV.toHasBasis.mem_of_mem trivial)
    exact ⟨x, hx, hzV⟩
  choose xs hxsD hxsV using hchoose
  have hlim : Tendsto (fun k => f (xs k)) atTop (𝓝 y) := hV.tendsto hxsV
  let c : ℕ → ℕ := fun i => max (b i) ((Finset.range (i + 1)).sup (fun k => xs k i))
  have hM : ∀ k, xs k ∈ Set.pi univ (fun i => Iic (c i)) := by
    intro k i _
    simp only [mem_Iic, c]
    by_cases hik : i < k
    · exact le_max_of_le_left (hxsD k i hik)
    · exact le_max_of_le_right
        (Finset.le_sup (f := fun k => xs k i) (Finset.mem_range.mpr (by omega)))
  have hMc : IsCompact (Set.pi univ (fun i => Iic (c i))) :=
    isCompact_univ_pi (fun i => (Set.finite_Iic (c i)).isCompact)
  obtain ⟨a, -, φ, hφ, hφlim⟩ := hMc.tendsto_subseq hM
  refine ⟨a, ?_, ?_⟩
  · intro i
    have hi : Tendsto (fun j => xs (φ j) i) atTop (𝓝 (a i)) :=
      ((continuous_apply i).tendsto a).comp hφlim
    rw [nhds_discrete, tendsto_pure] at hi
    obtain ⟨j, hj⟩ := (hi.and (eventually_ge_atTop (i + 1))).exists
    rw [← hj.1]
    have hj2 : j ≤ φ j := hφ.id_le j
    exact hxsD (φ j) i (by omega)
  · have h1 : Tendsto (fun j => f (xs (φ j))) atTop (𝓝 (f a)) := (hf.tendsto a).comp hφlim
    have h2 : Tendsto (fun j => f (xs (φ j))) atTop (𝓝 y) := hlim.comp hφ.tendsto_atTop
    exact tendsto_nhds_unique h1 h2

theorem exists_compact (ν : Measure α) [IsFiniteMeasure ν] [T2Space α]
    [FirstCountableTopology α] [OpensMeasurableSpace α]
    (f : (ℕ → ℕ) → α) (hf : Continuous f) (ε : ℝ≥0∞) (hε : ε ≠ 0) :
    ∃ K, IsCompact K ∧ K ⊆ range f ∧ ν (range f) ≤ ν K + ε := by
  set b : ℕ → ℕ := fun i => stage ν f ε (i + 1) i with hb
  have hDb : ∀ k, D (stage ν f ε k) k = D b k :=
    fun k => D_congr _ _ k (fun i hi => stage_eq ν f ε k i hi)
  have hinv := stage_inv ν f ε hε
  set L := {x : ℕ → ℕ | ∀ i, x i ≤ b i} with hLdef
  have hL : IsCompact L := by
    have : L = Set.pi univ (fun i => Iic (b i)) := by
      ext x; simp [L, Pi.le_def]
    rw [this]
    exact isCompact_univ_pi (fun i => (Set.finite_Iic (b i)).isCompact)
  refine ⟨f '' L, hL.image hf, image_subset_range _ _, ?_⟩
  have hanti : Antitone (fun k => closure (f '' D b k)) :=
    fun k l hkl => closure_mono (image_mono (D_antitone b hkl))
  have hmeas : ν (⋂ k, closure (f '' D b k)) = ⨅ k, ν (closure (f '' D b k)) :=
    hanti.measure_iInter (fun k => isClosed_closure.measurableSet.nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩
  calc ν (range f) ≤ ⨅ k, (ν (closure (f '' D b k)) + ε) := by
        apply le_iInf
        intro k
        have := hinv k
        rw [hDb k] at this
        exact this.le.trans (add_le_add (measure_mono subset_closure) le_rfl)
    _ = (⨅ k, ν (closure (f '' D b k))) + ε := (ENNReal.iInf_add).symm
    _ = ν (⋂ k, closure (f '' D b k)) + ε := by rw [hmeas]
    _ ≤ ν (f '' L) + ε := add_le_add (measure_mono (inter_closure_subset f hf b)) le_rfl

end Lusin

/-- Lusin: analytic sets are measurable for the completion of every finite Borel measure. -/
theorem lusin {α : Type*} [TopologicalSpace α] [PolishSpace α] [MeasurableSpace α]
    [BorelSpace α] (ν : Measure α) [IsFiniteMeasure ν] {s : Set α} (hs : AnalyticSet s) :
    NullMeasurableSet s ν := by
  rw [AnalyticSet] at hs
  rcases hs with rfl | ⟨f, hf, rfl⟩
  · exact nullMeasurableSet_empty
  · have hK : ∀ m : ℕ, ∃ K, IsCompact K ∧ K ⊆ range f ∧ ν (range f) ≤ ν K + (m : ℝ≥0∞)⁻¹ :=
      fun m => exists_compact ν f hf _ (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top m))
    choose K hKc hKs hKν using hK
    set B := ⋃ m, K m with hBdef
    have hBm : MeasurableSet B := MeasurableSet.iUnion (fun m => (hKc m).isClosed.measurableSet)
    have hBs : B ⊆ range f := iUnion_subset hKs
    have hle : ν (range f) ≤ ν B := by
      have ht : Tendsto (fun m : ℕ => ν B + (m : ℝ≥0∞)⁻¹) atTop (𝓝 (ν B + 0)) :=
        ENNReal.tendsto_inv_nat_nhds_zero.const_add _
      rw [add_zero] at ht
      exact ge_of_tendsto' ht
        (fun m => (hKν m).trans (add_le_add (measure_mono (subset_iUnion K m)) le_rfl))
    have h0 : ν (range f \ B) = 0 := by
      apply measure_mono_null (diff_subset_diff_left (subset_toMeasurable ν (range f)))
      rw [measure_diff (hBs.trans (subset_toMeasurable _ _)) hBm.nullMeasurableSet
        (measure_ne_top _ _), measure_toMeasurable]
      exact tsub_eq_zero_of_le hle
    have hU : range f = B ∪ (range f \ B) := (union_diff_cancel hBs).symm
    rw [hU]
    exact hBm.nullMeasurableSet.union (NullMeasurableSet.of_null h0)

/-- The set of coefficient sequences whose Wiener-Wintner averages diverge for some phase. -/
def C : Set (ℕ → ℂ) :=
  {c | ∃ z : ℂ, ‖z‖ = 1 ∧ ¬ ∃ l : ℂ, Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
      ∑ n ∈ Finset.range N, c n * z ^ (n + 1)) atTop (𝓝 l)}

theorem C_analytic : AnalyticSet C := by
  let F : ℕ → (ℕ → ℂ) × ℂ → ℂ :=
    fun N p => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, p.1 n * p.2 ^ (n + 1)
  have hFc : ∀ N, Continuous (F N) := by
    intro N
    apply Continuous.mul continuous_const
    apply continuous_finset_sum
    intro n _
    exact ((continuous_apply n).comp continuous_fst).mul (continuous_snd.pow _)
  let Eset : Set ((ℕ → ℂ) × ℂ) :=
    {p | ‖p.2‖ = 1} ∩ {p | ∃ l, Tendsto (fun N => F N p) atTop (𝓝 l)}ᶜ
  have hEset : MeasurableSet Eset := by
    refine MeasurableSet.inter ?_ ?_
    · exact measurableSet_eq_fun measurable_snd.norm measurable_const
    · exact (StronglyMeasurable.measurableSet_exists_tendsto
        (fun N => (hFc N).stronglyMeasurable)).compl
  have hCE : C = Prod.fst '' Eset := by
    ext c
    simp only [C, Eset, F, mem_setOf_eq, mem_image, mem_inter_iff, mem_compl_iff, Prod.exists]
    constructor
    · rintro ⟨z, hz, hn⟩
      exact ⟨c, z, ⟨hz, hn⟩, rfl⟩
    · rintro ⟨c', z, ⟨hz, hn⟩, rfl⟩
      exact ⟨z, hz, hn⟩
  rw [hCE]
  exact hEset.analyticSet_image measurable_fst

end OMA.P_mo_503422

open MeasureTheory ProbabilityTheory Filter Set Topology OMA.S_mo_503422 OMA.P_mo_503422 in
theorem OMA.solution : type_of% @OMA.S_mo_503422.main := by
  intro X _ μ _ T f κ _ hT hf hcomp _ hyp
  classical
  set g := hf.aestronglyMeasurable.mk f with hg_def
  have hg : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hfg : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  set E := toMeasurable μ {x | f x ≠ g x} with hE
  have hEm : MeasurableSet E := measurableSet_toMeasurable _ _
  have hE0 : μ E = 0 := by
    rw [hE, measure_toMeasurable]
    exact ae_iff.mp hfg
  have hfgE : ∀ x, x ∉ E → f x = g x := by
    intro x hx
    by_contra h
    exact hx (subset_toMeasurable _ _ h)
  set O := ⋃ n : ℕ, T^[n + 1] ⁻¹' E with hO
  have hOm : MeasurableSet O :=
    MeasurableSet.iUnion (fun n => (hT.measurable.iterate (n + 1)) hEm)
  have hO0 : μ O = 0 := by
    apply measure_iUnion_null
    intro n
    rw [(hT.iterate (n + 1)).measure_preimage hEm.nullMeasurableSet]
    exact hE0
  have hfgO : ∀ y, y ∉ O →
      (ConvergesForEveryPhase T f y ↔ ConvergesForEveryPhase T g y) := by
    intro y hy
    have h : ∀ n, f (T^[n + 1] y) = g (T^[n + 1] y) :=
      fun n => hfgE _ (fun h => hy (mem_iUnion.mpr ⟨n, h⟩))
    simp only [ConvergesForEveryPhase, h]
  let π : X → (ℕ → ℂ) := fun y n => g (T^[n + 1] y)
  have hπ : Measurable π :=
    measurable_pi_lambda _ (fun n => hg.measurable.comp (hT.measurable.iterate (n + 1)))
  have hπC : ∀ y, ¬ ConvergesForEveryPhase T g y ↔ π y ∈ C := by
    intro y
    simp only [ConvergesForEveryPhase, C, mem_setOf_eq, π]
    push Not
    rfl
  have hbind : ∀ s, MeasurableSet s → μ s = ∫⁻ x, κ x s ∂μ := by
    intro s hs
    conv_lhs => rw [← hcomp]
    exact Measure.bind_apply hs κ.aemeasurable
  have hκO : ∀ᵐ x ∂μ, κ x O = 0 := by
    have h := hbind O hOm
    rw [hO0] at h
    exact (lintegral_eq_zero_iff (κ.measurable_coe hOm)).mp h.symm
  have hCnull : NullMeasurableSet C (μ.map π) := lusin (μ.map π) C_analytic
  obtain ⟨B, hBC, hBm, hBae⟩ := hCnull.exists_measurable_subset_ae_eq
  have hκB : ∀ᵐ x ∂μ, κ x (π ⁻¹' B) = 0 := by
    filter_upwards [hκO, hyp] with x hx1 hx2
    apply measure_mono_null _ (measure_union_null hx1 (ae_iff.mp hx2))
    intro y hyB
    by_cases hyO : y ∈ O
    · exact Or.inl hyO
    · right
      intro hy
      exact (hπC y).mpr (hBC hyB) ((hfgO y hyO).mp hy)
  have hνB : μ.map π B = 0 := by
    rw [Measure.map_apply hπ hBm, hbind _ (hπ hBm), lintegral_congr_ae hκB, lintegral_zero]
  have hνC : μ.map π C = 0 := by
    rw [← measure_congr hBae]
    exact hνB
  have hμC' : μ (π ⁻¹' toMeasurable (μ.map π) C) = 0 := by
    rw [← Measure.map_apply hπ (measurableSet_toMeasurable _ _), measure_toMeasurable]
    exact hνC
  rw [ae_iff]
  apply measure_mono_null _ (measure_union_null hO0 hμC')
  intro y hy
  simp only [mem_setOf_eq] at hy
  by_cases hyO : y ∈ O
  · exact Or.inl hyO
  · right
    have h1 : ¬ ConvergesForEveryPhase T g y := fun h => hy ((hfgO y hyO).mpr h)
    exact subset_toMeasurable _ _ ((hπC y).mp h1)
