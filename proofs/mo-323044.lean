import OMAStatements.S_mo_323044
import Mathlib

namespace OMA.H323044
open OMA.S_mo_323044
open scoped ContDiff

lemma open_plotOpen {X : Type} (P : Plots X) (s : Set X)
    (hs : (functionTopology (functions P)).IsOpen s) : plotOpen P s := by
  change TopologicalSpace.GenerateOpen _ s at hs
  induction hs with
  | basic s hs =>
    obtain ⟨g, hg, V, hV, rfl⟩ := hs
    intro n U hU p hp
    exact (hg n U hU p hp).continuousOn.isOpen_inter_preimage hU hV
  | univ =>
    intro n U hU p hp
    simpa using hU
  | inter s t _ _ ihs iht =>
    intro n U hU p hp
    have : U ∩ p ⁻¹' (s ∩ t) = (U ∩ p ⁻¹' s) ∩ (U ∩ p ⁻¹' t) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage]; tauto
    rw [this]
    exact (ihs n U hU p hp).inter (iht n U hU p hp)
  | sUnion S _ ih =>
    intro n U hU p hp
    have : U ∩ p ⁻¹' (⋃₀ S) = ⋃ s ∈ S, (U ∩ p ⁻¹' s) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_sUnion, Set.mem_iUnion,
        exists_prop]
      constructor
      · rintro ⟨hx, s, hs, hxs⟩; exact ⟨s, hs, hx, hxs⟩
      · rintro ⟨s, hs, hx, hxs⟩; exact ⟨hx, s, hs, hxs⟩
    rw [this]
    exact isOpen_biUnion fun s hs ↦ ih s hs n U hU p hp

lemma part1 {X : Type} (P : Plots X) (_hP : IsDiffeology P) : IsSikorski (functions P) := by
  refine ⟨?_, ?_⟩
  · intro k f h hf hh m U hU p hp
    have hv : ContDiffOn ℝ ∞ (fun u ↦ fun i ↦ f i (p u)) U :=
      contDiffOn_pi.2 fun i ↦ hf i m U hU p hp
    exact hh.comp_contDiffOn hv
  · intro g hloc m U hU p hp
    apply contDiffOn_of_locally_contDiffOn
    intro u hu
    obtain ⟨V, hVo, hxV, f, hf, heq⟩ := hloc (p u)
    refine ⟨U ∩ p ⁻¹' V, open_plotOpen P V hVo m U hU p hp, ⟨hu, hxV⟩, ?_⟩
    refine ((hf m U hU p hp).mono Set.inter_subset_left).congr ?_
    intro y hy
    exact heq hy.2.2

lemma part2 {X : Type} (F : Family X) : IsDiffeology (plots F) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n U _ x g _
    exact contDiffOn_const
  · intro n U _ p q heq hp g hg
    refine (hp g hg).congr ?_
    intro y hy
    simp [heq hy]
  · intro n m U V _ _ p f hmaps hf hp g hg
    exact (hp g hg).comp hf hmaps
  · intro n U _ p hloc g hg
    apply contDiffOn_of_locally_contDiffOn
    intro x hx
    obtain ⟨V, hVo, hxV, _, hpV⟩ := hloc x hx
    exact ⟨V, hVo, hxV, (hpV g hg).mono Set.inter_subset_right⟩

/-- the coarse diffeology: every map is a plot -/
def Pc : Plots Bool := fun _ _ _ ↦ True

/-- plots with open preimage of `true` -/
def Qo : Plots Bool := fun _ U p ↦ IsOpen (U ∩ p ⁻¹' {true})

noncomputable def pstep : E 1 → Bool := fun x ↦ decide (0 < x 0)

lemma Qo_pstep : Qo 1 Set.univ pstep := by
  show IsOpen (Set.univ ∩ pstep ⁻¹' {true})
  have : Set.univ ∩ pstep ⁻¹' {true} = {x : E 1 | 0 < x 0} := by
    ext x; simp [pstep]
  rw [this]
  exact isOpen_lt continuous_const (continuous_apply 0)

lemma step_const (g : Bool → ℝ) (h : ContDiffOn ℝ ∞ (g ∘ pstep) Set.univ) : g true = g false := by
  have hc : Continuous (g ∘ pstep) := continuousOn_univ.1 h.continuousOn
  set φ : ℝ → ℝ := fun t ↦ (g ∘ pstep) (fun _ ↦ t) with hφ
  have hφc : Continuous φ := hc.comp (continuous_pi fun _ ↦ continuous_id)
  have hseq : Filter.Tendsto (fun n : ℕ ↦ φ (1 / ((n : ℝ) + 1))) Filter.atTop (nhds (φ 0)) :=
    (hφc.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hval : ∀ n : ℕ, φ (1 / ((n : ℝ) + 1)) = g true := by
    intro n
    simp only [hφ, Function.comp, pstep]
    have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp [h1, h2]
  have h0 : φ 0 = g false := by simp [hφ, pstep]
  simp only [hval] at hseq
  rw [h0] at hseq
  exact tendsto_nhds_unique tendsto_const_nhds hseq

lemma const_smooth (g : Bool → ℝ) (hg : g true = g false) (n : ℕ) (U : Set (E n))
    (p : E n → Bool) : ContDiffOn ℝ ∞ (g ∘ p) U := by
  have : g ∘ p = fun _ ↦ g false := by
    funext x
    simp only [Function.comp]
    cases p x
    · rfl
    · exact hg
  rw [this]; exact contDiffOn_const

lemma funcs_Pc (g : Bool → ℝ) : functions Pc g ↔ g true = g false := by
  constructor
  · intro h
    exact step_const g (h 1 Set.univ isOpen_univ pstep trivial)
  · intro hg n U _ p _
    exact const_smooth g hg n U p

lemma funcs_Qo (g : Bool → ℝ) : functions Qo g ↔ g true = g false := by
  constructor
  · intro h
    exact step_const g (h 1 Set.univ isOpen_univ pstep Qo_pstep)
  · intro hg n U _ p _
    exact const_smooth g hg n U p

lemma diff_Pc : IsDiffeology Pc :=
  ⟨fun _ _ _ _ ↦ trivial, fun _ _ _ _ _ _ _ ↦ trivial, fun _ _ _ _ _ _ _ _ _ _ _ ↦ trivial,
    fun _ _ _ _ _ ↦ trivial⟩

lemma diff_Qo : IsDiffeology Qo := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n U hU x
    show IsOpen (U ∩ (fun _ ↦ x) ⁻¹' {true})
    by_cases hx : x = true
    · have : U ∩ (fun _ : E n ↦ x) ⁻¹' {true} = U := by ext y; simp [hx]
      rw [this]; exact hU
    · have : U ∩ (fun _ : E n ↦ x) ⁻¹' {true} = ∅ := by ext y; simp [hx]
      rw [this]; exact isOpen_empty
  · intro n U hU p q heq hp
    show IsOpen (U ∩ q ⁻¹' {true})
    have : U ∩ q ⁻¹' {true} = U ∩ p ⁻¹' {true} := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨hy, h⟩; exact ⟨hy, by rw [heq hy]; exact h⟩
      · rintro ⟨hy, h⟩; exact ⟨hy, by rw [← heq hy]; exact h⟩
    rw [this]; exact hp
  · intro n m U V hU hV p f hmaps hf hp
    show IsOpen (V ∩ (p ∘ f) ⁻¹' {true})
    have hO : IsOpen (V ∩ f ⁻¹' (U ∩ p ⁻¹' {true})) :=
      hf.continuousOn.isOpen_inter_preimage hV hp
    have : V ∩ (p ∘ f) ⁻¹' {true} = V ∩ f ⁻¹' (U ∩ p ⁻¹' {true}) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp]
      constructor
      · rintro ⟨hy, h⟩; exact ⟨hy, hmaps hy, h⟩
      · rintro ⟨hy, _, h⟩; exact ⟨hy, h⟩
    rw [this]; exact hO
  · intro n U hU p hloc
    show IsOpen (U ∩ p ⁻¹' {true})
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨V, hVo, hxV, hVU, hpV⟩ := hloc x hx.1
    refine ⟨V ∩ p ⁻¹' {true}, ?_, hpV, ⟨hxV, hx.2⟩⟩
    rintro y ⟨hy, hy2⟩
    exact ⟨hVU hy, hy2⟩

lemma not_plotOpen_Pc : ¬ plotOpen Pc {true} := by
  intro h
  have hO := h 1 Set.univ isOpen_univ (fun x ↦ decide (0 ≤ x 0)) trivial
  have hset : Set.univ ∩ (fun x : E 1 ↦ decide (0 ≤ x 0)) ⁻¹' {true} = {x : E 1 | 0 ≤ x 0} := by
    ext x; simp
  rw [hset] at hO
  have hφ : Continuous (fun t : ℝ ↦ (fun _ : Fin 1 ↦ t : E 1)) := continuous_pi fun _ ↦ continuous_id
  have hO2 : IsOpen ((fun t : ℝ ↦ (fun _ : Fin 1 ↦ t : E 1)) ⁻¹' {x : E 1 | 0 ≤ x 0}) :=
    hO.preimage hφ
  have hpre : (fun t : ℝ ↦ (fun _ : Fin 1 ↦ t : E 1)) ⁻¹' {x : E 1 | 0 ≤ x 0} = Set.Ici 0 := by
    ext t; simp
  rw [hpre] at hO2
  have hmem : Set.Ici (0 : ℝ) ∈ nhds (0 : ℝ) := hO2.mem_nhds (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
  have : -(ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    rw [abs_of_nonpos (by linarith)]
    linarith
  have := hball this
  simp only [Set.mem_Ici] at this
  linarith

lemma not_open_true : ¬ (functionTopology (functions Qo)).IsOpen {true} := by
  have htop : functionTopology (functions Qo) = ⊤ := by
    apply top_unique
    unfold functionTopology
    rw [TopologicalSpace.le_generateFrom_iff_subset_isOpen]
    rintro s ⟨g, hg, V, _, rfl⟩
    rw [Set.mem_setOf_eq, TopologicalSpace.isOpen_top_iff]
    have hg' := (funcs_Qo g).1 hg
    by_cases hv : g false ∈ V
    · right
      ext b; cases b
      · simp [hv]
      · simp [hg', hv]
    · left
      ext b; cases b
      · simp [hv]
      · simp [hg', hv]
  intro h
  have h' : @IsOpen Bool ⊤ ({true} : Set Bool) := by rw [← htop]; exact h
  rw [TopologicalSpace.isOpen_top_iff] at h'
  rcases h' with h' | h'
  · have : true ∈ ({true} : Set Bool) := rfl
    rw [h'] at this
    exact this
  · have : false ∈ (Set.univ : Set Bool) := trivial
    rw [← h'] at this
    simp at this

end OMA.H323044

open OMA.S_mo_323044 OMA.H323044 in
theorem OMA.solution : type_of% @OMA.S_mo_323044.main := by
  refine ⟨fun X P hP ↦ ⟨part1 P hP, fun s hs ↦ open_plotOpen P s hs⟩,
    fun X F _ ↦ part2 F, fun X P F ↦ ?_, ?_⟩
  · constructor
    · intro h n U hU p hp g hg
      exact h g hg n U hU p hp
    · intro h g hg n U hU p hp
      exact h n U hU p hp g hg
  · refine ⟨Pc, Qo, diff_Pc, diff_Qo, ?_, fun n U _ p hp ↦ hp, not_plotOpen_Pc, not_open_true⟩
    funext g
    exact propext ((funcs_Pc g).trans (funcs_Qo g).symm)
