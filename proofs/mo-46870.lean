import OMAStatements.S_mo_46870

/-!
# Compact resolvent and bounded commutators on a symmetric core (Proof)

We prove `OMA.S_mo_46870.main`.
For Part 1, symmetry of `T` makes `<T u, u>` real, so `||shift T u||^2 = ||u||^2 + ||T u||^2`.
Hence the left inverse of `shift T` on its dense range is bounded with norm at most `1` and
extends by continuity (`ContinuousLinearMap.extend`) to `R : E ->L[C] E`, identifying
`{u : ||u||^2 + ||T u||^2 < 1}` with `R '' (range (shift T) \cap ball 0 1)` whose closure
contains `R '' ball 0 1`.
For Part 2, the bounded map `(x, y) |-> (A x, A y + C x)` preserves `T.graph`, hence also
its topological closure `T.closure.graph`.
-/

namespace OMA.P_mo_46870

open scoped InnerProductSpace

private lemma shift_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →ₗ.[ℂ] E)
    (hsym : ∀ u v : T.domain, ⟪T u, (v : E)⟫_ℂ = ⟪(u : E), T v⟫_ℂ)
    (u : T.domain) :
    ‖OMA.S_mo_46870.shift T u‖ ^ 2 = ‖(u : E)‖ ^ 2 + ‖T u‖ ^ 2 := by
  have hreal : (starRingEnd ℂ) ⟪T u, (u : E)⟫_ℂ = ⟪T u, (u : E)⟫_ℂ := by
    rw [inner_conj_symm, hsym u u]
  have him : Complex.im ⟪T u, (u : E)⟫_ℂ = 0 := Complex.conj_eq_iff_im.mp hreal
  have hcross : Complex.re ⟪T u, Complex.I • (u : E)⟫_ℂ = 0 := by
    rw [inner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im, him]
    ring
  have hnorm_I : ‖Complex.I • (u : E)‖ = ‖(u : E)‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
  have hsq : ‖T u + Complex.I • (u : E)‖ ^ 2 =
      ‖T u‖ ^ 2 + 2 * RCLike.re ⟪T u, Complex.I • (u : E)⟫_ℂ + ‖Complex.I • (u : E)‖ ^ 2 :=
    norm_add_sq (𝕜 := ℂ) (T u) (Complex.I • (u : E))
  change ‖T u + Complex.I • (u : E)‖ ^ 2 = ‖(u : E)‖ ^ 2 + ‖T u‖ ^ 2
  rw [hsq, show RCLike.re ⟪T u, Complex.I • (u : E)⟫_ℂ = Complex.re ⟪T u, Complex.I • (u : E)⟫_ℂ from rfl,
    hcross, hnorm_I]
  ring

private noncomputable def shiftLin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →ₗ.[ℂ] E) : T.domain →ₗ[ℂ] E where
  toFun u := OMA.S_mo_46870.shift T u
  map_add' u v := by
    simp only [OMA.S_mo_46870.shift, Submodule.coe_add, smul_add]
    change T.toFun (u + v) + (Complex.I • (u : E) + Complex.I • (v : E)) =
      (T.toFun u + Complex.I • (u : E)) + (T.toFun v + Complex.I • (v : E))
    rw [T.toFun.map_add]
    abel
  map_smul' c u := by
    simp only [OMA.S_mo_46870.shift, Submodule.coe_smul, RingHom.id_apply, smul_add]
    change T.toFun (c • u) + Complex.I • c • (u : E) =
      c • T.toFun u + c • Complex.I • (u : E)
    rw [T.toFun.map_smul, smul_smul, smul_smul, mul_comm Complex.I c]

private lemma part1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →ₗ.[ℂ] E)
    (hsym : ∀ u v : T.domain, ⟪T u, (v : E)⟫_ℂ = ⟪(u : E), T v⟫_ℂ)
    (hdense : DenseRange (OMA.S_mo_46870.shift T)) :
    ∃ R : E →L[ℂ] E, (∀ u : T.domain, R (OMA.S_mo_46870.shift T u) = (u : E)) ∧
      (IsCompactOperator R ↔ TotallyBounded
        {x : E | ∃ u : T.domain, (u : E) = x ∧ ‖(u : E)‖ ^ 2 + ‖T u‖ ^ 2 < 1}) := by
  let S := shiftLin T
  let D₀ : Submodule ℂ E := LinearMap.range S
  have hbound : ∀ u : T.domain, ‖(u : E)‖ ≤ ‖S u‖ := by
    intro u
    have hsq : ‖(u : E)‖ ^ 2 ≤ ‖S u‖ ^ 2 := by
      change ‖(u : E)‖ ^ 2 ≤ ‖OMA.S_mo_46870.shift T u‖ ^ 2
      rw [shift_norm_sq T hsym u]
      linarith [sq_nonneg ‖T u‖]
    nlinarith [norm_nonneg (u : E), norm_nonneg (S u)]
  have hinj_coe : ∀ u₁ u₂ : T.domain, S u₁ = S u₂ → (u₁ : E) = (u₂ : E) := by
    intro u₁ u₂ h
    have hsub : S (u₁ - u₂) = 0 := by rw [map_sub, h, sub_self]
    have hle := hbound (u₁ - u₂)
    rw [hsub, norm_zero] at hle
    have hz : ((u₁ - u₂ : T.domain) : E) = 0 := norm_le_zero_iff.mp hle
    exact sub_eq_zero.mp (by simpa using hz)
  have hy_mem : ∀ y : D₀, ∃ u : T.domain, S u = (y : E) :=
    fun y => LinearMap.mem_range.mp (show (y : E) ∈ LinearMap.range S from y.2)
  let R₀_fun : D₀ → E := fun y => Subtype.val (Classical.choose (hy_mem y))
  have hR₀_eq : ∀ (y : D₀) (u : T.domain), S u = (y : E) → R₀_fun y = (u : E) := by
    intro y u hu
    exact hinj_coe _ u ((Classical.choose_spec (hy_mem y)).trans hu.symm)
  let R₀_lin : D₀ →ₗ[ℂ] E :=
    { toFun := R₀_fun
      map_add' := fun y₁ y₂ => by
        obtain ⟨u₁, hu₁⟩ := hy_mem y₁
        obtain ⟨u₂, hu₂⟩ := hy_mem y₂
        have hsum : S (u₁ + u₂) = ((y₁ + y₂ : D₀) : E) := by
          rw [map_add, hu₁, hu₂]; rfl
        rw [hR₀_eq (y₁ + y₂) (u₁ + u₂) hsum, hR₀_eq y₁ u₁ hu₁, hR₀_eq y₂ u₂ hu₂,
          Submodule.coe_add]
      map_smul' := fun c y => by
        obtain ⟨u, hu⟩ := hy_mem y
        have hsm : S (c • u) = ((c • y : D₀) : E) := by
          rw [map_smul, hu]; rfl
        rw [RingHom.id_apply, hR₀_eq (c • y) (c • u) hsm, hR₀_eq y u hu, Submodule.coe_smul] }
  let R₀ : D₀ →L[ℂ] E := R₀_lin.mkContinuous 1 (fun y => by
    obtain ⟨u, hu⟩ := hy_mem y
    change ‖R₀_fun y‖ ≤ 1 * ‖(y : E)‖
    rw [hR₀_eq y u hu, one_mul, ← hu]
    exact hbound u)
  let e : D₀ →L[ℂ] E := D₀.subtypeL
  have he_dense : DenseRange e := by
    rw [Metric.denseRange_iff]
    intro x r hr
    obtain ⟨u, hu⟩ := Metric.denseRange_iff.mp hdense x r hr
    exact ⟨⟨S u, u, rfl⟩, hu⟩
  have he_ind : IsUniformInducing e := isometry_subtype_coe.isUniformInducing
  let R : E →L[ℂ] E := R₀.extend e
  have hR_apply : ∀ u : T.domain, R (OMA.S_mo_46870.shift T u) = (u : E) := by
    intro u
    let y : D₀ := ⟨S u, u, rfl⟩
    change R (e y) = (u : E)
    rw [R₀.extend_eq he_dense he_ind y]
    change R₀_fun y = (u : E)
    exact hR₀_eq y u rfl
  refine ⟨R, hR_apply, ?_⟩
  let K₀ : Set E := {x : E | ∃ u : T.domain, (u : E) = x ∧ ‖(u : E)‖ ^ 2 + ‖T u‖ ^ 2 < 1}
  let A₀ : Set E := Set.range (OMA.S_mo_46870.shift T) ∩ Metric.ball 0 1
  have hK₀_eq : K₀ = R '' A₀ := by
    ext x
    simp only [K₀, A₀, Set.mem_ofPred_eq, Set.mem_image, Set.mem_inter_iff, Set.mem_range,
      Metric.mem_ball, dist_zero_right]
    constructor
    · rintro ⟨u, rfl, hlt⟩
      refine ⟨OMA.S_mo_46870.shift T u, ⟨⟨u, rfl⟩, ?_⟩, hR_apply u⟩
      have hsq : ‖OMA.S_mo_46870.shift T u‖ ^ 2 < 1 := by
        rw [shift_norm_sq T hsym u]
        exact hlt
      nlinarith [norm_nonneg (OMA.S_mo_46870.shift T u)]
    · rintro ⟨y, ⟨⟨u, rfl⟩, hlt⟩, rfl⟩
      refine ⟨u, (hR_apply u).symm, ?_⟩
      rw [← shift_norm_sq T hsym u]
      have hnn := norm_nonneg (OMA.S_mo_46870.shift T u)
      nlinarith
  have hball_sub : Metric.ball (0 : E) 1 ⊆ closure A₀ := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min ε (1 - ‖x‖)
    have hδ : 0 < δ := lt_min hε (sub_pos.mpr hx)
    obtain ⟨u, hu⟩ := Metric.denseRange_iff.mp hdense x δ hδ
    refine ⟨OMA.S_mo_46870.shift T u, ⟨⟨u, rfl⟩, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      have hle1 : dist x (OMA.S_mo_46870.shift T u) < 1 - ‖x‖ := lt_of_lt_of_le hu (min_le_right _ _)
      have htri : ‖OMA.S_mo_46870.shift T u‖ ≤ ‖x‖ + dist x (OMA.S_mo_46870.shift T u) := by
        calc
          ‖OMA.S_mo_46870.shift T u‖
            = ‖x - (x - OMA.S_mo_46870.shift T u)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖x‖ + ‖x - OMA.S_mo_46870.shift T u‖ := norm_sub_le _ _
          _ = ‖x‖ + dist x (OMA.S_mo_46870.shift T u) := by rw [dist_eq_norm]
      linarith
    · exact lt_of_lt_of_le hu (min_le_left _ _)
  change IsCompactOperator ⇑(R : E →ₗ[ℂ] E) ↔ TotallyBounded K₀
  rw [isCompactOperator_iff_isCompact_closure_image_ball (R : E →ₗ[ℂ] E) zero_lt_one]
  constructor
  · intro hcomp
    rw [hK₀_eq]
    refine hcomp.totallyBounded.subset ?_
    exact (Set.image_mono Set.inter_subset_right).trans subset_closure
  · intro htb
    have htb_cl : TotallyBounded (closure K₀) := htb.closure
    have himg : R '' Metric.ball (0 : E) 1 ⊆ closure K₀ := by
      calc
        R '' Metric.ball (0 : E) 1
          ⊆ R '' closure A₀ := Set.image_mono hball_sub
        _ ⊆ closure (R '' A₀) := image_closure_subset_closure_image R.continuous
        _ = closure K₀ := by rw [← hK₀_eq]
    have hsub_cl : closure (R '' Metric.ball (0 : E) 1) ⊆ closure K₀ :=
      closure_minimal himg isClosed_closure
    exact isCompact_iff_totallyBounded_isComplete.mpr
      ⟨htb_cl.subset hsub_cl, isClosed_closure.isComplete⟩

private lemma part2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →ₗ.[ℂ] E) (hclos : T.IsClosable) (A C : E →L[ℂ] E)
    (hcomm : OMA.S_mo_46870.CommutesUpTo T A C) :
    OMA.S_mo_46870.CommutesUpTo T.closure A C := by
  have hgraph : (T.closure.graph : Set (E × E)) = closure (T.graph : Set (E × E)) := by
    have hspec : T.graph.topologicalClosure = (Exists.choose hclos).graph :=
      Exists.choose_spec hclos
    rw [LinearPMap.closure_def hclos, ← hspec]
    rfl
  let Φ : E × E →L[ℂ] E × E :=
    (A.comp (ContinuousLinearMap.fst ℂ E E)).prod
      ((A.comp (ContinuousLinearMap.snd ℂ E E)) + (C.comp (ContinuousLinearMap.fst ℂ E E)))
  have hΦ_apply : ∀ p : E × E, Φ p = (A p.1, A p.2 + C p.1) := fun _ => rfl
  have hΦ_mem : Φ '' (T.graph : Set (E × E)) ⊆ (T.graph : Set (E × E)) := by
    rintro _ ⟨p, hp, rfl⟩
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hp ⊢
    obtain ⟨u, hu1, hu2⟩ := hp
    obtain ⟨v, hv1, hv2⟩ := hcomm u
    refine ⟨v, ?_, ?_⟩
    · rw [hΦ_apply, ← hu1, hv1]
    · rw [hΦ_apply, ← hu1, ← hu2, hv2]
  have hΦ_cl : Φ '' closure (T.graph : Set (E × E)) ⊆ closure (T.graph : Set (E × E)) :=
    (image_closure_subset_closure_image Φ.continuous).trans (closure_mono hΦ_mem)
  intro u
  have hu_mem : ((u : E), T.closure u) ∈ closure (T.graph : Set (E × E)) := by
    rw [← hgraph, SetLike.mem_coe, LinearPMap.mem_graph_iff]
    exact ⟨u, rfl, rfl⟩
  have himg_mem : Φ ((u : E), T.closure u) ∈ (T.closure.graph : Set (E × E)) := by
    rw [hgraph]
    exact hΦ_cl ⟨((u : E), T.closure u), hu_mem, rfl⟩
  rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at himg_mem
  obtain ⟨v, hv1, hv2⟩ := himg_mem
  exact ⟨v, hv1.trans rfl, hv2.trans rfl⟩

end OMA.P_mo_46870

theorem OMA.solution : type_of% @OMA.S_mo_46870.main := by
  intro E _ _ _ T hclos hsym hdense
  exact ⟨OMA.P_mo_46870.part1 T hsym hdense, fun A C hcomm => OMA.P_mo_46870.part2 T hclos A C hcomm⟩
