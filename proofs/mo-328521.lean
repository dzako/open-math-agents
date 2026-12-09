import OMAStatements.S_mo_328521
import Mathlib

open Filter Topology
open scoped BoundedContinuousFunction

namespace OMA.P328521

open OMA.S_mo_328521

lemma value_mem (f : DiskFn) (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    value f z = f ⟨z, hz⟩ := by
  simp [value, hz]

lemma value_add (f g : DiskFn) : value (f + g) = value f + value g := by
  funext z
  by_cases hz : z ∈ Metric.closedBall (0 : ℂ) 1
  · simp only [value, dif_pos hz, Pi.add_apply, ContinuousMap.add_apply]
  · simp only [value, dif_neg hz, Pi.add_apply, add_zero]

lemma value_smul (c : ℂ) (f : DiskFn) : value (c • f) = c • value f := by
  funext z
  by_cases hz : z ∈ Metric.closedBall (0 : ℂ) 1
  · simp only [value, dif_pos hz, Pi.smul_apply, ContinuousMap.smul_apply]
  · simp only [value, dif_neg hz, Pi.smul_apply, smul_zero]

lemma dense_ball : Dense {z : Disk | (z : ℂ) ∈ Metric.ball (0 : ℂ) 1} := by
  rw [Subtype.dense_iff]
  intro z hz
  have : (Subtype.val '' {z : Disk | (z : ℂ) ∈ Metric.ball (0 : ℂ) 1}) = Metric.ball (0 : ℂ) 1 := by
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · intro hw; exact ⟨⟨w, Metric.ball_subset_closedBall hw⟩, hw, rfl⟩
  rw [this, closure_ball (0 : ℂ) one_ne_zero]
  exact hz

lemma ext_ball (f g : DiskFn) (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, value f z = value g z) :
    f = g := by
  have : (f : Disk → ℂ) = g := Continuous.ext_on dense_ball f.continuous g.continuous
    (fun z hz => by
      have := h z hz
      rwa [value_mem f z z.2, value_mem g z z.2] at this)
  exact ContinuousMap.ext (congrFun this)

lemma deriv_unique (f g g' : DiskFn) (h : IsDerivative f g) (h' : IsDerivative f g') : g = g' :=
  ext_ball g g' fun z hz => (h z hz).unique (h' z hz)

lemma isDerivative_add {f g f' g' : DiskFn} (h : IsDerivative f f') (h' : IsDerivative g g') :
    IsDerivative (f + g) (f' + g') := by
  intro z hz
  rw [value_add, value_add]
  exact (h z hz).add (h' z hz)

lemma isDerivative_smul (c : ℂ) {f f' : DiskFn} (h : IsDerivative f f') :
    IsDerivative (c • f) (c • f') := by
  intro z hz
  rw [value_smul, value_smul]
  exact (h z hz).const_smul c

section D

variable {V : Submodule ℂ DiskFn}

noncomputable def Dfun (hV : Invariant V) (f : V) : V :=
  ⟨(hV f f.2).choose, (hV f f.2).choose_spec.1⟩

lemma Dfun_spec (hV : Invariant V) (f : V) : IsDerivative f (Dfun hV f) :=
  (hV f f.2).choose_spec.2

noncomputable def Dlin (hV : Invariant V) : V →ₗ[ℂ] V where
  toFun := Dfun hV
  map_add' f g := Subtype.ext (deriv_unique _ _ _ (Dfun_spec hV (f + g))
    (isDerivative_add (Dfun_spec hV f) (Dfun_spec hV g)))
  map_smul' c f := Subtype.ext (deriv_unique _ _ _ (Dfun_spec hV (c • f))
    (isDerivative_smul c (Dfun_spec hV f)))

lemma Dlin_spec (hV : Invariant V) (f : V) : IsDerivative f (Dlin hV f) := Dfun_spec hV f

lemma Dlin_cont (hV : Invariant V) (hc : IsClosed (V : Set DiskFn)) : Continuous (Dlin hV) := by
  have : CompleteSpace V := hc.completeSpace_coe
  apply LinearMap.continuous_of_seq_closed_graph
  intro u x y hu hy
  apply Subtype.ext
  apply deriv_unique (x : DiskFn) _ _ _ (Dlin_spec hV x)
  intro z hz
  have hzc : z ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hz
  refine hasDerivAt_of_tendstoUniformlyOn (l := atTop) (f := fun n => value (u n : DiskFn))
    (f' := fun n => value (Dlin hV (u n) : DiskFn)) Metric.isOpen_ball ?_ ?_ ?_ hz
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hy ε hε] with n hn
    intro w hw
    have hwc : w ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hw
    rw [value_mem _ w hwc, value_mem _ w hwc, dist_comm]
    refine lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist _) ?_
    rw [← Subtype.dist_eq]
    exact hn
  · exact Eventually.of_forall fun n w hw => Dlin_spec hV (u n) w hw
  · intro w hw
    have hwc : w ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hw
    simp only [value_mem _ w hwc]
    exact ((continuous_eval_const (⟨w, hwc⟩ : Disk)).tendsto _).comp
      ((continuous_subtype_val.tendsto x).comp hu)

/-- Lipschitz bound coming from a bound on the derivative. -/
lemma lip (f g : DiskFn) (hfg : IsDerivative f g) (C : ℝ) (hC : ‖g‖ ≤ C) (z w : Disk) :
    ‖f z - f w‖ ≤ C * ‖(z : ℂ) - w‖ := by
  have hball : ∀ z w : Disk, (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 → (w : ℂ) ∈ Metric.ball (0 : ℂ) 1 →
      ‖f z - f w‖ ≤ C * ‖(z : ℂ) - w‖ := by
    intro z w hz hw
    have := (convex_ball (0 : ℂ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := value f) (f' := value g) (C := C)
      (fun x hx => (hfg x hx).hasDerivWithinAt)
      (fun x hx => by
        rw [value_mem g x (Metric.ball_subset_closedBall hx)]
        exact (ContinuousMap.norm_coe_le_norm g _).trans hC) hw hz
    rwa [value_mem f z z.2, value_mem f w w.2] at this
  have hcl : IsClosed {p : Disk × Disk | ‖f p.1 - f p.2‖ ≤ C * ‖(p.1 : ℂ) - p.2‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hd : Dense ({z : Disk | (z : ℂ) ∈ Metric.ball (0 : ℂ) 1} ×ˢ
      {z : Disk | (z : ℂ) ∈ Metric.ball (0 : ℂ) 1}) := dense_ball.prod dense_ball
  have hsub : {z : Disk | (z : ℂ) ∈ Metric.ball (0 : ℂ) 1} ×ˢ
      {z : Disk | (z : ℂ) ∈ Metric.ball (0 : ℂ) 1} ⊆
      {p : Disk × Disk | ‖f p.1 - f p.2‖ ≤ C * ‖(p.1 : ℂ) - p.2‖} :=
    fun p hp => hball p.1 p.2 hp.1 hp.2
  have := hcl.closure_subset_iff.2 hsub
  rw [hd.closure_eq] at this
  exact this (Set.mem_univ (z, w))

noncomputable def Phi (f : V) : Disk →ᵇ ℂ :=
  ContinuousMap.isometryEquivBoundedOfCompact Disk ℂ (f : DiskFn)

lemma Phi_apply (f : V) (z : Disk) : Phi f z = (f : DiskFn) z := rfl

lemma Phi_isometry : Isometry (Phi (V := V)) :=
  (ContinuousMap.isometryEquivBoundedOfCompact Disk ℂ).isometry.comp isometry_subtype_coe

lemma findim (hV : Invariant V) (hc : IsClosed (V : Set DiskFn)) : FiniteDimensional ℂ V := by
  have : CompleteSpace V := hc.completeSpace_coe
  let D : V →L[ℂ] V := ⟨Dlin hV, Dlin_cont hV hc⟩
  have hΦc : Topology.IsClosedEmbedding (Phi (V := V)) := Phi_isometry.isClosedEmbedding
  have hK0 : 0 ≤ ‖D‖ := ContinuousLinearMap.opNorm_nonneg D
  have hlipA : ∀ f ∈ Metric.closedBall (0 : V) 1, ∀ z w : Disk,
      dist ((f : DiskFn) z) ((f : DiskFn) w) ≤ ‖D‖ * dist z w := by
    intro f hf z w
    have hf1 : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.1 hf
    have hDf : ‖((D f : V) : DiskFn)‖ ≤ ‖D‖ := by
      calc ‖((D f : V) : DiskFn)‖ = ‖D f‖ := rfl
        _ ≤ ‖D‖ * ‖f‖ := D.le_opNorm f
        _ ≤ ‖D‖ * 1 := by gcongr
        _ = ‖D‖ := mul_one _
    rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    exact lip f (D f) (Dlin_spec hV f) ‖D‖ hDf z w
  have hcomp : IsCompact (closure (Phi '' Metric.closedBall (0 : V) 1)) := by
    apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℂ) 1)
      (isCompact_closedBall _ _)
    · rintro _ x ⟨f, hf, rfl⟩
      have hf1 : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.1 hf
      rw [mem_closedBall_zero_iff, Phi_apply]
      exact (ContinuousMap.norm_coe_le_norm (f : DiskFn) x).trans hf1
    · intro x
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      refine ⟨ε / (‖D‖ + 1), by positivity, fun y hy g => ?_⟩
      obtain ⟨_, ⟨f, hf, rfl⟩⟩ := g
      have := hlipA f hf x y
      show dist ((Phi f) x) ((Phi f) y) < ε
      calc dist ((Phi f) x) ((Phi f) y) = dist ((f : DiskFn) x) ((f : DiskFn) y) := rfl
        _ ≤ ‖D‖ * dist x y := this
        _ ≤ ‖D‖ * (ε / (‖D‖ + 1)) := by gcongr; rw [dist_comm]; exact hy.le
        _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
  have hB : IsCompact (Metric.closedBall (0 : V) 1) := by
    refine (hΦc.isCompact_preimage hcomp).of_isClosed_subset Metric.isClosed_closedBall ?_
    intro f hf
    exact subset_closure ⟨f, hf, rfl⟩
  exact FiniteDimensional.of_isCompact_closedBall₀ ℂ one_pos hB

end D

lemma value_zero : value (0 : DiskFn) = 0 := by
  funext z
  by_cases hz : z ∈ Metric.closedBall (0 : ℂ) 1
  · simp only [value, dif_pos hz, ContinuousMap.zero_apply, Pi.zero_apply]
  · simp only [value, dif_neg hz, Pi.zero_apply]

section coords

variable {n : ℕ}

lemma value_coord (A : Vec n →L[ℂ] Vec n) (v : Vec n) (i : Fin n) (z : ℂ)
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    value (coordinate A v i) z = (NormedSpace.exp (z • A) v) i := by
  rw [value_mem _ z hz]
  rfl

lemma hasDerivAt_expv (A : Vec n →L[ℂ] Vec n) (v : Vec n) (z : ℂ) :
    HasDerivAt (fun u : ℂ => NormedSpace.exp (u • A) v) (A (NormedSpace.exp (z • A) v)) z := by
  have h := hasDerivAt_exp_smul_const' A z
  exact (ContinuousLinearMap.apply ℂ (Vec n) v).hasFDerivAt.comp_hasDerivAt z h

lemma isDeriv_coord (A : Vec n →L[ℂ] Vec n) (v : Vec n) (i : Fin n) (g : DiskFn)
    (hg : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, value g z = A (NormedSpace.exp (z • A) v) i) :
    IsDerivative (coordinate A v i) g := by
  intro z hz
  rw [hg z (Metric.ball_subset_closedBall hz)]
  have h1 := hasDerivAt_pi.1 (hasDerivAt_expv A v z) i
  apply h1.congr_of_eventuallyEq
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
  exact value_coord A v i w (Metric.ball_subset_closedBall hw)

noncomputable def dcoord (A : Vec n →L[ℂ] Vec n) (v : Vec n) (i : Fin n) : DiskFn :=
  ∑ j : Fin n, (A (Pi.single j 1) i) • coordinate A v j

lemma A_apply_eq (A : Vec n →L[ℂ] Vec n) (w : Vec n) (i : Fin n) :
    A w i = ∑ j, A (Pi.single j 1) i * w j := by
  have hw : w = ∑ j, w j • (Pi.single j (1 : ℂ) : Vec n) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  rw [map_sum]
  simp [Finset.sum_apply, map_smul, mul_comm]

lemma value_dcoord (A : Vec n →L[ℂ] Vec n) (v : Vec n) (i : Fin n) (z : ℂ)
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    value (dcoord A v i) z = A (NormedSpace.exp (z • A) v) i := by
  rw [value_mem _ z hz, A_apply_eq]
  simp only [dcoord, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  rfl

lemma span_invariant (A : Vec n →L[ℂ] Vec n) (v : Vec n) :
    Invariant (Submodule.span ℂ (Set.range (coordinate A v))) := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨dcoord A v i, ?_, isDeriv_coord A v i _ (value_dcoord A v i)⟩
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  | zero =>
    refine ⟨0, Submodule.zero_mem _, fun z hz => ?_⟩
    rw [value_zero]
    exact hasDerivAt_const z (0 : ℂ)
  | add x y _ _ hx hy =>
    obtain ⟨gx, hgx, hx⟩ := hx
    obtain ⟨gy, hgy, hy⟩ := hy
    exact ⟨gx + gy, Submodule.add_mem _ hgx hgy, isDerivative_add hx hy⟩
  | smul c x _ hx =>
    obtain ⟨gx, hgx, hx⟩ := hx
    exact ⟨c • gx, Submodule.smul_mem _ c hgx, isDerivative_smul c hx⟩

end coords

lemma structure_thm (V : Submodule ℂ DiskFn) (hV : Invariant V) (hc : IsClosed (V : Set DiskFn)) :
    ∃ (n : ℕ) (A : Vec n →L[ℂ] Vec n) (v : Vec n),
      V = Submodule.span ℂ (Set.range (coordinate A v)) := by
  have := findim hV hc
  let b := Module.finBasis ℂ V
  let M := LinearMap.toMatrix b b (Dlin hV)
  let A : Vec (Module.finrank ℂ V) →L[ℂ] Vec (Module.finrank ℂ V) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' M.transpose)
  have hA : ∀ (w : Vec (Module.finrank ℂ V)) i, A w i = ∑ j, M j i * w j := by
    intro w i
    simp [A, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have hD : ∀ i, ((Dlin hV (b i) : V) : DiskFn) = ∑ j, M j i • (b j : DiskFn) := by
    intro i
    have e := congrArg Subtype.val (b.sum_repr (Dlin hV (b i)))
    rw [Submodule.coe_sum] at e
    rw [← e]
    apply Finset.sum_congr rfl
    intro j _
    rw [Submodule.coe_smul]
    simp only [M, LinearMap.toMatrix_apply]
  let F : ℂ → Vec (Module.finrank ℂ V) := fun z i => value (b i : DiskFn) z
  have hF : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt F (A (F z)) z := by
    intro z hz
    apply hasDerivAt_pi.2
    intro i
    have h1 := Dlin_spec hV (b i) z hz
    have e : value ((Dlin hV (b i) : V) : DiskFn) z = A (F z) i := by
      rw [hA, hD i, value_mem _ z (Metric.ball_subset_closedBall hz)]
      simp [F, value_mem _ z (Metric.ball_subset_closedBall hz), Finset.sum_apply]
    rw [e] at h1
    exact h1
  let v := F 0
  let G : ℂ → Vec (Module.finrank ℂ V) := fun z => NormedSpace.exp (z • (-A)) (F z)
  have hG : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt G 0 z := by
    intro z hz
    have he := hasDerivAt_exp_smul_const' (-A) z
    have h2 := he.clm_apply (hF z hz)
    have hcomm : (-A) * NormedSpace.exp (z • (-A)) = NormedSpace.exp (z • (-A)) * (-A) :=
      (hasDerivAt_exp_smul_const' (-A) z).unique (hasDerivAt_exp_smul_const (-A) z)
    have e : ((-A) * NormedSpace.exp (z • (-A))) (F z) +
        NormedSpace.exp (z • (-A)) (A (F z)) = 0 := by
      rw [hcomm]
      show NormedSpace.exp (z • (-A)) (-(A (F z))) + NormedSpace.exp (z • (-A)) (A (F z)) = 0
      rw [map_neg, neg_add_cancel]
    rw [e] at h2
    exact h2
  have hconst : ∀ z ∈ Metric.ball (0 : ℂ) 1, G z = G 0 := by
    intro z hz
    exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
      (fun x hx => (hG x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hG x hx).deriv) hz (Metric.mem_ball_self one_pos)
  have hz0 : ∀ B : Vec (Module.finrank ℂ V) →L[ℂ] Vec (Module.finrank ℂ V),
      NormedSpace.exp ((0 : ℂ) • B) = 1 := by
    intro B
    have h : (0 : ℂ) • B = 0 := zero_smul ℂ B
    rw [h, NormedSpace.exp_zero]
  have hG0 : G 0 = v := by
    show NormedSpace.exp ((0 : ℂ) • (-A)) (F 0) = F 0
    rw [hz0]
    rfl
  have hK : ∀ z : ℂ, NormedSpace.exp (z • A) * NormedSpace.exp (z • (-A)) = 1 := by
    have hKd : ∀ z : ℂ, HasDerivAt
        (fun u : ℂ => NormedSpace.exp (u • A) * NormedSpace.exp (u • (-A))) 0 z := by
      intro z
      have h3 := (hasDerivAt_exp_smul_const A z).mul (hasDerivAt_exp_smul_const' (-A) z)
      have e : NormedSpace.exp (z • A) * A * NormedSpace.exp (z • (-A)) +
          NormedSpace.exp (z • A) * ((-A) * NormedSpace.exp (z • (-A))) = 0 := by
        ext1 w
        show NormedSpace.exp (z • A) (A (NormedSpace.exp (z • (-A)) w)) +
          NormedSpace.exp (z • A) (-(A (NormedSpace.exp (z • (-A)) w))) = 0
        rw [map_neg, add_neg_cancel]
      rw [e] at h3
      exact h3
    intro z
    have := is_const_of_deriv_eq_zero (fun x => (hKd x).differentiableAt)
      (fun x => (hKd x).deriv) z 0
    rw [this, hz0, hz0, mul_one]
  have hFz : ∀ z ∈ Metric.ball (0 : ℂ) 1, F z = NormedSpace.exp (z • A) v := by
    intro z hz
    rw [← hG0, ← hconst z hz]
    show F z = (NormedSpace.exp (z • A) * NormedSpace.exp (z • (-A))) (F z)
    rw [hK z]
    rfl
  have hb : ∀ i, (b i : DiskFn) = coordinate A v i := by
    intro i
    apply ext_ball
    intro z hz
    rw [value_coord A v i z (Metric.ball_subset_closedBall hz), ← hFz z hz]
  refine ⟨Module.finrank ℂ V, A, v, ?_⟩
  calc V = Submodule.map V.subtype ⊤ := (Submodule.map_subtype_top V).symm
    _ = Submodule.map V.subtype (Submodule.span ℂ (Set.range b)) := by rw [b.span_eq]
    _ = Submodule.span ℂ (V.subtype '' Set.range b) := Submodule.map_span _ _
    _ = Submodule.span ℂ (Set.range (coordinate A v)) := by
        rw [← Set.range_comp]
        congr 2
        funext i
        exact hb i

lemma const_of_alg (V : Submodule ℂ DiskFn) (hV : Invariant V) (hc : IsClosed (V : Set DiskFn))
    (hmul : ∀ f ∈ V, ∀ g ∈ V, f * g ∈ V) (f : DiskFn) (hf : f ∈ V) :
    ∃ c : ℂ, ∀ z : Disk, f z = c := by
  have := findim hV hc
  have hpow : ∀ k : ℕ, f ^ (k + 1) ∈ V := by
    intro k
    induction k with
    | zero => simpa using hf
    | succ k ih => rw [pow_succ]; exact hmul _ ih _ hf
  let w : Fin (Module.finrank ℂ V + 1) → V := fun k => ⟨f ^ (k.val + 1), hpow k⟩
  have hnli : ¬ LinearIndependent ℂ w := by
    intro h
    have := h.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨c, hc0, k0, hk0⟩ := Fintype.not_linearIndependent_iff.1 hnli
  let q : Polynomial ℂ :=
    ∑ k : Fin (Module.finrank ℂ V + 1), Polynomial.C (c k) * Polynomial.X ^ (k.val + 1)
  have hq0 : q ≠ 0 := by
    intro h
    have := congrArg (fun p => Polynomial.coeff p (k0.val + 1)) h
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single k0] at this
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl] at this
      exact hk0 this
    · intro b _ hb
      rw [Polynomial.coeff_C_mul_X_pow, if_neg]
      intro h'
      apply hb
      ext
      omega
    · simp
  have hroot : ∀ z : Disk, f z ∈ q.roots.toFinset := by
    intro z
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq0, Polynomial.IsRoot.def]
    have := congrArg (fun g : V => (g : DiskFn) z) hc0
    simp only [w, q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] at this ⊢
    simpa [Submodule.coe_sum, ContinuousMap.coe_sum, Finset.sum_apply] using this
  have : PreconnectedSpace Disk :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  let fT : Disk → q.roots.toFinset := fun z => ⟨f z, hroot z⟩
  have hfT : Continuous fT := f.continuous.subtype_mk _
  let z0 : Disk := ⟨0, by simp⟩
  refine ⟨f z0, fun z => ?_⟩
  have := PreconnectedSpace.constant this hfT (x := z) (y := z0)
  exact congrArg Subtype.val this

end OMA.P328521

theorem OMA.solution : type_of% @OMA.S_mo_328521.main := by
  intro V hc
  refine ⟨⟨fun hV => OMA.P328521.structure_thm V hV hc, ?_⟩,
    fun hV => ⟨⟨OMA.P328521.Dlin hV, OMA.P328521.Dlin_cont hV hc⟩, OMA.P328521.Dlin_spec hV⟩,
    fun hV hmul f hf => OMA.P328521.const_of_alg V hV hc hmul f hf⟩
  rintro ⟨n, A, v, rfl⟩
  exact OMA.P328521.span_invariant A v
