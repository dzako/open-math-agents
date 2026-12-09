import OMAStatements.S_mo_312158
import Mathlib

/-!
# Proof of MathOverflow 312158: Continuous cohomology of a profinite group is not a delta functor

Credit: @Andyi955

We construct an explicit Hausdorff counterexample with profinite group `G = Multiplicative ℤ_[2]`
acting trivially on the short exact sequence of Hausdorff topological abelian groups
`0 -> ℚ -> M -> ℤ_[2] -> 0`, where:
- `ℚ` carries the subspace topology from `ℝ`,
- `f : ℤ_[2] ->+ ℝ` is an additive homomorphism with `f 1 = Real.sqrt 2`,
- `M = { (x, y) ∈ ℝ × ℤ_[2] | x - f y ∈ ℚ }` carries the subspace topology from `ℝ × ℤ_[2]`,
- `i : ℚ -> M` sends `q |-> (q, 0)` and `p : M -> ℤ_[2]` sends `(x, y) |-> y`.

Because `ℚ` is dense in `ℝ`, `p` is an open continuous surjection and hence a topological
quotient map. Every continuous homomorphism `ℤ_[2] -> ℝ` vanishes (as `ℤ_[2]` is compact and `ℝ`
has no nontrivial compact subgroup), so `id : ℤ_[2] -> ℤ_[2]` does not lie in the image of
`p_* : H^1_cont(G, M) -> H^1_cont(G, ℤ_[2])`. On the other hand, using the Baire Category Theorem
on `ℤ_[2] × ℤ_[2]` and finite averaging over `ℤ_[2] / 2^N ℤ_[2]`, we prove `H^2_cont(G, ℚ) = 0`.
Therefore no connecting homomorphism `δ^1 : H^1_cont(G, ℤ_[2]) -> H^2_cont(G, ℚ)` can make
`H^1_cont(G, M) -> H^1_cont(G, ℤ_[2]) -> H^2_cont(G, ℚ)` exact.
-/

namespace MO312158

open OMA.S_mo_312158 Topology

noncomputable section

private local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- `ℤ_[2]` is totally disconnected because its metric is ultrametric (balls are clopen). -/
private lemma totallyDisconnectedSpace_padicInt2 : TotallyDisconnectedSpace ℤ_[2] := by
  constructor
  intro s _ hs x hx y hy
  by_contra hxy
  set r : ℝ := dist x y
  have hr : 0 < r := dist_pos.mpr hxy
  have hopen : IsOpen (Metric.ball x r) := Metric.isOpen_ball
  have hclosed : IsClosed (Metric.ball x r) := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro z hz
    refine ⟨r, hr, ?_⟩
    intro w hw hwx
    have hzx : r ≤ dist x z := by
      simpa [Metric.mem_ball, not_lt, dist_comm] using hz
    have hzw : dist w z < r := by
      simpa [Metric.mem_ball, dist_comm] using hw
    have hwx' : dist x w < r := by
      simpa [Metric.mem_ball, dist_comm] using hwx
    have htri : dist x z ≤ max (dist x w) (dist w z) :=
      IsUltrametricDist.dist_triangle_max x w z
    exact not_lt_of_ge hzx (lt_of_le_of_lt htri (max_lt hwx' hzw))
  have hsub : s ⊆ Metric.ball x r ∪ (Metric.ball x r)ᶜ := fun _ _ => em _
  have hne1 : (s ∩ Metric.ball x r).Nonempty := ⟨x, hx, Metric.mem_ball_self hr⟩
  have hne2 : (s ∩ (Metric.ball x r)ᶜ).Nonempty := ⟨y, hy, by simp [Metric.mem_ball, r, dist_comm]⟩
  have hinter := hs (Metric.ball x r) (Metric.ball x r)ᶜ hopen hclosed.isOpen_compl hsub hne1 hne2
  rcases hinter with ⟨z, _, hz1, hz2⟩
  exact hz2 hz1

/-- Multiplicative wrapper of `ℤ_[2]` carrying the `2`-adic topology. -/
private abbrev GCarrier : Type := Multiplicative ℤ_[2]

private local instance instTopGCarrier : TopologicalSpace GCarrier :=
  inferInstanceAs (TopologicalSpace ℤ_[2])

private local instance instIsTopGroupGCarrier : IsTopologicalGroup GCarrier :=
  { continuous_mul := continuous_add (M := ℤ_[2])
    continuous_inv := continuous_neg (G := ℤ_[2]) }

private local instance instCompactGCarrier : CompactSpace GCarrier :=
  inferInstanceAs (CompactSpace ℤ_[2])

private local instance instT2GCarrier : T2Space GCarrier :=
  inferInstanceAs (T2Space ℤ_[2])

private local instance instTotDiscGCarrier : TotallyDisconnectedSpace GCarrier :=
  totallyDisconnectedSpace_padicInt2

private def GProfinite : ProfiniteGrp.{0} := ProfiniteGrp.of GCarrier

/-- Trivial `G`-action on any additive commutative group. -/
private abbrev trivialDistribMulAction {G M : Type*} [Monoid G] [AddCommMonoid M] :
    DistribMulAction G M where
  smul _ m := m
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

private lemma trivialContinuousSMul {G M : Type*} [Monoid G] [AddCommMonoid M]
    [TopologicalSpace G] [TopologicalSpace M] :
    @ContinuousSMul G M (trivialDistribMulAction (G := G) (M := M)).toSMul _ _ :=
  @ContinuousSMul.mk G M (trivialDistribMulAction (G := G) (M := M)).toSMul _ _ continuous_snd

/-- There exists an additive group homomorphism `f : ℤ_[2] ->+ ℝ` sending `1 |-> Real.sqrt 2`. -/
private lemma exists_addHom_sqrt2 : ∃ f : ℤ_[2] →+ ℝ, f 1 = Real.sqrt 2 := by
  let L : ℚ →ₗ[ℚ] ℚ_[2] := LinearMap.toSpanSingleton ℚ ℚ_[2] (1 : ℚ_[2])
  have hLinj : Function.Injective L := by
    intro q₁ q₂ hq
    have h0 : L (q₁ - q₂) = 0 := by rw [map_sub, hq, sub_self]
    have h1 : (q₁ - q₂) • (1 : ℚ_[2]) = 0 := h0
    rw [smul_eq_zero] at h1
    rcases h1 with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h one_ne_zero
  let e : ℚ ≃ₗ[ℚ] LinearMap.range L := LinearEquiv.ofInjective L hLinj
  let g : LinearMap.range L →ₗ[ℚ] ℝ :=
    (LinearMap.toSpanSingleton ℚ ℝ (Real.sqrt 2)).comp e.symm.toLinearMap
  obtain ⟨F, hF⟩ := LinearMap.exists_extend g
  let coeAdd : ℤ_[2] →+ ℚ_[2] := (algebraMap ℤ_[2] ℚ_[2]).toAddMonoidHom
  refine ⟨F.toAddMonoidHom.comp coeAdd, ?_⟩
  have hmem : (1 : ℚ_[2]) ∈ LinearMap.range L := ⟨1, by simp [L]⟩
  have h1 : F 1 = g ⟨1, hmem⟩ := LinearMap.congr_fun hF ⟨1, hmem⟩
  have he : e 1 = ⟨1, hmem⟩ := by
    ext
    simp [e, L]
  have hesymm : e.symm ⟨1, hmem⟩ = 1 := by
    rw [← he, LinearEquiv.symm_apply_apply]
  change F (algebraMap ℤ_[2] ℚ_[2] 1) = Real.sqrt 2
  rw [map_one, h1]
  simp [g, hesymm]

/-- Any continuous additive homomorphism from a compact topological additive group to `ℝ` is zero. -/
private lemma continuous_addHom_to_real_eq_zero {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    [CompactSpace A] (h : A →+ ℝ) (hcont : Continuous h) : ∀ a : A, h a = 0 := by
  have hcomp : IsCompact (Set.range h) := by
    rw [← Set.image_univ]
    exact isCompact_univ.image hcont
  obtain ⟨C, hC⟩ := hcomp.isBounded.subset_closedBall (0 : ℝ)
  intro a
  by_contra ha
  have hpos : 0 < |h a| := abs_pos.mpr ha
  obtain ⟨n, hn⟩ := exists_nat_gt (C / |h a|)
  have hmem : h (n • a) ∈ Metric.closedBall (0 : ℝ) C := hC ⟨n • a, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, map_nsmul, nsmul_eq_mul, abs_mul,
    Nat.abs_cast] at hmem
  have hlt : C < (n : ℝ) * |h a| := (div_lt_iff₀ hpos).mp hn
  exact not_lt_of_ge hmem hlt

/-- The open compact subgroup `U N = ker(PadicInt.toZModPow N)` of `ℤ_[2]`. -/
private def openSub (N : ℕ) : AddSubgroup ℤ_[2] :=
  (PadicInt.toZModPow (p := 2) N).toAddMonoidHom.ker

private lemma mem_openSub_iff_norm_le (N : ℕ) (x : ℤ_[2]) :
    x ∈ openSub N ↔ ‖x‖ ≤ (2 : ℝ) ^ (-(N : ℤ)) := by
  change x ∈ RingHom.ker (PadicInt.toZModPow (p := 2) N) ↔ _
  rw [PadicInt.ker_toZModPow]
  simpa using (PadicInt.norm_le_pow_iff_mem_span_pow x N).symm

private lemma isOpen_openSub (N : ℕ) : IsOpen (openSub N : Set ℤ_[2]) := by
  rw [Metric.isOpen_iff]
  intro x hx
  have hr : (0 : ℝ) < (2 : ℝ) ^ (-(N : ℤ)) := by positivity
  refine ⟨(2 : ℝ) ^ (-(N : ℤ)), hr, ?_⟩
  intro y hy
  rw [SetLike.mem_coe, mem_openSub_iff_norm_le]
  have hx' : dist x 0 ≤ (2 : ℝ) ^ (-(N : ℤ)) := by
    simpa [dist_eq_norm] using (mem_openSub_iff_norm_le N x).mp hx
  have hyx : dist y x < (2 : ℝ) ^ (-(N : ℤ)) := by
    simpa [Metric.mem_ball] using hy
  have htri : dist y 0 ≤ max (dist y x) (dist x 0) :=
    IsUltrametricDist.dist_triangle_max y x 0
  have hle : dist y 0 ≤ (2 : ℝ) ^ (-(N : ℤ)) := le_trans htri (max_le hyx.le hx')
  simpa [dist_eq_norm] using hle

private lemma isClosed_openSub (N : ℕ) : IsClosed (openSub N : Set ℤ_[2]) :=
  (openSub N).isClosed_of_isOpen (isOpen_openSub N)

private lemma compactSpace_openSub (N : ℕ) : CompactSpace (openSub N) :=
  isCompact_iff_compactSpace.mp (isClosed_openSub N).isCompact

private lemma continuous_toZModPow (N : ℕ) :
    Continuous (PadicInt.toZModPow (p := 2) N) := by
  rw [continuous_discrete_rng]
  intro y
  rw [Metric.isOpen_iff]
  intro x hx
  have hr : (0 : ℝ) < (2 : ℝ) ^ (-(N : ℤ)) := by positivity
  refine ⟨(2 : ℝ) ^ (-(N : ℤ)), hr, ?_⟩
  intro z hz
  have hzx : z - x ∈ openSub N := by
    rw [mem_openSub_iff_norm_le]
    have : ‖z - x‖ < (2 : ℝ) ^ (-(N : ℤ)) := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    exact this.le
  have hzero : PadicInt.toZModPow (p := 2) N (z - x) = 0 := hzx
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero.trans hx

/-- Canonical coset representative in `{0, ..., 2^N - 1} ⊆ ℤ_[2]`. -/
private def cosetRep (N : ℕ) (g : ℤ_[2]) : ℤ_[2] :=
  ((PadicInt.toZModPow (p := 2) N g).val : ℤ_[2])

/-- Remainder `g - cosetRep N g ∈ openSub N`. -/
private def cosetRem (N : ℕ) (g : ℤ_[2]) : ℤ_[2] :=
  g - cosetRep N g

private lemma continuous_cosetRep (N : ℕ) : Continuous (cosetRep N) := by
  have h1 : Continuous (fun a : ZMod (2 ^ N) => (a.val : ℤ_[2])) := continuous_of_discreteTopology
  exact h1.comp (continuous_toZModPow N)

private lemma continuous_cosetRem (N : ℕ) : Continuous (cosetRem N) :=
  continuous_id.sub (continuous_cosetRep N)

private lemma cosetRem_mem (N : ℕ) (g : ℤ_[2]) : cosetRem N g ∈ openSub N := by
  change PadicInt.toZModPow (p := 2) N (g - ((PadicInt.toZModPow (p := 2) N g).val : ℤ_[2])) = 0
  rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]

private lemma cosetRep_add_rem (N : ℕ) (g : ℤ_[2]) : cosetRep N g + cosetRem N g = g := by
  unfold cosetRem
  abel

private lemma cosetRep_of_mem {N : ℕ} {v : ℤ_[2]} (hv : v ∈ openSub N) : cosetRep N v = 0 := by
  unfold cosetRep
  have hv0 : PadicInt.toZModPow (p := 2) N v = 0 := hv
  rw [hv0, ZMod.val_zero, Nat.cast_zero]

private lemma cosetRem_of_mem {N : ℕ} {v : ℤ_[2]} (hv : v ∈ openSub N) : cosetRem N v = v := by
  unfold cosetRem
  rw [cosetRep_of_mem hv, sub_zero]

private lemma cosetRep_add_mem {N : ℕ} (g : ℤ_[2]) {v : ℤ_[2]} (hv : v ∈ openSub N) :
    cosetRep N (g + v) = cosetRep N g := by
  unfold cosetRep
  have hv0 : PadicInt.toZModPow (p := 2) N v = 0 := hv
  rw [map_add, hv0, add_zero]

private lemma cosetRem_add_mem {N : ℕ} (g : ℤ_[2]) {v : ℤ_[2]} (hv : v ∈ openSub N) :
    cosetRem N (g + v) = cosetRem N g + v := by
  unfold cosetRem
  rw [cosetRep_add_mem g hv]
  abel

/-- Vanishing of continuous 2-cocycles on `ℤ_[2]` with values in `ℚ` (with the `ℝ`-subspace
topology). -/
private lemma exists_coboundary_rat (c : ℤ_[2] × ℤ_[2] → ℚ) (hc : Continuous c)
    (hcoc : ∀ x y z : ℤ_[2], c (y, z) - c (x + y, z) + c (x, y + z) - c (x, y) = 0) :
    ∃ b : ℤ_[2] → ℚ, Continuous b ∧ ∀ x y : ℤ_[2], b y - b (x + y) + b x = c (x, y) := by
  have hc0z : ∀ z : ℤ_[2], c (0, z) = c (0, 0) := by
    intro z
    have h := hcoc 0 0 z
    simp only [zero_add] at h
    linarith
  -- Step 1: Apply Baire Category Theorem on the compact Hausdorff space `ℤ_[2] × ℤ_[2]`.
  have hex_int : ∃ q₀ : ℚ, (interior (c ⁻¹' {q₀})).Nonempty := by
    by_contra hnone
    push Not at hnone
    have hopen : ∀ q : ℚ, IsOpen (c ⁻¹' {q})ᶜ := fun q =>
      (isClosed_singleton.preimage hc).isOpen_compl
    have hdense : ∀ q : ℚ, Dense (c ⁻¹' {q})ᶜ := fun q => by
      rw [dense_iff_closure_eq, closure_compl, hnone q, Set.compl_empty]
    have hinter_dense : Dense (⋂ q : ℚ, (c ⁻¹' {q})ᶜ) :=
      dense_iInter_of_isOpen hopen hdense
    obtain ⟨p, hp⟩ := hinter_dense.nonempty
    exact (Set.mem_iInter.mp hp (c p)) rfl
  obtain ⟨q₀, ⟨⟨x₀, y₀⟩, hxy₀⟩⟩ := hex_int
  -- Step 2: Find an open subgroup `openSub N` such that `c` is constant `q₀` on `(x₀ + U) × (y₀ + U)`.
  have hnhds : c ⁻¹' {q₀} ∈ nhds (x₀, y₀) := mem_interior_iff_mem_nhds.mp hxy₀
  rw [Metric.mem_nhds_iff] at hnhds
  obtain ⟨ε, hε, hball⟩ := hnhds
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (2 : ℝ) ^ (-(N : ℤ)) < ε := by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨N, ?_⟩
    simpa [zpow_neg, zpow_natCast, one_div, inv_pow] using hN
  have hconst : ∀ u v : ℤ_[2], u ∈ openSub N → v ∈ openSub N → c (x₀ + u, y₀ + v) = q₀ := by
    intro u v hu hv
    have hu' : ‖u‖ ≤ (2 : ℝ) ^ (-(N : ℤ)) := (mem_openSub_iff_norm_le N u).mp hu
    have hv' : ‖v‖ ≤ (2 : ℝ) ^ (-(N : ℤ)) := (mem_openSub_iff_norm_le N v).mp hv
    have hdist : dist (x₀ + u, y₀ + v) (x₀, y₀) < ε := by
      rw [Prod.dist_eq]
      have h1 : dist (x₀ + u) x₀ < ε := by
        rw [dist_eq_norm, add_sub_cancel_left]
        exact lt_of_le_of_lt hu' hN
      have h2 : dist (y₀ + v) y₀ < ε := by
        rw [dist_eq_norm, add_sub_cancel_left]
        exact lt_of_le_of_lt hv' hN
      exact max_lt h1 h2
    exact hball hdist
  -- Step 3: `c` is a coboundary `d f₀` on `openSub N × openSub N`.
  let f₀ : ℤ_[2] → ℚ := fun u => c (x₀, u)
  have hf₀_cont : Continuous f₀ := hc.comp (continuous_const.prodMk continuous_id)
  have hc_uv : ∀ u v : ℤ_[2], u ∈ openSub N → v ∈ openSub N →
      f₀ v - f₀ (u + v) + f₀ u = c (u, v) := by
    intro u v hu hv
    have hstep : ∀ a b : ℤ_[2], a ∈ openSub N → b ∈ openSub N → c (a, y₀ + b) = f₀ a := by
      intro a b ha hb
      have h1 := hcoc x₀ a (y₀ + b)
      have h2 : c (x₀ + a, y₀ + b) = q₀ := hconst a b ha hb
      have h3 : c (x₀, a + (y₀ + b)) = q₀ := by
        have hab : a + b ∈ openSub N := (openSub N).add_mem ha hb
        have heq : a + (y₀ + b) = y₀ + (a + b) := by abel
        rw [heq]
        simpa [add_zero] using hconst 0 (a + b) (openSub N).zero_mem hab
      dsimp [f₀]
      linarith
    have h1 := hcoc u v y₀
    have h2 : c (v, y₀) = f₀ v := by simpa [add_zero] using hstep v 0 hv (openSub N).zero_mem
    have h3 : c (u + v, y₀) = f₀ (u + v) := by
      simpa [add_zero] using hstep (u + v) 0 ((openSub N).add_mem hu hv) (openSub N).zero_mem
    have h4 : c (u, v + y₀) = f₀ u := by
      rw [add_comm v y₀]
      exact hstep u v hu hv
    linarith
  -- Step 4: First coboundary shift `b₁` killing `c'(g, v)` for all `v ∈ openSub N`.
  let b₁ : ℤ_[2] → ℚ := fun g => f₀ (cosetRem N g) - c (cosetRep N g, cosetRem N g) + c (0, 0)
  have hb₁_cont : Continuous b₁ :=
    ((hf₀_cont.comp (continuous_cosetRem N)).sub
      (hc.comp ((continuous_cosetRep N).prodMk (continuous_cosetRem N)))).add continuous_const
  let c' : ℤ_[2] × ℤ_[2] → ℚ := fun p => c p - (b₁ p.2 - b₁ (p.1 + p.2) + b₁ p.1)
  have hc'_cont : Continuous c' :=
    hc.sub (((hb₁_cont.comp continuous_snd).sub
      (hb₁_cont.comp (continuous_fst.add continuous_snd))).add (hb₁_cont.comp continuous_fst))
  have hc'_coc : ∀ x y z : ℤ_[2],
      c' (y, z) - c' (x + y, z) + c' (x, y + z) - c' (x, y) = 0 := by
    intro x y z
    have h := hcoc x y z
    dsimp [c']
    have hassoc : x + y + z = x + (y + z) := add_assoc x y z
    rw [hassoc]
    linarith
  have hc'_right_zero : ∀ g v : ℤ_[2], v ∈ openSub N → c' (g, v) = 0 := by
    intro g v hv
    set rg := cosetRep N g
    set ug := cosetRem N g
    have hug : ug ∈ openSub N := cosetRem_mem N g
    have hbv : b₁ v = f₀ v := by
      dsimp [b₁]
      rw [cosetRep_of_mem hv, cosetRem_of_mem hv, hc0z v]
      ring
    have hbgv : b₁ (g + v) = f₀ (ug + v) - c (rg, ug + v) + c (0, 0) := by
      dsimp [b₁, rg, ug]
      rw [cosetRep_add_mem g hv, cosetRem_add_mem g hv]
    have hbg : b₁ g = f₀ ug - c (rg, ug) + c (0, 0) := rfl
    have h1 := hc_uv ug v hug hv
    have h2 := hcoc rg ug v
    have hrgug : rg + ug = g := cosetRep_add_rem N g
    rw [hrgug] at h2
    dsimp [c']
    rw [hbv, hbgv, hbg]
    linarith
  -- Step 5: `c'` is `openSub N`-invariant in both variables.
  have hc'_inv_right : ∀ x y v : ℤ_[2], v ∈ openSub N → c' (x, y + v) = c' (x, y) := by
    intro x y v hv
    have h := hc'_coc x y v
    rw [hc'_right_zero y v hv, hc'_right_zero (x + y) v hv] at h
    linarith
  have hc'_left_zero : ∀ u y : ℤ_[2], u ∈ openSub N → c' (u, y) = 0 := by
    intro u y hu
    let : CompactSpace (openSub N) := compactSpace_openSub N
    let hom : openSub N →+ ℝ :=
      { toFun := fun w => (c' (w.1, y) : ℝ)
        map_zero' := by
          have h0 : c' (0, 0) = 0 := hc'_right_zero 0 0 (openSub N).zero_mem
          have h := hc'_coc 0 0 y
          simp only [zero_add] at h
          have : c' (0, y) = 0 := by linarith
          simp [this]
        map_add' := fun w₁ w₂ => by
          have h := hc'_coc w₁.1 w₂.1 y
          have h1 : c' (w₁.1, w₂.1 + y) = c' (w₁.1, y) := by
            rw [add_comm w₂.1 y]
            exact hc'_inv_right w₁.1 y w₂.1 w₂.2
          have h2 : c' (w₁.1, w₂.1) = 0 := hc'_right_zero w₁.1 w₂.1 w₂.2
          have heq : c' (w₁.1 + w₂.1, y) = c' (w₁.1, y) + c' (w₂.1, y) := by linarith
          change (c' (w₁.1 + w₂.1, y) : ℝ) = (c' (w₁.1, y) : ℝ) + (c' (w₂.1, y) : ℝ)
          exact_mod_cast heq }
    have hcont_hom : Continuous hom :=
      Rat.isDenseEmbedding_coe_real.continuous.comp
        (hc'_cont.comp (continuous_subtype_val.prodMk continuous_const))
    have hzero : (c' (u, y) : ℝ) = 0 := continuous_addHom_to_real_eq_zero hom hcont_hom ⟨u, hu⟩
    exact_mod_cast hzero
  -- Step 6: Finite averaging over `ZMod (2^N)` solves `d b₂ = c'`.
  let b₂ : ℤ_[2] → ℚ := fun g =>
    ((2 ^ N : ℕ) : ℚ)⁻¹ * ∑ k : ZMod (2 ^ N), c' (g, (k.val : ℤ_[2]))
  have hb₂_cont : Continuous b₂ := by
    refine continuous_const.mul (continuous_finsetSum _ fun k _ => ?_)
    exact hc'_cont.comp (continuous_id.prodMk continuous_const)
  have hb₂_eq : ∀ x y : ℤ_[2], b₂ y - b₂ (x + y) + b₂ x = c' (x, y) := by
    intro x y
    have hsum_shift :
        ∑ k : ZMod (2 ^ N), c' (x, y + (k.val : ℤ_[2])) =
        ∑ k : ZMod (2 ^ N), c' (x, (k.val : ℤ_[2])) := by
      have hterm : ∀ k : ZMod (2 ^ N),
          c' (x, y + (k.val : ℤ_[2])) =
          c' (x, (((PadicInt.toZModPow (p := 2) N y + k).val : ℕ) : ℤ_[2])) := by
        intro k
        set m : ℤ_[2] := ((PadicInt.toZModPow (p := 2) N y + k).val : ℤ_[2])
        have hdiff : (y + (k.val : ℤ_[2])) - m ∈ openSub N := by
          change PadicInt.toZModPow (p := 2) N ((y + (k.val : ℤ_[2])) - m) = 0
          rw [map_sub, map_add, map_natCast, ZMod.natCast_zmod_val]
          change PadicInt.toZModPow (p := 2) N y + k -
            PadicInt.toZModPow (p := 2) N
              (((PadicInt.toZModPow (p := 2) N y + k).val : ℕ) : ℤ_[2]) = 0
          rw [map_natCast, ZMod.natCast_zmod_val, sub_self]
        have heq : y + (k.val : ℤ_[2]) = m + ((y + (k.val : ℤ_[2])) - m) := by abel
        rw [heq]
        exact hc'_inv_right x m _ hdiff
      simp_rw [hterm]
      exact Equiv.sum_comp (Equiv.addLeft (PadicInt.toZModPow (p := 2) N y))
        (fun k : ZMod (2 ^ N) => c' (x, (k.val : ℤ_[2])))
    have hsum_coc :
        ∑ k : ZMod (2 ^ N), c' (y, (k.val : ℤ_[2])) -
        ∑ k : ZMod (2 ^ N), c' (x + y, (k.val : ℤ_[2])) +
        ∑ k : ZMod (2 ^ N), c' (x, y + (k.val : ℤ_[2])) =
        ((2 ^ N : ℕ) : ℚ) * c' (x, y) := by
      have h1 :
          ∑ k : ZMod (2 ^ N),
            (c' (y, (k.val : ℤ_[2])) - c' (x + y, (k.val : ℤ_[2])) +
              c' (x, y + (k.val : ℤ_[2]))) =
          ∑ _k : ZMod (2 ^ N), c' (x, y) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have h := hc'_coc x y (k.val : ℤ_[2])
        linarith
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul] at h1
      exact h1
    rw [hsum_shift] at hsum_coc
    have hne : ((2 ^ N : ℕ) : ℚ) ≠ 0 := by positivity
    dsimp [b₂]
    calc
      ((2 ^ N : ℕ) : ℚ)⁻¹ * ∑ k : ZMod (2 ^ N), c' (y, (k.val : ℤ_[2])) -
          ((2 ^ N : ℕ) : ℚ)⁻¹ * ∑ k : ZMod (2 ^ N), c' (x + y, (k.val : ℤ_[2])) +
          ((2 ^ N : ℕ) : ℚ)⁻¹ * ∑ k : ZMod (2 ^ N), c' (x, (k.val : ℤ_[2]))
        = ((2 ^ N : ℕ) : ℚ)⁻¹ *
            (∑ k : ZMod (2 ^ N), c' (y, (k.val : ℤ_[2])) -
              ∑ k : ZMod (2 ^ N), c' (x + y, (k.val : ℤ_[2])) +
              ∑ k : ZMod (2 ^ N), c' (x, (k.val : ℤ_[2]))) := by ring
      _ = ((2 ^ N : ℕ) : ℚ)⁻¹ * (((2 ^ N : ℕ) : ℚ) * c' (x, y)) := by rw [hsum_coc]
      _ = c' (x, y) := inv_mul_cancel_left₀ hne _
  refine ⟨fun g => b₁ g + b₂ g, hb₁_cont.add hb₂_cont, ?_⟩
  intro x y
  have h2 := hb₂_eq x y
  dsimp [c'] at h2
  linarith

/-- Build the full counterexample witnessing `OMA.S_mo_312158.main`. -/
private theorem main_proof :
    ∃ (G : ProfiniteGrp.{0}) (M' M M'' : TopGModule G)
      (i : ContGModuleHom G M' M) (p : ContGModuleHom G M M''),
      T2Space M'.carrier ∧ T2Space M.carrier ∧ T2Space M''.carrier ∧
      IsShortExactTopGModule i p ∧ ¬ HasLongExactContCohomology i p := by
  obtain ⟨f, hf1⟩ := exists_addHom_sqrt2
  -- Define the middle topological abelian group `MSub = { (x, y) ∈ ℝ × ℤ_[2] | x - f y ∈ ℚ }`.
  let MSub : AddSubgroup (ℝ × ℤ_[2]) :=
    { carrier := { z : ℝ × ℤ_[2] | ∃ q : ℚ, z.1 - f z.2 = (q : ℝ) }
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩
        refine ⟨q₁ + q₂, ?_⟩
        change (x₁ + x₂) - f (y₁ + y₂) = ((q₁ + q₂ : ℚ) : ℝ)
        rw [map_add, Rat.cast_add]
        linarith
      neg_mem' := by
        rintro ⟨x, y⟩ ⟨q, hq⟩
        refine ⟨-q, ?_⟩
        change (-x) - f (-y) = ((-q : ℚ) : ℝ)
        rw [map_neg, Rat.cast_neg]
        linarith }
  let M' : TopGModule GProfinite :=
    { carrier := ℚ
      addCommGroup := inferInstance
      top := inferInstance
      isTopAddGroup := inferInstance
      action := trivialDistribMulAction
      contSMul := trivialContinuousSMul }
  let M : TopGModule GProfinite :=
    { carrier := MSub
      addCommGroup := inferInstance
      top := inferInstance
      isTopAddGroup := inferInstance
      action := trivialDistribMulAction
      contSMul := trivialContinuousSMul }
  let M'' : TopGModule GProfinite :=
    { carrier := ℤ_[2]
      addCommGroup := inferInstance
      top := inferInstance
      isTopAddGroup := inferInstance
      action := trivialDistribMulAction
      contSMul := trivialContinuousSMul }
  let iHom : M'.carrier →+ M.carrier :=
    { toFun := fun q => ⟨((q : ℝ), 0), ⟨q, by simp⟩⟩
      map_zero' := by
        apply Subtype.ext
        apply Prod.ext <;> simp
      map_add' := fun q₁ q₂ => by
        apply Subtype.ext
        apply Prod.ext
        · change (((q₁ + q₂ : ℚ) : ℝ)) = (q₁ : ℝ) + (q₂ : ℝ)
          exact Rat.cast_add q₁ q₂
        · change (0 : ℤ_[2]) = 0 + 0
          simp }
  let pHom : M.carrier →+ M''.carrier :=
    { toFun := fun z => z.1.2
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hi_cont : Continuous iHom := by
    refine Continuous.subtype_mk ?_ _
    exact Rat.isDenseEmbedding_coe_real.continuous.prodMk continuous_const
  have hp_cont : Continuous pHom := continuous_snd.comp continuous_subtype_val
  let i : ContGModuleHom GProfinite M' M :=
    { toAddMonoidHom := iHom
      continuous_toFun := hi_cont
      map_smul' := fun _ _ => rfl }
  let p : ContGModuleHom GProfinite M M'' :=
    { toAddMonoidHom := pHom
      continuous_toFun := hp_cont
      map_smul' := fun _ _ => rfl }
  refine ⟨GProfinite, M', M, M'', i, p, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · -- Prove `IsShortExactTopGModule i p`.
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- `Function.Injective i`
      intro q₁ q₂ h
      have h1 : (q₁ : ℝ) = (q₂ : ℝ) := congrArg (fun z : MSub => z.1.1) h
      exact_mod_cast h1
    · -- `Function.Surjective p`
      intro y
      exact ⟨⟨(f y, y), ⟨0, by simp⟩⟩, rfl⟩
    · -- `p.ker = i.range`
      ext ⟨⟨x, y⟩, ⟨q, hq⟩⟩
      simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, p, i, pHom, iHom,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      constructor
      · intro hy
        refine ⟨q, ?_⟩
        apply Subtype.ext
        apply Prod.ext
        · dsimp at hq
          rw [hy, map_zero, sub_zero] at hq
          exact hq.symm
        · exact hy.symm
      · rintro ⟨q', hq'⟩
        have h2 := congrArg (fun z : MSub => z.1.2) hq'
        exact h2.symm
    · -- `Topology.IsInducing i`
      have hcomp : Topology.IsInducing ((Subtype.val : MSub → ℝ × ℤ_[2]) ∘ i.toAddMonoidHom) := by
        have h1 : Topology.IsInducing ((↑) : ℚ → ℝ) := Rat.isDenseEmbedding_coe_real.isInducing
        have h2 : Topology.IsInducing (fun r : ℝ => (r, (0 : ℤ_[2]))) :=
          Topology.IsInducing.of_comp (continuous_id.prodMk continuous_const) continuous_fst
            Topology.IsInducing.id
        exact h2.comp h1
      exact (Topology.IsInducing.of_comp_iff Topology.IsInducing.subtypeVal).mp hcomp
    · -- `Topology.IsQuotientMap p`
      have hp_open : IsOpenMap p.toAddMonoidHom := by
        intro W hW
        rw [isOpen_induced_iff] at hW
        obtain ⟨U, hUopen, rfl⟩ := hW
        have himg : p.toAddMonoidHom '' (Subtype.val ⁻¹' U) = Prod.snd '' U := by
          ext y
          constructor
          · rintro ⟨⟨⟨x, y'⟩, _⟩, hmem, rfl⟩
            exact ⟨(x, y'), hmem, rfl⟩
          · rintro ⟨⟨x, y'⟩, hxy, rfl⟩
            let V : Set ℝ := { r : ℝ | (r + f y', y') ∈ U }
            have hVopen : IsOpen V :=
              hUopen.preimage ((continuous_id.add continuous_const).prodMk continuous_const)
            have hVne : V.Nonempty := ⟨x - f y', by simpa [V] using hxy⟩
            obtain ⟨q, hqV⟩ := Rat.denseRange_cast.exists_mem_open hVopen hVne
            refine ⟨⟨((q : ℝ) + f y', y'), ⟨q, by ring⟩⟩, hqV, rfl⟩
        rw [himg]
        exact isOpenMap_snd U hUopen
      have hp_surj : Function.Surjective p.toAddMonoidHom := fun y =>
        ⟨⟨(f y, y), ⟨0, by simp⟩⟩, rfl⟩
      exact hp_open.isQuotientMap hp_cont hp_surj
  · -- Prove `¬ HasLongExactContCohomology i p`.
    rintro ⟨δ, _, hexact⟩
    have hex1 := (hexact 1).2.1
    -- Step A: `H^2_cont(G, M')` is a subsingleton (every continuous 2-cocycle into `ℚ` is a coboundary).
    have hH2_zero : ∀ z : ContCohomology GProfinite M' 2, z = 0 := by
      intro z
      refine QuotientAddGroup.induction_on z fun c => ?_
      change QuotientAddGroup.mk c = 0
      rw [QuotientAddGroup.eq_zero_iff]
      let pack2 : ℤ_[2] × ℤ_[2] → (Fin 2 → GProfinite) := fun xy =>
        ![Multiplicative.ofAdd xy.1, Multiplicative.ofAdd xy.2]
      have hpack2_cont : Continuous pack2 := by
        refine continuous_pi fun j => ?_
        fin_cases j
        · exact continuous_fst
        · exact continuous_snd
      let c₂ : ℤ_[2] × ℤ_[2] → ℚ := fun xy => c.1 (pack2 xy)
      have hc₂_cont : Continuous c₂ := c.1.continuous.comp hpack2_cont
      have hc₂_coc : ∀ x y z : ℤ_[2],
          c₂ (y, z) - c₂ (x + y, z) + c₂ (x, y + z) - c₂ (x, y) = 0 := by
        intro x y z
        let g : Fin 3 → GProfinite :=
          ![Multiplicative.ofAdd x, Multiplicative.ofAdd y, Multiplicative.ofAdd z]
        have hg := congrArg (fun h : ContCochain GProfinite M' 3 => h g) c.2
        simp only [contCoboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ContinuousMap.coe_mk,
          ContinuousMap.coe_zero, Pi.zero_apply, Fin.sum_univ_two] at hg
        have hsucc : g ∘ Fin.succ = pack2 (y, z) := by
          ext j; fin_cases j <;> rfl
        have hcast : g ∘ Fin.castSucc = pack2 (x, y) := by
          ext j; fin_cases j <;> rfl
        have hmerge0 : faceMerge (0 : Fin 2) g = pack2 (x + y, z) := by
          ext j
          fin_cases j <;> rfl
        have hmerge1 : faceMerge (1 : Fin 2) g = pack2 (x, y + z) := by
          ext j
          fin_cases j <;> rfl
        rw [hsucc, hcast, hmerge0, hmerge1] at hg
        change c₂ (y, z) +
          (((-1 : ℤ) ^ (0 + 1)) • c₂ (x + y, z) + ((-1 : ℤ) ^ (1 + 1)) • c₂ (x, y + z)) +
          ((-1 : ℤ) ^ (2 + 1)) • c₂ (x, y) = 0 at hg
        norm_num at hg
        linarith
      obtain ⟨b, hb_cont, hbeq⟩ := exists_coboundary_rat c₂ hc₂_cont hc₂_coc
      let toZ2 : GProfinite → ℤ_[2] := fun x => Multiplicative.toAdd (show Multiplicative ℤ_[2] from x)
      let b₁ : ContCochain GProfinite M' 1 :=
        { toFun := fun g => b (toZ2 (g 0))
          continuous_toFun := hb_cont.comp (continuous_apply (0 : Fin 1)) }
      refine ⟨b₁, ?_⟩
      ext g
      have hge : g = pack2 (toZ2 (g 0), toZ2 (g 1)) := by
        ext j
        fin_cases j <;> rfl
      have h1 : (contCoboundary GProfinite M' 1 b₁) g =
          b (toZ2 (g 1)) - b (toZ2 (g 0) + toZ2 (g 1)) + b (toZ2 (g 0)) := by
        simp only [contCoboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ContinuousMap.coe_mk,
          Fin.sum_univ_one]
        have hf0 : faceMerge (0 : Fin 1) g 0 = g 0 * g 1 := by
          simp [faceMerge]
        have hpow1 : ((-1 : ℤ) ^ (0 + 1)) = -1 := by decide
        have hpow2 : ((-1 : ℤ) ^ (1 + 1)) = 1 := by decide
        change b (toZ2 (g 1)) +
          ((-1 : ℤ) ^ (0 + 1)) • b (toZ2 (faceMerge (0 : Fin 1) g 0)) +
          ((-1 : ℤ) ^ (1 + 1)) • b (toZ2 (g 0)) = _
        rw [hf0, hpow1, hpow2]
        change b (toZ2 (g 1)) + (-1 : ℤ) • b (toZ2 (g 0) + toZ2 (g 1)) + (1 : ℤ) • b (toZ2 (g 0)) = _
        simp only [neg_smul, one_zsmul]
        ring
      rw [h1, hbeq]
      dsimp [c₂]
      rw [← hge]
    -- Step B: Hence `δ 1 = 0`, so `contCohomologyMap p 1` must be surjective.
    have hker_top : (δ 1).ker = ⊤ := by
      ext z
      simp [AddMonoidHom.mem_ker, hH2_zero (δ 1 z)]
    have hrange_top : (contCohomologyMap p 1).range = ⊤ := hex1.trans hker_top
    -- Step C: Consider the identity 1-cocycle `idCocycle ∈ ContCocycle G M'' 1`.
    let toZ2 : GProfinite → ℤ_[2] := fun x => Multiplicative.toAdd (show Multiplicative ℤ_[2] from x)
    let idCochain : ContCochain GProfinite M'' 1 :=
      { toFun := fun g => toZ2 (g 0)
        continuous_toFun := continuous_apply (0 : Fin 1) }
    have hid_coc : idCochain ∈ ContCocycle GProfinite M'' 1 := by
      change contCoboundary GProfinite M'' 1 idCochain = 0
      ext g
      simp only [contCoboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ContinuousMap.coe_mk,
        ContinuousMap.coe_zero, Pi.zero_apply, Fin.sum_univ_one]
      have hf0 : faceMerge (0 : Fin 1) g 0 = g 0 * g 1 := by simp [faceMerge]
      have hpow1 : ((-1 : ℤ) ^ (0 + 1)) = -1 := by decide
      have hpow2 : ((-1 : ℤ) ^ (1 + 1)) = 1 := by decide
      change toZ2 (g 1) +
        ((-1 : ℤ) ^ (0 + 1)) • toZ2 (faceMerge (0 : Fin 1) g 0) +
        ((-1 : ℤ) ^ (1 + 1)) • toZ2 (g 0) = 0
      rw [hf0, hpow1, hpow2]
      change toZ2 (g 1) + (-1 : ℤ) • (toZ2 (g 0) + toZ2 (g 1)) + (1 : ℤ) • toZ2 (g 0) = 0
      simp only [neg_smul, one_zsmul]
      abel
    let target : ContCohomology GProfinite M'' 1 := QuotientAddGroup.mk ⟨idCochain, hid_coc⟩
    have hmem_range : target ∈ (contCohomologyMap p 1).range := by
      rw [hrange_top]
      trivial
    obtain ⟨w, hw⟩ := hmem_range
    refine QuotientAddGroup.induction_on w (fun ψ hψ => ?_) hw
    -- Step D: Because the `G`-action on `M''` is trivial, every 1-coboundary is 0, so `p ∘ ψ = id`.
    have hpψ_coc : contCochainMap p 1 ψ.1 ∈ ContCocycle GProfinite M'' 1 := by
      change contCoboundary GProfinite M'' 1 (contCochainMap p 1 ψ.1) = 0
      ext g
      have hψg : (contCoboundary GProfinite M 1 ψ.1) g = 0 :=
        congrArg (fun h : ContCochain GProfinite M 2 => h g) ψ.2
      have hcomm :
          (contCoboundary GProfinite M'' 1 (contCochainMap p 1 ψ.1)) g =
          p.toAddMonoidHom ((contCoboundary GProfinite M 1 ψ.1) g) := by
        simp only [contCoboundary, contCochainMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          ContinuousMap.coe_mk, map_add, map_sum, map_zsmul, p.map_smul']
      change (contCoboundary GProfinite M'' 1 (contCochainMap p 1 ψ.1)) g = 0
      rw [hcomm, hψg, map_zero]
    have hdiff_zero : -(contCochainMap p 1 ψ.1) + idCochain = 0 := by
      have hsub : -(contCochainMap p 1 ψ.1) + idCochain ∈ ContCoboundarySub GProfinite M'' 1 :=
        (QuotientAddGroup.eq (s := (ContCoboundarySub GProfinite M'' 1).comap
          (ContCocycle GProfinite M'' 1).subtype)).mp
          (show (QuotientAddGroup.mk ⟨contCochainMap p 1 ψ.1, hpψ_coc⟩ :
            (ContCocycle GProfinite M'' 1) ⧸
              ((ContCoboundarySub GProfinite M'' 1).comap
                (ContCocycle GProfinite M'' 1).subtype)) =
            QuotientAddGroup.mk ⟨idCochain, hid_coc⟩ from hψ)
      rcases hsub with ⟨u, hu⟩
      rw [← hu]
      ext g
      simp only [contCoboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ContinuousMap.coe_mk,
        ContinuousMap.coe_zero, Pi.zero_apply, Finset.univ_eq_empty, Finset.sum_empty]
      have hsucc_eq : g ∘ Fin.succ = g ∘ Fin.castSucc := by
        ext j
        exact j.elim0
      change u (g ∘ Fin.succ) + 0 + ((-1 : ℤ) ^ (0 + 1)) • u (g ∘ Fin.castSucc) = 0
      rw [hsucc_eq]
      simp
    let mkG : ℤ_[2] → GProfinite := fun x => Multiplicative.ofAdd x
    have hpψ : ∀ x : ℤ_[2], (ψ.1 (fun _ => mkG x)).1.2 = x := by
      intro x
      have h := congrArg (fun h : ContCochain GProfinite M'' 1 => h (fun _ => mkG x)) hdiff_zero
      change -(ψ.1 (fun _ => mkG x)).1.2 + x = 0 at h
      exact neg_add_eq_zero.mp h
    -- Step E: The first coordinate of `ψ` is a continuous homomorphism `ℤ_[2] ->+ ℝ`, hence 0.
    let hReal : ℤ_[2] →+ ℝ :=
      { toFun := fun x => (ψ.1 (fun _ => mkG x)).1.1
        map_zero' := by
          let g : Fin 2 → GProfinite := fun _ => mkG 0
          have hg := congrArg (fun h : ContCochain GProfinite M 2 => h g) ψ.2
          simp only [contCoboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ContinuousMap.coe_mk,
            ContinuousMap.coe_zero, Pi.zero_apply, Fin.sum_univ_one] at hg
          have h1 : g ∘ Fin.succ = fun _ => mkG 0 := by ext j; rfl
          have h2 : g ∘ Fin.castSucc = fun _ => mkG 0 := by ext j; rfl
          have h3 : faceMerge (0 : Fin 1) g = fun _ => mkG 0 := by
            ext j
            fin_cases j
            change mkG ((0 : ℤ_[2]) + 0) = mkG 0
            rw [add_zero]
          have h4 := congrArg (fun z : MSub => z.1.1) hg
          change (ψ.1 (g ∘ Fin.succ)).1.1 +
            ((-1 : ℤ) ^ (0 + 1)) • (ψ.1 (faceMerge (0 : Fin 1) g)).1.1 +
            ((-1 : ℤ) ^ (1 + 1)) • (ψ.1 (g ∘ Fin.castSucc)).1.1 = 0 at h4
          have hpow1 : ((-1 : ℤ) ^ (0 + 1)) = -1 := by decide
          have hpow2 : ((-1 : ℤ) ^ (1 + 1)) = 1 := by decide
          rw [h1, h2, h3, hpow1, hpow2] at h4
          simp only [neg_smul, one_zsmul] at h4
          linarith
        map_add' := fun x y => by
          let g : Fin 2 → GProfinite := ![mkG x, mkG y]
          have hg := congrArg (fun h : ContCochain GProfinite M 2 => h g) ψ.2
          simp only [contCoboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ContinuousMap.coe_mk,
            ContinuousMap.coe_zero, Pi.zero_apply, Fin.sum_univ_one] at hg
          have h1 : g ∘ Fin.succ = fun _ => mkG y := by
            ext j; fin_cases j; rfl
          have h2 : g ∘ Fin.castSucc = fun _ => mkG x := by
            ext j; fin_cases j; rfl
          have h3 : faceMerge (0 : Fin 1) g = fun _ => mkG (x + y) := by
            ext j
            fin_cases j
            rfl
          have h4 := congrArg (fun z : MSub => z.1.1) hg
          change (ψ.1 (g ∘ Fin.succ)).1.1 +
            ((-1 : ℤ) ^ (0 + 1)) • (ψ.1 (faceMerge (0 : Fin 1) g)).1.1 +
            ((-1 : ℤ) ^ (1 + 1)) • (ψ.1 (g ∘ Fin.castSucc)).1.1 = 0 at h4
          have hpow1 : ((-1 : ℤ) ^ (0 + 1)) = -1 := by decide
          have hpow2 : ((-1 : ℤ) ^ (1 + 1)) = 1 := by decide
          rw [h1, h2, h3, hpow1, hpow2] at h4
          simp only [neg_smul, one_zsmul] at h4
          linarith }
    have hhReal_cont : Continuous hReal := by
      have hpi : Continuous (fun x : ℤ_[2] => (fun _ : Fin 1 => mkG x)) :=
        continuous_pi fun _ => continuous_id
      exact continuous_fst.comp (continuous_subtype_val.comp (ψ.1.continuous.comp hpi))
    have hzero1 : hReal 1 = 0 := continuous_addHom_to_real_eq_zero hReal hhReal_cont 1
    -- Step F: Contradiction with irrationality of `Real.sqrt 2`.
    obtain ⟨q, hq⟩ := (ψ.1 (fun _ => mkG 1)).2
    have h1x : (ψ.1 (fun _ => mkG 1)).1.1 = 0 := hzero1
    have h1y : (ψ.1 (fun _ => mkG 1)).1.2 = 1 := hpψ 1
    change (ψ.1 (fun _ => mkG 1)).1.1 - f (ψ.1 (fun _ => mkG 1)).1.2 = (q : ℝ) at hq
    rw [h1x, h1y, hf1, zero_sub] at hq
    have hrat : ((-q : ℚ) : ℝ) = Real.sqrt 2 := by
      rw [Rat.cast_neg]
      linarith
    exact irrational_sqrt_two ⟨-q, hrat⟩

end

end MO312158

theorem OMA.solution : type_of% @OMA.S_mo_312158.main :=
  MO312158.main_proof
