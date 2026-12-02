import OMAStatements.S_mo_176435
import Mathlib

-- Problem: Positively invariant set
-- Upstream: statements/mo-176435.lean (declaration OMA.S_mo_176435.main)
-- Credit: @dzako

/-!
# Proof of `mo-176435` (Nagumo Characterization and Global Forward Well-Posedness on `S`)

We prove the complete positive-invariance characterization for the coupled `2n`-dimensional ODE
system on the simplex-box polytope
  `S = { x_i ∈ [0, 1], y_i ∈ [0, c_i] (i = 1, ..., n) : ∑_i (x_i + y_i) = 1 }`:
1. **Necessity (`IsPositivelyInvariant → IsSubtangential`)**: Since each `f_i, g_i` is `C¹`, the
   ODE vector field `V` on `ℝ^{2n}` is `C¹`. By the Picard–Lindelöf theorem for `C¹` vector fields,
   every initial state `(x₀, y₀) ∈ S` admits a local solution on `(-ε, ε)`. Positive invariance on
   `[0, ε/2]` forces the right-hand derivative of `∑_i (x_i + y_i)` at `t = 0` to vanish (which
   reduces to `∑_i (f_i + g_i) = 0` by off-diagonal exchange cancellation) and forces the boundary
   sign inequalities on active coordinate faces.
2. **Water-filling Euclidean projection onto `S`**: Identifying `(x, y)` with
   `z ∈ EuclideanSpace ℝ (Fin n ⊕ Fin n)`, for every `z` the continuous function
   `λ ↦ ∑_k clamp_{[0, u_k]}(z_k - λ)` attains the value `1` by the intermediate value theorem
   (`∑_k u_k = n + ∑_i c_i ≥ 1`). The resulting point `P(z) ∈ S` satisfies both the Hilbert
   variational inequality `⟪z - P(z), q - P(z)⟫ ≤ 0` for all `q ∈ S` (giving `1`-Lipschitzness of
   `P` and `C¹` differentiability of `Ψ(z) = (1/2) ‖z - P(z)‖²` with `∇Ψ(z) = z - P(z)`) and the
   normal-cone inequality `⟪z - P(z), V(P(z))⟫ ≤ 0` whenever `IsSubtangential` holds.
3. **Sufficiency (`IsSubtangential → IsPositivelyInvariant`)**: Along any classical trajectory
   `z(t)` on `[0, T]` starting in `S`, compactness gives a closed ball containing `z([0, T]) ∪ S`
   on which `V` is `L`-Lipschitz, whence `(d/dt) Ψ(z(t)) = ⟪z(t) - P(z(t)), V(z(t))⟫ ≤ 2 L Ψ(z(t))`.
   Grönwall's inequality forces `Ψ(z(t)) = 0`, i.e. `z(t) ∈ S`, for all `t ∈ [0, T]`.
4. **Global forward existence (`IsSubtangential → HasGlobalForwardSolutions`)**: The projected
   vector field `W(z) = V(P(z))` is globally Lipschitz and uniformly bounded on `ℝ^{2n}`, so
   Picard–Lindelöf and uniqueness glue local solutions on `[-(m+1), m+1]` into a global `C¹`
   trajectory `γ : ℝ → ℝ^{2n}`. On `[0, ∞)`, `(d/dt) Ψ(γ(t)) = ⟪γ(t) - P(γ(t)), V(P(γ(t)))⟫ ≤ 0`,
   so `γ(t) ∈ S` and `W(γ(t)) = V(γ(t))` for all `t ≥ 0`.
-/

namespace OMA.P_mo_176435

open Set Filter Topology
open scoped ContDiff NNReal

/-! ### Section 1: Euclidean state space and ODE vector field -/

private abbrev Idx (n : ℕ) : Type := Fin n ⊕ Fin n
private abbrev StateSpace (n : ℕ) : Type := EuclideanSpace ℝ (Idx n)

private def toX {n : ℕ} (z : StateSpace n) (i : Fin n) : ℝ := z.ofLp (Sum.inl i)
private def toY {n : ℕ} (z : StateSpace n) (i : Fin n) : ℝ := z.ofLp (Sum.inr i)

private noncomputable def ofXY {n : ℕ} (x y : Fin n → ℝ) : StateSpace n :=
  WithLp.toLp 2 (Sum.elim x y)

@[simp] private lemma toX_ofXY {n : ℕ} (x y : Fin n → ℝ) : toX (ofXY x y) = x := rfl
@[simp] private lemma toY_ofXY {n : ℕ} (x y : Fin n → ℝ) : toY (ofXY x y) = y := rfl
@[simp] private lemma ofXY_inl {n : ℕ} (x y : Fin n → ℝ) (i : Fin n) :
    (ofXY x y).ofLp (Sum.inl i) = x i := rfl
@[simp] private lemma ofXY_inr {n : ℕ} (x y : Fin n → ℝ) (i : Fin n) :
    (ofXY x y).ofLp (Sum.inr i) = y i := rfl

@[simp] private lemma ofXY_toX_toY {n : ℕ} (z : StateSpace n) : ofXY (toX z) (toY z) = z := by
  ext k
  rcases k with i | i <;> rfl

private def upperBound {n : ℕ} (c : Fin n → ℝ) : Idx n → ℝ :=
  Sum.elim (fun _ => (1 : ℝ)) c

private lemma upperBound_nonneg {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (k : Idx n) :
    0 ≤ upperBound c k := by
  rcases k with i | i
  · norm_num [upperBound]
  · exact hc i

private lemma one_le_sum_upperBound {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) :
    1 ≤ ∑ k : Idx n, upperBound c k := by
  rw [Fintype.sum_sum_type]
  simp only [upperBound, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hc' : (0 : ℝ) ≤ ∑ i : Fin n, c i := Finset.sum_nonneg (fun i _ => hc i)
  linarith

private def statePolytope {n : ℕ} (c : Fin n → ℝ) : Set (StateSpace n) :=
  {z | (∀ k : Idx n, 0 ≤ z.ofLp k ∧ z.ofLp k ≤ upperBound c k) ∧
       ∑ k : Idx n, z.ofLp k = 1}

private lemma mem_statePolytope_iff {n : ℕ} {c : Fin n → ℝ} {z : StateSpace n} :
    z ∈ statePolytope c ↔ OMA.S_mo_176435.InStateSet c (toX z) (toY z) := by
  simp only [statePolytope, Set.mem_ofPred_eq, OMA.S_mo_176435.InStateSet]
  constructor
  · rintro ⟨hb, hsum⟩
    refine ⟨fun i => ⟨hb (Sum.inl i), hb (Sum.inr i)⟩, ?_⟩
    rw [Fintype.sum_sum_type] at hsum
    rw [Finset.sum_add_distrib]
    exact hsum
  · rintro ⟨hb, hsum⟩
    refine ⟨?_, ?_⟩
    · rintro (i | i)
      · exact (hb i).1
      · exact (hb i).2
    · rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      exact hsum

private lemma ofXY_mem_statePolytope_iff {n : ℕ} {c : Fin n → ℝ} {x y : Fin n → ℝ} :
    ofXY x y ∈ statePolytope c ↔ OMA.S_mo_176435.InStateSet c x y := by
  simpa using (mem_statePolytope_iff (c := c) (z := ofXY x y))

private lemma sum_exchange_eq_zero {n : ℕ} (a : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    ∑ i : Fin n,
      (-(∑ j ∈ Finset.univ.erase i, a i j * x i) +
        (∑ j ∈ Finset.univ.erase i, a j i * x j)) = 0 := by
  have h1 : ∀ i : Fin n,
      -(∑ j ∈ Finset.univ.erase i, a i j * x i) +
        (∑ j ∈ Finset.univ.erase i, a j i * x j) =
      -(∑ j : Fin n, a i j * x i) + (∑ j : Fin n, a j i * x j) := by
    intro i
    have he1 := Finset.sum_erase_eq_sub (s := Finset.univ) (f := fun j => a i j * x i)
      (Finset.mem_univ i)
    have he2 := Finset.sum_erase_eq_sub (s := Finset.univ) (f := fun j => a j i * x j)
      (Finset.mem_univ i)
    rw [he1, he2]
    ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [Finset.sum_comm (f := fun i j => a j i * x j)]
  ring

private noncomputable def vecField {n : ℕ} (a b : Fin n → Fin n → ℝ)
    (f g : Fin n → ℝ × ℝ → ℝ) (z : StateSpace n) : StateSpace n :=
  ofXY (OMA.S_mo_176435.xRHS a f (toX z) (toY z))
    (OMA.S_mo_176435.yRHS b g (toX z) (toY z))

private lemma sum_vecField {n : ℕ} (a b : Fin n → Fin n → ℝ) (f g : Fin n → ℝ × ℝ → ℝ)
    (z : StateSpace n) :
    ∑ k : Idx n, (vecField a b f g z).ofLp k =
      ∑ i : Fin n, (f i (toX z i, toY z i) + g i (toX z i, toY z i)) := by
  rw [Fintype.sum_sum_type]
  change (∑ i : Fin n, OMA.S_mo_176435.xRHS a f (toX z) (toY z) i) +
    (∑ i : Fin n, OMA.S_mo_176435.yRHS b g (toX z) (toY z) i) = _
  unfold OMA.S_mo_176435.xRHS OMA.S_mo_176435.yRHS
  have hx := sum_exchange_eq_zero a (toX z)
  have hy := sum_exchange_eq_zero b (toY z)
  simp only [Finset.sum_add_distrib] at hx hy ⊢
  linarith

private lemma contDiff_coord {n : ℕ} (k : Idx n) :
    ContDiff ℝ 1 (fun z : StateSpace n => z.ofLp k) := by
  change ContDiff ℝ 1 (EuclideanSpace.proj k : StateSpace n →L[ℝ] ℝ)
  exact ContinuousLinearMap.contDiff _

private lemma contDiff_vecField {n : ℕ} (a b : Fin n → Fin n → ℝ) (f g : Fin n → ℝ × ℝ → ℝ)
    (hf : ∀ i, ContDiff ℝ 1 (f i)) (hg : ∀ i, ContDiff ℝ 1 (g i)) :
    ContDiff ℝ 1 (vecField a b f g) := by
  let e : (Idx n → ℝ) ≃L[ℝ] StateSpace n := (EuclideanSpace.equiv (Idx n) ℝ).symm
  have h_eq : vecField a b f g = fun z => e (fun k => (vecField a b f g z).ofLp k) := by
    funext z
    rfl
  rw [h_eq]
  refine e.contDiff.comp (contDiff_pi.mpr fun k => ?_)
  rcases k with i | i
  · change ContDiff ℝ 1 (fun z : StateSpace n => OMA.S_mo_176435.xRHS a f (toX z) (toY z) i)
    unfold OMA.S_mo_176435.xRHS toX toY
    refine ContDiff.add (ContDiff.add ?_ ?_) ?_
    · exact ContDiff.neg (ContDiff.sum fun j _ => contDiff_const.mul (contDiff_coord (Sum.inl i)))
    · exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_coord (Sum.inl j))
    · exact (hf i).comp ((contDiff_coord (Sum.inl i)).prodMk (contDiff_coord (Sum.inr i)))
  · change ContDiff ℝ 1 (fun z : StateSpace n => OMA.S_mo_176435.yRHS b g (toX z) (toY z) i)
    unfold OMA.S_mo_176435.yRHS toX toY
    refine ContDiff.add (ContDiff.add ?_ ?_) ?_
    · exact ContDiff.neg (ContDiff.sum fun j _ => contDiff_const.mul (contDiff_coord (Sum.inr i)))
    · exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_coord (Sum.inr j))
    · exact (hg i).comp ((contDiff_coord (Sum.inl i)).prodMk (contDiff_coord (Sum.inr i)))

private lemma hasDerivWithinAt_stateSpace_iff {n : ℕ} {γ : ℝ → StateSpace n} {w : StateSpace n}
    {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt γ w s t ↔
      ∀ k : Idx n, HasDerivWithinAt (fun τ => (γ τ).ofLp k) (w.ofLp k) s t := by
  let e : StateSpace n ≃L[ℝ] (Idx n → ℝ) := EuclideanSpace.equiv (Idx n) ℝ
  constructor
  · intro h k
    exact (EuclideanSpace.proj k).hasFDerivAt.comp_hasDerivWithinAt t h
  · intro h
    have hpi : HasDerivWithinAt (fun τ => e (γ τ)) (e w) s t :=
      hasDerivWithinAt_pi.mpr h
    exact e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hpi

private lemma hasDerivAt_stateSpace_iff {n : ℕ} {γ : ℝ → StateSpace n} {w : StateSpace n} {t : ℝ} :
    HasDerivAt γ w t ↔
      ∀ k : Idx n, HasDerivAt (fun τ => (γ τ).ofLp k) (w.ofLp k) t := by
  simp_rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_stateSpace_iff

private lemma isSolutionOn_iff_vecField {n : ℕ} {a b : Fin n → Fin n → ℝ}
    {f g : Fin n → ℝ × ℝ → ℝ} {I : Set ℝ} {x y : ℝ → Fin n → ℝ} :
    OMA.S_mo_176435.IsSolutionOn a b f g I x y ↔
      ∀ t ∈ I, HasDerivWithinAt (fun s => ofXY (x s) (y s))
        (vecField a b f g (ofXY (x t) (y t))) I t := by
  unfold OMA.S_mo_176435.IsSolutionOn
  constructor
  · intro h t ht
    rw [hasDerivWithinAt_stateSpace_iff]
    rintro (i | i)
    · exact (h t ht i).1
    · exact (h t ht i).2
  · intro h t ht i
    have ht' := (hasDerivWithinAt_stateSpace_iff).mp (h t ht)
    exact ⟨ht' (Sum.inl i), ht' (Sum.inr i)⟩

/-! ### Section 2: Necessity (`IsPositivelyInvariant → IsSubtangential`) -/

private lemma deriv_nonneg_of_Icc_ge {φ : ℝ → ℝ} {d T : ℝ} (hT : 0 < T)
    (hd : HasDerivAt φ d 0) (hge : ∀ t ∈ Icc 0 T, φ 0 ≤ φ t) : 0 ≤ d := by
  let seq : ℕ → ℝ := fun m => T * (1 / ((m : ℝ) + 1))
  have hseq_pos : ∀ m : ℕ, 0 < seq m := fun m => by
    dsimp [seq]
    positivity
  have hseq_tendsto : Tendsto seq atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun m => (hseq_pos m).ne'⟩
    have h0 := tendsto_const_nhds (x := T).mul tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [seq] using h0
  have hslope : Tendsto (fun m : ℕ => (seq m)⁻¹ * (φ (seq m) - φ 0)) atTop (𝓝 d) := by
    have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp hd).comp hseq_tendsto
    simpa [Function.comp_def, zero_add, smul_eq_mul] using h1
  refine ge_of_tendsto hslope (Eventually.of_forall fun m => ?_)
  have hm_le : seq m ≤ T := by
    dsimp [seq]
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h1 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 :=
      (div_le_one (by linarith : (0 : ℝ) < (m : ℝ) + 1)).mpr (by linarith)
    nlinarith
  have hsub : 0 ≤ φ (seq m) - φ 0 :=
    sub_nonneg.mpr (hge _ ⟨(hseq_pos m).le, hm_le⟩)
  exact mul_nonneg (inv_nonneg.mpr (hseq_pos m).le) hsub

private lemma deriv_nonpos_of_Icc_le {φ : ℝ → ℝ} {d T : ℝ} (hT : 0 < T)
    (hd : HasDerivAt φ d 0) (hle : ∀ t ∈ Icc 0 T, φ t ≤ φ 0) : d ≤ 0 := by
  have hneg : 0 ≤ -d := deriv_nonneg_of_Icc_ge hT hd.neg (fun t ht => neg_le_neg (hle t ht))
  linarith

private lemma deriv_eq_zero_of_Icc_const {φ : ℝ → ℝ} {d T : ℝ} (hT : 0 < T)
    (hd : HasDerivAt φ d 0) (heq : ∀ t ∈ Icc 0 T, φ t = φ 0) : d = 0 :=
  le_antisymm (deriv_nonpos_of_Icc_le hT hd (fun t ht => (heq t ht).le))
    (deriv_nonneg_of_Icc_ge hT hd (fun t ht => (heq t ht).ge))

private theorem necessity {n : ℕ} {c : Fin n → ℝ} {a b : Fin n → Fin n → ℝ}
    {f g : Fin n → ℝ × ℝ → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (f i)) (hg : ∀ i, ContDiff ℝ 1 (g i))
    (hInv : OMA.S_mo_176435.IsPositivelyInvariant c a b f g) :
    OMA.S_mo_176435.IsSubtangential c a b f g := by
  intro x₀ y₀ hx₀
  let z₀ : StateSpace n := ofXY x₀ y₀
  have hV : ContDiff ℝ 1 (vecField a b f g) := contDiff_vecField a b f g hf hg
  obtain ⟨α, hα0, ε, hε, hα_deriv⟩ :=
    (hV.contDiffAt (x := z₀)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  let T : ℝ := ε / 2
  have hT : 0 < T := half_pos hε
  have hsub : Icc 0 T ⊆ Ioo (0 - ε) (0 + ε) := by
    intro t ht
    have hTeps : T < ε := half_lt_self hε
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let x : ℝ → Fin n → ℝ := fun t => toX (α t)
  let y : ℝ → Fin n → ℝ := fun t => toY (α t)
  have hx0_eq : x 0 = x₀ := by simp [x, hα0, z₀]
  have hy0_eq : y 0 = y₀ := by simp [y, hα0, z₀]
  have hSol : OMA.S_mo_176435.IsSolutionOn a b f g (Icc 0 T) x y := by
    rw [isSolutionOn_iff_vecField]
    intro t ht
    simpa [x, y] using (hα_deriv t (hsub ht)).hasDerivWithinAt
  have hStay : ∀ t ∈ Icc 0 T, OMA.S_mo_176435.InStateSet c (x t) (y t) := by
    apply hInv T hT x y hSol
    rwa [hx0_eq, hy0_eq]
  have hα0_deriv := (hasDerivAt_stateSpace_iff).mp (hα_deriv 0 (by simp [hε]))
  have hx_deriv : ∀ i : Fin n, HasDerivAt (fun t => x t i) (OMA.S_mo_176435.xRHS a f x₀ y₀ i) 0 := by
    intro i
    have hi := hα0_deriv (Sum.inl i)
    rw [hα0] at hi
    exact hi
  have hy_deriv : ∀ i : Fin n, HasDerivAt (fun t => y t i) (OMA.S_mo_176435.yRHS b g x₀ y₀ i) 0 := by
    intro i
    have hi := hα0_deriv (Sum.inr i)
    rw [hα0] at hi
    exact hi
  refine ⟨?_, fun i => ⟨?_, ?_, ?_, ?_⟩⟩
  · have hsum_deriv : HasDerivAt (fun t => ∑ i : Fin n, (x t i + y t i))
        (∑ i : Fin n, (OMA.S_mo_176435.xRHS a f x₀ y₀ i + OMA.S_mo_176435.yRHS b g x₀ y₀ i)) 0 :=
      HasDerivAt.fun_sum fun i _ => (hx_deriv i).add (hy_deriv i)
    have hsum_zero :
        ∑ i : Fin n, (OMA.S_mo_176435.xRHS a f x₀ y₀ i + OMA.S_mo_176435.yRHS b g x₀ y₀ i) = 0 := by
      refine deriv_eq_zero_of_Icc_const hT hsum_deriv (fun t ht => ?_)
      rw [(hStay t ht).2, (hStay 0 ⟨le_rfl, hT.le⟩).2]
    have hfg :
        ∑ i : Fin n, (OMA.S_mo_176435.xRHS a f x₀ y₀ i + OMA.S_mo_176435.yRHS b g x₀ y₀ i) =
        ∑ i : Fin n, (f i (x₀ i, y₀ i) + g i (x₀ i, y₀ i)) := by
      have hv := sum_vecField a b f g z₀
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib] at hv
      exact hv
    linarith
  · intro hxi0
    refine deriv_nonneg_of_Icc_ge hT (hx_deriv i) (fun t ht => ?_)
    rw [hx0_eq, hxi0]
    exact ((hStay t ht).1 i).1.1
  · intro hxi1
    refine deriv_nonpos_of_Icc_le hT (hx_deriv i) (fun t ht => ?_)
    rw [hx0_eq, hxi1]
    exact ((hStay t ht).1 i).1.2
  · intro hyi0
    refine deriv_nonneg_of_Icc_ge hT (hy_deriv i) (fun t ht => ?_)
    rw [hy0_eq, hyi0]
    exact ((hStay t ht).1 i).2.1
  · intro hyic
    refine deriv_nonpos_of_Icc_le hT (hy_deriv i) (fun t ht => ?_)
    rw [hy0_eq, hyic]
    exact ((hStay t ht).1 i).2.2

/-! ### Section 3: Water-filling projection onto `statePolytope c` -/

private def clamp (u x : ℝ) : ℝ := max 0 (min u x)

private lemma clamp_bounds {u : ℝ} (hu : 0 ≤ u) (x : ℝ) : 0 ≤ clamp u x ∧ clamp u x ≤ u :=
  ⟨le_max_left 0 _, max_le hu (min_le_left u x)⟩

private lemma clamp_of_le_zero {u x : ℝ} (hu : 0 ≤ u) (hx : x ≤ 0) : clamp u x = 0 := by
  unfold clamp
  rw [min_eq_right (hx.trans hu), max_eq_left hx]

private lemma clamp_of_mem {u x : ℝ} (hx0 : 0 ≤ x) (hxu : x ≤ u) : clamp u x = x := by
  unfold clamp
  rw [min_eq_right hxu, max_eq_right hx0]

private lemma clamp_of_ge {u x : ℝ} (hu : 0 ≤ u) (hx : u ≤ x) : clamp u x = u := by
  unfold clamp
  rw [min_eq_left hx, max_eq_right hu]

private lemma sub_clamp_mul_sub_clamp_nonpos {u x y : ℝ} (hu : 0 ≤ u) (hy0 : 0 ≤ y) (hyu : y ≤ u) :
    (x - clamp u x) * (y - clamp u x) ≤ 0 := by
  rcases lt_or_ge x 0 with hx0 | hx0
  · rw [clamp_of_le_zero hu hx0.le]
    simpa using mul_nonpos_of_nonpos_of_nonneg hx0.le hy0
  · rcases le_or_gt x u with hxu | hxu
    · rw [clamp_of_mem hx0 hxu]
      simp
    · rw [clamp_of_ge hu hxu.le]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxu.le) (sub_nonpos.mpr hyu)

private lemma sub_clamp_mul_vec_nonpos {u x v : ℝ} (hu : 0 ≤ u)
    (hv0 : clamp u x = 0 → 0 ≤ v) (hvu : clamp u x = u → v ≤ 0) :
    (x - clamp u x) * v ≤ 0 := by
  rcases lt_or_ge x 0 with hx0 | hx0
  · have hc0 : clamp u x = 0 := clamp_of_le_zero hu hx0.le
    rw [hc0]
    simpa using mul_nonpos_of_nonpos_of_nonneg hx0.le (hv0 hc0)
  · rcases le_or_gt x u with hxu | hxu
    · rw [clamp_of_mem hx0 hxu]
      simp
    · have hcu : clamp u x = u := clamp_of_ge hu hxu.le
      rw [hcu]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxu.le) (hvu hcu)

private lemma exists_waterfill_lambda {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (z : StateSpace n) :
    ∃ lam : ℝ, ∑ k : Idx n, clamp (upperBound c k) (z.ofLp k - lam) = 1 := by
  let h : ℝ → ℝ := fun lam => ∑ k : Idx n, clamp (upperBound c k) (z.ofLp k - lam)
  have hcont : Continuous h := by
    unfold h clamp
    fun_prop
  let B : ℝ := ∑ k : Idx n, (|z.ofLp k| + upperBound c k)
  have hB_ge : ∀ k : Idx n, |z.ofLp k| + upperBound c k ≤ B := by
    intro k
    exact Finset.single_le_sum (fun j _ => add_nonneg (abs_nonneg _) (upperBound_nonneg hc j))
      (Finset.mem_univ k)
  have h_low : h (-B) = ∑ k : Idx n, upperBound c k := by
    apply Finset.sum_congr rfl
    intro k _
    apply clamp_of_ge (upperBound_nonneg hc k)
    have hk := hB_ge k
    have habs : -|z.ofLp k| ≤ z.ofLp k := neg_abs_le _
    linarith
  have h_high : h B = 0 := by
    have : ∀ k : Idx n, clamp (upperBound c k) (z.ofLp k - B) = 0 := by
      intro k
      apply clamp_of_le_zero (upperBound_nonneg hc k)
      have hk := hB_ge k
      have habs : z.ofLp k ≤ |z.ofLp k| := le_abs_self _
      have hu0 : 0 ≤ upperBound c k := upperBound_nonneg hc k
      linarith
    simp [h, this]
  have h1_mem : (1 : ℝ) ∈ uIcc (h (-B)) (h B) := by
    rw [h_low, h_high, mem_uIcc]
    right
    exact ⟨by norm_num, one_le_sum_upperBound hn hc⟩
  obtain ⟨lam, _, hlam⟩ := intermediate_value_uIcc hcont.continuousOn h1_mem
  exact ⟨lam, hlam⟩

private noncomputable def waterfillLambda {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (z : StateSpace n) : ℝ :=
  Classical.choose (exists_waterfill_lambda hn hc z)

private lemma waterfillLambda_spec {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (z : StateSpace n) :
    ∑ k : Idx n, clamp (upperBound c k) (z.ofLp k - waterfillLambda hn hc z) = 1 :=
  Classical.choose_spec (exists_waterfill_lambda hn hc z)

private noncomputable def projPolytope {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (z : StateSpace n) : StateSpace n :=
  WithLp.toLp 2 (fun k => clamp (upperBound c k) (z.ofLp k - waterfillLambda hn hc z))

private lemma projPolytope_mem {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (z : StateSpace n) :
    projPolytope hn hc z ∈ statePolytope c :=
  ⟨fun k => clamp_bounds (upperBound_nonneg hc k) _, waterfillLambda_spec hn hc z⟩

private lemma inner_sub_projPolytope_le_zero {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℝ}
    (hc : ∀ i, 0 ≤ c i) (z : StateSpace n) {q : StateSpace n} (hq : q ∈ statePolytope c) :
    inner ℝ (z - projPolytope hn hc z) (q - projPolytope hn hc z) ≤ 0 := by
  rw [PiLp.inner_apply]
  simp only [PiLp.sub_apply]
  let lam := waterfillLambda hn hc z
  let p := projPolytope hn hc z
  have hp : p ∈ statePolytope c := projPolytope_mem hn hc z
  have hsum_qp : ∑ k : Idx n, (q.ofLp k - p.ofLp k) = 0 := by
    rw [Finset.sum_sub_distrib, hq.2, hp.2, sub_self]
  have hsplit : ∑ k : Idx n, inner ℝ (z.ofLp k - p.ofLp k) (q.ofLp k - p.ofLp k) =
      ∑ k : Idx n, ((z.ofLp k - lam - p.ofLp k) * (q.ofLp k - p.ofLp k)) +
        lam * ∑ k : Idx n, (q.ofLp k - p.ofLp k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [hsplit, hsum_qp, mul_zero, add_zero]
  exact Finset.sum_nonpos fun k _ =>
    sub_clamp_mul_sub_clamp_nonpos (upperBound_nonneg hc k) (hq.1 k).1 (hq.1 k).2

private lemma projPolytope_eq_self {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    {z : StateSpace n} (hz : z ∈ statePolytope c) :
    projPolytope hn hc z = z := by
  have hle := inner_sub_projPolytope_le_zero hn hc z hz
  have hnorm : ‖z - projPolytope hn hc z‖ ^ 2 ≤ 0 := by
    rwa [← real_inner_self_eq_norm_sq]
  have hzero : ‖z - projPolytope hn hc z‖ = 0 := by
    nlinarith [norm_nonneg (z - projPolytope hn hc z)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm

private lemma norm_projPolytope_sub_le {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (z₁ z₂ : StateSpace n) :
    ‖projPolytope hn hc z₁ - projPolytope hn hc z₂‖ ≤ ‖z₁ - z₂‖ := by
  let p₁ := projPolytope hn hc z₁
  let p₂ := projPolytope hn hc z₂
  have h1 : inner ℝ (z₁ - p₁) (p₂ - p₁) ≤ 0 :=
    inner_sub_projPolytope_le_zero hn hc z₁ (projPolytope_mem hn hc z₂)
  have h2 : inner ℝ (z₂ - p₂) (p₁ - p₂) ≤ 0 :=
    inner_sub_projPolytope_le_zero hn hc z₂ (projPolytope_mem hn hc z₁)
  have h_inner : ‖p₁ - p₂‖ ^ 2 ≤ inner ℝ (z₁ - z₂) (p₁ - p₂) := by
    rw [← real_inner_self_eq_norm_sq]
    have halg : inner ℝ (z₁ - z₂) (p₁ - p₂) - inner ℝ (p₁ - p₂) (p₁ - p₂) =
        -(inner ℝ (z₁ - p₁) (p₂ - p₁)) - inner ℝ (z₂ - p₂) (p₁ - p₂) := by
      have : z₁ - z₂ - (p₁ - p₂) = (z₁ - p₁) - (z₂ - p₂) := by abel
      calc
        inner ℝ (z₁ - z₂) (p₁ - p₂) - inner ℝ (p₁ - p₂) (p₁ - p₂)
          = inner ℝ (z₁ - z₂ - (p₁ - p₂)) (p₁ - p₂) := (inner_sub_left _ _ _).symm
        _ = inner ℝ ((z₁ - p₁) - (z₂ - p₂)) (p₁ - p₂) := by rw [this]
        _ = inner ℝ (z₁ - p₁) (p₁ - p₂) - inner ℝ (z₂ - p₂) (p₁ - p₂) := inner_sub_left _ _ _
        _ = -(inner ℝ (z₁ - p₁) (p₂ - p₁)) - inner ℝ (z₂ - p₂) (p₁ - p₂) := by
          have hp12 : inner ℝ (z₁ - p₁) (p₁ - p₂) = -(inner ℝ (z₁ - p₁) (p₂ - p₁)) := by
            rw [← inner_neg_right, neg_sub]
          rw [hp12]
    linarith
  have hcs : inner ℝ (z₁ - z₂) (p₁ - p₂) ≤ ‖z₁ - z₂‖ * ‖p₁ - p₂‖ :=
    real_inner_le_norm (z₁ - z₂) (p₁ - p₂)
  by_cases hp : ‖p₁ - p₂‖ = 0
  · rw [hp]; exact norm_nonneg _
  · have hp_pos : 0 < ‖p₁ - p₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp)
    nlinarith

private lemma lipschitzWith_projPolytope {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) :
    LipschitzWith 1 (projPolytope hn hc) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_
  simpa [dist_eq_norm] using norm_projPolytope_sub_le hn hc z₁ z₂

private lemma inner_sub_projPolytope_vecField_le_zero {n : ℕ} (hn : 1 ≤ n)
    {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    {a b : Fin n → Fin n → ℝ} {f g : Fin n → ℝ × ℝ → ℝ}
    (hSub : OMA.S_mo_176435.IsSubtangential c a b f g) (z : StateSpace n) :
    inner ℝ (z - projPolytope hn hc z) (vecField a b f g (projPolytope hn hc z)) ≤ 0 := by
  let lam := waterfillLambda hn hc z
  let p := projPolytope hn hc z
  have hp_mem : p ∈ statePolytope c := projPolytope_mem hn hc z
  have hp_state : OMA.S_mo_176435.InStateSet c (toX p) (toY p) := mem_statePolytope_iff.mp hp_mem
  obtain ⟨hsum_fg, hfaces⟩ := hSub (toX p) (toY p) hp_state
  have hsum_V : ∑ k : Idx n, (vecField a b f g p).ofLp k = 0 := by
    rw [sum_vecField, hsum_fg]
  rw [PiLp.inner_apply]
  simp only [PiLp.sub_apply]
  have hsplit : ∑ k : Idx n, inner ℝ (z.ofLp k - p.ofLp k) ((vecField a b f g p).ofLp k) =
      ∑ k : Idx n, ((z.ofLp k - lam - p.ofLp k) * (vecField a b f g p).ofLp k) +
        lam * ∑ k : Idx n, (vecField a b f g p).ofLp k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [hsplit, hsum_V, mul_zero, add_zero]
  refine Finset.sum_nonpos fun k _ => ?_
  rcases k with i | i
  · exact sub_clamp_mul_vec_nonpos (upperBound_nonneg hc (Sum.inl i))
      (hfaces i).1 (hfaces i).2.1
  · exact sub_clamp_mul_vec_nonpos (upperBound_nonneg hc (Sum.inr i))
      (hfaces i).2.2.1 (hfaces i).2.2.2

private lemma norm_sub_projPolytope_sq_le {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (z : StateSpace n) {q : StateSpace n} (hq : q ∈ statePolytope c) :
    ‖z - projPolytope hn hc z‖ ^ 2 ≤ ‖z - q‖ ^ 2 := by
  let p := projPolytope hn hc z
  have hle : inner ℝ (z - p) (q - p) ≤ 0 := inner_sub_projPolytope_le_zero hn hc z hq
  have hsub : z - q = (z - p) - (q - p) := by abel
  have hexp : ‖(z - p) - (q - p)‖ ^ 2 =
      ‖z - p‖ ^ 2 - 2 * inner ℝ (z - p) (q - p) + ‖q - p‖ ^ 2 :=
    norm_sub_sq_real (z - p) (q - p)
  rw [hsub, hexp]
  have hqp : 0 ≤ ‖q - p‖ ^ 2 := sq_nonneg _
  linarith

private noncomputable def sqDistPolytope {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (z : StateSpace n) : ℝ :=
  (1 / 2 : ℝ) * ‖z - projPolytope hn hc z‖ ^ 2

private lemma abs_sqDistPolytope_sub_le {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (z' z : StateSpace n) :
    |sqDistPolytope hn hc z' - sqDistPolytope hn hc z -
      inner ℝ (z - projPolytope hn hc z) (z' - z)| ≤ (1 / 2 : ℝ) * ‖z' - z‖ ^ 2 := by
  let p := projPolytope hn hc z
  let p' := projPolytope hn hc z'
  have hp : p ∈ statePolytope c := projPolytope_mem hn hc z
  have hp' : p' ∈ statePolytope c := projPolytope_mem hn hc z'
  have h_up1 : ‖z' - p'‖ ^ 2 ≤ ‖z' - p‖ ^ 2 := norm_sub_projPolytope_sq_le hn hc z' hp
  have h_up2 : ‖z' - p‖ ^ 2 = ‖z - p‖ ^ 2 + 2 * inner ℝ (z - p) (z' - z) + ‖z' - z‖ ^ 2 := by
    have h1 : z' - p = (z - p) + (z' - z) := by abel
    rw [h1]
    exact norm_add_sq_real (z - p) (z' - z)
  have h_low1 : ‖z - p‖ ^ 2 ≤ ‖z - p'‖ ^ 2 := norm_sub_projPolytope_sq_le hn hc z hp'
  have h_low2 : ‖z - p'‖ ^ 2 = ‖z' - p'‖ ^ 2 - 2 * inner ℝ (z' - p') (z' - z) + ‖z' - z‖ ^ 2 := by
    have h1 : z - p' = (z' - p') - (z' - z) := by abel
    rw [h1]
    exact norm_sub_sq_real (z' - p') (z' - z)
  have h_decomp : inner ℝ (z' - p') (z' - z) =
      inner ℝ (z - p) (z' - z) + ‖z' - z‖ ^ 2 - inner ℝ (p' - p) (z' - z) := by
    have : z' - p' = (z - p) + (z' - z) - (p' - p) := by abel
    rw [this, inner_sub_left, inner_add_left, real_inner_self_eq_norm_sq]
  have h_cs : inner ℝ (p' - p) (z' - z) ≤ ‖z' - z‖ ^ 2 := by
    calc inner ℝ (p' - p) (z' - z)
      _ ≤ ‖p' - p‖ * ‖z' - z‖ := real_inner_le_norm _ _
      _ ≤ ‖z' - z‖ * ‖z' - z‖ :=
        mul_le_mul_of_nonneg_right (norm_projPolytope_sub_le hn hc z' z) (norm_nonneg _)
      _ = ‖z' - z‖ ^ 2 := (sq _).symm
  rw [abs_le]
  unfold sqDistPolytope
  constructor <;> linarith

private lemma hasFDerivAt_sqDistPolytope {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (z : StateSpace n) :
    HasFDerivAt (sqDistPolytope hn hc) (innerSL ℝ (z - projPolytope hn hc z)) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : StateSpace n) (mul_pos two_pos hε)] with h hh
  have hnorm : ‖h‖ < 2 * ε := by simpa using hh
  have hbound := abs_sqDistPolytope_sub_le hn hc (z + h) z
  simp only [add_sub_cancel_left] at hbound
  rw [Real.norm_eq_abs]
  simp only [innerSL_apply_apply]
  calc |sqDistPolytope hn hc (z + h) - sqDistPolytope hn hc z -
        inner ℝ (z - projPolytope hn hc z) h|
    _ ≤ (1 / 2 : ℝ) * ‖h‖ ^ 2 := hbound
    _ = ((1 / 2 : ℝ) * ‖h‖) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
      linarith

/-! ### Section 4: Grönwall invariance and sufficiency -/

private lemma statePolytope_bounded {n : ℕ} (c : Fin n → ℝ) :
    ∃ R : ℝ≥0, ∀ z ∈ statePolytope c, z ∈ Metric.closedBall (0 : StateSpace n) R := by
  let B : ℝ := √(∑ k : Idx n, (upperBound c k) ^ 2)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  refine ⟨⟨B, hB⟩, fun z hz => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm_sq : ‖z‖ ^ 2 ≤ ∑ k : Idx n, (upperBound c k) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]
    have hk0 : 0 ≤ z.ofLp k := (hz.1 k).1
    have hku : z.ofLp k ≤ upperBound c k := (hz.1 k).2
    nlinarith
  calc ‖z‖
    _ = √(‖z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg z)).symm
    _ ≤ √(∑ k : Idx n, (upperBound c k) ^ 2) := Real.sqrt_le_sqrt hnorm_sq

private lemma exists_lipschitz_and_bound_closedBall {n : ℕ} (V : StateSpace n → StateSpace n)
    (hV : ContDiff ℝ 1 V) (R : ℝ) :
    ∃ (K B : ℝ≥0), LipschitzOnWith K V (Metric.closedBall 0 R) ∧
      ∀ z ∈ Metric.closedBall 0 R, ‖V z‖ ≤ B := by
  have hcomp : IsCompact (Metric.closedBall (0 : StateSpace n) R) := isCompact_closedBall 0 R
  have hfderiv_cont : Continuous (fun z => ‖fderiv ℝ V z‖) :=
    continuous_norm.comp (hV.continuous_fderiv one_ne_zero)
  obtain ⟨K0, hK0⟩ := hcomp.exists_bound_of_continuousOn hfderiv_cont.continuousOn
  let K : ℝ≥0 := ⟨max K0 0, le_max_right _ _⟩
  have hLip : LipschitzOnWith K V (Metric.closedBall 0 R) := by
    refine Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun z _ => (hV.differentiable one_ne_zero) z) (fun z hz => ?_) (convex_closedBall 0 R)
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact (le_abs_self _).trans ((hK0 z hz).trans (le_max_left K0 0))
  obtain ⟨B0, hB0⟩ := hcomp.exists_bound_of_continuousOn hV.continuous.continuousOn
  let B : ℝ≥0 := ⟨max B0 0, le_max_right _ _⟩
  exact ⟨K, B, hLip, fun z hz => (hB0 z hz).trans (le_max_left B0 0)⟩

private lemma mem_statePolytope_of_deriv_le {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℝ}
    (hc : ∀ i, 0 ≤ c i) {T : ℝ} {γ w : ℝ → StateSpace n} {K : ℝ}
    (hγ_cont : ContinuousOn γ (Icc 0 T))
    (hγ_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ (w t) (Ici t) t)
    (hγ0 : γ 0 ∈ statePolytope c)
    (h_ineq : ∀ t ∈ Ico 0 T,
      inner ℝ (γ t - projPolytope hn hc (γ t)) (w t) ≤
        K * ‖γ t - projPolytope hn hc (γ t)‖ ^ 2) :
    ∀ t ∈ Icc 0 T, γ t ∈ statePolytope c := by
  let ψ : ℝ → ℝ := fun t => sqDistPolytope hn hc (γ t)
  let ψ' : ℝ → ℝ := fun t => inner ℝ (γ t - projPolytope hn hc (γ t)) (w t)
  have hsq_cont : Continuous (sqDistPolytope hn hc) := by
    unfold sqDistPolytope
    have hp_cont : Continuous (projPolytope hn hc) := (lipschitzWith_projPolytope hn hc).continuous
    fun_prop
  have hψ_cont : ContinuousOn ψ (Icc 0 T) := hsq_cont.comp_continuousOn hγ_cont
  have hψ_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt ψ (ψ' t) (Ici t) t := by
    intro t ht
    exact (hasFDerivAt_sqDistPolytope hn hc (γ t)).comp_hasDerivWithinAt t (hγ_deriv t ht)
  have hψ_slope : ∀ t ∈ Ico 0 T, ∀ r : ℝ, ψ' t < r →
      ∃ᶠ s in 𝓝[>] t, (s - t)⁻¹ * (ψ s - ψ t) < r := by
    intro t ht r hr
    have hd_ioi : HasDerivWithinAt ψ (ψ' t) (Ioi t) t :=
      (hψ_deriv t ht).mono Ioi_subset_Ici_self
    have htend0 := hasDerivWithinAt_iff_tendsto_slope.mp hd_ioi
    rw [Set.sdiff_singleton_eq_self Set.self_notMem_Ioi] at htend0
    have hfun : slope ψ t = fun s => (s - t)⁻¹ * (ψ s - ψ t) := by
      funext s
      rw [slope_def_field, div_eq_inv_mul]
    rw [hfun] at htend0
    exact (htend0.eventually (gt_mem_nhds hr)).frequently
  have hψ0 : ψ 0 ≤ 0 := by
    dsimp [ψ, sqDistPolytope]
    rw [projPolytope_eq_self hn hc hγ0, sub_self, norm_zero]
    norm_num
  have hψ_bound : ∀ t ∈ Ico 0 T, ψ' t ≤ (2 * K) * ψ t + 0 := by
    intro t ht
    dsimp [ψ, ψ', sqDistPolytope]
    have hi := h_ineq t ht
    linarith
  have hgron := le_gronwallBound_of_liminf_deriv_right_le hψ_cont hψ_slope hψ0 hψ_bound
  intro t ht
  have hle0 : ψ t ≤ 0 := by
    have hg := hgron t ht
    rwa [gronwallBound_ε0_δ0] at hg
  have hnorm0 : ‖γ t - projPolytope hn hc (γ t)‖ = 0 := by
    dsimp [ψ, sqDistPolytope] at hle0
    nlinarith [norm_nonneg (γ t - projPolytope hn hc (γ t))]
  have heq : γ t = projPolytope hn hc (γ t) := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  rw [heq]
  exact projPolytope_mem hn hc (γ t)

private theorem sufficiency {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    {a b : Fin n → Fin n → ℝ} {f g : Fin n → ℝ × ℝ → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (f i)) (hg : ∀ i, ContDiff ℝ 1 (g i))
    (hSub : OMA.S_mo_176435.IsSubtangential c a b f g) :
    OMA.S_mo_176435.IsPositivelyInvariant c a b f g := by
  intro T _hT x y hSol hx0
  let γ : ℝ → StateSpace n := fun t => ofXY (x t) (y t)
  have hγ_sol : ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (vecField a b f g (γ t)) (Icc 0 T) t :=
    isSolutionOn_iff_vecField.mp hSol
  have hγ_cont : ContinuousOn γ (Icc 0 T) :=
    fun t ht => (hγ_sol t ht).continuousWithinAt
  have hγ_right : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ (vecField a b f g (γ t)) (Ici t) t := by
    intro t ht
    refine (hγ_sol t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Iio T, Iio_mem_nhds ht.2, fun s hs => ⟨ht.1.trans hs.2, hs.1.le⟩⟩
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ_cont
  obtain ⟨R₂, hR₂⟩ := statePolytope_bounded c
  let R : ℝ := max R₁ R₂
  have hγ_memR : ∀ t ∈ Icc 0 T, γ t ∈ Metric.closedBall 0 R := by
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hR₁ t ht).trans (le_max_left _ _)
  have hp_memR : ∀ z : StateSpace n, projPolytope hn hc z ∈ Metric.closedBall 0 R := by
    intro z
    have hm := hR₂ _ (projPolytope_mem hn hc z)
    exact Metric.closedBall_subset_closedBall (le_max_right _ _) hm
  have hV : ContDiff ℝ 1 (vecField a b f g) := contDiff_vecField a b f g hf hg
  obtain ⟨L, _, hLip, _⟩ := exists_lipschitz_and_bound_closedBall (vecField a b f g) hV R
  have h_ineq : ∀ t ∈ Ico 0 T,
      inner ℝ (γ t - projPolytope hn hc (γ t)) (vecField a b f g (γ t)) ≤
        (L : ℝ) * ‖γ t - projPolytope hn hc (γ t)‖ ^ 2 := by
    intro t ht
    let p := projPolytope hn hc (γ t)
    have hsub_in := inner_sub_projPolytope_vecField_le_zero hn hc hSub (γ t)
    have hsplit : inner ℝ (γ t - p) (vecField a b f g (γ t)) =
        inner ℝ (γ t - p) (vecField a b f g (γ t) - vecField a b f g p) +
        inner ℝ (γ t - p) (vecField a b f g p) := by
      rw [← inner_add_right, sub_add_cancel]
    have hcs : inner ℝ (γ t - p) (vecField a b f g (γ t) - vecField a b f g p) ≤
        (L : ℝ) * ‖γ t - p‖ ^ 2 := by
      calc inner ℝ (γ t - p) (vecField a b f g (γ t) - vecField a b f g p)
        _ ≤ ‖γ t - p‖ * ‖vecField a b f g (γ t) - vecField a b f g p‖ := real_inner_le_norm _ _
        _ ≤ ‖γ t - p‖ * ((L : ℝ) * ‖γ t - p‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          simpa [dist_eq_norm] using hLip.dist_le_mul (γ t) (hγ_memR t ⟨ht.1, ht.2.le⟩) p (hp_memR (γ t))
        _ = (L : ℝ) * ‖γ t - p‖ ^ 2 := by ring
    linarith
  have hmem := mem_statePolytope_of_deriv_le hn hc hγ_cont hγ_right
    (ofXY_mem_statePolytope_iff.mpr hx0) h_ineq
  intro t ht
  exact ofXY_mem_statePolytope_iff.mp (hmem t ht)

/-! ### Section 5: Global existence of forward trajectories on `[0, ∞)` -/

private lemma exists_global_solution_bounded_lipschitz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {W : E → E} {K B : ℝ≥0}
    (hLip : LipschitzWith K W) (hBound : ∀ z : E, ‖W z‖ ≤ B) (z₀ : E) :
    ∃ γ : ℝ → E, γ 0 = z₀ ∧ ∀ t : ℝ, HasDerivAt γ (W (γ t)) t := by
  have hex : ∀ m : ℕ, ∃ α : ℝ → E, α 0 = z₀ ∧
      ∀ t ∈ Icc (-(m + 1 : ℝ)) (m + 1 : ℝ), HasDerivWithinAt α (W (α t))
        (Icc (-(m + 1 : ℝ)) (m + 1 : ℝ)) t := by
    intro m
    let T : ℝ≥0 := ⟨(m : ℝ) + 1, by positivity⟩
    let a : ℝ≥0 := B * T
    let t₀ : Icc (-(T : ℝ)) (T : ℝ) := ⟨0, by simp [T.coe_nonneg]⟩
    have hPL : IsPicardLindelof (fun _ => W) t₀ z₀ a 0 B K := by
      refine IsPicardLindelof.of_time_independent (fun z _ => hBound z) hLip.lipschitzOnWith ?_
      simp only [t₀, a, sub_zero, sub_neg_eq_add, zero_add, max_self, NNReal.coe_zero]
      exact_mod_cast le_rfl
    obtain ⟨α, hα0, hαd⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨α, hα0, hαd⟩
  choose α hα0 hαd using hex
  have hα_open : ∀ m : ℕ, ∀ t ∈ Ioo (-(m + 1 : ℝ)) (m + 1 : ℝ),
      HasDerivAt (α m) (W (α m t)) t := by
    intro m t ht
    exact (hαd m t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have h_agree : ∀ m k : ℕ, m ≤ k →
      EqOn (α m) (α k) (Icc (-(m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)) := by
    intro m k hmk
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hm_sub : Icc (-(m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) ⊆ Ioo (-(m + 1 : ℝ)) (m + 1 : ℝ) := by
      intro t ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hk_sub : Icc (-(m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) ⊆ Ioo (-(k + 1 : ℝ)) (k + 1 : ℝ) := by
      have hmk' : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
      intro t ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ODE_solution_unique_of_mem_Icc (v := fun _ => W) (s := fun _ => Set.univ)
      (K := K) (t₀ := 0) (fun _ _ => hLip.lipschitzOnWith) ?_ ?_ ?_ (fun _ _ => trivial)
      ?_ ?_ (fun _ _ => trivial) ((hα0 m).trans (hα0 k).symm)
    · exact ⟨by linarith, by linarith⟩
    · exact fun t ht => (hα_open m t (hm_sub ht)).continuousAt.continuousWithinAt
    · exact fun t ht => hα_open m t (hm_sub (Ioo_subset_Icc_self ht))
    · exact fun t ht => (hα_open k t (hk_sub ht)).continuousAt.continuousWithinAt
    · exact fun t ht => hα_open k t (hk_sub (Ioo_subset_Icc_self ht))
  let idx : ℝ → ℕ := fun t => Nat.floor |t| + 1
  let γ : ℝ → E := fun t => α (idx t) t
  refine ⟨γ, ?_, fun t => ?_⟩
  · dsimp [γ]
    exact hα0 (idx 0)
  · let M : ℕ := Nat.floor |t| + 1
    have habs_lt : |t| < (Nat.floor |t| : ℝ) + 1 := Nat.lt_floor_add_one |t|
    have ht_open : t ∈ Ioo (-((Nat.floor |t| : ℝ) + 1)) ((Nat.floor |t| : ℝ) + 1) :=
      abs_lt.mp habs_lt
    have h_ev : γ =ᶠ[𝓝 t] α M := by
      filter_upwards [Ioo_mem_nhds ht_open.1 ht_open.2] with s hs
      dsimp [γ]
      have hs_abs : |s| < (Nat.floor |t| : ℝ) + 1 := abs_lt.mpr hs
      have hfloor_le : Nat.floor |s| ≤ Nat.floor |t| := by
        have hlt : Nat.floor |s| < Nat.floor |t| + 1 :=
          (Nat.floor_lt (abs_nonneg s)).mpr (by exact_mod_cast hs_abs)
        omega
      have hidx_le : idx s ≤ M := by
        dsimp [idx, M]
        omega
      have hs_mem : s ∈ Icc (-(idx s : ℝ) - 1 / 2) ((idx s : ℝ) + 1 / 2) := by
        have hs_lt : |s| < (Nat.floor |s| : ℝ) + 1 := Nat.lt_floor_add_one |s|
        have hs1 := (abs_lt.mp hs_lt).1
        have hs2 := (abs_lt.mp hs_lt).2
        dsimp [idx]
        push_cast
        exact ⟨by linarith, by linarith⟩
      exact h_agree (idx s) M hidx_le hs_mem
    have hM_deriv : HasDerivAt (α M) (W (α M t)) t := by
      apply hα_open M t
      dsimp [M]
      push_cast
      exact ⟨by linarith [ht_open.1], by linarith [ht_open.2]⟩
    have hγt : γ t = α M t := h_ev.eq_of_nhds
    rw [hγt]
    exact hM_deriv.congr_of_eventuallyEq h_ev

private theorem global_existence {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    {a b : Fin n → Fin n → ℝ} {f g : Fin n → ℝ × ℝ → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (f i)) (hg : ∀ i, ContDiff ℝ 1 (g i))
    (hSub : OMA.S_mo_176435.IsSubtangential c a b f g) :
    OMA.S_mo_176435.HasGlobalForwardSolutions c a b f g := by
  intro x₀ y₀ hx₀
  let V := vecField a b f g
  have hV : ContDiff ℝ 1 V := contDiff_vecField a b f g hf hg
  obtain ⟨R, hR⟩ := statePolytope_bounded c
  obtain ⟨L, B, hLipV, hBoundV⟩ := exists_lipschitz_and_bound_closedBall V hV R
  let W : StateSpace n → StateSpace n := fun z => V (projPolytope hn hc z)
  have hLipW : LipschitzWith L W := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_
    calc dist (V (projPolytope hn hc z₁)) (V (projPolytope hn hc z₂))
      _ ≤ L * dist (projPolytope hn hc z₁) (projPolytope hn hc z₂) :=
        hLipV.dist_le_mul _ (hR _ (projPolytope_mem hn hc z₁)) _ (hR _ (projPolytope_mem hn hc z₂))
      _ ≤ L * dist z₁ z₂ := by
        gcongr
        simpa [dist_eq_norm] using norm_projPolytope_sub_le hn hc z₁ z₂
  have hBoundW : ∀ z : StateSpace n, ‖W z‖ ≤ B :=
    fun z => hBoundV _ (hR _ (projPolytope_mem hn hc z))
  let z₀ : StateSpace n := ofXY x₀ y₀
  have hz₀ : z₀ ∈ statePolytope c := ofXY_mem_statePolytope_iff.mpr hx₀
  obtain ⟨γ, hγ0, hγ_deriv⟩ := exists_global_solution_bounded_lipschitz hLipW hBoundW z₀
  have hγ_mem : ∀ t ∈ Ici (0 : ℝ), γ t ∈ statePolytope c := by
    intro t ht
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
    · rwa [hγ0]
    · refine mem_statePolytope_of_deriv_le (K := 0) hn hc
        (fun s _ => (hγ_deriv s).continuousAt.continuousWithinAt)
        (fun s _ => (hγ_deriv s).hasDerivWithinAt)
        (by rwa [hγ0])
        (fun s _ => ?_)
        t ⟨ht_pos.le, le_rfl⟩
      have hsub := inner_sub_projPolytope_vecField_le_zero hn hc hSub (γ s)
      dsimp [W, V]
      linarith [sq_nonneg ‖γ s - projPolytope hn hc (γ s)‖]
  let x : ℝ → Fin n → ℝ := fun t => toX (γ t)
  let y : ℝ → Fin n → ℝ := fun t => toY (γ t)
  refine ⟨x, y, by simp [x, hγ0, z₀], by simp [y, hγ0, z₀], ?_, ?_⟩
  · rw [isSolutionOn_iff_vecField]
    intro t ht
    have hmem_t : γ t ∈ statePolytope c := hγ_mem t ht
    have hW_eq : W (γ t) = V (γ t) := by
      dsimp [W]
      rw [projPolytope_eq_self hn hc hmem_t]
    simpa [x, y, V, hW_eq] using (hγ_deriv t).hasDerivWithinAt
  · intro t ht
    exact mem_statePolytope_iff.mp (hγ_mem t ht)

theorem main_proof :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (c : Fin n → ℝ), (∀ i, 0 ≤ c i) →
    ∀ (a b : Fin n → Fin n → ℝ), (∀ i j, 0 ≤ a i j) → (∀ i j, 0 ≤ b i j) →
    ∀ (f g : Fin n → ℝ × ℝ → ℝ),
      (∀ i, ContDiff ℝ 1 (f i)) → (∀ i, ContDiff ℝ 1 (g i)) →
      ((OMA.S_mo_176435.IsPositivelyInvariant c a b f g ↔
          OMA.S_mo_176435.IsSubtangential c a b f g) ∧
       (OMA.S_mo_176435.IsPositivelyInvariant c a b f g →
          OMA.S_mo_176435.HasGlobalForwardSolutions c a b f g)) := by
  intro n hn c hc a b _ha _hb f g hf hg
  refine ⟨⟨necessity hf hg, sufficiency hn hc hf hg⟩, ?_⟩
  intro hInv
  exact global_existence hn hc hf hg (necessity hf hg hInv)

end OMA.P_mo_176435

theorem OMA.solution : type_of% @OMA.S_mo_176435.main :=
  OMA.P_mo_176435.main_proof
