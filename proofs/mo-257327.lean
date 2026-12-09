import OMAStatements.S_mo_257327

-- Problem: Question on this extension of abelian topological groups (mo-257327)
-- Upstream: statements/mo-257327.lean (declaration OMA.S_mo_257327.main)
-- Credit: @shirasemory

namespace OMA.P_mo_257327

open Filter Topology

private def dropTail (k : ℕ) : (ℕ → ℝ) →+ (ℕ → ℝ) where
  toFun x i := if i < k then 0 else x i
  map_zero' := by ext i; simp
  map_add' x y := by ext i; by_cases hi : i < k <;> simp [hi]

private lemma dropTail_of_tail (k : ℕ) {x : ℕ → ℝ} (hx : ∀ i < k, x i = 0) :
    dropTail k x = x := by
  ext i
  by_cases hi : i < k
  · simp [dropTail, hi, hx i hi]
  · simp [dropTail, hi]

private lemma dropTail_smul (k : ℕ) (c : ℝ) (x : ℕ → ℝ) :
    dropTail k (c • x) = c • dropTail k x := by
  ext i
  by_cases hi : i < k <;> simp [dropTail, hi]

private lemma dropTail_idemp (k : ℕ) (x : ℕ → ℝ) :
    dropTail k (dropTail k x) = dropTail k x := by
  ext i
  by_cases hi : i < k <;> simp [dropTail, hi]

private lemma dropTail_eq_zero_lt (k : ℕ) (x : ℕ → ℝ) {i : ℕ} (hi : i < k) :
    dropTail k x i = 0 := by
  simp [dropTail, hi]

private lemma floor_dyadic_dist (t : ℝ) (n : ℕ) :
    |(⌊t * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n - t| ≤ (2 : ℝ)⁻¹ ^ n := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h1 : (⌊t * (2 : ℝ) ^ n⌋ : ℝ) ≤ t * (2 : ℝ) ^ n := Int.floor_le _
  have h2 : t * (2 : ℝ) ^ n - 1 < (⌊t * (2 : ℝ) ^ n⌋ : ℝ) := by
    linarith [Int.lt_floor_add_one (t * (2 : ℝ) ^ n)]
  have hle : (⌊t * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n - t ≤ 0 := by
    rw [sub_nonpos, div_le_iff₀ hpow]
    exact h1
  have hge : -((2 : ℝ)⁻¹ ^ n) < (⌊t * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n - t := by
    rw [inv_pow]
    have hdiv : (t * (2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n < (⌊t * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n :=
      div_lt_div_of_pos_right h2 hpow
    have hsimp : (t * (2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n = t - ((2 : ℝ) ^ n)⁻¹ := by
      field_simp
    linarith
  rw [abs_le]
  constructor <;> linarith

private lemma continuous_pi_single (i : ℕ) :
    Continuous (fun t : ℝ => (Pi.single i t : ℕ → ℝ)) :=
  continuous_pi fun j => by
    by_cases hj : j = i
    · subst hj
      exact continuous_id.congr fun t => by simp
    · exact (continuous_const (y := (0 : ℝ))).congr fun t => by simp [hj]

private lemma additive_bounded_near_zero_continuous (ψ : ℝ →+ ℝ) {δ C : ℝ} (hδ : 0 < δ)
    (hbdd : ∀ t : ℝ, |t| < δ → |ψ t| ≤ C) : Continuous ψ := by
  apply continuous_of_continuousAt_zero ψ
  rw [ContinuousAt, map_zero, Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ : ∃ M : ℕ, C / ε < (M : ℝ) := exists_nat_gt (C / ε)
  have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  refine ⟨δ / ((M : ℝ) + 1), div_pos hδ hMpos, fun t ht => ?_⟩
  rw [Real.dist_eq, sub_zero] at ht ⊢
  have hMt : |((M + 1 : ℕ) : ℝ) * t| < δ := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((M + 1 : ℕ) : ℝ))]
    have hcast : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; rfl
    rw [hcast]
    exact (lt_div_iff₀' hMpos).1 ht
  have hle : |ψ (((M + 1 : ℕ) : ℝ) * t)| ≤ C := hbdd _ hMt
  have hmul : ψ (((M + 1 : ℕ) : ℝ) * t) = ((M + 1 : ℕ) : ℝ) * ψ t := by
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul]
  rw [hmul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((M + 1 : ℕ) : ℝ))] at hle
  have hcast : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; rfl
  rw [hcast] at hle
  have hC_lt : C < ((M : ℝ) + 1) * ε := by
    have : C < (M : ℝ) * ε := (div_lt_iff₀ hε).1 hM
    nlinarith
  nlinarith

private def consEquiv : (ℝ × (ℕ → ℝ)) ≃ₜ+ (ℕ → ℝ) where
  toFun p n := match n with
    | 0 => p.1
    | m + 1 => p.2 m
  invFun f := (f 0, fun m => f (m + 1))
  left_inv p := by ext <;> rfl
  right_inv f := by
    ext n
    cases n <;> rfl
  map_add' p q := by
    ext n
    cases n <;> rfl
  continuous_toFun := continuous_pi fun n => by
    cases n with
    | zero => exact continuous_fst
    | succ m => exact (continuous_apply m).comp continuous_snd
  continuous_invFun := (continuous_apply 0).prodMk
    (continuous_pi fun m => continuous_apply (m + 1))

section Extension

variable {G : Type} [AddCommGroup G] [TopologicalSpace G]
variable (N : AddSubgroup G) (eN : N ≃ₜ+ ℝ) (eQ : (G ⧸ N) ≃ₜ+ (ℕ → ℝ))

private def piMap : G →+ (ℕ → ℝ) :=
  eQ.toAddMonoidHom.comp (QuotientAddGroup.mk' N)

private def iotaMap : ℝ →+ G :=
  N.subtype.comp eN.symm.toAddMonoidHom

private lemma piMap_continuous : Continuous (piMap N eQ) :=
  eQ.continuous.comp continuous_quot_mk

private lemma piMap_surjective : Function.Surjective (piMap N eQ) :=
  eQ.surjective.comp (QuotientAddGroup.mk'_surjective N)

private lemma piMap_eq_zero_iff (g : G) : piMap N eQ g = 0 ↔ g ∈ N := by
  change eQ (QuotientAddGroup.mk' N g) = 0 ↔ g ∈ N
  rw [map_eq_zero_iff eQ eQ.injective]
  exact QuotientAddGroup.eq_zero_iff g

private lemma iotaMap_continuous : Continuous (iotaMap N eN) :=
  continuous_subtype_val.comp eN.symm.continuous

private lemma iotaMap_mem (r : ℝ) : iotaMap N eN r ∈ N :=
  (eN.symm r).2

private lemma piMap_iotaMap (r : ℝ) : piMap N eQ (iotaMap N eN r) = 0 :=
  (piMap_eq_zero_iff N eQ _).2 (iotaMap_mem N eN r)

private lemma iotaMap_eN (g : G) (hg : g ∈ N) : iotaMap N eN (eN ⟨g, hg⟩) = g := by
  change ((eN.symm (eN ⟨g, hg⟩) : N) : G) = g
  simp

private lemma eN_iotaMap (r : ℝ) : eN ⟨iotaMap N eN r, iotaMap_mem N eN r⟩ = r := by
  change eN (eN.symm r) = r
  simp

private lemma exists_open_nhds_ker_lt (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Set G, IsOpen U ∧ (0 : G) ∈ U ∧
      ∀ g ∈ U, ∀ hg : g ∈ N, |eN ⟨g, hg⟩| < ε := by
  have hopenN : IsOpen (eN ⁻¹' Set.Ioo (-ε) ε) :=
    isOpen_Ioo.preimage eN.continuous
  rw [isOpen_induced_iff] at hopenN
  rcases hopenN with ⟨U, hUopen, hUeq⟩
  refine ⟨U, hUopen, ?_, ?_⟩
  · have h0 : (0 : N) ∈ (Subtype.val : N → G) ⁻¹' U := by
      rw [hUeq]
      simp [hε]
    exact h0
  · intro g hgU hgN
    have hm : (⟨g, hgN⟩ : N) ∈ (Subtype.val : N → G) ⁻¹' U := hgU
    rw [hUeq] at hm
    exact abs_lt.2 hm

private lemma exists_pos_iota_subset {V : Set G} (hVopen : IsOpen V) (hV0 : (0 : G) ∈ V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, |r| ≤ ε → iotaMap N eN r ∈ V := by
  have hpre : IsOpen (iotaMap N eN ⁻¹' V) := hVopen.preimage (iotaMap_continuous N eN)
  have h0 : (0 : ℝ) ∈ iotaMap N eN ⁻¹' V := by
    change iotaMap N eN 0 ∈ V
    simpa using hV0
  rcases Metric.isOpen_iff.1 hpre 0 h0 with ⟨δ, hδ, hball⟩
  refine ⟨δ / 2, half_pos hδ, fun r hr => ?_⟩
  apply hball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  linarith

-- Part 1: Unique 2-divisibility

section Divisibility

include N eN eQ

private lemma existsUnique_half (g : G) : ∃! h : G, h + h = g := by
  rcases piMap_surjective N eQ ((2⁻¹ : ℝ) • piMap N eQ g) with ⟨h0, hh0⟩
  have hdiff_mem : g - (h0 + h0) ∈ N := by
    rw [← piMap_eq_zero_iff N eQ]
    ext i
    simp [map_sub, map_add, hh0]
    ring
  let r : ℝ := eN ⟨g - (h0 + h0), hdiff_mem⟩
  refine ⟨h0 + iotaMap N eN (r / 2), ?_, ?_⟩
  · have hsum : iotaMap N eN (r / 2) + iotaMap N eN (r / 2) = g - (h0 + h0) := by
      rw [← map_add, add_halves]
      exact iotaMap_eN N eN (g - (h0 + h0)) hdiff_mem
    calc
      (h0 + iotaMap N eN (r / 2)) + (h0 + iotaMap N eN (r / 2))
          = (h0 + h0) + (iotaMap N eN (r / 2) + iotaMap N eN (r / 2)) := by abel
      _ = (h0 + h0) + (g - (h0 + h0)) := by rw [hsum]
      _ = g := by abel
  · intro h hh
    have h2 : (h - (h0 + iotaMap N eN (r / 2))) + (h - (h0 + iotaMap N eN (r / 2))) = 0 := by
      have hsum : iotaMap N eN (r / 2) + iotaMap N eN (r / 2) = g - (h0 + h0) := by
        rw [← map_add, add_halves]
        exact iotaMap_eN N eN (g - (h0 + h0)) hdiff_mem
      have heq : (h0 + iotaMap N eN (r / 2)) + (h0 + iotaMap N eN (r / 2)) = g := by
        calc
          (h0 + iotaMap N eN (r / 2)) + (h0 + iotaMap N eN (r / 2))
              = (h0 + h0) + (iotaMap N eN (r / 2) + iotaMap N eN (r / 2)) := by abel
          _ = (h0 + h0) + (g - (h0 + h0)) := by rw [hsum]
          _ = g := by abel
      calc
        (h - (h0 + iotaMap N eN (r / 2))) + (h - (h0 + iotaMap N eN (r / 2)))
            = (h + h) - ((h0 + iotaMap N eN (r / 2)) + (h0 + iotaMap N eN (r / 2))) := by abel
        _ = g - g := by rw [hh, heq]
        _ = 0 := sub_self g
    have hmem : h - (h0 + iotaMap N eN (r / 2)) ∈ N := by
      rw [← piMap_eq_zero_iff N eQ]
      ext i
      have hi := congrFun (congrArg (piMap N eQ) h2) i
      simp only [map_add, Pi.add_apply, map_zero, Pi.zero_apply] at hi ⊢
      linarith
    have hr0 : eN ⟨h - (h0 + iotaMap N eN (r / 2)), hmem⟩ = 0 := by
      have h2N : (⟨h - (h0 + iotaMap N eN (r / 2)), hmem⟩ : N) +
          ⟨h - (h0 + iotaMap N eN (r / 2)), hmem⟩ = 0 := by
        ext
        exact h2
      have h2R := congrArg eN h2N
      rw [map_add, map_zero] at h2R
      linarith
    have hsub0 : h - (h0 + iotaMap N eN (r / 2)) = 0 := by
      have := iotaMap_eN N eN (h - (h0 + iotaMap N eN (r / 2))) hmem
      rw [hr0, map_zero] at this
      exact this.symm
    exact sub_eq_zero.1 hsub0

private noncomputable def halfFn (g : G) : G :=
  Classical.choose (existsUnique_half N eN eQ g)

private lemma halfFn_add_self (g : G) : halfFn N eN eQ g + halfFn N eN eQ g = g :=
  (Classical.choose_spec (existsUnique_half N eN eQ g)).1

private lemma halfFn_unique {g h : G} (hh : h + h = g) : h = halfFn N eN eQ g :=
  (Classical.choose_spec (existsUnique_half N eN eQ g)).2 h hh

private noncomputable def halfHom : G →+ G where
  toFun := halfFn N eN eQ
  map_zero' := (halfFn_unique N eN eQ (add_zero (0 : G))).symm
  map_add' x y := by
    symm
    apply halfFn_unique N eN eQ
    calc
      (halfFn N eN eQ x + halfFn N eN eQ y) + (halfFn N eN eQ x + halfFn N eN eQ y)
          = (halfFn N eN eQ x + halfFn N eN eQ x) + (halfFn N eN eQ y + halfFn N eN eQ y) := by abel
      _ = x + y := by rw [halfFn_add_self, halfFn_add_self]

private lemma halfHom_add_self (g : G) : halfHom N eN eQ g + halfHom N eN eQ g = g :=
  halfFn_add_self N eN eQ g

private lemma two_nsmul_halfHom (g : G) : 2 • halfHom N eN eQ g = g := by
  rw [two_nsmul, halfHom_add_self]

private lemma piMap_halfHom (g : G) :
    piMap N eQ (halfHom N eN eQ g) = (2⁻¹ : ℝ) • piMap N eQ g := by
  ext i
  have hi := congrFun (congrArg (piMap N eQ) (halfHom_add_self N eN eQ g)) i
  simp [map_add] at hi ⊢
  linarith

private lemma halfHom_iotaMap (r : ℝ) :
    halfHom N eN eQ (iotaMap N eN r) = iotaMap N eN (r / 2) := by
  symm
  apply halfFn_unique N eN eQ
  rw [← map_add, add_halves]

private noncomputable def halfPow (m : ℕ) : G →+ G :=
  Nat.rec (AddMonoidHom.id G) (fun _ ih => (halfHom N eN eQ).comp ih) m

private lemma halfPow_zero (g : G) : halfPow N eN eQ 0 g = g := rfl

private lemma halfPow_succ (m : ℕ) (g : G) :
    halfPow N eN eQ (m + 1) g = halfHom N eN eQ (halfPow N eN eQ m g) := rfl

private lemma halfPow_add (m n : ℕ) (g : G) :
    halfPow N eN eQ (m + n) g = halfPow N eN eQ n (halfPow N eN eQ m g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, halfPow_succ, halfPow_succ, ih]

private lemma two_nsmul_halfPow_succ (m : ℕ) (g : G) :
    2 • halfPow N eN eQ (m + 1) g = halfPow N eN eQ m g := by
  rw [halfPow_succ, two_nsmul_halfHom]

private lemma pow_two_nsmul_halfPow (m : ℕ) (g : G) :
    (2 ^ m) • halfPow N eN eQ m g = g := by
  induction m with
  | zero => simp [halfPow_zero]
  | succ m ih =>
    rw [pow_succ', mul_nsmul, two_nsmul_halfPow_succ, ih]

private lemma piMap_halfPow (m : ℕ) (g : G) :
    piMap N eQ (halfPow N eN eQ m g) = ((2 : ℝ)⁻¹ ^ m) • piMap N eQ g := by
  induction m with
  | zero => simp [halfPow_zero]
  | succ m ih =>
    rw [halfPow_succ, piMap_halfHom, ih, smul_smul, pow_succ']

private lemma halfPow_iotaMap (m : ℕ) (r : ℝ) :
    halfPow N eN eQ m (iotaMap N eN r) = iotaMap N eN (r / (2 : ℝ) ^ m) := by
  induction m with
  | zero => simp [halfPow_zero]
  | succ m ih =>
    rw [halfPow_succ, ih, halfHom_iotaMap, div_div, pow_succ]

-- Part 2: Splitting a single coordinate line R -> G

private noncomputable def dyadicMap (g0 : G) (a : ℤ) (m : ℕ) : G :=
  a • halfPow N eN eQ m g0

private lemma dyadicMap_zero (g0 : G) (m : ℕ) : dyadicMap N eN eQ g0 0 m = 0 := by
  simp [dyadicMap]

private lemma dyadicMap_neg (g0 : G) (a : ℤ) (m : ℕ) :
    dyadicMap N eN eQ g0 (-a) m = -dyadicMap N eN eQ g0 a m := by
  simp [dyadicMap]

private lemma dyadicMap_add (g0 : G) (a b : ℤ) (m : ℕ) :
    dyadicMap N eN eQ g0 (a + b) m = dyadicMap N eN eQ g0 a m + dyadicMap N eN eQ g0 b m := by
  simp [dyadicMap, add_zsmul]

private lemma dyadicMap_sub (g0 : G) (a b : ℤ) (m : ℕ) :
    dyadicMap N eN eQ g0 (a - b) m = dyadicMap N eN eQ g0 a m - dyadicMap N eN eQ g0 b m := by
  unfold dyadicMap
  rw [sub_eq_add_neg, add_zsmul, neg_zsmul, sub_eq_add_neg]

private lemma dyadicMap_scale (g0 : G) (a : ℤ) (m k : ℕ) :
    dyadicMap N eN eQ g0 (a * (2 : ℤ) ^ k) (m + k) = dyadicMap N eN eQ g0 a m := by
  unfold dyadicMap
  rw [mul_zsmul, halfPow_add]
  have h1 : ((2 : ℤ) ^ k) • halfPow N eN eQ k (halfPow N eN eQ m g0) = halfPow N eN eQ m g0 := by
    rw [show (2 : ℤ) ^ k = ((2 ^ k : ℕ) : ℤ) by push_cast; rfl, natCast_zsmul]
    exact pow_two_nsmul_halfPow N eN eQ k _
  rw [h1]

private lemma piMap_dyadicMap (i : ℕ) (g0 : G) (hg0 : piMap N eQ g0 = Pi.single i (1 : ℝ))
    (a : ℤ) (m : ℕ) :
    piMap N eQ (dyadicMap N eN eQ g0 a m) = Pi.single i ((a : ℝ) / (2 : ℝ) ^ m) := by
  unfold dyadicMap
  rw [map_zsmul, piMap_halfPow, hg0]
  ext j
  by_cases hj : j = i
  · subst hj
    simp [div_eq_mul_inv, inv_pow, mul_comm]
  · simp [hj]

end Divisibility

section TopGroup

variable [IsTopologicalAddGroup G]

private lemma piMap_isOpenMap : IsOpenMap (piMap N eQ) :=
  eQ.toHomeomorph.isOpenMap.comp QuotientAddGroup.isOpenMap_coe

private lemma exists_symm_open_sum2 {U : Set G} (hUopen : IsOpen U) (hU0 : (0 : G) ∈ U) :
    ∃ V : Set G, IsOpen V ∧ (0 : G) ∈ V ∧ (∀ g ∈ V, -g ∈ V) ∧
      ∀ a ∈ V, ∀ b ∈ V, a + b ∈ U := by
  have hU : U ∈ 𝓝 (0 : G) := hUopen.mem_nhds hU0
  rcases exists_open_nhds_zero_add_subset hU with ⟨W, hWopen, hW0, hWadd⟩
  refine ⟨W ∩ (-W), hWopen.inter hWopen.neg, ⟨hW0, by simpa using hW0⟩, ?_, ?_⟩
  · intro g ⟨hg1, hg2⟩
    refine ⟨?_, ?_⟩
    · simpa using hg2
    · simpa using hg1
  · intro a ⟨ha, _⟩ b ⟨hb, _⟩
    exact hWadd (Set.add_mem_add ha hb)

private lemma exists_symm_open_sum3 {U : Set G} (hUopen : IsOpen U) (hU0 : (0 : G) ∈ U) :
    ∃ V : Set G, IsOpen V ∧ (0 : G) ∈ V ∧ (∀ g ∈ V, -g ∈ V) ∧
      ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a + b + c ∈ U := by
  rcases exists_symm_open_sum2 hUopen hU0 with ⟨W, hWopen, hW0, _, hW2⟩
  rcases exists_symm_open_sum2 hWopen hW0 with ⟨V, hVopen, hV0, hVsymm, hV2⟩
  refine ⟨V ∩ W, hVopen.inter hWopen, ⟨hV0, hW0⟩, ?_, ?_⟩
  · intro g ⟨hgV, hgW⟩
    have hneg : -g ∈ V := hVsymm g hgV
    refine ⟨hneg, ?_⟩
    have h0 : (-g) + 0 ∈ W := hV2 (-g) hneg 0 hV0
    simpa using h0
  · intro a ⟨haV, _⟩ b ⟨hbV, _⟩ c ⟨_, hcW⟩
    exact hW2 (a + b) (hV2 a haV b hbV) c hcW

section TopGroupConstruction

include N eN eQ

private lemma dyadicMap_cont_zero (i : ℕ) (g0 : G) (hg0 : piMap N eQ g0 = Pi.single i (1 : ℝ))
    {U : Set G} (hUopen : IsOpen U) (hU0 : (0 : G) ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (a : ℤ) (m : ℕ), |(a : ℝ) / (2 : ℝ) ^ m| < δ →
      dyadicMap N eN eQ g0 a m ∈ U := by
  rcases exists_symm_open_sum2 hUopen hU0 with ⟨V, hVopen, hV0, hVsymm, hV2⟩
  rcases exists_pos_iota_subset N eN hVopen hV0 with ⟨ε0, hε0, hε0_sub⟩
  let ε : ℝ := ε0 / 4
  have hε : 0 < ε := by positivity
  rcases exists_open_nhds_ker_lt N eN ε hε with ⟨U1, hU1open, hU10, hU1ker⟩
  rcases exists_symm_open_sum3 hU1open hU10 with ⟨W0, hW0open, hW00, hW0symm, hW03⟩
  let W : Set G := W0 ∩ V
  have hWopen : IsOpen W := hW0open.inter hVopen
  have hW0 : (0 : G) ∈ W := ⟨hW00, hV0⟩
  have hWsymm : ∀ g ∈ W, -g ∈ W := fun g ⟨h1, h2⟩ => ⟨hW0symm g h1, hVsymm g h2⟩
  have hW3 : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, a + b + c ∈ U1 :=
    fun a ha b hb c hc => hW03 a ha.1 b hb.1 c hc.1
  have hpiW : IsOpen (piMap N eQ '' W) := piMap_isOpenMap N eQ W hWopen
  have hpre : IsOpen {t : ℝ | Pi.single i t ∈ piMap N eQ '' W} :=
    hpiW.preimage (continuous_pi_single i)
  have h0pre : (0 : ℝ) ∈ {t : ℝ | Pi.single i t ∈ piMap N eQ '' W} := by
    refine ⟨0, hW0, ?_⟩
    simp
  rcases Metric.isOpen_iff.1 hpre 0 h0pre with ⟨η, hη, hηball⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (2 : ℝ)⁻¹ ^ K < η := exists_pow_lt_of_lt_one hη (by norm_num)
  let L : ℝ := (2 : ℝ)⁻¹ ^ K
  have hLpos : 0 < L := by positivity
  have hLsub : ∀ x : ℝ, 0 ≤ x → x ≤ L → ∃ w ∈ W, piMap N eQ w = Pi.single i x := by
    intro x hx0 hxL
    have hxball : x ∈ Metric.ball (0 : ℝ) η := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx0]
      exact lt_of_le_of_lt hxL hK
    exact hηball hxball
  let s : ℝ → G := fun x =>
    if hx : x = 0 then 0
    else if hxI : 0 ≤ x ∧ x ≤ L then Classical.choose (hLsub x hxI.1 hxI.2)
    else 0
  have hs0 : s 0 = 0 := by simp [s]
  have hs_mem : ∀ x : ℝ, 0 ≤ x → x ≤ L → s x ∈ W := by
    intro x hx0 hxL
    by_cases hx : x = 0
    · subst hx; simpa [hs0] using hW0
    · simp only [s, hx, ↓reduceDIte, hx0, hxL, and_self]
      exact (Classical.choose_spec (hLsub x hx0 hxL)).1
  have hs_pi : ∀ x : ℝ, 0 ≤ x → x ≤ L → piMap N eQ (s x) = Pi.single i x := by
    intro x hx0 hxL
    by_cases hx : x = 0
    · subst hx; simp [hs0]
    · simp only [s, hx, ↓reduceDIte, hx0, hxL, and_self]
      exact (Classical.choose_spec (hLsub x hx0 hxL)).2
  let h0 : G := s L
  have hh0_pi : piMap N eQ h0 = Pi.single i L := hs_pi L (le_of_lt hLpos) le_rfl
  have hdiff_mem : ∀ (j a : ℕ), a ≤ 2 ^ j →
      a • halfPow N eN eQ j h0 - s ((a : ℝ) / (2 : ℝ) ^ j * L) ∈ N := by
    intro j a ha
    rw [← piMap_eq_zero_iff N eQ, map_sub, map_nsmul, piMap_halfPow, hh0_pi]
    have hx0 : 0 ≤ (a : ℝ) / (2 : ℝ) ^ j * L := by positivity
    have hxL : (a : ℝ) / (2 : ℝ) ^ j * L ≤ L := by
      have haR : (a : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast ha
      have hdiv : (a : ℝ) / (2 : ℝ) ^ j ≤ 1 := (div_le_one (by positivity)).2 haR
      nlinarith
    rw [hs_pi _ hx0 hxL]
    ext idx
    by_cases hidx : idx = i
    · subst hidx
      simp [div_eq_mul_inv, inv_pow]
      ring
    · simp [hidx]
  let f : (j a : ℕ) → a ≤ 2 ^ j → ℝ := fun j a ha =>
    eN ⟨a • halfPow N eN eQ j h0 - s ((a : ℝ) / (2 : ℝ) ^ j * L), hdiff_mem j a ha⟩
  have hf_bound : ∀ (j a : ℕ) (ha : a ≤ 2 ^ j), |f j a ha| < 3 * ε := by
    intro j
    induction j with
    | zero =>
      intro a ha
      have ha_cases : a = 0 ∨ a = 1 := by omega
      rcases ha_cases with rfl | rfl
      · have : f 0 0 ha = 0 := by
          simp [f, hs0]
        rw [this, abs_zero]
        linarith
      · have : f 0 1 ha = 0 := by
          simp [f, halfPow_zero, h0]
        rw [this, abs_zero]
        linarith
    | succ j ih =>
      have hsub1 : ∀ (a : ℕ) (ha : a ≤ 2 ^ j),
          |f (j + 1) a (le_trans ha (Nat.pow_le_pow_right (by omega) (Nat.le_succ j)))| < 2 * ε := by
        intro a ha
        have ha' : a ≤ 2 ^ (j + 1) := le_trans ha (Nat.pow_le_pow_right (by omega) (Nat.le_succ j))
        let x : ℝ := (a : ℝ) / (2 : ℝ) ^ (j + 1) * L
        have hx0 : 0 ≤ x := by positivity
        have hxL : x ≤ L := by
          have haR : (a : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast ha'
          have hdiv : (a : ℝ) / (2 : ℝ) ^ (j + 1) ≤ 1 := (div_le_one (by positivity)).2 haR
          nlinarith
        have h2x : (a : ℝ) / (2 : ℝ) ^ j * L = 2 * x := by
          simp only [x, pow_succ]
          field_simp
        have h2x0 : 0 ≤ 2 * x := by linarith
        have h2xL : 2 * x ≤ L := by
          rw [← h2x]
          have haR : (a : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast ha
          have hdiv : (a : ℝ) / (2 : ℝ) ^ j ≤ 1 := (div_le_one (by positivity)).2 haR
          nlinarith
        have hrelG :
            (a • halfPow N eN eQ (j + 1) h0 - s x) + (a • halfPow N eN eQ (j + 1) h0 - s x) -
              (a • halfPow N eN eQ j h0 - s (2 * x)) =
            s (2 * x) + (-s x) + (-s x) := by
          have h2a : a • halfPow N eN eQ (j + 1) h0 + a • halfPow N eN eQ (j + 1) h0 =
              a • halfPow N eN eQ j h0 := by
            rw [← two_nsmul, ← mul_nsmul, mul_comm, mul_nsmul, two_nsmul_halfPow_succ]
          calc
            (a • halfPow N eN eQ (j + 1) h0 - s x) + (a • halfPow N eN eQ (j + 1) h0 - s x) -
                (a • halfPow N eN eQ j h0 - s (2 * x))
                = (a • halfPow N eN eQ (j + 1) h0 + a • halfPow N eN eQ (j + 1) h0 -
                    a • halfPow N eN eQ j h0) + (s (2 * x) + (-s x) + (-s x)) := by abel
            _ = 0 + (s (2 * x) + (-s x) + (-s x)) := by rw [h2a, sub_self]
            _ = s (2 * x) + (-s x) + (-s x) := zero_add _
        have hrelU1 : s (2 * x) + (-s x) + (-s x) ∈ U1 :=
          hW3 (s (2 * x)) (hs_mem (2 * x) h2x0 h2xL) (-s x) (hWsymm _ (hs_mem x hx0 hxL))
            (-s x) (hWsymm _ (hs_mem x hx0 hxL))
        have hrelN : s (2 * x) + (-s x) + (-s x) ∈ N := by
          rw [← hrelG]
          have hm1 := hdiff_mem (j + 1) a ha'
          have hm2 := hdiff_mem j a ha
          rw [h2x] at hm2
          exact N.sub_mem (N.add_mem hm1 hm1) hm2
        have hrel_lt : |eN ⟨s (2 * x) + (-s x) + (-s x), hrelN⟩| < ε :=
          hU1ker _ hrelU1 hrelN
        have hrel_eq : eN ⟨s (2 * x) + (-s x) + (-s x), hrelN⟩ =
            2 * f (j + 1) a ha' - f j a ha := by
          have hsubN : (⟨s (2 * x) + (-s x) + (-s x), hrelN⟩ : N) =
              ⟨a • halfPow N eN eQ (j + 1) h0 - s x, hdiff_mem (j + 1) a ha'⟩ +
              ⟨a • halfPow N eN eQ (j + 1) h0 - s x, hdiff_mem (j + 1) a ha'⟩ -
              ⟨a • halfPow N eN eQ j h0 - s ((a : ℝ) / (2 : ℝ) ^ j * L), hdiff_mem j a ha⟩ := by
            ext
            change s (2 * x) + (-s x) + (-s x) =
              (a • halfPow N eN eQ (j + 1) h0 - s x) + (a • halfPow N eN eQ (j + 1) h0 - s x) -
              (a • halfPow N eN eQ j h0 - s ((a : ℝ) / (2 : ℝ) ^ j * L))
            rw [h2x, hrelG]
          rw [hsubN, map_sub, map_add]
          dsimp [f, x]
          ring
        rw [hrel_eq] at hrel_lt
        have hih := ih a ha
        have htri : |2 * f (j + 1) a ha'| ≤ |2 * f (j + 1) a ha' - f j a ha| + |f j a ha| := by
          simpa [sub_add_cancel] using abs_add_le (2 * f (j + 1) a ha' - f j a ha) (f j a ha)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
        linarith
      intro a ha
      by_cases hle : a ≤ 2 ^ j
      · have := hsub1 a hle
        linarith
      · let b : ℕ := 2 ^ (j + 1) - a
        have hb : b ≤ 2 ^ j := by
          have : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ, mul_two]
          omega
        have hb' : b ≤ 2 ^ (j + 1) := le_trans hb (Nat.pow_le_pow_right (by omega) (Nat.le_succ j))
        have hab : a + b = 2 ^ (j + 1) := by omega
        let x : ℝ := (a : ℝ) / (2 : ℝ) ^ (j + 1) * L
        let y : ℝ := (b : ℝ) / (2 : ℝ) ^ (j + 1) * L
        have hx0 : 0 ≤ x := by positivity
        have hxL : x ≤ L := by
          have haR : (a : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast ha
          have hdiv : (a : ℝ) / (2 : ℝ) ^ (j + 1) ≤ 1 := (div_le_one (by positivity)).2 haR
          nlinarith
        have hy0 : 0 ≤ y := by positivity
        have hyL : y ≤ L := by
          have hbR : (b : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast hb'
          have hdiv : (b : ℝ) / (2 : ℝ) ^ (j + 1) ≤ 1 := (div_le_one (by positivity)).2 hbR
          nlinarith
        have hrelG :
            (a • halfPow N eN eQ (j + 1) h0 - s x) + (b • halfPow N eN eQ (j + 1) h0 - s y) =
            s L + (-s x) + (-s y) := by
          have hsum : a • halfPow N eN eQ (j + 1) h0 + b • halfPow N eN eQ (j + 1) h0 = s L := by
            rw [← add_nsmul, hab, pow_two_nsmul_halfPow]
          calc
            (a • halfPow N eN eQ (j + 1) h0 - s x) + (b • halfPow N eN eQ (j + 1) h0 - s y)
                = (a • halfPow N eN eQ (j + 1) h0 + b • halfPow N eN eQ (j + 1) h0) +
                    (-s x) + (-s y) := by abel
            _ = s L + (-s x) + (-s y) := by rw [hsum]
        have hrelU1 : s L + (-s x) + (-s y) ∈ U1 :=
          hW3 (s L) (hs_mem L (le_of_lt hLpos) le_rfl) (-s x) (hWsymm _ (hs_mem x hx0 hxL))
            (-s y) (hWsymm _ (hs_mem y hy0 hyL))
        have hrelN : s L + (-s x) + (-s y) ∈ N := by
          rw [← hrelG]
          exact N.add_mem (hdiff_mem (j + 1) a ha) (hdiff_mem (j + 1) b hb')
        have hrel_lt : |eN ⟨s L + (-s x) + (-s y), hrelN⟩| < ε :=
          hU1ker _ hrelU1 hrelN
        have hrel_eq : eN ⟨s L + (-s x) + (-s y), hrelN⟩ =
            f (j + 1) a ha + f (j + 1) b hb' := by
          have hsubN : (⟨s L + (-s x) + (-s y), hrelN⟩ : N) =
              ⟨a • halfPow N eN eQ (j + 1) h0 - s x, hdiff_mem (j + 1) a ha⟩ +
              ⟨b • halfPow N eN eQ (j + 1) h0 - s y, hdiff_mem (j + 1) b hb'⟩ := by
            ext
            exact hrelG.symm
          rw [hsubN, map_add]
        rw [hrel_eq] at hrel_lt
        have hfb : |f (j + 1) b hb'| < 2 * ε := hsub1 b hb
        have htri : |f (j + 1) a ha| ≤ |f (j + 1) a ha + f (j + 1) b hb'| + |f (j + 1) b hb'| := by
          have h1 := abs_add_le (f (j + 1) a ha + f (j + 1) b hb') (-f (j + 1) b hb')
          simpa [abs_neg] using h1
        linarith
  have hr0_mem : halfPow N eN eQ K g0 - h0 ∈ N := by
    rw [← piMap_eq_zero_iff N eQ, map_sub, piMap_halfPow, hg0, hh0_pi]
    ext j
    by_cases hj : j = i
    · subst hj; simp [L]
    · simp [hj]
  let r0 : ℝ := eN ⟨halfPow N eN eQ K g0 - h0, hr0_mem⟩
  have hg0_eq : halfPow N eN eQ K g0 = h0 + iotaMap N eN r0 := by
    have := iotaMap_eN N eN (halfPow N eN eQ K g0 - h0) hr0_mem
    change iotaMap N eN r0 = halfPow N eN eQ K g0 - h0 at this
    rw [this]
    abel
  let δ : ℝ := min L (ε * L / (|r0| + 1))
  have hδpos : 0 < δ := by
    apply lt_min hLpos
    positivity
  have hnonneg_case : ∀ (a : ℕ) (m : ℕ), (a : ℝ) / (2 : ℝ) ^ m < δ →
      ∃ v1 ∈ V, ∃ v2 ∈ V, v1 + v2 = dyadicMap N eN eQ g0 (a : ℤ) m := by
    intro a m hlt
    have hltL : (a : ℝ) / (2 : ℝ) ^ m < L := lt_of_lt_of_le hlt (min_le_left _ _)
    by_cases ha0 : a = 0
    · subst ha0
      rw [Nat.cast_zero, dyadicMap_zero]
      exact ⟨0, hV0, 0, hV0, add_zero 0⟩
    · have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 ha0
      have hmK : K ≤ m := by
        by_contra hltK
        push Not at hltK
        have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ K := by
          exact_mod_cast Nat.pow_le_pow_right (by omega) (le_of_lt hltK)
        have hge : L ≤ (a : ℝ) / (2 : ℝ) ^ m := by
          have : L = 1 / (2 : ℝ) ^ K := by simp [L, inv_pow]
          rw [this]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [show (0 : ℝ) < (2 : ℝ) ^ K by positivity]
        linarith
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmK
      have ha_le : a ≤ 2 ^ j := by
        have h1 : (a : ℝ) / (2 : ℝ) ^ (K + j) < (2 : ℝ)⁻¹ ^ K := hltL
        have h2 : (a : ℝ) / ((2 : ℝ) ^ K * (2 : ℝ) ^ j) < 1 / (2 : ℝ) ^ K := by
          simpa [pow_add, inv_pow, one_div] using h1
        have h3 : (a : ℝ) < (2 : ℝ) ^ j := by
          have hKpos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
          have hjpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
          rw [div_lt_div_iff₀ (mul_pos hKpos hjpos) hKpos] at h2
          nlinarith
        exact_mod_cast le_of_lt h3
      let x : ℝ := (a : ℝ) / (2 : ℝ) ^ j * L
      have hx0 : 0 ≤ x := by positivity
      have hxL : x ≤ L := by
        have haR : (a : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast ha_le
        have hdiv : (a : ℝ) / (2 : ℝ) ^ j ≤ 1 := (div_le_one (by positivity)).2 haR
        nlinarith
      have hdecomp : dyadicMap N eN eQ g0 (a : ℤ) (K + j) =
          s x + iotaMap N eN (f j a ha_le + (a : ℝ) / (2 : ℝ) ^ j * r0) := by
        unfold dyadicMap
        rw [natCast_zsmul, halfPow_add, hg0_eq, map_add, nsmul_add, halfPow_iotaMap,
          map_add, ← map_nsmul (iotaMap N eN)]
        have hf_eq : iotaMap N eN (f j a ha_le) = a • halfPow N eN eQ j h0 - s x :=
          iotaMap_eN N eN _ (hdiff_mem j a ha_le)
        rw [hf_eq]
        have hsmul : a • (r0 / (2 : ℝ) ^ j) = (a : ℝ) / (2 : ℝ) ^ j * r0 := by
          rw [nsmul_eq_mul]
          ring
        rw [hsmul]
        abel
      rw [hdecomp]
      refine ⟨s x, (hs_mem x hx0 hxL).2,
        iotaMap N eN (f j a ha_le + (a : ℝ) / (2 : ℝ) ^ j * r0), ?_, rfl⟩
      apply hε0_sub
      have hfb : |f j a ha_le| < 3 * ε := hf_bound j a ha_le
      have hratio : (a : ℝ) / (2 : ℝ) ^ j < ε / (|r0| + 1) := by
        have hlt2 : (a : ℝ) / (2 : ℝ) ^ (K + j) < ε * L / (|r0| + 1) :=
          lt_of_lt_of_le hlt (min_le_right _ _)
        have hrewrite : (a : ℝ) / (2 : ℝ) ^ (K + j) = ((a : ℝ) / (2 : ℝ) ^ j) * L := by
          simp only [L, pow_add, inv_pow]
          ring
        rw [hrewrite] at hlt2
        have hmul : (a : ℝ) / (2 : ℝ) ^ j * L < (ε / (|r0| + 1)) * L := by
          simpa [mul_div_assoc, mul_comm, mul_left_comm] using hlt2
        exact lt_of_mul_lt_mul_right hmul (le_of_lt hLpos)
      have hterm2 : |(a : ℝ) / (2 : ℝ) ^ j * r0| ≤ ε := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (a : ℝ) / (2 : ℝ) ^ j)]
        have h1 : (a : ℝ) / (2 : ℝ) ^ j * |r0| ≤ ε / (|r0| + 1) * |r0| :=
          mul_le_mul_of_nonneg_right (le_of_lt hratio) (abs_nonneg r0)
        have h2 : ε / (|r0| + 1) * |r0| ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [abs_nonneg r0]
        linarith
      have htri : |f j a ha_le + (a : ℝ) / (2 : ℝ) ^ j * r0| ≤
          |f j a ha_le| + |(a : ℝ) / (2 : ℝ) ^ j * r0| := abs_add_le _ _
      have : 4 * ε = ε0 := by dsimp [ε]; ring
      linarith
  refine ⟨δ, hδpos, fun a m hlt => ?_⟩
  rcases Int.eq_nat_or_neg a with ⟨n, rfl | rfl⟩
  · have hlt' : (n : ℝ) / (2 : ℝ) ^ m < δ := by
      rw [Int.cast_natCast, abs_of_nonneg (by positivity)] at hlt
      exact hlt
    rcases hnonneg_case n m hlt' with ⟨v1, hv1, v2, hv2, heq⟩
    rw [← heq]
    exact hV2 v1 hv1 v2 hv2
  · have hlt' : (n : ℝ) / (2 : ℝ) ^ m < δ := by
      rw [Int.cast_neg, Int.cast_natCast, neg_div, abs_neg,
        abs_of_nonneg (by positivity)] at hlt
      exact hlt
    rcases hnonneg_case n m hlt' with ⟨v1, hv1, v2, hv2, heq⟩
    rw [dyadicMap_neg, ← heq, neg_add]
    exact hV2 (-v1) (hVsymm v1 hv1) (-v2) (hVsymm v2 hv2)

private noncomputable def dyadicApprox (g0 : G) (t : ℝ) (n : ℕ) : G :=
  dyadicMap N eN eQ g0 ⌊t * (2 : ℝ) ^ n⌋ n

private lemma dyadicApprox_cauchy (i : ℕ) (g0 : G) (hg0 : piMap N eQ g0 = Pi.single i (1 : ℝ))
    (t : ℝ) {V : Set G} (hVopen : IsOpen V) (hV0 : (0 : G) ∈ V) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ n ≥ M,
      dyadicApprox N eN eQ g0 t m - dyadicApprox N eN eQ g0 t n ∈ V := by
  rcases dyadicMap_cont_zero N eN eQ i g0 hg0 hVopen hV0 with ⟨δ, hδ, hcont⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (2 : ℝ)⁻¹ ^ M < δ / 2 :=
    exists_pow_lt_of_lt_one (half_pos hδ) (by norm_num)
  refine ⟨M, fun m hm n hn => ?_⟩
  let a : ℤ := ⌊t * (2 : ℝ) ^ m⌋ * (2 : ℤ) ^ n - ⌊t * (2 : ℝ) ^ n⌋ * (2 : ℤ) ^ m
  have hdiff_eq : dyadicApprox N eN eQ g0 t m - dyadicApprox N eN eQ g0 t n =
      dyadicMap N eN eQ g0 a (m + n) := by
    unfold dyadicApprox
    rw [← dyadicMap_scale N eN eQ g0 ⌊t * (2 : ℝ) ^ m⌋ m n]
    have h2 : dyadicMap N eN eQ g0 ⌊t * (2 : ℝ) ^ n⌋ n =
        dyadicMap N eN eQ g0 (⌊t * (2 : ℝ) ^ n⌋ * (2 : ℤ) ^ m) (m + n) := by
      rw [Nat.add_comm m n]
      exact (dyadicMap_scale N eN eQ g0 ⌊t * (2 : ℝ) ^ n⌋ n m).symm
    rw [h2, ← dyadicMap_sub]
  rw [hdiff_eq]
  apply hcont
  have hval : (a : ℝ) / (2 : ℝ) ^ (m + n) =
      (⌊t * (2 : ℝ) ^ m⌋ : ℝ) / (2 : ℝ) ^ m - (⌊t * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n := by
    simp only [a, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, pow_add]
    field_simp
  rw [hval]
  have hm_le : (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ M :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hm
  have hn_le : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ M :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hn
  have h1 := floor_dyadic_dist t m
  have h2 := floor_dyadic_dist t n
  have htri : |(⌊t * (2 : ℝ) ^ m⌋ : ℝ) / (2 : ℝ) ^ m - (⌊t * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n| ≤
      |(⌊t * (2 : ℝ) ^ m⌋ : ℝ) / (2 : ℝ) ^ m - t| + |(⌊t * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n - t| := by
    have := abs_sub_le ((⌊t * (2 : ℝ) ^ m⌋ : ℝ) / (2 : ℝ) ^ m) t ((⌊t * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n)
    simpa [abs_sub_comm] using this
  linarith

private lemma dyadicApprox_converges (i : ℕ) (g0 : G) (hg0 : piMap N eQ g0 = Pi.single i (1 : ℝ))
    (t : ℝ) : ∃ l : G, Tendsto (dyadicApprox N eN eQ g0 t) atTop (𝓝 l) := by
  rcases piMap_surjective N eQ (Pi.single i t) with ⟨gt, hgt⟩
  let S : ℕ → {V : Set G // IsOpen V ∧ (0 : G) ∈ V} → Set ℝ := fun n V =>
    {r : ℝ | ∃ k ≥ n, dyadicApprox N eN eQ g0 t k - gt - iotaMap N eN r ∈ V.1}
  have hS_nonempty : ∀ (n : ℕ) (V : {V : Set G // IsOpen V ∧ (0 : G) ∈ V}), (S n V).Nonempty := by
    intro n V
    have hpiV : IsOpen (piMap N eQ '' V.1) := piMap_isOpenMap N eQ V.1 V.2.1
    have hpre : IsOpen {u : ℝ | Pi.single i u ∈ piMap N eQ '' V.1} :=
      hpiV.preimage (continuous_pi_single i)
    have h0pre : (0 : ℝ) ∈ {u : ℝ | Pi.single i u ∈ piMap N eQ '' V.1} :=
      ⟨0, V.2.2, by simp⟩
    rcases Metric.isOpen_iff.1 hpre 0 h0pre with ⟨η, hη, hηball⟩
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (2 : ℝ)⁻¹ ^ m < η := exists_pow_lt_of_lt_one hη (by norm_num)
    let k : ℕ := max n m
    have hk_n : k ≥ n := le_max_left n m
    have hk_m : k ≥ m := le_max_right n m
    have hdist : |(⌊t * (2 : ℝ) ^ k⌋ : ℝ) / (2 : ℝ) ^ k - t| < η := by
      have h1 := floor_dyadic_dist t k
      have h2 : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ m :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hk_m
      linarith
    have hmem : Pi.single i ((⌊t * (2 : ℝ) ^ k⌋ : ℝ) / (2 : ℝ) ^ k - t) ∈ piMap N eQ '' V.1 := by
      apply hηball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact hdist
    rcases hmem with ⟨v, hvV, hvpi⟩
    have hker : dyadicApprox N eN eQ g0 t k - gt - v ∈ N := by
      rw [← piMap_eq_zero_iff N eQ, map_sub, map_sub, dyadicApprox,
        piMap_dyadicMap N eN eQ i g0 hg0, hgt, hvpi]
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    let r : ℝ := eN ⟨dyadicApprox N eN eQ g0 t k - gt - v, hker⟩
    refine ⟨r, k, hk_n, ?_⟩
    have hiota : iotaMap N eN r = dyadicApprox N eN eQ g0 t k - gt - v :=
      iotaMap_eN N eN _ hker
    have heq : dyadicApprox N eN eQ g0 t k - gt - iotaMap N eN r = v := by
      rw [hiota]; abel
    rw [heq]
    exact hvV
  let I := ℕ × {V : Set G // IsOpen V ∧ (0 : G) ∈ V}
  let B : I → Set ℝ := fun p => S p.1 p.2
  have hB_dir : ∀ p q : I, ∃ r : I, B r ⊆ B p ∩ B q := by
    intro ⟨n1, V1, hV1o, hV10⟩ ⟨n2, V2, hV2o, hV20⟩
    refine ⟨⟨max n1 n2, ⟨V1 ∩ V2, hV1o.inter hV2o, hV10, hV20⟩⟩, ?_⟩
    intro r ⟨k, hk, hmem⟩
    exact ⟨⟨k, le_trans (le_max_left _ _) hk, hmem.1⟩,
      ⟨k, le_trans (le_max_right _ _) hk, hmem.2⟩⟩
  have : Nonempty I := ⟨⟨0, ⟨Set.univ, isOpen_univ, Set.mem_univ 0⟩⟩⟩
  let ℋ : Filter ℝ := ⨅ p : I, 𝓟 (B p)
  have hbasis : ℋ.HasBasis (fun _ : I => True) B := by
    apply hasBasis_iInf_principal
    intro p q
    rcases hB_dir p q with ⟨r, hr⟩
    exact ⟨r, hr.trans Set.inter_subset_left, hr.trans Set.inter_subset_right⟩
  have hNeBot : ℋ.NeBot :=
    hbasis.neBot_iff.2 fun {p} _ => hS_nonempty p.1 p.2
  have hCauchy : Cauchy ℋ := by
    rw [Metric.cauchy_iff]
    refine ⟨hNeBot, fun ε hε => ?_⟩
    rcases exists_open_nhds_ker_lt N eN ε hε with ⟨U, hUopen, hU0, hUker⟩
    rcases exists_symm_open_sum3 hUopen hU0 with ⟨V, hVopen, hV0, hVsymm, hV3⟩
    rcases dyadicApprox_cauchy N eN eQ i g0 hg0 t hVopen hV0 with ⟨M, hM⟩
    refine ⟨B ⟨M, ⟨V, hVopen, hV0⟩⟩, hbasis.mem_of_mem (i := ⟨M, ⟨V, hVopen, hV0⟩⟩) trivial, ?_⟩
    intro r1 hr1 r2 hr2
    rcases hr1 with ⟨k1, hk1, hv1⟩
    rcases hr2 with ⟨k2, hk2, hv2⟩
    have h12 : dyadicApprox N eN eQ g0 t k1 - dyadicApprox N eN eQ g0 t k2 ∈ V :=
      hM k1 hk1 k2 hk2
    have hdiff : iotaMap N eN (r1 - r2) =
        (dyadicApprox N eN eQ g0 t k1 - dyadicApprox N eN eQ g0 t k2) +
        (dyadicApprox N eN eQ g0 t k2 - gt - iotaMap N eN r2) +
        (-(dyadicApprox N eN eQ g0 t k1 - gt - iotaMap N eN r1)) := by
      rw [map_sub]; abel
    have hmemU : iotaMap N eN (r1 - r2) ∈ U := by
      rw [hdiff]
      exact hV3 _ h12 _ hv2 _ (hVsymm _ hv1)
    have hlt := hUker _ hmemU (iotaMap_mem N eN (r1 - r2))
    rw [eN_iotaMap] at hlt
    rw [Real.dist_eq]
    exact hlt
  rcases CompleteSpace.complete hCauchy with ⟨z, hz⟩
  refine ⟨gt + iotaMap N eN z, ?_⟩
  rw [Filter.tendsto_iff_forall_eventually_mem]
  intro U hU
  rcases mem_nhds_iff.1 hU with ⟨U1, hU1sub, hU1open, hU1mem⟩
  let U0 : Set G := (fun u => gt + iotaMap N eN z + u) ⁻¹' U1
  have hU0open : IsOpen U0 := hU1open.preimage (continuous_const.add continuous_id)
  have hU00 : (0 : G) ∈ U0 := by
    change gt + iotaMap N eN z + 0 ∈ U1
    simpa using hU1mem
  rcases exists_symm_open_sum3 hU0open hU00 with ⟨V, hVopen, hV0, _, hV3⟩
  rcases exists_pos_iota_subset N eN hVopen hV0 with ⟨ε, hε, hε_sub⟩
  rcases dyadicApprox_cauchy N eN eQ i g0 hg0 t hVopen hV0 with ⟨M, hM⟩
  have hball_mem : Metric.ball z ε ∈ ℋ := hz (Metric.ball_mem_nhds z hε)
  have hS_mem : B ⟨M, ⟨V, hVopen, hV0⟩⟩ ∈ ℋ :=
    hbasis.mem_of_mem (i := ⟨M, ⟨V, hVopen, hV0⟩⟩) trivial
  have hinter : (Metric.ball z ε ∩ B ⟨M, ⟨V, hVopen, hV0⟩⟩).Nonempty :=
    hNeBot.nonempty_of_mem (Filter.inter_mem hball_mem hS_mem)
  rcases hinter with ⟨r, hrball, k0, hk0, hvk0⟩
  rw [Filter.eventually_atTop]
  refine ⟨M, fun k hk => hU1sub ?_⟩
  have hk_k0 : dyadicApprox N eN eQ g0 t k - dyadicApprox N eN eQ g0 t k0 ∈ V :=
    hM k hk k0 hk0
  have hrz : iotaMap N eN (r - z) ∈ V := by
    apply hε_sub
    rw [Metric.mem_ball, Real.dist_eq] at hrball
    exact le_of_lt hrball
  have hsumU0 :
      (dyadicApprox N eN eQ g0 t k - dyadicApprox N eN eQ g0 t k0) +
      (dyadicApprox N eN eQ g0 t k0 - gt - iotaMap N eN r) +
      iotaMap N eN (r - z) ∈ U0 :=
    hV3 _ hk_k0 _ hvk0 _ hrz
  change gt + iotaMap N eN z + _ ∈ U1 at hsumU0
  have heq : gt + iotaMap N eN z +
      ((dyadicApprox N eN eQ g0 t k - dyadicApprox N eN eQ g0 t k0) +
      (dyadicApprox N eN eQ g0 t k0 - gt - iotaMap N eN r) +
      iotaMap N eN (r - z)) = dyadicApprox N eN eQ g0 t k := by
    rw [map_sub]; abel
  rwa [heq] at hsumU0

section MainConstruction

variable [T2Space G]

private lemma exists_coord_splitting (i : ℕ) :
    ∃ τ : ℝ →+ G, Continuous τ ∧ ∀ t : ℝ, piMap N eQ (τ t) = Pi.single i t := by
  rcases piMap_surjective N eQ (Pi.single i (1 : ℝ)) with ⟨g0, hg0⟩
  let fn : ℝ → G := fun t => Classical.choose (dyadicApprox_converges N eN eQ i g0 hg0 t)
  have hfn_lim : ∀ t : ℝ, Tendsto (dyadicApprox N eN eQ g0 t) atTop (𝓝 (fn t)) :=
    fun t => Classical.choose_spec (dyadicApprox_converges N eN eQ i g0 hg0 t)
  have hfn_pi : ∀ t : ℝ, piMap N eQ (fn t) = Pi.single i t := by
    intro t
    have h1 : Tendsto (fun n => piMap N eQ (dyadicApprox N eN eQ g0 t n)) atTop
        (𝓝 (piMap N eQ (fn t))) :=
      (piMap_continuous N eQ).continuousAt.tendsto.comp (hfn_lim t)
    have h2 : Tendsto (fun n => piMap N eQ (dyadicApprox N eN eQ g0 t n)) atTop
        (𝓝 (Pi.single i t)) := by
      have heq : (fun n => piMap N eQ (dyadicApprox N eN eQ g0 t n)) =
          (fun n => Pi.single i ((⌊t * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n)) := by
        ext n
        unfold dyadicApprox
        exact congrFun (piMap_dyadicMap N eN eQ i g0 hg0 ⌊t * (2 : ℝ) ^ n⌋ n) _
      rw [heq]
      refine (continuous_pi_single i).continuousAt.tendsto.comp ?_
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ : ∃ M : ℕ, (2 : ℝ)⁻¹ ^ M < ε :=
        exists_pow_lt_of_lt_one hε (by norm_num)
      refine ⟨M, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have h1 := floor_dyadic_dist t n
      have h2 := pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num) hn
      linarith
    exact tendsto_nhds_unique h1 h2
  have hfn_zero : fn 0 = 0 := by
    have h0 : (dyadicApprox N eN eQ g0 0) = fun _ => 0 := by
      ext n
      simp [dyadicApprox, dyadicMap_zero]
    have hlim := hfn_lim 0
    rw [h0] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hfn_add : ∀ s t : ℝ, fn (s + t) = fn s + fn t := by
    intro s t
    have hlim1 : Tendsto (fun n => dyadicApprox N eN eQ g0 s n +
        dyadicApprox N eN eQ g0 t n - dyadicApprox N eN eQ g0 (s + t) n) atTop
        (𝓝 (fn s + fn t - fn (s + t))) :=
      ((hfn_lim s).add (hfn_lim t)).sub (hfn_lim (s + t))
    have hlim0 : Tendsto (fun n => dyadicApprox N eN eQ g0 s n +
        dyadicApprox N eN eQ g0 t n - dyadicApprox N eN eQ g0 (s + t) n) atTop
        (𝓝 (0 : G)) := by
      rw [Filter.tendsto_iff_forall_eventually_mem]
      intro U hU
      rcases mem_nhds_iff.1 hU with ⟨U1, hU1sub, hU1open, hU10⟩
      rcases dyadicMap_cont_zero N eN eQ i g0 hg0 hU1open hU10 with ⟨δ, hδ, hcont⟩
      obtain ⟨M, hM⟩ : ∃ M : ℕ, (2 : ℝ)⁻¹ ^ M < δ / 3 :=
        exists_pow_lt_of_lt_one (by positivity) (by norm_num)
      rw [Filter.eventually_atTop]
      refine ⟨M, fun n hn => hU1sub ?_⟩
      have heq : dyadicApprox N eN eQ g0 s n + dyadicApprox N eN eQ g0 t n -
          dyadicApprox N eN eQ g0 (s + t) n =
          dyadicMap N eN eQ g0 (⌊s * (2 : ℝ) ^ n⌋ + ⌊t * (2 : ℝ) ^ n⌋ -
            ⌊(s + t) * (2 : ℝ) ^ n⌋) n := by
        unfold dyadicApprox
        rw [← dyadicMap_add, ← dyadicMap_sub]
      rw [heq]
      apply hcont
      have hval : ((⌊s * (2 : ℝ) ^ n⌋ + ⌊t * (2 : ℝ) ^ n⌋ - ⌊(s + t) * (2 : ℝ) ^ n⌋ : ℤ) : ℝ) /
          (2 : ℝ) ^ n =
          ((⌊s * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n - s) +
          ((⌊t * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n - t) -
          ((⌊(s + t) * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n - (s + t)) := by
        push_cast
        ring
      rw [hval]
      have h1 := floor_dyadic_dist s n
      have h2 := floor_dyadic_dist t n
      have h3 := floor_dyadic_dist (s + t) n
      have hpow : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ M :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hn
      have htri1 := abs_sub_le
        (((⌊s * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n - s) + ((⌊t * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n - t))
        0
        ((⌊(s + t) * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n - (s + t))
      have htri2 := abs_add_le
        ((⌊s * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n - s)
        ((⌊t * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n - t)
      simp only [sub_zero, zero_sub, abs_neg] at htri1
      linarith
    have hzero : fn s + fn t - fn (s + t) = 0 := tendsto_nhds_unique hlim1 hlim0
    exact (sub_eq_zero.1 hzero).symm
  let τ : ℝ →+ G := ⟨⟨fn, hfn_zero⟩, hfn_add⟩
  have hτ_cont0 : ContinuousAt τ 0 := by
    rw [ContinuousAt, map_zero, Filter.tendsto_iff_forall_eventually_mem]
    intro U hU
    rcases mem_nhds_iff.1 hU with ⟨U1, hU1sub, hU1open, hU10⟩
    rcases exists_symm_open_sum2 hU1open hU10 with ⟨V, hVopen, hV0, _, hV2⟩
    rcases dyadicMap_cont_zero N eN eQ i g0 hg0 hVopen hV0 with ⟨δ, hδ, hcont⟩
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ / 2, half_pos hδ, fun t ht => hU1sub ?_⟩
    rw [Real.dist_eq, sub_zero] at ht
    obtain ⟨M, hM⟩ : ∃ M : ℕ, (2 : ℝ)⁻¹ ^ M < δ / 2 :=
      exists_pow_lt_of_lt_one (half_pos hδ) (by norm_num)
    have hV_ev : ∀ᶠ n in atTop, fn t - dyadicApprox N eN eQ g0 t n ∈ V := by
      have hsub_lim : Tendsto (fun n => fn t - dyadicApprox N eN eQ g0 t n) atTop (𝓝 0) := by
        simpa [sub_self] using (tendsto_const_nhds (x := fn t)).sub (hfn_lim t)
      exact hsub_lim (hVopen.mem_nhds hV0)
    rw [Filter.eventually_atTop] at hV_ev
    rcases hV_ev with ⟨M1, hM1⟩
    let n := max M M1
    have h1 : fn t - dyadicApprox N eN eQ g0 t n ∈ V := hM1 n (le_max_right _ _)
    have h2 : dyadicApprox N eN eQ g0 t n ∈ V := by
      apply hcont
      have hd := floor_dyadic_dist t n
      have hpow : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ M :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_left _ _)
      have htri : |(⌊t * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n| ≤
          |(⌊t * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n - t| + |t| := by
        simpa [sub_add_cancel] using abs_add_le ((⌊t * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n - t) t
      linarith
    have hsum : (fn t - dyadicApprox N eN eQ g0 t n) + dyadicApprox N eN eQ g0 t n ∈ U1 :=
      hV2 _ h1 _ h2
    change fn t ∈ U1
    simpa [sub_add_cancel] using hsum
  refine ⟨τ, continuous_of_continuousAt_zero τ hτ_cont0, hfn_pi⟩

-- Part 3: Tail splitting via Hyers-Ulam dyadic limit

omit [T2Space G] in
private lemma tail_splitting {V : Set G} (hVopen : IsOpen V) (hV0 : (0 : G) ∈ V)
    (hVsymm : ∀ g ∈ V, -g ∈ V) {ε : ℝ}
    (hVker : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ∀ hg : a + b + c ∈ N,
      |eN ⟨a + b + c, hg⟩| < ε) :
    ∃ (k : ℕ) (σ : (ℕ → ℝ) →+ G),
      (∀ x : ℕ → ℝ, piMap N eQ (σ x) = dropTail k x) ∧
      (∀ x : ℕ → ℝ, ∃ v ∈ V, ∃ r : ℝ, |r| ≤ ε ∧ σ x = v + iotaMap N eN r) := by
  have hpiV : piMap N eQ '' V ∈ 𝓝 (0 : ℕ → ℝ) :=
    (piMap_isOpenMap N eQ V hVopen).mem_nhds ⟨0, hV0, map_zero _⟩
  rw [nhds_pi, Filter.mem_pi'] at hpiV
  rcases hpiV with ⟨I, t, ht, hsub⟩
  let k : ℕ := I.sup (· + 1)
  have hmem_piV : ∀ x : ℕ → ℝ, dropTail k x ∈ piMap N eQ '' V := by
    intro x
    apply hsub
    intro i hi
    have hik : i < k := Nat.lt_of_succ_le (Finset.le_sup (f := fun n => n + 1) hi)
    have h0i : (0 : ℝ) ∈ t i := mem_of_mem_nhds (ht i)
    simpa [dropTail, hik] using h0i
  let s : (ℕ → ℝ) → G := fun x => Classical.choose (hmem_piV x)
  have hs_mem : ∀ x, s x ∈ V := fun x => (Classical.choose_spec (hmem_piV x)).1
  have hs_pi : ∀ x, piMap N eQ (s x) = dropTail k x := fun x => (Classical.choose_spec (hmem_piV x)).2
  have hc_mem : ∀ x y : ℕ → ℝ, s x + s y + (-s (x + y)) ∈ N := by
    intro x y
    rw [← piMap_eq_zero_iff N eQ, map_add, map_add, map_neg, hs_pi, hs_pi, hs_pi, map_add]
    abel
  let c : (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun x y => eN ⟨s x + s y + (-s (x + y)), hc_mem x y⟩
  have hc_lt : ∀ x y : ℕ → ℝ, |c x y| < ε :=
    fun x y => hVker (s x) (hs_mem x) (s y) (hs_mem y) (-s (x + y)) (hVsymm _ (hs_mem (x + y)))
      (hc_mem x y)
  have hterm_summable : ∀ x : ℕ → ℝ,
      Summable (fun m : ℕ => -(c ((2 : ℝ) ^ m • x) ((2 : ℝ) ^ m • x) / (2 : ℝ) ^ (m + 1))) := by
    intro x
    have hgeom : Summable (fun m : ℕ => ε * ((1 / 2 : ℝ) ^ (m + 1))) := by
      simpa [Function.comp] using
        (summable_geometric_two.comp_injective Nat.succ_injective).mul_left ε
    refine Summable.of_norm_bounded hgeom fun m => ?_
    rw [Real.norm_eq_abs, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m + 1)),
      div_eq_mul_inv, one_div, inv_pow]
    exact mul_le_mul_of_nonneg_right (le_of_lt (hc_lt _ _)) (by positivity)
  let Δ : (ℕ → ℝ) → ℝ := fun x =>
    ∑' m : ℕ, -(c ((2 : ℝ) ^ m • x) ((2 : ℝ) ^ m • x) / (2 : ℝ) ^ (m + 1))
  have hΔ_bound : ∀ x : ℕ → ℝ, |Δ x| ≤ ε := by
    intro x
    have hgeom : Summable (fun m : ℕ => ε * ((1 / 2 : ℝ) ^ (m + 1))) := by
      simpa [Function.comp] using
        (summable_geometric_two.comp_injective Nat.succ_injective).mul_left ε
    have hnorm : ‖Δ x‖ ≤ ∑' m : ℕ, ε * ((1 / 2 : ℝ) ^ (m + 1)) := by
      refine norm_tsum_le_tsum_norm (hterm_summable x).norm |>.trans ?_
      refine Summable.tsum_le_tsum (fun m => ?_) (hterm_summable x).norm hgeom
      rw [Real.norm_eq_abs, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m + 1)),
        div_eq_mul_inv, one_div, inv_pow]
      exact mul_le_mul_of_nonneg_right (le_of_lt (hc_lt _ _)) (by positivity)
    have hsum_val : ∑' m : ℕ, ε * ((1 / 2 : ℝ) ^ (m + 1)) = ε := by
      rw [tsum_mul_left]
      have hhalf : ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) = 1 := by
        have h1 : (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1)) = fun m : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by
          ext m; rw [pow_succ']
        rw [h1, tsum_mul_left, tsum_geometric_two]
        norm_num
      rw [hhalf, mul_one]
    rw [Real.norm_eq_abs, hsum_val] at hnorm
    exact hnorm
  have hΔ_double : ∀ x : ℕ → ℝ, 2 * Δ x = -c x x + Δ ((2 : ℝ) • x) := by
    intro x
    unfold Δ
    rw [← tsum_mul_left, (hterm_summable x).mul_left 2 |>.tsum_eq_zero_add]
    have h0 : 2 * -(c ((2 : ℝ) ^ 0 • x) ((2 : ℝ) ^ 0 • x) / (2 : ℝ) ^ (0 + 1)) = -c x x := by
      simp only [pow_zero, one_smul, zero_add, pow_one]
      ring
    rw [h0]
    congr 1
    refine tsum_congr fun m => ?_
    have hsm : (2 : ℝ) ^ (m + 1) • x = (2 : ℝ) ^ m • ((2 : ℝ) • x) := by
      rw [smul_smul, pow_succ]
    rw [hsm, pow_succ (2 : ℝ) (m + 1)]
    ring
  let fn : (ℕ → ℝ) → G := fun x => s x + iotaMap N eN (Δ x)
  have hfn_double : ∀ x : ℕ → ℝ, fn x + fn x = fn ((2 : ℝ) • x) := by
    intro x
    have hc_eq : iotaMap N eN (c x x) = s x + s x + (-s (x + x)) :=
      iotaMap_eN N eN _ (hc_mem x x)
    have h2x : (2 : ℝ) • x = x + x := by rw [two_smul]
    have hΔeq : iotaMap N eN (Δ x) + iotaMap N eN (Δ x) =
        -iotaMap N eN (c x x) + iotaMap N eN (Δ ((2 : ℝ) • x)) := by
      rw [← map_add, ← two_mul, hΔ_double, map_add, map_neg]
    calc
      fn x + fn x = (s x + s x) + (iotaMap N eN (Δ x) + iotaMap N eN (Δ x)) := by
        dsimp [fn]; abel
      _ = (s x + s x) + (-iotaMap N eN (c x x) + iotaMap N eN (Δ ((2 : ℝ) • x))) := by
        rw [hΔeq]
      _ = s (x + x) + iotaMap N eN (Δ ((2 : ℝ) • x)) := by
        rw [hc_eq]; abel
      _ = fn ((2 : ℝ) • x) := by rw [h2x]
  have hfn_pow2 : ∀ (m : ℕ) (x : ℕ → ℝ), (2 ^ m) • fn x = fn ((2 : ℝ) ^ m • x) := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [pow_succ, mul_nsmul, two_nsmul, ih, hfn_double, smul_smul, pow_succ']
  have hfn_add : ∀ x y : ℕ → ℝ, fn (x + y) = fn x + fn y := by
    intro x y
    have hd_mem : fn x + fn y - fn (x + y) ∈ N := by
      rw [← piMap_eq_zero_iff N eQ, map_sub, map_add]
      simp only [fn, map_add, hs_pi, piMap_iotaMap, add_zero]
      abel
    let d : ℝ := eN ⟨fn x + fn y - fn (x + y), hd_mem⟩
    have hd_zero : d = 0 := by
      by_contra hd0
      have hpos : 0 < |d| := abs_pos.2 hd0
      obtain ⟨m, hm⟩ : ∃ m : ℕ, 4 * ε / |d| < (2 : ℝ) ^ m := by
        obtain ⟨m, hm⟩ := exists_nat_gt (4 * ε / |d|)
        refine ⟨m, lt_of_lt_of_le hm ?_⟩
        exact_mod_cast le_of_lt Nat.lt_two_pow_self
      have hmul_mem : (2 ^ m) • (fn x + fn y - fn (x + y)) ∈ N :=
        N.nsmul_mem hd_mem (2 ^ m)
      have hmul_eq : (2 ^ m) • (fn x + fn y - fn (x + y)) =
          iotaMap N eN (c ((2 : ℝ) ^ m • x) ((2 : ℝ) ^ m • y) +
            Δ ((2 : ℝ) ^ m • x) + Δ ((2 : ℝ) ^ m • y) - Δ ((2 : ℝ) ^ m • (x + y))) := by
        rw [nsmul_sub, nsmul_add, hfn_pow2, hfn_pow2, hfn_pow2, smul_add]
        have hc_xy : iotaMap N eN (c ((2 : ℝ) ^ m • x) ((2 : ℝ) ^ m • y)) =
            s ((2 : ℝ) ^ m • x) + s ((2 : ℝ) ^ m • y) +
            (-s ((2 : ℝ) ^ m • x + (2 : ℝ) ^ m • y)) :=
          iotaMap_eN N eN _ (hc_mem _ _)
        simp only [fn, map_sub, map_add, hc_xy]
        abel
      have hval : (2 : ℝ) ^ m * d =
          c ((2 : ℝ) ^ m • x) ((2 : ℝ) ^ m • y) +
          Δ ((2 : ℝ) ^ m • x) + Δ ((2 : ℝ) ^ m • y) - Δ ((2 : ℝ) ^ m • (x + y)) := by
        have h1 : eN ⟨(2 ^ m) • (fn x + fn y - fn (x + y)), hmul_mem⟩ = (2 : ℝ) ^ m * d := by
          have hns : (⟨(2 ^ m) • (fn x + fn y - fn (x + y)), hmul_mem⟩ : N) =
              (2 ^ m) • ⟨fn x + fn y - fn (x + y), hd_mem⟩ := by
            ext; rfl
          rw [hns, map_nsmul, nsmul_eq_mul]
          push_cast; rfl
        have h2 : eN ⟨(2 ^ m) • (fn x + fn y - fn (x + y)), hmul_mem⟩ =
            c ((2 : ℝ) ^ m • x) ((2 : ℝ) ^ m • y) +
            Δ ((2 : ℝ) ^ m • x) + Δ ((2 : ℝ) ^ m • y) - Δ ((2 : ℝ) ^ m • (x + y)) := by
          have hsub : (⟨(2 ^ m) • (fn x + fn y - fn (x + y)), hmul_mem⟩ : N) =
              ⟨iotaMap N eN (c ((2 : ℝ) ^ m • x) ((2 : ℝ) ^ m • y) +
                Δ ((2 : ℝ) ^ m • x) + Δ ((2 : ℝ) ^ m • y) - Δ ((2 : ℝ) ^ m • (x + y))),
                iotaMap_mem N eN _⟩ := by
            ext; exact hmul_eq
          rw [hsub, eN_iotaMap]
        exact h1.symm.trans h2
      have hbound : |(2 : ℝ) ^ m * d| ≤ 4 * ε := by
        rw [hval]
        have hc1 := le_of_lt (hc_lt ((2 : ℝ) ^ m • x) ((2 : ℝ) ^ m • y))
        have hd1 := hΔ_bound ((2 : ℝ) ^ m • x)
        have hd2 := hΔ_bound ((2 : ℝ) ^ m • y)
        have hd3 := hΔ_bound ((2 : ℝ) ^ m • (x + y))
        have htri1 := abs_sub_le
          (c ((2 : ℝ) ^ m • x) ((2 : ℝ) ^ m • y) + Δ ((2 : ℝ) ^ m • x) + Δ ((2 : ℝ) ^ m • y))
          0 (Δ ((2 : ℝ) ^ m • (x + y)))
        have htri2 := abs_add_le
          (c ((2 : ℝ) ^ m • x) ((2 : ℝ) ^ m • y) + Δ ((2 : ℝ) ^ m • x))
          (Δ ((2 : ℝ) ^ m • y))
        have htri3 := abs_add_le
          (c ((2 : ℝ) ^ m • x) ((2 : ℝ) ^ m • y))
          (Δ ((2 : ℝ) ^ m • x))
        simp only [sub_zero, zero_sub, abs_neg] at htri1
        linarith
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)] at hbound
      have hm' : 4 * ε < (2 : ℝ) ^ m * |d| := (div_lt_iff₀ hpos).1 hm
      linarith
    have hsub0 : fn x + fn y - fn (x + y) = 0 := by
      have := iotaMap_eN N eN _ hd_mem
      change iotaMap N eN d = fn x + fn y - fn (x + y) at this
      rw [hd_zero, map_zero] at this
      exact this.symm
    exact (sub_eq_zero.1 hsub0).symm
  have hfn_zero : fn 0 = 0 := by
    have h := hfn_add 0 0
    rw [add_zero] at h
    simpa using (add_left_cancel (a := fn 0) (by simpa using h.symm)).symm
  let σ : (ℕ → ℝ) →+ G := ⟨⟨fn, hfn_zero⟩, hfn_add⟩
  refine ⟨k, σ, ?_, ?_⟩
  · intro x
    change piMap N eQ (s x + iotaMap N eN (Δ x)) = dropTail k x
    rw [map_add, hs_pi, piMap_iotaMap, add_zero]
  · intro x
    exact ⟨s x, hs_mem x, Δ x, hΔ_bound x, rfl⟩

-- Part 4: Full continuous splitting and isomorphism

private lemma exists_full_continuous_splitting :
    ∃ σ : (ℕ → ℝ) →+ G, Continuous σ ∧ ∀ x : ℕ → ℝ, piMap N eQ (σ x) = x := by
  have hτ_all : ∀ i : ℕ, ∃ τ : ℝ →+ G, Continuous τ ∧ ∀ t : ℝ, piMap N eQ (τ t) = Pi.single i t :=
    fun i => exists_coord_splitting N eN eQ i
  let τ : ℕ → (ℝ →+ G) := fun i => Classical.choose (hτ_all i)
  have hτ_cont : ∀ i : ℕ, Continuous (τ i) := fun i => (Classical.choose_spec (hτ_all i)).1
  have hτ_pi : ∀ (i : ℕ) (t : ℝ), piMap N eQ (τ i t) = Pi.single i t :=
    fun i => (Classical.choose_spec (hτ_all i)).2
  rcases exists_open_nhds_ker_lt N eN 1 zero_lt_one with ⟨U0, hU0open, hU00, hU0ker⟩
  rcases exists_symm_open_sum3 hU0open hU00 with ⟨V0, hV0open, hV00, hV0symm, hV03⟩
  have hV0ker : ∀ a ∈ V0, ∀ b ∈ V0, ∀ c ∈ V0, ∀ hg : a + b + c ∈ N,
      |eN ⟨a + b + c, hg⟩| < 1 :=
    fun a ha b hb c hc hg => hU0ker _ (hV03 a ha b hb c hc) hg
  rcases tail_splitting N eN eQ hV0open hV00 hV0symm hV0ker with
    ⟨k0, σ0, hσ0_pi, hσ0_rep⟩
  let headPart : (ℕ → ℝ) →+ G :=
    ∑ i ∈ Finset.range k0, (τ i).comp (Pi.evalAddMonoidHom (fun _ : ℕ => ℝ) i)
  let σ : (ℕ → ℝ) →+ G := headPart + σ0
  have hσ_pi : ∀ x : ℕ → ℝ, piMap N eQ (σ x) = x := by
    intro x
    change piMap N eQ (headPart x + σ0 x) = x
    rw [map_add, hσ0_pi]
    ext j
    have hhead : piMap N eQ (headPart x) j = ∑ i ∈ Finset.range k0, (Pi.single i (x i) : ℕ → ℝ) j := by
      simp only [headPart, AddMonoidHom.finsetSum_apply, map_sum, Finset.sum_apply,
        AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply, hτ_pi]
    rw [Pi.add_apply, hhead]
    by_cases hj : j < k0
    · have hsum : ∑ i ∈ Finset.range k0, (Pi.single i (x i) : ℕ → ℝ) j = x j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [Ne.symm hij]
        · intro hnot; exact absurd (Finset.mem_range.2 hj) hnot
      simp [hsum, dropTail, hj]
    · have hsum : ∑ i ∈ Finset.range k0, (Pi.single i (x i) : ℕ → ℝ) j = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hij : j ≠ i := by
          have := Finset.mem_range.1 hi
          omega
        simp [hij]
      simp [hsum, dropTail, hj]
  have hhead_zero_on_tail : ∀ x : ℕ → ℝ, (∀ i < k0, x i = 0) → headPart x = 0 := by
    intro x hx
    simp only [headPart, AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply,
      Pi.evalAddMonoidHom_apply]
    apply Finset.sum_eq_zero
    intro i hi
    rw [hx i (Finset.mem_range.1 hi), map_zero]
  have hσ_single_cont : ∀ i : ℕ, Continuous (fun t : ℝ => σ (Pi.single i t)) := by
    intro i
    by_cases hi : i < k0
    · have heq : (fun t : ℝ => σ (Pi.single i t)) = fun t => τ i t + σ0 (Pi.single i t) := by
        ext t
        change headPart (Pi.single i t) + σ0 (Pi.single i t) = _
        congr 1
        simp only [headPart, AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply,
          Pi.evalAddMonoidHom_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          rw [Pi.single_eq_of_ne hji, map_zero]
        · intro hnot; exact absurd (Finset.mem_range.2 hi) hnot
      have hσ0_zero : ∀ t : ℝ, σ0 (Pi.single i t) = 0 := by
        intro t
        have hmem : ∀ s : ℝ, σ0 (Pi.single i s) ∈ N := by
          intro s
          rw [← piMap_eq_zero_iff N eQ, hσ0_pi]
          ext j
          by_cases hj : j < k0
          · simp [dropTail, hj]
          · have hji : j ≠ i := by omega
            simp [dropTail, hj, Pi.single_eq_of_ne hji]
        let ψ : ℝ →+ ℝ :=
          { toFun := fun s => eN ⟨σ0 (Pi.single i s), hmem s⟩
            map_zero' := by simp
            map_add' := fun s1 s2 => by
              have h1 : (⟨σ0 (Pi.single i (s1 + s2)), hmem (s1 + s2)⟩ : N) =
                  ⟨σ0 (Pi.single i s1), hmem s1⟩ + ⟨σ0 (Pi.single i s2), hmem s2⟩ := by
                ext; simp [Pi.single_add]
              rw [h1, map_add] }
        have hψ_bdd : ∀ s : ℝ, |ψ s| ≤ 2 := by
          intro s
          rcases hσ0_rep (Pi.single i s) with ⟨v, hvV0, r, hr, hrep⟩
          have hvN : v ∈ N := by
            have h1 := hmem s
            rw [hrep] at h1
            have := N.sub_mem h1 (iotaMap_mem N eN r)
            simpa using this
          have hv_lt : |eN ⟨v, hvN⟩| < 1 := by
            have hv3 : v + 0 + 0 ∈ N := by simpa using hvN
            have := hV0ker v hvV0 0 hV00 0 hV00 hv3
            simpa using this
          have heqN : (⟨σ0 (Pi.single i s), hmem s⟩ : N) =
              ⟨v, hvN⟩ + ⟨iotaMap N eN r, iotaMap_mem N eN r⟩ := by
            ext; exact hrep
          have hval : ψ s = eN ⟨v, hvN⟩ + r := by
            change eN ⟨σ0 (Pi.single i s), hmem s⟩ = _
            rw [heqN, map_add, eN_iotaMap]
          rw [hval]
          have htri := abs_add_le (eN ⟨v, hvN⟩) r
          linarith
        have hψ0 : ψ t = 0 := by
          by_contra ht0
          have hpos : 0 < |ψ t| := abs_pos.2 ht0
          obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 / |ψ t| < (m : ℝ) := exists_nat_gt (2 / |ψ t|)
          have h1 := hψ_bdd ((m : ℝ) * t)
          have h2 : ψ ((m : ℝ) * t) = (m : ℝ) * ψ t := by
            rw [← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul]
          rw [h2, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)] at h1
          have hm' : 2 < (m : ℝ) * |ψ t| := (div_lt_iff₀ hpos).1 hm
          linarith
        have := iotaMap_eN N eN _ (hmem t)
        change iotaMap N eN (ψ t) = σ0 (Pi.single i t) at this
        rw [hψ0, map_zero] at this
        exact this.symm
      have heq2 : (fun t : ℝ => σ (Pi.single i t)) = τ i := by
        ext t
        rw [congrFun heq t, hσ0_zero t, add_zero]
      rw [heq2]
      exact hτ_cont i
    · have hσ_eq : ∀ t : ℝ, σ (Pi.single i t) = σ0 (Pi.single i t) := by
        intro t
        change headPart (Pi.single i t) + σ0 (Pi.single i t) = _
        have hh0 : headPart (Pi.single i t) = 0 := by
          apply hhead_zero_on_tail
          intro j hj
          have hji : j ≠ i := by omega
          simp [hji]
        rw [hh0, zero_add]
      have hdiff_mem : ∀ t : ℝ, σ0 (Pi.single i t) - τ i t ∈ N := by
        intro t
        rw [← piMap_eq_zero_iff N eQ, map_sub, hσ0_pi, hτ_pi]
        ext j
        by_cases hj : j < k0
        · have hji : j ≠ i := by omega
          simp [dropTail, hj, Pi.single_eq_of_ne hji]
        · simp [dropTail, hj]
      let ψ : ℝ →+ ℝ :=
        { toFun := fun t => eN ⟨σ0 (Pi.single i t) - τ i t, hdiff_mem t⟩
          map_zero' := by simp
          map_add' := fun s t => by
            have h1 : (⟨σ0 (Pi.single i (s + t)) - τ i (s + t), hdiff_mem (s + t)⟩ : N) =
                ⟨σ0 (Pi.single i s) - τ i s, hdiff_mem s⟩ +
                ⟨σ0 (Pi.single i t) - τ i t, hdiff_mem t⟩ := by
              ext; simp [Pi.single_add]; abel
            rw [h1, map_add] }
      have hpre : IsOpen (τ i ⁻¹' V0) := hV0open.preimage (hτ_cont i)
      have h0pre : (0 : ℝ) ∈ τ i ⁻¹' V0 := by
        change τ i 0 ∈ V0
        simpa using hV00
      rcases Metric.isOpen_iff.1 hpre 0 h0pre with ⟨δ, hδ, hδball⟩
      have hψ_cont : Continuous ψ := by
        apply additive_bounded_near_zero_continuous ψ hδ (C := 2)
        intro t ht
        have hτV0 : τ i t ∈ V0 := by
          apply hδball
          rw [Metric.mem_ball, Real.dist_eq, sub_zero]
          exact ht
        rcases hσ0_rep (Pi.single i t) with ⟨v, hvV0, r, hr, hrep⟩
        have hvdiff_mem : v + (-τ i t) + 0 ∈ N := by
          have h1 := hdiff_mem t
          rw [hrep] at h1
          have h2 := N.sub_mem h1 (iotaMap_mem N eN r)
          have heq : v + iotaMap N eN r - τ i t - iotaMap N eN r = v + (-τ i t) + 0 := by abel
          rwa [heq] at h2
        have hvdiff_lt : |eN ⟨v + (-τ i t) + 0, hvdiff_mem⟩| < 1 :=
          hV0ker v hvV0 (-τ i t) (hV0symm _ hτV0) 0 hV00 hvdiff_mem
        have heqN : (⟨σ0 (Pi.single i t) - τ i t, hdiff_mem t⟩ : N) =
            ⟨v + (-τ i t) + 0, hvdiff_mem⟩ + ⟨iotaMap N eN r, iotaMap_mem N eN r⟩ := by
          ext; dsimp; rw [hrep]; abel
        have hval : ψ t = eN ⟨v + (-τ i t) + 0, hvdiff_mem⟩ + r := by
          change eN ⟨σ0 (Pi.single i t) - τ i t, hdiff_mem t⟩ = _
          rw [heqN, map_add, eN_iotaMap]
        rw [hval]
        have htri := abs_add_le (eN ⟨v + (-τ i t) + 0, hvdiff_mem⟩) r
        linarith
      have heq_fn : (fun t : ℝ => σ (Pi.single i t)) = fun t => τ i t + iotaMap N eN (ψ t) := by
        ext t
        rw [hσ_eq t]
        have hiota : iotaMap N eN (ψ t) = σ0 (Pi.single i t) - τ i t :=
          iotaMap_eN N eN _ (hdiff_mem t)
        rw [hiota]
        abel
      rw [heq_fn]
      exact (hτ_cont i).add ((iotaMap_continuous N eN).comp hψ_cont)
  have hσ_cont0 : ContinuousAt σ 0 := by
    rw [ContinuousAt, map_zero, Filter.tendsto_iff_forall_eventually_mem]
    intro U hU
    rcases mem_nhds_iff.1 hU with ⟨U1, hU1sub, hU1open, hU10⟩
    rcases exists_symm_open_sum2 hU1open hU10 with ⟨V1, hV1open, hV10, _, hV12⟩
    rcases exists_symm_open_sum2 hV1open hV10 with ⟨V2, hV2open, hV20, hV2symm, hV22⟩
    let V2' : Set G := V2 ∩ V0
    have hV2'open : IsOpen V2' := hV2open.inter hV0open
    have hV2'0 : (0 : G) ∈ V2' := ⟨hV20, hV00⟩
    rcases exists_pos_iota_subset N eN hV2'open hV2'0 with ⟨ε1, hε1, hε1_sub⟩
    let ε : ℝ := min ε1 1
    have hεpos : 0 < ε := lt_min hε1 zero_lt_one
    rcases exists_open_nhds_ker_lt N eN ε hεpos with ⟨U2, hU2open, hU20, hU2ker⟩
    rcases exists_symm_open_sum3 hU2open hU20 with ⟨V30, hV30open, hV300, hV30symm, hV303⟩
    let V3 : Set G := V30 ∩ V2'
    have hV3open : IsOpen V3 := hV30open.inter hV2'open
    have hV30 : (0 : G) ∈ V3 := ⟨hV300, hV2'0⟩
    have hV3symm : ∀ g ∈ V3, -g ∈ V3 := fun g ⟨h1, h2, h3⟩ =>
      ⟨hV30symm g h1, hV2symm g h2, hV0symm g h3⟩
    have hV3ker : ∀ a ∈ V3, ∀ b ∈ V3, ∀ c ∈ V3, ∀ hg : a + b + c ∈ N,
        |eN ⟨a + b + c, hg⟩| < ε :=
      fun a ha b hb c hc hg => hU2ker _ (hV303 a ha.1 b hb.1 c hc.1) hg
    rcases tail_splitting N eN eQ hV3open hV30 hV3symm hV3ker with
      ⟨k', σ', hσ'_pi, hσ'_rep⟩
    let k1 : ℕ := max k0 k'
    have htail_in_V1 : ∀ x : ℕ → ℝ, σ (dropTail k1 x) ∈ V1 := by
      intro x
      let y : ℕ → ℝ := dropTail k1 x
      have hy_k0 : ∀ i < k0, y i = 0 :=
        fun i hi => dropTail_eq_zero_lt k1 x (lt_of_lt_of_le hi (le_max_left _ _))
      have hy_k' : ∀ i < k', y i = 0 :=
        fun i hi => dropTail_eq_zero_lt k1 x (lt_of_lt_of_le hi (le_max_right _ _))
      have hσy : σ y = σ0 y := by
        change headPart y + σ0 y = σ0 y
        rw [hhead_zero_on_tail y hy_k0, zero_add]
      have hdiff_mem : ∀ z : ℕ → ℝ, (∀ i < k1, z i = 0) → σ0 z - σ' z ∈ N := by
        intro z hz
        rw [← piMap_eq_zero_iff N eQ, map_sub, hσ0_pi, hσ'_pi]
        rw [dropTail_of_tail k0 (fun i hi => hz i (lt_of_lt_of_le hi (le_max_left _ _))),
          dropTail_of_tail k' (fun i hi => hz i (lt_of_lt_of_le hi (le_max_right _ _))), sub_self]
      have hdiff_bdd : ∀ z : ℕ → ℝ, (hz : ∀ i < k1, z i = 0) →
          |eN ⟨σ0 z - σ' z, hdiff_mem z hz⟩| ≤ 3 := by
        intro z hz
        rcases hσ0_rep z with ⟨v0, hv0, r0, hr0, hrep0⟩
        rcases hσ'_rep z with ⟨v', hv', r', hr', hrep'⟩
        have hvdiff_mem : v0 + (-v') + 0 ∈ N := by
          have h1 := hdiff_mem z hz
          rw [hrep0, hrep'] at h1
          have h2 := N.sub_mem h1 (iotaMap_mem N eN (r0 - r'))
          have heq : (v0 + iotaMap N eN r0) - (v' + iotaMap N eN r') - iotaMap N eN (r0 - r') =
              v0 + (-v') + 0 := by
            rw [map_sub]; abel
          rwa [heq] at h2
        have hvdiff_lt : |eN ⟨v0 + (-v') + 0, hvdiff_mem⟩| < 1 :=
          hV0ker v0 hv0 (-v') (hV0symm _ hv'.2.2) 0 hV00 hvdiff_mem
        have heqN : (⟨σ0 z - σ' z, hdiff_mem z hz⟩ : N) =
            ⟨v0 + (-v') + 0, hvdiff_mem⟩ + ⟨iotaMap N eN (r0 - r'), iotaMap_mem N eN _⟩ := by
          ext; dsimp; rw [hrep0, hrep', map_sub]; abel
        have hval : eN ⟨σ0 z - σ' z, hdiff_mem z hz⟩ =
            eN ⟨v0 + (-v') + 0, hvdiff_mem⟩ + (r0 - r') := by
          rw [heqN, map_add, eN_iotaMap]
        rw [hval]
        have hr'1 : |r'| ≤ 1 := le_trans hr' (min_le_right _ _)
        have htri1 := abs_add_le (eN ⟨v0 + (-v') + 0, hvdiff_mem⟩) (r0 - r')
        have htri2 := abs_sub_le r0 0 r'
        simp only [sub_zero, zero_sub, abs_neg] at htri2
        linarith
      have hy_k1 : ∀ i < k1, y i = 0 := fun i hi => dropTail_eq_zero_lt k1 x hi
      have heq_σ : σ0 y = σ' y := by
        let d : ℝ := eN ⟨σ0 y - σ' y, hdiff_mem y hy_k1⟩
        have hd0 : d = 0 := by
          by_contra hne
          have hpos : 0 < |d| := abs_pos.2 hne
          obtain ⟨m, hm⟩ : ∃ m : ℕ, 3 / |d| < (m : ℝ) := exists_nat_gt (3 / |d|)
          have hmy : ∀ i < k1, (m • y) i = 0 := fun i hi => by
            simp [hy_k1 i hi]
          have hbd := hdiff_bdd (m • y) hmy
          have hns : (⟨σ0 (m • y) - σ' (m • y), hdiff_mem (m • y) hmy⟩ : N) =
              m • ⟨σ0 y - σ' y, hdiff_mem y hy_k1⟩ := by
            ext
            change σ0 (m • y) - σ' (m • y) = m • (σ0 y - σ' y)
            rw [map_nsmul, map_nsmul, nsmul_sub]
          rw [hns, map_nsmul, nsmul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)] at hbd
          have hm' : 3 < (m : ℝ) * |d| := (div_lt_iff₀ hpos).1 hm
          linarith
        have hsub0 : σ0 y - σ' y = 0 := by
          have := iotaMap_eN N eN _ (hdiff_mem y hy_k1)
          change iotaMap N eN d = σ0 y - σ' y at this
          rw [hd0, map_zero] at this
          exact this.symm
        exact sub_eq_zero.1 hsub0
      rw [hσy, heq_σ]
      rcases hσ'_rep y with ⟨v', hv', r', hr', hrep'⟩
      rw [hrep']
      have hr'V2 : iotaMap N eN r' ∈ V2 :=
        (hε1_sub r' (le_trans hr' (min_le_left _ _))).1
      exact hV22 v' hv'.2.1 (iotaMap N eN r') hr'V2
    let headK1 : (ℕ → ℝ) → G := fun x => ∑ i ∈ Finset.range k1, σ (Pi.single i (x i))
    have hheadK1_cont : Continuous headK1 :=
      continuous_finsetSum _ fun i _ => (hσ_single_cont i).comp (continuous_apply i)
    have hheadK1_zero : headK1 0 = 0 := by
      simp [headK1]
    have hheadK1_ev : ∀ᶠ x in 𝓝 (0 : ℕ → ℝ), headK1 x ∈ V1 := by
      have hlim : Tendsto headK1 (𝓝 0) (𝓝 0) := by
        simpa [hheadK1_zero] using (hheadK1_cont.continuousAt (x := 0)).tendsto
      exact hlim (hV1open.mem_nhds hV10)
    filter_upwards [hheadK1_ev] with x hxV1
    apply hU1sub
    have hdecomp : x = (∑ i ∈ Finset.range k1, Pi.single i (x i)) + dropTail k1 x := by
      ext j
      rw [Pi.add_apply, Finset.sum_apply]
      by_cases hj : j < k1
      · have hsum : ∑ i ∈ Finset.range k1, (Pi.single i (x i) : ℕ → ℝ) j = x j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Ne.symm hij]
          · intro hnot; exact absurd (Finset.mem_range.2 hj) hnot
        simp [hsum, dropTail, hj]
      · have hsum : ∑ i ∈ Finset.range k1, (Pi.single i (x i) : ℕ → ℝ) j = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have hij : j ≠ i := by
            have := Finset.mem_range.1 hi
            omega
          simp [hij]
        simp [hsum, dropTail, hj]
    have hσ_decomp : σ x = headK1 x + σ (dropTail k1 x) := by
      conv_lhs => rw [hdecomp]
      rw [map_add, map_sum]
    rw [hσ_decomp]
    exact hV12 (headK1 x) hxV1 (σ (dropTail k1 x)) (htail_in_V1 x)
  exact ⟨σ, continuous_of_continuousAt_zero σ hσ_cont0, hσ_pi⟩

private theorem main_proof : Nonempty (G ≃ₜ+ (ℕ → ℝ)) := by
  rcases exists_full_continuous_splitting N eN eQ with ⟨σ, hσ_cont, hσ_pi⟩
  have hsub_mem : ∀ g : G, g - σ (piMap N eQ g) ∈ N := by
    intro g
    rw [← piMap_eq_zero_iff N eQ, map_sub, hσ_pi, sub_self]
  let toProd : G → ℝ × (ℕ → ℝ) := fun g =>
    (eN ⟨g - σ (piMap N eQ g), hsub_mem g⟩, piMap N eQ g)
  let fromProd : ℝ × (ℕ → ℝ) → G := fun p =>
    iotaMap N eN p.1 + σ p.2
  have htoProd_cont : Continuous toProd := by
    have h1 : Continuous (fun g : G => (⟨g - σ (piMap N eQ g), hsub_mem g⟩ : N)) :=
      (continuous_id.sub (hσ_cont.comp (piMap_continuous N eQ))).subtype_mk _
    exact (eN.continuous.comp h1).prodMk (piMap_continuous N eQ)
  have hfromProd_cont : Continuous fromProd :=
    ((iotaMap_continuous N eN).comp continuous_fst).add (hσ_cont.comp continuous_snd)
  let eProd : G ≃ₜ+ (ℝ × (ℕ → ℝ)) :=
    { toFun := toProd
      invFun := fromProd
      left_inv := fun g => by
        dsimp [toProd, fromProd]
        rw [iotaMap_eN N eN (g - σ (piMap N eQ g)) (hsub_mem g), sub_add_cancel]
      right_inv := fun ⟨r, x⟩ => by
        dsimp [toProd, fromProd]
        refine Prod.ext ?_ ?_
        · have hpi : piMap N eQ (iotaMap N eN r + σ x) = x := by
            rw [map_add, piMap_iotaMap, zero_add, hσ_pi]
          have hsub : (⟨iotaMap N eN r + σ x - σ (piMap N eQ (iotaMap N eN r + σ x)),
              hsub_mem _⟩ : N) = ⟨iotaMap N eN r, iotaMap_mem N eN r⟩ := by
            ext; dsimp; rw [hpi]; abel
          rw [hsub, eN_iotaMap]
        · dsimp only
          rw [map_add, piMap_iotaMap, zero_add, hσ_pi]
      map_add' := fun g1 g2 => by
        dsimp [toProd]
        refine Prod.ext ?_ ?_
        · have h1 : (⟨g1 + g2 - σ (piMap N eQ (g1 + g2)), hsub_mem (g1 + g2)⟩ : N) =
              ⟨g1 - σ (piMap N eQ g1), hsub_mem g1⟩ +
              ⟨g2 - σ (piMap N eQ g2), hsub_mem g2⟩ := by
            ext; dsimp; simp [map_add]; abel
          rw [h1, map_add]
        · simp [map_add]
      continuous_toFun := htoProd_cont
      continuous_invFun := hfromProd_cont }
  exact ⟨eProd.trans consEquiv⟩

end MainConstruction

end TopGroupConstruction

end TopGroup

end Extension

end OMA.P_mo_257327

theorem OMA.solution : type_of% @OMA.S_mo_257327.main := by
  intro G _ _ _ _ N _ ⟨eN⟩ ⟨eQ⟩
  exact OMA.P_mo_257327.main_proof N eN eQ
