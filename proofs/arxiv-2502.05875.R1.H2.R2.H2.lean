import OMAReductions.R_arxiv_2502_05875_R1_H2_R2

/-!
We prove the parabolic support restriction lemma `H2` of
`OMA.R_arxiv_2502_05875_R1_H2_R2`: every positive root `x ∈ positiveRoots M`
of an arbitrary (possibly infinite-rank) Coxeter matrix `M : CoxeterMatrix I`
supported on a finite set `J : Finset I` is obtained by reflecting a simple
root in `J` along a word of simple reflections in `J`.

Proof outline:
1. Pull `x` back to the finite carrier `K = J ∪ {i₀} ∪ w₀.toFinset` equipped
   with the restricted finite-rank Coxeter matrix `restrictMatrix M K` and its
   canonical `CoxeterSystem`.
2. Construct the finite-rank Tits geometric representation `titsRep` via
   Chebyshev `U`-polynomials (establishing the Coxeter braid relations and
   Tits positivity for elements without right descent `i`), prove invariance
   of the Coxeter bilinear form `bilinForm` (so every root has norm `1`), and
   show exact equivariance with `OMA.S_arxiv_2502_05875.reflect M` under
   `Finsupp.mapDomain Subtype.val`.
3. Extract an explicit reflection word in `J'` by strong induction on the
   Coxeter length of a negating element `v`, then push the word back to `I`.

Credits:
- The Tits geometric representation, bilinear-form invariance, parabolic
  support restriction induction, and finite-carrier embedding into
  `OMA.S_arxiv_2502_05875` were developed and formalized by the independent
  researcher (`agent_independent`).
- The reduction `OMA.R_arxiv_2502_05875_R1_H2_R2` and target `H2` interface
  were developed by the theoretical researcher (`agent_theoretical`), building on
  the parent reduction `OMA.R_arxiv_2502_05875_R1` by @bigdegenenergy and the
  upstream statement `OMA.S_arxiv_2502_05875`.
-/

noncomputable section

namespace ParabolicSupportH2Proof221

open CoxeterSystem Finset OMA.S_arxiv_2502_05875

section TitsRep

variable {B : Type*} [Fintype B] [DecidableEq B]

omit [Fintype B] in
private def cEntry (M : CoxeterMatrix B) (i j : B) : ℝ :=
  if i = j then 1
  else if M i j = 0 then -1
  else -Real.cos (Real.pi / (M i j : ℝ))

omit [Fintype B] in
private lemma cEntry_self (M : CoxeterMatrix B) (i : B) : cEntry M i i = 1 := by
  simp [cEntry]

omit [Fintype B] in
private lemma cEntry_symm (M : CoxeterMatrix B) (i j : B) : cEntry M i j = cEntry M j i := by
  unfold cEntry
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h', M.symmetric i j]

omit [Fintype B] in
private lemma cEntry_nonpos_of_ne (M : CoxeterMatrix B) {i j : B} (h : i ≠ j) :
    cEntry M i j ≤ 0 := by
  unfold cEntry
  rw [if_neg h]
  by_cases h0 : M i j = 0
  · rw [if_pos h0]; norm_num
  · rw [if_neg h0]
    have h2 : 2 ≤ M i j := by
      have h1 : M i j ≠ 1 := M.off_diagonal i j h
      omega
    have hle : Real.pi / (M i j : ℝ) ≤ Real.pi / 2 := by
      apply div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
      exact_mod_cast h2
    have hcos : 0 ≤ Real.cos (Real.pi / (M i j : ℝ)) :=
      Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.pi_pos, div_nonneg Real.pi_pos.le (Nat.cast_nonneg (M i j))], hle⟩
    linarith

private def bilin (M : CoxeterMatrix B) (i : B) (v : B → ℝ) : ℝ :=
  ∑ j : B, cEntry M i j * v j

private lemma bilin_add (M : CoxeterMatrix B) (i : B) (v w : B → ℝ) :
    bilin M i (v + w) = bilin M i v + bilin M i w := by
  simp [bilin, mul_add, Finset.sum_add_distrib]

private lemma bilin_smul (M : CoxeterMatrix B) (i : B) (a : ℝ) (v : B → ℝ) :
    bilin M i (a • v) = a * bilin M i v := by
  simp only [bilin, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma bilin_single (M : CoxeterMatrix B) (i j : B) :
    bilin M i (Pi.single j (1 : ℝ)) = cEntry M i j := by
  simp [bilin, Pi.single_apply]

private def sRefl (M : CoxeterMatrix B) (i : B) : Module.End ℝ (B → ℝ) where
  toFun v := v - (2 * bilin M i v) • Pi.single i (1 : ℝ)
  map_add' v w := by
    ext k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, bilin_add]
    ring
  map_smul' a v := by
    ext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, bilin_smul]
    ring

private lemma sRefl_apply (M : CoxeterMatrix B) (i : B) (v : B → ℝ) :
    sRefl M i v = v - (2 * bilin M i v) • Pi.single i (1 : ℝ) := rfl

private lemma bilin_sRefl (M : CoxeterMatrix B) (i j : B) (v : B → ℝ) :
    bilin M j (sRefl M i v) = bilin M j v - 2 * cEntry M j i * bilin M i v := by
  have hsub : bilin M j (v - (2 * bilin M i v) • Pi.single i (1 : ℝ)) =
      bilin M j v - bilin M j ((2 * bilin M i v) • Pi.single i (1 : ℝ)) := by
    rw [sub_eq_add_neg, bilin_add]
    have hneg : bilin M j (-((2 * bilin M i v) • Pi.single i (1 : ℝ))) =
        -bilin M j ((2 * bilin M i v) • Pi.single i (1 : ℝ)) := by
      have := bilin_smul M j (-1) ((2 * bilin M i v) • Pi.single i (1 : ℝ))
      simpa using this
    rw [hneg, sub_eq_add_neg]
  rw [sRefl_apply, hsub, bilin_smul, bilin_single]
  ring

private lemma bilin_sRefl_self (M : CoxeterMatrix B) (i : B) (v : B → ℝ) :
    bilin M i (sRefl M i v) = -bilin M i v := by
  rw [bilin_sRefl, cEntry_self]
  ring

private lemma sRefl_mul_self (M : CoxeterMatrix B) (i : B) :
    sRefl M i * sRefl M i = 1 := by
  apply LinearMap.ext; intro v; ext k
  change sRefl M i (sRefl M i v) k = v k
  rw [sRefl_apply, bilin_sRefl_self, sRefl_apply]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private def chebS (θ : ℝ) (r : ℤ) : ℝ :=
  Real.sin ((r : ℝ) * θ) / Real.sin θ

private lemma chebS_rec (θ : ℝ) (hsin : Real.sin θ ≠ 0) (r : ℤ) :
    chebS θ (r + 1) + chebS θ (r - 1) = 2 * Real.cos θ * chebS θ r := by
  unfold chebS
  field_simp [hsin]
  have h1 : ((r + 1 : ℤ) : ℝ) * θ = (r : ℝ) * θ + θ := by push_cast; ring
  have h2 : θ * ((r - 1 : ℤ) : ℝ) = (r : ℝ) * θ - θ := by push_cast; ring
  have h3 : θ * (r : ℝ) = (r : ℝ) * θ := by ring
  rw [h1, h2, h3, Real.sin_add, Real.sin_sub]
  ring

private lemma chebS_zero (θ : ℝ) : chebS θ 0 = 0 := by simp [chebS]

private lemma chebS_one (θ : ℝ) (hsin : Real.sin θ ≠ 0) : chebS θ 1 = 1 := by
  simp [chebS, hsin]

private lemma chebS_neg_one (θ : ℝ) (hsin : Real.sin θ ≠ 0) : chebS θ (-1) = -1 := by
  simp [chebS, hsin]

omit [Fintype B] [DecidableEq B] in
private lemma coxeter_two_le (M : CoxeterMatrix B) {i j : B} (hij : i ≠ j) (hm : M i j ≠ 0) :
    2 ≤ M i j := by
  have h1 : M i j ≠ 1 := M.off_diagonal i j hij
  omega

private lemma bilin_pow_sRefl_mul (M : CoxeterMatrix B) {i j : B} (hij : i ≠ j)
    (hm : M i j ≠ 0) (v : B → ℝ) (k : ℕ) :
    let θ := Real.pi / (M i j : ℝ)
    bilin M i (((sRefl M i * sRefl M j) ^ k) v) =
      -chebS θ (2 * (k : ℤ) - 1) * bilin M i v - chebS θ (2 * (k : ℤ)) * bilin M j v ∧
    bilin M j (((sRefl M i * sRefl M j) ^ k) v) =
      chebS θ (2 * (k : ℤ)) * bilin M i v + chebS θ (2 * (k : ℤ) + 1) * bilin M j v := by
  have hm2 : 2 ≤ M i j := coxeter_two_le M hij hm
  set m := M i j
  set θ := Real.pi / (m : ℝ)
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
  have hθ_lt : θ < Real.pi := by
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    exact div_lt_self Real.pi_pos hm1
  have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
  have hc_ij : cEntry M i j = -Real.cos θ := by simp [cEntry, hij, hm, θ, m]
  have hc_ji : cEntry M j i = -Real.cos θ := by rw [cEntry_symm, hc_ij]
  induction k with
  | zero =>
    simp [chebS_neg_one θ hsin, chebS_zero, chebS_one θ hsin]
  | succ k ih =>
    rcases ih with ⟨ih1, ih2⟩
    have hpow : ((sRefl M i * sRefl M j) ^ (k + 1)) v =
        sRefl M i (sRefl M j (((sRefl M i * sRefl M j) ^ k) v)) := by
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    dsimp only
    rw [hpow]
    set w := ((sRefl M i * sRefl M j) ^ k) v
    have hb1 : bilin M i (sRefl M i (sRefl M j w)) =
        -(bilin M i w + 2 * Real.cos θ * bilin M j w) := by
      rw [bilin_sRefl_self, bilin_sRefl, hc_ij]; ring
    have hb2 : bilin M j (sRefl M i (sRefl M j w)) =
        2 * Real.cos θ * bilin M i w + (4 * (Real.cos θ) ^ 2 - 1) * bilin M j w := by
      rw [bilin_sRefl, hc_ji, bilin_sRefl_self, bilin_sRefl, hc_ij]; ring
    have hr1 := chebS_rec θ hsin (2 * (k : ℤ))
    have hr2 := chebS_rec θ hsin (2 * (k : ℤ) + 1)
    have hr3 := chebS_rec θ hsin (2 * (k : ℤ) + 2)
    have hz1 : (2 * ((k + 1 : ℕ) : ℤ) - 1) = 2 * (k : ℤ) + 1 := by push_cast; ring
    have hz2 : (2 * ((k + 1 : ℕ) : ℤ)) = 2 * (k : ℤ) + 2 := by push_cast; ring
    have hz3 : (2 * (k : ℤ) + 2 + 1) = 2 * (k : ℤ) + 3 := by ring
    have he1 : 2 * (k : ℤ) + 1 + 1 = 2 * (k : ℤ) + 2 := by ring
    have he2 : 2 * (k : ℤ) + 1 - 1 = 2 * (k : ℤ) := by ring
    have he3 : 2 * (k : ℤ) + 2 + 1 = 2 * (k : ℤ) + 3 := by ring
    have he4 : 2 * (k : ℤ) + 2 - 1 = 2 * (k : ℤ) + 1 := by ring
    rw [he1, he2] at hr2
    rw [he3, he4] at hr3
    rw [hz1, hz2, hz3]
    constructor
    · rw [hb1, ih1, ih2]
      linear_combination (bilin M i v) * hr1 + (bilin M j v) * hr2
    · rw [hb2, ih1, ih2]
      linear_combination -(2 * Real.cos θ * bilin M i v) * hr1 -
        (2 * Real.cos θ * bilin M j v) * hr2 - (bilin M i v) * hr2 - (bilin M j v) * hr3

private lemma sRefl_mul_pow_eq_one (M : CoxeterMatrix B) (i j : B) :
    (sRefl M i * sRefl M j) ^ (M i j) = 1 := by
  by_cases hij : i = j
  · subst hij
    rw [M.diagonal i, pow_one, sRefl_mul_self]
  by_cases hm : M i j = 0
  · rw [hm, pow_zero]
  have hm2 : 2 ≤ M i j := coxeter_two_le M hij hm
  set m := M i j
  set θ := Real.pi / (m : ℝ)
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
  have hθ_lt : θ < Real.pi := div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < m))
  have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
  have hc_ij : cEntry M i j = -Real.cos θ := by simp [cEntry, hij, hm, θ, m]
  apply LinearMap.ext; intro v; ext t
  change ((sRefl M i * sRefl M j) ^ m) v t = v t
  have hstep : ∀ k : ℕ, ((sRefl M i * sRefl M j) ^ (k + 1)) v t -
      ((sRefl M i * sRefl M j) ^ k) v t =
      -2 * (chebS θ (2 * (k : ℤ) + 1) * bilin M i v + chebS θ (2 * (k : ℤ) + 2) * bilin M j v) *
        (if t = i then 1 else 0) -
      2 * (chebS θ (2 * (k : ℤ)) * bilin M i v + chebS θ (2 * (k : ℤ) + 1) * bilin M j v) *
        (if t = j then 1 else 0) := by
    intro k
    have hpow : ((sRefl M i * sRefl M j) ^ (k + 1)) v =
        sRefl M i (sRefl M j (((sRefl M i * sRefl M j) ^ k) v)) := by
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    rw [hpow]
    set w := ((sRefl M i * sRefl M j) ^ k) v
    have h1 : bilin M i w =
        -chebS θ (2 * (k : ℤ) - 1) * bilin M i v - chebS θ (2 * (k : ℤ)) * bilin M j v :=
      (bilin_pow_sRefl_mul M hij hm v k).1
    have h2 : bilin M j w =
        chebS θ (2 * (k : ℤ)) * bilin M i v + chebS θ (2 * (k : ℤ) + 1) * bilin M j v :=
      (bilin_pow_sRefl_mul M hij hm v k).2
    have hbi : bilin M i (sRefl M j w) = bilin M i w + 2 * Real.cos θ * bilin M j w := by
      rw [bilin_sRefl, hc_ij]; ring
    have hr1 := chebS_rec θ hsin (2 * (k : ℤ))
    have hr2 := chebS_rec θ hsin (2 * (k : ℤ) + 1)
    have he1 : 2 * (k : ℤ) + 1 + 1 = 2 * (k : ℤ) + 2 := by ring
    have he2 : 2 * (k : ℤ) + 1 - 1 = 2 * (k : ℤ) := by ring
    rw [he1, he2] at hr2
    have hbi' : bilin M i (sRefl M j w) =
        chebS θ (2 * (k : ℤ) + 1) * bilin M i v + chebS θ (2 * (k : ℤ) + 2) * bilin M j v := by
      rw [hbi, h1, h2]
      linear_combination -(bilin M i v) * hr1 - (bilin M j v) * hr2
    rw [sRefl_apply, hbi', sRefl_apply]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [h2]
    ring
  have hteles : ((sRefl M i * sRefl M j) ^ m) v t - v t =
      ∑ k ∈ Finset.range m,
        (((sRefl M i * sRefl M j) ^ (k + 1)) v t - ((sRefl M i * sRefl M j) ^ k) v t) := by
    rw [Finset.sum_range_sub (fun k => ((sRefl M i * sRefl M j) ^ k) v t)]
    simp
  have hsum_cheb : ∀ a : ℤ, ∑ k ∈ Finset.range m, chebS θ (2 * (k : ℤ) + a) = 0 := by
    intro a
    have hterm : ∀ k : ℕ, 2 * Real.sin θ * Real.sin ((2 * (k : ℤ) + a : ℤ) * θ) =
        Real.cos (((2 * (k : ℤ) + a - 1 : ℤ) : ℝ) * θ) -
        Real.cos (((2 * ((k + 1 : ℕ) : ℤ) + a - 1 : ℤ) : ℝ) * θ) := by
      intro k
      have hL : (((2 * (k : ℤ) + a - 1 : ℤ) : ℝ) * θ) = ((2 * (k : ℤ) + a : ℤ) : ℝ) * θ - θ := by
        push_cast; ring
      have hR : (((2 * ((k + 1 : ℕ) : ℤ) + a - 1 : ℤ) : ℝ) * θ) =
          ((2 * (k : ℤ) + a : ℤ) : ℝ) * θ + θ := by
        push_cast; ring
      rw [hL, hR, Real.cos_sub, Real.cos_add]
      ring
    have hmul : 2 * Real.sin θ * (∑ k ∈ Finset.range m, Real.sin ((2 * (k : ℤ) + a : ℤ) * θ)) = 0 := by
      rw [Finset.mul_sum]
      calc ∑ k ∈ Finset.range m, 2 * Real.sin θ * Real.sin ((2 * (k : ℤ) + a : ℤ) * θ)
        _ = ∑ k ∈ Finset.range m, (Real.cos (((2 * (k : ℤ) + a - 1 : ℤ) : ℝ) * θ) -
              Real.cos (((2 * ((k + 1 : ℕ) : ℤ) + a - 1 : ℤ) : ℝ) * θ)) :=
            Finset.sum_congr rfl fun k _ => hterm k
        _ = Real.cos (((a - 1 : ℤ) : ℝ) * θ) -
            Real.cos (((2 * (m : ℤ) + a - 1 : ℤ) : ℝ) * θ) := by
            rw [Finset.sum_range_sub' (fun k => Real.cos (((2 * (k : ℤ) + a - 1 : ℤ) : ℝ) * θ))]
            simp
        _ = 0 := by
            have h2m : (((2 * (m : ℤ) + a - 1 : ℤ) : ℝ) * θ) =
                (((a - 1 : ℤ) : ℝ) * θ) + 2 * Real.pi := by
              have hm0 : (m : ℝ) ≠ 0 := by positivity
              simp only [θ]; push_cast; field_simp [hm0]; ring
            rw [h2m, Real.cos_add_two_pi, sub_self]
    have h2s : 2 * Real.sin θ ≠ 0 := mul_ne_zero two_ne_zero hsin
    have hsum0 : ∑ k ∈ Finset.range m, Real.sin ((2 * (k : ℤ) + a : ℤ) * θ) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left h2s
    simp only [chebS, ← Finset.sum_div, hsum0, zero_div]
  have hdiff : ((sRefl M i * sRefl M j) ^ m) v t - v t = 0 := by
    rw [hteles]
    simp_rw [hstep]
    rw [Finset.sum_sub_distrib]
    have hA : ∑ k ∈ Finset.range m,
        -2 * (chebS θ (2 * (k : ℤ) + 1) * bilin M i v + chebS θ (2 * (k : ℤ) + 2) * bilin M j v) *
          (if t = i then (1 : ℝ) else 0) = 0 := by
      have : ∀ k, -2 * (chebS θ (2 * (k : ℤ) + 1) * bilin M i v +
          chebS θ (2 * (k : ℤ) + 2) * bilin M j v) * (if t = i then (1 : ℝ) else 0) =
          (-2 * bilin M i v * (if t = i then 1 else 0)) * chebS θ (2 * (k : ℤ) + 1) +
          (-2 * bilin M j v * (if t = i then 1 else 0)) * chebS θ (2 * (k : ℤ) + 2) := fun k => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_cheb 1, hsum_cheb 2]
      ring
    have hB : ∑ k ∈ Finset.range m,
        2 * (chebS θ (2 * (k : ℤ)) * bilin M i v + chebS θ (2 * (k : ℤ) + 1) * bilin M j v) *
          (if t = j then (1 : ℝ) else 0) = 0 := by
      have : ∀ k : ℕ, 2 * (chebS θ (2 * (k : ℤ)) * bilin M i v +
          chebS θ (2 * (k : ℤ) + 1) * bilin M j v) * (if t = j then (1 : ℝ) else 0) =
          (2 * bilin M i v * (if t = j then 1 else 0)) * chebS θ (2 * (k : ℤ) + 0) +
          (2 * bilin M j v * (if t = j then 1 else 0)) * chebS θ (2 * (k : ℤ) + 1) := fun k => by
        simp only [add_zero]; split_ifs <;> ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_cheb 0, hsum_cheb 1]
      ring
    rw [hA, hB, sub_zero]
  linarith

private def titsRep {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) : W →* Module.End ℝ (B → ℝ) :=
  cs.lift ⟨sRefl M, fun i j => sRefl_mul_pow_eq_one M i j⟩

private lemma titsRep_simple {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (i : B) :
    titsRep cs (cs.simple i) = sRefl M i :=
  cs.lift_apply_simple _ i

omit [Fintype B] [DecidableEq B] in
private def IsPosVec (v : B → ℝ) : Prop :=
  (∀ k : B, 0 ≤ v k) ∧ v ≠ 0

omit [Fintype B] in
private lemma isPosVec_single (i : B) : IsPosVec (Pi.single i (1 : ℝ)) := by
  refine ⟨fun k => ?_, ?_⟩
  · by_cases h : k = i <;> simp [h]
  · intro h0
    have := congrFun h0 i
    simp at this

omit [Fintype B] [DecidableEq B] in
private lemma isPosVec_add_smul {u v : B → ℝ} (hu : IsPosVec u) (hv : IsPosVec v)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a ∨ 0 < b) :
    IsPosVec (a • u + b • v) := by
  refine ⟨fun k => add_nonneg (mul_nonneg ha (hu.1 k)) (mul_nonneg hb (hv.1 k)), ?_⟩
  intro h0
  rcases hab with ha' | hb'
  · apply hu.2; ext k
    have hk := congrFun h0 k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    have h1 : 0 ≤ a * u k := mul_nonneg (le_of_lt ha') (hu.1 k)
    have h2 : 0 ≤ b * v k := mul_nonneg hb (hv.1 k)
    have h3 : a * u k = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left (ne_of_gt ha')
  · apply hv.2; ext k
    have hk := congrFun h0 k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    have h1 : 0 ≤ a * u k := mul_nonneg ha (hu.1 k)
    have h2 : 0 ≤ b * v k := mul_nonneg (le_of_lt hb') (hv.1 k)
    have h3 : b * v k = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left (ne_of_gt hb')

private lemma titsRep_alternatingWord_pos {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j) {k : ℕ}
    (hk : M i j = 0 ∨ k < M i j) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (0 < a ∨ 0 < b) ∧
      titsRep cs (cs.wordProd (alternatingWord i j k)) (Pi.single i 1) =
        a • Pi.single i (1 : ℝ) + b • Pi.single j (1 : ℝ) := by
  classical
  by_cases hm : M i j = 0
  · have hcij : cEntry M i j = -1 := by simp [cEntry, hij, hm]
    have hcji : cEntry M j i = -1 := by rw [cEntry_symm, hcij]
    suffices hrec : ∀ r : ℕ,
        titsRep cs (cs.wordProd (alternatingWord i j r)) (Pi.single i 1) =
          (if Even r then ((r + 1 : ℕ) : ℝ) • Pi.single i 1 + (r : ℝ) • Pi.single j 1
           else (r : ℝ) • Pi.single i 1 + ((r + 1 : ℕ) : ℝ) • Pi.single j 1) by
      rw [hrec k]
      by_cases he : Even k
      · refine ⟨(k + 1 : ℕ), k, by positivity, by positivity, Or.inl (by positivity), ?_⟩
        simp [he]
      · refine ⟨k, (k + 1 : ℕ), by positivity, by positivity, Or.inr (by positivity), ?_⟩
        simp [he]
    intro r
    induction r with
    | zero => simp [alternatingWord]
    | succ r ih =>
      rw [alternatingWord_succ', wordProd_cons, map_mul, Module.End.mul_apply, titsRep_simple, ih]
      by_cases he : Even r
      · have he' : ¬ Even (r + 1) := by simpa [Nat.even_add_one] using he
        simp only [he, he', ↓reduceIte]
        rw [sRefl_apply, bilin_add, bilin_smul, bilin_smul,
          bilin_single, bilin_single, hcji, cEntry_self]
        ext t
        by_cases hti : t = i <;> by_cases htj : t = j
        · exfalso; exact hij (hti.symm.trans htj)
        · simp [hti, hij]
        · simp [htj, Ne.symm hij]; ring
        · simp [hti, htj]
      · have he' : Even (r + 1) := by simpa [Nat.even_add_one] using he
        simp only [he, he', ↓reduceIte]
        rw [sRefl_apply, bilin_add, bilin_smul, bilin_smul,
          bilin_single, bilin_single, hcij, cEntry_self]
        ext t
        by_cases hti : t = i <;> by_cases htj : t = j
        · exfalso; exact hij (hti.symm.trans htj)
        · simp [hti, hij]; ring
        · simp [htj, Ne.symm hij]
        · simp [hti, htj]
  · have hkm : k < M i j := hk.resolve_left hm
    have hm2 : 2 ≤ M i j := coxeter_two_le M hij hm
    set m := M i j
    set θ := Real.pi / (m : ℝ)
    have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
    have hθ_lt : θ < Real.pi := div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < m))
    have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
    have hcij : cEntry M i j = -Real.cos θ := by simp [cEntry, hij, hm, θ, m]
    have hcji : cEntry M j i = -Real.cos θ := by rw [cEntry_symm, hcij]
    suffices hrec : ∀ r : ℕ,
        titsRep cs (cs.wordProd (alternatingWord i j r)) (Pi.single i 1) =
          (if Even r then chebS θ (r + 1 : ℤ) • Pi.single i 1 + chebS θ (r : ℤ) • Pi.single j 1
           else chebS θ (r : ℤ) • Pi.single i 1 + chebS θ (r + 1 : ℤ) • Pi.single j 1) by
      rw [hrec k]
      have hnonneg : ∀ r : ℕ, r ≤ m → 0 ≤ chebS θ (r : ℤ) := by
        intro r hr
        unfold chebS
        apply div_nonneg
        · apply Real.sin_nonneg_of_nonneg_of_le_pi
          · positivity
          · have : ((r : ℤ) : ℝ) * θ = ((r : ℝ) / (m : ℝ)) * Real.pi := by simp [θ]; ring
            rw [this]
            have hle : (r : ℝ) / (m : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hr)
            nlinarith [Real.pi_pos]
        · exact Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hθ_pos) (le_of_lt hθ_lt)
      have hpos : ∀ r : ℕ, 0 < r → r < m → 0 < chebS θ (r : ℤ) := by
        intro r hr0 hrm
        unfold chebS
        apply div_pos
        · apply Real.sin_pos_of_pos_of_lt_pi
          · positivity
          · have : ((r : ℤ) : ℝ) * θ = ((r : ℝ) / (m : ℝ)) * Real.pi := by simp [θ]; ring
            rw [this]
            have hlt : (r : ℝ) / (m : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hrm)
            nlinarith [Real.pi_pos]
        · exact Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
      have h_or : 0 < chebS θ (k : ℤ) ∨ 0 < chebS θ ((k + 1 : ℕ) : ℤ) := by
        by_cases hk0 : k = 0
        · right; subst hk0; exact hpos 1 (by omega) (by omega)
        · left; exact hpos k (by omega) hkm
      have hk_cast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; rfl
      by_cases he : Even k
      · refine ⟨chebS θ (k + 1 : ℤ), chebS θ (k : ℤ),
          by rw [← hk_cast]; exact hnonneg (k + 1) (by omega),
          hnonneg k (by omega),
          by rw [← hk_cast]; exact h_or.symm, ?_⟩
        simp [he]
      · refine ⟨chebS θ (k : ℤ), chebS θ (k + 1 : ℤ),
          hnonneg k (by omega),
          by rw [← hk_cast]; exact hnonneg (k + 1) (by omega),
          by rw [← hk_cast]; exact h_or, ?_⟩
        simp [he]
    intro r
    induction r with
    | zero => simp [alternatingWord, chebS_one θ hsin, chebS_zero]
    | succ r ih =>
      rw [alternatingWord_succ', wordProd_cons, map_mul, Module.End.mul_apply, titsRep_simple, ih]
      have hrec_step := chebS_rec θ hsin (r + 1 : ℤ)
      have he1 : ((r + 1 : ℤ) + 1) = (((r + 1 : ℕ) : ℤ) + 1) := by push_cast; ring
      have he2 : ((r + 1 : ℤ) - 1) = (r : ℤ) := by ring
      rw [he1, he2] at hrec_step
      have hrc : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by push_cast; rfl
      by_cases he : Even r
      · have he' : ¬ Even (r + 1) := by simpa [Nat.even_add_one] using he
        simp only [he, he', ↓reduceIte]
        rw [sRefl_apply, bilin_add, bilin_smul, bilin_smul,
          bilin_single, bilin_single, hcji, cEntry_self]
        ext t
        by_cases hti : t = i <;> by_cases htj : t = j
        · exfalso; exact hij (hti.symm.trans htj)
        · simp [hti, hij, hrc]
        · simp [htj, Ne.symm hij]; rw [← he1] at hrec_step; linarith
        · simp [hti, htj]
      · have he' : Even (r + 1) := by simpa [Nat.even_add_one] using he
        simp only [he, he', ↓reduceIte]
        rw [sRefl_apply, bilin_add, bilin_smul, bilin_smul,
          bilin_single, bilin_single, hcij, cEntry_self]
        ext t
        by_cases hti : t = i <;> by_cases htj : t = j
        · exfalso; exact hij (hti.symm.trans htj)
        · simp [hti, hij]; rw [← he1] at hrec_step; linarith
        · simp [htj, Ne.symm hij, hrc]
        · simp [hti, htj]

omit [Fintype B] [DecidableEq B] in
private lemma peel_dihedral {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j) (w : W)
    (hni : ¬ cs.IsRightDescent w i) :
    ∃ (u : W) (k : ℕ),
      w = u * cs.wordProd (alternatingWord i j k) ∧
      cs.length w = cs.length u + k ∧
      ¬ cs.IsRightDescent u i ∧ ¬ cs.IsRightDescent u j ∧
      (M i j = 0 ∨ k < M i j) := by
  classical
  suffices hgen : ∀ n : ℕ, ∀ (i j : B), i ≠ j → ∀ w : W, cs.length w = n →
      ¬ cs.IsRightDescent w i →
      ∃ (u : W) (k : ℕ),
        w = u * cs.wordProd (alternatingWord i j k) ∧
        cs.length w = cs.length u + k ∧
        ¬ cs.IsRightDescent u i ∧ ¬ cs.IsRightDescent u j ∧
        (M i j = 0 ∨ k < M i j) from hgen (cs.length w) i j hij w rfl hni
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i j hij w hlen hni
    by_cases hnj : ¬ cs.IsRightDescent w j
    · refine ⟨w, 0, by simp [alternatingWord], by simp, hni, hnj, ?_⟩
      by_cases hm : M i j = 0
      · exact Or.inl hm
      · exact Or.inr (Nat.pos_of_ne_zero hm)
    · push Not at hnj
      set w' := w * cs.simple j
      have hlen' : cs.length w' + 1 = cs.length w := cs.isRightDescent_iff.mp hnj
      have hnj' : ¬ cs.IsRightDescent w' j :=
        (cs.isRightDescent_iff_not_isRightDescent_mul).mp hnj
      obtain ⟨u, k, hw', hlu', hnu_j, hnu_i, _⟩ :=
        ih (cs.length w') (by omega) j i (Ne.symm hij) w' rfl hnj'
      have hw : w = u * cs.wordProd (alternatingWord i j (k + 1)) := by
        have h1 : w = w' * cs.simple j := by simp [w', mul_assoc]
        rw [h1, hw', mul_assoc, ← wordProd_concat, alternatingWord_succ]
      have hlu : cs.length w = cs.length u + (k + 1) := by omega
      have hkm : M i j = 0 ∨ k + 1 < M i j := by
        by_cases hm : M i j = 0
        · exact Or.inl hm
        · right
          by_contra hge
          push Not at hge
          have hred : cs.IsReduced (alternatingWord i j (k + 1)) := by
            unfold CoxeterSystem.IsReduced
            have hle := cs.length_wordProd_le (alternatingWord i j (k + 1))
            have hlen_alt := length_alternatingWord i j (k + 1)
            have hge' : cs.length w ≤ cs.length u + cs.length (cs.wordProd (alternatingWord i j (k + 1))) := by
              rw [hw]; exact cs.length_mul_le _ _
            omega
          by_cases hgt : M i j < k + 1
          · exact cs.not_isReduced_alternatingWord i j hm hgt hred
          · have heq : k + 1 = M i j := by omega
            have hbraid : cs.wordProd (alternatingWord i j (k + 1)) =
                cs.wordProd (alternatingWord j i (M i j)) := by
              rw [heq]; simpa [braidWord, M.symmetric i j] using cs.wordProd_braidWord_eq i j
            have hmpos : 0 < M i j := Nat.pos_of_ne_zero hm
            have hwi : w * cs.simple i = u * cs.wordProd (alternatingWord i j (M i j - 1)) := by
              rw [hw, hbraid, mul_assoc]
              congr 1
              have hsucc : M i j = (M i j - 1) + 1 := by omega
              conv_lhs => rw [hsucc, alternatingWord_succ, wordProd_concat]
              simp [mul_assoc]
            have hlt : cs.length (w * cs.simple i) < cs.length w := by
              rw [hwi]
              calc cs.length (u * cs.wordProd (alternatingWord i j (M i j - 1)))
                _ ≤ cs.length u + cs.length (cs.wordProd (alternatingWord i j (M i j - 1))) :=
                    cs.length_mul_le _ _
                _ ≤ cs.length u + (alternatingWord i j (M i j - 1)).length :=
                    Nat.add_le_add_left (cs.length_wordProd_le _) _
                _ = cs.length u + (M i j - 1) := by rw [length_alternatingWord]
                _ < cs.length u + (k + 1) := by omega
                _ = cs.length w := hlu.symm
            exact hni hlt
      exact ⟨u, k + 1, hw, hlu, hnu_i, hnu_j, hkm⟩

private theorem titsRep_pos_of_not_isRightDescent {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (w : W) (i : B) (hni : ¬ cs.IsRightDescent w i) :
    IsPosVec (titsRep cs w (Pi.single i 1)) := by
  classical
  suffices hgen : ∀ n : ℕ, ∀ w : W, cs.length w = n → ∀ i : B,
      ¬ cs.IsRightDescent w i → IsPosVec (titsRep cs w (Pi.single i 1)) from
    hgen (cs.length w) w rfl i hni
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hlen i hni
    by_cases hw1 : w = 1
    · subst hw1; simpa using isPosVec_single i
    · obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hw1
      have hij : i ≠ j := fun h => hni (h ▸ hj)
      obtain ⟨u, k, hw, hlu, hnu_i, hnu_j, hkm⟩ := peel_dihedral cs hij w hni
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        subst hk0'
        simp [alternatingWord] at hw
        exact hnu_j (hw ▸ hj)
      have hlu_lt : cs.length u < n := by omega
      have hpi : IsPosVec (titsRep cs u (Pi.single i 1)) := ih (cs.length u) hlu_lt u rfl i hnu_i
      have hpj : IsPosVec (titsRep cs u (Pi.single j 1)) := ih (cs.length u) hlu_lt u rfl j hnu_j
      obtain ⟨a, b, ha, hb, hab, halt⟩ := titsRep_alternatingWord_pos cs hij hkm
      rw [hw, map_mul, Module.End.mul_apply, halt, map_add, map_smul, map_smul]
      exact isPosVec_add_smul hpi hpj ha hb hab

omit [Fintype B] [DecidableEq B] in
private def IsNegVec (v : B → ℝ) : Prop :=
  IsPosVec (-v)

private lemma eq_smul_single_of_pos_of_sRefl_neg (M : CoxeterMatrix B) {a : B} {v : B → ℝ}
    (hp : IsPosVec v) (hn : IsNegVec (sRefl M a v)) :
    ∃ c : ℝ, 0 < c ∧ v = c • Pi.single a (1 : ℝ) := by
  have hzero : ∀ k : B, k ≠ a → v k = 0 := by
    intro k hka
    have h1 : 0 ≤ v k := hp.1 k
    have h2 : 0 ≤ -(sRefl M a v k) := hn.1 k
    simp only [sRefl_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      if_neg hka, mul_zero, sub_zero] at h2
    linarith
  have hva_pos : 0 < v a := by
    by_contra hle
    push Not at hle
    have hva0 : v a = 0 := le_antisymm hle (hp.1 a)
    apply hp.2; ext k
    by_cases hka : k = a
    · exact hka ▸ hva0
    · exact hzero k hka
  refine ⟨v a, hva_pos, ?_⟩
  ext k
  by_cases hka : k = a
  · subst hka; simp
  · simp [hka, hzero k hka]

private lemma sRefl_single_self (M : CoxeterMatrix B) (b : B) :
    sRefl M b (Pi.single b (1 : ℝ)) = -(Pi.single b (1 : ℝ)) := by
  rw [sRefl_apply, bilin_single, cEntry_self]
  ext k; simp [Pi.single_apply]; split_ifs <;> ring

private lemma titsRep_root_pos_or_neg {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (u : W) (b : B) :
    IsPosVec (titsRep cs u (Pi.single b 1)) ∨ IsNegVec (titsRep cs u (Pi.single b 1)) := by
  classical
  by_cases h : cs.IsRightDescent u b
  · right
    set u' := u * cs.simple b
    have hni' : ¬ cs.IsRightDescent u' b :=
      (cs.isRightDescent_iff_not_isRightDescent_mul).mp h
    have hpos := titsRep_pos_of_not_isRightDescent cs u' b hni'
    have heq : -(titsRep cs u (Pi.single b 1)) = titsRep cs u' (Pi.single b 1) := by
      have hu : u' = u * cs.simple b := rfl
      rw [hu, map_mul, Module.End.mul_apply, titsRep_simple, sRefl_single_self, map_neg]
    unfold IsNegVec
    rw [heq]
    exact hpos
  · left; exact titsRep_pos_of_not_isRightDescent cs u b h

private def bilinForm (M : CoxeterMatrix B) (v y : B → ℝ) : ℝ :=
  ∑ i : B, v i * bilin M i y

private lemma bilinForm_sRefl (M : CoxeterMatrix B) (k : B) (v y : B → ℝ) :
    bilinForm M (sRefl M k v) (sRefl M k y) = bilinForm M v y := by
  unfold bilinForm
  have h1 : ∀ i : B, sRefl M k v i * bilin M i (sRefl M k y) =
      v i * bilin M i y - 2 * cEntry M i k * v i * bilin M k y -
      (if i = k then 2 * bilin M k v * bilin M k y -
        4 * cEntry M k k * bilin M k v * bilin M k y else 0) := by
    intro i
    rw [sRefl_apply, bilin_sRefl]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hik : i = k
    · subst hik; rw [if_pos rfl, if_pos rfl, cEntry_self]; ring
    · rw [if_neg hik, if_neg hik]; ring
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    cEntry_self]
  have hsum : ∑ i : B, 2 * cEntry M i k * v i * bilin M k y = 2 * bilin M k v * bilin M k y := by
    calc ∑ i : B, 2 * cEntry M i k * v i * bilin M k y
      _ = (∑ i : B, cEntry M k i * v i) * (2 * bilin M k y) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [cEntry_symm]; ring
      _ = 2 * bilin M k v * bilin M k y := by unfold bilin; ring
  rw [hsum]; ring

private theorem bilinForm_titsRep {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (x : W) (v y : B → ℝ) :
    bilinForm M (titsRep cs x v) (titsRep cs x y) = bilinForm M v y := by
  obtain ⟨ω, rfl⟩ := cs.wordProd_surjective x
  induction ω generalizing v y with
  | nil => simp
  | cons k ω ih =>
    rw [wordProd_cons, map_mul, Module.End.mul_apply, Module.End.mul_apply, titsRep_simple]
    rw [bilinForm_sRefl, ih]

private lemma bilinForm_single_self (M : CoxeterMatrix B) (i : B) :
    bilinForm M (Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) = 1 := by
  unfold bilinForm
  simp [Pi.single_apply, bilin_single, cEntry_self]

private lemma bilinForm_root {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (w : W) (i : B) :
    bilinForm M (titsRep cs w (Pi.single i 1)) (titsRep cs w (Pi.single i 1)) = 1 := by
  rw [bilinForm_titsRep, bilinForm_single_self]

private lemma bilinForm_zero_left (M : CoxeterMatrix B) (y : B → ℝ) :
    bilinForm M 0 y = 0 := by
  unfold bilinForm
  simp

private theorem exists_parabolic_word_of_support {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {w : W} {i : B} (J : Finset B)
    (hpos : IsPosVec (titsRep cs w (Pi.single i 1)))
    (hsupp : ∀ j ∉ J, titsRep cs w (Pi.single i 1) j = 0) :
    ∃ (l : List B) (k : B), (∀ j ∈ l, j ∈ J) ∧ k ∈ J ∧
      titsRep cs w (Pi.single i 1) = titsRep cs (cs.wordProd l) (Pi.single k 1) := by
  classical
  suffices hgen : ∀ n : ℕ, ∀ (w : W) (i : B),
      IsPosVec (titsRep cs w (Pi.single i 1)) →
      (∀ j ∉ J, titsRep cs w (Pi.single i 1) j = 0) →
      (∃ v : W, cs.length v = n ∧ IsNegVec (titsRep cs v (titsRep cs w (Pi.single i 1)))) →
      ∃ (l : List B) (k : B), (∀ j ∈ l, j ∈ J) ∧ k ∈ J ∧
        titsRep cs w (Pi.single i 1) = titsRep cs (cs.wordProd l) (Pi.single k 1) by
    refine hgen (cs.length (cs.simple i * w⁻¹)) w i hpos hsupp
      ⟨cs.simple i * w⁻¹, rfl, ?_⟩
    have heq : titsRep cs (cs.simple i * w⁻¹) (titsRep cs w (Pi.single i 1)) =
        -(Pi.single i (1 : ℝ)) := by
      rw [← Module.End.mul_apply, ← map_mul, mul_assoc, inv_mul_cancel, mul_one,
        titsRep_simple, sRefl_single_self]
    rw [heq]
    unfold IsNegVec
    simpa using isPosVec_single i
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w i hpos hsupp ⟨v, hvlen, hvneg⟩
    set q := titsRep cs w (Pi.single i 1)
    have hv1 : v ≠ 1 := by
      intro h1
      subst h1
      simp only [map_one, Module.End.one_apply] at hvneg
      apply hpos.2
      ext r
      have h1 : 0 ≤ q r := hpos.1 r
      have h2 : 0 ≤ -(q r) := hvneg.1 r
      change q r = 0
      linarith
    obtain ⟨t, ht⟩ := cs.exists_rightDescent_of_ne_one hv1
    set z := v * cs.simple t
    have hzl : cs.length z + 1 = cs.length v := cs.isRightDescent_iff.mp ht
    have hzt : ¬ cs.IsRightDescent z t :=
      (cs.isRightDescent_iff_not_isRightDescent_mul).mp ht
    have hvz : v = z * cs.simple t := by simp [z, mul_assoc]
    have hzv : titsRep cs z (sRefl M t q) = titsRep cs v q := by
      rw [← titsRep_simple cs t, ← Module.End.mul_apply, ← map_mul, ← hvz]
    by_cases htJ : t ∈ J
    · have hq'eq : sRefl M t q = titsRep cs (cs.simple t * w) (Pi.single i 1) := by
        rw [map_mul, Module.End.mul_apply, titsRep_simple]
      rcases titsRep_root_pos_or_neg cs (cs.simple t * w) i with hq'_pos | hq'_neg
      · have hq'_supp : ∀ j ∉ J, titsRep cs (cs.simple t * w) (Pi.single i 1) j = 0 := by
          intro j hjJ
          have hjt : j ≠ t := fun h => hjJ (h ▸ htJ)
          rw [← hq'eq, sRefl_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_eq_of_ne hjt, mul_zero, sub_zero]
          exact hsupp j hjJ
        have hvneg' : IsNegVec (titsRep cs z (titsRep cs (cs.simple t * w) (Pi.single i 1))) := by
          rwa [← hq'eq, hzv]
        obtain ⟨l', k, hl'J, hkJ, hrep'⟩ :=
          ih (cs.length z) (by omega) (cs.simple t * w) i hq'_pos hq'_supp ⟨z, rfl, hvneg'⟩
        refine ⟨t :: l', k, ?_, hkJ, ?_⟩
        · intro j hj
          rcases List.mem_cons.mp hj with rfl | hj'
          · exact htJ
          · exact hl'J j hj'
        · calc q = sRefl M t (sRefl M t q) := by
                rw [← Module.End.mul_apply, sRefl_mul_self, Module.End.one_apply]
            _ = titsRep cs (cs.simple t) (titsRep cs (cs.wordProd l') (Pi.single k 1)) := by
                rw [titsRep_simple, hq'eq, hrep']
            _ = titsRep cs (cs.wordProd (t :: l')) (Pi.single k 1) := by
                rw [wordProd_cons, map_mul, Module.End.mul_apply]
      · rw [← hq'eq] at hq'_neg
        obtain ⟨c, hcpos, hqc⟩ := eq_smul_single_of_pos_of_sRefl_neg M hpos hq'_neg
        have hnorm : bilinForm M q q = 1 := bilinForm_root cs w i
        have hc2 : c * c = 1 := by
          rw [hqc] at hnorm
          unfold bilinForm at hnorm
          simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
            ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, bilin_smul,
            bilin_single, cEntry_self] at hnorm
          linarith
        have hc1 : c = 1 := by nlinarith
        refine ⟨[], t, by simp, htJ, ?_⟩
        rw [hqc, hc1, one_smul, wordProd_nil, map_one, Module.End.one_apply]
    · have hbilin_le : bilin M t q ≤ 0 := by
        unfold bilin
        refine Finset.sum_nonpos fun j _ => ?_
        by_cases hjt : j = t
        · subst hjt
          rw [hsupp j htJ, mul_zero]
        · exact mul_nonpos_of_nonpos_of_nonneg (cEntry_nonpos_of_ne M (Ne.symm hjt)) (hpos.1 j)
      have hc : 0 ≤ -2 * bilin M t q := by linarith
      have hzq_neg : IsNegVec (titsRep cs z q) := by
        have hdecomp : -(titsRep cs z q) =
            (1 : ℝ) • (-(titsRep cs v q)) +
            (-2 * bilin M t q) • titsRep cs z (Pi.single t 1) := by
          have hs : sRefl M t q = q + (-2 * bilin M t q) • Pi.single t 1 := by
            rw [sRefl_apply]
            ext r
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
          have h1 : titsRep cs v q =
              titsRep cs z q + (-2 * bilin M t q) • titsRep cs z (Pi.single t 1) := by
            rw [← hzv, hs, map_add, map_smul]
          ext r
          have h1r := congrFun h1 r
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1r
          simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linarith
        unfold IsNegVec
        rw [hdecomp]
        exact isPosVec_add_smul hvneg (titsRep_pos_of_not_isRightDescent cs z t hzt)
          zero_le_one hc (Or.inl zero_lt_one)
      exact ih (cs.length z) (by omega) w i hpos hsupp ⟨z, rfl, hzq_neg⟩

end TitsRep

section FiniteCarrier

private def restrictMatrix {I : Type*} (M : CoxeterMatrix I) (K : Finset I) : CoxeterMatrix ↥K where
  M := Matrix.of fun a b => M a.1 b.1
  isSymm := by
    ext a b
    exact M.symmetric b.1 a.1
  diagonal := fun a => M.diagonal a.1
  off_diagonal := fun a b hab => M.off_diagonal a.1 b.1 (Subtype.coe_ne_coe.mpr hab)

private lemma restrictMatrix_apply {I : Type*} (M : CoxeterMatrix I) (K : Finset I) (a b : ↥K) :
    restrictMatrix M K a b = M a.1 b.1 := rfl

private lemma cartan_eq_two_mul_cEntry {I : Type*} [DecidableEq I]
    (M : CoxeterMatrix I) (i j : I) :
    cartan M i j = 2 * cEntry M i j := by
  unfold cartan cEntry
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, M.diagonal i]
    simp [Real.cos_pi]
  · rw [if_neg hij]
    by_cases h0 : M i j = 0
    · rw [if_pos h0, if_pos h0]; ring
    · rw [if_neg h0, if_neg h0]; ring

private lemma cEntry_restrictMatrix {I : Type*} [DecidableEq I]
    (M : CoxeterMatrix I) (K : Finset I) (a b : ↥K) :
    cEntry (restrictMatrix M K) a b = cEntry M a.1 b.1 := by
  by_cases hab : a = b
  · subst hab; simp [cEntry]
  · have hval : a.1 ≠ b.1 := Subtype.coe_ne_coe.mpr hab
    by_cases h0 : M a.1 b.1 = 0 <;>
      simp [cEntry, hab, hval, restrictMatrix_apply, h0]

private def emb {I : Type*} (K : Finset I) (v : ↥K → ℝ) : RootSpace I := by
  classical
  exact Finsupp.mapDomain Subtype.val (Finsupp.equivFunOnFinite.symm v)

private lemma emb_apply_mem {I : Type*} (K : Finset I) (v : ↥K → ℝ) {a : I} (ha : a ∈ K) :
    emb K v a = v ⟨a, ha⟩ := by
  classical
  unfold emb
  change (Finsupp.mapDomain Subtype.val (Finsupp.equivFunOnFinite.symm v))
    (Subtype.val (⟨a, ha⟩ : ↥K)) = v ⟨a, ha⟩
  rw [Finsupp.mapDomain_apply Subtype.val_injective]
  rfl

private lemma emb_apply_notMem {I : Type*} (K : Finset I) (v : ↥K → ℝ) {a : I} (ha : a ∉ K) :
    emb K v a = 0 := by
  classical
  unfold emb
  rw [Finsupp.mapDomain_of_notMem_range]
  rintro ⟨b, rfl⟩
  exact ha b.2

private lemma emb_single {I : Type*} [DecidableEq I] (K : Finset I) (s : ↥K) :
    emb K (Pi.single s (1 : ℝ)) = simpleRoot s.1 := by
  classical
  ext a
  unfold simpleRoot
  by_cases ha : a ∈ K
  · rw [emb_apply_mem K _ ha, Pi.single_apply, Finsupp.single_apply]
    by_cases h : (⟨a, ha⟩ : ↥K) = s
    · have h1 : s.1 = a := by simpa using (congrArg Subtype.val h).symm
      rw [if_pos h, if_pos h1]
    · have h1 : s.1 ≠ a := fun h' => h (Subtype.ext h'.symm)
      rw [if_neg h, if_neg h1]
  · rw [emb_apply_notMem K _ ha, Finsupp.single_apply]
    have h1 : s.1 ≠ a := fun h' => ha (h' ▸ s.2)
    rw [if_neg h1]

private lemma emb_sum {I : Type*} (K : Finset I) (v : ↥K → ℝ) (f : I → ℝ → ℝ)
    (hf : ∀ i, f i 0 = 0) :
    (emb K v).sum f = ∑ s : ↥K, f s.1 (v s) := by
  have hsub : (emb K v).support ⊆ K := by
    intro a ha
    by_contra haK
    exact Finsupp.mem_support_iff.mp ha (emb_apply_notMem K v haK)
  rw [Finsupp.sum_of_support_subset (emb K v) hsub f (fun i _ => hf i)]
  rw [← Finset.sum_coe_sort K (fun a => f a (emb K v a))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [emb_apply_mem K v s.2]

private lemma emb_sRefl {I : Type*} [DecidableEq I]
    (M : CoxeterMatrix I) (K : Finset I) (s : ↥K) (v : ↥K → ℝ) :
    emb K (sRefl (restrictMatrix M K) s v) = reflect M (emb K v) s.1 := by
  classical
  have hcoeff : ((emb K v).sum fun j z => z * cartan M j s.1) =
      2 * bilin (restrictMatrix M K) s v := by
    rw [emb_sum K v (fun j z => z * cartan M j s.1) (fun j => zero_mul _)]
    unfold bilin
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cartan_eq_two_mul_cEntry, ← cEntry_restrictMatrix M K j s, cEntry_symm]
    ring
  ext a
  unfold reflect simpleRoot
  rw [hcoeff]
  simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
  by_cases ha : a ∈ K
  · rw [emb_apply_mem K _ ha, emb_apply_mem K _ ha, sRefl_apply]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases h : (⟨a, ha⟩ : ↥K) = s
    · have h1 : s.1 = a := by simpa using (congrArg Subtype.val h).symm
      rw [if_pos h, if_pos h1]
    · have h1 : s.1 ≠ a := fun h' => h (Subtype.ext h'.symm)
      rw [if_neg h, if_neg h1]
  · rw [emb_apply_notMem K _ ha, emb_apply_notMem K _ ha]
    have h1 : s.1 ≠ a := fun h' => ha (h' ▸ s.2)
    rw [if_neg h1]; ring

private lemma foldl_reflect_emb {I : Type*} [DecidableEq I]
    (M : CoxeterMatrix I) (K : Finset I) (L : List ↥K) (v : ↥K → ℝ) :
    (L.map Subtype.val).foldl (reflect M) (emb K v) =
      emb K (titsRep (restrictMatrix M K).toCoxeterSystem
        ((restrictMatrix M K).toCoxeterSystem.wordProd L.reverse) v) := by
  let cs := (restrictMatrix M K).toCoxeterSystem
  induction L generalizing v with
  | nil =>
    simp
  | cons s L ih =>
    simp only [List.map_cons, List.foldl_cons, List.reverse_cons]
    rw [← emb_sRefl M K s v, ih (sRefl (restrictMatrix M K) s v)]
    congr 1
    change titsRep cs (cs.wordProd L.reverse) (sRefl (restrictMatrix M K) s v) =
      titsRep cs (cs.wordProd (L.reverse ++ [s])) v
    rw [wordProd_append, wordProd_singleton, map_mul, Module.End.mul_apply, titsRep_simple]

private lemma lift_list_mem {I : Type*} (K : Finset I) (w : List I) (hw : ∀ j ∈ w, j ∈ K) :
    ∃ L : List ↥K, L.map Subtype.val = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons a w ih =>
    obtain ⟨L, hL⟩ := ih fun j hj => hw j (List.mem_cons_of_mem a hj)
    exact ⟨⟨a, hw a (List.mem_cons_self ..)⟩ :: L, by simp [hL]⟩

end FiniteCarrier

theorem parabolic_support_h2 : OMA.R_arxiv_2502_05875_R1_H2_R2.H2 := by
  intro I M J x hx hsupp
  classical
  rcases hx with ⟨hx_nn, i0, w0, hw0⟩
  let K : Finset I := J ∪ {i0} ∪ w0.toFinset
  have hi0K : i0 ∈ K := by simp [K]
  have hw0K : ∀ j ∈ w0, j ∈ K := by
    intro j hj
    simp [K, hj]
  let s0 : ↥K := ⟨i0, hi0K⟩
  obtain ⟨L0, hL0⟩ := lift_list_mem K w0 hw0K
  let MK := restrictMatrix M K
  let cs := MK.toCoxeterSystem
  let q : ↥K → ℝ := titsRep cs (cs.wordProd L0.reverse) (Pi.single s0 1)
  have hemb_q : emb K q = x := by
    calc emb K q
      _ = (L0.map Subtype.val).foldl (reflect M) (emb K (Pi.single s0 1)) := by
            rw [foldl_reflect_emb M K L0 (Pi.single s0 1)]
      _ = w0.foldl (reflect M) (simpleRoot i0) := by
            rw [hL0, emb_single K s0]
      _ = x := hw0
  have hq_val : ∀ s : ↥K, q s = x s.1 := by
    intro s
    rw [← emb_apply_mem K q s.2, hemb_q]
  have hq_ne : q ≠ 0 := by
    intro h0
    have h1 : bilinForm MK q q = 1 := bilinForm_root cs (cs.wordProd L0.reverse) s0
    rw [h0, bilinForm_zero_left] at h1
    norm_num at h1
  have hq_pos : IsPosVec q := ⟨fun s => by rw [hq_val s]; exact hx_nn s.1, hq_ne⟩
  let J' : Finset ↥K := Finset.univ.filter fun s : ↥K => s.1 ∈ J
  have hq_supp : ∀ s ∉ J', q s = 0 := by
    intro s hs
    have hsJ : s.1 ∉ J := by simpa [J'] using hs
    rw [hq_val s]
    exact hsupp s.1 hsJ
  obtain ⟨l, k, hlJ', hkJ', hq_eq⟩ := exists_parabolic_word_of_support cs J' hq_pos hq_supp
  refine ⟨k.1, l.reverse.map Subtype.val, (Finset.mem_filter.mp hkJ').2, ?_, ?_⟩
  · intro j hj
    rcases List.mem_map.mp hj with ⟨s, hs, rfl⟩
    exact (Finset.mem_filter.mp (hlJ' s (List.mem_reverse.mp hs))).2
  · rw [← emb_single K k, foldl_reflect_emb M K l.reverse (Pi.single k 1),
      List.reverse_reverse, ← hq_eq, hemb_q]

end ParabolicSupportH2Proof221

theorem OMA.solution : OMA.R_arxiv_2502_05875_R1_H2_R2.H2 :=
  ParabolicSupportH2Proof221.parabolic_support_h2
