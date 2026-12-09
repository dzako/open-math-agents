import OMAStatements.S_mo_265618
import Mathlib

/-!
# Proof for MathOverflow 265618

Proves `OMA.S_mo_265618.main` in any real Banach space `X`:
1. If `A` is a singleton `{a₀}`, then `supportingGap A φ 0` holds for every unit functional `φ`.
2. If `A` has at least two distinct points `a₀ ≠ a₁` and lies on the affine line `a₀ + ℝ • (a₁ - a₀)`:
   - If `span ℝ {a₁ - a₀} ≠ ⊤`, Hahn-Banach separation gives a unit functional `ψ` vanishing on
     `a₁ - a₀`, hence constant on `A`, yielding `minimumWidth A = 0` and contradicting
     `minimumWidth {a₀} < minimumWidth A`.
   - If `span ℝ {a₁ - a₀} = ⊤`, `X` is 1-dimensional, `A` corresponds to a compact interval
     `[α, β] ⊆ ℝ`, and every unit functional attains gap `(β - α) * ‖a₁ - a₀‖`.
3. If `A` contains three non-collinear points `a₀, a₁, a₂`, projecting via two dual functionals
   to `ℝ × ℝ` gives a compact convex set `K = closure (π '' A)`. Exposing three distinct points
   `p₁, p₂, p₃ ∈ K` by maximizing squared Euclidean distance to suitable centers produces three
   disjoint open halfspace slices of `A`, whose complements `B₁, B₂, B₃ ⊂ A` are admissible and
   contradict `Metric.diam B_i < Metric.diam A` by pigeonhole on near-diametral pairs `(x, y)`.
-/

namespace OMA.P_mo_265618

open Set OMA.S_mo_265618

private lemma sq_add_sub_cancel_left_comm_norm {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (x₀ : X) :
    admissible ({x₀} : Set X) := by
  refine ⟨⟨x₀, rfl⟩, Bornology.isBounded_singleton, isClosed_singleton, convex_singleton x₀⟩

private lemma isClosed_line_range {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {v : X} (hv : v ≠ 0) :
    IsClosed (Set.range fun t : ℝ => t • v) := by
  rw [← isSeqClosed_iff_isClosed]
  intro f z hf hfz
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  choose t ht using hf
  have hfc : CauchySeq f := hfz.cauchySeq
  have htc : CauchySeq t := by
    rw [Metric.cauchySeq_iff] at hfc ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hfc (ε * ‖v‖) (mul_pos hε hnorm)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hdist := hN m hm n hn
    rw [← ht m, ← ht n, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs] at hdist
    rw [Real.dist_eq]
    exact ((lt_div_iff₀ hnorm).mpr hdist).trans_eq (mul_div_cancel_right₀ ε hnorm.ne')
  obtain ⟨t₀, ht₀⟩ := cauchySeq_tendsto_of_complete htc
  have hlim : Filter.Tendsto f Filter.atTop (nhds (t₀ • v)) := by
    have ht' : f = fun n => t n • v := funext fun n => (ht n).symm
    rw [ht']
    exact ht₀.smul_const v
  exact ⟨t₀, (tendsto_nhds_unique hfz hlim).symm⟩

private lemma exists_unit_dual_zero_of_notMem_line {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {v w : X} (hv : v ≠ 0)
    (hw : ∀ t : ℝ, w ≠ t • v) :
    ∃ ψ : X →L[ℝ] ℝ, ‖ψ‖ = 1 ∧ ψ v = 0 := by
  let S : Set X := Set.range fun t : ℝ => t • v
  have hS_conv : Convex ℝ S := by
    rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩ a b _ _ _
    exact ⟨a * t₁ + b * t₂, by simp only [add_smul, mul_smul]⟩
  have hS_closed : IsClosed S := isClosed_line_range hv
  have hw_not : w ∉ S := by
    rintro ⟨t, rfl⟩
    exact hw t rfl
  obtain ⟨f, u, hfu, hwu⟩ := geometric_hahn_banach_closed_point hS_conv hS_closed hw_not
  have hfv : f v = 0 := by
    by_contra hfv0
    have hf_lt := hfu (((u + 1) / f v) • v) ⟨(u + 1) / f v, rfl⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfv0] at hf_lt
    linarith
  have h0u : 0 < u := by
    have := hfu 0 ⟨0, by simp⟩
    simpa using this
  have hfw_pos : 0 < f w := h0u.trans hwu
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0] at hfw_pos
    simp at hfw_pos
  have hfnorm : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
  refine ⟨‖f‖⁻¹ • f, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hfnorm), inv_mul_cancel₀ hfnorm.ne']
  · simp [hfv]

private noncomputable def sqEuclid (p q : ℝ × ℝ) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

private noncomputable def ell (c p q : ℝ × ℝ) : ℝ :=
  (q.1 - c.1) * (p.1 - c.1) + (q.2 - c.2) * (p.2 - c.2)

private lemma sqEuclid_expand (c p q : ℝ × ℝ) :
    sqEuclid q p = sqEuclid q c + sqEuclid p c - 2 * ell c p q := by
  dsimp [sqEuclid, ell]
  ring

private lemma sqEuclid_nonneg (p q : ℝ × ℝ) : 0 ≤ sqEuclid p q := by
  dsimp [sqEuclid]
  positivity

private lemma sqEuclid_eq_zero_iff (p q : ℝ × ℝ) : sqEuclid p q = 0 ↔ p = q := by
  dsimp [sqEuclid]
  constructor
  · intro h
    have h1 : (p.1 - q.1) ^ 2 = 0 := by nlinarith [sq_nonneg (p.2 - q.2)]
    have h2 : (p.2 - q.2) ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1)]
    ext <;> linarith [sq_eq_zero_iff.mp h1, sq_eq_zero_iff.mp h2]
  · rintro rfl
    ring

private lemma sqEuclid_pos_of_ne {p q : ℝ × ℝ} (hpq : p ≠ q) : 0 < sqEuclid p q :=
  lt_of_le_of_ne (sqEuclid_nonneg p q) (fun h => hpq ((sqEuclid_eq_zero_iff p q).mp h.symm))

private lemma sqEuclid_triangle_sq (p q r : ℝ × ℝ) :
    sqEuclid p r ≤ 2 * (sqEuclid p q + sqEuclid q r) := by
  dsimp [sqEuclid]
  nlinarith [sq_nonneg ((p.1 - q.1) - (q.1 - r.1)), sq_nonneg ((p.2 - q.2) - (q.2 - r.2))]

private lemma continuous_sqEuclid_right (c : ℝ × ℝ) : Continuous (fun p : ℝ × ℝ => sqEuclid p c) := by
  dsimp [sqEuclid]
  fun_prop

private lemma three_collinear_contradiction {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Set X} (hA : admissible A)
    (hdiam : ∀ B : Set X, admissible B → B ⊂ A → Metric.diam B < Metric.diam A)
    {a₀ a₁ a₂ : X} (ha₀ : a₀ ∈ A) (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A)
    (hne : a₀ ≠ a₁) (hnoncol : ∀ t : ℝ, a₂ - a₀ ≠ t • (a₁ - a₀)) :
    False := by
  let v₁ : X := a₁ - a₀
  have hv₁ : v₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  obtain ⟨f₁, _, hf₁_val⟩ := exists_dual_vector ℝ v₁ (norm_ne_zero_iff.mpr hv₁)
  have hf₁_pos : f₁ v₁ ≠ 0 := by
    rw [hf₁_val]
    exact norm_ne_zero_iff.mpr hv₁
  let v₂ : X := a₂ - a₀
  let u : X := v₂ - (f₁ v₂ / f₁ v₁) • v₁
  have hu : u ≠ 0 := by
    intro h0
    apply hnoncol (f₁ v₂ / f₁ v₁)
    exact sub_eq_zero.mp h0
  obtain ⟨f₂, _, hf₂_val⟩ := exists_dual_vector ℝ u (norm_ne_zero_iff.mpr hu)
  have hf₂_pos : f₂ u ≠ 0 := by
    rw [hf₂_val]
    exact norm_ne_zero_iff.mpr hu
  let π : X →L[ℝ] (ℝ × ℝ) := f₁.prod f₂
  let K : Set (ℝ × ℝ) := closure (π '' A)
  have hK_compact : IsCompact K := by
    have hbd : Bornology.IsBounded (π '' A) := π.lipschitz.isBounded_image hA.2.1
    obtain ⟨C, hC⟩ := hbd.subset_closedBall (0 : ℝ × ℝ)
    exact (isCompact_closedBall (0 : ℝ × ℝ) C).of_isClosed_subset isClosed_closure
      (closure_minimal hC Metric.isClosed_closedBall)
  have hK_conv : Convex ℝ K := (hA.2.2.2.linear_image π.toLinearMap).closure
  have ha₀K : π a₀ ∈ K := subset_closure ⟨a₀, ha₀, rfl⟩
  have ha₁K : π a₁ ∈ K := subset_closure ⟨a₁, ha₁, rfl⟩
  have ha₂K : π a₂ ∈ K := subset_closure ⟨a₂, ha₂, rfl⟩
  have hK_ne : K.Nonempty := ⟨π a₀, ha₀K⟩
  let c₁ : ℝ × ℝ := π a₀
  obtain ⟨p₁, hp₁K, hp₁max⟩ :=
    hK_compact.exists_isMaxOn hK_ne (continuous_sqEuclid_right c₁).continuousOn
  have hp₁c₁ : p₁ ≠ c₁ := by
    intro heq
    have hge : sqEuclid (π a₁) c₁ ≤ sqEuclid p₁ c₁ := hp₁max ha₁K
    rw [heq] at hge
    have hdiff : π a₁ ≠ π a₀ := by
      intro hpi
      have h1 : f₁ (a₁ - a₀) = 0 := by
        have := congrArg Prod.fst hpi
        dsimp [π] at this
        rw [map_sub, sub_eq_zero]
        exact this
      exact hf₁_pos h1
    have hpos := sqEuclid_pos_of_ne hdiff
    dsimp [sqEuclid, c₁] at hge hpos
    linarith
  let c₂ : ℝ × ℝ := p₁
  obtain ⟨p₂, hp₂K, hp₂max⟩ :=
    hK_compact.exists_isMaxOn hK_ne (continuous_sqEuclid_right c₂).continuousOn
  have hp₂p₁ : p₂ ≠ p₁ := by
    intro heq
    have hge : sqEuclid c₁ c₂ ≤ sqEuclid p₂ c₂ := hp₂max ha₀K
    rw [heq] at hge
    have hpos := sqEuclid_pos_of_ne hp₁c₁.symm
    have hz : sqEuclid p₁ p₁ = 0 := (sqEuclid_eq_zero_iff p₁ p₁).mpr rfl
    linarith
  let m : ℝ × ℝ := ((p₁.1 + p₂.1) / 2, (p₁.2 + p₂.2) / 2)
  have hmK : m ∈ K := by
    have hmid := hK_conv hp₁K hp₂K (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    convert hmid using 1
    ext <;> dsimp [m] <;> ring
  let n₀ : ℝ × ℝ := (-(p₂.2 - p₁.2), p₂.1 - p₁.1)
  have hlin_indep :
      ¬ (n₀.1 * (π a₀ - m).1 + n₀.2 * (π a₀ - m).2 = 0 ∧
         n₀.1 * (π a₁ - m).1 + n₀.2 * (π a₁ - m).2 = 0 ∧
         n₀.1 * (π a₂ - m).1 + n₀.2 * (π a₂ - m).2 = 0) := by
    rintro ⟨h0, h1, h2⟩
    have e1 : n₀.1 * (π a₁ - π a₀).1 + n₀.2 * (π a₁ - π a₀).2 = 0 := by
      dsimp at h0 h1 ⊢; linarith
    have e2 : n₀.1 * (π a₂ - π a₀).1 + n₀.2 * (π a₂ - π a₀).2 = 0 := by
      dsimp at h0 h2 ⊢; linarith
    have hdet : (π a₁ - π a₀).1 * (π a₂ - π a₀).2 - (π a₁ - π a₀).2 * (π a₂ - π a₀).1 = 0 := by
      have hfu_zero : f₂ u = 0 := by
        have hv1_pi : (π a₁ - π a₀) = (f₁ v₁, f₂ v₁) := by
          ext <;> simp [π, v₁, map_sub]
        have hv2_pi : (π a₂ - π a₀) = (f₁ v₂, f₂ v₂) := by
          ext <;> simp [π, v₂, map_sub]
        have hn0_ne : n₀ ≠ (0, 0) := by
          intro hn0
          apply hp₂p₁
          have hx : -(p₂.2 - p₁.2) = 0 := congrArg Prod.fst hn0
          have hy : p₂.1 - p₁.1 = 0 := congrArg Prod.snd hn0
          ext <;> linarith
        have hnz : n₀.1 ≠ 0 ∨ n₀.2 ≠ 0 := by
          by_contra hboth
          push Not at hboth
          exact hn0_ne (Prod.ext hboth.1 hboth.2)
        have hdet0 : (π a₁ - π a₀).1 * (π a₂ - π a₀).2 - (π a₁ - π a₀).2 * (π a₂ - π a₀).1 = 0 := by
          rcases hnz with hn1 | hn2
          · have : n₀.1 * ((π a₁ - π a₀).1 * (π a₂ - π a₀).2 - (π a₁ - π a₀).2 * (π a₂ - π a₀).1) = 0 := by
              linear_combination (π a₂ - π a₀).2 * e1 - (π a₁ - π a₀).2 * e2
            exact (mul_eq_zero.mp this).resolve_left hn1
          · have : n₀.2 * ((π a₁ - π a₀).1 * (π a₂ - π a₀).2 - (π a₁ - π a₀).2 * (π a₂ - π a₀).1) = 0 := by
              linear_combination (π a₁ - π a₀).1 * e2 - (π a₂ - π a₀).1 * e1
            exact (mul_eq_zero.mp this).resolve_left hn2
        rw [hv1_pi, hv2_pi] at hdet0
        dsimp at hdet0
        have hu_map : f₂ u = f₂ v₂ - (f₁ v₂ / f₁ v₁) * f₂ v₁ := by
          dsimp [u]; simp [map_sub, map_smul, smul_eq_mul]
        rw [hu_map]
        have hmul : f₁ v₁ * (f₂ v₂ - f₁ v₂ / f₁ v₁ * f₂ v₁) = f₁ v₁ * f₂ v₂ - f₂ v₁ * f₁ v₂ := by
          field_simp [hf₁_pos]
        rw [hdet0] at hmul
        exact (mul_eq_zero.mp hmul).resolve_left hf₁_pos
      exact absurd hfu_zero hf₂_pos
    exact absurd hdet (by
      have hv1_pi : (π a₁ - π a₀) = (f₁ v₁, f₂ v₁) := by
        ext <;> simp [π, v₁, map_sub]
      have hv2_pi : (π a₂ - π a₀) = (f₁ v₂, f₂ v₂) := by
        ext <;> simp [π, v₂, map_sub]
      rw [hv1_pi, hv2_pi]
      dsimp
      have hu_map : f₂ u = f₂ v₂ - (f₁ v₂ / f₁ v₁) * f₂ v₁ := by
        dsimp [u]; simp [map_sub, map_smul, smul_eq_mul]
      intro hz
      apply hf₂_pos
      rw [hu_map]
      have hmul : f₁ v₁ * (f₂ v₂ - f₁ v₂ / f₁ v₁ * f₂ v₁) = f₁ v₁ * f₂ v₂ - f₂ v₁ * f₁ v₂ := by
        field_simp [hf₁_pos]
      rw [hz] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left hf₁_pos)
  have hq_exists : ∃ q ∈ K, n₀.1 * (q.1 - m.1) + n₀.2 * (q.2 - m.2) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hlin_indep ⟨hnone (π a₀) ha₀K, hnone (π a₁) ha₁K, hnone (π a₂) ha₂K⟩
  obtain ⟨q, hqK, hqn⟩ := hq_exists
  let s₀ : ℝ := n₀.1 * (q.1 - m.1) + n₀.2 * (q.2 - m.2)
  let n : ℝ × ℝ := if 0 < s₀ then n₀ else (-n₀.1, -n₀.2)
  let s : ℝ := n.1 * (q.1 - m.1) + n.2 * (q.2 - m.2)
  have hs_pos : 0 < s := by
    dsimp [s, n]
    split_ifs with h
    · exact h
    · have : s₀ < 0 := lt_of_le_of_ne (not_lt.mp h) hqn
      dsimp [s₀] at this
      linarith
  have hnp1 : n.1 * (p₁.1 - m.1) + n.2 * (p₁.2 - m.2) = 0 := by
    dsimp [n, n₀, m]
    split_ifs <;> ring
  have hnp2 : n.1 * (p₂.1 - m.1) + n.2 * (p₂.2 - m.2) = 0 := by
    dsimp [n, n₀, m]
    split_ifs <;> ring
  let T : ℝ := (sqEuclid p₁ m + 1) / (2 * s)
  let c₃ : ℝ × ℝ := (m.1 - T * n.1, m.2 - T * n.2)
  obtain ⟨p₃, hp₃K, hp₃max⟩ :=
    hK_compact.exists_isMaxOn hK_ne (continuous_sqEuclid_right c₃).continuousOn
  have hdist_p1 : sqEuclid p₁ c₃ = sqEuclid p₁ m + T ^ 2 * (n.1 ^ 2 + n.2 ^ 2) := by
    dsimp [sqEuclid, c₃]
    have hp1m : (p₁.1 - m.1) * n.1 + (p₁.2 - m.2) * n.2 = 0 := by linarith [hnp1]
    linear_combination 2 * T * hp1m
  have hdist_p2 : sqEuclid p₂ c₃ = sqEuclid p₂ m + T ^ 2 * (n.1 ^ 2 + n.2 ^ 2) := by
    dsimp [sqEuclid, c₃]
    have hp2m : (p₂.1 - m.1) * n.1 + (p₂.2 - m.2) * n.2 = 0 := by linarith [hnp2]
    linear_combination 2 * T * hp2m
  have hpm_eq : sqEuclid p₁ m = sqEuclid p₂ m := by
    dsimp [sqEuclid, m]; ring
  have hdist_q : sqEuclid q c₃ = sqEuclid q m + 2 * T * s + T ^ 2 * (n.1 ^ 2 + n.2 ^ 2) := by
    dsimp [sqEuclid, c₃, s]; ring
  have hTs : 2 * T * s = sqEuclid p₁ m + 1 := by
    dsimp [T]
    field_simp [hs_pos.ne']
  have hq_gt1 : sqEuclid p₁ c₃ < sqEuclid q c₃ := by
    rw [hdist_p1, hdist_q, hTs]
    linarith [sqEuclid_nonneg q m]
  have hp3_gt1 : sqEuclid p₁ c₃ < sqEuclid p₃ c₃ := lt_of_lt_of_le hq_gt1 (hp₃max hqK)
  have hp3_gt2 : sqEuclid p₂ c₃ < sqEuclid p₃ c₃ := by
    rw [hdist_p2, ← hpm_eq, ← hdist_p1]
    exact hp3_gt1
  have hp₃p₁ : p₃ ≠ p₁ := by
    intro h; rw [h] at hp3_gt1; exact lt_irrefl _ hp3_gt1
  have hp₃p₂ : p₃ ≠ p₂ := by
    intro h; rw [h] at hp3_gt2; exact lt_irrefl _ hp3_gt2
  let Dmin : ℝ := min (sqEuclid p₁ p₂) (min (sqEuclid p₂ p₃) (sqEuclid p₁ p₃))
  have hDmin : 0 < Dmin :=
    lt_min (sqEuclid_pos_of_ne hp₂p₁.symm)
      (lt_min (sqEuclid_pos_of_ne hp₃p₂.symm) (sqEuclid_pos_of_ne hp₃p₁.symm))
  let δ : ℝ := Dmin / 10
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let mkHalf : (ℝ × ℝ) → (ℝ × ℝ) → (X →L[ℝ] ℝ) × ℝ := fun c p =>
    ((p.1 - c.1) • f₁ + (p.2 - c.2) • f₂,
      sqEuclid p c - δ + c.1 * (p.1 - c.1) + c.2 * (p.2 - c.2))
  have hslice : ∀ c p, p ∈ K → (∀ q ∈ K, sqEuclid q c ≤ sqEuclid p c) →
      ∃ a ∈ A, (mkHalf c p).2 < (mkHalf c p).1 a := by
    intro c p hpK _
    let U : Set (ℝ × ℝ) := {q | sqEuclid p c - δ < ell c p q}
    have hU_open : IsOpen U := by
      refine isOpen_lt continuous_const ?_
      exact ((continuous_fst.sub continuous_const).mul continuous_const).add
        ((continuous_snd.sub continuous_const).mul continuous_const)
    have hpU : p ∈ U := by
      change sqEuclid p c - δ < ell c p p
      have hpp : ell c p p = sqEuclid p c := by dsimp [ell, sqEuclid]; ring
      rw [hpp]
      linarith
    obtain ⟨y, hyU, a, haA, rfl⟩ := (mem_closure_iff.mp hpK) U hU_open hpU
    refine ⟨a, haA, ?_⟩
    change sqEuclid p c - δ < ell c p (π a) at hyU
    dsimp [mkHalf, ell, π] at hyU ⊢
    change sqEuclid p c - δ + c.1 * (p.1 - c.1) + c.2 * (p.2 - c.2) <
      (p.1 - c.1) * f₁ a + (p.2 - c.2) * f₂ a
    linarith
  obtain ⟨a_s1, ha_s1, hs1⟩ := hslice c₁ p₁ hp₁K hp₁max
  obtain ⟨a_s2, ha_s2, hs2⟩ := hslice c₂ p₂ hp₂K hp₂max
  obtain ⟨a_s3, ha_s3, hs3⟩ := hslice c₃ p₃ hp₃K hp₃max
  have hdisj : ∀ (c p c' p' : ℝ × ℝ),
      p ∈ K → p' ∈ K →
      (∀ q ∈ K, sqEuclid q c ≤ sqEuclid p c) →
      (∀ q ∈ K, sqEuclid q c' ≤ sqEuclid p' c') →
      Dmin ≤ sqEuclid p p' →
      ∀ x ∈ A, ¬ ((mkHalf c p).2 < (mkHalf c p).1 x ∧ (mkHalf c' p').2 < (mkHalf c' p').1 x) := by
    intro c p c' p' _ _ hmax hmax' hD x hxA ⟨hx1, hx2⟩
    have hxK : π x ∈ K := subset_closure ⟨x, hxA, rfl⟩
    have hell1 : sqEuclid p c - δ < ell c p (π x) := by
      dsimp [mkHalf, ell, π] at hx1 ⊢
      change sqEuclid p c - δ + c.1 * (p.1 - c.1) + c.2 * (p.2 - c.2) <
        (p.1 - c.1) * f₁ x + (p.2 - c.2) * f₂ x at hx1
      linarith
    have hell2 : sqEuclid p' c' - δ < ell c' p' (π x) := by
      dsimp [mkHalf, ell, π] at hx2 ⊢
      change sqEuclid p' c' - δ + c'.1 * (p'.1 - c'.1) + c'.2 * (p'.2 - c'.2) <
        (p'.1 - c'.1) * f₁ x + (p'.2 - c'.2) * f₂ x at hx2
      linarith
    have hd1 : sqEuclid (π x) p < 2 * δ := by
      rw [sqEuclid_expand c p (π x)]
      linarith [hmax (π x) hxK]
    have hd2 : sqEuclid (π x) p' < 2 * δ := by
      rw [sqEuclid_expand c' p' (π x)]
      linarith [hmax' (π x) hxK]
    have htri := sqEuclid_triangle_sq p (π x) p'
    have hsym : sqEuclid p (π x) = sqEuclid (π x) p := by dsimp [sqEuclid]; ring
    rw [hsym] at htri
    dsimp [δ] at hd1 hd2
    linarith
  have hdisj12 := hdisj c₁ p₁ c₂ p₂ hp₁K hp₂K hp₁max hp₂max
    (min_le_left _ _)
  have hdisj23 := hdisj c₂ p₂ c₃ p₃ hp₂K hp₃K hp₂max hp₃max
    (le_trans (min_le_right _ _) (min_le_left _ _))
  have hdisj13 := hdisj c₁ p₁ c₃ p₃ hp₁K hp₃K hp₁max hp₃max
    (le_trans (min_le_right _ _) (min_le_right _ _))
  let B₁ : Set X := {x ∈ A | (mkHalf c₁ p₁).1 x ≤ (mkHalf c₁ p₁).2}
  let B₂ : Set X := {x ∈ A | (mkHalf c₂ p₂).1 x ≤ (mkHalf c₂ p₂).2}
  let B₃ : Set X := {x ∈ A | (mkHalf c₃ p₃).1 x ≤ (mkHalf c₃ p₃).2}
  have hB_adm : ∀ (φ : X →L[ℝ] ℝ) (α : ℝ),
      (∃ y ∈ A, φ y ≤ α) → admissible {x ∈ A | φ x ≤ α} := by
    intro φ α ⟨y, hyA, hyα⟩
    refine ⟨⟨y, hyA, hyα⟩, hA.2.1.subset (fun _ hx => hx.1), ?_, ?_⟩
    · exact hA.2.2.1.inter (isClosed_le φ.continuous continuous_const)
    · refine hA.2.2.2.inter fun u hu v hv a b ha hb hab => ?_
      change φ (a • u + b • v) ≤ α
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have ha' := mul_le_mul_of_nonneg_left hu ha
      have hb' := mul_le_mul_of_nonneg_left hv hb
      linarith [show a * α + b * α = α by rw [← add_mul, hab, one_mul]]
  have hB1_ne : ∃ y ∈ A, (mkHalf c₁ p₁).1 y ≤ (mkHalf c₁ p₁).2 :=
    ⟨a_s2, ha_s2, not_lt.mp fun h => hdisj12 a_s2 ha_s2 ⟨h, hs2⟩⟩
  have hB2_ne : ∃ y ∈ A, (mkHalf c₂ p₂).1 y ≤ (mkHalf c₂ p₂).2 :=
    ⟨a_s1, ha_s1, not_lt.mp fun h => hdisj12 a_s1 ha_s1 ⟨hs1, h⟩⟩
  have hB3_ne : ∃ y ∈ A, (mkHalf c₃ p₃).1 y ≤ (mkHalf c₃ p₃).2 :=
    ⟨a_s1, ha_s1, not_lt.mp fun h => hdisj13 a_s1 ha_s1 ⟨hs1, h⟩⟩
  have hB1_adm : admissible B₁ := hB_adm _ _ hB1_ne
  have hB2_adm : admissible B₂ := hB_adm _ _ hB2_ne
  have hB3_adm : admissible B₃ := hB_adm _ _ hB3_ne
  have hB1_ss : B₁ ⊂ A := ⟨fun _ h => h.1, fun h => absurd (h ha_s1).2 (not_le_of_gt hs1)⟩
  have hB2_ss : B₂ ⊂ A := ⟨fun _ h => h.1, fun h => absurd (h ha_s2).2 (not_le_of_gt hs2)⟩
  have hB3_ss : B₃ ⊂ A := ⟨fun _ h => h.1, fun h => absurd (h ha_s3).2 (not_le_of_gt hs3)⟩
  have hd1 := hdiam B₁ hB1_adm hB1_ss
  have hd2 := hdiam B₂ hB2_adm hB2_ss
  have hd3 := hdiam B₃ hB3_adm hB3_ss
  let M : ℝ := max (Metric.diam B₁) (max (Metric.diam B₂) (Metric.diam B₃))
  have hM_lt : M < Metric.diam A := max_lt hd1 (max_lt hd2 hd3)
  have hM_nn : 0 ≤ M := le_trans Metric.diam_nonneg (le_max_left _ _)
  have hex : ∃ x ∈ A, ∃ y ∈ A, M < dist x y := by
    by_contra hnone
    push Not at hnone
    have hed : Metric.ediam A ≤ ENNReal.ofReal M := by
      refine Metric.ediam_le_iff.mpr fun x hx y hy => ?_
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (hnone x hx y hy)
    have hdiam_le : Metric.diam A ≤ M := by
      change (Metric.ediam A).toReal ≤ M
      calc
        (Metric.ediam A).toReal ≤ (ENNReal.ofReal M).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
        _ = M := ENNReal.toReal_ofReal hM_nn
    exact not_lt_of_ge hdiam_le hM_lt
  obtain ⟨x, hxA, y, hyA, hxyM⟩ := hex
  have hM1 : Metric.diam B₁ ≤ M := le_max_left _ _
  have hM2 : Metric.diam B₂ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM3 : Metric.diam B₃ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  by_cases hx1 : (mkHalf c₁ p₁).2 < (mkHalf c₁ p₁).1 x <;>
    by_cases hy1 : (mkHalf c₁ p₁).2 < (mkHalf c₁ p₁).1 y
  · have hx_n2 : (mkHalf c₂ p₂).1 x ≤ (mkHalf c₂ p₂).2 :=
      not_lt.mp fun h => hdisj12 x hxA ⟨hx1, h⟩
    have hy_n2 : (mkHalf c₂ p₂).1 y ≤ (mkHalf c₂ p₂).2 :=
      not_lt.mp fun h => hdisj12 y hyA ⟨hy1, h⟩
    have hxyB2 : dist x y ≤ Metric.diam B₂ :=
      Metric.dist_le_diam_of_mem hB2_adm.2.1 ⟨hxA, hx_n2⟩ ⟨hyA, hy_n2⟩
    linarith
  · have hx_n2 : (mkHalf c₂ p₂).1 x ≤ (mkHalf c₂ p₂).2 :=
      not_lt.mp fun h => hdisj12 x hxA ⟨hx1, h⟩
    by_cases hy2 : (mkHalf c₂ p₂).2 < (mkHalf c₂ p₂).1 y
    · have hx_n3 : (mkHalf c₃ p₃).1 x ≤ (mkHalf c₃ p₃).2 :=
        not_lt.mp fun h => hdisj13 x hxA ⟨hx1, h⟩
      have hy_n3 : (mkHalf c₃ p₃).1 y ≤ (mkHalf c₃ p₃).2 :=
        not_lt.mp fun h => hdisj23 y hyA ⟨hy2, h⟩
      have hxyB3 : dist x y ≤ Metric.diam B₃ :=
        Metric.dist_le_diam_of_mem hB3_adm.2.1 ⟨hxA, hx_n3⟩ ⟨hyA, hy_n3⟩
      linarith
    · have hy_n2 : (mkHalf c₂ p₂).1 y ≤ (mkHalf c₂ p₂).2 := not_lt.mp hy2
      have hxyB2 : dist x y ≤ Metric.diam B₂ :=
        Metric.dist_le_diam_of_mem hB2_adm.2.1 ⟨hxA, hx_n2⟩ ⟨hyA, hy_n2⟩
      linarith
  · have hy_n2 : (mkHalf c₂ p₂).1 y ≤ (mkHalf c₂ p₂).2 :=
      not_lt.mp fun h => hdisj12 y hyA ⟨hy1, h⟩
    by_cases hx2 : (mkHalf c₂ p₂).2 < (mkHalf c₂ p₂).1 x
    · have hx_n3 : (mkHalf c₃ p₃).1 x ≤ (mkHalf c₃ p₃).2 :=
        not_lt.mp fun h => hdisj23 x hxA ⟨hx2, h⟩
      have hy_n3 : (mkHalf c₃ p₃).1 y ≤ (mkHalf c₃ p₃).2 :=
        not_lt.mp fun h => hdisj13 y hyA ⟨hy1, h⟩
      have hxyB3 : dist x y ≤ Metric.diam B₃ :=
        Metric.dist_le_diam_of_mem hB3_adm.2.1 ⟨hxA, hx_n3⟩ ⟨hyA, hy_n3⟩
      linarith
    · have hx_n2 : (mkHalf c₂ p₂).1 x ≤ (mkHalf c₂ p₂).2 := not_lt.mp hx2
      have hxyB2 : dist x y ≤ Metric.diam B₂ :=
        Metric.dist_le_diam_of_mem hB2_adm.2.1 ⟨hxA, hx_n2⟩ ⟨hyA, hy_n2⟩
      linarith
  · have hx_n1 : (mkHalf c₁ p₁).1 x ≤ (mkHalf c₁ p₁).2 := not_lt.mp hx1
    have hy_n1 : (mkHalf c₁ p₁).1 y ≤ (mkHalf c₁ p₁).2 := not_lt.mp hy1
    have hxyB1 : dist x y ≤ Metric.diam B₁ :=
      Metric.dist_le_diam_of_mem hB1_adm.2.1 ⟨hxA, hx_n1⟩ ⟨hyA, hy_n1⟩
    linarith

private theorem proof_main :
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (A : Set X), admissible A →
      (∀ B : Set X, admissible B → B ⊂ A → minimumWidth B < minimumWidth A) →
      (∀ B : Set X, admissible B → B ⊂ A → Metric.diam B < Metric.diam A) →
      ∃ d : ℝ, ∀ φ : X →L[ℝ] ℝ, ‖φ‖ = 1 → supportingGap A φ d := by
  intro X _ _ _ A hA hred hdiam
  obtain ⟨a₀, ha₀⟩ := hA.1
  by_cases hsub : ∀ x ∈ A, x = a₀
  · refine ⟨0, fun φ _ => ⟨a₀, ha₀, a₀, ha₀, fun z hz => ?_, by ring⟩⟩
    rw [hsub z hz]
    exact ⟨le_rfl, le_rfl⟩
  · push Not at hsub
    obtain ⟨a₁, ha₁, hne⟩ := hsub
    by_cases hline : ∀ z ∈ A, ∃ t : ℝ, z - a₀ = t • (a₁ - a₀)
    · let v : X := a₁ - a₀
      have hv : v ≠ 0 := sub_ne_zero.mpr hne
      by_cases hall : ∀ w : X, ∃ t : ℝ, w = t • v
      · let I : Set ℝ := {t : ℝ | a₀ + t • v ∈ A}
        have hI0 : (0 : ℝ) ∈ I := by simpa [I] using ha₀
        have hI_ne : I.Nonempty := ⟨0, hI0⟩
        have hI_closed : IsClosed I :=
          hA.2.2.1.preimage (continuous_const.add (continuous_id.smul continuous_const))
        obtain ⟨C, hC⟩ := hA.2.1.subset_closedBall (0 : X)
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have hI_bdd : ∀ t ∈ I, |t| ≤ (C + ‖a₀‖) / ‖v‖ := by
          intro t ht
          have hmem : a₀ + t • v ∈ Metric.closedBall (0 : X) C := hC ht
          rw [Metric.mem_closedBall, dist_zero_right] at hmem
          have htv : ‖t • v‖ ≤ C + ‖a₀‖ := by
            have := norm_sub_le (a₀ + t • v) a₀
            simpa [add_sub_cancel_left] using this.trans (add_le_add hmem le_rfl)
          rw [norm_smul, Real.norm_eq_abs] at htv
          exact (le_div_iff₀ hv_pos).mpr htv
        have hI_below : BddBelow I :=
          ⟨-((C + ‖a₀‖) / ‖v‖), fun t ht => (abs_le.mp (hI_bdd t ht)).1⟩
        have hI_above : BddAbove I :=
          ⟨(C + ‖a₀‖) / ‖v‖, fun t ht => (abs_le.mp (hI_bdd t ht)).2⟩
        let α : ℝ := sInf I
        let β : ℝ := sSup I
        have hα_mem : α ∈ I := hI_closed.csInf_mem hI_ne hI_below
        have hβ_mem : β ∈ I := hI_closed.csSup_mem hI_ne hI_above
        refine ⟨(β - α) * ‖v‖, fun φ hφ => ?_⟩
        have hφv_le : |φ v| ≤ ‖v‖ := by
          have := φ.le_opNorm v
          rwa [Real.norm_eq_abs, hφ, one_mul] at this
        have hφv_ge : ‖v‖ ≤ |φ v| := by
          have hop : ‖φ‖ ≤ |φ v| / ‖v‖ := by
            refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (abs_nonneg _) hv_pos.le) fun w => ?_
            obtain ⟨t, rfl⟩ := hall w
            rw [map_smul, Real.norm_eq_abs, smul_eq_mul, abs_mul, norm_smul, Real.norm_eq_abs]
            exact le_of_eq (by
              rw [mul_left_comm (|φ v| / ‖v‖) |t| ‖v‖, div_mul_cancel₀ _ hv_pos.ne', mul_comm])
          rw [hφ] at hop
          exact (one_le_div hv_pos).mp hop
        have hφv_abs : |φ v| = ‖v‖ := le_antisymm hφv_le hφv_ge
        rcases le_or_gt 0 (φ v) with hpos | hneg
        · have hφv : φ v = ‖v‖ := by rwa [abs_of_nonneg hpos] at hφv_abs
          refine ⟨a₀ + α • v, hα_mem, a₀ + β • v, hβ_mem, fun z hz => ?_, ?_⟩
          · obtain ⟨t, ht⟩ := hline z hz
            have hz_eq : z = a₀ + t • v := eq_add_of_sub_eq' ht
            have htI : t ∈ I := by
              dsimp [I]
              rwa [← hz_eq]
            have hαt : α ≤ t := csInf_le hI_below htI
            have htβ : t ≤ β := le_csSup hI_above htI
            rw [hz_eq]
            simp only [map_add, map_smul, smul_eq_mul, hφv]
            constructor <;> nlinarith [hv_pos]
          · simp only [map_add, map_smul, smul_eq_mul, hφv]
            ring
        · have hφv : φ v = -‖v‖ := by
            rw [abs_of_neg hneg] at hφv_abs
            linarith
          refine ⟨a₀ + β • v, hβ_mem, a₀ + α • v, hα_mem, fun z hz => ?_, ?_⟩
          · obtain ⟨t, ht⟩ := hline z hz
            have hz_eq : z = a₀ + t • v := eq_add_of_sub_eq' ht
            have htI : t ∈ I := by
              dsimp [I]
              rwa [← hz_eq]
            have hαt : α ≤ t := csInf_le hI_below htI
            have htβ : t ≤ β := le_csSup hI_above htI
            rw [hz_eq]
            simp only [map_add, map_smul, smul_eq_mul, hφv]
            constructor <;> nlinarith [hv_pos]
          · simp only [map_add, map_smul, smul_eq_mul, hφv]
            ring
      · push Not at hall
        obtain ⟨w, hw⟩ := hall
        obtain ⟨ψ, hψ_norm, hψv⟩ := exists_unit_dual_zero_of_notMem_line hv hw
        have hgap0 : supportingGap A ψ 0 := by
          refine ⟨a₀, ha₀, a₀, ha₀, fun z hz => ?_, by ring⟩
          obtain ⟨t, ht⟩ := hline z hz
          have hz_eq : z = a₀ + t • v := eq_add_of_sub_eq' ht
          rw [hz_eq, map_add, map_smul, hψv, smul_zero, add_zero]
          exact ⟨le_rfl, le_rfl⟩
        have hwA0 : minimumWidth A = 0 := by
          apply le_antisymm _ zero_le
          refine sInf_le ⟨ψ, 0, hψ_norm, hgap0, ?_⟩
          simp
        have hB0_adm : admissible ({a₀} : Set X) := sq_add_sub_cancel_left_comm_norm a₀
        have hB0_ss : ({a₀} : Set X) ⊂ A := by
          refine ⟨Set.singleton_subset_iff.mpr ha₀, fun h => ?_⟩
          exact hne (Set.mem_singleton_iff.mp (h ha₁))
        have hlt := hred {a₀} hB0_adm hB0_ss
        rw [hwA0] at hlt
        exact absurd hlt (not_lt_of_ge zero_le)
    · push Not at hline
      obtain ⟨a₂, ha₂, hnoncol⟩ := hline
      exact absurd (three_collinear_contradiction hA hdiam ha₀ ha₁ ha₂ hne.symm hnoncol) id

end OMA.P_mo_265618

/-- Proves `OMA.S_mo_265618.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_265618.main :=
  OMA.P_mo_265618.proof_main
