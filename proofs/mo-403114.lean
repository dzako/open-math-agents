import OMAStatements.S_mo_403114
import Mathlib

/-!
# Disproof of OMA.S_mo_403114.main

Shows that the smooth germ ring at `(0, 0) ∈ ℝ²` strictly contains the
localized tensor product of the smooth germ rings on `ℝ`: there exists a smooth
function `counterEx : ℝ × ℝ → ℝ` that cannot be represented on any neighborhood
of `(0, 0)` as `(∑ i, a i x * b i y) / (∑ j, c j x * d j y)` with `∑ j, c j 0 * d j 0 ≠ 0`.

Specifically, `counterEx` is the rapidly converging sum of disjoint smooth
bump functions supported in squares centered along the diagonal `(2⁻ᵏ, 2⁻ᵏ)`.
On any neighborhood of `(0, 0)` where the denominator `G(x, y)` is nonzero,
evaluating `counterEx(x, y) * G(x, y)` at `(2⁻(K+u), 2⁻(K+v))` for `0 ≤ u, v ≤ p`
produces an invertible `(p + 1) × (p + 1)` diagonal matrix, whose rows are
linearly independent yet must lie in the `≤ p`-dimensional subspace spanned by
`b₀, ..., b_{p-1}`.
-/

namespace OMA.Proof_mo_403114

open Filter Topology Set
open scoped ContDiff

private noncomputable def bump1 (t : ℝ) : ℝ :=
  expNegInvGlue (1 - t ^ 2)

private lemma bump1_contDiff : ContDiff ℝ ∞ bump1 :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

private lemma bump1_zero_of_one_le {t : ℝ} (ht : 1 ≤ |t|) : bump1 t = 0 := by
  have hsq : 1 ≤ t ^ 2 := by
    have h1 : (1 : ℝ) ^ 2 ≤ |t| ^ 2 := by nlinarith [abs_nonneg t]
    simpa [sq_abs] using h1
  exact expNegInvGlue.zero_of_nonpos (by linarith)

private lemma bump1_zero_pos : 0 < bump1 0 := by
  have h1 : (0 : ℝ) < 1 - (0 : ℝ) ^ 2 := by norm_num
  exact expNegInvGlue.pos_of_pos h1

private noncomputable def bump2 (z : ℝ × ℝ) : ℝ :=
  bump1 z.1 * bump1 z.2

private lemma bump2_contDiff : ContDiff ℝ ∞ bump2 :=
  (bump1_contDiff.comp contDiff_fst).mul (bump1_contDiff.comp contDiff_snd)

private lemma bump2_zero_of_one_le_norm {z : ℝ × ℝ} (hz : 1 ≤ ‖z‖) : bump2 z = 0 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, le_max_iff] at hz
  rcases hz with h1 | h2
  · simp [bump2, bump1_zero_of_one_le h1]
  · simp [bump2, bump1_zero_of_one_le h2]

private lemma bump2_zero_pos : 0 < bump2 (0, 0) :=
  mul_pos bump1_zero_pos bump1_zero_pos

private lemma bump2_iteratedFDeriv_bound (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ m bump2 z‖ ≤ M := by
  have hcont : Continuous fun z : ℝ × ℝ => ‖iteratedFDeriv ℝ m bump2 z‖ :=
    (bump2_contDiff.continuous_iteratedFDeriv (mod_cast le_top)).norm
  have hcompact : IsCompact (Metric.closedBall (0 : ℝ × ℝ) 2) := isCompact_closedBall _ _
  have hne : (Metric.closedBall (0 : ℝ × ℝ) 2).Nonempty := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
  rcases hcompact.exists_isMaxOn hne hcont.continuousOn with ⟨z₀, _, hz₀⟩
  refine ⟨max 0 ‖iteratedFDeriv ℝ m bump2 z₀‖, le_max_left _ _, fun z => ?_⟩
  by_cases hz : z ∈ Metric.closedBall (0 : ℝ × ℝ) 2
  · exact le_trans (hz₀ hz) (le_max_right _ _)
  · have hz_norm : 2 < ‖z‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hz
    have hev : ∀ m' : ℕ, ∀ w : ℝ × ℝ, 1 < ‖w‖ → iteratedFDeriv ℝ m' bump2 w = 0 := by
      intro m'
      induction m' with
      | zero =>
        intro w hw1
        ext vec
        simp [iteratedFDeriv_zero_apply, bump2_zero_of_one_le_norm hw1.le]
      | @succ m' ihm =>
        intro w hw1
        have hopen : IsOpen {u : ℝ × ℝ | 1 < ‖u‖} := isOpen_lt continuous_const continuous_norm
        have heq : iteratedFDeriv ℝ m' bump2 =ᶠ[𝓝 w] fun _ => 0 :=
          Filter.eventually_of_mem (hopen.mem_nhds hw1) fun u hu => ihm u hu
        have hfderiv0 : fderiv ℝ (iteratedFDeriv ℝ m' bump2) w = 0 :=
          ((hasFDerivAt_const (0 : ContinuousMultilinearMap ℝ (fun _ : Fin m' => ℝ × ℝ) ℝ)
            w).congr_of_eventuallyEq heq).fderiv
        ext vec
        rw [iteratedFDeriv_succ_apply_left, hfderiv0]
        simp
    rw [hev m z (lt_trans one_lt_two hz_norm), norm_zero]
    exact le_max_left _ _

private lemma iteratedFDeriv_const_mul_comp_smul_add {G : ℝ × ℝ → ℝ}
    (hG : ContDiff ℝ ∞ G) (c s : ℝ) (v : ℝ × ℝ) :
    ∀ m : ℕ, ∀ z : ℝ × ℝ,
      iteratedFDeriv ℝ m (fun z => c * G (s • z + v)) z =
        (c * s ^ m) • iteratedFDeriv ℝ m G (s • z + v) := by
  intro m
  induction m with
  | zero =>
    intro z
    ext vec
    simp [iteratedFDeriv_zero_apply, pow_zero, mul_one]
  | @succ m ih =>
    intro z
    have ih_fun : iteratedFDeriv ℝ m (fun w => c * G (s • w + v)) =
        fun w => (c * s ^ m) • iteratedFDeriv ℝ m G (s • w + v) := funext ih
    let K := iteratedFDeriv ℝ m G
    have hK_diff : DifferentiableAt ℝ K (s • z + v) :=
      (hG.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top m)) (s • z + v)
    have haff : HasFDerivAt (fun w : ℝ × ℝ => s • w + v)
        (s • ContinuousLinearMap.id ℝ (ℝ × ℝ)) z :=
      ((hasFDerivAt_id z).const_smul s).add_const v
    have hcomp : HasFDerivAt (fun w => K (s • w + v))
        ((fderiv ℝ K (s • z + v)).comp (s • ContinuousLinearMap.id ℝ (ℝ × ℝ))) z :=
      hK_diff.hasFDerivAt.comp z haff
    have hsmul : HasFDerivAt (fun w => (c * s ^ m) • K (s • w + v))
        ((c * s ^ m) • ((fderiv ℝ K (s • z + v)).comp (s • ContinuousLinearMap.id ℝ (ℝ × ℝ)))) z :=
      hcomp.const_smul (c * s ^ m)
    ext vec
    rw [iteratedFDeriv_succ_apply_left, ih_fun, hsmul.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    rw [(fderiv ℝ K (s • z + v)).map_smul, smul_apply]
    rw [← iteratedFDeriv_succ_apply_left]
    change (c * s ^ m) • (s • iteratedFDeriv ℝ (m + 1) G (s • z + v) vec) =
      (c * s ^ (m + 1)) • iteratedFDeriv ℝ (m + 1) G (s • z + v) vec
    rw [smul_smul, pow_succ', mul_assoc, mul_comm s (s ^ m)]

private noncomputable def bumpTerm (k : ℕ) (z : ℝ × ℝ) : ℝ :=
  (1 / (Nat.factorial k : ℝ)) * bump2 (((2 : ℝ) ^ (k + 2)) • z + (-4, -4))

private noncomputable def counterEx (z : ℝ × ℝ) : ℝ :=
  ∑' k : ℕ, bumpTerm k z

private lemma counterEx_contDiff : ContDiff ℝ ∞ counterEx := by
  choose M hM_nonneg hM_bound using bump2_iteratedFDeriv_bound
  let v : ℕ → ℕ → ℝ := fun m k => (M m * (4 : ℝ) ^ m) * ((2 : ℝ) ^ m) ^ k / (Nat.factorial k : ℝ)
  refine contDiff_tsum (v := v) ?_ ?_ ?_
  · intro k
    exact contDiff_const.mul
      (bump2_contDiff.comp ((contDiff_id.const_smul ((2 : ℝ) ^ (k + 2))).add contDiff_const))
  · intro m _
    have hs := (Real.summable_pow_div_factorial ((2 : ℝ) ^ m)).mul_left (M m * (4 : ℝ) ^ m)
    exact hs.congr fun k => by dsimp only [v]; ring
  · intro m k z _
    unfold bumpTerm
    rw [iteratedFDeriv_const_mul_comp_smul_add bump2_contDiff _ _ _ m z]
    rw [norm_smul, Real.norm_eq_abs]
    have hcoeff_nonneg : 0 ≤ (1 / (Nat.factorial k : ℝ)) * ((2 : ℝ) ^ (k + 2)) ^ m := by
      positivity
    rw [abs_of_nonneg hcoeff_nonneg]
    have hpow : ((2 : ℝ) ^ (k + 2)) ^ m = (4 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ k := by
      calc ((2 : ℝ) ^ (k + 2)) ^ m
          = (2 : ℝ) ^ ((k + 2) * m) := by rw [← pow_mul]
        _ = (2 : ℝ) ^ (2 * m + m * k) := by ring_nf
        _ = (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (m * k) := by rw [pow_add]
        _ = ((2 : ℝ) ^ 2) ^ m * ((2 : ℝ) ^ m) ^ k := by rw [pow_mul, pow_mul]
        _ = (4 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ k := by norm_num
    calc (1 / (Nat.factorial k : ℝ)) * ((2 : ℝ) ^ (k + 2)) ^ m *
          ‖iteratedFDeriv ℝ m bump2 (((2 : ℝ) ^ (k + 2)) • z + (-4, -4))‖
        ≤ (1 / (Nat.factorial k : ℝ)) * ((4 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ k) * M m := by
          rw [hpow]
          exact mul_le_mul_of_nonneg_left (hM_bound m _) (by positivity)
      _ = v m k := by
          simp only [v]
          ring

private lemma bumpTerm_eq_zero_of_ne {k m l : ℕ} (hkl : k ≠ m ∨ k ≠ l) :
    bumpTerm k ((1 / 2 : ℝ) ^ m, (1 / 2 : ℝ) ^ l) = 0 := by
  have aux : ∀ a b : ℕ, a ≠ b → 1 ≤ |(2 : ℝ) ^ (a + 2) * (1 / 2 : ℝ) ^ b + -4| := by
    intro a b hab
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have h1 : (2 : ℝ) ^ (a + 2) * (1 / 2 : ℝ) ^ b ≤ 2 := by
        obtain ⟨d, hb⟩ := Nat.exists_eq_add_of_le (hlt : a + 1 ≤ b)
        have hpow_le : (1 / 2 : ℝ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        calc (2 : ℝ) ^ (a + 2) * (1 / 2 : ℝ) ^ b
            = (2 : ℝ) ^ (a + 1 + 1) * ((1 / 2 : ℝ) ^ (a + 1) * (1 / 2 : ℝ) ^ d) := by
              rw [hb, Nat.succ_eq_add_one, pow_add (1 / 2 : ℝ) (a + 1) d]
          _ = ((2 : ℝ) ^ (a + 1) * (1 / 2 : ℝ) ^ (a + 1)) * 2 * (1 / 2 : ℝ) ^ d := by
              rw [pow_succ _ (a + 1)]; ring
          _ = 2 * (1 / 2 : ℝ) ^ d := by
              rw [← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow, one_mul]
          _ ≤ 2 * 1 := by linarith
          _ = 2 := mul_one 2
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h1 : 8 ≤ (2 : ℝ) ^ (a + 2) * (1 / 2 : ℝ) ^ b := by
        obtain ⟨d, ha⟩ := Nat.exists_eq_add_of_le (hgt : b + 1 ≤ a)
        have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
        calc (8 : ℝ)
            = 8 * 1 := (mul_one 8).symm
          _ ≤ 8 * (2 : ℝ) ^ d := by linarith
          _ = ((2 : ℝ) ^ b * (1 / 2 : ℝ) ^ b) * (2 : ℝ) ^ 3 * (2 : ℝ) ^ d := by
              rw [← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow]; norm_num
          _ = (2 : ℝ) ^ (a + 2) * (1 / 2 : ℝ) ^ b := by
              rw [ha, show b + 1 + d + 2 = b + 3 + d by omega, pow_add, pow_add]; ring
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hnorm : 1 ≤ ‖((2 : ℝ) ^ (k + 2)) • ((1 / 2 : ℝ) ^ m, (1 / 2 : ℝ) ^ l) + (-4, -4)‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, le_max_iff]
    rcases hkl with hkm | hkl'
    · left
      simpa [Prod.smul_fst, Prod.fst_add, smul_eq_mul] using aux k m hkm
    · right
      simpa [Prod.smul_snd, Prod.snd_add, smul_eq_mul] using aux k l hkl'
  rw [bumpTerm, bump2_zero_of_one_le_norm hnorm, mul_zero]

private lemma counterEx_diag_ne_zero (m : ℕ) :
    counterEx ((1 / 2 : ℝ) ^ m, (1 / 2 : ℝ) ^ m) ≠ 0 := by
  have hterm : ∀ k : ℕ, k ≠ m → bumpTerm k ((1 / 2 : ℝ) ^ m, (1 / 2 : ℝ) ^ m) = 0 :=
    fun k hk => bumpTerm_eq_zero_of_ne (Or.inl hk)
  rw [counterEx, tsum_eq_single m hterm]
  have h0 : ((2 : ℝ) ^ (m + 2)) • ((1 / 2 : ℝ) ^ m, (1 / 2 : ℝ) ^ m) + (-4, -4) = (0, 0) := by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, one_div, inv_pow]
      rw [pow_add]
      have hp : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp
      norm_num
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, one_div, inv_pow]
      rw [pow_add]
      have hp : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp
      norm_num
  rw [bumpTerm, h0]
  have hpos : 0 < (1 / (Nat.factorial m : ℝ)) * bump2 (0, 0) :=
    mul_pos (by positivity) bump2_zero_pos
  exact hpos.ne'

private lemma counterEx_offdiag_eq_zero {m l : ℕ} (hml : m ≠ l) :
    counterEx ((1 / 2 : ℝ) ^ m, (1 / 2 : ℝ) ^ l) = 0 := by
  have hterm : ∀ k : ℕ, bumpTerm k ((1 / 2 : ℝ) ^ m, (1 / 2 : ℝ) ^ l) = 0 := by
    intro k
    by_cases hkm : k = m
    · exact bumpTerm_eq_zero_of_ne (Or.inr (fun h => hml (hkm.symm.trans h)))
    · exact bumpTerm_eq_zero_of_ne (Or.inl hkm)
  simp only [counterEx, hterm, tsum_zero]

end OMA.Proof_mo_403114

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_403114.main) := by
  intro hmain
  rcases hmain OMA.Proof_mo_403114.counterEx OMA.Proof_mo_403114.counterEx_contDiff with
    ⟨p, q, a, b, c, d, _ha, _hb, hc, hd, hdenom0, hnear⟩
  let G : ℝ × ℝ → ℝ := fun z => ∑ j : Fin q, c j z.1 * d j z.2
  have hG_cont : Continuous G := by
    refine continuous_finsetSum Finset.univ fun j _ => ?_
    exact ((hc j).continuous.comp continuous_fst).mul ((hd j).continuous.comp continuous_snd)
  have hG_ne : ∀ᶠ z in nhds ((0, 0) : ℝ × ℝ), G z ≠ 0 :=
    hG_cont.continuousAt.eventually_ne hdenom0
  have hboth : ∀ᶠ z in nhds ((0, 0) : ℝ × ℝ),
      G z ≠ 0 ∧ OMA.Proof_mo_403114.counterEx z * G z = ∑ i : Fin p, a i z.1 * b i z.2 :=
    hG_ne.and hnear
  rcases Metric.nhds_basis_ball.eventually_iff.mp hboth with ⟨δ, hδ_pos, hball⟩
  have htend : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rcases Metric.tendsto_atTop.mp htend δ hδ_pos with ⟨K, hK⟩
  let x : Fin (p + 1) → ℝ := fun u => (1 / 2 : ℝ) ^ (K + u.1)
  have hx_mem : ∀ u v : Fin (p + 1), (x u, x v) ∈ Metric.ball ((0, 0) : ℝ × ℝ) δ := by
    intro u v
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hK (K + u.1) (Nat.le_add_right K u.1), hK (K + v.1) (Nat.le_add_right K v.1)⟩
  let row : Fin (p + 1) → (Fin (p + 1) → ℝ) := fun u v =>
    OMA.Proof_mo_403114.counterEx (x u, x v) * G (x u, x v)
  let T : (Fin p → ℝ) →ₗ[ℝ] (Fin (p + 1) → ℝ) :=
    { toFun := fun w v => ∑ i : Fin p, w i * b i (x v)
      map_add' := fun w₁ w₂ => by
        ext v
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r w => by
        ext v
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  have hrow_mem : ∀ u : Fin (p + 1), row u ∈ LinearMap.range T := by
    intro u
    refine ⟨fun i => a i (x u), ?_⟩
    ext v
    exact ((hball (hx_mem u v)).2).symm
  let rowSub : Fin (p + 1) → LinearMap.range T := fun u => ⟨row u, hrow_mem u⟩
  have hli : LinearIndependent ℝ rowSub := by
    rw [Fintype.linearIndependent_iff]
    intro α hα u
    have hcoord := congrArg (fun z : LinearMap.range T => z.1 u) hα
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply, AddSubmonoidClass.coe_finsetSum,
      SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rowSub] at hcoord
    have hsum : ∑ v : Fin (p + 1), α v * row v u = α u * row u u := by
      refine Finset.sum_eq_single u ?_ ?_
      · intro v _ hvu
        have hne : K + v.1 ≠ K + u.1 := fun h => hvu (Fin.ext (Nat.add_left_cancel h))
        dsimp only [row, x]
        rw [OMA.Proof_mo_403114.counterEx_offdiag_eq_zero hne, zero_mul, mul_zero]
      · intro hu
        exact absurd (Finset.mem_univ u) hu
    rw [hsum] at hcoord
    have hdiag : row u u ≠ 0 := by
      refine mul_ne_zero ?_ (hball (hx_mem u u)).1
      exact OMA.Proof_mo_403114.counterEx_diag_ne_zero (K + u.1)
    exact (mul_eq_zero.mp hcoord).resolve_right hdiag
  have hcard : p + 1 ≤ Module.finrank ℝ (LinearMap.range T) := by
    simpa using hli.fintype_card_le_finrank
  have hfinrank : Module.finrank ℝ (LinearMap.range T) ≤ p := by
    calc Module.finrank ℝ (LinearMap.range T)
        ≤ Module.finrank ℝ (Fin p → ℝ) := LinearMap.finrank_range_le T
      _ = p := Module.finrank_fin_fun ℝ
  omega
