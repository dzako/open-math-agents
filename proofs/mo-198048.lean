import OMAStatements.S_mo_198048
import Mathlib

/-!
# Disproof for mo-198048: No global lower bound for W_i(L) - W_i(K) in terms of V(L) - V(K) alone

Counters at `n = 2`, `i = 1` using concentric closed Euclidean balls `K = B(0, R)` and
`L = B(0, √(R² + 1 / c))` where `c = vol(B(0, 1)) > 0`. Then `vol L - vol K = 1`,
while `W 1 K = c * R` and `W 1 L = c * √(R² + 1 / c)`, so
`W 1 L - W 1 K = 1 / (√(R² + 1 / c) + R) → 0` as `R → ∞`, refuting `f 1 ≤ W 1 L - W 1 K`.
-/

namespace OMA.P_mo_198048

open MeasureTheory OMA.S_mo_198048
open scoped Pointwise

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma closedBall_isConvexBody {r : ℝ} (hr : 0 < r) :
    IsConvexBody (Metric.closedBall (0 : E2) r) := by
  refine ⟨isCompact_closedBall 0 r, convex_closedBall 0 r, ?_⟩
  refine ⟨0, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 hr)⟩

private lemma closedBall_add_smul {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    Metric.closedBall (0 : E2) r + t • Metric.closedBall (0 : E2) 1 =
      Metric.closedBall (0 : E2) (r + t) := by
  ext z
  constructor
  · rintro ⟨x, hx, w, ⟨y, hy, rfl⟩, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right] at hx hy ⊢
    calc
      ‖x + t • y‖ ≤ ‖x‖ + ‖t • y‖ := norm_add_le x (t • y)
      _ = ‖x‖ + ‖t‖ * ‖y‖ := by rw [norm_smul]
      _ = ‖x‖ + t * ‖y‖ := by rw [Real.norm_of_nonneg ht]
      _ ≤ r + t * 1 := add_le_add hx (mul_le_mul_of_nonneg_left hy ht)
      _ = r + t := by ring
  · intro hz
    simp only [Metric.mem_closedBall, dist_zero_right] at hz
    have hrt : 0 < r + t := by linarith
    refine ⟨(r / (r + t)) • z, ?_, t • ((1 / (r + t)) • z), ?_, ?_⟩
    · simp only [Metric.mem_closedBall, dist_zero_right, norm_smul]
      rw [Real.norm_of_nonneg (by positivity)]
      calc
        r / (r + t) * ‖z‖ ≤ r / (r + t) * (r + t) :=
          mul_le_mul_of_nonneg_left hz (by positivity)
        _ = r := by field_simp [hrt.ne']
    · refine ⟨(1 / (r + t)) • z, ?_, rfl⟩
      simp only [Metric.mem_closedBall, dist_zero_right, norm_smul]
      rw [Real.norm_of_nonneg (by positivity)]
      calc
        1 / (r + t) * ‖z‖ ≤ 1 / (r + t) * (r + t) :=
          mul_le_mul_of_nonneg_left hz (by positivity)
        _ = 1 := by field_simp [hrt.ne']
    · change (r / (r + t)) • z + t • (1 / (r + t)) • z = z
      rw [smul_smul, ← add_smul]
      have h1 : r / (r + t) + t * (1 / (r + t)) = 1 := by field_simp [hrt.ne']
      rw [h1, one_smul]

private lemma vol_closedBall_eq {r : ℝ} (hr : 0 ≤ r) :
    vol (Metric.closedBall (0 : E2) r) = r ^ 2 * vol (Metric.closedBall (0 : E2) 1) := by
  have hset : Metric.closedBall (0 : E2) r = r • Metric.closedBall (0 : E2) 1 := by
    by_cases hr0 : r = 0
    · subst hr0
      ext z
      simp
    · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      ext z
      simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_smul_set]
      constructor
      · intro hz
        refine ⟨r⁻¹ • z, ?_, smul_inv_smul₀ hr0 z⟩
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr)]
        calc
          r⁻¹ * ‖z‖ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hr)
          _ = 1 := inv_mul_cancel₀ hr0
      · rintro ⟨y, hy, rfl⟩
        rw [norm_smul, Real.norm_of_nonneg hr]
        simpa using mul_le_mul_of_nonneg_left hy hr
  unfold vol
  rw [hset, MeasureTheory.Measure.addHaar_smul]
  have hfin : Module.finrank ℝ E2 = 2 := finrank_euclideanSpace_fin
  rw [hfin, abs_of_nonneg (sq_nonneg r), ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg r)]

private lemma vol_unitBall_pos : 0 < vol (Metric.closedBall (0 : E2) 1) := by
  unfold vol
  have hpos : 0 < volume (Metric.closedBall (0 : E2) 1) :=
    Metric.measure_closedBall_pos volume 0 zero_lt_one
  have hlt : volume (Metric.closedBall (0 : E2) 1) < ⊤ :=
    ProperSpace.isCompact_closedBall (0 : E2) 1 |>.measure_lt_top
  exact ENNReal.toReal_pos hpos.ne' hlt.ne

private lemma W_one_closedBall {r : ℝ} (hr : 0 < r) :
    W 1 (Metric.closedBall (0 : E2) r) = vol (Metric.closedBall (0 : E2) 1) * r := by
  set c := vol (Metric.closedBall (0 : E2) 1)
  let p : Polynomial ℝ :=
    Polynomial.C (c * r ^ 2) + Polynomial.C (2 * c * r) * Polynomial.X +
      Polynomial.C c * Polynomial.X ^ 2
  have hp : IsSteinerPolynomial (Metric.closedBall (0 : E2) r) p := by
    intro t ht
    rw [closedBall_add_smul hr ht, vol_closedBall_eq (by linarith)]
    simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    ring
  have hex : ∃ q : Polynomial ℝ, IsSteinerPolynomial (Metric.closedBall (0 : E2) r) q := ⟨p, hp⟩
  unfold W
  rw [dif_pos hex]
  have hq : Classical.choose hex = p := by
    by_contra hne
    have hsub_ne : Classical.choose hex - p ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨t, ht0, ht_nmem⟩ :=
      (Set.Ici_infinite (0 : ℝ)).exists_notMem_finset (Classical.choose hex - p).roots.toFinset
    have hroot : t ∈ (Classical.choose hex - p).roots := by
      rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def, Polynomial.eval_sub,
        ← Classical.choose_spec hex t ht0, hp t ht0, sub_self]
    exact ht_nmem (Multiset.mem_toFinset.mpr hroot)
  rw [hq]
  have hcoeff : p.coeff 1 = 2 * c * r := by
    simp only [p, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    norm_num
  rw [hcoeff]
  norm_num
  ring

end OMA.P_mo_198048

/-- Disproof of `OMA.S_mo_198048.main`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_198048.main) := by
  intro h
  open OMA.S_mo_198048 OMA.P_mo_198048 in
  obtain ⟨f, hf_pos, hf_bound⟩ := h 2 1 (by omega)
  have hf1 : 0 < f 1 := hf_pos 1 zero_lt_one
  set c : ℝ := vol (Metric.closedBall (0 : E2) 1)
  have hc : 0 < c := vol_unitBall_pos
  set R : ℝ := max 1 (1 / f 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hR_f : 1 / f 1 ≤ R := le_max_right _ _
  set r₂ : ℝ := Real.sqrt (R ^ 2 + 1 / c)
  have hr2_sq : r₂ ^ 2 = R ^ 2 + 1 / c := Real.sq_sqrt (by positivity)
  have hr2_gt : R < r₂ := by
    have hlt : R ^ 2 < r₂ ^ 2 := by rw [hr2_sq]; linarith [show 0 < 1 / c by positivity]
    nlinarith [Real.sqrt_nonneg (R ^ 2 + 1 / c)]
  have hr2_pos : 0 < r₂ := hR_pos.trans hr2_gt
  let K : Set E2 := Metric.closedBall 0 R
  let L : Set E2 := Metric.closedBall 0 r₂
  have hKL : K ⊆ L := Metric.closedBall_subset_closedBall hr2_gt.le
  have hvolK : vol K = c * R ^ 2 := by rw [vol_closedBall_eq hR_pos.le]; ring
  have hvolL : vol L = c * R ^ 2 + 1 := by
    rw [vol_closedBall_eq hr2_pos.le, hr2_sq]
    field_simp [hc.ne']
    ring
  have hdiffV : vol L - vol K = 1 := by rw [hvolL, hvolK]; ring
  have hvol_lt : vol K < vol L := by linarith
  have hbound := hf_bound K L (closedBall_isConvexBody hR_pos)
    (closedBall_isConvexBody hr2_pos) hKL hvol_lt
  rw [hdiffV, W_one_closedBall hR_pos, W_one_closedBall hr2_pos] at hbound
  change f 1 ≤ c * r₂ - c * R at hbound
  have hsum_pos : 0 < r₂ + R := by linarith
  have hdiffW : c * r₂ - c * R = 1 / (r₂ + R) := by
    have h1 : (c * r₂ - c * R) * (r₂ + R) = c * (r₂ ^ 2 - R ^ 2) := by ring
    rw [hr2_sq] at h1
    have h2 : c * (R ^ 2 + 1 / c - R ^ 2) = 1 := by field_simp [hc.ne']; ring
    rw [h2] at h1
    exact eq_div_of_mul_eq hsum_pos.ne' h1
  rw [hdiffW] at hbound
  have hbig : 1 / f 1 < r₂ + R := by linarith
  have hcontra : 1 / (r₂ + R) < f 1 := by
    rw [div_lt_iff₀ hsum_pos]
    calc
      1 = f 1 * (1 / f 1) := (mul_div_cancel₀ _ hf1.ne').symm
      _ < f 1 * (r₂ + R) := mul_lt_mul_of_pos_left hbig hf1
  linarith
