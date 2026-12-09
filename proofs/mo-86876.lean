import OMAStatements.S_mo_86876

/-!
Proof of `OMA.S_mo_86876.main`:
For any convex `n`-gon `P = convexHull ℝ (Set.range v)` with `n ≥ 4`:
* When `n ≥ 5` (`4 ≤ n - 1`), choose a diametral pair `(v i₀, v i₁)` of length `L > 0`
  and vertices `v i_min, v i_max` minimizing and maximizing the signed perpendicular
  coordinate `t` along `v i₁ - v i₀`. The `4`-vertex rectangle `[0, L] × [t_min, t_max]`
  covers `P` with area `≤ 2 * L * (t_max - t_min) * area(unitTri)` while
  `convexHull ℝ {v i₀, v i₁, v i_min, v i_max}` contains two open-half-plane separated
  triangles whose areas sum to `L * (t_max - t_min) * area(unitTri)`, giving ratio `≤ 2 ≤ 4`.
* When `n = 4` (`n - 1 = 3`), convex position gives vertices `A, B, C, D` such that
  `C - A = x • (B - A) + y • (D - A)` with `x, y > 0` and `s := x + y > 1`.
  If `s ≤ 2`, the cone triangle at `A` truncated through `C` parallel to `BD` covers `P`
  with area `s² * area(ΔABD) ≤ 4 * area(ΔABD)`.
  If `2 < s`, replacing `(A, B, C, D)` by `(C, B, A, D)` gives `x' = x / (s - 1)`,
  `y' = y / (s - 1)` with `1 < x' + y' = s / (s - 1) ≤ 2`, reducing to the first case.
-/

namespace OMA.Proof_mo_86876

open MeasureTheory

abbrev Plane := OMA.S_mo_86876.Plane

private noncomputable def e0 : Plane := WithLp.toLp 2 ![1, 0]
private noncomputable def e1 : Plane := WithLp.toLp 2 ![0, 1]

@[simp] private theorem e0_0 : e0 0 = 1 := rfl
@[simp] private theorem e0_1 : e0 1 = 0 := rfl
@[simp] private theorem e1_0 : e1 0 = 0 := rfl
@[simp] private theorem e1_1 : e1 1 = 1 := rfl

private noncomputable def unitTri : Set Plane := convexHull ℝ ({0, e0, e1} : Set Plane)
private noncomputable def unitSq : Set Plane := convexHull ℝ ({0, e0, e1, e0 + e1} : Set Plane)

private def det2 (u v : Plane) : ℝ := u 0 * v 1 - v 0 * u 1

private theorem det2_add_right (u v₁ v₂ : Plane) : det2 u (v₁ + v₂) = det2 u v₁ + det2 u v₂ := by
  simp [det2]; ring

private theorem det2_smul_left (c : ℝ) (u v : Plane) : det2 (c • u) v = c * det2 u v := by
  simp [det2]; ring

private theorem det2_smul_right (c : ℝ) (u v : Plane) : det2 u (c • v) = c * det2 u v := by
  simp [det2]; ring

private theorem det2_self (u : Plane) : det2 u u = 0 := by
  simp [det2]

private theorem inner_plane (x y : Plane) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private theorem plane_eq_coords (x : Plane) : x = x 0 • e0 + x 1 • e1 := by
  ext i
  fin_cases i <;> simp

private noncomputable def basisLin (u v : Plane) : Plane →ₗ[ℝ] Plane where
  toFun x := x 0 • u + x 1 • v
  map_add' x y := by simp only [PiLp.add_apply]; module
  map_smul' c x := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; module

@[simp] private theorem basisLin_e0 (u v : Plane) : basisLin u v e0 = u := by
  simp [basisLin]

@[simp] private theorem basisLin_e1 (u v : Plane) : basisLin u v e1 = v := by
  simp [basisLin]

private theorem basisLin_det (u v : Plane) : (basisLin u v).det = det2 u v := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hb0 : b 0 = e0 := by
    ext i
    by_cases hi : i = 0
    · subst hi; simp [b, EuclideanSpace.basisFun_apply]
    · have hi1 : i = 1 := by fin_cases i <;> simp_all
      subst hi1; simp [b, EuclideanSpace.basisFun_apply]
  have hb1 : b 1 = e1 := by
    ext i
    by_cases hi : i = 0
    · subst hi; simp [b, EuclideanSpace.basisFun_apply]
    · have hi1 : i = 1 := by fin_cases i <;> simp_all
      subst hi1; simp [b, EuclideanSpace.basisFun_apply]
  have hmat : LinearMap.toMatrix b b (basisLin u v) = !![u 0, v 0; u 1, v 1] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    by_cases hj : j = 0
    · subst hj
      rw [hb0, basisLin_e0]
      by_cases hi : i = 0
      · subst hi; simp [b, EuclideanSpace.basisFun_repr]
      · have hi1 : i = 1 := by fin_cases i <;> simp_all
        subst hi1; simp [b, EuclideanSpace.basisFun_repr]
    · have hj1 : j = 1 := by fin_cases j <;> simp_all
      subst hj1
      rw [hb1, basisLin_e1]
      by_cases hi : i = 0
      · subst hi; simp [b, EuclideanSpace.basisFun_repr]
      · have hi1 : i = 1 := by fin_cases i <;> simp_all
        subst hi1; simp [b, EuclideanSpace.basisFun_repr]
  rw [hmat, Matrix.det_fin_two]
  rfl

private noncomputable def affinePlane (p u v : Plane) : Plane →ᵃ[ℝ] Plane where
  toFun q := p + basisLin u v q
  linear := basisLin u v
  map_vadd' q x := by
    simp only [vadd_eq_add, map_add]
    abel

private theorem affinePlane_image_unitTri (p u v : Plane) :
    (fun q => p + basisLin u v q) '' unitTri = convexHull ℝ ({p, p + u, p + v} : Set Plane) := by
  change affinePlane p u v '' convexHull ℝ ({0, e0, e1} : Set Plane) = _
  rw [AffineMap.image_convexHull]
  congr 1
  ext z
  simp [affinePlane, eq_comm]

private theorem affinePlane_image_unitSq (p u v : Plane) :
    (fun q => p + basisLin u v q) '' unitSq =
      convexHull ℝ ({p, p + u, p + v, p + u + v} : Set Plane) := by
  change affinePlane p u v '' convexHull ℝ ({0, e0, e1, e0 + e1} : Set Plane) = _
  rw [AffineMap.image_convexHull]
  congr 1
  ext z
  simp [affinePlane, map_add, add_assoc, eq_comm]

private theorem measure_convexHull_finite_lt_top (S : Set Plane) (hS : S.Finite) :
    volume (convexHull ℝ S) < ⊤ := by
  classical
  let F := hS.toFinset
  let R : ℝ := ∑ x ∈ F, ‖x‖ + 1
  have hsub : convexHull ℝ S ⊆ Metric.closedBall (0 : Plane) R := by
    apply convexHull_min _ (convex_closedBall 0 R)
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hxF : x ∈ F := hS.mem_toFinset.mpr hx
    have hle : ‖x‖ ≤ ∑ y ∈ F, ‖y‖ := Finset.single_le_sum (fun y _ => norm_nonneg y) hxF
    linarith
  exact (measure_mono hsub).trans_lt (isCompact_closedBall (0 : Plane) R).measure_lt_top

private theorem area_nonneg (S : Set Plane) : 0 ≤ OMA.S_mo_86876.area S :=
  ENNReal.toReal_nonneg

private theorem volume_add_image (p : Plane) (S : Set Plane) :
    volume ((fun q => p + q) '' S) = volume S := by
  have heq : (fun q => p + q) '' S = (fun q => -p + q) ⁻¹' S := by
    ext z
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hz; exact ⟨-p + z, hz, by abel⟩
  rw [heq]
  exact measure_preimage_add volume (-p) S

private theorem area_affine_image (p u v : Plane) (S : Set Plane) :
    OMA.S_mo_86876.area ((fun q => p + basisLin u v q) '' S) =
      |det2 u v| * OMA.S_mo_86876.area S := by
  rw [OMA.S_mo_86876.area, OMA.S_mo_86876.area]
  have himg : (fun q => p + basisLin u v q) '' S =
      (fun q => p + q) '' (basisLin u v '' S) :=
    (Set.image_image (fun q => p + q) (basisLin u v) S).symm
  rw [himg, volume_add_image, Measure.addHaar_image_linearMap, basisLin_det, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]

private theorem area_tri (p₀ p₁ p₂ : Plane) :
    OMA.S_mo_86876.area (convexHull ℝ ({p₀, p₁, p₂} : Set Plane)) =
      |det2 (p₁ - p₀) (p₂ - p₀)| * OMA.S_mo_86876.area unitTri := by
  have h := affinePlane_image_unitTri p₀ (p₁ - p₀) (p₂ - p₀)
  have heq : ({p₀, p₀ + (p₁ - p₀), p₀ + (p₂ - p₀)} : Set Plane) = {p₀, p₁, p₂} := by
    simp [add_sub_cancel]
  rw [heq] at h
  rw [← h, area_affine_image]

private theorem area_quad_box (p u v : Plane) :
    OMA.S_mo_86876.area (convexHull ℝ ({p, p + u, p + v, p + u + v} : Set Plane)) =
      |det2 u v| * OMA.S_mo_86876.area unitSq := by
  rw [← affinePlane_image_unitSq p u v, area_affine_image]

private theorem mem_convexHull_two {p₀ p₁ : Plane} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • p₀ + b • p₁ ∈ convexHull ℝ ({p₀, p₁} : Set Plane) :=
  convex_convexHull ℝ ({p₀, p₁} : Set Plane)
    (subset_convexHull ℝ _ (Set.mem_insert p₀ {p₁}))
    (subset_convexHull ℝ _ (by simp)) ha hb hab

private theorem mem_convexHull_three {p₀ p₁ p₂ : Plane} {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1) :
    a • p₀ + b • p₁ + c • p₂ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set Plane) := by
  by_cases hbc : b + c = 0
  · have hb0 : b = 0 := by linarith
    have hc0 : c = 0 := by linarith
    have ha1 : a = 1 := by linarith
    rw [ha1, hb0, hc0, one_smul, zero_smul, zero_smul, add_zero, add_zero]
    exact subset_convexHull ℝ _ (Set.mem_insert p₀ {p₁, p₂})
  · have hbc_pos : 0 < b + c := lt_of_le_of_ne (add_nonneg hb hc) (Ne.symm hbc)
    let t := b + c
    have ht : t ≠ 0 := ne_of_gt hbc_pos
    let q : Plane := (b / t) • p₁ + (c / t) • p₂
    have hq : q ∈ convexHull ℝ ({p₀, p₁, p₂} : Set Plane) :=
      convex_convexHull ℝ ({p₀, p₁, p₂} : Set Plane)
        (subset_convexHull ℝ _ (Set.mem_insert_of_mem p₀ (Set.mem_insert p₁ {p₂})))
        (subset_convexHull ℝ _ (by simp))
        (div_nonneg hb hbc_pos.le) (div_nonneg hc hbc_pos.le)
        (by dsimp [t]; rw [← add_div, div_self ht])
    have hcomb := convex_convexHull ℝ ({p₀, p₁, p₂} : Set Plane)
      (subset_convexHull ℝ ({p₀, p₁, p₂} : Set Plane) (Set.mem_insert p₀ {p₁, p₂}))
      hq ha hbc_pos.le (by linarith : a + (b + c) = 1)
    convert hcomb using 1
    simp only [q, smul_add, smul_smul]
    have h1 : t * (b / t) = b := mul_div_cancel₀ b ht
    have h2 : t * (c / t) = c := mul_div_cancel₀ c ht
    rw [h1, h2, add_assoc]

private theorem mem_unitSq_of_coords {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : a • e0 + b • e1 ∈ unitSq := by
  have hL : (1 - b) • (0 : Plane) + b • e1 ∈ unitSq :=
    convexHull_mono (by intro z hz; rcases hz with rfl | rfl <;> simp)
      (mem_convexHull_two (by linarith) hb0 (by ring))
  have hR : (1 - b) • e0 + b • (e0 + e1) ∈ unitSq :=
    convexHull_mono (by intro z hz; rcases hz with rfl | rfl <;> simp)
      (mem_convexHull_two (by linarith) hb0 (by ring))
  have hmix := convex_convexHull ℝ ({0, e0, e1, e0 + e1} : Set Plane) hL hR
    (a := 1 - a) (b := a) (by linarith) ha0 (by ring)
  rw [unitSq]
  convert hmix using 1
  rw [smul_zero, zero_add]
  module

private theorem area_unitSq_le :
    OMA.S_mo_86876.area unitSq ≤ 2 * OMA.S_mo_86876.area unitTri := by
  have hcover : unitSq ⊆ unitTri ∪ ((fun q => (e0 + e1) + basisLin (-e0) (-e1) q) '' unitTri) := by
    intro x hx
    have hrect : ∀ z : Plane, z ∈ ({0, e0, e1, e0 + e1} : Set Plane) →
        0 ≤ z 0 ∧ z 0 ≤ 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ 1 := by
      intro z hz
      rcases hz with rfl | rfl | rfl | rfl <;> simp
    have hxbox : 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := by
      have hconv : Convex ℝ {z : Plane | 0 ≤ z 0 ∧ z 0 ≤ 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ 1} := by
        intro y hy z hz a b ha hb hab
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hy hz ⊢ <;>
          nlinarith
      exact convexHull_min hrect hconv hx
    rcases hxbox with ⟨hx00, hx01, hx10, hx11⟩
    by_cases hsum : x 0 + x 1 ≤ 1
    · left
      have hmem := mem_convexHull_three (p₀ := (0 : Plane)) (p₁ := e0) (p₂ := e1)
        (a := 1 - x 0 - x 1) (b := x 0) (c := x 1) (by linarith) hx00 hx10 (by ring)
      rw [unitTri]
      convert hmem using 1
      rw [smul_zero, zero_add]
      exact plane_eq_coords x
    · right
      let y : Plane := (1 - x 0) • e0 + (1 - x 1) • e1
      refine ⟨y, ?_, ?_⟩
      · have hmem := mem_convexHull_three (p₀ := (0 : Plane)) (p₁ := e0) (p₂ := e1)
          (a := x 0 + x 1 - 1) (b := 1 - x 0) (c := 1 - x 1)
          (by linarith) (by linarith) (by linarith) (by ring)
        rw [unitTri]
        convert hmem using 1
        simp [y]
      · dsimp only
        have hy0 : y 0 = 1 - x 0 := by simp [y]
        have hy1 : y 1 = 1 - x 1 := by simp [y]
        change e0 + e1 + (y 0 • (-e0) + y 1 • (-e1)) = x
        rw [hy0, hy1]
        conv_rhs => rw [plane_eq_coords x]
        module
  have hfinTri : ({0, e0, e1} : Set Plane).Finite := by simp
  have hltTri : volume unitTri < ⊤ := measure_convexHull_finite_lt_top _ hfinTri
  have hvol_img : volume ((fun q => (e0 + e1) + basisLin (-e0) (-e1) q) '' unitTri) = volume unitTri := by
    have ha := area_affine_image (e0 + e1) (-e0) (-e1) unitTri
    have hdet : |det2 (-e0) (-e1)| = 1 := by
      simp [det2]
    rw [hdet, one_mul, OMA.S_mo_86876.area, OMA.S_mo_86876.area] at ha
    have hlt_img : volume ((fun q => (e0 + e1) + basisLin (-e0) (-e1) q) '' unitTri) < ⊤ := by
      rw [affinePlane_image_unitTri]
      exact measure_convexHull_finite_lt_top _ (by simp)
    exact (ENNReal.toReal_eq_toReal_iff' hlt_img.ne hltTri.ne).mp ha
  have hle_vol : volume unitSq ≤ volume unitTri + volume unitTri := by
    calc volume unitSq
        ≤ volume (unitTri ∪ ((fun q => (e0 + e1) + basisLin (-e0) (-e1) q) '' unitTri)) :=
          measure_mono hcover
      _ ≤ volume unitTri + volume ((fun q => (e0 + e1) + basisLin (-e0) (-e1) q) '' unitTri) :=
          measure_union_le _ _
      _ = volume unitTri + volume unitTri := by rw [hvol_img]
  have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hltTri.ne, hltTri.ne⟩) hle_vol
  rw [ENNReal.toReal_add hltTri.ne hltTri.ne] at htoReal
  change OMA.S_mo_86876.area unitSq ≤ OMA.S_mo_86876.area unitTri + OMA.S_mo_86876.area unitTri at htoReal
  linarith

private theorem ortho_decomp (u w : Plane) (hu : u 0 ^ 2 + u 1 ^ 2 = 1)
    (hw0 : w 0 = -u 1) (hw1 : w 1 = u 0) (x : Plane) :
    x = inner ℝ x u • u + inner ℝ x w • w := by
  ext j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_plane]
  by_cases hj : j = 0
  · subst hj; rw [hw0, hw1]; linear_combination -x 0 * hu
  · have hj1 : j = 1 := by fin_cases j <;> simp_all
    subst hj1; rw [hw0, hw1]; linear_combination -x 1 * hu

private theorem solve_ge_five {n : ℕ} (hn : 5 ≤ n) (v : Fin n → Plane)
    (hv : OMA.S_mo_86876.IsConvexPolygon v) :
    ∃ u w : Fin (n - 1) → Plane,
      convexHull ℝ (Set.range v) ⊆ convexHull ℝ (Set.range u) ∧
      Set.range w ⊆ convexHull ℝ (Set.range v) ∧
      OMA.S_mo_86876.area (convexHull ℝ (Set.range u)) ≤
        4 * OMA.S_mo_86876.area (convexHull ℝ (Set.range w)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨pmax, _, hpmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n × Fin n))
    (fun p => dist (v p.1) (v p.2)) Finset.univ_nonempty
  let i₀ : Fin n := pmax.1
  let i₁ : Fin n := pmax.2
  let L : ℝ := dist (v i₀) (v i₁)
  have hne : i₀ ≠ i₁ := by
    intro heq
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    have hpos : 0 < dist (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) :=
      dist_pos.mpr (hv.1.ne h01)
    have hle := hpmax (⟨0, by omega⟩, ⟨1, by omega⟩) (Finset.mem_univ _)
    have hzero : dist (v pmax.1) (v pmax.2) = 0 := by simp [i₀, i₁] at heq; rw [heq, dist_self]
    linarith
  have hL_pos : 0 < L := dist_pos.mpr (hv.1.ne hne)
  have hL_ne : L ≠ 0 := ne_of_gt hL_pos
  have hnorm_diff : ‖v i₁ - v i₀‖ = L := by rw [← dist_eq_norm_sub']
  let e_par : Plane := (1 / L) • (v i₁ - v i₀)
  let e_perp : Plane := WithLp.toLp 2 ![-e_par 1, e_par 0]
  have he_par_norm : ‖e_par‖ = 1 := by
    simp [e_par, norm_smul, abs_of_pos hL_pos, hnorm_diff, hL_ne]
  have he_par_sq : e_par 0 ^ 2 + e_par 1 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq e_par
    rw [he_par_norm, one_pow, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have he_perp_norm : ‖e_perp‖ = 1 := by
    have h := EuclideanSpace.norm_sq_eq e_perp
    simp [e_perp, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at h
    have hsq : ‖e_perp‖ ^ 2 = 1 := by linarith
    nlinarith [norm_nonneg e_perp]
  have hdot : inner ℝ e_par e_perp = 0 := by
    rw [inner_plane]
    have h0 : e_perp 0 = -e_par 1 := rfl
    have h1 : e_perp 1 = e_par 0 := rfl
    rw [h0, h1]
    ring
  have hdet_ortho : det2 e_par e_perp = 1 := by
    have h0 : e_perp 0 = -e_par 1 := rfl
    have h1 : e_perp 1 = e_par 0 := rfl
    simp only [det2, h0, h1]
    linarith
  have hdiff_par : v i₁ - v i₀ = L • e_par := by
    dsimp [e_par]
    rw [smul_smul, mul_one_div_cancel hL_ne, one_smul]
  let s : Fin n → ℝ := fun k => inner ℝ (v k - v i₀) e_par
  let t : Fin n → ℝ := fun k => inner ℝ (v k - v i₀) e_perp
  have hs_bounds : ∀ k : Fin n, 0 ≤ s k ∧ s k ≤ L := by
    intro k
    have h1 : s k ≤ L := by
      calc s k ≤ ‖v k - v i₀‖ * ‖e_par‖ := real_inner_le_norm (v k - v i₀) e_par
        _ = dist (v k) (v i₀) := by rw [he_par_norm, mul_one, ← dist_eq_norm_sub]
        _ = dist (v i₀) (v k) := dist_comm _ _
        _ ≤ L := hpmax (i₀, k) (Finset.mem_univ _)
    have h2 : L - s k ≤ L := by
      have hid : L - s k = inner ℝ (v i₁ - v k) e_par := by
        have hvsub : v i₁ - v k = (v i₁ - v i₀) - (v k - v i₀) := by abel
        rw [hvsub, inner_sub_left, hdiff_par, real_inner_smul_left]
        have hself : inner ℝ e_par e_par = 1 := by
          rw [real_inner_self_eq_norm_sq, he_par_norm, one_pow]
        rw [hself, mul_one]
      rw [hid]
      calc inner ℝ (v i₁ - v k) e_par
          ≤ ‖v i₁ - v k‖ * ‖e_par‖ := real_inner_le_norm (v i₁ - v k) e_par
        _ = dist (v i₁) (v k) := by rw [he_par_norm, mul_one, ← dist_eq_norm_sub]
        _ ≤ L := hpmax (i₁, k) (Finset.mem_univ _)
    exact ⟨by linarith, h1⟩
  obtain ⟨i_min, _, hi_min⟩ := Finset.exists_min_image Finset.univ t Finset.univ_nonempty
  obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image Finset.univ t Finset.univ_nonempty
  let t_min := t i_min
  let t_max := t i_max
  have ht0 : t i₀ = 0 := by simp [t]
  have ht_min_le : t_min ≤ 0 := by simpa [t_min, ht0] using hi_min i₀ (Finset.mem_univ _)
  have ht_max_ge : 0 ≤ t_max := by simpa [t_max, ht0] using hi_max i₀ (Finset.mem_univ _)
  have he_perp0 : e_perp 0 = -e_par 1 := rfl
  have he_perp1 : e_perp 1 = e_par 0 := rfl
  have hdecom : ∀ x : Plane, x = inner ℝ x e_par • e_par + inner ℝ x e_perp • e_perp :=
    ortho_decomp e_par e_perp he_par_sq he_perp0 he_perp1
  let pBox := v i₀ + t_min • e_perp
  let uBox := L • e_par
  let vBox := (t_max - t_min) • e_perp
  let pack4 : Plane → Plane → Plane → Plane → Fin (n - 1) → Plane :=
    fun a b c d i => if i.1 = 0 then a else if i.1 = 1 then b else if i.1 = 2 then c else d
  have hrange_pack4 : ∀ a b c d, Set.range (pack4 a b c d) = {a, b, c, d} := by
    intro a b c d
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      dsimp [pack4]
      split_ifs <;> simp
    · intro hz
      rcases hz with hz | hz | hz | hz <;> rw [hz]
      · exact ⟨⟨0, by omega⟩, by simp [pack4]⟩
      · exact ⟨⟨1, by omega⟩, by simp [pack4]⟩
      · exact ⟨⟨2, by omega⟩, by simp [pack4]⟩
      · exact ⟨⟨3, by omega⟩, by simp [pack4]⟩
  let u := pack4 pBox (pBox + uBox) (pBox + vBox) (pBox + uBox + vBox)
  let w := pack4 (v i₀) (v i₁) (v i_min) (v i_max)
  refine ⟨u, w, ?_, ?_, ?_⟩
  · apply convexHull_min _ (convex_convexHull _ _)
    rintro z ⟨k, rfl⟩
    dsimp [u]
    rw [hrange_pack4, ← affinePlane_image_unitSq pBox uBox vBox]
    let α := s k / L
    let β := if t_max - t_min = 0 then 0 else (t k - t_min) / (t_max - t_min)
    have hα0 : 0 ≤ α := div_nonneg (hs_bounds k).1 hL_pos.le
    have hα1 : α ≤ 1 := (div_le_one hL_pos).mpr (hs_bounds k).2
    have hβ0 : 0 ≤ β := by
      dsimp [β]
      split_ifs with hdt
      · exact le_rfl
      · have hdt_pos : 0 < t_max - t_min := lt_of_le_of_ne (by linarith) (Ne.symm hdt)
        exact div_nonneg (sub_nonneg.mpr (hi_min k (Finset.mem_univ _))) hdt_pos.le
    have hβ1 : β ≤ 1 := by
      dsimp [β]
      split_ifs with hdt
      · exact zero_le_one
      · have hdt_pos : 0 < t_max - t_min := lt_of_le_of_ne (by linarith) (Ne.symm hdt)
        exact (div_le_one hdt_pos).mpr (sub_le_sub_right (hi_max k (Finset.mem_univ _)) _)
    refine ⟨α • e0 + β • e1, mem_unitSq_of_coords hα0 hα1 hβ0 hβ1, ?_⟩
    have hcoord0 : (α • e0 + β • e1) 0 = α := by simp
    have hcoord1 : (α • e0 + β • e1) 1 = β := by simp
    change pBox + ((α • e0 + β • e1) 0 • uBox + (α • e0 + β • e1) 1 • vBox) = v k
    rw [hcoord0, hcoord1]
    have hβmul : β * (t_max - t_min) = t k - t_min := by
      dsimp [β]
      split_ifs with hdt
      · have hk1 := hi_min k (Finset.mem_univ _)
        have hk2 := hi_max k (Finset.mem_univ _)
        linarith
      · exact div_mul_cancel₀ _ hdt
    have hαmul : α * L = s k := div_mul_cancel₀ _ hL_ne
    calc pBox + (α • uBox + β • vBox)
        = (v i₀ + t_min • e_perp) + ((α * L) • e_par + (β * (t_max - t_min)) • e_perp) := by
            simp only [pBox, uBox, vBox, smul_smul]
      _ = v i₀ + (s k • e_par + t k • e_perp) := by
            rw [hαmul, hβmul]
            module
      _ = v i₀ + (v k - v i₀) := by rw [← hdecom (v k - v i₀)]
      _ = v k := add_sub_cancel (v i₀) (v k)
  · rintro z ⟨i, rfl⟩
    dsimp [w, pack4]
    split_ifs <;> exact subset_convexHull ℝ _ (Set.mem_range_self _)
  · have harea_u : OMA.S_mo_86876.area (convexHull ℝ (Set.range u)) ≤
        2 * (L * (t_max - t_min) * OMA.S_mo_86876.area unitTri) := by
      dsimp [u]
      rw [hrange_pack4, area_quad_box]
      have hdet_box : det2 uBox vBox = L * (t_max - t_min) := by
        dsimp [uBox, vBox]
        rw [det2_smul_left, det2_smul_right, hdet_ortho]
        ring
      have hbox_nn : 0 ≤ L * (t_max - t_min) := mul_nonneg hL_pos.le (by linarith)
      rw [hdet_box, abs_of_nonneg hbox_nn]
      have hsq := mul_le_mul_of_nonneg_left area_unitSq_le hbox_nn
      linarith
    let Δ₁ : Set Plane := convexHull ℝ ({v i₀, v i₁, v i_max} : Set Plane)
    let Δ₂ : Set Plane := convexHull ℝ ({v i₀, v i₁, v i_min} : Set Plane)
    let W : Set Plane := convexHull ℝ (Set.range w)
    have hΔ₁W : Δ₁ ⊆ W := by
      apply convexHull_mono
      dsimp [w]
      rw [hrange_pack4]
      intro z hz
      rcases hz with hz | hz | hz <;> rw [hz] <;> simp
    have hΔ₂W : Δ₂ ⊆ W := by
      apply convexHull_mono
      dsimp [w]
      rw [hrange_pack4]
      intro z hz
      rcases hz with hz | hz | hz <;> rw [hz] <;> simp
    let Hpos : Set Plane := {q : Plane | 0 < inner ℝ (q - v i₀) e_perp}
    let Hzero : Set Plane := {q : Plane | inner ℝ (q - v i₀) e_perp = 0}
    have hHpos_meas : MeasurableSet Hpos := by
      have hcont : Continuous (fun q : Plane => inner ℝ (q - v i₀) e_perp) :=
        (continuous_id.sub continuous_const).inner continuous_const
      exact (isOpen_lt continuous_const hcont).measurableSet
    have hHzero_null : volume Hzero = 0 := by
      have hsub_line : Hzero ⊆ (fun q : Plane => v i₀ + basisLin e_par 0 q) '' Set.univ := by
        intro q hq
        rw [Set.mem_ofPred_eq] at hq
        rw [Set.image_univ, Set.mem_range]
        refine ⟨(inner ℝ (q - v i₀) e_par) • e0, ?_⟩
        change v i₀ + (((inner ℝ (q - v i₀) e_par) • e0) 0 • e_par +
          ((inner ℝ (q - v i₀) e_par) • e0) 1 • (0 : Plane)) = q
        simp only [PiLp.smul_apply, e0_0, e0_1, smul_eq_mul, mul_one, mul_zero, zero_smul, add_zero]
        have hq' := hdecom (q - v i₀)
        rw [hq, zero_smul, add_zero] at hq'
        rw [← hq', add_sub_cancel]
      apply measure_mono_null hsub_line
      have hvadd : volume ((fun q : Plane => v i₀ + basisLin e_par 0 q) '' Set.univ) =
          volume (basisLin e_par 0 '' Set.univ) := by
        rw [← Set.image_image (fun q => v i₀ + q) (basisLin e_par 0) Set.univ]
        exact volume_add_image (v i₀) (basisLin e_par 0 '' Set.univ)
      rw [hvadd, Measure.addHaar_image_linearMap, basisLin_det]
      have hdet0 : det2 e_par 0 = 0 := by simp [det2]
      simp [hdet0]
    have hti₁ : inner ℝ (v i₁ - v i₀) e_perp = 0 := by
      rw [hdiff_par, real_inner_smul_left, hdot, mul_zero]
    have hΔ₁_sub : Δ₁ ⊆ (W ∩ Hpos) ∪ Hzero := by
      have hconv_pos : Convex ℝ {q : Plane | 0 ≤ inner ℝ (q - v i₀) e_perp} := by
        intro x hx y hy a b ha hb hab
        have hid : a • x + b • y - v i₀ = a • (x - v i₀) + b • (y - v i₀) := by
          calc a • x + b • y - v i₀ = a • x + b • y - (a + b) • v i₀ := by rw [hab, one_smul]
            _ = a • (x - v i₀) + b • (y - v i₀) := by module
        rw [Set.mem_ofPred_eq, hid, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
      have hverts : ({v i₀, v i₁, v i_max} : Set Plane) ⊆ {q : Plane | 0 ≤ inner ℝ (q - v i₀) e_perp} := by
        intro z hz
        rcases hz with hz | hz | hz <;> rw [hz]
        · simp
        · simp [hti₁]
        · exact ht_max_ge
      intro q hq
      have hge : 0 ≤ inner ℝ (q - v i₀) e_perp := convexHull_min hverts hconv_pos hq
      rcases lt_or_eq_of_le hge with hlt | heq
      · left; exact ⟨hΔ₁W hq, hlt⟩
      · right; exact heq.symm
    have hΔ₂_sub : Δ₂ ⊆ (W \ Hpos) ∪ Hzero := by
      have hconv_neg : Convex ℝ {q : Plane | inner ℝ (q - v i₀) e_perp ≤ 0} := by
        intro x hx y hy a b ha hb hab
        have hid : a • x + b • y - v i₀ = a • (x - v i₀) + b • (y - v i₀) := by
          calc a • x + b • y - v i₀ = a • x + b • y - (a + b) • v i₀ := by rw [hab, one_smul]
            _ = a • (x - v i₀) + b • (y - v i₀) := by module
        rw [Set.mem_ofPred_eq, hid, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        have h1 : a * inner ℝ (x - v i₀) e_perp ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hx
        have h2 : b * inner ℝ (y - v i₀) e_perp ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hy
        linarith
      have hverts : ({v i₀, v i₁, v i_min} : Set Plane) ⊆ {q : Plane | inner ℝ (q - v i₀) e_perp ≤ 0} := by
        intro z hz
        rcases hz with hz | hz | hz <;> rw [hz]
        · simp
        · simp [hti₁]
        · exact ht_min_le
      intro q hq
      have hle : inner ℝ (q - v i₀) e_perp ≤ 0 := convexHull_min hverts hconv_neg hq
      rcases lt_or_eq_of_le hle with hlt | heq
      · left; exact ⟨hΔ₂W hq, by simp only [Hpos, Set.mem_ofPred_eq]; linarith⟩
      · right; exact heq
    have hvol₁ : volume Δ₁ ≤ volume (W ∩ Hpos) := by
      calc volume Δ₁ ≤ volume ((W ∩ Hpos) ∪ Hzero) := measure_mono hΔ₁_sub
        _ ≤ volume (W ∩ Hpos) + volume Hzero := measure_union_le _ _
        _ = volume (W ∩ Hpos) := by rw [hHzero_null, add_zero]
    have hvol₂ : volume Δ₂ ≤ volume (W \ Hpos) := by
      calc volume Δ₂ ≤ volume ((W \ Hpos) ∪ Hzero) := measure_mono hΔ₂_sub
        _ ≤ volume (W \ Hpos) + volume Hzero := measure_union_le _ _
        _ = volume (W \ Hpos) := by rw [hHzero_null, add_zero]
    have hvol_sum : volume Δ₁ + volume Δ₂ ≤ volume W := by
      calc volume Δ₁ + volume Δ₂
          ≤ volume (W ∩ Hpos) + volume (W \ Hpos) := add_le_add hvol₁ hvol₂
        _ = volume W := measure_inter_add_sdiff W hHpos_meas
    have hltW : volume W < ⊤ := by
      apply measure_convexHull_finite_lt_top
      dsimp [w]
      rw [hrange_pack4]
      simp
    have hlt₁ : volume Δ₁ < ⊤ := measure_convexHull_finite_lt_top _ (by simp)
    have hlt₂ : volume Δ₂ < ⊤ := measure_convexHull_finite_lt_top _ (by simp)
    have harea_sum : OMA.S_mo_86876.area Δ₁ + OMA.S_mo_86876.area Δ₂ ≤ OMA.S_mo_86876.area W := by
      have hto := ENNReal.toReal_mono hltW.ne hvol_sum
      rwa [ENNReal.toReal_add hlt₁.ne hlt₂.ne] at hto
    have hdet_mix : ∀ a b : ℝ, det2 (L • e_par) (a • e_par + b • e_perp) = L * b := by
      intro a b
      rw [det2_add_right, det2_smul_left L e_par, det2_smul_right a e_par e_par, det2_self,
        mul_zero, mul_zero, zero_add, det2_smul_left L e_par, det2_smul_right b e_par e_perp,
        hdet_ortho, mul_one]
    have hdet₁ : det2 (v i₁ - v i₀) (v i_max - v i₀) = L * t_max := by
      have hm := hdecom (v i_max - v i₀)
      change v i_max - v i₀ = s i_max • e_par + t_max • e_perp at hm
      rw [hdiff_par, hm]
      exact hdet_mix (s i_max) t_max
    have hdet₂ : det2 (v i₁ - v i₀) (v i_min - v i₀) = L * t_min := by
      have hm := hdecom (v i_min - v i₀)
      change v i_min - v i₀ = s i_min • e_par + t_min • e_perp at hm
      rw [hdiff_par, hm]
      exact hdet_mix (s i_min) t_min
    have harea₁ : OMA.S_mo_86876.area Δ₁ = L * t_max * OMA.S_mo_86876.area unitTri := by
      rw [area_tri, hdet₁, abs_of_nonneg (mul_nonneg hL_pos.le ht_max_ge)]
    have harea₂ : OMA.S_mo_86876.area Δ₂ = L * (-t_min) * OMA.S_mo_86876.area unitTri := by
      rw [area_tri, hdet₂]
      have hneg : L * t_min ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hL_pos.le ht_min_le
      rw [abs_of_nonpos hneg]
      ring
    have harea_lb : L * (t_max - t_min) * OMA.S_mo_86876.area unitTri ≤
        OMA.S_mo_86876.area (convexHull ℝ (Set.range w)) := by
      calc L * (t_max - t_min) * OMA.S_mo_86876.area unitTri
          = OMA.S_mo_86876.area Δ₁ + OMA.S_mo_86876.area Δ₂ := by rw [harea₁, harea₂]; ring
        _ ≤ OMA.S_mo_86876.area W := harea_sum
    have hnonneg_base : 0 ≤ L * (t_max - t_min) * OMA.S_mo_86876.area unitTri :=
      mul_nonneg (mul_nonneg hL_pos.le (by linarith)) (area_nonneg unitTri)
    linarith

private theorem noncollinear_of_convex {n : ℕ} (v : Fin n → Plane)
    (hv : OMA.S_mo_86876.IsConvexPolygon v) (i j k : Fin n)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    det2 (v j - v i) (v k - v i) ≠ 0 := by
  intro hdet
  let u₁ := v j - v i
  let u₂ := v k - v i
  have hu₁ : u₁ ≠ 0 := sub_ne_zero.mpr (hv.1.ne hij.symm)
  obtain ⟨t, hu₂⟩ : ∃ t : ℝ, u₂ = t • u₁ := by
    by_cases h0 : u₁ 0 = 0
    · have h1 : u₁ 1 ≠ 0 := by
        intro h1
        apply hu₁
        ext r; fin_cases r <;> simp [h0, h1]
      have hdet' : u₁ 0 * u₂ 1 - u₂ 0 * u₁ 1 = 0 := hdet
      rw [h0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hdet'
      have hu₂0 : u₂ 0 = 0 := hdet'.resolve_right h1
      refine ⟨u₂ 1 / u₁ 1, ?_⟩
      ext r; fin_cases r <;> simp [h0, hu₂0, div_mul_cancel₀ _ h1]
    · refine ⟨u₂ 0 / u₁ 0, ?_⟩
      ext r; fin_cases r
      · simp [div_mul_cancel₀ _ h0]
      · have hdet' : u₁ 0 * u₂ 1 - u₂ 0 * u₁ 1 = 0 := hdet
        simp only [PiLp.smul_apply, smul_eq_mul]
        calc u₂ 1 = (u₁ 0 * u₂ 1) / u₁ 0 := by rw [mul_div_cancel_left₀ _ h0]
          _ = (u₂ 0 * u₁ 1) / u₁ 0 := by congr 1; linarith
          _ = u₂ 0 / u₁ 0 * u₁ 1 := by ring
  by_cases ht0 : t ≤ 0
  · apply hv.2 i
    have hdenom : 0 < 1 - t := by linarith
    have hne : 1 - t ≠ 0 := ne_of_gt hdenom
    have hEq : v i = (1 / (1 - t)) • v k + ((-t) / (1 - t)) • v j := by
      have hvk : v k - v i = t • (v j - v i) := hu₂
      ext m
      have hm := congr_arg (fun z : Plane => z m) hvk
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply] at hm ⊢
      field_simp [hne]
      linarith
    rw [hEq]
    refine convexHull_mono ?_ (mem_convexHull_two (p₀ := v k) (p₁ := v j)
      (div_nonneg zero_le_one hdenom.le) (div_nonneg (by linarith) hdenom.le)
      (by field_simp [hne]; ring))
    intro z hz
    rcases hz with hz | hz <;> rw [hz]
    · exact ⟨k, hik.symm, rfl⟩
    · exact ⟨j, hij.symm, rfl⟩
  · push Not at ht0
    by_cases ht1 : t ≤ 1
    · apply hv.2 k
      have hEq : v k = (1 - t) • v i + t • v j := by
        have hvk : v k - v i = t • (v j - v i) := hu₂
        ext m
        have hm := congr_arg (fun z : Plane => z m) hvk
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply] at hm ⊢
        linarith
      rw [hEq]
      refine convexHull_mono ?_ (mem_convexHull_two (p₀ := v i) (p₁ := v j)
        (by linarith) ht0.le (by ring))
      intro z hz
      rcases hz with hz | hz <;> rw [hz]
      · exact ⟨i, hik, rfl⟩
      · exact ⟨j, hjk, rfl⟩
    · push Not at ht1
      apply hv.2 j
      have ht_ne : t ≠ 0 := ne_of_gt ht0
      have hEq : v j = ((t - 1) / t) • v i + (1 / t) • v k := by
        have hvk : v k - v i = t • (v j - v i) := hu₂
        ext m
        have hm := congr_arg (fun z : Plane => z m) hvk
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply] at hm ⊢
        field_simp [ht_ne]
        linarith
      rw [hEq]
      refine convexHull_mono ?_ (mem_convexHull_two (p₀ := v i) (p₁ := v k)
        (div_nonneg (by linarith) ht0.le) (div_nonneg zero_le_one ht0.le)
        (by field_simp [ht_ne]; ring))
      intro z hz
      rcases hz with hz | hz <;> rw [hz]
      · exact ⟨i, hij, rfl⟩
      · exact ⟨k, hjk.symm, rfl⟩

private theorem cramer2 (u₁ u₂ w : Plane) (hdet : det2 u₁ u₂ ≠ 0) :
    w = (det2 w u₂ / det2 u₁ u₂) • u₁ + (det2 u₁ w / det2 u₁ u₂) • u₂ := by
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet]
  by_cases hi : i = 0
  · subst hi; simp only [det2]; ring
  · have hi1 : i = 1 := by fin_cases i <;> simp_all
    subst hi1; simp only [det2]; ring

private theorem quad_diag_coords (v : Fin 4 → Plane) (hv : OMA.S_mo_86876.IsConvexPolygon v) :
    ∃ A B C D : Plane,
      ({A, B, C, D} : Set Plane) = Set.range v ∧
      ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ 1 < x + y ∧ C - A = x • (B - A) + y • (D - A) := by
  have h012 := noncollinear_of_convex v hv 0 1 2 (by decide) (by decide) (by decide)
  have h023 := noncollinear_of_convex v hv 0 2 3 (by decide) (by decide) (by decide)
  have h013 := noncollinear_of_convex v hv 0 1 3 (by decide) (by decide) (by decide)
  have h123 := noncollinear_of_convex v hv 1 2 3 (by decide) (by decide) (by decide)
  let a := det2 (v 3 - v 0) (v 2 - v 0) / det2 (v 1 - v 0) (v 2 - v 0)
  let b := det2 (v 1 - v 0) (v 3 - v 0) / det2 (v 1 - v 0) (v 2 - v 0)
  let c := 1 - a - b
  have hv3 : v 3 - v 0 = a • (v 1 - v 0) + b • (v 2 - v 0) :=
    cramer2 (v 1 - v 0) (v 2 - v 0) (v 3 - v 0) h012
  have hv3_comb : v 3 = c • v 0 + a • v 1 + b • v 2 := by
    ext i
    have hm := congr_arg (fun z : Plane => z i) hv3
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hm ⊢
    dsimp [c]
    linarith
  have ha0 : a ≠ 0 := by
    intro ha
    apply h023
    have hdet : det2 (v 2 - v 0) (v 3 - v 0) = det2 (v 2 - v 0) (a • (v 1 - v 0) + b • (v 2 - v 0)) := by
      rw [← hv3]
    rw [hdet, ha, zero_smul, zero_add, det2_smul_right, det2_self, mul_zero]
  have hb0 : b ≠ 0 := by
    intro hb
    apply h013
    have hdet : det2 (v 1 - v 0) (v 3 - v 0) = det2 (v 1 - v 0) (a • (v 1 - v 0) + b • (v 2 - v 0)) := by
      rw [← hv3]
    rw [hdet, hb, zero_smul, add_zero, det2_smul_right, det2_self, mul_zero]
  have hc0 : c ≠ 0 := by
    intro hc
    apply h123
    have hv31 : v 3 - v 1 = b • (v 2 - v 1) := by
      ext i
      have hm := congr_arg (fun z : Plane => z i) hv3_comb
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply] at hm ⊢
      dsimp [c] at hm hc
      rw [hc, zero_mul, zero_add] at hm
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq] at hm
      linarith
    rw [hv31, det2_smul_right, det2_self, mul_zero]
  have hrng : ∀ p q r s : Fin 4, ({p, q, r, s} : Set (Fin 4)) = Set.univ →
      ({v p, v q, v r, v s} : Set Plane) = Set.range v := by
    intro p q r s hpqrs
    ext z
    constructor
    · intro hz
      rcases hz with hz | hz | hz | hz <;> rw [hz] <;> exact Set.mem_range_self _
    · rintro ⟨i, rfl⟩
      have hi : i ∈ ({p, q, r, s} : Set (Fin 4)) := hpqrs ▸ Set.mem_univ i
      rcases hi with hi | hi | hi | hi <;> rw [hi] <;> simp
  rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos <;>
  rcases lt_or_gt_of_ne hb0 with hb_neg | hb_pos <;>
  rcases lt_or_gt_of_ne hc0 with hc_neg | hc_pos
  · exfalso; dsimp [c] at hc_neg; linarith
  · exfalso
    apply hv.2 0
    have hv0_eq : v 0 = (1 / c) • v 3 + (-a / c) • v 1 + (-b / c) • v 2 := by
      ext i
      have hm := congr_arg (fun z : Plane => z i) hv3_comb
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hm ⊢
      field_simp [hc0]
      linarith
    have hsum : 1 / c + -a / c + -b / c = 1 := by
      rw [← add_div, ← add_div]
      have hnum : 1 + -a + -b = c := by dsimp [c]; ring
      rw [hnum, div_self hc0]
    rw [hv0_eq]
    refine convexHull_mono ?_ (mem_convexHull_three (p₀ := v 3) (p₁ := v 1) (p₂ := v 2)
      (div_nonneg zero_le_one hc_pos.le) (div_nonneg (by linarith) hc_pos.le)
      (div_nonneg (by linarith) hc_pos.le) hsum)
    intro z hz
    rcases hz with hz | hz | hz <;> rw [hz] <;> exact ⟨_, by decide, rfl⟩
  · exfalso
    apply hv.2 2
    have hv2_eq : v 2 = (1 / b) • v 3 + (-c / b) • v 0 + (-a / b) • v 1 := by
      ext i
      have hm := congr_arg (fun z : Plane => z i) hv3_comb
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hm ⊢
      field_simp [hb0]
      linarith
    have hsum : 1 / b + -c / b + -a / b = 1 := by
      rw [← add_div, ← add_div]
      have hnum : 1 + -c + -a = b := by dsimp [c]; ring
      rw [hnum, div_self hb0]
    rw [hv2_eq]
    refine convexHull_mono ?_ (mem_convexHull_three (p₀ := v 3) (p₁ := v 0) (p₂ := v 1)
      (div_nonneg zero_le_one hb_pos.le) (div_nonneg (by linarith) hb_pos.le)
      (div_nonneg (by linarith) hb_pos.le) hsum)
    intro z hz
    rcases hz with hz | hz | hz <;> rw [hz] <;> exact ⟨_, by decide, rfl⟩
  · refine ⟨v 1, v 0, v 3, v 2, hrng 1 0 3 2 (by ext i; fin_cases i <;> simp),
      c, b, hc_pos, hb_pos, by dsimp [c]; linarith, ?_⟩
    ext i
    have hm := congr_arg (fun z : Plane => z i) hv3_comb
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hm ⊢
    dsimp [c] at hm ⊢
    linarith
  · exfalso
    apply hv.2 1
    have hv1_eq : v 1 = (1 / a) • v 3 + (-c / a) • v 0 + (-b / a) • v 2 := by
      ext i
      have hm := congr_arg (fun z : Plane => z i) hv3_comb
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hm ⊢
      field_simp [ha0]
      linarith
    have hsum : 1 / a + -c / a + -b / a = 1 := by
      rw [← add_div, ← add_div]
      have hnum : 1 + -c + -b = a := by dsimp [c]; ring
      rw [hnum, div_self ha0]
    rw [hv1_eq]
    refine convexHull_mono ?_ (mem_convexHull_three (p₀ := v 3) (p₁ := v 0) (p₂ := v 2)
      (div_nonneg zero_le_one ha_pos.le) (div_nonneg (by linarith) ha_pos.le)
      (div_nonneg (by linarith) ha_pos.le) hsum)
    intro z hz
    rcases hz with hz | hz | hz <;> rw [hz] <;> exact ⟨_, by decide, rfl⟩
  · refine ⟨v 2, v 0, v 3, v 1, hrng 2 0 3 1 (by ext i; fin_cases i <;> simp),
      c, a, hc_pos, ha_pos, by dsimp [c]; linarith, ?_⟩
    ext i
    have hm := congr_arg (fun z : Plane => z i) hv3_comb
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hm ⊢
    dsimp [c] at hm ⊢
    linarith
  · refine ⟨v 0, v 1, v 3, v 2, hrng 0 1 3 2 (by ext i; fin_cases i <;> simp),
      a, b, ha_pos, hb_pos, by dsimp [c] at hc_neg; linarith, hv3⟩
  · exfalso
    apply hv.2 3
    rw [hv3_comb]
    refine convexHull_mono ?_ (mem_convexHull_three (p₀ := v 0) (p₁ := v 1) (p₂ := v 2)
      hc_pos.le ha_pos.le hb_pos.le (by dsimp [c]; ring))
    intro z hz
    rcases hz with hz | hz | hz <;> rw [hz] <;> exact ⟨_, by decide, rfl⟩

private theorem range_vec3 (p₀ p₁ p₂ : Plane) : Set.range ![p₀, p₁, p₂] = {p₀, p₁, p₂} := by
  ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · intro hz
    rcases hz with hz | hz | hz <;> rw [hz]
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

private theorem cone_tri_cover (A B C D : Plane) (x y : ℝ)
    (hx_pos : 0 < x) (hy_pos : 0 < y) (hs_gt : 1 < x + y) (hs2 : x + y ≤ 2)
    (hC_rel : C - A = x • (B - A) + y • (D - A)) :
    convexHull ℝ ({A, B, C, D} : Set Plane) ⊆
        convexHull ℝ (Set.range ![A, A + (x + y) • (B - A), A + (x + y) • (D - A)]) ∧
    OMA.S_mo_86876.area
        (convexHull ℝ (Set.range ![A, A + (x + y) • (B - A), A + (x + y) • (D - A)])) ≤
      4 * OMA.S_mo_86876.area (convexHull ℝ (Set.range ![A, B, D])) := by
  have hs_pos : 0 < x + y := by linarith
  have hs_ne : x + y ≠ 0 := ne_of_gt hs_pos
  constructor
  · apply convexHull_min _ (convex_convexHull _ _)
    rw [range_vec3]
    intro z hz
    rcases hz with hz | hz | hz | hz <;> rw [hz]
    · exact subset_convexHull ℝ _ (Set.mem_insert A _)
    · have hB_eq : (1 - 1 / (x + y)) • A + (1 / (x + y)) • (A + (x + y) • (B - A)) +
          (0 : ℝ) • (A + (x + y) • (D - A)) = B := by
        rw [zero_smul, add_zero, smul_add, smul_smul, one_div_mul_cancel hs_ne, one_smul,
          ← add_assoc, ← add_smul, sub_add_cancel, one_smul, add_sub_cancel]
      have hB_mem := mem_convexHull_three
        (p₀ := A) (p₁ := A + (x + y) • (B - A)) (p₂ := A + (x + y) • (D - A))
        (a := 1 - 1 / (x + y)) (b := 1 / (x + y)) (c := 0)
        (sub_nonneg.mpr ((div_le_one hs_pos).mpr hs_gt.le))
        (div_nonneg zero_le_one hs_pos.le) le_rfl (by ring)
      rwa [hB_eq] at hB_mem
    · have hxs : (x / (x + y)) * (x + y) = x := div_mul_cancel₀ x hs_ne
      have hys : (y / (x + y)) * (x + y) = y := div_mul_cancel₀ y hs_ne
      have hxy : x / (x + y) + y / (x + y) = 1 := by rw [← add_div, div_self hs_ne]
      have hC_eq : (0 : ℝ) • A + (x / (x + y)) • (A + (x + y) • (B - A)) +
          (y / (x + y)) • (A + (x + y) • (D - A)) = C := by
        calc (0 : ℝ) • A + (x / (x + y)) • (A + (x + y) • (B - A)) +
              (y / (x + y)) • (A + (x + y) • (D - A))
            = (x / (x + y) + y / (x + y)) • A + ((x / (x + y)) * (x + y)) • (B - A) +
                ((y / (x + y)) * (x + y)) • (D - A) := by
                simp only [zero_smul, zero_add, smul_add, smul_smul]; module
          _ = A + (x • (B - A) + y • (D - A)) := by rw [hxy, one_smul, hxs, hys, add_assoc]
          _ = A + (C - A) := by rw [hC_rel]
          _ = C := add_sub_cancel A C
      have hC_mem := mem_convexHull_three
        (p₀ := A) (p₁ := A + (x + y) • (B - A)) (p₂ := A + (x + y) • (D - A))
        le_rfl (div_nonneg hx_pos.le hs_pos.le) (div_nonneg hy_pos.le hs_pos.le)
        (by rw [zero_add]; exact hxy)
      rwa [hC_eq] at hC_mem
    · have hD_eq : (1 - 1 / (x + y)) • A + (0 : ℝ) • (A + (x + y) • (B - A)) +
          (1 / (x + y)) • (A + (x + y) • (D - A)) = D := by
        rw [zero_smul, add_zero, smul_add, smul_smul, one_div_mul_cancel hs_ne, one_smul,
          ← add_assoc, ← add_smul, sub_add_cancel, one_smul, add_sub_cancel]
      have hD_mem := mem_convexHull_three
        (p₀ := A) (p₁ := A + (x + y) • (B - A)) (p₂ := A + (x + y) • (D - A))
        (a := 1 - 1 / (x + y)) (b := 0) (c := 1 / (x + y))
        (sub_nonneg.mpr ((div_le_one hs_pos).mpr hs_gt.le))
        le_rfl (div_nonneg zero_le_one hs_pos.le) (by ring)
      rwa [hD_eq] at hD_mem
  · rw [range_vec3, range_vec3, area_tri, area_tri]
    have hs1 : (A + (x + y) • (B - A)) - A = (x + y) • (B - A) := add_sub_cancel_left A _
    have hs2' : (A + (x + y) • (D - A)) - A = (x + y) • (D - A) := add_sub_cancel_left A _
    rw [hs1, hs2', det2_smul_left, det2_smul_right, abs_mul, abs_mul, abs_of_pos hs_pos]
    have hss : (x + y) * (x + y) ≤ 4 := by nlinarith
    have htri_nn : 0 ≤ |det2 (B - A) (D - A)| * OMA.S_mo_86876.area unitTri :=
      mul_nonneg (abs_nonneg _) (area_nonneg unitTri)
    calc (x + y) * ((x + y) * |det2 (B - A) (D - A)|) * OMA.S_mo_86876.area unitTri
        = ((x + y) * (x + y)) * (|det2 (B - A) (D - A)| * OMA.S_mo_86876.area unitTri) := by ring
      _ ≤ 4 * (|det2 (B - A) (D - A)| * OMA.S_mo_86876.area unitTri) :=
          mul_le_mul_of_nonneg_right hss htri_nn

private theorem solve_four (v : Fin 4 → Plane) (hv : OMA.S_mo_86876.IsConvexPolygon v) :
    ∃ u w : Fin 3 → Plane,
      convexHull ℝ (Set.range v) ⊆ convexHull ℝ (Set.range u) ∧
      Set.range w ⊆ convexHull ℝ (Set.range v) ∧
      OMA.S_mo_86876.area (convexHull ℝ (Set.range u)) ≤
        4 * OMA.S_mo_86876.area (convexHull ℝ (Set.range w)) := by
  obtain ⟨A, B, C, D, hrng, x, y, hx_pos, hy_pos, hs_gt, hC_rel⟩ := quad_diag_coords v hv
  let s := x + y
  have hA_mem : A ∈ Set.range v := hrng ▸ by simp
  have hB_mem : B ∈ Set.range v := hrng ▸ by simp
  have hC_mem : C ∈ Set.range v := hrng ▸ by simp
  have hD_mem : D ∈ Set.range v := hrng ▸ by simp
  by_cases hs2 : s ≤ 2
  · obtain ⟨hcov, harea⟩ := cone_tri_cover A B C D x y hx_pos hy_pos hs_gt hs2 hC_rel
    refine ⟨_, ![A, B, D], ?_, ?_, harea⟩
    · rw [← hrng]; exact hcov
    · rw [range_vec3]
      intro z hz
      rcases hz with hz | hz | hz <;> rw [hz]
      · exact subset_convexHull ℝ _ hA_mem
      · exact subset_convexHull ℝ _ hB_mem
      · exact subset_convexHull ℝ _ hD_mem
  · push Not at hs2
    have hsm1_pos : 0 < s - 1 := by linarith
    have hsm1_ne : s - 1 ≠ 0 := ne_of_gt hsm1_pos
    let x' := x / (s - 1)
    let y' := y / (s - 1)
    have hx' : 0 < x' := div_pos hx_pos hsm1_pos
    have hy' : 0 < y' := div_pos hy_pos hsm1_pos
    have hsum' : x' + y' = s / (s - 1) := by dsimp [x', y', s]; rw [add_div]
    have hs'_gt : 1 < x' + y' := by rw [hsum']; exact (one_lt_div hsm1_pos).mpr (by linarith)
    have hs'_le2 : x' + y' ≤ 2 := by rw [hsum']; exact (div_le_iff₀ hsm1_pos).mpr (by linarith)
    have hid : x • (B - C) + y • (D - C) = (s - 1) • (A - C) := by
      calc x • (B - C) + y • (D - C)
          = (x • (B - A) + y • (D - A)) - (x + y) • (C - A) := by module
        _ = (C - A) - s • (C - A) := by rw [← hC_rel]
        _ = (s - 1) • (A - C) := by dsimp [s]; module
    have hA_rel : A - C = x' • (B - C) + y' • (D - C) := by
      dsimp [x', y']
      symm
      calc (x / (s - 1)) • (B - C) + (y / (s - 1)) • (D - C)
          = (1 / (s - 1)) • (x • (B - C) + y • (D - C)) := by
              simp only [div_eq_mul_inv, smul_add, smul_smul]; module
        _ = (1 / (s - 1)) • ((s - 1) • (A - C)) := by rw [hid]
        _ = ((1 / (s - 1)) * (s - 1)) • (A - C) := by rw [smul_smul]
        _ = A - C := by rw [one_div_mul_cancel hsm1_ne, one_smul]
    obtain ⟨hcov, harea⟩ := cone_tri_cover C B A D x' y' hx' hy' hs'_gt hs'_le2 hA_rel
    refine ⟨_, ![C, B, D], ?_, ?_, harea⟩
    · rw [← hrng]
      have hperm : ({A, B, C, D} : Set Plane) = {C, B, A, D} := by
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [hperm]
      exact hcov
    · rw [range_vec3]
      intro z hz
      rcases hz with hz | hz | hz <;> rw [hz]
      · exact subset_convexHull ℝ _ hC_mem
      · exact subset_convexHull ℝ _ hB_mem
      · exact subset_convexHull ℝ _ hD_mem

theorem main : ∀ n : ℕ, 4 ≤ n → ∀ v : Fin n → Plane, OMA.S_mo_86876.IsConvexPolygon v →
    ∃ u w : Fin (n - 1) → Plane,
      convexHull ℝ (Set.range v) ⊆ convexHull ℝ (Set.range u) ∧
      Set.range w ⊆ convexHull ℝ (Set.range v) ∧
      OMA.S_mo_86876.area (convexHull ℝ (Set.range u)) ≤
        4 * OMA.S_mo_86876.area (convexHull ℝ (Set.range w)) := by
  intro n hn v hv
  by_cases hn4 : n = 4
  · subst hn4
    exact solve_four v hv
  · exact solve_ge_five (by omega) v hv

end OMA.Proof_mo_86876

theorem OMA.solution : type_of% @OMA.S_mo_86876.main := OMA.Proof_mo_86876.main
