import OMAStatements.S_mo_450249

-- Problem: More on shadows of 3D convex bodies (mo-450249)
-- Credit: @zebramaster

namespace OMA.Mo450249Disproof

open OMA.S_mo_450249
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace BigOperators

noncomputable section

/-! ### Section 1: Smooth constant-width convex body `K ⊆ ℝ³` that is not a ball -/

def eps : ℝ := 1 / 100

/-- Odd degree-3 Legendre perturbation of the constant support function `1`. -/
def h (v : Space) : ℝ :=
  1 + eps * (5 * (v 0) ^ 3 - 3 * (v 0))

/-- Convex body defined as the intersection of supporting half-spaces for `h`. -/
def K : Set Space :=
  {x : Space | ∀ v : Space, ‖v‖ = 1 → ⟪x, v⟫_ℝ ≤ h v}

def e0 : Space := EuclideanSpace.single 0 1
def e1 : Space := EuclideanSpace.single 1 1

/-- Explicit boundary support point `∇H(v)` at a unit outer normal `v`. -/
def Gamma (v : Space) : Space :=
  (1 - 10 * eps * (v 0) ^ 3) • v + (eps * (15 * (v 0) ^ 2 - 3)) • e0

lemma abs_apply_le_norm (x : Space) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

lemma sq_apply_le_norm_sq (x : Space) (i : Fin 3) : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
  have h1 : |x i| ≤ ‖x‖ := abs_apply_le_norm x i
  have h2 : |x i| ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [abs_nonneg (x i), norm_nonneg x]
  simpa [sq_abs] using h2

lemma inner_e0 (z : Space) : ⟪e0, z⟫_ℝ = z 0 := by
  simp [e0, EuclideanSpace.inner_single_left]

lemma inner_e1 (z : Space) : ⟪e1, z⟫_ℝ = z 1 := by
  simp [e1, EuclideanSpace.inner_single_left]

lemma norm_e0 : ‖e0‖ = 1 := by
  simp [e0]

lemma norm_e1 : ‖e1‖ = 1 := by
  simp [e1]

lemma e0_apply (i : Fin 3) : e0 i = if i = 0 then 1 else 0 := by
  simp [e0]

lemma e1_apply (i : Fin 3) : e1 i = if i = 1 then 1 else 0 := by
  simp [e1]

lemma h_bounds {v : Space} (hv : ‖v‖ = 1) : 1 / 2 ≤ h v ∧ h v ≤ 2 := by
  have hv0 : |v 0| ≤ 1 := by rw [← hv]; exact abs_apply_le_norm v 0
  have h1 : -1 ≤ v 0 := (abs_le.mp hv0).1
  have h2 : v 0 ≤ 1 := (abs_le.mp hv0).2
  have h3 : (v 0) ^ 2 ≤ 1 := by nlinarith
  have h4 : -1 ≤ (v 0) ^ 3 := by nlinarith
  have h5 : (v 0) ^ 3 ≤ 1 := by nlinarith
  dsimp [h, eps]
  constructor <;> nlinarith

lemma inner_Gamma_eq (v z : Space) :
    ⟪Gamma v, z⟫_ℝ = (1 - 10 * eps * (v 0) ^ 3) * ⟪v, z⟫_ℝ + eps * (15 * (v 0) ^ 2 - 3) * z 0 := by
  simp only [Gamma, inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_e0]

lemma inner_Gamma_self {v : Space} (hv : ‖v‖ = 1) : ⟪Gamma v, v⟫_ℝ = h v := by
  rw [inner_Gamma_eq, real_inner_self_eq_norm_sq, hv]
  dsimp [h]
  ring

/-- Strict convexity estimate: `h z - ⟪Γ v, z⟫ ≥ (3/10) ‖z - v‖²` for unit vectors `v, z`. -/
lemma sub_inner_Gamma_ge {v z : Space} (hv : ‖v‖ = 1) (hz : ‖z‖ = 1) :
    (3 / 10 : ℝ) * ‖z - v‖ ^ 2 ≤ h z - ⟪Gamma v, z⟫_ℝ := by
  have hv0 : |v 0| ≤ 1 := by rw [← hv]; exact abs_apply_le_norm v 0
  have hz0 : |z 0| ≤ 1 := by rw [← hz]; exact abs_apply_le_norm z 0
  have hv_lo : -1 ≤ v 0 := (abs_le.mp hv0).1
  have hv_hi : v 0 ≤ 1 := (abs_le.mp hv0).2
  have hz_lo : -1 ≤ z 0 := (abs_le.mp hz0).1
  have hz_hi : z 0 ≤ 1 := (abs_le.mp hz0).2
  have hnorm_sub : ‖z - v‖ ^ 2 = 2 - 2 * ⟪v, z⟫_ℝ := by
    rw [norm_sub_sq_real, hz, hv, real_inner_comm]
    ring
  have hdiff_sq : (z 0 - v 0) ^ 2 ≤ ‖z - v‖ ^ 2 := by
    have h0 := sq_apply_le_norm_sq (z - v) 0
    simpa using h0
  have hident : h z - ⟪Gamma v, z⟫_ℝ =
      (1 - 10 * eps * (v 0) ^ 3) * (1 - ⟪v, z⟫_ℝ) +
        5 * eps * (z 0 - v 0) ^ 2 * (z 0 + 2 * v 0) := by
    rw [inner_Gamma_eq]
    dsimp [h]
    ring
  have hv3_le : (v 0) ^ 3 ≤ 1 := by
    have : (v 0) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hzv_ge : -3 ≤ z 0 + 2 * v 0 := by linarith
  have h1 : (1 - 10 * eps) * (‖z - v‖ ^ 2 / 2) ≤ (1 - 10 * eps * (v 0) ^ 3) * (1 - ⟪v, z⟫_ℝ) := by
    have hnn : 0 ≤ 1 - ⟪v, z⟫_ℝ := by linarith [sq_nonneg ‖z - v‖]
    have hcoeff : 1 - 10 * eps ≤ 1 - 10 * eps * (v 0) ^ 3 := by dsimp [eps]; nlinarith
    have heq : 1 - ⟪v, z⟫_ℝ = ‖z - v‖ ^ 2 / 2 := by linarith
    rw [heq]
    nlinarith
  have h2 : -(15 * eps) * ‖z - v‖ ^ 2 ≤ 5 * eps * (z 0 - v 0) ^ 2 * (z 0 + 2 * v 0) := by
    have hpos : 0 ≤ (z 0 - v 0) ^ 2 := sq_nonneg _
    have h3 : -(15 * eps) * (z 0 - v 0) ^ 2 ≤ 5 * eps * (z 0 - v 0) ^ 2 * (z 0 + 2 * v 0) := by
      dsimp [eps]; nlinarith
    have h4 : -(15 * eps) * ‖z - v‖ ^ 2 ≤ -(15 * eps) * (z 0 - v 0) ^ 2 := by
      dsimp [eps]; nlinarith
    linarith
  rw [hident]
  dsimp [eps] at h1 h2 ⊢
  linarith

lemma Gamma_mem_K {v : Space} (hv : ‖v‖ = 1) : Gamma v ∈ K := by
  intro z hz
  have hge := sub_inner_Gamma_ge hv hz
  have hnn : 0 ≤ (3 / 10 : ℝ) * ‖z - v‖ ^ 2 := by positivity
  linarith

lemma Gamma_support_eq_iff {v z : Space} (hv : ‖v‖ = 1) (hz : ‖z‖ = 1) :
    ⟪Gamma v, z⟫_ℝ = h z ↔ z = v := by
  constructor
  · intro heq
    have hge := sub_inner_Gamma_ge hv hz
    rw [heq, sub_self] at hge
    have h0 : ‖z - v‖ = 0 := by nlinarith [norm_nonneg (z - v)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  · rintro rfl
    exact inner_Gamma_self hv

lemma K_convex : Convex ℝ K := by
  intro x hx y hy a b ha hb hab v hv
  have h1 := hx v hv
  have h2 := hy v hv
  rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
  calc
    a * ⟪x, v⟫_ℝ + b * ⟪y, v⟫_ℝ ≤ a * h v + b * h v :=
      add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    _ = h v := by rw [← add_mul, hab, one_mul]

lemma K_closed : IsClosed K := by
  have hK : K = ⋂ (v : Space) (_ : ‖v‖ = 1), {x : Space | ⟪x, v⟫_ℝ ≤ h v} := by
    ext x; simp [K]
  rw [hK]
  refine isClosed_iInter fun v => isClosed_iInter fun _ => ?_
  exact isClosed_le (continuous_id.inner continuous_const) continuous_const

lemma K_subset_closedBall : K ⊆ Metric.closedBall 0 2 := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases hx0 : x = 0
  · subst hx0; norm_num
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let v : Space := ‖x‖⁻¹ • x
    have hv : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hle := hx v hv
    have hxv : ⟪x, v⟫_ℝ = ‖x‖ := by
      dsimp [v]
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hpos.ne']
    have hb := (h_bounds hv).2
    linarith

lemma K_compact : IsCompact K :=
  (isCompact_closedBall (0 : Space) 2).of_isClosed_subset K_closed K_subset_closedBall

lemma ball_subset_K : Metric.ball (0 : Space) (1 / 2) ⊆ K := by
  intro x hx v hv
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hcs : ⟪x, v⟫_ℝ ≤ ‖x‖ * ‖v‖ := real_inner_le_norm x v
  rw [hv, mul_one] at hcs
  linarith [(h_bounds hv).1]

lemma K_interior_nonempty : (interior K).Nonempty :=
  ⟨0, interior_mono ball_subset_K (by rw [Metric.isOpen_ball.interior_eq]; simp)⟩

lemma K_not_closedBall : ¬ ∃ (x : Space) (r : ℝ), K = Metric.closedBall x r := by
  rintro ⟨x, r, hKr⟩
  have h0K : (0 : Space) ∈ K := ball_subset_K (by simp)
  have hr_nonneg : 0 ≤ r := by
    rw [hKr, Metric.mem_closedBall] at h0K
    exact le_trans dist_nonneg h0K
  have hplus : x + r • e0 ∈ K := by
    rw [hKr, Metric.mem_closedBall, dist_eq_norm]
    simp [norm_smul, norm_e0, abs_of_nonneg hr_nonneg]
  have hminus : x - r • e0 ∈ K := by
    rw [hKr, Metric.mem_closedBall, dist_eq_norm]
    simp [norm_smul, norm_e0, abs_of_nonneg hr_nonneg]
  have h1 : x 0 + r ≤ 1 + 2 * eps := by
    have := hplus e0 norm_e0
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_comm, inner_e0,
      real_inner_self_eq_norm_sq, norm_e0] at this
    dsimp [h] at this
    simp [e0_apply] at this
    linarith
  have h2 : -x 0 + r ≤ 1 - 2 * eps := by
    have hne : ‖-e0‖ = 1 := by simp [norm_e0]
    have := hminus (-e0) hne
    rw [inner_neg_right, inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_comm,
      inner_e0, real_inner_self_eq_norm_sq, norm_e0] at this
    dsimp [h] at this
    simp [e0_apply] at this
    linarith
  have hp1 : Gamma e0 ∈ Metric.closedBall x r := hKr ▸ Gamma_mem_K norm_e0
  have hp2 : Gamma (-e0) ∈ Metric.closedBall x r := hKr ▸ Gamma_mem_K (by simp [norm_e0])
  have hp1_val : (Gamma e0) 0 = 1 + 2 * eps := by simp [Gamma, e0_apply]; ring
  have hp2_val : (Gamma (-e0)) 0 = -1 + 2 * eps := by simp [Gamma, e0_apply]; ring
  have hdist1 : |Gamma e0 0 - x 0| ≤ r := by
    have := abs_apply_le_norm (Gamma e0 - x) 0
    rw [Metric.mem_closedBall, dist_eq_norm] at hp1
    simpa using this.trans hp1
  have hdist2 : |Gamma (-e0) 0 - x 0| ≤ r := by
    have := abs_apply_le_norm (Gamma (-e0) - x) 0
    rw [Metric.mem_closedBall, dist_eq_norm] at hp2
    simpa using this.trans hp2
  rw [hp1_val] at hdist1
  rw [hp2_val] at hdist2
  have hr_eq : r = 1 := by linarith [(abs_le.mp hdist1).2, (abs_le.mp hdist2).1]
  have hx0_eq : x 0 = 2 * eps := by linarith
  have hq1 : Gamma e1 ∈ Metric.closedBall x 1 := by rw [← hr_eq, ← hKr]; exact Gamma_mem_K norm_e1
  have hq2 : Gamma (-e1) ∈ Metric.closedBall x 1 := by
    rw [← hr_eq, ← hKr]; exact Gamma_mem_K (by simp [norm_e1])
  rw [Metric.mem_closedBall, dist_eq_norm] at hq1 hq2
  have hq1_sq : ‖Gamma e1 - x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (Gamma e1 - x)]
  have hq2_sq : ‖Gamma (-e1) - x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (Gamma (-e1) - x)]
  have hsum1 : ((Gamma e1 - x) 0) ^ 2 + ((Gamma e1 - x) 1) ^ 2 ≤ ‖Gamma e1 - x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg ((Gamma e1 - x) 2)]
  have hsum2 : ((Gamma (-e1) - x) 0) ^ 2 + ((Gamma (-e1) - x) 1) ^ 2 ≤ ‖Gamma (-e1) - x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg ((Gamma (-e1) - x) 2)]
  have hq1_0 : (Gamma e1) 0 = -3 * eps := by simp [Gamma, e0_apply, e1_apply]; ring
  have hq1_1 : (Gamma e1) 1 = 1 := by simp [Gamma, e0_apply, e1_apply]
  have hq2_0 : (Gamma (-e1)) 0 = -3 * eps := by simp [Gamma, e0_apply, e1_apply]; ring
  have hq2_1 : (Gamma (-e1)) 1 = -1 := by simp [Gamma, e0_apply, e1_apply]
  simp only [PiLp.sub_apply, hq1_0, hq1_1, hq2_0, hq2_1, hx0_eq] at hsum1 hsum2
  dsimp [eps] at hsum1 hsum2
  nlinarith

/-! ### Section 2: Orthonormal frame on `u⊥` and 2D shadow geometry -/

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def cross3 (a b : Space) : Space :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

lemma inner_space_eq (a b : Space) :
    ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

lemma norm_sq_space_eq (a : Space) :
    ‖a‖ ^ 2 = (a 0) ^ 2 + (a 1) ^ 2 + (a 2) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_space_eq]
  ring

lemma inner_plane_eq (p q : Plane) :
    ⟪p, q⟫_ℝ = p 0 * q 0 + p 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- Orthonormal frame `(u, e₁, e₂)` in `ℝ³`. -/
structure OrthoFrame (u : Space) where
  e₁ : Space
  e₂ : Space
  hu : ‖u‖ = 1
  he₁ : ‖e₁‖ = 1
  he₂ : ‖e₂‖ = 1
  hue₁ : ⟪u, e₁⟫_ℝ = 0
  hue₂ : ⟪u, e₂⟫_ℝ = 0
  he₁₂ : ⟪e₁, e₂⟫_ℝ = 0
  hdecomp : ∀ x : Space, x = ⟪x, u⟫_ℝ • u + ⟪x, e₁⟫_ℝ • e₁ + ⟪x, e₂⟫_ℝ • e₂

/-- Construct an explicit orthonormal frame `(u, e₁, e₂)` for any unit `u : Space`. -/
lemma exists_orthoFrame {u : Space} (hu : ‖u‖ = 1) : Nonempty (OrthoFrame u) := by
  have hex_w : ∃ w : Space, ⟪u, w⟫_ℝ = 0 ∧ w ≠ 0 := by
    by_cases h0 : (u 0) ^ 2 < 1
    · refine ⟨e0 - (u 0) • u, ?_, ?_⟩
      · rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, real_inner_comm, inner_e0]
        ring
      · intro hzero
        have hval := congrArg (fun z : Space => z 0) hzero
        simp [e0_apply] at hval
        nlinarith
    · refine ⟨e1 - (u 1) • u, ?_, ?_⟩
      · rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, real_inner_comm, inner_e1]
        ring
      · intro hzero
        have hval := congrArg (fun z : Space => z 1) hzero
        simp [e1_apply] at hval
        have hsum : (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 = 1 := by
          rw [← norm_sq_space_eq, hu]; norm_num
        nlinarith [sq_nonneg (u 2)]
  obtain ⟨w, huw, hwne⟩ := hex_w
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hwne
  let e₁ : Space := ‖w‖⁻¹ • w
  have he₁ : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwpos), inv_mul_cancel₀ hwpos.ne']
  have hue₁ : ⟪u, e₁⟫_ℝ = 0 := by simp [e₁, inner_smul_right, huw]
  let e₂ : Space := cross3 u e₁
  have h1u : (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 = 1 := by rw [← norm_sq_space_eq, hu]; norm_num
  have h1e₁ : (e₁ 0) ^ 2 + (e₁ 1) ^ 2 + (e₁ 2) ^ 2 = 1 := by rw [← norm_sq_space_eq, he₁]; norm_num
  have hdot : u 0 * e₁ 0 + u 1 * e₁ 1 + u 2 * e₁ 2 = 0 := by rwa [inner_space_eq] at hue₁
  have he₂_sq : ‖e₂‖ ^ 2 = 1 := by
    rw [norm_sq_space_eq]
    dsimp [e₂, cross3]
    have hlag :
        (u 1 * e₁ 2 - u 2 * e₁ 1) ^ 2 + (u 2 * e₁ 0 - u 0 * e₁ 2) ^ 2 + (u 0 * e₁ 1 - u 1 * e₁ 0) ^ 2 =
        ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2) * ((e₁ 0) ^ 2 + (e₁ 1) ^ 2 + (e₁ 2) ^ 2) -
        (u 0 * e₁ 0 + u 1 * e₁ 1 + u 2 * e₁ 2) ^ 2 := by ring
    rw [hlag, h1u, h1e₁, hdot]
    norm_num
  have he₂ : ‖e₂‖ = 1 := by nlinarith [norm_nonneg e₂]
  have hue₂ : ⟪u, e₂⟫_ℝ = 0 := by rw [inner_space_eq]; dsimp [e₂, cross3]; ring
  have he₁e₂ : ⟪e₁, e₂⟫_ℝ = 0 := by rw [inner_space_eq]; dsimp [e₂, cross3]; ring
  -- Direct orthogonal matrix identity Mᵀ M = I₃ for rows (u, e₁, u × e₁)
  have h00 : u 0 ^ 2 + e₁ 0 ^ 2 + e₂ 0 ^ 2 = 1 := by
    dsimp [e₂, cross3]
    linear_combination (e₁ 1 ^ 2 + e₁ 2 ^ 2) * h1u + (1 - u 0 ^ 2) * h1e₁ -
      (u 1 * e₁ 1 + u 2 * e₁ 2 - u 0 * e₁ 0) * hdot
  have h11 : u 1 ^ 2 + e₁ 1 ^ 2 + e₂ 1 ^ 2 = 1 := by
    dsimp [e₂, cross3]
    linear_combination (e₁ 0 ^ 2 + e₁ 2 ^ 2) * h1u + (1 - u 1 ^ 2) * h1e₁ -
      (u 0 * e₁ 0 + u 2 * e₁ 2 - u 1 * e₁ 1) * hdot
  have h22 : u 2 ^ 2 + e₁ 2 ^ 2 + e₂ 2 ^ 2 = 1 := by
    dsimp [e₂, cross3]
    linear_combination (e₁ 0 ^ 2 + e₁ 1 ^ 2) * h1u + (1 - u 2 ^ 2) * h1e₁ -
      (u 0 * e₁ 0 + u 1 * e₁ 1 - u 2 * e₁ 2) * hdot
  have h01 : u 0 * u 1 + e₁ 0 * e₁ 1 + e₂ 0 * e₂ 1 = 0 := by
    dsimp [e₂, cross3]
    linear_combination -(e₁ 0 * e₁ 1) * h1u - (u 0 * u 1) * h1e₁ +
      (u 1 * e₁ 0 + u 0 * e₁ 1) * hdot
  have h02 : u 0 * u 2 + e₁ 0 * e₁ 2 + e₂ 0 * e₂ 2 = 0 := by
    dsimp [e₂, cross3]
    linear_combination -(e₁ 0 * e₁ 2) * h1u - (u 0 * u 2) * h1e₁ +
      (u 2 * e₁ 0 + u 0 * e₁ 2) * hdot
  have h12 : u 1 * u 2 + e₁ 1 * e₁ 2 + e₂ 1 * e₂ 2 = 0 := by
    dsimp [e₂, cross3]
    linear_combination -(e₁ 1 * e₁ 2) * h1u - (u 1 * u 2) * h1e₁ +
      (u 2 * e₁ 1 + u 1 * e₁ 2) * hdot
  refine ⟨⟨e₁, e₂, hu, he₁, he₂, hue₁, hue₂, he₁e₂, fun x => ?_⟩⟩
  ext i
  match i with
  | 0 =>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_space_eq]
    linear_combination -x 0 * h00 - x 1 * h01 - x 2 * h02
  | 1 =>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_space_eq]
    linear_combination -x 0 * h01 - x 1 * h11 - x 2 * h12
  | 2 =>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_space_eq]
    linear_combination -x 0 * h02 - x 1 * h12 - x 2 * h22

/-- Helper: every unit vector in `ℝ²` is `(cos θ, sin θ)` for some `θ ∈ [0, 2π)`. -/
lemma exists_angle_of_norm_eq_one {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), Real.cos θ = a ∧ Real.sin θ = b := by
  let z : ℂ := ⟨a, b⟩
  have hznorm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [z, show a * a + b * b = 1 by linarith]
  have hcos : Real.cos z.arg = a := by
    have := Complex.cos_arg (show z ≠ 0 by intro h0; rw [h0] at hznorm; simp at hznorm)
    rw [hznorm, div_one] at this
    simpa [z] using this
  have hsin : Real.sin z.arg = b := by
    have := Complex.sin_arg z
    rw [hznorm, div_one] at this
    simpa [z] using this
  by_cases hneg : 0 ≤ z.arg
  · refine ⟨z.arg, ⟨hneg, ?_⟩, hcos, hsin⟩
    linarith [Complex.arg_le_pi z, Real.pi_pos]
  · refine ⟨z.arg + 2 * Real.pi, ⟨?_, ?_⟩, ?_, ?_⟩
    · linarith [Complex.neg_pi_lt_arg z]
    · linarith
    · rw [Real.cos_add_two_pi]; exact hcos
    · rw [Real.sin_add_two_pi]; exact hsin

/-- Helper: `(cos, sin)` is injective on `[0, 2π)`. -/
lemma eq_of_cos_sin_eq_Ico {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ Set.Ico 0 (2 * Real.pi))
    (h₂ : θ₂ ∈ Set.Ico 0 (2 * Real.pi))
    (hcos : Real.cos θ₁ = Real.cos θ₂) (hsin : Real.sin θ₁ = Real.sin θ₂) : θ₁ = θ₂ := by
  have sin_neg_pi : ∀ θ, Real.pi < θ → θ < 2 * Real.pi → Real.sin θ < 0 := by
    intro θ hlo hhi
    have hpos : 0 < Real.sin (2 * Real.pi - θ) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_two_pi_sub] at hpos
    linarith
  by_cases h1 : θ₁ ≤ Real.pi <;> by_cases h2 : θ₂ ≤ Real.pi
  · exact Real.injOn_cos ⟨h₁.1, h1⟩ ⟨h₂.1, h2⟩ hcos
  · push Not at h2
    have hs1 : 0 ≤ Real.sin θ₁ := Real.sin_nonneg_of_nonneg_of_le_pi h₁.1 h1
    have hs2 : Real.sin θ₂ < 0 := sin_neg_pi θ₂ h2 h₂.2
    linarith
  · push Not at h1
    have hs1 : Real.sin θ₁ < 0 := sin_neg_pi θ₁ h1 h₁.2
    have hs2 : 0 ≤ Real.sin θ₂ := Real.sin_nonneg_of_nonneg_of_le_pi h₂.1 h2
    linarith
  · push Not at h1 h2
    have hcos' : Real.cos (2 * Real.pi - θ₁) = Real.cos (2 * Real.pi - θ₂) := by
      rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub, hcos]
    have heq := Real.injOn_cos
      ⟨by linarith [h₁.2], by linarith⟩
      ⟨by linarith [h₂.2], by linarith⟩ hcos'
    linarith

def projU (u x : Space) : Space := x - ⟪x, u⟫_ℝ • u

def u₂ (θ : ℝ) : Plane := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.cos θ, Real.sin θ]
def u₂' (θ : ℝ) : Plane := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-Real.sin θ, Real.cos θ]

lemma u₂_0 (θ : ℝ) : (u₂ θ) 0 = Real.cos θ := rfl
lemma u₂_1 (θ : ℝ) : (u₂ θ) 1 = Real.sin θ := rfl
lemma u₂'_0 (θ : ℝ) : (u₂' θ) 0 = -Real.sin θ := rfl
lemma u₂'_1 (θ : ℝ) : (u₂' θ) 1 = Real.cos θ := rfl

lemma norm_u₂ (θ : ℝ) : ‖u₂ θ‖ = 1 := by
  have hsq : ‖u₂ θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [u₂_0, u₂_1, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (u₂ θ)]

lemma norm_u₂' (θ : ℝ) : ‖u₂' θ‖ = 1 := by
  have hsq : ‖u₂' θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [u₂'_0, u₂'_1, Real.norm_eq_abs, sq_abs, Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (u₂' θ)]

/-! ### Section 3: Shadow boundary parameterization and 1D Hausdorff measure -/

namespace OrthoFrame

variable {u : Space} (F : OrthoFrame u)

lemma he₁u : ⟪F.e₁, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact F.hue₁
lemma he₂u : ⟪F.e₂, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact F.hue₂
lemma he₂₁ : ⟪F.e₂, F.e₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact F.he₁₂

lemma projU_eq (x : Space) : projU u x = ⟪x, F.e₁⟫_ℝ • F.e₁ + ⟪x, F.e₂⟫_ℝ • F.e₂ := by
  dsimp [projU]
  nth_rw 1 [F.hdecomp x]
  abel

def φLin : Plane →ₗᵢ[ℝ] Space where
  toLinearMap :=
    { toFun := fun p => p 0 • F.e₁ + p 1 • F.e₂
      map_add' := fun p q => by simp [add_smul]; abel
      map_smul' := fun r p => by simp [smul_add, mul_smul] }
  norm_map' := fun p => by
    change ‖p 0 • F.e₁ + p 1 • F.e₂‖ = ‖p‖
    have hsq : ‖p 0 • F.e₁ + p 1 • F.e₂‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, F.he₁, F.he₂, inner_smul_left, inner_smul_right,
        F.he₁₂, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (p 0 • F.e₁ + p 1 • F.e₂), norm_nonneg p]

def φ : Plane →ᵃⁱ[ℝ] Space := F.φLin.toAffineIsometry

lemma φ_apply (p : Plane) : F.φ p = p 0 • F.e₁ + p 1 • F.e₂ := rfl

lemma norm_φ (p : Plane) : ‖F.φ p‖ = ‖p‖ := F.φLin.norm_map p

def S₂ : Set Plane := F.φ ⁻¹' shadow K u

lemma image_S₂ : F.φ '' F.S₂ = shadow K u := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩; exact hp
  · rintro ⟨x, hxK, rfl⟩
    let p : Plane := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![⟪x, F.e₁⟫_ℝ, ⟪x, F.e₂⟫_ℝ]
    have hfp : F.φ p = projU u x := by rw [φ_apply, F.projU_eq]; rfl
    refine ⟨p, ?_, hfp⟩
    show F.φ p ∈ shadow K u
    rw [hfp]
    exact ⟨x, hxK, rfl⟩

lemma S₂_compact : IsCompact F.S₂ := by
  have hproj_cont : Continuous (fun x : Space => x - ⟪x, u⟫_ℝ • u) := by fun_prop
  have hsh_comp : IsCompact (shadow K u) := K_compact.image hproj_cont
  have hclosed : IsClosed F.S₂ := hsh_comp.isClosed.preimage F.φ.continuous
  have hsub : F.S₂ ⊆ Metric.closedBall 0 2 := by
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases hp with ⟨x, hxK, hxp⟩
    have hx2 : ‖x‖ ≤ 2 := by
      have := K_subset_closedBall hxK
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    have hnorm_p : ‖p‖ = ‖projU u x‖ := by
      rw [← F.norm_φ p]; exact congrArg norm hxp.symm
    have hproj_le : ‖projU u x‖ ≤ ‖x‖ := by
      have h1 : ‖projU u x‖ ^ 2 = ⟪x, F.e₁⟫_ℝ ^ 2 + ⟪x, F.e₂⟫_ℝ ^ 2 := by
        rw [F.projU_eq, norm_add_sq_real, norm_smul, norm_smul, F.he₁, F.he₂,
          inner_smul_left, inner_smul_right, F.he₁₂]
        simp [Real.norm_eq_abs, sq_abs]
      have h2 : ‖x‖ ^ 2 = ⟪x, u⟫_ℝ ^ 2 + (⟪x, F.e₁⟫_ℝ ^ 2 + ⟪x, F.e₂⟫_ℝ ^ 2) := by
        conv_lhs => rw [F.hdecomp x, ← real_inner_self_eq_norm_sq]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, F.hu, F.he₁, F.he₂,
          F.hue₁, F.hue₂, F.he₁₂, F.he₁u, F.he₂u, F.he₂₁]
        ring
      nlinarith [norm_nonneg (projU u x), norm_nonneg x, sq_nonneg ⟪x, u⟫_ℝ]
    linarith
  exact (isCompact_closedBall (0 : Plane) 2).of_isClosed_subset hclosed hsub

lemma S₂_convex : Convex ℝ F.S₂ := by
  have hsh_conv : Convex ℝ (shadow K u) := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ a b ha hb hab
    refine ⟨a • x₁ + b • x₂, K_convex hx₁ hx₂ ha hb hab, ?_⟩
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, add_smul, smul_sub, smul_smul]
    abel
  exact hsh_conv.affine_preimage F.φ.toAffineMap

lemma ball_subset_S₂ : Metric.ball (0 : Plane) (1 / 2) ⊆ F.S₂ := by
  intro p hp
  rw [Metric.mem_ball, dist_zero_right] at hp
  show F.φ p ∈ shadow K u
  have hφK : F.φ p ∈ K := by
    apply ball_subset_K
    rw [Metric.mem_ball, dist_zero_right, F.norm_φ]
    exact hp
  refine ⟨F.φ p, hφK, ?_⟩
  have hu_orth : ⟪F.φ p, u⟫_ℝ = 0 := by
    rw [φ_apply, inner_add_left, inner_smul_left, inner_smul_left,
      RCLike.conj_to_real, RCLike.conj_to_real, F.he₁u, F.he₂u]
    ring
  simp [hu_orth]

lemma shadowPerimeter_eq_hausdorff_frontier :
    shadowPerimeter K u = μH[1] (frontier F.S₂) := by
  dsimp [shadowPerimeter]
  rw [← F.image_S₂, AffineIsometry.intrinsicFrontier_image F.φ F.S₂,
    F.φ.isometry.hausdorffMeasure_image (Or.inl zero_le_one)]
  have hspan : affineSpan ℝ F.S₂ = ⊤ := by
    refine eq_top_iff.mpr fun p _ => ?_
    have h0_mem : (0 : Plane) ∈ affineSpan ℝ F.S₂ :=
      subset_affineSpan ℝ F.S₂ (F.ball_subset_S₂ (by simp))
    have hball_sub : Metric.ball (0 : Plane) (1 / 2) ⊆ affineSpan ℝ F.S₂ :=
      F.ball_subset_S₂.trans (subset_affineSpan ℝ F.S₂)
    by_cases hp0 : p = 0
    · rwa [hp0]
    · have hpos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
      let t : ℝ := 1 / (4 * ‖p‖)
      have ht_ne : t ≠ 0 := by positivity
      have htp : t • p ∈ affineSpan ℝ F.S₂ := hball_sub (by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by positivity : 0 < t)]
        dsimp [t]; field_simp [hpos.ne']; norm_num)
      have hcomb : t⁻¹ • (t • p -ᵥ (0 : Plane)) +ᵥ (0 : Plane) ∈ affineSpan ℝ F.S₂ :=
        AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ F.S₂) t⁻¹ htp h0_mem h0_mem
      simpa [vsub_eq_sub, vadd_eq_add, smul_smul, inv_mul_cancel₀ ht_ne] using hcomb
  have hfr : intrinsicFrontier ℝ F.S₂ = frontier F.S₂ := by
    let e : (affineSpan ℝ F.S₂) ≃ₜ Plane :=
      { toFun := Subtype.val
        invFun := fun p => ⟨p, by rw [hspan]; trivial⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_subtype_val
        continuous_invFun := continuous_id.subtype_mk (fun p => by rw [hspan]; trivial) }
    change e '' frontier (e ⁻¹' F.S₂) = frontier F.S₂
    rw [e.image_frontier, e.image_preimage]
  rw [hfr]

/-! #### Curve `γ₂` parameterizing `frontier F.S₂` -/

def w (θ : ℝ) : Space := Real.cos θ • F.e₁ + Real.sin θ • F.e₂
def w' (θ : ℝ) : Space := (-Real.sin θ) • F.e₁ + Real.cos θ • F.e₂

lemma φ_u₂ (θ : ℝ) : F.φ (u₂ θ) = F.w θ := rfl
lemma φ_u₂' (θ : ℝ) : F.φ (u₂' θ) = F.w' θ := rfl

lemma norm_w (θ : ℝ) : ‖F.w θ‖ = 1 := by
  have hsq : ‖F.w θ‖ ^ 2 = 1 := by
    dsimp [w]
    rw [norm_add_sq_real, norm_smul, norm_smul, F.he₁, F.he₂, inner_smul_left, inner_smul_right, F.he₁₂]
    simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (F.w θ)]

lemma norm_w' (θ : ℝ) : ‖F.w' θ‖ = 1 := by
  have hsq : ‖F.w' θ‖ ^ 2 = 1 := by
    dsimp [w']
    rw [norm_add_sq_real, norm_smul, norm_smul, F.he₁, F.he₂, inner_smul_left, inner_smul_right, F.he₁₂]
    simp [Real.norm_eq_abs, sq_abs, Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (F.w' θ)]

lemma inner_w_u (θ : ℝ) : ⟪F.w θ, u⟫_ℝ = 0 := by
  dsimp [w]
  rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
    F.he₁u, F.he₂u]
  ring

lemma inner_u_w (θ : ℝ) : ⟪u, F.w θ⟫_ℝ = 0 := by
  rw [real_inner_comm]; exact F.inner_w_u θ

lemma inner_φ_w (p : Plane) (θ : ℝ) : ⟪F.φ p, F.w θ⟫_ℝ = ⟪p, u₂ θ⟫_ℝ := by
  rw [φ_apply, inner_plane_eq, u₂_0, u₂_1]
  dsimp [w]
  rw [inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, F.he₁, F.he₂, F.he₁₂, F.he₂₁]
  ring

def v0 (θ : ℝ) : ℝ := Real.cos θ * F.e₁ 0 + Real.sin θ * F.e₂ 0
def v0' (θ : ℝ) : ℝ := -Real.sin θ * F.e₁ 0 + Real.cos θ * F.e₂ 0

lemma w_0 (θ : ℝ) : (F.w θ) 0 = F.v0 θ := by simp [w, v0]

def huFn (θ : ℝ) : ℝ := 1 + eps * (5 * (F.v0 θ) ^ 3 - 3 * F.v0 θ)
def huFn' (θ : ℝ) : ℝ := eps * (15 * (F.v0 θ) ^ 2 - 3) * F.v0' θ
def ρ (θ : ℝ) : ℝ :=
  1 + eps * (30 * ((F.e₁ 0) ^ 2 + (F.e₂ 0) ^ 2) * F.v0 θ - 40 * (F.v0 θ) ^ 3)

lemma h_w (θ : ℝ) : h (F.w θ) = F.huFn θ := by simp [h, huFn, F.w_0]

def γ₂ (θ : ℝ) : Plane := F.huFn θ • u₂ θ + F.huFn' θ • u₂' θ
def γ₂' (θ : ℝ) : Plane := F.ρ θ • u₂' θ

lemma φ_γ₂ (θ : ℝ) : F.φ (F.γ₂ θ) = projU u (Gamma (F.w θ)) := by
  have he0_proj : projU u e0 = F.v0 θ • F.w θ + F.v0' θ • F.w' θ := by
    rw [F.projU_eq, inner_e0, inner_e0]
    ext i
    simp only [w, w', v0, v0', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -(F.e₁ 0 * F.e₁ i + F.e₂ 0 * F.e₂ i) * Real.cos_sq_add_sin_sq θ
  have hproj_Gamma : projU u (Gamma (F.w θ)) = F.huFn θ • F.w θ + F.huFn' θ • F.w' θ := by
    have h1 : projU u (Gamma (F.w θ)) =
        (1 - 10 * eps * (F.v0 θ) ^ 3) • F.w θ + (eps * (15 * (F.v0 θ) ^ 2 - 3)) • projU u e0 := by
      dsimp [projU, Gamma]
      rw [F.w_0, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, F.inner_w_u, mul_zero, zero_add, smul_sub, smul_smul]
      abel
    rw [h1, he0_proj]
    ext i
    simp only [huFn, huFn', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hproj_Gamma, φ_apply]
  ext i
  simp only [γ₂, w, w', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u₂_0, u₂_1, u₂'_0, u₂'_1]
  ring

lemma S₂_inner_le {p : Plane} (hp : p ∈ F.S₂) (θ : ℝ) : ⟪p, u₂ θ⟫_ℝ ≤ F.huFn θ := by
  rcases hp with ⟨x, hxK, hxp⟩
  rw [← F.inner_φ_w, ← hxp]
  have h1 : ⟪x - ⟪x, u⟫_ℝ • u, F.w θ⟫_ℝ = ⟪x, F.w θ⟫_ℝ := by
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, F.inner_u_w, mul_zero, sub_zero]
  rw [h1, ← F.h_w]
  exact hxK (F.w θ) (F.norm_w θ)

lemma γ₂_mem_S₂ (θ : ℝ) : F.γ₂ θ ∈ F.S₂ := by
  show F.φ (F.γ₂ θ) ∈ shadow K u
  rw [F.φ_γ₂]
  exact ⟨Gamma (F.w θ), Gamma_mem_K (F.norm_w θ), rfl⟩

lemma inner_γ₂_u₂ (θ : ℝ) : ⟪F.γ₂ θ, u₂ θ⟫_ℝ = F.huFn θ := by
  rw [inner_plane_eq]
  simp only [γ₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u₂_0, u₂_1, u₂'_0, u₂'_1]
  linear_combination F.huFn θ * Real.cos_sq_add_sin_sq θ

lemma inner_γ₂_u₂' (θ : ℝ) : ⟪F.γ₂ θ, u₂' θ⟫_ℝ = F.huFn' θ := by
  rw [inner_plane_eq]
  simp only [γ₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u₂_0, u₂_1, u₂'_0, u₂'_1]
  linear_combination F.huFn' θ * Real.cos_sq_add_sin_sq θ

lemma hasDerivAt_v0 (θ : ℝ) : HasDerivAt F.v0 (F.v0' θ) θ :=
  ((Real.hasDerivAt_cos θ).mul_const (F.e₁ 0)).add ((Real.hasDerivAt_sin θ).mul_const (F.e₂ 0))

lemma hasDerivAt_v0' (θ : ℝ) : HasDerivAt F.v0' (-F.v0 θ) θ := by
  have h1 := ((Real.hasDerivAt_sin θ).neg.mul_const (F.e₁ 0)).add
    ((Real.hasDerivAt_cos θ).mul_const (F.e₂ 0))
  rwa [show -Real.cos θ * F.e₁ 0 + -Real.sin θ * F.e₂ 0 = -F.v0 θ by dsimp [v0]; ring] at h1

lemma hasDerivAt_huFn (θ : ℝ) : HasDerivAt F.huFn (F.huFn' θ) θ := by
  have hv := F.hasDerivAt_v0 θ
  have h2 := hv.mul hv
  have h3 := h2.mul hv
  have hpow : HasDerivAt (fun t => (F.v0 t) ^ 3) (3 * (F.v0 θ) ^ 2 * F.v0' θ) θ := by
    have heq : (F.v0 * F.v0 * F.v0) = fun t => (F.v0 t) ^ 3 := by
      funext t; change F.v0 t * F.v0 t * F.v0 t = F.v0 t ^ 3; ring
    rw [heq] at h3
    change HasDerivAt (fun t => (F.v0 t) ^ 3)
      ((F.v0' θ * F.v0 θ + F.v0 θ * F.v0' θ) * F.v0 θ + (F.v0 θ * F.v0 θ) * F.v0' θ) θ at h3
    rwa [show (F.v0' θ * F.v0 θ + F.v0 θ * F.v0' θ) * F.v0 θ + F.v0 θ * F.v0 θ * F.v0' θ =
      3 * (F.v0 θ) ^ 2 * F.v0' θ by ring] at h3
  have hcomb := (hasDerivAt_const θ (1 : ℝ)).add
    (((hpow.const_mul 5).sub (hv.const_mul 3)).const_mul eps)
  rwa [show 0 + eps * (5 * (3 * F.v0 θ ^ 2 * F.v0' θ) - 3 * F.v0' θ) = F.huFn' θ by
    dsimp [huFn']; ring] at hcomb

lemma frontier_S₂_eq : frontier F.S₂ = F.γ₂ '' Set.Ico 0 (2 * Real.pi) := by
  rw [frontier, F.S₂_compact.isClosed.closure_eq]
  ext y
  constructor
  · rintro ⟨hyS₂, hyNotInt⟩
    obtain ⟨f₀, hf₀⟩ := geometric_hahn_banach_point_open F.S₂_convex.interior isOpen_interior hyNotInt
    let f : StrongDual ℝ Plane := -f₀
    have hf : ∀ b ∈ interior F.S₂, f b < f y := fun b hb => neg_lt_neg (hf₀ b hb)
    have h0_int : (0 : Plane) ∈ interior F.S₂ :=
      interior_mono F.ball_subset_S₂ (by rw [Metric.isOpen_ball.interior_eq]; simp)
    have hfy_pos : 0 < f y := by simpa using hf 0 h0_int
    have hf_le : ∀ z ∈ F.S₂, f z ≤ f y := by
      intro z hz
      by_contra hgt
      rw [not_le] at hgt
      have hfz_pos : 0 < f z := by linarith
      let t : ℝ := (f z - f y) / (2 * f z)
      have ht_pos : 0 < t := by positivity
      have ht_lt : t < 1 := by
        dsimp [t]; rw [div_lt_one (by linarith)]; linarith
      have hshrink_int : (1 - t) • z ∈ interior F.S₂ := by
        have hball_sub : Metric.ball ((1 - t) • z) (t / 2) ⊆ F.S₂ := by
          intro q hq
          rw [Metric.mem_ball, dist_eq_norm] at hq
          let r : Plane := t⁻¹ • (q - (1 - t) • z)
          have hr_ball : r ∈ Metric.ball (0 : Plane) (1 / 2) := by
            rw [Metric.mem_ball, dist_zero_right]
            dsimp [r]
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]
            have : t⁻¹ * ‖q - (1 - t) • z‖ < t⁻¹ * (t / 2) :=
              mul_lt_mul_of_pos_left hq (inv_pos.mpr ht_pos)
            have hsimp : t⁻¹ * (t / 2) = 1 / 2 := by field_simp [ht_pos.ne']
            linarith
          have hq_eq : (1 - t) • z + t • r = q := by
            dsimp [r]; rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]; abel
          rw [← hq_eq]
          exact F.S₂_convex hz (F.ball_subset_S₂ hr_ball) (by linarith) (by linarith) (by ring)
        exact interior_mono hball_sub (by
          rw [Metric.isOpen_ball.interior_eq, Metric.mem_ball, dist_self]; linarith)
      have hlt := hf ((1 - t) • z) hshrink_int
      rw [map_smul, smul_eq_mul] at hlt
      have hcalc : (1 - t) * f z = (f z + f y) / 2 := by
        dsimp [t]; field_simp [hfz_pos.ne']; ring
      linarith
    let e₀₂ : Plane := EuclideanSpace.single 0 1
    let e₁₂ : Plane := EuclideanSpace.single 1 1
    let v : Plane := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![f e₀₂, f e₁₂]
    have hf_eq : ∀ p : Plane, f p = ⟪p, v⟫_ℝ := by
      intro p
      have hp_dec : p = p 0 • e₀₂ + p 1 • e₁₂ := by
        ext i; fin_cases i <;> simp [e₀₂, e₁₂]
      conv_lhs => rw [hp_dec]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, inner_plane_eq]
      rfl
    have hv_ne : v ≠ 0 := by
      intro hv0
      have := hfy_pos
      rw [hf_eq, hv0, inner_zero_right] at this
      linarith
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hab : (v 0 / ‖v‖) ^ 2 + (v 1 / ‖v‖) ^ 2 = 1 := by
      have hsq : (v 0) ^ 2 + (v 1) ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      field_simp [hv_pos.ne']
      linarith
    obtain ⟨θ, hθIco, hcos, hsin⟩ := exists_angle_of_norm_eq_one hab
    have hu₂_eq : u₂ θ = ‖v‖⁻¹ • v := by
      ext i
      fin_cases i
      · change (u₂ θ) 0 = (‖v‖⁻¹ • v) 0; simp [u₂_0, hcos, div_eq_inv_mul]
      · change (u₂ θ) 1 = (‖v‖⁻¹ • v) 1; simp [u₂_1, hsin, div_eq_inv_mul]
    have hy_max : ∀ z ∈ F.S₂, ⟪z, u₂ θ⟫_ℝ ≤ ⟪y, u₂ θ⟫_ℝ := by
      intro z hz
      rw [hu₂_eq, inner_smul_right, inner_smul_right]
      have hle := hf_le z hz
      rw [hf_eq, hf_eq] at hle
      exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hv_pos.le)
    have hy_u₂ : ⟪y, u₂ θ⟫_ℝ = F.huFn θ :=
      le_antisymm (F.S₂_inner_le hyS₂ θ) (by rw [← F.inner_γ₂_u₂ θ]; exact hy_max (F.γ₂ θ) (F.γ₂_mem_S₂ θ))
    let g : ℝ → ℝ := fun t => F.huFn t - ⟪y, u₂ t⟫_ℝ
    have hg_min : IsLocalMin g θ := by
      apply Filter.Eventually.of_forall
      intro t
      dsimp [g]
      rw [hy_u₂, sub_self]
      linarith [F.S₂_inner_le hyS₂ t]
    have hg_deriv : HasDerivAt g (F.huFn' θ - ⟪y, u₂' θ⟫_ℝ) θ := by
      have h2 : HasDerivAt (fun t => ⟪y, u₂ t⟫_ℝ) (⟪y, u₂' θ⟫_ℝ) θ := by
        have heq : (fun t => ⟪y, u₂ t⟫_ℝ) = fun t => y 0 * Real.cos t + y 1 * Real.sin t := by
          funext t; rw [inner_plane_eq, u₂_0, u₂_1]
        rw [heq, inner_plane_eq, u₂'_0, u₂'_1]
        exact ((Real.hasDerivAt_cos θ).const_mul (y 0)).add ((Real.hasDerivAt_sin θ).const_mul (y 1))
      exact (F.hasDerivAt_huFn θ).sub h2
    have hzero : F.huFn' θ - ⟪y, u₂' θ⟫_ℝ = 0 := by
      rw [← hg_deriv.deriv]
      exact hg_min.deriv_eq_zero
    have hy_u₂' : ⟪y, u₂' θ⟫_ℝ = F.huFn' θ := by linarith
    refine ⟨θ, hθIco, ?_⟩
    rw [inner_plane_eq, u₂_0, u₂_1] at hy_u₂
    rw [inner_plane_eq, u₂'_0, u₂'_1] at hy_u₂'
    ext i
    fin_cases i
    · change (F.γ₂ θ) 0 = y 0
      simp only [γ₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u₂_0, u₂'_0]
      linear_combination -Real.cos θ * hy_u₂ + Real.sin θ * hy_u₂' + y 0 * Real.cos_sq_add_sin_sq θ
    · change (F.γ₂ θ) 1 = y 1
      simp only [γ₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u₂_1, u₂'_1]
      linear_combination -Real.sin θ * hy_u₂ - Real.cos θ * hy_u₂' + y 1 * Real.cos_sq_add_sin_sq θ
  · rintro ⟨θ, _, rfl⟩
    refine ⟨F.γ₂_mem_S₂ θ, fun hInt => ?_⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior (F.γ₂ θ) hInt
    let p : Plane := F.γ₂ θ + (r / 2) • u₂ θ
    have hp_mem : p ∈ F.S₂ := interior_subset (hr_sub (by
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [p, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hr_pos), norm_u₂, mul_one]
      linarith))
    have hle := F.S₂_inner_le hp_mem θ
    have hval : ⟪p, u₂ θ⟫_ℝ = F.huFn θ + r / 2 := by
      dsimp [p]
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, F.inner_γ₂_u₂,
        real_inner_self_eq_norm_sq, norm_u₂]
      ring
    linarith

lemma γ₂_injOn : Set.InjOn F.γ₂ (Set.Ico 0 (2 * Real.pi)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hEq
  have hproj_eq' : projU u (Gamma (F.w θ₁)) = projU u (Gamma (F.w θ₂)) := by
    rw [← F.φ_γ₂ θ₁, ← F.φ_γ₂ θ₂, hEq]
  have hinner_eq : ⟪Gamma (F.w θ₁), F.w θ₂⟫_ℝ = h (F.w θ₂) := by
    have h1 : ⟪projU u (Gamma (F.w θ₁)), F.w θ₂⟫_ℝ = ⟪Gamma (F.w θ₁), F.w θ₂⟫_ℝ := by
      dsimp [projU]
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, F.inner_u_w, mul_zero, sub_zero]
    have h2 : ⟪projU u (Gamma (F.w θ₂)), F.w θ₂⟫_ℝ = ⟪Gamma (F.w θ₂), F.w θ₂⟫_ℝ := by
      dsimp [projU]
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, F.inner_u_w, mul_zero, sub_zero]
    rw [← h1, hproj_eq', h2, inner_Gamma_self (F.norm_w θ₂)]
  have hw_eq : F.w θ₂ = F.w θ₁ := (Gamma_support_eq_iff (F.norm_w θ₁) (F.norm_w θ₂)).mp hinner_eq
  have hcos_eq : Real.cos θ₁ = Real.cos θ₂ := by
    have h1 : ⟪F.w θ₁, F.e₁⟫_ℝ = ⟪F.w θ₂, F.e₁⟫_ℝ := by rw [hw_eq]
    dsimp [w] at h1
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      F.he₁, F.he₂₁, mul_zero, add_zero, one_pow, mul_one] at h1
    exact h1
  have hsin_eq : Real.sin θ₁ = Real.sin θ₂ := by
    have h1 : ⟪F.w θ₁, F.e₂⟫_ℝ = ⟪F.w θ₂, F.e₂⟫_ℝ := by rw [hw_eq]
    dsimp [w] at h1
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      F.he₂, F.he₁₂, mul_zero, zero_add, one_pow, mul_one] at h1
    exact h1
  exact eq_of_cos_sin_eq_Ico hθ₁ hθ₂ hcos_eq hsin_eq

lemma γ₂_two_pi : F.γ₂ (2 * Real.pi) = F.γ₂ 0 := by
  ext i
  fin_cases i
  · change (F.γ₂ (2 * Real.pi)) 0 = (F.γ₂ 0) 0
    simp [γ₂, huFn, huFn', v0, v0', u₂_0, u₂'_0, Real.cos_two_pi, Real.sin_two_pi]
  · change (F.γ₂ (2 * Real.pi)) 1 = (F.γ₂ 0) 1
    simp [γ₂, huFn, huFn', v0, v0', u₂_1, u₂'_1, Real.cos_two_pi, Real.sin_two_pi]

lemma hasDerivAt_γ₂ (θ : ℝ) : HasDerivAt F.γ₂ (F.γ₂' θ) θ := by
  have hv := F.hasDerivAt_v0 θ
  have hv' := F.hasDerivAt_v0' θ
  have hsq : HasDerivAt (fun t => (F.v0 t) ^ 2) (2 * F.v0 θ * F.v0' θ) θ := by
    have h2 := hv.mul hv
    have heq : (F.v0 * F.v0) = fun t => (F.v0 t) ^ 2 := by
      funext t; change F.v0 t * F.v0 t = F.v0 t ^ 2; ring
    rw [heq] at h2
    rwa [show F.v0' θ * F.v0 θ + F.v0 θ * F.v0' θ = 2 * F.v0 θ * F.v0' θ by ring] at h2
  have hA : HasDerivAt (fun t => eps * (15 * (F.v0 t) ^ 2 - 3))
      (eps * (15 * (2 * F.v0 θ * F.v0' θ))) θ := by
    have h1 := ((hsq.const_mul 15).sub (hasDerivAt_const θ (3 : ℝ))).const_mul eps
    rwa [sub_zero] at h1
  have hhu'_deriv : HasDerivAt F.huFn'
      (eps * (30 * F.v0 θ * (F.v0' θ) ^ 2 - (15 * (F.v0 θ) ^ 2 - 3) * F.v0 θ)) θ := by
    have h1 := hA.mul hv'
    rwa [show eps * (15 * (2 * F.v0 θ * F.v0' θ)) * F.v0' θ +
        eps * (15 * F.v0 θ ^ 2 - 3) * -F.v0 θ =
        eps * (30 * F.v0 θ * F.v0' θ ^ 2 - (15 * F.v0 θ ^ 2 - 3) * F.v0 θ) by ring] at h1
  have hρ_eq : F.huFn θ + eps * (30 * F.v0 θ * (F.v0' θ) ^ 2 - (15 * (F.v0 θ) ^ 2 - 3) * F.v0 θ) = F.ρ θ := by
    have hsq_sum : (F.v0 θ) ^ 2 + (F.v0' θ) ^ 2 = (F.e₁ 0) ^ 2 + (F.e₂ 0) ^ 2 := by
      dsimp [v0, v0']
      linear_combination ((F.e₁ 0) ^ 2 + (F.e₂ 0) ^ 2) * Real.cos_sq_add_sin_sq θ
    dsimp [huFn, ρ]
    linear_combination 30 * eps * F.v0 θ * hsq_sum
  have h0 : HasDerivAt (fun t => (F.γ₂ t) 0) ((F.γ₂' θ) 0) θ := by
    have heq : (fun t => (F.γ₂ t) 0) = fun t => F.huFn t * Real.cos t + F.huFn' t * (-Real.sin t) := by
      funext t; simp [γ₂, u₂_0, u₂'_0]
    rw [heq]
    have hd : HasDerivAt (fun t => F.huFn t * Real.cos t + F.huFn' t * (-Real.sin t))
        (F.huFn' θ * Real.cos θ + F.huFn θ * -Real.sin θ +
        (eps * (30 * F.v0 θ * F.v0' θ ^ 2 - (15 * F.v0 θ ^ 2 - 3) * F.v0 θ) * -Real.sin θ +
        F.huFn' θ * -Real.cos θ)) θ :=
      ((F.hasDerivAt_huFn θ).mul (Real.hasDerivAt_cos θ)).add
        (hhu'_deriv.mul (Real.hasDerivAt_sin θ).neg)
    have hval : F.huFn' θ * Real.cos θ + F.huFn θ * -Real.sin θ +
        (eps * (30 * F.v0 θ * F.v0' θ ^ 2 - (15 * F.v0 θ ^ 2 - 3) * F.v0 θ) * -Real.sin θ +
        F.huFn' θ * -Real.cos θ) = (F.γ₂' θ) 0 := by
      simp only [γ₂', PiLp.smul_apply, smul_eq_mul, u₂'_0]
      linear_combination -Real.sin θ * hρ_eq
    rwa [hval] at hd
  have h1 : HasDerivAt (fun t => (F.γ₂ t) 1) ((F.γ₂' θ) 1) θ := by
    have heq : (fun t => (F.γ₂ t) 1) = fun t => F.huFn t * Real.sin t + F.huFn' t * Real.cos t := by
      funext t; simp [γ₂, u₂_1, u₂'_1]
    rw [heq]
    have hd := ((F.hasDerivAt_huFn θ).mul (Real.hasDerivAt_sin θ)).add
      (hhu'_deriv.mul (Real.hasDerivAt_cos θ))
    have hval : F.huFn' θ * Real.sin θ + F.huFn θ * Real.cos θ +
        (eps * (30 * F.v0 θ * F.v0' θ ^ 2 - (15 * F.v0 θ ^ 2 - 3) * F.v0 θ) * Real.cos θ +
        F.huFn' θ * -Real.sin θ) = (F.γ₂' θ) 1 := by
      simp only [γ₂', PiLp.smul_apply, smul_eq_mul, u₂'_1]
      linear_combination Real.cos θ * hρ_eq
    rwa [hval] at hd
  let e₀₂ : Plane := EuclideanSpace.single 0 1
  let e₁₂ : Plane := EuclideanSpace.single 1 1
  have hγ₂_dec : F.γ₂ = fun t => (F.γ₂ t) 0 • e₀₂ + (F.γ₂ t) 1 • e₁₂ := by
    funext t; ext i; fin_cases i <;> simp [e₀₂, e₁₂]
  have hγ₂'_dec : F.γ₂' θ = (F.γ₂' θ) 0 • e₀₂ + (F.γ₂' θ) 1 • e₁₂ := by
    ext i; fin_cases i <;> simp [e₀₂, e₁₂]
  rw [hγ₂_dec, hγ₂'_dec]
  exact (h0.smul_const e₀₂).add (h1.smul_const e₁₂)

lemma ρ_ge (θ : ℝ) : 3 / 10 ≤ F.ρ θ := by
  have he0_sum : (F.e₁ 0) ^ 2 + (F.e₂ 0) ^ 2 ≤ 1 := by
    have hsq : ‖e0‖ ^ 2 = (u 0) ^ 2 + (F.e₁ 0) ^ 2 + (F.e₂ 0) ^ 2 := by
      conv_lhs => rw [F.hdecomp e0, ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, F.hu, F.he₁, F.he₂,
        F.hue₁, F.hue₂, F.he₁₂, F.he₁u, F.he₂u, F.he₂₁, inner_e0]
      ring
    rw [norm_e0] at hsq
    nlinarith [sq_nonneg (u 0)]
  have hv0_abs : |F.v0 θ| ≤ 1 := by
    rw [← F.w_0 θ, ← F.norm_w θ]
    exact abs_apply_le_norm (F.w θ) 0
  have hv0_lo : -1 ≤ F.v0 θ := (abs_le.mp hv0_abs).1
  have hv0_hi : F.v0 θ ≤ 1 := (abs_le.mp hv0_abs).2
  have hv0_sq : (F.v0 θ) ^ 2 ≤ 1 := by nlinarith
  have hv0_cube : (F.v0 θ) ^ 3 ≤ 1 := by nlinarith
  have hsum_nn : 0 ≤ (F.e₁ 0) ^ 2 + (F.e₂ 0) ^ 2 := by positivity
  dsimp [ρ, eps]
  nlinarith

lemma ρ_antipodal (θ : ℝ) : F.ρ (θ + Real.pi) + F.ρ θ = 2 := by
  have hv0_pi : F.v0 (θ + Real.pi) = -F.v0 θ := by
    dsimp [v0]
    rw [Real.cos_add_pi, Real.sin_add_pi]
    ring
  dsimp [ρ]
  rw [hv0_pi]
  ring

lemma continuous_γ₂ : Continuous F.γ₂ :=
  continuous_iff_continuousAt.mpr fun θ => (F.hasDerivAt_γ₂ θ).continuousAt

lemma continuous_γ₂' : Continuous F.γ₂' := by
  have hρ_cont : Continuous F.ρ := by
    have hv0_cont : Continuous F.v0 := by
      show Continuous (fun θ => Real.cos θ * F.e₁ 0 + Real.sin θ * F.e₂ 0); fun_prop
    show Continuous (fun θ => 1 + eps * (30 * ((F.e₁ 0) ^ 2 + (F.e₂ 0) ^ 2) * F.v0 θ - 40 * (F.v0 θ) ^ 3))
    fun_prop
  have hu₂'_cont : Continuous u₂' := by
    let e₀₂ : Plane := EuclideanSpace.single 0 1
    let e₁₂ : Plane := EuclideanSpace.single 1 1
    have heq : u₂' = fun t => (-Real.sin t) • e₀₂ + Real.cos t • e₁₂ := by
      funext t; ext i; fin_cases i
      · change (u₂' t) 0 = _; simp [u₂'_0, e₀₂, e₁₂]
      · change (u₂' t) 1 = _; simp [u₂'_1, e₀₂, e₁₂]
    rw [heq]; fun_prop
  exact hρ_cont.smul hu₂'_cont

/-- Upper and lower 1D Hausdorff measure bounds on a small interval `[a, b)` where `γ₂'` varies by `≤ η`. -/
lemma hausdorff_piece_bounds {a b η : ℝ} (hη_nn : 0 ≤ η) (hη_lt : η < 1 / 10)
    (hvar : ∀ x ∈ Set.Ico a b, ‖F.γ₂' x - F.γ₂' a‖ ≤ η) :
    ENNReal.ofReal ((F.ρ a - η) * (b - a)) ≤ μH[1] (F.γ₂ '' Set.Ico a b) ∧
    μH[1] (F.γ₂ '' Set.Ico a b) ≤ ENNReal.ofReal ((F.ρ a + η) * (b - a)) := by
  have hmvt : ∀ s ∈ Set.Ico a b, ∀ t ∈ Set.Ico a b,
      ‖(F.γ₂ s - F.γ₂ t) - (s - t) • F.γ₂' a‖ ≤ η * |s - t| := by
    intro s hs t ht
    let f : ℝ → Plane := fun x => F.γ₂ x - x • F.γ₂' a
    have hf_deriv : ∀ x ∈ Set.Ico a b, HasDerivWithinAt f (F.γ₂' x - F.γ₂' a) (Set.Ico a b) x := by
      intro x _
      have hd : HasDerivAt f (F.γ₂' x - (1 : ℝ) • F.γ₂' a) x :=
        (F.hasDerivAt_γ₂ x).sub ((hasDerivAt_id x).smul_const (F.γ₂' a))
      simpa using hd.hasDerivWithinAt
    have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf_deriv hvar
      (convex_Ico a b) ht hs
    have hfeq : f s - f t = (F.γ₂ s - F.γ₂ t) - (s - t) • F.γ₂' a := by
      dsimp [f]; rw [sub_smul]; abel
    rw [hfeq, Real.norm_eq_abs] at hle
    exact hle
  have hnorm_γ₂' : ‖F.γ₂' a‖ = F.ρ a := by
    dsimp [γ₂']
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [F.ρ_ge a]), norm_u₂', mul_one]
  have hμ_I : μH[1] (Set.Ico a b) = ENNReal.ofReal (b - a) := by
    rw [hausdorffMeasure_real, Real.volume_Ico]
  have hlo_pos : 0 < F.ρ a - η := by linarith [F.ρ_ge a]
  have hhi_nn : 0 ≤ F.ρ a + η := by linarith [F.ρ_ge a]
  constructor
  · let c : ℝ≥0 := ⟨F.ρ a - η, hlo_pos.le⟩
    have hanti : AntilipschitzWith c⁻¹ (fun t : Set.Ico a b => F.γ₂ t.1) := by
      rw [antilipschitzWith_iff_le_mul_dist]
      intro s t
      have hm := hmvt s.1 s.2 t.1 t.2
      have htri : ‖(s.1 - t.1) • F.γ₂' a‖ - ‖F.γ₂ s.1 - F.γ₂ t.1‖ ≤
          ‖(F.γ₂ s.1 - F.γ₂ t.1) - (s.1 - t.1) • F.γ₂' a‖ := by
        simpa [norm_sub_rev] using norm_sub_norm_le ((s.1 - t.1) • F.γ₂' a) (F.γ₂ s.1 - F.γ₂ t.1)
      have hsmul : ‖(s.1 - t.1) • F.γ₂' a‖ = |s.1 - t.1| * F.ρ a := by
        rw [norm_smul, Real.norm_eq_abs, hnorm_γ₂']
      have hdist_ge : (F.ρ a - η) * |s.1 - t.1| ≤ ‖F.γ₂ s.1 - F.γ₂ t.1‖ := by linarith
      change dist s.1 t.1 ≤ (c⁻¹ : ℝ) * dist (F.γ₂ s.1) (F.γ₂ t.1)
      rw [Real.dist_eq, dist_eq_norm]
      have hc_val : (c : ℝ) = F.ρ a - η := rfl
      rw [hc_val]
      have hmul := mul_le_mul_of_nonneg_left hdist_ge (inv_nonneg.mpr hlo_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hlo_pos.ne', one_mul] at hmul
    have hle := hanti.le_hausdorffMeasure_image (d := (1 : ℝ)) zero_le_one (Set.univ : Set (Set.Ico a b))
    have himg_eq : (fun t : Set.Ico a b => F.γ₂ t.1) '' (Set.univ : Set (Set.Ico a b)) = F.γ₂ '' Set.Ico a b := by
      ext y; simp
    have huniv_eq : μH[1] (Set.univ : Set (Set.Ico a b)) = μH[1] (Set.Ico a b) := by
      have h := (isometry_subtype_coe (s := Set.Ico a b)).hausdorffMeasure_image (d := (1 : ℝ))
        (Or.inl zero_le_one) (Set.univ : Set (Set.Ico a b))
      rw [Set.image_univ, Subtype.range_coe] at h
      exact h.symm
    rw [himg_eq, huniv_eq, hμ_I, ENNReal.rpow_one] at hle
    have hc_ne : c ≠ 0 := by
      intro h0
      have hval : F.ρ a - η = 0 := congrArg (fun x : ℝ≥0 => (x : ℝ)) h0
      linarith
    have hmul := mul_le_mul' (le_refl (c : ℝ≥0∞)) hle
    have hcancel : (c : ℝ≥0∞) * ((c⁻¹ : ℝ≥0) : ℝ≥0∞) = 1 := by
      rw [← ENNReal.coe_mul, mul_inv_cancel₀ hc_ne, ENNReal.coe_one]
    rw [← mul_assoc, hcancel, one_mul] at hmul
    have hcoeff : (c : ℝ≥0∞) = ENNReal.ofReal (F.ρ a - η) := by
      rw [ENNReal.ofReal_eq_coe_nnreal hlo_pos.le]; rfl
    rw [hcoeff, ← ENNReal.ofReal_mul hlo_pos.le] at hmul
    exact hmul
  · let K_lip : ℝ≥0 := ⟨F.ρ a + η, hhi_nn⟩
    have hlip : LipschitzOnWith K_lip F.γ₂ (Set.Ico a b) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro s hs t ht
      have hm := hmvt s hs t ht
      have htri : ‖F.γ₂ s - F.γ₂ t‖ ≤ ‖(F.γ₂ s - F.γ₂ t) - (s - t) • F.γ₂' a‖ +
          ‖(s - t) • F.γ₂' a‖ := by
        have := norm_add_le ((F.γ₂ s - F.γ₂ t) - (s - t) • F.γ₂' a) ((s - t) • F.γ₂' a)
        simpa using this
      have hsmul : ‖(s - t) • F.γ₂' a‖ = |s - t| * F.ρ a := by
        rw [norm_smul, Real.norm_eq_abs, hnorm_γ₂']
      rw [dist_eq_norm, Real.dist_eq]
      change ‖F.γ₂ s - F.γ₂ t‖ ≤ (F.ρ a + η) * |s - t|
      linarith
    have hle := hlip.hausdorffMeasure_image_le (d := (1 : ℝ)) zero_le_one
    rw [hμ_I, ENNReal.rpow_one] at hle
    have hcoeff : (K_lip : ℝ≥0∞) = ENNReal.ofReal (F.ρ a + η) := by
      rw [ENNReal.ofReal_eq_coe_nnreal hhi_nn]; rfl
    rw [hcoeff, ← ENNReal.ofReal_mul hhi_nn] at hle
    exact hle

lemma hausdorff_γ₂_bounds {η : ℝ} (hη_pos : 0 < η) (hη_lt : η < 1 / 10) :
    ENNReal.ofReal (2 * Real.pi - 2 * Real.pi * η) ≤ μH[1] (F.γ₂ '' Set.Ico 0 (2 * Real.pi)) ∧
    μH[1] (F.γ₂ '' Set.Ico 0 (2 * Real.pi)) ≤ ENNReal.ofReal (2 * Real.pi + 2 * Real.pi * η) := by
  have huc := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).uniformContinuousOn_of_continuous
    F.continuous_γ₂'.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := huc η hη_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.pi / δ₀)
  let M : ℕ := max 1 N
  have hM_ge1 : 1 ≤ M := le_max_left 1 N
  have hM_pos : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  let δ : ℝ := Real.pi / M
  have hδ_pos : 0 < δ := div_pos Real.pi_pos hM_pos
  have hδ_lt : δ < δ₀ := by
    dsimp [δ]
    rw [div_lt_iff₀ hM_pos]
    have hNM : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right 1 N
    have h1 : Real.pi < (N : ℝ) * δ₀ := (div_lt_iff₀ hδ₀_pos).mp hN
    nlinarith
  have h2Mδ : ((2 * M : ℕ) : ℝ) * δ = 2 * Real.pi := by
    dsimp [δ]; push_cast; field_simp [hM_pos.ne']
  let a : ℕ → ℝ := fun j => (j : ℝ) * δ
  let b : ℕ → ℝ := fun j => ((j + 1 : ℕ) : ℝ) * δ
  let I : ℕ → Set ℝ := fun j => Set.Ico (a j) (b j)
  have hba : ∀ j, b j - a j = δ := fun j => by dsimp [a, b]; push_cast; ring
  have hunion : (⋃ j ∈ Finset.range (2 * M), I j) = Set.Ico 0 (2 * Real.pi) := by
    ext t
    simp only [Set.mem_iUnion, Finset.mem_range, I, Set.mem_Ico]
    constructor
    · rintro ⟨j, hj, hlo, hhi⟩
      refine ⟨by have ha0 : 0 ≤ a j := by dsimp [a]; positivity
                 linarith, ?_⟩
      have hj_le : ((j + 1 : ℕ) : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ 2 * M)
      have hb_le : b j ≤ 2 * Real.pi := by rw [← h2Mδ]; dsimp [b]; nlinarith
      linarith
    · rintro ⟨ht0, ht2pi⟩
      let j : ℕ := ⌊t / δ⌋₊
      have htd_nn : 0 ≤ t / δ := div_nonneg ht0 hδ_pos.le
      have htd_lt : t / δ < (2 * M : ℕ) := by rw [div_lt_iff₀ hδ_pos, h2Mδ]; exact ht2pi
      have hj_lt : j < 2 * M := (Nat.floor_lt htd_nn).mpr htd_lt
      refine ⟨j, hj_lt, ?_, ?_⟩
      · dsimp [a]; have := Nat.floor_le htd_nn; rwa [le_div_iff₀ hδ_pos] at this
      · dsimp [b]; have := Nat.lt_floor_add_one (t / δ); push_cast; rwa [div_lt_iff₀ hδ_pos] at this
  have hdisj : (Finset.range (2 * M) : Set ℕ).PairwiseDisjoint (fun j => F.γ₂ '' I j) := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro y ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, hEq⟩
    have ht₁_mem : t₁ ∈ Set.Ico 0 (2 * Real.pi) := by rw [← hunion]; exact Set.mem_biUnion hj₁ ht₁
    have ht₂_mem : t₂ ∈ Set.Ico 0 (2 * Real.pi) := by rw [← hunion]; exact Set.mem_biUnion hj₂ ht₂
    have ht_eq : t₁ = t₂ := F.γ₂_injOn ht₁_mem ht₂_mem hEq.symm
    subst ht_eq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ((j₁ + 1 : ℕ) : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast (by omega : j₁ + 1 ≤ j₂)
      have : b j₁ ≤ a j₂ := by dsimp [a, b]; nlinarith
      linarith [ht₁.2, ht₂.1]
    · have hle : ((j₂ + 1 : ℕ) : ℝ) ≤ (j₁ : ℝ) := by exact_mod_cast (by omega : j₂ + 1 ≤ j₁)
      have : b j₂ ≤ a j₁ := by dsimp [a, b]; nlinarith
      linarith [ht₂.2, ht₁.1]
  have hmeas_piece : ∀ j ∈ Finset.range (2 * M), MeasurableSet (F.γ₂ '' I j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hdiff_eq : F.γ₂ '' I j = (F.γ₂ '' Set.Icc (a j) (b j)) \ {F.γ₂ (b j)} := by
      ext y
      simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff, I, Set.mem_Ico, Set.mem_Icc]
      constructor
      · rintro ⟨t, ⟨hlo, hhi⟩, rfl⟩
        refine ⟨⟨t, ⟨hlo, hhi.le⟩, rfl⟩, fun hEq => ?_⟩
        have ht_mem : t ∈ Set.Ico 0 (2 * Real.pi) := by
          rw [← hunion]; exact Set.mem_biUnion (Finset.mem_range.mpr hj) ⟨hlo, hhi⟩
        by_cases hlast : j + 1 < 2 * M
        · have hb_mem : b j ∈ Set.Ico 0 (2 * Real.pi) := by
            refine ⟨by dsimp [b]; positivity, ?_⟩
            have hlt : ((j + 1 : ℕ) : ℝ) < ((2 * M : ℕ) : ℝ) := by exact_mod_cast hlast
            rw [← h2Mδ]; dsimp [b]; nlinarith
          have := F.γ₂_injOn ht_mem hb_mem hEq
          linarith
        · have hj_eq : j + 1 = 2 * M := by omega
          have hb_2pi : b j = 2 * Real.pi := by rw [← h2Mδ]; dsimp [b]; rw [hj_eq]
          rw [hb_2pi, F.γ₂_two_pi] at hEq
          have h0_mem : (0 : ℝ) ∈ Set.Ico 0 (2 * Real.pi) := ⟨le_rfl, by linarith [Real.pi_pos]⟩
          have ht0 : t = 0 := F.γ₂_injOn ht_mem h0_mem hEq
          have hj_pos : 0 < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
          have ha_pos : 0 < a j := by dsimp [a]; positivity
          linarith
      · rintro ⟨⟨t, ⟨hlo, hhi⟩, rfl⟩, hne⟩
        refine ⟨t, ⟨hlo, lt_of_le_of_ne hhi ?_⟩, rfl⟩
        intro ht_eq; exact hne (congrArg F.γ₂ ht_eq)
    rw [hdiff_eq]
    exact (isCompact_Icc.image F.continuous_γ₂).isClosed.measurableSet.diff (measurableSet_singleton _)
  have hsum_meas : μH[1] (F.γ₂ '' Set.Ico 0 (2 * Real.pi)) =
      ∑ j ∈ Finset.range (2 * M), μH[1] (F.γ₂ '' I j) := by
    rw [← hunion, Set.image_iUnion₂]
    exact measure_biUnion_finset hdisj hmeas_piece
  have hpiece : ∀ j ∈ Finset.range (2 * M),
      ENNReal.ofReal ((F.ρ (a j) - η) * δ) ≤ μH[1] (F.γ₂ '' I j) ∧
      μH[1] (F.γ₂ '' I j) ≤ ENNReal.ofReal ((F.ρ (a j) + η) * δ) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hI_sub : I j ⊆ Set.Icc 0 (2 * Real.pi) := by
      intro t ht
      have h1 := Set.mem_Ico.mp (by rw [← hunion]; exact Set.mem_biUnion (Finset.mem_range.mpr hj) ht)
      exact ⟨h1.1, h1.2.le⟩
    have haj_mem : a j ∈ Set.Icc 0 (2 * Real.pi) := by
      refine ⟨by dsimp [a]; positivity, ?_⟩
      have hle : (j : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ 2 * M)
      rw [← h2Mδ]; dsimp [a]; nlinarith
    have hvar : ∀ x ∈ I j, ‖F.γ₂' x - F.γ₂' (a j)‖ ≤ η := by
      intro x hx
      have hdist : dist x (a j) < δ₀ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
        linarith [hx.2, hba j]
      exact (hδ₀ x (hI_sub hx) (a j) haj_mem hdist).le
    have hpb := F.hausdorff_piece_bounds hη_pos.le hη_lt hvar
    rwa [hba j] at hpb
  have hsum_ρ : ∑ j ∈ Finset.range (2 * M), F.ρ (a j) = 2 * (M : ℝ) := by
    have hsplit : ∑ j ∈ Finset.range (2 * M), F.ρ (a j) =
        ∑ j ∈ Finset.range M, F.ρ (a j) + ∑ j ∈ Finset.range M, F.ρ (a (M + j)) := by
      rw [two_mul, Finset.sum_range_add]
    rw [hsplit, ← Finset.sum_add_distrib]
    have hpair : ∀ j ∈ Finset.range M, F.ρ (a j) + F.ρ (a (M + j)) = 2 := by
      intro j _
      have haj : a (M + j) = a j + Real.pi := by
        dsimp [a, δ]; push_cast; field_simp [hM_pos.ne']; ring
      rw [haj, add_comm]
      exact F.ρ_antipodal (a j)
    rw [Finset.sum_congr rfl hpair, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [hsum_meas]
  constructor
  · calc
      ENNReal.ofReal (2 * Real.pi - 2 * Real.pi * η)
          = ENNReal.ofReal (∑ j ∈ Finset.range (2 * M), (F.ρ (a j) - η) * δ) := by
            congr 1
            rw [← Finset.sum_mul, Finset.sum_sub_distrib, hsum_ρ, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul]
            dsimp [δ]; push_cast; field_simp [hM_pos.ne']
      _ = ∑ j ∈ Finset.range (2 * M), ENNReal.ofReal ((F.ρ (a j) - η) * δ) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro j _; exact mul_nonneg (by linarith [F.ρ_ge (a j)]) hδ_pos.le
      _ ≤ ∑ j ∈ Finset.range (2 * M), μH[1] (F.γ₂ '' I j) :=
            Finset.sum_le_sum fun j hj => (hpiece j hj).1
  · calc
      ∑ j ∈ Finset.range (2 * M), μH[1] (F.γ₂ '' I j)
          ≤ ∑ j ∈ Finset.range (2 * M), ENNReal.ofReal ((F.ρ (a j) + η) * δ) :=
            Finset.sum_le_sum fun j hj => (hpiece j hj).2
      _ = ENNReal.ofReal (∑ j ∈ Finset.range (2 * M), (F.ρ (a j) + η) * δ) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro j _; exact mul_nonneg (by linarith [F.ρ_ge (a j)]) hδ_pos.le
      _ = ENNReal.ofReal (2 * Real.pi + 2 * Real.pi * η) := by
            congr 1
            rw [← Finset.sum_mul, Finset.sum_add_distrib, hsum_ρ, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul]
            dsimp [δ]; push_cast; field_simp [hM_pos.ne']

lemma hausdorff_γ₂_eq : μH[1] (F.γ₂ '' Set.Ico 0 (2 * Real.pi)) = ENNReal.ofReal (2 * Real.pi) := by
  have hfin : μH[1] (F.γ₂ '' Set.Ico 0 (2 * Real.pi)) ≠ ⊤ := by
    have hle := (F.hausdorff_γ₂_bounds (η := 1 / 20) (by norm_num) (by norm_num)).2
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  let L : ℝ := (μH[1] (F.γ₂ '' Set.Ico 0 (2 * Real.pi))).toReal
  have hL_eq : μH[1] (F.γ₂ '' Set.Ico 0 (2 * Real.pi)) = ENNReal.ofReal L :=
    (ENNReal.ofReal_toReal hfin).symm
  rw [hL_eq]
  congr 1
  by_contra hne
  have habs_pos : 0 < |L - 2 * Real.pi| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let η : ℝ := min (1 / 20) (|L - 2 * Real.pi| / (4 * Real.pi))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos habs_pos (by linarith [Real.pi_pos]))
  have hη_lt : η < 1 / 10 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hη_le : η ≤ |L - 2 * Real.pi| / (4 * Real.pi) := min_le_right _ _
  obtain ⟨hlo, hhi⟩ := F.hausdorff_γ₂_bounds hη_pos hη_lt
  rw [hL_eq] at hlo hhi
  have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
  have hlo' : 2 * Real.pi - 2 * Real.pi * η ≤ L :=
    (ENNReal.ofReal_le_ofReal_iff hL_nn).mp hlo
  have hhi' : L ≤ 2 * Real.pi + 2 * Real.pi * η :=
    (ENNReal.ofReal_le_ofReal_iff (by nlinarith [Real.pi_pos])).mp hhi
  have habs_le : |L - 2 * Real.pi| ≤ 2 * Real.pi * η := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2pi_η : 2 * Real.pi * η ≤ |L - 2 * Real.pi| / 2 := by
    have := mul_le_mul_of_nonneg_left hη_le (by linarith [Real.pi_pos] : 0 ≤ 2 * Real.pi)
    have hsimp : 2 * Real.pi * (|L - 2 * Real.pi| / (4 * Real.pi)) = |L - 2 * Real.pi| / 2 := by
      field_simp [Real.pi_pos.ne']; ring
    linarith
  linarith

end OrthoFrame

lemma shadowPerimeter_eq {u : Space} (hu : ‖u‖ = 1) :
    shadowPerimeter K u = ENNReal.ofReal (2 * Real.pi) := by
  obtain ⟨F⟩ := exists_orthoFrame hu
  rw [F.shadowPerimeter_eq_hausdorff_frontier, F.frontier_S₂_eq, F.hausdorff_γ₂_eq]

end

end OMA.Mo450249Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450249.main) := by
  intro hmain
  exact OMA.Mo450249Disproof.K_not_closedBall
    (hmain OMA.Mo450249Disproof.K
      OMA.Mo450249Disproof.K_compact
      OMA.Mo450249Disproof.K_convex
      OMA.Mo450249Disproof.K_interior_nonempty
      ⟨ENNReal.ofReal (2 * Real.pi), fun _ hu => OMA.Mo450249Disproof.shadowPerimeter_eq hu⟩)
