import OMAStatements.S_wp_eden_s_conjecture

-- Credit: @dzako

/-!
# Counterexample to Eden's Conjecture (`wp-eden-s-conjecture`)

We construct a smooth (`C^∞`, globally Lipschitz) autonomous ODE vector field `fVec` on `ℝ³`
(`E 3 = EuclideanSpace ℝ (Fin 3)`) whose global flow `φFlow` admits the nonempty, compact,
connected horizontal closed unit disk `KDisk = {x | x₀² + x₁² ≤ 1 ∧ x₂ = 0}` as its global
attractor:
* `0 ∈ KDisk` is the unique equilibrium (`fVec x = 0 ↔ x = 0`), with eigenvalues `1 ± i, -10`
  and local Lyapunov (Kaplan–Yorke) dimension `≤ 5 / 2` (in fact `11 / 5`).
* Every non-stationary periodic point lies on the boundary unit circle `ΓCircle`, which is a
  Lyapunov-stable limit cycle, so there are **no** unstable periodic orbits anywhere in `ℝ³`.
* At `xStar = (1, 0, 0) ∈ KDisk`, the time-`t` linearized flow is orthogonal (`(Dfᵗ)ᵀ Dfᵗ = I₃`),
  so all finite-time Lyapunov exponents vanish and `localLyapunovDim φFlow xStar = 3`.

Hence `sSup (localLyapunovDim φFlow '' KDisk) = 3`, whereas at the sole candidate point `0`
allowed by Eden's conjecture we have `localLyapunovDim φFlow 0 ≤ 5 / 2 < 3`.
-/

namespace EdenCounterexample

open OMA.S_wp_eden_s_conjecture Filter Metric Set Topology MeasureTheory

/-! ### Section 1: Coordinates on `E 3` and the smooth globally Lipschitz vector field `fVec` -/

noncomputable def vec3 (a b c : ℝ) : E 3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![a, b, c]

@[simp] lemma vec3_apply_0 (a b c : ℝ) : vec3 a b c 0 = a := rfl
@[simp] lemma vec3_apply_1 (a b c : ℝ) : vec3 a b c 1 = b := rfl
@[simp] lemma vec3_apply_2 (a b c : ℝ) : vec3 a b c 2 = c := rfl

noncomputable def proj3 (i : Fin 3) : E 3 →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) i

@[simp] lemma proj3_apply (i : Fin 3) (x : E 3) : proj3 i x = x i := rfl

lemma ext_E3 {x y : E 3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption

lemma norm_sq_E3 (x : E 3) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

lemma norm_vec3_le (a b c : ℝ) : ‖vec3 a b c‖ ≤ |a| + |b| + |c| := by
  have hnonneg : 0 ≤ |a| + |b| + |c| := by positivity
  rw [← sq_le_sq₀ (norm_nonneg _) hnonneg, norm_sq_E3]
  simp only [vec3_apply_0, vec3_apply_1, vec3_apply_2]
  have ha : a ^ 2 = |a| ^ 2 := (sq_abs a).symm
  have hb : b ^ 2 = |b| ^ 2 := (sq_abs b).symm
  have hc : c ^ 2 = |c| ^ 2 := (sq_abs c).symm
  nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]

lemma abs_coord_le_norm (x : E 3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  have h := norm_sq_E3 x
  have hnn : 0 ≤ ‖x‖ := norm_nonneg x
  rw [← sq_le_sq₀ (abs_nonneg _) hnn, sq_abs]
  fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

noncomputable def vec3CLM (L0 L1 L2 : E 3 →L[ℝ] ℝ) : E 3 →L[ℝ] E 3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![L0, L1, L2])

@[simp] lemma vec3CLM_apply (L0 L1 L2 : E 3 →L[ℝ] ℝ) (h : E 3) :
    vec3CLM L0 L1 L2 h = vec3 (L0 h) (L1 h) (L2 h) := by
  apply ext_E3 <;> rfl

lemma hasFDerivAt_vec3 {g0 g1 g2 : E 3 → ℝ} {L0 L1 L2 : E 3 →L[ℝ] ℝ} {x : E 3}
    (h0 : HasFDerivAt g0 L0 x) (h1 : HasFDerivAt g1 L1 x) (h2 : HasFDerivAt g2 L2 x) :
    HasFDerivAt (fun y => vec3 (g0 y) (g1 y) (g2 y)) (vec3CLM L0 L1 L2) x := by
  have hp : HasFDerivAt (fun y : E 3 => ![g0 y, g1 y, g2 y]) (ContinuousLinearMap.pi ![L0, L1, L2]) x := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x hp

lemma hasDerivAt_vec3 {g0 g1 g2 : ℝ → ℝ} {v0 v1 v2 t : ℝ}
    (h0 : HasDerivAt g0 v0 t) (h1 : HasDerivAt g1 v1 t) (h2 : HasDerivAt g2 v2 t) :
    HasDerivAt (fun s => vec3 (g0 s) (g1 s) (g2 s)) (vec3 v0 v1 v2) t := by
  have hp : HasDerivAt (fun s : ℝ => ![g0 s, g1 s, g2 s]) ![v0, v1, v2] t := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hp

lemma hasDerivAt_coord {γ : ℝ → E 3} {v : E 3} {t : ℝ} (h : HasDerivAt γ v t) (i : Fin 3) :
    HasDerivAt (fun s => γ s i) (v i) t := by
  simpa [Function.comp_def] using (proj3 i).hasFDerivAt.comp_hasDerivAt t h

noncomputable def rSq (x : E 3) : ℝ := (x 0) ^ 2 + (x 1) ^ 2

lemma rSq_nonneg (x : E 3) : 0 ≤ rSq x := by
  unfold rSq; positivity

lemma rSq_contDiff : ContDiff ℝ (⊤ : ℕ∞) rSq := by
  unfold rSq
  exact ((proj3 0).contDiff.pow 2).add ((proj3 1).contDiff.pow 2)

lemma hasFDerivAt_rSq (x : E 3) :
    HasFDerivAt rSq ((2 * x 0) • proj3 0 + (2 * x 1) • proj3 1) x := by
  have h0 := ((proj3 0).hasFDerivAt (x := x)).pow 2
  have h1 := ((proj3 1).hasFDerivAt (x := x)).pow 2
  exact (h0.add h1).congr_fderiv (by ext h; simp)

/- Scalar rational building blocks -/
noncomputable def gRad (s : ℝ) : ℝ := (s - 1) ^ 3 / (1 + (s - 1) ^ 4)
noncomputable def gRad' (s : ℝ) : ℝ :=
  (s - 1) ^ 2 * (3 - (s - 1) ^ 4) / (1 + (s - 1) ^ 4) ^ 2

noncomputable def aRad (s : ℝ) : ℝ := (s - 1) ^ 2 / (1 + (s - 1) ^ 4)
noncomputable def aRad' (s : ℝ) : ℝ :=
  2 * (s - 1) * (1 - (s - 1) ^ 4) / (1 + (s - 1) ^ 4) ^ 2

noncomputable def bVert (z : ℝ) : ℝ := z / (1 + z ^ 2)
noncomputable def bVert' (z : ℝ) : ℝ := (1 - z ^ 2) / (1 + z ^ 2) ^ 2

noncomputable def cVert (z : ℝ) : ℝ := z ^ 3 / (1 + z ^ 2)
noncomputable def cVert' (z : ℝ) : ℝ := z ^ 2 * (3 + z ^ 2) / (1 + z ^ 2) ^ 2

lemma one_add_pow4_pos (w : ℝ) : 0 < 1 + w ^ 4 := by positivity
lemma one_add_sq_pos (z : ℝ) : 0 < 1 + z ^ 2 := by positivity

lemma abs_pow4 (w : ℝ) : |w| ^ 4 = w ^ 4 := by
  calc |w| ^ 4 = (|w| ^ 2) ^ 2 := by ring
    _ = (w ^ 2) ^ 2 := by rw [sq_abs]
    _ = w ^ 4 := by ring

lemma gRad_contDiff : ContDiff ℝ (⊤ : ℕ∞) gRad := by
  unfold gRad
  exact ((contDiff_id.sub contDiff_const).pow 3).div
    (contDiff_const.add ((contDiff_id.sub contDiff_const).pow 4))
    (fun s => (one_add_pow4_pos (s - 1)).ne')

lemma aRad_contDiff : ContDiff ℝ (⊤ : ℕ∞) aRad := by
  unfold aRad
  exact ((contDiff_id.sub contDiff_const).pow 2).div
    (contDiff_const.add ((contDiff_id.sub contDiff_const).pow 4))
    (fun s => (one_add_pow4_pos (s - 1)).ne')

lemma bVert_contDiff : ContDiff ℝ (⊤ : ℕ∞) bVert := by
  unfold bVert
  exact contDiff_id.div (contDiff_const.add (contDiff_id.pow 2))
    (fun z => (one_add_sq_pos z).ne')

lemma cVert_contDiff : ContDiff ℝ (⊤ : ℕ∞) cVert := by
  unfold cVert
  exact (contDiff_id.pow 3).div (contDiff_const.add (contDiff_id.pow 2))
    (fun z => (one_add_sq_pos z).ne')

lemma hasDerivAt_gRad (s : ℝ) : HasDerivAt gRad (gRad' s) s := by
  have hw : HasDerivAt (fun u : ℝ => u - 1) 1 s := (hasDerivAt_id s).sub_const 1
  have hnum : HasDerivAt (fun u : ℝ => (u - 1) ^ 3) (3 * (s - 1) ^ 2 * 1) s := hw.pow 3
  have hden : HasDerivAt (fun u : ℝ => 1 + (u - 1) ^ 4) (4 * (s - 1) ^ 3 * 1) s :=
    (hw.pow 4).const_add 1
  have hne : 1 + (s - 1) ^ 4 ≠ 0 := (one_add_pow4_pos (s - 1)).ne'
  exact (hnum.div hden hne).congr_deriv (by unfold gRad'; ring)

lemma hasDerivAt_aRad (s : ℝ) : HasDerivAt aRad (aRad' s) s := by
  have hw : HasDerivAt (fun u : ℝ => u - 1) 1 s := (hasDerivAt_id s).sub_const 1
  have hnum : HasDerivAt (fun u : ℝ => (u - 1) ^ 2) (2 * (s - 1) ^ 1 * 1) s := hw.pow 2
  have hden : HasDerivAt (fun u : ℝ => 1 + (u - 1) ^ 4) (4 * (s - 1) ^ 3 * 1) s :=
    (hw.pow 4).const_add 1
  have hne : 1 + (s - 1) ^ 4 ≠ 0 := (one_add_pow4_pos (s - 1)).ne'
  exact (hnum.div hden hne).congr_deriv (by unfold aRad'; ring)

lemma hasDerivAt_bVert (z : ℝ) : HasDerivAt bVert (bVert' z) z := by
  have hnum : HasDerivAt (fun u : ℝ => u) 1 z := hasDerivAt_id z
  have hden : HasDerivAt (fun u : ℝ => 1 + u ^ 2) (2 * z ^ 1 * 1) z :=
    ((hasDerivAt_id z).pow 2).const_add 1
  have hne : 1 + z ^ 2 ≠ 0 := (one_add_sq_pos z).ne'
  exact (hnum.div hden hne).congr_deriv (by unfold bVert'; ring)

lemma hasDerivAt_cVert (z : ℝ) : HasDerivAt cVert (cVert' z) z := by
  have hnum : HasDerivAt (fun u : ℝ => u ^ 3) (3 * z ^ 2 * 1) z := (hasDerivAt_id z).pow 3
  have hden : HasDerivAt (fun u : ℝ => 1 + u ^ 2) (2 * z ^ 1 * 1) z :=
    ((hasDerivAt_id z).pow 2).const_add 1
  have hne : 1 + z ^ 2 ≠ 0 := (one_add_sq_pos z).ne'
  exact (hnum.div hden hne).congr_deriv (by unfold cVert'; ring)

/- Global bounds on scalar building blocks -/
lemma abs_gRad_le (s : ℝ) : |gRad s| ≤ 1 := by
  unfold gRad
  set w := s - 1
  rw [abs_div, abs_of_pos (one_add_pow4_pos w), div_le_one (one_add_pow4_pos w), abs_pow]
  have h1 := abs_pow4 w
  rcases le_total |w| 1 with hw | hw
  · have h3 : |w| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg w) hw
    linarith [show 0 ≤ w ^ 4 by positivity]
  · have h3 : |w| ^ 3 ≤ |w| ^ 4 := pow_le_pow_right₀ hw (by norm_num)
    linarith

lemma mul_abs_gRad'_le {s : ℝ} (hs : 0 ≤ s) : s * |gRad' s| ≤ 8 := by
  unfold gRad'
  set w := s - 1
  have hden : 0 < (1 + w ^ 4) ^ 2 := by positivity
  rw [abs_div, abs_of_pos hden, mul_div_assoc', div_le_iff₀ hden, abs_mul, abs_of_nonneg (sq_nonneg w)]
  have hw4 := abs_pow4 w
  have hw2 : |w| ^ 2 = w ^ 2 := sq_abs w
  have hs_le : s ≤ |w| + 1 := by linarith [le_abs_self w]
  have h3w4 : |3 - w ^ 4| ≤ 3 + w ^ 4 := by
    calc |3 - w ^ 4| ≤ |(3 : ℝ)| + |-(w ^ 4)| := abs_add_le 3 (-(w ^ 4))
      _ = 3 + w ^ 4 := by simp [abs_of_nonneg (show 0 ≤ w ^ 4 by positivity)]
  have hprod : s * (w ^ 2 * |3 - w ^ 4|) ≤ (|w| + 1) * (|w| ^ 2 * (3 + |w| ^ 4)) := by
    rw [hw2, hw4]
    exact mul_le_mul hs_le (mul_le_mul_of_nonneg_left h3w4 (sq_nonneg w)) (by positivity) (by positivity)
  have hpoly : (|w| + 1) * (|w| ^ 2 * (3 + |w| ^ 4)) ≤ 8 * (1 + w ^ 4) ^ 2 := by
    rw [← hw4]
    set u := |w|
    have hu : 0 ≤ u := abs_nonneg w
    nlinarith [sq_nonneg (u - 1), sq_nonneg (u ^ 2 - 1), sq_nonneg (u ^ 3 - u), sq_nonneg (u ^ 4 - u ^ 3)]
  exact hprod.trans hpoly

lemma abs_aRad_le (s : ℝ) : |aRad s| ≤ 1 := by
  unfold aRad
  set w := s - 1
  rw [abs_div, abs_of_pos (one_add_pow4_pos w), div_le_one (one_add_pow4_pos w), abs_of_nonneg (sq_nonneg w)]
  nlinarith [sq_nonneg (w ^ 2 - 1), sq_nonneg w]

lemma coord_abs_aRad'_le (x : E 3) (i : Fin 2) :
    |2 * x (Fin.castLE (by decide) i) * aRad' (rSq x)| ≤ 8 := by
  unfold aRad'
  set s := rSq x
  set w := s - 1
  have hs : 0 ≤ s := rSq_nonneg x
  have hxi_sq : (x (Fin.castLE (by decide) i)) ^ 2 ≤ s := by
    dsimp [s, rSq]
    fin_cases i <;> dsimp [Fin.castLE] <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hxi : |x (Fin.castLE (by decide) i)| ≤ |w| + 1 := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
    have : s ≤ |w| + 1 := by linarith [le_abs_self w]
    nlinarith [abs_nonneg w]
  have hden : 0 < (1 + w ^ 4) ^ 2 := by positivity
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_div, abs_of_pos hden, mul_div_assoc', div_le_iff₀ hden]
  have hw4 := abs_pow4 w
  have h1w4 : |2 * w * (1 - w ^ 4)| ≤ 2 * |w| * (1 + |w| ^ 4) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hw4]
    calc |1 - w ^ 4| ≤ |(1 : ℝ)| + |-(w ^ 4)| := abs_add_le 1 (-(w ^ 4))
      _ = 1 + w ^ 4 := by simp [abs_of_nonneg (show 0 ≤ w ^ 4 by positivity)]
  have hprod : 2 * |x (Fin.castLE (by decide) i)| * |2 * w * (1 - w ^ 4)| ≤
      2 * (|w| + 1) * (2 * |w| * (1 + |w| ^ 4)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hxi (by norm_num)) h1w4 (by positivity) (by positivity)
  have hpoly : 2 * (|w| + 1) * (2 * |w| * (1 + |w| ^ 4)) ≤ 8 * (1 + w ^ 4) ^ 2 := by
    rw [← hw4]
    set u := |w|
    have hu : 0 ≤ u := abs_nonneg w
    nlinarith [sq_nonneg (u - 1), sq_nonneg (u ^ 2 - u), sq_nonneg (u ^ 2 - 1)]
  exact hprod.trans hpoly

lemma abs_bVert_le (z : ℝ) : |bVert z| ≤ 1 := by
  unfold bVert
  rw [abs_div, abs_of_pos (one_add_sq_pos z), div_le_one (one_add_sq_pos z)]
  nlinarith [sq_nonneg (|z| - 1), sq_abs z]

lemma abs_bVert'_le (z : ℝ) : |bVert' z| ≤ 1 := by
  unfold bVert'
  have hden : 0 < (1 + z ^ 2) ^ 2 := by positivity
  rw [abs_div, abs_of_pos hden, div_le_one hden]
  have h1 : |1 - z ^ 2| ≤ 1 + z ^ 2 := by
    calc |1 - z ^ 2| ≤ |(1 : ℝ)| + |-(z ^ 2)| := abs_add_le 1 (-(z ^ 2))
      _ = 1 + z ^ 2 := by simp [abs_of_nonneg (sq_nonneg z)]
  nlinarith [sq_nonneg z]

lemma abs_cVert'_le (z : ℝ) : |cVert' z| ≤ 3 := by
  unfold cVert'
  have hden : 0 < (1 + z ^ 2) ^ 2 := by positivity
  rw [abs_div, abs_of_pos hden, abs_of_nonneg (by positivity), div_le_iff₀ hden]
  nlinarith [sq_nonneg z]

/-- Our smooth vector field `fVec : E 3 → E 3`. -/
noncomputable def fVec (x : E 3) : E 3 :=
  vec3 (-2 * gRad (rSq x) * x 0 - x 1)
       (-2 * gRad (rSq x) * x 1 + x 0)
       (-20 * aRad (rSq x) * bVert (x 2) - cVert (x 2))

lemma fVec_contDiff_top : ContDiff ℝ (⊤ : ℕ∞) fVec := by
  unfold fVec vec3
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp ?_
  rw [contDiff_pi]
  intro i; fin_cases i
  · exact (((contDiff_const.mul (gRad_contDiff.comp rSq_contDiff)).mul
      (proj3 0).contDiff).sub (proj3 1).contDiff)
  · exact (((contDiff_const.mul (gRad_contDiff.comp rSq_contDiff)).mul
      (proj3 1).contDiff).add (proj3 0).contDiff)
  · exact (((contDiff_const.mul (aRad_contDiff.comp rSq_contDiff)).mul
      (bVert_contDiff.comp (proj3 2).contDiff)).sub
      (cVert_contDiff.comp (proj3 2).contDiff))

lemma fVec_contDiff_one : ContDiff ℝ 1 fVec := fVec_contDiff_top.of_le (WithTop.coe_le_coe.mpr le_top)
lemma fVec_contDiff_two : ContDiff ℝ 2 fVec := fVec_contDiff_top.of_le (WithTop.coe_le_coe.mpr le_top)

/- Explicit Fréchet derivative of `fVec` and global Lipschitz bound -/
noncomputable def dfL0 (x : E 3) : E 3 →L[ℝ] ℝ :=
  ((-2 * gRad (rSq x)) • proj3 0 +
    (x 0) • ((-2 : ℝ) • (gRad' (rSq x) • ((2 * x 0) • proj3 0 + (2 * x 1) • proj3 1)))) - proj3 1

noncomputable def dfL1 (x : E 3) : E 3 →L[ℝ] ℝ :=
  ((-2 * gRad (rSq x)) • proj3 1 +
    (x 1) • ((-2 : ℝ) • (gRad' (rSq x) • ((2 * x 0) • proj3 0 + (2 * x 1) • proj3 1)))) + proj3 0

noncomputable def dfL2 (x : E 3) : E 3 →L[ℝ] ℝ :=
  ((-20 * aRad (rSq x)) • (bVert' (x 2) • proj3 2) +
    (bVert (x 2)) • ((-20 : ℝ) • (aRad' (rSq x) • ((2 * x 0) • proj3 0 + (2 * x 1) • proj3 1)))) -
    (cVert' (x 2) • proj3 2)

noncomputable def dfCLM (x : E 3) : E 3 →L[ℝ] E 3 :=
  vec3CLM (dfL0 x) (dfL1 x) (dfL2 x)

lemma hasFDerivAt_fVec (x : E 3) : HasFDerivAt fVec (dfCLM x) x := by
  unfold fVec dfCLM dfL0 dfL1 dfL2
  have hg : HasFDerivAt (fun y : E 3 => -2 * gRad (rSq y))
      ((-2 : ℝ) • (gRad' (rSq x) • ((2 * x 0) • proj3 0 + (2 * x 1) • proj3 1))) x := by
    have h1 := (hasDerivAt_gRad (rSq x)).comp_hasFDerivAt x (hasFDerivAt_rSq x)
    simpa [Function.comp_def] using h1.const_mul (-2 : ℝ)
  have ha : HasFDerivAt (fun y : E 3 => -20 * aRad (rSq y))
      ((-20 : ℝ) • (aRad' (rSq x) • ((2 * x 0) • proj3 0 + (2 * x 1) • proj3 1))) x := by
    have h1 := (hasDerivAt_aRad (rSq x)).comp_hasFDerivAt x (hasFDerivAt_rSq x)
    simpa [Function.comp_def] using h1.const_mul (-20 : ℝ)
  have hb : HasFDerivAt (fun y : E 3 => bVert (y 2)) (bVert' (x 2) • proj3 2) x := by
    simpa [Function.comp_def] using (hasDerivAt_bVert (x 2)).comp_hasFDerivAt x (proj3 2).hasFDerivAt
  have hc : HasFDerivAt (fun y : E 3 => cVert (y 2)) (cVert' (x 2) • proj3 2) x := by
    simpa [Function.comp_def] using (hasDerivAt_cVert (x 2)).comp_hasFDerivAt x (proj3 2).hasFDerivAt
  refine hasFDerivAt_vec3 ?_ ?_ ?_
  · exact (hg.mul (proj3 0).hasFDerivAt).sub (proj3 1).hasFDerivAt
  · exact (hg.mul (proj3 1).hasFDerivAt).add (proj3 0).hasFDerivAt
  · exact (ha.mul hb).sub hc

lemma norm_dfCLM_le (x : E 3) : ‖dfCLM x‖ ≤ 500 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun h => ?_
  rw [dfCLM, vec3CLM_apply]
  have hvec := norm_vec3_le (dfL0 x h) (dfL1 x h) (dfL2 x h)
  have hh0 : |h 0| ≤ ‖h‖ := abs_coord_le_norm h 0
  have hh1 : |h 1| ≤ ‖h‖ := abs_coord_le_norm h 1
  have hh2 : |h 2| ≤ ‖h‖ := abs_coord_le_norm h 2
  set s := rSq x
  have hs : 0 ≤ s := rSq_nonneg x
  have hg0 : |gRad s| ≤ 1 := abs_gRad_le s
  have hg1 : s * |gRad' s| ≤ 8 := mul_abs_gRad'_le hs
  have hx0_sq : (x 0) ^ 2 ≤ s := by dsimp [s, rSq]; nlinarith [sq_nonneg (x 1)]
  have hx1_sq : (x 1) ^ 2 ≤ s := by dsimp [s, rSq]; nlinarith [sq_nonneg (x 0)]
  have hx01 : |2 * x 0 * x 1| ≤ s := by
    dsimp [s, rSq]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 + x 1)]
  have hb0 : |dfL0 x h| ≤ 51 * ‖h‖ := by
    have heq : dfL0 x h = (-2 * gRad s - 4 * (x 0) ^ 2 * gRad' s) * h 0 +
        (-2 * (2 * x 0 * x 1) * gRad' s - 1) * h 1 := by
      simp [dfL0, s]; ring
    rw [heq]
    have c1 : |-2 * gRad s - 4 * (x 0) ^ 2 * gRad' s| ≤ 34 := by
      calc |-2 * gRad s - 4 * (x 0) ^ 2 * gRad' s|
          ≤ |-2 * gRad s| + |-(4 * (x 0) ^ 2 * gRad' s)| := abs_add_le _ _
        _ = 2 * |gRad s| + 4 * (x 0) ^ 2 * |gRad' s| := by
            simp [abs_mul, abs_of_nonneg (sq_nonneg (x 0))]
        _ ≤ 2 * 1 + 4 * (s * |gRad' s|) := by
            linarith [mul_le_mul_of_nonneg_right hx0_sq (abs_nonneg (gRad' s))]
        _ ≤ 34 := by linarith
    have c2 : |-2 * (2 * x 0 * x 1) * gRad' s - 1| ≤ 17 := by
      calc |-2 * (2 * x 0 * x 1) * gRad' s - 1|
          ≤ |-2 * (2 * x 0 * x 1) * gRad' s| + |(-1 : ℝ)| := abs_add_le _ _
        _ = 2 * |2 * x 0 * x 1| * |gRad' s| + 1 := by simp [abs_mul]
        _ ≤ 2 * (s * |gRad' s|) + 1 := by
            linarith [mul_le_mul_of_nonneg_right hx01 (abs_nonneg (gRad' s))]
        _ ≤ 17 := by linarith
    calc |(-2 * gRad s - 4 * (x 0) ^ 2 * gRad' s) * h 0 + (-2 * (2 * x 0 * x 1) * gRad' s - 1) * h 1|
        ≤ |(-2 * gRad s - 4 * (x 0) ^ 2 * gRad' s) * h 0| + |(-2 * (2 * x 0 * x 1) * gRad' s - 1) * h 1| :=
          abs_add_le _ _
      _ = |-2 * gRad s - 4 * (x 0) ^ 2 * gRad' s| * |h 0| +
          |-2 * (2 * x 0 * x 1) * gRad' s - 1| * |h 1| := by simp [abs_mul]
      _ ≤ 34 * ‖h‖ + 17 * ‖h‖ := add_le_add
          (mul_le_mul c1 hh0 (abs_nonneg _) (by norm_num))
          (mul_le_mul c2 hh1 (abs_nonneg _) (by norm_num))
      _ = 51 * ‖h‖ := by ring
  have hb1 : |dfL1 x h| ≤ 51 * ‖h‖ := by
    have heq : dfL1 x h = (-2 * (2 * x 0 * x 1) * gRad' s + 1) * h 0 +
        (-2 * gRad s - 4 * (x 1) ^ 2 * gRad' s) * h 1 := by
      simp [dfL1, s]; ring
    rw [heq]
    have c1 : |-2 * (2 * x 0 * x 1) * gRad' s + 1| ≤ 17 := by
      calc |-2 * (2 * x 0 * x 1) * gRad' s + 1|
          ≤ |-2 * (2 * x 0 * x 1) * gRad' s| + |(1 : ℝ)| := abs_add_le _ _
        _ = 2 * |2 * x 0 * x 1| * |gRad' s| + 1 := by simp [abs_mul]
        _ ≤ 2 * (s * |gRad' s|) + 1 := by
            linarith [mul_le_mul_of_nonneg_right hx01 (abs_nonneg (gRad' s))]
        _ ≤ 17 := by linarith
    have c2 : |-2 * gRad s - 4 * (x 1) ^ 2 * gRad' s| ≤ 34 := by
      calc |-2 * gRad s - 4 * (x 1) ^ 2 * gRad' s|
          ≤ |-2 * gRad s| + |-(4 * (x 1) ^ 2 * gRad' s)| := abs_add_le _ _
        _ = 2 * |gRad s| + 4 * (x 1) ^ 2 * |gRad' s| := by
            simp [abs_mul, abs_of_nonneg (sq_nonneg (x 1))]
        _ ≤ 2 * 1 + 4 * (s * |gRad' s|) := by
            linarith [mul_le_mul_of_nonneg_right hx1_sq (abs_nonneg (gRad' s))]
        _ ≤ 34 := by linarith
    calc |(-2 * (2 * x 0 * x 1) * gRad' s + 1) * h 0 + (-2 * gRad s - 4 * (x 1) ^ 2 * gRad' s) * h 1|
        ≤ |(-2 * (2 * x 0 * x 1) * gRad' s + 1) * h 0| + |(-2 * gRad s - 4 * (x 1) ^ 2 * gRad' s) * h 1| :=
          abs_add_le _ _
      _ = |-2 * (2 * x 0 * x 1) * gRad' s + 1| * |h 0| +
          |-2 * gRad s - 4 * (x 1) ^ 2 * gRad' s| * |h 1| := by simp [abs_mul]
      _ ≤ 17 * ‖h‖ + 34 * ‖h‖ := add_le_add
          (mul_le_mul c1 hh0 (abs_nonneg _) (by norm_num))
          (mul_le_mul c2 hh1 (abs_nonneg _) (by norm_num))
      _ = 51 * ‖h‖ := by ring
  have hb2 : |dfL2 x h| ≤ 343 * ‖h‖ := by
    have heq : dfL2 x h = (-20 * bVert (x 2) * (2 * x 0 * aRad' s)) * h 0 +
        (-20 * bVert (x 2) * (2 * x 1 * aRad' s)) * h 1 +
        (-20 * aRad s * bVert' (x 2) - cVert' (x 2)) * h 2 := by
      simp [dfL2, s]; ring
    rw [heq]
    have ha0 := coord_abs_aRad'_le x 0
    have ha1 := coord_abs_aRad'_le x 1
    dsimp [Fin.castLE] at ha0 ha1
    have hbv := abs_bVert_le (x 2)
    have hbv' := abs_bVert'_le (x 2)
    have hcv' := abs_cVert'_le (x 2)
    have har := abs_aRad_le s
    have c0 : |-20 * bVert (x 2) * (2 * x 0 * aRad' s)| ≤ 160 := by
      rw [abs_mul, abs_mul, abs_of_neg (by norm_num : (-20 : ℝ) < 0), neg_neg]
      have := mul_le_mul hbv ha0 (abs_nonneg _) (by norm_num)
      linarith
    have c1 : |-20 * bVert (x 2) * (2 * x 1 * aRad' s)| ≤ 160 := by
      rw [abs_mul, abs_mul, abs_of_neg (by norm_num : (-20 : ℝ) < 0), neg_neg]
      have := mul_le_mul hbv ha1 (abs_nonneg _) (by norm_num)
      linarith
    have c2 : |-20 * aRad s * bVert' (x 2) - cVert' (x 2)| ≤ 23 := by
      calc |-20 * aRad s * bVert' (x 2) - cVert' (x 2)|
          ≤ |-20 * aRad s * bVert' (x 2)| + |-(cVert' (x 2))| := abs_add_le _ _
        _ = 20 * |aRad s| * |bVert' (x 2)| + |cVert' (x 2)| := by simp [abs_mul]
        _ ≤ 20 * 1 + 3 := by
            have := mul_le_mul har hbv' (abs_nonneg _) (by norm_num)
            linarith
        _ = 23 := by norm_num
    calc |(-20 * bVert (x 2) * (2 * x 0 * aRad' s)) * h 0 +
          (-20 * bVert (x 2) * (2 * x 1 * aRad' s)) * h 1 +
          (-20 * aRad s * bVert' (x 2) - cVert' (x 2)) * h 2|
        ≤ |(-20 * bVert (x 2) * (2 * x 0 * aRad' s)) * h 0 +
            (-20 * bVert (x 2) * (2 * x 1 * aRad' s)) * h 1| +
          |(-20 * aRad s * bVert' (x 2) - cVert' (x 2)) * h 2| := abs_add_le _ _
      _ ≤ |(-20 * bVert (x 2) * (2 * x 0 * aRad' s)) * h 0| +
          |(-20 * bVert (x 2) * (2 * x 1 * aRad' s)) * h 1| +
          |(-20 * aRad s * bVert' (x 2) - cVert' (x 2)) * h 2| :=
            add_le_add (abs_add_le _ _) le_rfl
      _ = |-20 * bVert (x 2) * (2 * x 0 * aRad' s)| * |h 0| +
          |-20 * bVert (x 2) * (2 * x 1 * aRad' s)| * |h 1| +
          |-20 * aRad s * bVert' (x 2) - cVert' (x 2)| * |h 2| := by simp [abs_mul]
      _ ≤ 160 * ‖h‖ + 160 * ‖h‖ + 23 * ‖h‖ := add_le_add
          (add_le_add (mul_le_mul c0 hh0 (abs_nonneg _) (by norm_num))
                      (mul_le_mul c1 hh1 (abs_nonneg _) (by norm_num)))
          (mul_le_mul c2 hh2 (abs_nonneg _) (by norm_num))
      _ = 343 * ‖h‖ := by ring
  linarith [norm_nonneg h]

lemma fVec_lipschitz : LipschitzWith (500 : NNReal) fVec := by
  refine lipschitzWith_of_nnnorm_fderiv_le (fVec_contDiff_one.differentiable one_ne_zero) fun x => ?_
  rw [← NNReal.coe_le_coe, coe_nnnorm, (hasFDerivAt_fVec x).fderiv]
  exact norm_dfCLM_le x

/-! ### Section 2: Global autonomous ODE flow `φFlow : ℝ → E 3 → E 3` -/

noncomputable def δFlow : ℝ := 1 / 1000

lemma δFlow_pos : 0 < δFlow := by unfold δFlow; norm_num

lemma mul_δFlow_eq_half : (500 : ℝ) * δFlow = 1 / 2 := by unfold δFlow; norm_num

abbrev Iδ : Type := Set.Icc (-δFlow) δFlow
abbrev PathSpace : Type := BoundedContinuousFunction Iδ (E 3)

instance : Nonempty PathSpace := ⟨BoundedContinuousFunction.const Iδ 0⟩

noncomputable def clampδ (s : ℝ) : Iδ :=
  ⟨max (-δFlow) (min δFlow s), ⟨le_max_left _ _, max_le (by linarith [δFlow_pos]) (min_le_left _ _)⟩⟩

lemma clampδ_continuous : Continuous clampδ :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

lemma clampδ_coe_eq {s : ℝ} (hs : |s| ≤ δFlow) : (clampδ s : ℝ) = s := by
  rcases abs_le.mp hs with ⟨h1, h2⟩
  change max (-δFlow) (min δFlow s) = s
  rw [min_eq_right h2, max_eq_right h1]

noncomputable def picardOp (w : E 3) (γ : PathSpace) : PathSpace :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun s => w + ∫ u in (0 : ℝ)..(s : ℝ), fVec (γ (clampδ u)), by
      have hc : Continuous (fun r : ℝ => ∫ u in (0 : ℝ)..r, fVec (γ (clampδ u))) :=
        intervalIntegral.continuous_primitive (μ := volume)
          (fun a b => (fVec_lipschitz.continuous.comp
            (γ.continuous.comp clampδ_continuous)).intervalIntegrable a b) 0
      exact continuous_const.add (hc.comp continuous_subtype_val)⟩

lemma picardOp_apply (w : E 3) (γ : PathSpace) (s : Iδ) :
    picardOp w γ s = w + ∫ u in (0 : ℝ)..(s : ℝ), fVec (γ (clampδ u)) := by
  simp [picardOp]

lemma picardOp_contracting (w : E 3) : ContractingWith (1 / 2 : NNReal) (picardOp w) := by
  refine ⟨by norm_num, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun γ₁ γ₂ => ?_
  rw [BoundedContinuousFunction.dist_le (by positivity)]
  intro s
  rw [picardOp_apply, picardOp_apply, dist_add_left, dist_eq_norm]
  have hint1 : IntervalIntegrable (fun u => fVec (γ₁ (clampδ u))) volume 0 (s : ℝ) :=
    (fVec_lipschitz.continuous.comp (γ₁.continuous.comp clampδ_continuous)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun u => fVec (γ₂ (clampδ u))) volume 0 (s : ℝ) :=
    (fVec_lipschitz.continuous.comp (γ₂.continuous.comp clampδ_continuous)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hint1 hint2]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (s : ℝ))
    (C := (500 : ℝ) * dist γ₁ γ₂)
    (f := fun u => fVec (γ₁ (clampδ u)) - fVec (γ₂ (clampδ u)))
    (fun u _ => by
      rw [← dist_eq_norm]
      exact (fVec_lipschitz.dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left (BoundedContinuousFunction.dist_coe_le_dist _) (by norm_num)))
  have hs_abs : |(s : ℝ) - 0| ≤ δFlow := by
    rw [sub_zero, abs_le]
    exact s.2
  calc ‖∫ u in (0 : ℝ)..(s : ℝ), (fVec (γ₁ (clampδ u)) - fVec (γ₂ (clampδ u)))‖
      ≤ ((500 : ℝ) * dist γ₁ γ₂) * |(s : ℝ) - 0| := hle
    _ ≤ ((500 : ℝ) * dist γ₁ γ₂) * δFlow :=
        mul_le_mul_of_nonneg_left hs_abs (by positivity)
    _ = ((500 : ℝ) * δFlow) * dist γ₁ γ₂ := by ring
    _ = ((1 / 2 : NNReal) : ℝ) * dist γ₁ γ₂ := by rw [mul_δFlow_eq_half]; norm_num

noncomputable def γSmall (w : E 3) : PathSpace :=
  (picardOp_contracting w).fixedPoint (picardOp w)

lemma γSmall_fixed (w : E 3) : picardOp w (γSmall w) = γSmall w :=
  (picardOp_contracting w).fixedPoint_isFixedPt

noncomputable def ΦSmall (t : ℝ) (w : E 3) : E 3 :=
  γSmall w (clampδ t)

lemma ΦSmall_continuous_left (w : E 3) : Continuous (fun t => ΦSmall t w) :=
  (γSmall w).continuous.comp clampδ_continuous

lemma ΦSmall_integral_eq {t : ℝ} (ht : |t| ≤ δFlow) (w : E 3) :
    ΦSmall t w = w + ∫ u in (0 : ℝ)..t, fVec (ΦSmall u w) := by
  have h : γSmall w (clampδ t) = picardOp w (γSmall w) (clampδ t) :=
    congrArg (fun γ : PathSpace => γ (clampδ t)) (γSmall_fixed w).symm
  calc ΦSmall t w = γSmall w (clampδ t) := rfl
    _ = picardOp w (γSmall w) (clampδ t) := h
    _ = w + ∫ u in (0 : ℝ)..((clampδ t : Iδ) : ℝ), fVec (ΦSmall u w) := picardOp_apply w (γSmall w) (clampδ t)
    _ = w + ∫ u in (0 : ℝ)..t, fVec (ΦSmall u w) := by rw [clampδ_coe_eq ht]

lemma ΦSmall_zero (w : E 3) : ΦSmall 0 w = w := by
  rw [ΦSmall_integral_eq (by simpa using δFlow_pos.le), intervalIntegral.integral_same, add_zero]

lemma ΦSmall_hasDerivAt {t : ℝ} (ht : |t| < δFlow) (w : E 3) :
    HasDerivAt (fun s => ΦSmall s w) (fVec (ΦSmall t w)) t := by
  have hcont : Continuous (fun s => fVec (ΦSmall s w)) :=
    fVec_lipschitz.continuous.comp (ΦSmall_continuous_left w)
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t))
    hcont.continuousAt).const_add w
  refine hd.congr_of_eventuallyEq ?_
  have hnhds : Set.Ioo (-δFlow) δFlow ∈ 𝓝 t := isOpen_Ioo.mem_nhds (abs_lt.mp ht)
  filter_upwards [hnhds] with s hs
  exact ΦSmall_integral_eq (abs_lt.mpr hs).le w

lemma ode_fVec_unique {a b t₀ : ℝ} {γ₁ γ₂ : ℝ → E 3} (ht₀ : t₀ ∈ Set.Icc a b)
    (h1d : ∀ t ∈ Set.Icc a b, HasDerivAt γ₁ (fVec (γ₁ t)) t)
    (h2d : ∀ t ∈ Set.Icc a b, HasDerivAt γ₂ (fVec (γ₂ t)) t)
    (h0 : γ₁ t₀ = γ₂ t₀) :
    ∀ t ∈ Set.Icc a b, γ₁ t = γ₂ t := by
  have h1c : ContinuousOn γ₁ (Set.Icc a b) := fun s hs => (h1d s hs).continuousAt.continuousWithinAt
  have h2c : ContinuousOn γ₂ (Set.Icc a b) := fun s hs => (h2d s hs).continuousAt.continuousWithinAt
  intro t ht
  rcases eq_or_lt_of_le ht₀.1 with rfl | hlt1
  · exact ODE_solution_unique_of_mem_Icc_right (K := (500 : NNReal)) (s := fun _ => Set.univ)
      (v := fun _ x => fVec x) (fun _ _ => fVec_lipschitz.lipschitzOnWith)
      h1c (fun s hs => (h1d s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) (fun _ _ => trivial)
      h2c (fun s hs => (h2d s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) (fun _ _ => trivial)
      h0 ht
  · rcases eq_or_lt_of_le ht₀.2 with rfl | hlt2
    · exact ODE_solution_unique_of_mem_Icc_left (K := (500 : NNReal)) (s := fun _ => Set.univ)
        (v := fun _ x => fVec x) (fun _ _ => fVec_lipschitz.lipschitzOnWith)
        h1c (fun s hs => (h1d s ⟨hs.1.le, hs.2⟩).hasDerivWithinAt) (fun _ _ => trivial)
        h2c (fun s hs => (h2d s ⟨hs.1.le, hs.2⟩).hasDerivWithinAt) (fun _ _ => trivial)
        h0 ht
    · exact ODE_solution_unique_of_mem_Icc (K := (500 : NNReal)) (s := fun _ => Set.univ)
        (v := fun _ x => fVec x) (fun _ _ => fVec_lipschitz.lipschitzOnWith) ⟨hlt1, hlt2⟩
        h1c (fun s hs => h1d s (Ioo_subset_Icc_self hs)) (fun _ _ => trivial)
        h2c (fun s hs => h2d s (Ioo_subset_Icc_self hs)) (fun _ _ => trivial) h0 ht

lemma ΦSmall_add {t₁ t₂ : ℝ} (h1 : |t₁| < δFlow) (h2 : |t₂| < δFlow)
    (h12 : |t₁ + t₂| < δFlow) (w : E 3) :
    ΦSmall t₁ (ΦSmall t₂ w) = ΦSmall (t₁ + t₂) w := by
  let a := min 0 t₁
  let b := max 0 t₁
  have h0_mem : (0 : ℝ) ∈ Set.Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht1_mem : t₁ ∈ Set.Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  have hsub1 : ∀ s ∈ Set.Icc a b, |s| < δFlow := by
    intro s hs
    have h1' := abs_lt.mp h1
    rw [abs_lt]
    exact ⟨lt_of_lt_of_le (lt_min (neg_lt_zero.mpr δFlow_pos) h1'.1) hs.1,
      lt_of_le_of_lt hs.2 (max_lt δFlow_pos h1'.2)⟩
  have hsub2 : ∀ s ∈ Set.Icc a b, |s + t₂| < δFlow := by
    intro s hs
    have h2' := abs_lt.mp h2
    have h12' := abs_lt.mp h12
    rw [abs_lt]
    have hmin : min t₂ (t₁ + t₂) ≤ s + t₂ := by
      rcases le_total 0 t₁ with hle | hle
      · have : a = 0 := min_eq_left hle; linarith [hs.1, min_le_left t₂ (t₁ + t₂)]
      · have : a = t₁ := min_eq_right hle; linarith [hs.1, min_le_right t₂ (t₁ + t₂)]
    have hmax : s + t₂ ≤ max t₂ (t₁ + t₂) := by
      rcases le_total 0 t₁ with hle | hle
      · have : b = t₁ := max_eq_right hle; linarith [hs.2, le_max_right t₂ (t₁ + t₂)]
      · have : b = 0 := max_eq_left hle; linarith [hs.2, le_max_left t₂ (t₁ + t₂)]
    exact ⟨lt_of_lt_of_le (lt_min h2'.1 h12'.1) hmin, lt_of_le_of_lt hmax (max_lt h2'.2 h12'.2)⟩
  have hd2 : ∀ s ∈ Set.Icc a b, HasDerivAt (fun r => ΦSmall (r + t₂) w) (fVec (ΦSmall (s + t₂) w)) s := by
    intro s hs
    have hc := (ΦSmall_hasDerivAt (hsub2 s hs) w).scomp s ((hasDerivAt_id' s).add_const t₂)
    simpa [Function.comp_def] using hc
  exact ode_fVec_unique h0_mem
    (γ₁ := fun s => ΦSmall s (ΦSmall t₂ w))
    (γ₂ := fun s => ΦSmall (s + t₂) w)
    (fun s hs => ΦSmall_hasDerivAt (hsub1 s hs) _)
    hd2
    (by simp [ΦSmall_zero])
    t₁ ht1_mem

noncomputable def δHalf : ℝ := δFlow / 2

lemma δHalf_pos : 0 < δHalf := half_pos δFlow_pos
lemma δHalf_lt_δFlow : δHalf < δFlow := half_lt_self δFlow_pos
lemma abs_δHalf_lt : |δHalf| < δFlow := by rw [abs_of_pos δHalf_pos]; exact δHalf_lt_δFlow

noncomputable def stepPerm : Equiv.Perm (E 3) where
  toFun := ΦSmall δHalf
  invFun := ΦSmall (-δHalf)
  left_inv z := by
    rw [ΦSmall_add (by rw [abs_neg]; exact abs_δHalf_lt) abs_δHalf_lt
      (by simp [δFlow_pos]), neg_add_cancel, ΦSmall_zero]
  right_inv z := by
    rw [ΦSmall_add abs_δHalf_lt (by rw [abs_neg]; exact abs_δHalf_lt)
      (by simp [δFlow_pos]), add_neg_cancel, ΦSmall_zero]

lemma stepPerm_zpow_pred (k : ℤ) (w : E 3) :
    ΦSmall δHalf ((stepPerm ^ (k - 1)) w) = (stepPerm ^ k) w := by
  change (stepPerm * stepPerm ^ (k - 1)) w = (stepPerm ^ k) w
  conv_rhs => rw [show k = 1 + (k - 1) by ring, zpow_add, zpow_one]

noncomputable def φFlow (t : ℝ) (w : E 3) : E 3 :=
  ΦSmall (t - (⌊t / δHalf⌋ : ℝ) * δHalf) ((stepPerm ^ ⌊t / δHalf⌋) w)

lemma φFlow_zero (w : E 3) : φFlow 0 w = w := by
  simp [φFlow, ΦSmall_zero]

lemma φFlow_hasDerivAt (t₀ : ℝ) (w : E 3) :
    HasDerivAt (fun s => φFlow s w) (fVec (φFlow t₀ w)) t₀ := by
  set k : ℤ := ⌊t₀ / δHalf⌋
  set c : ℝ := (k : ℝ) * δHalf
  set z : E 3 := (stepPerm ^ k) w
  have hle : c ≤ t₀ := by
    have := Int.floor_le (t₀ / δHalf)
    exact (le_div_iff₀ δHalf_pos).mp this
  have hlt : t₀ < c + δHalf := by
    have := Int.lt_floor_add_one (t₀ / δHalf)
    have hmul := (div_lt_iff₀ δHalf_pos).mp this
    linarith
  have htc : |t₀ - c| < δFlow := by
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith [δHalf_lt_δFlow]
  have hev : (fun s => φFlow s w) =ᶠ[𝓝 t₀] (fun s => ΦSmall (s - c) z) := by
    rcases eq_or_lt_of_le hle with heq | hgt
    · have hnhds : Set.Ioo (c - δHalf) (c + δHalf) ∈ 𝓝 t₀ :=
        isOpen_Ioo.mem_nhds ⟨by linarith [δHalf_pos], by linarith [δHalf_pos]⟩
      filter_upwards [hnhds] with s hs
      rcases le_or_gt c s with hcs | hsc
      · have hfl : ⌊s / δHalf⌋ = k := by
          rw [Int.floor_eq_iff]
          exact ⟨(le_div_iff₀ δHalf_pos).mpr hcs,
            (div_lt_iff₀ δHalf_pos).mpr (by dsimp [c] at hs; linarith [hs.2])⟩
        simp only [φFlow, hfl, c, z]
      · have hfl : ⌊s / δHalf⌋ = k - 1 := by
          rw [Int.floor_eq_iff]
          push_cast
          exact ⟨(le_div_iff₀ δHalf_pos).mpr (by dsimp [c] at hs; linarith [hs.1]),
            (div_lt_iff₀ δHalf_pos).mpr (by dsimp [c] at hsc; linarith)⟩
        simp only [φFlow, hfl]
        have harg : s - ((k - 1 : ℤ) : ℝ) * δHalf = (s - c) + δHalf := by
          dsimp [c]; push_cast; ring
        have h1 : |s - c| < δFlow := by
          rw [abs_lt]; constructor <;> linarith [hs.1, hs.2, δHalf_lt_δFlow]
        have h12 : |(s - c) + δHalf| < δFlow := by
          rw [abs_lt]; constructor <;> linarith [hs.1, hsc, δHalf_lt_δFlow, δFlow_pos]
        rw [harg, ← ΦSmall_add h1 abs_δHalf_lt h12, stepPerm_zpow_pred]
    · have hnhds : Set.Ioo c (c + δHalf) ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ⟨hgt, hlt⟩
      filter_upwards [hnhds] with s hs
      have hfl : ⌊s / δHalf⌋ = k := by
        rw [Int.floor_eq_iff]
        exact ⟨(le_div_iff₀ δHalf_pos).mpr hs.1.le,
          (div_lt_iff₀ δHalf_pos).mpr (by dsimp [c] at hs; linarith [hs.2])⟩
      simp only [φFlow, hfl, c, z]
  have hval : φFlow t₀ w = ΦSmall (t₀ - c) z := hev.eq_of_nhds
  have hd : HasDerivAt (fun s => ΦSmall (s - c) z) (fVec (ΦSmall (t₀ - c) z)) t₀ := by
    have hc := (ΦSmall_hasDerivAt htc z).scomp t₀ ((hasDerivAt_id' t₀).sub_const c)
    simpa [Function.comp_def] using hc
  rw [hval]
  exact hd.congr_of_eventuallyEq hev

lemma φFlow_add (s t : ℝ) (w : E 3) : φFlow (s + t) w = φFlow s (φFlow t w) := by
  let a := min 0 s
  let b := max 0 s
  have h0_mem : (0 : ℝ) ∈ Set.Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have hs_mem : s ∈ Set.Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  have hd1 : ∀ r ∈ Set.Icc a b, HasDerivAt (fun u => φFlow (u + t) w) (fVec (φFlow (r + t) w)) r := by
    intro r _
    have hc := (φFlow_hasDerivAt (r + t) w).scomp r ((hasDerivAt_id' r).add_const t)
    simpa [Function.comp_def] using hc
  exact ode_fVec_unique h0_mem
    (γ₁ := fun u => φFlow (u + t) w)
    (γ₂ := fun u => φFlow u (φFlow t w))
    hd1
    (fun r _ => φFlow_hasDerivAt r (φFlow t w))
    (by simp [φFlow_zero])
    s hs_mem

lemma φFlow_neg_apply (t : ℝ) (w : E 3) : φFlow (-t) (φFlow t w) = w := by
  rw [← φFlow_add, neg_add_cancel, φFlow_zero]

lemma φFlow_apply_neg (t : ℝ) (w : E 3) : φFlow t (φFlow (-t) w) = w := by
  rw [← φFlow_add, add_neg_cancel, φFlow_zero]

/-! ### Section 3: Closed-form orbits, invariance, and global attractor `KDisk` -/

def KDisk : Set (E 3) := {x | rSq x ≤ 1 ∧ x 2 = 0}
def ΓCircle : Set (E 3) := {x | rSq x = 1 ∧ x 2 = 0}

noncomputable def xStar : E 3 := vec3 1 0 0

lemma zero_mem_KDisk : (0 : E 3) ∈ KDisk := by
  refine ⟨?_, rfl⟩
  simp [rSq]

lemma xStar_mem_ΓCircle : xStar ∈ ΓCircle := by
  refine ⟨?_, rfl⟩
  simp [xStar, rSq]

lemma xStar_mem_KDisk : xStar ∈ KDisk :=
  ⟨xStar_mem_ΓCircle.1.le, xStar_mem_ΓCircle.2⟩

lemma KDisk_nonempty : KDisk.Nonempty := ⟨0, zero_mem_KDisk⟩
lemma ΓCircle_nonempty : ΓCircle.Nonempty := ⟨xStar, xStar_mem_ΓCircle⟩

lemma isCompact_KDisk : IsCompact KDisk := by
  have hclosed : IsClosed KDisk :=
    (isClosed_le rSq_contDiff.continuous continuous_const).inter
      (isClosed_eq (proj3 2).continuous continuous_const)
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E 3) 1) hclosed ?_
  intro x hx
  rw [mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg x) zero_le_one, norm_sq_E3]
  have h1 : (x 0) ^ 2 + (x 1) ^ 2 ≤ 1 := hx.1
  have h2 : x 2 = 0 := hx.2
  rw [h2]; linarith

lemma convex_KDisk : Convex ℝ KDisk := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · unfold rSq
    change (a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2 ≤ 1
    have hident : (a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2 =
        a * (a + b) * rSq x + b * (a + b) * rSq y -
          a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
      unfold rSq; ring
    have hnonneg : 0 ≤ a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by positivity
    rw [hident, hab, mul_one, mul_one]
    nlinarith [hx.1, hy.1]
  · change a * x 2 + b * y 2 = 0
    rw [hx.2, hy.2]; ring

lemma isConnected_KDisk : IsConnected KDisk :=
  convex_KDisk.isConnected KDisk_nonempty

/- Radial and vertical evolution derivatives -/
lemma hasDerivAt_rSq_φFlow (t : ℝ) (x : E 3) :
    HasDerivAt (fun s => rSq (φFlow s x)) (-4 * rSq (φFlow t x) * gRad (rSq (φFlow t x))) t := by
  have hf := φFlow_hasDerivAt t x
  have h0 := (hasDerivAt_coord hf 0).pow 2
  have h1 := (hasDerivAt_coord hf 1).pow 2
  refine (h0.add h1).congr_deriv ?_
  set y := φFlow t x
  change 2 * (y 0) ^ (2 - 1) * (fVec y 0) + 2 * (y 1) ^ (2 - 1) * (fVec y 1) =
    -4 * rSq y * gRad (rSq y)
  simp only [fVec, vec3_apply_0, vec3_apply_1, rSq]
  ring

lemma hasDerivAt_zSq_φFlow (t : ℝ) (x : E 3) :
    HasDerivAt (fun s => (φFlow s x 2) ^ 2) (2 * (φFlow t x 2) * fVec (φFlow t x) 2) t := by
  have hf := hasDerivAt_coord (φFlow_hasDerivAt t x) 2
  exact (hf.pow 2).congr_deriv (by ring)

lemma mul_fVec2_le (y : E 3) :
    2 * (y 2) * fVec y 2 ≤ -2 * (y 2) ^ 4 / (1 + (y 2) ^ 2) := by
  simp only [fVec, vec3_apply_2, bVert, cVert]
  have ha : 0 ≤ aRad (rSq y) := by unfold aRad; positivity
  have hden : 0 < 1 + (y 2) ^ 2 := one_add_sq_pos (y 2)
  have hterm : 0 ≤ 40 * aRad (rSq y) * ((y 2) ^ 2 / (1 + (y 2) ^ 2)) := by positivity
  have heq : 2 * y 2 * (-20 * aRad (rSq y) * (y 2 / (1 + (y 2) ^ 2)) - (y 2) ^ 3 / (1 + (y 2) ^ 2)) =
      -40 * aRad (rSq y) * ((y 2) ^ 2 / (1 + (y 2) ^ 2)) + (-2 * (y 2) ^ 4 / (1 + (y 2) ^ 2)) := by
    field_simp [hden.ne']; ring
  linarith

lemma abs_fVec2_le (y : E 3) : |fVec y 2| ≤ 21 * |y 2| := by
  simp only [fVec, vec3_apply_2, bVert, cVert]
  have ha := abs_aRad_le (rSq y)
  have hden : 0 < 1 + (y 2) ^ 2 := one_add_sq_pos (y 2)
  have h1 : |y 2 / (1 + (y 2) ^ 2)| ≤ |y 2| := by
    rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
    nlinarith [abs_nonneg (y 2), sq_nonneg (y 2)]
  have h2 : |(y 2) ^ 3 / (1 + (y 2) ^ 2)| ≤ |y 2| := by
    rw [abs_div, abs_of_pos hden, abs_pow, div_le_iff₀ hden]
    have hsq : |y 2| ^ 2 = (y 2) ^ 2 := sq_abs (y 2)
    nlinarith [abs_nonneg (y 2)]
  calc |-20 * aRad (rSq y) * (y 2 / (1 + (y 2) ^ 2)) - (y 2) ^ 3 / (1 + (y 2) ^ 2)|
      ≤ |-20 * aRad (rSq y) * (y 2 / (1 + (y 2) ^ 2))| + |-((y 2) ^ 3 / (1 + (y 2) ^ 2))| :=
        abs_add_le _ _
    _ = 20 * |aRad (rSq y)| * |y 2 / (1 + (y 2) ^ 2)| + |(y 2) ^ 3 / (1 + (y 2) ^ 2)| := by
        simp [abs_mul]
    _ ≤ 20 * (1 * |y 2|) + |y 2| := by
        have hp := mul_le_mul ha h1 (abs_nonneg _) zero_le_one
        linarith
    _ = 21 * |y 2| := by ring

lemma φFlow_coord2_eq_zero_of_eq_zero {x : E 3} (hx : x 2 = 0) (t : ℝ) : φFlow t x 2 = 0 := by
  have hnonneg : ∀ T : ℝ, 0 ≤ T → ∀ x₀ : E 3, x₀ 2 = 0 →
      (∀ s : ℝ, HasDerivAt (fun u => φFlow u x₀ 2) (fVec (φFlow s x₀) 2) s ∨
                HasDerivAt (fun u => φFlow (-u) x₀ 2) (- fVec (φFlow (-s) x₀) 2) s) → True := fun _ _ _ _ _ => trivial
  clear hnonneg
  rcases le_or_gt 0 t with ht | ht
  · have hc : ContinuousOn (fun s => φFlow s x 2) (Set.Icc 0 t) :=
      fun s _ => (hasDerivAt_coord (φFlow_hasDerivAt s x) 2).continuousAt.continuousWithinAt
    have hd : ∀ s ∈ Set.Ico 0 t,
        HasDerivWithinAt (fun u => φFlow u x 2) (fVec (φFlow s x) 2) (Set.Ici s) s :=
      fun s _ => (hasDerivAt_coord (φFlow_hasDerivAt s x) 2).hasDerivWithinAt
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hc hd
      (δ := 0) (K := 21) (ε := 0)
      (by simp [φFlow_zero, hx])
      (fun s _ => by simpa [Real.norm_eq_abs] using abs_fVec2_le (φFlow s x))
      t ⟨ht, le_rfl⟩
    simp [gronwallBound] at hgr
    exact hgr
  · set T := -t
    have hT : 0 ≤ T := by dsimp [T]; linarith
    have hd_all : ∀ s : ℝ, HasDerivAt (fun u => φFlow (-u) x 2) (- fVec (φFlow (-s) x) 2) s := by
      intro s
      have hc := (hasDerivAt_coord (φFlow_hasDerivAt (-s) x) 2).scomp s (hasDerivAt_id' s).neg
      simpa [Function.comp_def] using hc
    have hc : ContinuousOn (fun s => φFlow (-s) x 2) (Set.Icc 0 T) :=
      fun s _ => (hd_all s).continuousAt.continuousWithinAt
    have hd : ∀ s ∈ Set.Ico 0 T,
        HasDerivWithinAt (fun u => φFlow (-u) x 2) (- fVec (φFlow (-s) x) 2) (Set.Ici s) s :=
      fun s _ => (hd_all s).hasDerivWithinAt
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hc hd
      (δ := 0) (K := 21) (ε := 0)
      (by simp [φFlow_zero, hx])
      (fun s _ => by simpa [Real.norm_eq_abs] using abs_fVec2_le (φFlow (-s) x))
      T ⟨hT, le_rfl⟩
    simp [gronwallBound, T] at hgr
    exact hgr

lemma φFlow_coord2_eq_zero_iff (t : ℝ) (x : E 3) : φFlow t x 2 = 0 ↔ x 2 = 0 := by
  constructor
  · intro h
    have hback := φFlow_coord2_eq_zero_of_eq_zero h (-t)
    rwa [φFlow_neg_apply] at hback
  · exact fun hx => φFlow_coord2_eq_zero_of_eq_zero hx t

lemma rSq_φFlow_eq_zero_of_eq_zero {x : E 3} (hx : rSq x = 0) (t : ℝ) : rSq (φFlow t x) = 0 := by
  have hbnd : ∀ y : E 3, |-4 * rSq y * gRad (rSq y)| ≤ 4 * |rSq y| := fun y => by
    rw [abs_mul, abs_mul, abs_of_neg (by norm_num : (-4 : ℝ) < 0), neg_neg]
    have hg := abs_gRad_le (rSq y)
    have := mul_le_mul_of_nonneg_left hg (abs_nonneg (rSq y))
    linarith
  rcases le_or_gt 0 t with ht | ht
  · have hc : ContinuousOn (fun s => rSq (φFlow s x)) (Set.Icc 0 t) :=
      fun s _ => (hasDerivAt_rSq_φFlow s x).continuousAt.continuousWithinAt
    have hd : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt (fun u => rSq (φFlow u x))
        (-4 * rSq (φFlow s x) * gRad (rSq (φFlow s x))) (Set.Ici s) s :=
      fun s _ => (hasDerivAt_rSq_φFlow s x).hasDerivWithinAt
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hc hd
      (δ := 0) (K := 4) (ε := 0)
      (by simp [φFlow_zero, hx])
      (fun s _ => by simpa [Real.norm_eq_abs] using hbnd (φFlow s x))
      t ⟨ht, le_rfl⟩
    simp [gronwallBound] at hgr
    exact hgr
  · set T := -t
    have hT : 0 ≤ T := by dsimp [T]; linarith
    have hd_all : ∀ s : ℝ, HasDerivAt (fun u => rSq (φFlow (-u) x))
        (-(-4 * rSq (φFlow (-s) x) * gRad (rSq (φFlow (-s) x)))) s := by
      intro s
      have hc := (hasDerivAt_rSq_φFlow (-s) x).scomp s (hasDerivAt_id' s).neg
      simpa [Function.comp_def] using hc
    have hc : ContinuousOn (fun s => rSq (φFlow (-s) x)) (Set.Icc 0 T) :=
      fun s _ => (hd_all s).continuousAt.continuousWithinAt
    have hd : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt (fun u => rSq (φFlow (-u) x))
        (-(-4 * rSq (φFlow (-s) x) * gRad (rSq (φFlow (-s) x)))) (Set.Ici s) s :=
      fun s _ => (hd_all s).hasDerivWithinAt
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hc hd
      (δ := 0) (K := 4) (ε := 0)
      (by simp [φFlow_zero, hx])
      (fun s _ => by simpa [Real.norm_eq_abs] using hbnd (φFlow (-s) x))
      T ⟨hT, le_rfl⟩
    simp [gronwallBound, T] at hgr
    exact hgr

lemma rSq_φFlow_eq_zero_iff (t : ℝ) (x : E 3) : rSq (φFlow t x) = 0 ↔ rSq x = 0 := by
  constructor
  · intro h
    have hback := rSq_φFlow_eq_zero_of_eq_zero h (-t)
    rwa [φFlow_neg_apply] at hback
  · exact fun hx => rSq_φFlow_eq_zero_of_eq_zero hx t

/- Explicit orbits at `0` and on `ΓCircle` -/
lemma fVec_zero : fVec 0 = 0 := by
  apply ext_E3 <;> simp [fVec, gRad, aRad, bVert, cVert, rSq]

lemma φFlow_apply_zero (t : ℝ) : φFlow t 0 = 0 := by
  let a := min 0 t
  let b := max 0 t
  have h0_mem : (0 : ℝ) ∈ Set.Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht_mem : t ∈ Set.Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  exact ode_fVec_unique h0_mem
    (γ₁ := fun s => φFlow s 0)
    (γ₂ := fun _ => 0)
    (fun s _ => φFlow_hasDerivAt s 0)
    (fun s _ => by simpa [fVec_zero] using hasDerivAt_const s (0 : E 3))
    (φFlow_zero 0)
    t ht_mem

noncomputable def rotOrb (x : E 3) (t : ℝ) : E 3 :=
  vec3 (Real.cos t * x 0 - Real.sin t * x 1)
       (Real.sin t * x 0 + Real.cos t * x 1)
       0

lemma rSq_rotOrb {x : E 3} (hx : rSq x = 1) (t : ℝ) : rSq (rotOrb x t) = 1 := by
  unfold rSq rotOrb
  simp only [vec3_apply_0, vec3_apply_1]
  have hsc := Real.cos_sq_add_sin_sq t
  have hcalc : (Real.cos t * x 0 - Real.sin t * x 1) ^ 2 +
      (Real.sin t * x 0 + Real.cos t * x 1) ^ 2 =
      ((Real.cos t) ^ 2 + (Real.sin t) ^ 2) * ((x 0) ^ 2 + (x 1) ^ 2) := by ring
  rw [hcalc, hsc, show (x 0) ^ 2 + (x 1) ^ 2 = 1 from hx, mul_one]

lemma rotOrb_mem_ΓCircle {x : E 3} (hx : x ∈ ΓCircle) (t : ℝ) : rotOrb x t ∈ ΓCircle :=
  ⟨rSq_rotOrb hx.1 t, rfl⟩

lemma φFlow_eq_rotOrb {x : E 3} (hx : x ∈ ΓCircle) (t : ℝ) : φFlow t x = rotOrb x t := by
  let a := min 0 t
  let b := max 0 t
  have h0_mem : (0 : ℝ) ∈ Set.Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht_mem : t ∈ Set.Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  have hrot_deriv : ∀ s ∈ Set.Icc a b, HasDerivAt (rotOrb x) (fVec (rotOrb x s)) s := by
    intro s _
    have hrs : rSq (rotOrb x s) = 1 := rSq_rotOrb hx.1 s
    have hf_eq : fVec (rotOrb x s) =
        vec3 (-Real.sin s * x 0 - Real.cos s * x 1)
             (Real.cos s * x 0 - Real.sin s * x 1) 0 := by
      apply ext_E3
      · simp only [fVec, vec3_apply_0, hrs, gRad]
        simp only [rotOrb, vec3_apply_1]; ring
      · simp only [fVec, vec3_apply_1, hrs, gRad]
        simp only [rotOrb, vec3_apply_0]; ring
      · simp only [fVec, vec3_apply_2, hrs, aRad]
        simp [rotOrb, bVert, cVert]
    rw [hf_eq]
    refine hasDerivAt_vec3 ?_ ?_ (hasDerivAt_const s 0)
    · exact (((Real.hasDerivAt_cos s).mul_const (x 0)).sub
        ((Real.hasDerivAt_sin s).mul_const (x 1))).congr_deriv (by ring)
    · exact (((Real.hasDerivAt_sin s).mul_const (x 0)).add
        ((Real.hasDerivAt_cos s).mul_const (x 1))).congr_deriv (by ring)
  have hrot0 : rotOrb x 0 = x := by
    apply ext_E3
    · simp [rotOrb]
    · simp [rotOrb]
    · simp [rotOrb, hx.2]
  exact ode_fVec_unique h0_mem
    (γ₁ := fun s => φFlow s x)
    (γ₂ := rotOrb x)
    (fun s _ => φFlow_hasDerivAt s x)
    hrot_deriv
    (by rw [φFlow_zero, hrot0])
    t ht_mem

/- Forward sublevel invariance of `{z | rSq z ≤ M}` for any `M ≥ 1` -/
lemma rSq_φFlow_le_of_ge_one {M : ℝ} (hM : 1 ≤ M) {x : E 3} {s₀ t : ℝ}
    (hst : s₀ ≤ t) (hx : rSq (φFlow s₀ x) ≤ M) : rSq (φFlow t x) ≤ M := by
  by_contra hnot
  have hgt : M < rSq (φFlow t x) := lt_of_not_ge hnot
  have hcont : Continuous (fun s => rSq (φFlow s x)) :=
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_rSq_φFlow s x).continuousAt
  let S : Set ℝ := {s ∈ Set.Icc s₀ t | rSq (φFlow s x) ≤ M}
  have hS_ne : S.Nonempty := ⟨s₀, ⟨⟨le_rfl, hst⟩, hx⟩⟩
  have hS_bdd : BddAbove S := ⟨t, fun s hs => hs.1.2⟩
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le hcont continuous_const)
  set s₁ := sSup S
  have hs₁_mem : s₁ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hs₁_lt : s₁ < t :=
    lt_of_le_of_ne hs₁_mem.1.2 (fun heq => by rw [heq] at hs₁_mem; linarith [hs₁_mem.2])
  have hanti : AntitoneOn (fun s => rSq (φFlow s x)) (Set.Icc s₁ t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s₁ t) hcont.continuousOn
      (fun u _ => (hasDerivAt_rSq_φFlow u x).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    rw [interior_Icc] at hu
    have hu_not : u ∉ S := fun huS => by linarith [le_csSup hS_bdd huS, hu.1]
    have hu_Icc : u ∈ Set.Icc s₀ t := ⟨hs₁_mem.1.1.trans hu.1.le, hu.2.le⟩
    have hu_gt : M < rSq (φFlow u x) := lt_of_not_ge (fun hle => hu_not ⟨hu_Icc, hle⟩)
    rw [(hasDerivAt_rSq_φFlow u x).deriv]
    have hr1 : 1 ≤ rSq (φFlow u x) := hM.trans hu_gt.le
    have hg : 0 ≤ gRad (rSq (φFlow u x)) := by
      unfold gRad
      exact div_nonneg (pow_nonneg (by linarith) 3) (one_add_pow4_pos _).le
    nlinarith
  have hle : rSq (φFlow t x) ≤ rSq (φFlow s₁ x) :=
    hanti ⟨le_rfl, hs₁_lt.le⟩ ⟨hs₁_lt.le, le_rfl⟩ hs₁_lt.le
  linarith [hs₁_mem.2]

lemma φFlow_image_KDisk (t : ℝ) (ht : 0 ≤ t) : φFlow t '' KDisk = KDisk := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, φFlow_coord2_eq_zero_of_eq_zero hx.2 t⟩
    exact rSq_φFlow_le_of_ge_one le_rfl ht (by simpa [φFlow_zero] using hx.1)
  · intro hy
    refine ⟨φFlow (-t) y, ?_, φFlow_apply_neg t y⟩
    set x := φFlow (-t) y
    have hx2 : x 2 = 0 := φFlow_coord2_eq_zero_of_eq_zero hy.2 (-t)
    have htx : φFlow t x = y := φFlow_apply_neg t y
    refine ⟨?_, hx2⟩
    by_contra hnot
    have hgt : 1 < rSq x := lt_of_not_ge hnot
    have hcont : ContinuousOn (fun s => rSq (φFlow s x)) (Set.Icc 0 t) :=
      fun s _ => (hasDerivAt_rSq_φFlow s x).continuousAt.continuousWithinAt
    have hmem1 : (1 : ℝ) ∈ Set.Icc (rSq (φFlow t x)) (rSq (φFlow 0 x)) := by
      rw [htx, φFlow_zero]
      exact ⟨hy.1, hgt.le⟩
    obtain ⟨s₀, _, hrs₀⟩ := intermediate_value_Icc' ht hcont hmem1
    have hzΓ : φFlow s₀ x ∈ ΓCircle := ⟨hrs₀, φFlow_coord2_eq_zero_of_eq_zero hx2 s₀⟩
    have hx_eq : x = rotOrb (φFlow s₀ x) (-s₀) := by
      rw [← φFlow_eq_rotOrb hzΓ (-s₀), φFlow_neg_apply]
    have hx1 : rSq x = 1 := by rw [hx_eq]; exact rSq_rotOrb hrs₀ (-s₀)
    linarith

lemma zSq_φFlow_antitone (x : E 3) : Antitone (fun s => (φFlow s x 2) ^ 2) := by
  have hanti := antitoneOn_of_deriv_nonpos convex_univ
    (continuous_iff_continuousAt.mpr fun s => (hasDerivAt_zSq_φFlow s x).continuousAt).continuousOn
    (fun s _ => (hasDerivAt_zSq_φFlow s x).differentiableAt.differentiableWithinAt)
    (fun s _ => by
      rw [(hasDerivAt_zSq_φFlow s x).deriv]
      refine (mul_fVec2_le (φFlow s x)).trans ?_
      have hden := one_add_sq_pos (φFlow s x 2)
      have hp4 : 0 ≤ (φFlow s x 2) ^ 4 := by positivity
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le)
  intro a b hab
  exact hanti trivial trivial hab

lemma infDist_KDisk_lt {z : E 3} {δ ε : ℝ} (hδ0 : 0 < δ) (h2δ : 2 * δ < ε)
    (hr : rSq z ≤ (1 + δ) ^ 2) (hz2 : (z 2) ^ 2 ≤ δ ^ 2) :
    infDist z KDisk < ε := by
  set c : ℝ := 1 / (1 + δ)
  have h1δ : 0 < 1 + δ := by linarith
  set p : E 3 := vec3 (c * z 0) (c * z 1) 0
  have hpK : p ∈ KDisk := by
    refine ⟨?_, rfl⟩
    unfold rSq
    simp only [p, vec3_apply_0, vec3_apply_1, c]
    have heq : (1 / (1 + δ) * z 0) ^ 2 + (1 / (1 + δ) * z 1) ^ 2 = rSq z / (1 + δ) ^ 2 := by
      unfold rSq; field_simp [h1δ.ne']
    rw [heq, div_le_one (by positivity)]
    exact hr
  refine (infDist_le_dist_of_mem hpK).trans_lt ?_
  rw [dist_eq_norm]
  have hlt2δ : ‖z - p‖ < 2 * δ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (by positivity), norm_sq_E3]
    have h0 : (z - p) 0 = (δ / (1 + δ)) * z 0 := by
      change z 0 - c * z 0 = _; dsimp [c]; field_simp [h1δ.ne']; ring
    have h1 : (z - p) 1 = (δ / (1 + δ)) * z 1 := by
      change z 1 - c * z 1 = _; dsimp [c]; field_simp [h1δ.ne']; ring
    have h2 : (z - p) 2 = z 2 := by change z 2 - 0 = z 2; ring
    rw [h0, h1, h2]
    have hrad : ((δ / (1 + δ)) * z 0) ^ 2 + ((δ / (1 + δ)) * z 1) ^ 2 =
        (δ ^ 2 / (1 + δ) ^ 2) * rSq z := by unfold rSq; field_simp [h1δ.ne']
    have hrad_le : (δ ^ 2 / (1 + δ) ^ 2) * rSq z ≤ δ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hr (show 0 ≤ δ ^ 2 / (1 + δ) ^ 2 by positivity)
      have hsimp : (δ ^ 2 / (1 + δ) ^ 2) * (1 + δ) ^ 2 = δ ^ 2 := by field_simp [h1δ.ne']
      linarith
    nlinarith
  exact hlt2δ.trans h2δ

lemma isGlobalAttractor_KDisk : IsGlobalAttractor φFlow KDisk := by
  refine ⟨⟨xStar, xStar_mem_KDisk⟩, isCompact_KDisk, φFlow_image_KDisk, ?_⟩
  intro B hB ε hε
  obtain ⟨R₀, hR₀⟩ := hB.subset_closedBall (0 : E 3)
  set R : ℝ := max 2 R₀
  have hR2 : 2 ≤ R := le_max_left 2 R₀
  set M₁ : ℝ := R ^ 2
  have hM₁_ge : 4 ≤ M₁ := by dsimp [M₁]; nlinarith
  set δ : ℝ := min (1 / 2) (ε / 3)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have h2δ_lt : 2 * δ < ε := by
    have : δ ≤ ε / 3 := min_le_right _ _
    linarith
  set m₁ : ℝ := 4 * δ ^ 3 / (1 + M₁ ^ 4)
  have hm₁_pos : 0 < m₁ := by dsimp [m₁]; positivity
  set m₂ : ℝ := 2 * δ ^ 4 / (1 + M₁)
  have hm₂_pos : 0 < m₂ := by dsimp [m₂]; positivity
  set T₁ : ℝ := M₁ / m₁ + 1
  set T₂ : ℝ := M₁ / m₂ + 1
  have hT₁_pos : 0 < T₁ := by dsimp [T₁]; positivity
  have hT₂_pos : 0 < T₂ := by dsimp [T₂]; positivity
  refine ⟨max T₁ T₂, fun t ht y hy => ?_⟩
  have hy_norm : ‖y‖ ≤ R :=
    (mem_closedBall_zero_iff.mp (hR₀ hy)).trans (le_max_right 2 R₀)
  have hy_sq : ‖y‖ ^ 2 ≤ M₁ := by
    dsimp [M₁]
    exact sq_le_sq₀ (norm_nonneg y) (by positivity) |>.mpr hy_norm
  have hy_rSq : rSq y ≤ M₁ := by
    have hns := norm_sq_E3 y
    unfold rSq
    nlinarith [sq_nonneg (y 2)]
  have hy_zSq : (y 2) ^ 2 ≤ M₁ := by
    have hns := norm_sq_E3 y
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  have ht1 : T₁ ≤ t := (le_max_left T₁ T₂).trans ht
  have ht2 : T₂ ≤ t := (le_max_right T₁ T₂).trans ht
  have hr_done : rSq (φFlow t y) ≤ (1 + δ) ^ 2 := by
    by_contra hnot
    have hgt : (1 + δ) ^ 2 < rSq (φFlow t y) := lt_of_not_ge hnot
    have hall : ∀ s ∈ Set.Icc 0 T₁, (1 + δ) ^ 2 < rSq (φFlow s y) ∧ rSq (φFlow s y) ≤ M₁ := by
      intro s hs
      refine ⟨?_, rSq_φFlow_le_of_ge_one (by linarith) hs.1 (by simpa [φFlow_zero] using hy_rSq)⟩
      by_contra hle_not
      have hle : rSq (φFlow s y) ≤ (1 + δ) ^ 2 := le_of_not_gt hle_not
      have := rSq_φFlow_le_of_ge_one (by nlinarith) (hs.2.trans ht1) hle
      linarith
    have haux_anti : AntitoneOn (fun s => rSq (φFlow s y) + m₁ * s) (Set.Icc 0 T₁) := by
      have hhd : ∀ s : ℝ, HasDerivAt (fun u => rSq (φFlow u y) + m₁ * u)
          (-4 * rSq (φFlow s y) * gRad (rSq (φFlow s y)) + m₁) s := fun s =>
        ((hasDerivAt_rSq_φFlow s y).add ((hasDerivAt_id' s).const_mul m₁)).congr_deriv (by ring)
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T₁)
        (fun s _ => (hhd s).continuousAt.continuousWithinAt)
        (fun s _ => (hhd s).differentiableAt.differentiableWithinAt) ?_
      intro s hs
      rw [interior_Icc] at hs
      obtain ⟨hs_low, hs_high⟩ := hall s ⟨hs.1.le, hs.2.le⟩
      rw [(hhd s).deriv]
      set u := rSq (φFlow s y)
      have hu1 : 1 ≤ u := by nlinarith
      have hw_low : δ ≤ u - 1 := by nlinarith
      have hw_high : u - 1 ≤ M₁ := by linarith
      have hden_le : 1 + (u - 1) ^ 4 ≤ 1 + M₁ ^ 4 := by
        have : (u - 1) ^ 4 ≤ M₁ ^ 4 := pow_le_pow_left₀ (by positivity) hw_high 4
        linarith
      have hnum_ge : 4 * δ ^ 3 ≤ 4 * u * (u - 1) ^ 3 := by
        have hpow : δ ^ 3 ≤ (u - 1) ^ 3 := pow_le_pow_left₀ hδ_pos.le hw_low 3
        nlinarith [pow_nonneg hδ_pos.le 3]
      have hdiv_ge : m₁ ≤ 4 * u * gRad u := by
        dsimp [m₁, gRad]
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (one_add_pow4_pos (u - 1))]
        calc 4 * δ ^ 3 * (1 + (u - 1) ^ 4)
            ≤ 4 * δ ^ 3 * (1 + M₁ ^ 4) := mul_le_mul_of_nonneg_left hden_le (by positivity)
          _ ≤ 4 * u * (u - 1) ^ 3 * (1 + M₁ ^ 4) :=
              mul_le_mul_of_nonneg_right hnum_ge (by positivity)
      linarith
    have hineq := haux_anti ⟨le_rfl, hT₁_pos.le⟩ ⟨hT₁_pos.le, le_rfl⟩ hT₁_pos.le
    simp only [φFlow_zero, mul_zero, add_zero] at hineq
    have hmT : m₁ * T₁ = M₁ + m₁ := by
      dsimp [T₁]; field_simp [hm₁_pos.ne']
    linarith [rSq_nonneg (φFlow T₁ y)]
  have hz_done : (φFlow t y 2) ^ 2 ≤ δ ^ 2 := by
    by_contra hnot
    have hgt : δ ^ 2 < (φFlow t y 2) ^ 2 := lt_of_not_ge hnot
    have hall : ∀ s ∈ Set.Icc 0 T₂, δ ^ 2 < (φFlow s y 2) ^ 2 ∧ (φFlow s y 2) ^ 2 ≤ M₁ := by
      intro s hs
      refine ⟨lt_of_lt_of_le hgt (zSq_φFlow_antitone y (hs.2.trans ht2)), ?_⟩
      exact (zSq_φFlow_antitone y hs.1).trans (by simpa [φFlow_zero] using hy_zSq)
    have haux_anti : AntitoneOn (fun s => (φFlow s y 2) ^ 2 + m₂ * s) (Set.Icc 0 T₂) := by
      have hhd : ∀ s : ℝ, HasDerivAt (fun u => (φFlow u y 2) ^ 2 + m₂ * u)
          (2 * (φFlow s y 2) * fVec (φFlow s y) 2 + m₂) s := fun s =>
        ((hasDerivAt_zSq_φFlow s y).add ((hasDerivAt_id' s).const_mul m₂)).congr_deriv (by ring)
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T₂)
        (fun s _ => (hhd s).continuousAt.continuousWithinAt)
        (fun s _ => (hhd s).differentiableAt.differentiableWithinAt) ?_
      intro s hs
      rw [interior_Icc] at hs
      obtain ⟨hs_low, hs_high⟩ := hall s ⟨hs.1.le, hs.2.le⟩
      rw [(hhd s).deriv]
      have hmf := mul_fVec2_le (φFlow s y)
      set q := (φFlow s y 2) ^ 2
      have hq4 : (φFlow s y 2) ^ 4 = q ^ 2 := by dsimp [q]; ring
      have hdiv_ge : m₂ ≤ 2 * (φFlow s y 2) ^ 4 / (1 + (φFlow s y 2) ^ 2) := by
        dsimp [m₂]
        rw [hq4, div_le_div_iff₀ (by positivity) (one_add_sq_pos (φFlow s y 2))]
        have hq_sq : δ ^ 4 ≤ q ^ 2 := by
          have : (δ ^ 2) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by positivity) hs_low.le 2
          linarith [show (δ ^ 2) ^ 2 = δ ^ 4 by ring]
        calc 2 * δ ^ 4 * (1 + q)
            ≤ 2 * δ ^ 4 * (1 + M₁) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ ≤ 2 * q ^ 2 * (1 + M₁) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hmf' : 2 * (φFlow s y 2) * fVec (φFlow s y) 2 ≤
          -(2 * (φFlow s y 2) ^ 4 / (1 + (φFlow s y 2) ^ 2)) := by
        simpa [neg_mul, neg_div] using hmf
      linarith
    have hineq := haux_anti ⟨le_rfl, hT₂_pos.le⟩ ⟨hT₂_pos.le, le_rfl⟩ hT₂_pos.le
    simp only [φFlow_zero, mul_zero, add_zero] at hineq
    have hmT : m₂ * T₂ = M₁ + m₂ := by
      dsimp [T₂]; field_simp [hm₂_pos.ne']
    linarith [sq_nonneg (φFlow T₂ y 2)]
  exact infDist_KDisk_lt hδ_pos h2δ_lt hr_done hz_done

/-! ### Section 4: Stationary points and Lyapunov stability of periodic orbits -/

lemma fVec_eq_zero_iff (x : E 3) : fVec x = 0 ↔ x = 0 := by
  constructor
  · intro hf
    have hf0 : fVec x 0 = 0 := by rw [hf]; rfl
    have hf1 : fVec x 1 = 0 := by rw [hf]; rfl
    have hf2 : fVec x 2 = 0 := by rw [hf]; rfl
    have hrs : rSq x = 0 := by
      have hcomb : -(x 1) * fVec x 0 + (x 0) * fVec x 1 = rSq x := by
        simp only [fVec, vec3_apply_0, vec3_apply_1, rSq]; ring
      rw [hf0, hf1] at hcomb
      linarith
    have hx0 : x 0 = 0 := by unfold rSq at hrs; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by unfold rSq at hrs; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx2 : x 2 = 0 := by
      by_contra hne2
      have hle := mul_fVec2_le x
      rw [hf2, mul_zero] at hle
      have hpos4 : 0 < (x 2) ^ 4 := by positivity
      have hneg : -2 * (x 2) ^ 4 / (1 + (x 2) ^ 2) < 0 :=
        div_neg_of_neg_of_pos (by linarith) (one_add_sq_pos (x 2))
      linarith
    exact ext_E3 hx0 hx1 hx2
  · rintro rfl; exact fVec_zero

lemma mem_ΓCircle_of_periodic {x : E 3} {T : ℝ} (hne : fVec x ≠ 0) (hT : 0 < T)
    (hper : φFlow T x = x) : x ∈ ΓCircle := by
  have hx2 : x 2 = 0 := by
    by_contra hz_ne
    have hstrict : StrictAntiOn (fun s => (φFlow s x 2) ^ 2) (Set.Icc 0 T) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 T)
        (fun s _ => (hasDerivAt_zSq_φFlow s x).continuousAt.continuousWithinAt) ?_
      intro s hs
      rw [interior_Icc] at hs
      rw [(hasDerivAt_zSq_φFlow s x).deriv]
      have hzs_ne : φFlow s x 2 ≠ 0 := fun h0 => hz_ne ((φFlow_coord2_eq_zero_iff s x).mp h0)
      have hpos4 : 0 < (φFlow s x 2) ^ 4 := by positivity
      have hneg : -2 * (φFlow s x 2) ^ 4 / (1 + (φFlow s x 2) ^ 2) < 0 :=
        div_neg_of_neg_of_pos (by linarith) (one_add_sq_pos _)
      exact (mul_fVec2_le (φFlow s x)).trans_lt hneg
    have hlt := hstrict ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT
    dsimp at hlt
    rw [hper, φFlow_zero] at hlt
    exact lt_irrefl _ hlt
  have hrs_ne0 : rSq x ≠ 0 := by
    intro h0
    have hx0 : x 0 = 0 := by unfold rSq at h0; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by unfold rSq at h0; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    exact hne ((fVec_eq_zero_iff x).mpr (ext_E3 hx0 hx1 hx2))
  have hrs_pos_all : ∀ s : ℝ, 0 < rSq (φFlow s x) := fun s =>
    lt_of_le_of_ne (rSq_nonneg _) (fun h => hrs_ne0 ((rSq_φFlow_eq_zero_iff s x).mp h.symm))
  refine ⟨?_, hx2⟩
  by_contra hrs_ne1
  have hrs_ne1_all : ∀ s : ℝ, rSq (φFlow s x) ≠ 1 := by
    intro s h1
    have hzΓ : φFlow s x ∈ ΓCircle := ⟨h1, φFlow_coord2_eq_zero_of_eq_zero hx2 s⟩
    have hx_eq : x = rotOrb (φFlow s x) (-s) := by
      rw [← φFlow_eq_rotOrb hzΓ (-s), φFlow_neg_apply]
    exact hrs_ne1 (by rw [hx_eq]; exact rSq_rotOrb h1 (-s))
  rcases lt_or_gt_of_ne hrs_ne1 with hlt1 | hgt1
  · have hall_lt1 : ∀ s ∈ Set.Icc 0 T, rSq (φFlow s x) < 1 := by
      intro s hs
      by_contra hnot
      have hge : 1 ≤ rSq (φFlow s x) := le_of_not_gt hnot
      have hgt : 1 < rSq (φFlow s x) := lt_of_le_of_ne hge (hrs_ne1_all s).symm
      have hcont : ContinuousOn (fun u => rSq (φFlow u x)) (Set.Icc 0 s) :=
        fun u _ => (hasDerivAt_rSq_φFlow u x).continuousAt.continuousWithinAt
      obtain ⟨u₀, _, hu₀⟩ := intermediate_value_Icc hs.1 hcont
        ⟨by simpa [φFlow_zero] using hlt1.le, hgt.le⟩
      exact hrs_ne1_all u₀ hu₀
    have hstrict : StrictAntiOn (fun s => - rSq (φFlow s x)) (Set.Icc 0 T) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 T)
        (fun s _ => (hasDerivAt_rSq_φFlow s x).fun_neg.continuousAt.continuousWithinAt) ?_
      intro s hs
      rw [interior_Icc] at hs
      rw [(hasDerivAt_rSq_φFlow s x).fun_neg.deriv]
      have hs1 : rSq (φFlow s x) < 1 := hall_lt1 s ⟨hs.1.le, hs.2.le⟩
      have hs0 : 0 < rSq (φFlow s x) := hrs_pos_all s
      have hg_neg : gRad (rSq (φFlow s x)) < 0 := by
        unfold gRad
        exact div_neg_of_neg_of_pos (Odd.pow_neg (by decide) (by linarith)) (one_add_pow4_pos _)
      nlinarith
    have hlt := hstrict ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT
    dsimp at hlt
    rw [hper, φFlow_zero] at hlt
    exact lt_irrefl _ hlt
  · have hall_gt1 : ∀ s ∈ Set.Icc 0 T, 1 < rSq (φFlow s x) := by
      intro s hs
      by_contra hnot
      have hle : rSq (φFlow s x) ≤ 1 := le_of_not_gt hnot
      have hlt : rSq (φFlow s x) < 1 := lt_of_le_of_ne hle (hrs_ne1_all s)
      have hcont : ContinuousOn (fun u => rSq (φFlow u x)) (Set.Icc 0 s) :=
        fun u _ => (hasDerivAt_rSq_φFlow u x).continuousAt.continuousWithinAt
      obtain ⟨u₀, _, hu₀⟩ := intermediate_value_Icc' hs.1 hcont
        ⟨hlt.le, by simpa [φFlow_zero] using hgt1.le⟩
      exact hrs_ne1_all u₀ hu₀
    have hstrict : StrictAntiOn (fun s => rSq (φFlow s x)) (Set.Icc 0 T) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 T)
        (fun s _ => (hasDerivAt_rSq_φFlow s x).continuousAt.continuousWithinAt) ?_
      intro s hs
      rw [interior_Icc] at hs
      rw [(hasDerivAt_rSq_φFlow s x).deriv]
      have hs1 : 1 < rSq (φFlow s x) := hall_gt1 s ⟨hs.1.le, hs.2.le⟩
      have hg_pos : 0 < gRad (rSq (φFlow s x)) := by
        unfold gRad
        exact div_pos (pow_pos (by linarith) 3) (one_add_pow4_pos _)
      nlinarith
    have hlt := hstrict ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT
    dsimp at hlt
    rw [hper, φFlow_zero] at hlt
    exact lt_irrefl _ hlt

lemma orbit_eq_ΓCircle {x : E 3} (hx : x ∈ ΓCircle) : orbit φFlow x = ΓCircle := by
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    dsimp
    rw [φFlow_eq_rotOrb hx t]
    exact rotOrb_mem_ΓCircle hx t
  · intro hy
    set u : ℝ := y 0 * x 0 + y 1 * x 1
    set v : ℝ := y 1 * x 0 - y 0 * x 1
    have huv : u ^ 2 + v ^ 2 = 1 := by
      have hcalc : u ^ 2 + v ^ 2 = ((x 0) ^ 2 + (x 1) ^ 2) * ((y 0) ^ 2 + (y 1) ^ 2) := by
        dsimp [u, v]; ring
      rw [hcalc, show (x 0) ^ 2 + (x 1) ^ 2 = 1 from hx.1,
          show (y 0) ^ 2 + (y 1) ^ 2 = 1 from hy.1, mul_one]
    let z : ℂ := ⟨u, v⟩
    have hz_norm : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk]
      have h1 : u * u + v * v = 1 := by nlinarith
      rw [h1, Real.sqrt_one]
    have hz_ne : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz_norm; norm_num at hz_norm
    let θ := Complex.arg z
    have hcos : Real.cos θ = u := by
      rw [Complex.cos_arg hz_ne, hz_norm, div_one]
    have hsin : Real.sin θ = v := by
      rw [Complex.sin_arg, hz_norm, div_one]
    refine ⟨θ, ?_⟩
    dsimp
    rw [φFlow_eq_rotOrb hx θ]
    apply ext_E3
    · simp only [rotOrb, vec3_apply_0, hcos, hsin]
      calc u * x 0 - v * x 1 = y 0 * ((x 0) ^ 2 + (x 1) ^ 2) := by dsimp [u, v]; ring
        _ = y 0 * 1 := by rw [show (x 0) ^ 2 + (x 1) ^ 2 = 1 from hx.1]
        _ = y 0 := mul_one _
    · simp only [rotOrb, vec3_apply_1, hcos, hsin]
      calc v * x 0 + u * x 1 = y 1 * ((x 0) ^ 2 + (x 1) ^ 2) := by dsimp [u, v]; ring
        _ = y 1 * 1 := by rw [show (x 0) ^ 2 + (x 1) ^ 2 = 1 from hx.1]
        _ = y 1 := mul_one _
    · simp only [rotOrb, vec3_apply_2, hy.2]

noncomputable def lyapΓ (z : E 3) : ℝ := (rSq z - 1) ^ 2 + (z 2) ^ 2

lemma lyapΓ_φFlow_antitone (y : E 3) : Antitone (fun t => lyapΓ (φFlow t y)) := by
  have hhd : ∀ s : ℝ, HasDerivAt (fun u => lyapΓ (φFlow u y))
      (2 * (rSq (φFlow s y) - 1) * (-4 * rSq (φFlow s y) * gRad (rSq (φFlow s y))) +
        2 * (φFlow s y 2) * fVec (φFlow s y) 2) s := fun s => by
    unfold lyapΓ
    have hr : HasDerivAt (fun u => (rSq (φFlow u y) - 1) ^ 2)
        (2 * (rSq (φFlow s y) - 1) * (-4 * rSq (φFlow s y) * gRad (rSq (φFlow s y)))) s :=
      (((hasDerivAt_rSq_φFlow s y).sub_const 1).pow 2).congr_deriv (by ring)
    exact hr.add (hasDerivAt_zSq_φFlow s y)
  have hanti := antitoneOn_of_deriv_nonpos convex_univ
    (fun s _ => (hhd s).continuousAt.continuousWithinAt)
    (fun s _ => (hhd s).differentiableAt.differentiableWithinAt)
    (fun s _ => by
      rw [(hhd s).deriv]
      have h1 : 2 * (rSq (φFlow s y) - 1) * (-4 * rSq (φFlow s y) * gRad (rSq (φFlow s y))) ≤ 0 := by
        set u := rSq (φFlow s y)
        have hu : 0 ≤ u := rSq_nonneg _
        unfold gRad
        have heq : 2 * (u - 1) * (-4 * u * ((u - 1) ^ 3 / (1 + (u - 1) ^ 4))) =
            -(8 * u * (u - 1) ^ 4 / (1 + (u - 1) ^ 4)) := by ring
        rw [heq, neg_nonpos]
        positivity
      have h2 : 2 * (φFlow s y 2) * fVec (φFlow s y) 2 ≤ 0 := by
        have hp4 : 0 ≤ (φFlow s y 2) ^ 4 := by positivity
        exact (mul_fVec2_le (φFlow s y)).trans
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (one_add_sq_pos _).le)
      linarith)
  intro a b hab
  exact hanti trivial trivial hab

lemma not_onUnstablePeriodicOrbit (x : E 3) : ¬ OnUnstablePeriodicOrbit fVec φFlow x := by
  rintro ⟨hne, ⟨T, hT, hper⟩, hunstab⟩
  have hxΓ : x ∈ ΓCircle := mem_ΓCircle_of_periodic hne hT hper
  have horb : orbit φFlow x = ΓCircle := orbit_eq_ΓCircle hxΓ
  apply hunstab
  intro ε hε
  set η : ℝ := min (1 / 2) (ε / 3)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have h2η_lt : 2 * η < ε := by
    have : η ≤ ε / 3 := min_le_right _ _
    linarith
  set δ : ℝ := η / 7
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_half : δ ≤ 1 / 2 := by dsimp [δ]; linarith
  refine ⟨δ, hδ_pos, fun y hy t ht => ?_⟩
  rw [horb] at hy ⊢
  rw [infDist_lt_iff ΓCircle_nonempty] at hy
  obtain ⟨p, hpΓ, hdyp⟩ := hy
  have hp_norm : ‖p‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg p) zero_le_one, norm_sq_E3, one_pow, hpΓ.2]
    have : (p 0) ^ 2 + (p 1) ^ 2 = 1 := hpΓ.1
    linarith
  have hdist_norm : ‖y - p‖ < δ := by rwa [← dist_eq_norm]
  have hy_norm : ‖y‖ ≤ 2 := by
    calc ‖y‖ = ‖p + (y - p)‖ := by abel_nf
      _ ≤ ‖p‖ + ‖y - p‖ := norm_add_le _ _
      _ ≤ 1 + 1 / 2 := by linarith
      _ ≤ 2 := by norm_num
  have hlyap_y : lyapΓ y < η ^ 2 := by
    have hr_diff : |rSq y - 1| ≤ 6 * ‖y - p‖ := by
      have heq : rSq y - 1 = (y 0 - p 0) * (y 0 + p 0) + (y 1 - p 1) * (y 1 + p 1) := by
        have hp1 : (p 0) ^ 2 + (p 1) ^ 2 = 1 := hpΓ.1
        unfold rSq; linarith [show (y 0) ^ 2 - (p 0) ^ 2 = (y 0 - p 0) * (y 0 + p 0) by ring,
                              show (y 1) ^ 2 - (p 1) ^ 2 = (y 1 - p 1) * (y 1 + p 1) by ring]
      rw [heq]
      have hd0 : |y 0 - p 0| ≤ ‖y - p‖ := abs_coord_le_norm (y - p) 0
      have hd1 : |y 1 - p 1| ≤ ‖y - p‖ := abs_coord_le_norm (y - p) 1
      have hs0 : |y 0 + p 0| ≤ 3 := by
        calc |y 0 + p 0| ≤ |y 0| + |p 0| := abs_add_le _ _
          _ ≤ ‖y‖ + ‖p‖ := add_le_add (abs_coord_le_norm y 0) (abs_coord_le_norm p 0)
          _ ≤ 2 + 1 := by linarith
          _ = 3 := by norm_num
      have hs1 : |y 1 + p 1| ≤ 3 := by
        calc |y 1 + p 1| ≤ |y 1| + |p 1| := abs_add_le _ _
          _ ≤ ‖y‖ + ‖p‖ := add_le_add (abs_coord_le_norm y 1) (abs_coord_le_norm p 1)
          _ ≤ 2 + 1 := by linarith
          _ = 3 := by norm_num
      calc |(y 0 - p 0) * (y 0 + p 0) + (y 1 - p 1) * (y 1 + p 1)|
          ≤ |(y 0 - p 0) * (y 0 + p 0)| + |(y 1 - p 1) * (y 1 + p 1)| := abs_add_le _ _
        _ = |y 0 - p 0| * |y 0 + p 0| + |y 1 - p 1| * |y 1 + p 1| := by simp [abs_mul]
        _ ≤ ‖y - p‖ * 3 + ‖y - p‖ * 3 := add_le_add
            (mul_le_mul hd0 hs0 (abs_nonneg _) (norm_nonneg _))
            (mul_le_mul hd1 hs1 (abs_nonneg _) (norm_nonneg _))
        _ = 6 * ‖y - p‖ := by ring
    have hz_diff : |y 2| ≤ ‖y - p‖ := by
      simpa [hpΓ.2] using abs_coord_le_norm (y - p) 2
    unfold lyapΓ
    have h1 : (rSq y - 1) ^ 2 ≤ 36 * ‖y - p‖ ^ 2 := by
      have := sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr hr_diff
      rw [sq_abs] at this; linarith [show (6 * ‖y - p‖) ^ 2 = 36 * ‖y - p‖ ^ 2 by ring]
    have h2 : (y 2) ^ 2 ≤ ‖y - p‖ ^ 2 := by
      have := sq_le_sq₀ (abs_nonneg _) (norm_nonneg _) |>.mpr hz_diff
      rwa [sq_abs] at this
    have h3 : ‖y - p‖ ^ 2 < δ ^ 2 := sq_lt_sq₀ (norm_nonneg _) hδ_pos.le |>.mpr hdist_norm
    have h4 : 37 * δ ^ 2 < η ^ 2 := by dsimp [δ]; nlinarith
    nlinarith
  set z := φFlow t y
  have hlyap_z : lyapΓ z < η ^ 2 :=
    (lyapΓ_φFlow_antitone y ht).trans_lt (by simpa [φFlow_zero] using hlyap_y)
  have hrz_sub : (rSq z - 1) ^ 2 ≤ η ^ 2 := by
    unfold lyapΓ at hlyap_z; nlinarith [sq_nonneg (z 2)]
  have hzz_sq : (z 2) ^ 2 ≤ η ^ 2 := by
    unfold lyapΓ at hlyap_z; nlinarith [sq_nonneg (rSq z - 1)]
  have hrz_abs : |rSq z - 1| ≤ η :=
    (sq_le_sq₀ (abs_nonneg _) hη_pos.le).mp (by rwa [sq_abs])
  have hrz_pos : 0 < rSq z := by
    have := (abs_le.mp hrz_abs).1
    linarith
  set r := Real.sqrt (rSq z)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hrz_pos
  have hr_sq : r ^ 2 = rSq z := Real.sq_sqrt hrz_pos.le
  set q : E 3 := vec3 (z 0 / r) (z 1 / r) 0
  have hqΓ : q ∈ ΓCircle := by
    refine ⟨?_, rfl⟩
    unfold rSq
    simp only [q, vec3_apply_0, vec3_apply_1]
    have heq : (z 0 / r) ^ 2 + (z 1 / r) ^ 2 = rSq z / r ^ 2 := by
      unfold rSq; field_simp [hr_pos.ne']
    rw [heq, hr_sq, div_self hrz_pos.ne']
  refine (infDist_le_dist_of_mem hqΓ).trans_lt ?_
  rw [dist_eq_norm]
  have hnorm_lt : ‖z - q‖ < 2 * η := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (by positivity), norm_sq_E3]
    have h0 : (z - q) 0 = ((r - 1) / r) * z 0 := by
      change z 0 - z 0 / r = _; field_simp [hr_pos.ne']
    have h1 : (z - q) 1 = ((r - 1) / r) * z 1 := by
      change z 1 - z 1 / r = _; field_simp [hr_pos.ne']
    have h2 : (z - q) 2 = z 2 := by change z 2 - 0 = z 2; ring
    rw [h0, h1, h2]
    have hrad : (((r - 1) / r) * z 0) ^ 2 + (((r - 1) / r) * z 1) ^ 2 = (r - 1) ^ 2 := by
      calc (((r - 1) / r) * z 0) ^ 2 + (((r - 1) / r) * z 1) ^ 2
          = ((r - 1) ^ 2 / r ^ 2) * rSq z := by unfold rSq; ring
        _ = ((r - 1) ^ 2 / rSq z) * rSq z := by rw [hr_sq]
        _ = (r - 1) ^ 2 := div_mul_cancel₀ _ hrz_pos.ne'
    have hr1_le : (r - 1) ^ 2 ≤ η ^ 2 := by
      have hprod : (r - 1) ^ 2 * (r + 1) ^ 2 = (rSq z - 1) ^ 2 := by
        rw [← hr_sq]; ring
      have hrp1 : 1 ≤ (r + 1) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (r - 1)]
    nlinarith
  exact hnorm_lt.trans h2η_lt

/-! ### Section 5: Variational derivative `fderiv ℝ (φFlow t)` at `0` and `xStar` via Grönwall -/

lemma exists_taylor_quad_bound :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ z ∈ closedBall (0 : E 3) 3, ∀ w ∈ closedBall (0 : E 3) 3,
      ‖fVec z - fVec w - dfCLM w (z - w)‖ ≤ C₂ * ‖z - w‖ ^ 2 := by
  have hfd_cd : ContDiff ℝ 1 (fderiv ℝ fVec) :=
    fVec_contDiff_top.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)
  have hfd_diff : Differentiable ℝ (fderiv ℝ fVec) := hfd_cd.differentiable one_ne_zero
  have hfd2_cont : Continuous (fun p : E 3 => ‖fderiv ℝ (fderiv ℝ fVec) p‖) :=
    (hfd_cd.continuous_fderiv one_ne_zero).norm
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : E 3) 3).exists_bound_of_continuousOn
    hfd2_cont.continuousOn
  set C₂ : ℝ := max 0 C₀
  have hC₂_nn : 0 ≤ C₂ := le_max_left 0 C₀
  refine ⟨C₂, hC₂_nn, fun z hz w hw => ?_⟩
  have hlip_df : ∀ u ∈ closedBall (0 : E 3) 3, ‖dfCLM u - dfCLM w‖ ≤ C₂ * ‖u - w‖ := by
    intro u hu
    rw [← (hasFDerivAt_fVec u).fderiv, ← (hasFDerivAt_fVec w).fderiv]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun p _ => hfd_diff p)
      (fun p hp => (norm_norm (fderiv ℝ (fderiv ℝ fVec) p) ▸ hC₀ p hp).trans (le_max_right 0 C₀))
      (convex_closedBall 0 3) hw hu
  let G : E 3 → E 3 := fun u => fVec u - dfCLM w u
  have hG_fd : ∀ u : E 3, HasFDerivAt G (dfCLM u - dfCLM w) u :=
    fun u => (hasFDerivAt_fVec u).sub (dfCLM w).hasFDerivAt
  have hseg_sub : segment ℝ w z ⊆ closedBall (0 : E 3) 3 :=
    (convex_closedBall 0 3).segment_subset hw hz
  have hseg_norm : ∀ u ∈ segment ℝ w z, ‖u - w‖ ≤ ‖z - w‖ := by
    rintro u ⟨a, b, ha, hb, hab, rfl⟩
    have heq : (a • w + b • z) - w = b • (z - w) := by
      calc (a • w + b • z) - w = (a • w + b • z) - (a + b) • w := by rw [hab, one_smul]
        _ = b • (z - w) := by rw [add_smul, smul_sub]; abel
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
    have hb1 : b ≤ 1 := by linarith
    exact mul_le_of_le_one_left (norm_nonneg _) hb1
  have hG_bound : ‖G z - G w‖ ≤ (C₂ * ‖z - w‖) * ‖z - w‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun u _ => (hG_fd u).differentiableAt)
      (fun u hu => by
        rw [(hG_fd u).fderiv]
        exact (hlip_df u (hseg_sub hu)).trans
          (mul_le_mul_of_nonneg_left (hseg_norm u hu) hC₂_nn))
      (convex_segment w z)
      (left_mem_segment ℝ w z)
      (right_mem_segment ℝ w z)
  have hG_eq : G z - G w = fVec z - fVec w - dfCLM w (z - w) := by
    simp only [G, map_sub]; abel
  rw [← hG_eq]
  linarith [show (C₂ * ‖z - w‖) * ‖z - w‖ = C₂ * ‖z - w‖ ^ 2 by ring]

lemma norm_φFlow_sub_le {t : ℝ} (_ht : 0 ≤ t) (x₀ h : E 3) {s : ℝ} (hs : s ∈ Set.Icc 0 t) :
    ‖φFlow s (x₀ + h) - φFlow s x₀‖ ≤ Real.exp (500 * t) * ‖h‖ := by
  have hhd : ∀ u : ℝ, HasDerivAt (fun r => φFlow r (x₀ + h) - φFlow r x₀)
      (fVec (φFlow u (x₀ + h)) - fVec (φFlow u x₀)) u :=
    fun u => (φFlow_hasDerivAt u (x₀ + h)).sub (φFlow_hasDerivAt u x₀)
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun r => φFlow r (x₀ + h) - φFlow r x₀)
    (f' := fun r => fVec (φFlow r (x₀ + h)) - fVec (φFlow r x₀))
    (δ := ‖h‖) (K := 500) (ε := 0)
    (fun u _ => (hhd u).continuousAt.continuousWithinAt)
    (fun u _ => (hhd u).hasDerivWithinAt)
    (by simp [φFlow_zero])
    (fun u _ => by
      rw [add_zero, ← dist_eq_norm, ← dist_eq_norm]
      exact fVec_lipschitz.dist_le_mul _ _)
    s hs
  have hgb : gronwallBound ‖h‖ 500 0 (s - 0) ≤ Real.exp (500 * t) * ‖h‖ := by
    simp only [gronwallBound, sub_zero, zero_div]
    split_ifs with h500
    · norm_num at h500
    · simp only [zero_mul, add_zero]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hs.2])) (norm_nonneg h)
  exact hgr.trans hgb

lemma hasFDerivAt_φFlow_of_linear_ode {t : ℝ} (ht : 0 ≤ t) {x₀ : E 3}
    (hx₀ : ∀ s ∈ Set.Icc 0 t, ‖φFlow s x₀‖ ≤ 1)
    {L : ℝ → (E 3 →L[ℝ] E 3)}
    (hL0 : L 0 = ContinuousLinearMap.id ℝ (E 3))
    (hLd : ∀ s : ℝ, ∀ h : E 3, HasDerivAt (fun u => L u h) (dfCLM (φFlow s x₀) (L s h)) s) :
    HasFDerivAt (φFlow t) (L t) x₀ := by
  obtain ⟨C₂, hC₂_nn, hTay⟩ := exists_taylor_quad_bound
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set E_t : ℝ := Real.exp (500 * t)
  have hEt_pos : 0 < E_t := Real.exp_pos _
  set M_t : ℝ := C₂ * E_t ^ 2 * E_t + 1
  have hMt_pos : 0 < M_t := by dsimp [M_t]; positivity
  set δ : ℝ := min (Real.exp (-500 * t)) (c / M_t)
  have hδ_pos : 0 < δ := lt_min (Real.exp_pos _) (div_pos hc hMt_pos)
  filter_upwards [Metric.ball_mem_nhds (0 : E 3) hδ_pos] with h hh
  rw [mem_ball_zero_iff] at hh
  have hh_exp : ‖h‖ < Real.exp (-500 * t) := hh.trans_le (min_le_left _ _)
  have hh_c : ‖h‖ ≤ c / M_t := hh.le.trans (min_le_right _ _)
  let err : ℝ → E 3 := fun s => φFlow s (x₀ + h) - φFlow s x₀ - L s h
  let err' : ℝ → E 3 := fun s =>
    fVec (φFlow s (x₀ + h)) - fVec (φFlow s x₀) - dfCLM (φFlow s x₀) (L s h)
  have herr_d : ∀ s : ℝ, HasDerivAt err (err' s) s := fun s =>
    ((φFlow_hasDerivAt s (x₀ + h)).sub (φFlow_hasDerivAt s x₀)).sub (hLd s h)
  set ε_h : ℝ := C₂ * E_t ^ 2 * ‖h‖ ^ 2
  have hε_nn : 0 ≤ ε_h := by dsimp [ε_h]; positivity
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := err) (f' := err') (δ := 0) (K := 500) (ε := ε_h) (a := 0) (b := t)
    (fun s _ => (herr_d s).continuousAt.continuousWithinAt)
    (fun s _ => (herr_d s).hasDerivWithinAt)
    (by simp [err, φFlow_zero, hL0])
    (fun s hs => by
      have hs_Icc : s ∈ Set.Icc 0 t := ⟨hs.1, hs.2.le⟩
      have hsep := norm_φFlow_sub_le ht x₀ h hs_Icc
      have hsep_lt1 : ‖φFlow s (x₀ + h) - φFlow s x₀‖ ≤ 1 := by
        calc ‖φFlow s (x₀ + h) - φFlow s x₀‖ ≤ E_t * ‖h‖ := hsep
          _ ≤ E_t * Real.exp (-500 * t) := mul_le_mul_of_nonneg_left hh_exp.le hEt_pos.le
          _ = 1 := by dsimp [E_t]; rw [← Real.exp_add]; simp
      have hw_ball : φFlow s x₀ ∈ closedBall (0 : E 3) 3 := by
        rw [mem_closedBall_zero_iff]; linarith [hx₀ s hs_Icc]
      have hz_ball : φFlow s (x₀ + h) ∈ closedBall (0 : E 3) 3 := by
        rw [mem_closedBall_zero_iff]
        calc ‖φFlow s (x₀ + h)‖
            = ‖φFlow s x₀ + (φFlow s (x₀ + h) - φFlow s x₀)‖ := by abel_nf
          _ ≤ ‖φFlow s x₀‖ + ‖φFlow s (x₀ + h) - φFlow s x₀‖ := norm_add_le _ _
          _ ≤ 1 + 1 := add_le_add (hx₀ s hs_Icc) hsep_lt1
          _ ≤ 3 := by norm_num
      have hsplit : err' s = dfCLM (φFlow s x₀) (err s) +
          (fVec (φFlow s (x₀ + h)) - fVec (φFlow s x₀) -
            dfCLM (φFlow s x₀) (φFlow s (x₀ + h) - φFlow s x₀)) := by
        simp only [err, err', map_sub]; abel
      rw [hsplit]
      have h1 : ‖dfCLM (φFlow s x₀) (err s)‖ ≤ 500 * ‖err s‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (norm_dfCLM_le _) (norm_nonneg _))
      have h2 : ‖fVec (φFlow s (x₀ + h)) - fVec (φFlow s x₀) -
          dfCLM (φFlow s x₀) (φFlow s (x₀ + h) - φFlow s x₀)‖ ≤ ε_h := by
        refine (hTay _ hz_ball _ hw_ball).trans ?_
        dsimp [ε_h]
        have hsq : ‖φFlow s (x₀ + h) - φFlow s x₀‖ ^ 2 ≤ (E_t * ‖h‖) ^ 2 :=
          sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr hsep
        linarith [mul_le_mul_of_nonneg_left hsq hC₂_nn,
                  show C₂ * (E_t * ‖h‖) ^ 2 = C₂ * E_t ^ 2 * ‖h‖ ^ 2 by ring]
      exact (norm_add_le _ _).trans (add_le_add h1 h2))
    t ⟨ht, le_rfl⟩
  have hgb_le : gronwallBound 0 500 ε_h (t - 0) ≤ M_t * ‖h‖ ^ 2 := by
    simp only [gronwallBound, sub_zero, zero_mul, zero_add]
    split_ifs with h500
    · norm_num at h500
    · have hexp_ge : 1 ≤ E_t := Real.one_le_exp (by positivity)
      have hdiv_le : ε_h / 500 * (E_t - 1) ≤ ε_h * E_t := by
        have h1 : ε_h / 500 ≤ ε_h := div_le_self hε_nn (by norm_num)
        have h2 : E_t - 1 ≤ E_t := by linarith
        exact mul_le_mul h1 h2 (by linarith) hε_nn
      calc ε_h / 500 * (Real.exp (500 * t) - 1) = ε_h / 500 * (E_t - 1) := rfl
        _ ≤ ε_h * E_t := hdiv_le
        _ = (C₂ * E_t ^ 2 * E_t) * ‖h‖ ^ 2 := by dsimp [ε_h]; ring
        _ ≤ M_t * ‖h‖ ^ 2 := by
            dsimp [M_t]; nlinarith [sq_nonneg ‖h‖]
  have herr_t : ‖err t‖ ≤ M_t * ‖h‖ ^ 2 := hgr.trans hgb_le
  have hMt_h : M_t * ‖h‖ ≤ c := (le_div_iff₀' hMt_pos).mp hh_c
  calc ‖φFlow t (x₀ + h) - φFlow t x₀ - L t h‖ = ‖err t‖ := rfl
    _ ≤ (M_t * ‖h‖) * ‖h‖ := by linarith [show M_t * ‖h‖ ^ 2 = (M_t * ‖h‖) * ‖h‖ by ring]
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hMt_h (norm_nonneg h)

/- Explicit `fderiv ℝ (φFlow t) 0` and `(mat _)ᴴ * mat _` -/
noncomputable def L0CLM (s : ℝ) : E 3 →L[ℝ] E 3 :=
  vec3CLM
    ((Real.exp s * Real.cos s) • proj3 0 - (Real.exp s * Real.sin s) • proj3 1)
    ((Real.exp s * Real.sin s) • proj3 0 + (Real.exp s * Real.cos s) • proj3 1)
    (Real.exp (-10 * s) • proj3 2)

lemma fderiv_φFlow_zero {t : ℝ} (ht : 0 ≤ t) : fderiv ℝ (φFlow t) 0 = L0CLM t := by
  refine (hasFDerivAt_φFlow_of_linear_ode ht ?_ ?_ ?_).fderiv
  · intro s _; rw [φFlow_apply_zero, norm_zero]; norm_num
  · ext h i; fin_cases i <;> simp [L0CLM]
  · intro s h
    rw [φFlow_apply_zero]
    have hdf0 : dfCLM 0 (L0CLM s h) =
        vec3 (L0CLM s h 0 - L0CLM s h 1) (L0CLM s h 0 + L0CLM s h 1) (-10 * L0CLM s h 2) := by
      have hg0 : gRad (rSq 0) = -1 / 2 := by norm_num [gRad, rSq]
      have ha0 : aRad (rSq 0) = 1 / 2 := by norm_num [aRad, rSq]
      have hb0 : bVert 0 = 0 := by norm_num [bVert]
      have hb0' : bVert' 0 = 1 := by norm_num [bVert']
      have hc0' : cVert' 0 = 0 := by norm_num [cVert']
      apply ext_E3
      · simp [dfCLM, dfL0, hg0]; ring
      · simp [dfCLM, dfL1, hg0]; ring
      · simp [dfCLM, dfL2, ha0, hb0, hb0', hc0']; norm_num
    rw [hdf0]
    simp only [L0CLM, vec3CLM_apply]
    have hexp : HasDerivAt Real.exp (Real.exp s) s := Real.hasDerivAt_exp s
    have hcos : HasDerivAt Real.cos (-Real.sin s) s := Real.hasDerivAt_cos s
    have hsin : HasDerivAt Real.sin (Real.cos s) s := Real.hasDerivAt_sin s
    have hexp10 : HasDerivAt (fun u => Real.exp (-10 * u)) (-10 * Real.exp (-10 * s)) s := by
      have hc := (Real.hasDerivAt_exp (-10 * s)).scomp s ((hasDerivAt_id' s).const_mul (-10))
      simpa [Function.comp_def, mul_comm] using hc
    refine hasDerivAt_vec3 ?_ ?_ ?_
    · exact (((hexp.mul hcos).mul_const (h 0)).sub
        ((hexp.mul hsin).mul_const (h 1))).congr_deriv (by simp; ring)
    · exact (((hexp.mul hsin).mul_const (h 0)).add
        ((hexp.mul hcos).mul_const (h 1))).congr_deriv (by simp; ring)
    · exact (hexp10.mul_const (h 2)).congr_deriv (by simp; ring)

/- Explicit `fderiv ℝ (φFlow t) xStar` and `(mat _).conjTranspose * mat _` -/
noncomputable def L1CLM (s : ℝ) : E 3 →L[ℝ] E 3 :=
  vec3CLM
    (Real.cos s • proj3 0 - Real.sin s • proj3 1)
    (Real.sin s • proj3 0 + Real.cos s • proj3 1)
    (proj3 2)

lemma fderiv_φFlow_xStar {t : ℝ} (ht : 0 ≤ t) : fderiv ℝ (φFlow t) xStar = L1CLM t := by
  refine (hasFDerivAt_φFlow_of_linear_ode ht ?_ ?_ ?_).fderiv
  · intro s _
    rw [φFlow_eq_rotOrb xStar_mem_ΓCircle s, ← sq_le_sq₀ (norm_nonneg _) zero_le_one, norm_sq_E3]
    have hr := rSq_rotOrb xStar_mem_ΓCircle.1 s
    unfold rSq rotOrb at hr
    simp only [rotOrb, vec3_apply_0, vec3_apply_1, vec3_apply_2] at hr ⊢
    linarith
  · ext h i; fin_cases i <;> simp [L1CLM]
  · intro s h
    have hyΓ : φFlow s xStar ∈ ΓCircle := by
      rw [φFlow_eq_rotOrb xStar_mem_ΓCircle s]
      exact rotOrb_mem_ΓCircle xStar_mem_ΓCircle s
    have hdf1 : dfCLM (φFlow s xStar) (L1CLM s h) =
        vec3 (- L1CLM s h 1) (L1CLM s h 0) 0 := by
      have hg1 : gRad (rSq (φFlow s xStar)) = 0 := by rw [hyΓ.1]; norm_num [gRad]
      have hg1' : gRad' (rSq (φFlow s xStar)) = 0 := by rw [hyΓ.1]; norm_num [gRad']
      have ha1 : aRad (rSq (φFlow s xStar)) = 0 := by rw [hyΓ.1]; norm_num [aRad]
      have hb1 : bVert (φFlow s xStar 2) = 0 := by rw [hyΓ.2]; norm_num [bVert]
      have hc1' : cVert' (φFlow s xStar 2) = 0 := by rw [hyΓ.2]; norm_num [cVert']
      apply ext_E3
      · simp [dfCLM, dfL0, hg1, hg1']
      · simp [dfCLM, dfL1, hg1, hg1']
      · simp [dfCLM, dfL2, ha1, hb1, hc1']
    rw [hdf1]
    simp only [L1CLM, vec3CLM_apply]
    refine hasDerivAt_vec3 ?_ ?_ (hasDerivAt_const s (h 2))
    · exact (((Real.hasDerivAt_cos s).mul_const (h 0)).sub
        ((Real.hasDerivAt_sin s).mul_const (h 1))).congr_deriv (by simp; ring)
    · exact (((Real.hasDerivAt_sin s).mul_const (h 0)).add
        ((Real.hasDerivAt_cos s).mul_const (h 1))).congr_deriv (by simp; ring)

lemma mat_apply_E3 (L : E 3 →L[ℝ] E 3) (i j : Fin 3) :
    mat L i j = (L (EuclideanSpace.single j (1 : ℝ))) i := by
  unfold mat
  rw [LinearMap.toMatrix_apply]
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]

lemma conjTranspose_mul_self_L0 (t : ℝ) :
    (mat (L0CLM t)).conjTranspose * mat (L0CLM t) =
      Matrix.diagonal ![Real.exp (2 * t), Real.exp (2 * t), Real.exp (-20 * t)] := by
  have hsc := Real.cos_sq_add_sin_sq t
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.conjTranspose_apply, star_trivial, mat_apply_E3, L0CLM, vec3CLM_apply]
  fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.single]
  · calc _ = (Real.exp t * Real.exp t) * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
      _ = Real.exp (2 * t) := by rw [hsc, mul_one, ← Real.exp_add]; congr 1; ring
  · ring
  · ring
  · calc _ = (Real.exp t * Real.exp t) * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
      _ = Real.exp (2 * t) := by rw [hsc, mul_one, ← Real.exp_add]; congr 1; ring
  · rw [← Real.exp_add]; congr 1; ring

lemma conjTranspose_mul_self_L1 (t : ℝ) :
    (mat (L1CLM t)).conjTranspose * mat (L1CLM t) = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hsc := Real.cos_sq_add_sin_sq t
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.conjTranspose_apply, star_trivial, mat_apply_E3, L1CLM, vec3CLM_apply]
  fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.single] <;> nlinarith [hsc]

/-! ### Section 6: Eigenvalues, Kaplan–Yorke dimension gap, and the disproof -/

lemma topSum_zero_m (lam : Fin 3 → ℝ) : topSum lam 0 = 0 := by
  unfold topSum
  have : Nonempty {s : Finset (Fin 3) // s.card = 0} := ⟨⟨∅, rfl⟩⟩
  have h_eq : (fun s : {s : Finset (Fin 3) // s.card = 0} => ∑ i ∈ s.1, lam i) = fun _ => 0 := by
    ext s
    rw [Finset.card_eq_zero.mp s.2, Finset.sum_empty]
  rw [h_eq, ciSup_const]

lemma topSum_three (lam : Fin 3 → ℝ) : topSum lam 3 = ∑ i : Fin 3, lam i := by
  unfold topSum
  have : Nonempty {s : Finset (Fin 3) // s.card = 3} := ⟨⟨Finset.univ, by simp⟩⟩
  have h_eq : (fun s : {s : Finset (Fin 3) // s.card = 3} => ∑ i ∈ s.1, lam i) =
      fun _ => ∑ i : Fin 3, lam i := by
    ext s
    rw [Finset.eq_univ_of_card s.1 (by simpa using s.2)]
  rw [h_eq, ciSup_const]

lemma topSum_two_le_of_le {lam : Fin 3 → ℝ} {c : ℝ} (h : ∀ i, lam i ≤ c) :
    topSum lam 2 ≤ 2 * c := by
  unfold topSum
  have : Nonempty {s : Finset (Fin 3) // s.card = 2} := ⟨⟨{0, 1}, by decide⟩⟩
  refine ciSup_le fun s => ?_
  calc ∑ i ∈ s.1, lam i ≤ ∑ _i ∈ s.1, c := Finset.sum_le_sum fun i _ => h i
    _ = (s.1.card : ℝ) * c := by simp
    _ = 2 * c := by rw [s.2]; norm_num

def kySet (lam : Fin 3 → ℝ) : Set ℝ :=
  {d : ℝ | 0 ≤ d ∧ d ≤ (3 : ℕ) ∧
    0 ≤ topSum lam ⌊d⌋₊ + (d - ⌊d⌋₊) * (topSum lam (⌊d⌋₊ + 1) - topSum lam ⌊d⌋₊)}

lemma zero_mem_kySet (lam : Fin 3 → ℝ) : (0 : ℝ) ∈ kySet lam := by
  refine ⟨le_rfl, by norm_num, ?_⟩
  simp [topSum_zero_m]

lemma bddAbove_kySet (lam : Fin 3 → ℝ) : BddAbove (kySet lam) :=
  ⟨3, fun _ hd => by exact_mod_cast hd.2.1⟩

lemma kaplanYorke_bounds (lam : Fin 3 → ℝ) : 0 ≤ kaplanYorke lam ∧ kaplanYorke lam ≤ 3 := by
  change 0 ≤ sSup (kySet lam) ∧ sSup (kySet lam) ≤ 3
  exact ⟨le_csSup (bddAbove_kySet lam) (zero_mem_kySet lam),
    csSup_le ⟨0, zero_mem_kySet lam⟩ fun _ hd => by exact_mod_cast hd.2.1⟩

lemma kaplanYorke_zero_vec : kaplanYorke (0 : Fin 3 → ℝ) = 3 := by
  refine le_antisymm (kaplanYorke_bounds _).2 ?_
  change 3 ≤ sSup (kySet 0)
  refine le_csSup (bddAbove_kySet 0) ?_
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hfl : ⌊(3 : ℝ)⌋₊ = 3 := by norm_num
  rw [hfl]
  simp [topSum_three]

lemma localLyapunovDim_le_three (y : E 3) : localLyapunovDim φFlow y ≤ 3 := by
  unfold localLyapunovDim
  have hcob : IsCoboundedUnder (· ≤ ·) atTop (fun t : ℝ => kaplanYorke (ftle φFlow t y)) :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop
      (Filter.Eventually.of_forall fun t => (kaplanYorke_bounds _).1)
  exact Filter.limsup_le_of_le hcob (Filter.Eventually.of_forall fun t => (kaplanYorke_bounds _).2)

lemma bddAbove_image_KDisk : BddAbove (localLyapunovDim φFlow '' KDisk) :=
  ⟨3, by rintro _ ⟨y, _, rfl⟩; exact localLyapunovDim_le_three y⟩

lemma ftle_xStar_eq_zero {t : ℝ} (ht : 0 < t) : ftle φFlow t xStar = 0 := by
  ext i
  unfold ftle
  set A := (mat (fderiv ℝ (φFlow t) xStar)).conjTranspose * mat (fderiv ℝ (φFlow t) xStar)
  have hA : A = 1 := by
    dsimp [A]; rw [fderiv_φFlow_xStar ht.le, conjTranspose_mul_self_L1]
  let hH := Matrix.isHermitian_conjTranspose_mul_self (mat (fderiv ℝ (φFlow t) xStar))
  have heig : hH.eigenvalues i = 1 := by
    rw [hH.eigenvalues_eq i]
    change RCLike.re (star (hH.eigenvectorBasis i).ofLp ⬝ᵥ A.mulVec (hH.eigenvectorBasis i).ofLp) = 1
    rw [hA, Matrix.one_mulVec]
    set u : E 3 := hH.eigenvectorBasis i
    have hu : (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 = 1 := by
      have hn : ‖u‖ = 1 := hH.eigenvectorBasis.norm_eq_one i
      have hsq := norm_sq_E3 u
      nlinarith
    simp only [dotProduct, Fin.sum_univ_three, star_trivial, RCLike.re_to_real]
    linarith [show u.ofLp 0 * u.ofLp 0 + u.ofLp 1 * u.ofLp 1 + u.ofLp 2 * u.ofLp 2 =
      (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 by ring]
  change Real.log (hH.eigenvalues i) / (2 * t) = 0
  rw [heig, Real.log_one, zero_div]

lemma localLyapunovDim_xStar : localLyapunovDim φFlow xStar = 3 := by
  refine le_antisymm (localLyapunovDim_le_three xStar) ?_
  unfold localLyapunovDim
  have hbnd : IsBoundedUnder (· ≤ ·) atTop (fun t : ℝ => kaplanYorke (ftle φFlow t xStar)) :=
    Filter.isBoundedUnder_of ⟨3, fun t => (kaplanYorke_bounds _).2⟩
  have hev : ∀ᶠ t : ℝ in atTop, (3 : ℝ) ≤ kaplanYorke (ftle φFlow t xStar) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    rw [ftle_xStar_eq_zero ht, kaplanYorke_zero_vec]
  exact Filter.le_limsup_of_frequently_le hev.frequently hbnd

lemma kaplanYorke_ftle_zero_le {t : ℝ} (ht : 0 < t) :
    kaplanYorke (ftle φFlow t 0) ≤ 5 / 2 := by
  set A := (mat (fderiv ℝ (φFlow t) 0)).conjTranspose * mat (fderiv ℝ (φFlow t) 0)
  have hA : A = Matrix.diagonal ![Real.exp (2 * t), Real.exp (2 * t), Real.exp (-20 * t)] := by
    dsimp [A]; rw [fderiv_φFlow_zero ht.le, conjTranspose_mul_self_L0]
  let hH := Matrix.isHermitian_conjTranspose_mul_self (mat (fderiv ℝ (φFlow t) 0))
  have heig_bounds : ∀ i : Fin 3, 0 < hH.eigenvalues i ∧ hH.eigenvalues i ≤ Real.exp (2 * t) := by
    intro i
    have heq := hH.eigenvalues_eq i
    change hH.eigenvalues i =
      RCLike.re (star (hH.eigenvectorBasis i).ofLp ⬝ᵥ A.mulVec (hH.eigenvectorBasis i).ofLp) at heq
    rw [hA] at heq
    set u : E 3 := hH.eigenvectorBasis i
    have hu : (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 = 1 := by
      have hn : ‖u‖ = 1 := hH.eigenvectorBasis.norm_eq_one i
      have hsq := norm_sq_E3 u
      nlinarith
    have hexpr : hH.eigenvalues i =
        Real.exp (2 * t) * (u 0) ^ 2 + Real.exp (2 * t) * (u 1) ^ 2 +
          Real.exp (-20 * t) * (u 2) ^ 2 := by
      rw [heq]
      simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three, star_trivial,
        RCLike.re_to_real]
      dsimp
      ring
    have hexp_le : Real.exp (-20 * t) ≤ Real.exp (2 * t) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp_pos : 0 < Real.exp (-20 * t) := Real.exp_pos _
    rw [hexpr]
    constructor
    · have hlow : Real.exp (-20 * t) * ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2) ≤
          Real.exp (2 * t) * (u 0) ^ 2 + Real.exp (2 * t) * (u 1) ^ 2 +
            Real.exp (-20 * t) * (u 2) ^ 2 := by
        nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
      rw [hu, mul_one] at hlow
      exact hexp_pos.trans_le hlow
    · calc Real.exp (2 * t) * (u 0) ^ 2 + Real.exp (2 * t) * (u 1) ^ 2 +
            Real.exp (-20 * t) * (u 2) ^ 2
          ≤ Real.exp (2 * t) * ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2) := by
            nlinarith [sq_nonneg (u 2)]
        _ = Real.exp (2 * t) := by rw [hu, mul_one]
  have hftle_le_one : ∀ i : Fin 3, ftle φFlow t 0 i ≤ 1 := by
    intro i
    unfold ftle
    change Real.log (hH.eigenvalues i) / (2 * t) ≤ 1
    rw [div_le_one (by positivity)]
    calc Real.log (hH.eigenvalues i)
        ≤ Real.log (Real.exp (2 * t)) :=
          Real.log_le_log (heig_bounds i).1 (heig_bounds i).2
      _ = 2 * t := Real.log_exp (2 * t)
  have htop2 : topSum (ftle φFlow t 0) 2 ≤ 2 := by
    simpa using topSum_two_le_of_le hftle_le_one
  have htop3 : topSum (ftle φFlow t 0) 3 = -8 := by
    rw [topSum_three]
    have hprod : ∏ i : Fin 3, hH.eigenvalues i = Real.exp (-16 * t) := by
      have hdet := hH.det_eq_prod_eigenvalues
      change A.det = ∏ i : Fin 3, hH.eigenvalues i at hdet
      rw [← hdet, hA, Matrix.det_diagonal, Fin.prod_univ_three]
      change Real.exp (2 * t) * Real.exp (2 * t) * Real.exp (-20 * t) = Real.exp (-16 * t)
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have hsum_log : ∑ i : Fin 3, Real.log (hH.eigenvalues i) = -16 * t := by
      rw [← Real.log_prod (fun i _ => (heig_bounds i).1.ne'), hprod, Real.log_exp]
    calc ∑ i : Fin 3, ftle φFlow t 0 i
        = (∑ i : Fin 3, Real.log (hH.eigenvalues i)) / (2 * t) := by
          unfold ftle; rw [Finset.sum_div]
      _ = (-16 * t) / (2 * t) := by rw [hsum_log]
      _ = -8 := by field_simp [ht.ne']; norm_num
  change sSup (kySet (ftle φFlow t 0)) ≤ 5 / 2
  refine csSup_le ⟨0, zero_mem_kySet _⟩ fun d hd => ?_
  by_contra hnot
  have hd_gt : 5 / 2 < d := lt_of_not_ge hnot
  have hd_le3 : d ≤ 3 := by exact_mod_cast hd.2.1
  rcases eq_or_lt_of_le hd_le3 with rfl | hd_lt3
  · have hfl : ⌊(3 : ℝ)⌋₊ = 3 := by norm_num
    have hineq := hd.2.2
    rw [hfl] at hineq
    simp only [Nat.cast_ofNat, sub_self, zero_mul, add_zero, htop3] at hineq
    linarith
  · have hfl : ⌊d⌋₊ = 2 := by
      rw [Nat.floor_eq_iff hd.1]
      exact ⟨by norm_num; linarith, by norm_num; linarith⟩
    have hineq := hd.2.2
    rw [hfl] at hineq
    simp only [Nat.cast_ofNat] at hineq
    rw [htop3] at hineq
    have hcomb : topSum (ftle φFlow t 0) 2 + (d - 2) * (-8 - topSum (ftle φFlow t 0) 2) =
        (3 - d) * topSum (ftle φFlow t 0) 2 - 8 * (d - 2) := by ring
    rw [hcomb] at hineq
    have hmul : (3 - d) * topSum (ftle φFlow t 0) 2 ≤ (3 - d) * 2 :=
      mul_le_mul_of_nonneg_left htop2 (by linarith)
    linarith

lemma localLyapunovDim_zero_le : localLyapunovDim φFlow 0 ≤ 5 / 2 := by
  unfold localLyapunovDim
  have hcob : IsCoboundedUnder (· ≤ ·) atTop (fun t : ℝ => kaplanYorke (ftle φFlow t 0)) :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop
      (Filter.Eventually.of_forall fun t => (kaplanYorke_bounds _).1)
  refine Filter.limsup_le_of_le hcob ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  exact kaplanYorke_ftle_zero_le ht

end EdenCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_eden_s_conjecture.main) := by
  intro hmain
  obtain ⟨x, hxK, hcase, hdim⟩ := hmain 3
    EdenCounterexample.fVec
    EdenCounterexample.φFlow
    EdenCounterexample.KDisk
    EdenCounterexample.fVec_contDiff_one
    EdenCounterexample.φFlow_zero
    EdenCounterexample.φFlow_add
    EdenCounterexample.φFlow_hasDerivAt
    EdenCounterexample.isGlobalAttractor_KDisk
  have hx0 : x = 0 := by
    rcases hcase with hstat | hper
    · exact (EdenCounterexample.fVec_eq_zero_iff x).mp hstat
    · exact False.elim (EdenCounterexample.not_onUnstablePeriodicOrbit x hper)
  subst hx0
  have hlow : (3 : ℝ) ≤ sSup (OMA.S_wp_eden_s_conjecture.localLyapunovDim
      EdenCounterexample.φFlow '' EdenCounterexample.KDisk) := by
    rw [← EdenCounterexample.localLyapunovDim_xStar]
    exact le_csSup EdenCounterexample.bddAbove_image_KDisk
      ⟨EdenCounterexample.xStar, EdenCounterexample.xStar_mem_KDisk, rfl⟩
  have hhigh := EdenCounterexample.localLyapunovDim_zero_le
  linarith
