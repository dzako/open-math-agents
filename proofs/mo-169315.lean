import OMAStatements.S_mo_169315

/-!
Disproof of `mo-169315` (The Moyal action of a planar vector field).

Consider the planar cubic polynomial vector field
  `P₀(x, y) = -y + x(1 - x² - y²)`,  `Q₀(x, y) = x + y(1 - x² - y²)`,
whose unique nontrivial periodic orbit (hence limit cycle) is the unit circle
  `γ₀ = {(x, y) ∈ ℝ² | x² + y² = 1}`,
parametrized by `c₀(t) = (cos t, sin t)` of period `2π`.

Take the real-valued smooth (polynomial) function `f₀(x, y) = (x² + y²) / 2`, so that
`∂_x f₀ = x` and `∂_y f₀ = y`. Since all partial derivatives of `∂_x f₀` and `∂_y f₀` of total
order `≥ 2` vanish identically, the Moyal series for both `f_x * P₀ + f_y * Q₀` and
`P₀ * f_x + Q₀ * f_y` terminate at order `k = 1`. On `γ₀` (`x² + y² = 1`), the `k = 0`
(commutative) term `(x² + y²)(1 - x² - y²)` vanishes identically, while the `k = 1` term equals
  `(i / 2) ((∂_y P₀) - (∂_x Q₀)) = (i / 2) ((-1 - 2xy) - (1 - 2xy)) = -i ≠ 0`
for `f_x * P₀ + f_y * Q₀`, and `+i ≠ 0` for `P₀ * f_x + Q₀ * f_y`. Hence neither Moyal operator
vanishes at any point of the limit cycle `γ₀`.
-/

namespace DisproofMo169315

open OMA.S_mo_169315

noncomputable def P₀ : MvPolynomial (Fin 2) ℝ :=
  -MvPolynomial.X 1 + MvPolynomial.X 0 * (1 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2)

noncomputable def Q₀ : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 + MvPolynomial.X 1 * (1 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2)

noncomputable def c₀ (t : ℝ) : ℝ × ℝ :=
  (Real.cos t, Real.sin t)

def γ₀ : Set (ℝ × ℝ) :=
  Set.range c₀

noncomputable def f₀ (p : ℝ × ℝ) : ℝ :=
  (p.1 ^ 2 + p.2 ^ 2) / 2

lemma evalPoly_P₀ (p : ℝ × ℝ) :
    evalPoly P₀ p = -p.2 + p.1 * (1 - p.1 ^ 2 - p.2 ^ 2) := by
  simp [evalPoly, P₀]

lemma evalPoly_Q₀ (p : ℝ × ℝ) :
    evalPoly Q₀ p = p.1 + p.2 * (1 - p.1 ^ 2 - p.2 ^ 2) := by
  simp [evalPoly, Q₀]

lemma nonneg_eq_of_sq_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b := by
  have hfac : (a - b) * (a + b) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hfac with h1 | h2
  · linarith
  · linarith

lemma γ₀_eq_unitCircle : γ₀ = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} := by
  ext ⟨x, y⟩
  simp only [γ₀, Set.mem_range, c₀, Prod.mk.injEq]
  change (∃ t, Real.cos t = x ∧ Real.sin t = y) ↔ x ^ 2 + y ^ 2 = 1
  constructor
  · rintro ⟨t, rfl, rfl⟩
    exact Real.cos_sq_add_sin_sq t
  · intro hxy
    have hx_le : x ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg (x - 1)]
    have hx_ge : -1 ≤ x := by nlinarith [sq_nonneg y, sq_nonneg (x + 1)]
    have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx_ge hx_le
    have hsin_nonneg : 0 ≤ Real.sin (Real.arccos x) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg x) (Real.arccos_le_pi x)
    have hsin_sq : Real.sin (Real.arccos x) ^ 2 = y ^ 2 := by
      have h1 := Real.cos_sq_add_sin_sq (Real.arccos x)
      rw [hcos] at h1
      linarith
    rcases le_or_gt 0 y with hy | hy
    · refine ⟨Real.arccos x, hcos, ?_⟩
      exact nonneg_eq_of_sq_eq hsin_nonneg hy hsin_sq
    · refine ⟨-Real.arccos x, ?_, ?_⟩
      · rw [Real.cos_neg, hcos]
      · rw [Real.sin_neg]
        have hneg : Real.sin (Real.arccos x) = -y :=
          nonneg_eq_of_sq_eq hsin_nonneg (by linarith) (by linear_combination hsin_sq)
        linarith

lemma isPeriodicOrbit_γ₀ : IsPeriodicOrbit P₀ Q₀ γ₀ := by
  refine ⟨c₀, 2 * Real.pi, by positivity, ?_, ?_, ?_, rfl⟩
  · intro t
    simp [c₀, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro t
    have h1 : HasDerivAt (fun s => Real.cos s) (evalPoly P₀ (c₀ t)) t := by
      have hcs := Real.cos_sq_add_sin_sq t
      have heq : evalPoly P₀ (c₀ t) = -Real.sin t := by
        rw [evalPoly_P₀]
        dsimp [c₀]
        linear_combination Real.cos t * (-hcs)
      rw [heq]
      exact Real.hasDerivAt_cos t
    have h2 : HasDerivAt (fun s => Real.sin s) (evalPoly Q₀ (c₀ t)) t := by
      have hcs := Real.cos_sq_add_sin_sq t
      have heq : evalPoly Q₀ (c₀ t) = Real.cos t := by
        rw [evalPoly_Q₀]
        dsimp [c₀]
        linear_combination Real.sin t * (-hcs)
      rw [heq]
      exact Real.hasDerivAt_sin t
    exact h1.prodMk h2
  · intro t hzero
    have hcs := Real.cos_sq_add_sin_sq t
    have hp : evalPoly P₀ (c₀ t) = 0 := congrArg Prod.fst hzero
    have hq : evalPoly Q₀ (c₀ t) = 0 := congrArg Prod.snd hzero
    rw [evalPoly_P₀] at hp
    rw [evalPoly_Q₀] at hq
    dsimp [c₀] at hp hq
    have hs : Real.sin t = 0 := by linear_combination -hp - Real.cos t * hcs
    have hc : Real.cos t = 0 := by linear_combination hq + Real.sin t * hcs
    rw [hc, hs] at hcs
    norm_num at hcs

lemma periodic_shift_mem_Icc {c : ℝ → ℝ × ℝ} {T : ℝ} (hT : 0 < T) (hper : Function.Periodic c T)
    (s : ℝ) : ∃ u ∈ Set.Icc 0 T, c u = c s := by
  let k : ℤ := ⌊s / T⌋
  refine ⟨s - k * T, ⟨?_, ?_⟩, ?_⟩
  · have hk : (k : ℝ) ≤ s / T := Int.floor_le (s / T)
    have hmul : (k : ℝ) * T ≤ (s / T) * T := mul_le_mul_of_nonneg_right hk hT.le
    rw [div_mul_cancel₀ s hT.ne'] at hmul
    linarith
  · have hk : s / T < (k : ℝ) + 1 := Int.lt_floor_add_one (s / T)
    have hmul : (s / T) * T < ((k : ℝ) + 1) * T := mul_lt_mul_of_pos_right hk hT
    rw [div_mul_cancel₀ s hT.ne'] at hmul
    linarith
  · have hz := hper.zsmul k (s - k * T)
    rw [zsmul_eq_mul, sub_add_cancel] at hz
    exact hz.symm

lemma unique_periodicOrbit {γ' : Set (ℝ × ℝ)} (hγ' : IsPeriodicOrbit P₀ Q₀ γ') : γ' = γ₀ := by
  rcases hγ' with ⟨c, T, hT, hper, hderiv, hne, rfl⟩
  let ρ : ℝ → ℝ := fun t => (c t).1 ^ 2 + (c t).2 ^ 2
  have hρ_pos : ∀ t : ℝ, 0 < ρ t := by
    intro t
    have hnn : 0 ≤ ρ t := by positivity
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · exfalso
      have hx : (c t).1 = 0 := by nlinarith [sq_nonneg (c t).1, sq_nonneg (c t).2]
      have hy : (c t).2 = 0 := by nlinarith [sq_nonneg (c t).1, sq_nonneg (c t).2]
      apply hne t
      simp [polyVecField, evalPoly_P₀, evalPoly_Q₀, hx, hy]
    · exact hpos
  have hc1 : ∀ t : ℝ, HasDerivAt (fun s => (c s).1) (evalPoly P₀ (c t)) t :=
    fun t => (hderiv t).fst
  have hc2 : ∀ t : ℝ, HasDerivAt (fun s => (c s).2) (evalPoly Q₀ (c t)) t :=
    fun t => (hderiv t).snd
  have hρ_deriv : ∀ t : ℝ, HasDerivAt ρ (2 * ρ t * (1 - ρ t)) t := by
    intro t
    have hd : HasDerivAt ρ
        ((2 : ℕ) * (c t).1 ^ (2 - 1) * evalPoly P₀ (c t) +
          (2 : ℕ) * (c t).2 ^ (2 - 1) * evalPoly Q₀ (c t)) t :=
      ((hc1 t).pow 2).add ((hc2 t).pow 2)
    convert hd using 1
    simp only [ρ, evalPoly_P₀, evalPoly_Q₀]
    ring
  have hρ_cont : Continuous ρ :=
    continuous_iff_continuousAt.mpr fun t => (hρ_deriv t).continuousAt
  have hIcc_ne : (Set.Icc 0 T).Nonempty := ⟨0, Set.left_mem_Icc.mpr hT.le⟩
  obtain ⟨tmax, _, hmax_on⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hρ_cont.continuousOn
  obtain ⟨tmin, _, hmin_on⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hρ_cont.continuousOn
  have hmax_all : ∀ s : ℝ, ρ s ≤ ρ tmax := by
    intro s
    obtain ⟨u, hu, hcu⟩ := periodic_shift_mem_Icc hT hper s
    have hρu : ρ u = ρ s := by simp [ρ, hcu]
    rw [← hρu]
    exact hmax_on hu
  have hmin_all : ∀ s : ℝ, ρ tmin ≤ ρ s := by
    intro s
    obtain ⟨u, hu, hcu⟩ := periodic_shift_mem_Icc hT hper s
    have hρu : ρ u = ρ s := by simp [ρ, hcu]
    rw [← hρu]
    exact hmin_on hu
  have hmax_zero : 2 * ρ tmax * (1 - ρ tmax) = 0 := by
    have hloc : IsLocalMax ρ tmax := Filter.Eventually.of_forall hmax_all
    exact hloc.hasDerivAt_eq_zero (hρ_deriv tmax)
  have hmin_zero : 2 * ρ tmin * (1 - ρ tmin) = 0 := by
    have hloc : IsLocalMin ρ tmin := Filter.Eventually.of_forall hmin_all
    exact hloc.hasDerivAt_eq_zero (hρ_deriv tmin)
  have hmax_eq : ρ tmax = 1 := by
    have hp := hρ_pos tmax
    nlinarith
  have hmin_eq : ρ tmin = 1 := by
    have hp := hρ_pos tmin
    nlinarith
  have hρ_one : ∀ t : ℝ, ρ t = 1 := by
    intro t
    linarith [hmin_all t, hmax_all t]
  have hc1' : ∀ t : ℝ, HasDerivAt (fun s => (c s).1) (-(c t).2) t := by
    intro t
    have heq : evalPoly P₀ (c t) = -(c t).2 := by
      rw [evalPoly_P₀]
      have h1 : (c t).1 ^ 2 + (c t).2 ^ 2 = 1 := hρ_one t
      linear_combination (c t).1 * (-h1)
    rw [← heq]
    exact hc1 t
  have hc2' : ∀ t : ℝ, HasDerivAt (fun s => (c s).2) (c t).1 t := by
    intro t
    have heq : evalPoly Q₀ (c t) = (c t).1 := by
      rw [evalPoly_Q₀]
      have h1 : (c t).1 ^ 2 + (c t).2 ^ 2 = 1 := hρ_one t
      linear_combination (c t).2 * (-h1)
    rw [← heq]
    exact hc2 t
  let A : ℝ → ℝ := fun t => (c t).1 * Real.cos t + (c t).2 * Real.sin t
  let B : ℝ → ℝ := fun t => -(c t).1 * Real.sin t + (c t).2 * Real.cos t
  have hA_deriv : ∀ t : ℝ, HasDerivAt A 0 t := by
    intro t
    have hd : HasDerivAt A
        ((-(c t).2) * Real.cos t + (c t).1 * (-Real.sin t) +
          ((c t).1 * Real.sin t + (c t).2 * Real.cos t)) t :=
      ((hc1' t).mul (Real.hasDerivAt_cos t)).add ((hc2' t).mul (Real.hasDerivAt_sin t))
    have hz : (-(c t).2) * Real.cos t + (c t).1 * (-Real.sin t) +
        ((c t).1 * Real.sin t + (c t).2 * Real.cos t) = 0 := by ring
    rwa [hz] at hd
  have hB_deriv : ∀ t : ℝ, HasDerivAt B 0 t := by
    intro t
    have hd : HasDerivAt B
        ((- -(c t).2) * Real.sin t + (-(c t).1) * Real.cos t +
          ((c t).1 * Real.cos t + (c t).2 * (-Real.sin t))) t :=
      (((hc1' t).neg).mul (Real.hasDerivAt_sin t)).add ((hc2' t).mul (Real.hasDerivAt_cos t))
    have hz : (- -(c t).2) * Real.sin t + (-(c t).1) * Real.cos t +
        ((c t).1 * Real.cos t + (c t).2 * (-Real.sin t)) = 0 := by ring
    rwa [hz] at hd
  have hA_const : ∀ t : ℝ, A t = A 0 := by
    intro t
    exact is_const_of_deriv_eq_zero (fun s => (hA_deriv s).differentiableAt)
      (fun s => (hA_deriv s).deriv) t 0
  have hB_const : ∀ t : ℝ, B t = B 0 := by
    intro t
    exact is_const_of_deriv_eq_zero (fun s => (hB_deriv s).differentiableAt)
      (fun s => (hB_deriv s).deriv) t 0
  have hA0B0 : A 0 ^ 2 + B 0 ^ 2 = 1 := by
    have h0 : ρ 0 = 1 := hρ_one 0
    simp only [A, B, Real.cos_zero, Real.sin_zero]
    linarith
  rw [γ₀_eq_unitCircle]
  ext ⟨x, y⟩
  simp only [Set.mem_range]
  change (∃ t, c t = (x, y)) ↔ x ^ 2 + y ^ 2 = 1
  constructor
  · rintro ⟨t, hct⟩
    have h1 : (c t).1 ^ 2 + (c t).2 ^ 2 = 1 := hρ_one t
    rw [hct] at h1
    exact h1
  · intro hxy
    have hrot : (A 0 * x + B 0 * y, -B 0 * x + A 0 * y) ∈ γ₀ := by
      rw [γ₀_eq_unitCircle]
      show (A 0 * x + B 0 * y) ^ 2 + (-B 0 * x + A 0 * y) ^ 2 = 1
      calc (A 0 * x + B 0 * y) ^ 2 + (-B 0 * x + A 0 * y) ^ 2
          = (A 0 ^ 2 + B 0 ^ 2) * (x ^ 2 + y ^ 2) := by ring
        _ = 1 * 1 := by rw [hA0B0, hxy]
        _ = 1 := by ring
    rcases hrot with ⟨t, ht⟩
    have hcos_t : Real.cos t = A 0 * x + B 0 * y := congrArg Prod.fst ht
    have hsin_t : Real.sin t = -B 0 * x + A 0 * y := congrArg Prod.snd ht
    refine ⟨t, Prod.ext ?_ ?_⟩
    · have hAt := hA_const t
      have hBt := hB_const t
      have hcs := Real.cos_sq_add_sin_sq t
      have hcx : (c t).1 = A 0 * Real.cos t - B 0 * Real.sin t := by
        dsimp [A, B] at hAt hBt
        linear_combination -(c t).1 * hcs + Real.cos t * hAt - Real.sin t * hBt
      rw [hcx, hcos_t, hsin_t]
      linear_combination x * hA0B0
    · have hAt := hA_const t
      have hBt := hB_const t
      have hcs := Real.cos_sq_add_sin_sq t
      have hcy : (c t).2 = A 0 * Real.sin t + B 0 * Real.cos t := by
        dsimp [A, B] at hAt hBt
        linear_combination -(c t).2 * hcs + Real.sin t * hAt + Real.cos t * hBt
      rw [hcy, hcos_t, hsin_t]
      linear_combination y * hA0B0

lemma isLimitCycle_γ₀ : IsLimitCycle P₀ Q₀ γ₀ :=
  ⟨isPeriodicOrbit_γ₀, Set.univ, isOpen_univ, Set.subset_univ _,
    fun _ hγ' _ => unique_periodicOrbit hγ'⟩

lemma contDiff_f₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ := by
  unfold f₀
  exact ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).div_const 2

lemma hasDerivAt_ofReal_comp {g : ℝ → ℝ} {d x : ℝ} (hg : HasDerivAt g d x) :
    HasDerivAt (fun t : ℝ => (g t : ℂ)) (d : ℂ) x :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hg

noncomputable def coordX : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ)
noncomputable def coordY : ℝ × ℝ → ℂ := fun p => (p.2 : ℂ)

lemma partialX_zero : partialX 0 = 0 := by
  ext p
  simp [partialX]

lemma partialY_zero : partialY 0 = 0 := by
  ext p
  simp [partialY]

lemma iterate_partialX_zero (n : ℕ) : partialX^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, partialX_zero]

lemma iterate_partialY_zero (n : ℕ) : partialY^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, partialY_zero]

lemma partialX_const (z : ℂ) : partialX (fun _ => z) = 0 := by
  ext p
  simp [partialX]

lemma partialY_const (z : ℂ) : partialY (fun _ => z) = 0 := by
  ext p
  simp [partialY]

lemma partialX_coordX : partialX coordX = fun _ => 1 := by
  ext p
  unfold partialX coordX
  simpa using (hasDerivAt_ofReal_comp (hasDerivAt_id' p.1)).deriv

lemma partialY_coordX : partialY coordX = 0 := by
  ext p
  simp [partialY, coordX]

lemma partialX_coordY : partialX coordY = 0 := by
  ext p
  simp [partialX, coordY]

lemma partialY_coordY : partialY coordY = fun _ => 1 := by
  ext p
  unfold partialY coordY
  simpa using (hasDerivAt_ofReal_comp (hasDerivAt_id' p.2)).deriv

lemma partialX_f₀ : partialX (ofRealFn f₀) = coordX := by
  ext p
  unfold partialX ofRealFn f₀ coordX
  have h1 : HasDerivAt (fun x : ℝ => (x ^ 2 + p.2 ^ 2) / 2)
      (((2 : ℕ) * p.1 ^ (2 - 1) * 1 + 0) / 2) p.1 :=
    (((hasDerivAt_id' p.1).pow 2).add (hasDerivAt_const p.1 (p.2 ^ 2))).div_const 2
  have hval : (((2 : ℕ) * p.1 ^ (2 - 1) * 1 + 0) / 2 : ℝ) = p.1 := by ring
  rw [hval] at h1
  exact (hasDerivAt_ofReal_comp h1).deriv

lemma partialY_f₀ : partialY (ofRealFn f₀) = coordY := by
  ext p
  unfold partialY ofRealFn f₀ coordY
  have h1 : HasDerivAt (fun y : ℝ => (p.1 ^ 2 + y ^ 2) / 2)
      ((0 + (2 : ℕ) * p.2 ^ (2 - 1) * 1) / 2) p.2 :=
    ((hasDerivAt_const p.2 (p.1 ^ 2)).add ((hasDerivAt_id' p.2).pow 2)).div_const 2
  have hval : ((0 + (2 : ℕ) * p.2 ^ (2 - 1) * 1) / 2 : ℝ) = p.2 := by ring
  rw [hval] at h1
  exact (hasDerivAt_ofReal_comp h1).deriv

lemma mixedPartial_coordX_of_two_le {a b : ℕ} (hab : 2 ≤ a + b) :
    mixedPartial a b coordX = 0 := by
  unfold mixedPartial
  rcases b with _ | b
  · obtain ⟨m, rfl⟩ : ∃ m, a = m + 2 := ⟨a - 2, by omega⟩
    rw [Function.iterate_zero_apply, Function.iterate_add_apply]
    change partialX^[m] (partialX (partialX coordX)) = 0
    rw [partialX_coordX, partialX_const, iterate_partialX_zero]
  · rw [Function.iterate_add_apply]
    change partialX^[a] (partialY^[b] (partialY coordX)) = 0
    rw [partialY_coordX, iterate_partialY_zero, iterate_partialX_zero]

lemma mixedPartial_coordY_of_two_le {a b : ℕ} (hab : 2 ≤ a + b) :
    mixedPartial a b coordY = 0 := by
  unfold mixedPartial
  rcases b with _ | _ | b
  · obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
    rw [Function.iterate_zero_apply, Function.iterate_add_apply]
    change partialX^[m] (partialX coordY) = 0
    rw [partialX_coordY, iterate_partialX_zero]
  · obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
    rw [Function.iterate_one, partialY_coordY, Function.iterate_add_apply]
    change partialX^[m] (partialX (fun _ => (1 : ℂ))) = 0
    rw [partialX_const, iterate_partialX_zero]
  · rw [Function.iterate_add_apply]
    change partialX^[a] (partialY^[b] (partialY (partialY coordY))) = 0
    rw [partialY_coordY, partialY_const, iterate_partialY_zero, iterate_partialX_zero]

lemma moyalStar_coordX_left (G : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    moyalStar coordX G p = (p.1 : ℂ) * G p + (Complex.I / 2) * partialY G p := by
  unfold moyalStar
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, moyalBidiff, mixedPartial, partialX_coordX, partialY_coordX,
      coordX]
  · intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    have hbidiff : moyalBidiff k coordX G p = 0 := by
      unfold moyalBidiff
      apply Finset.sum_eq_zero
      intro j hj
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hz : mixedPartial (k - j) j coordX = 0 :=
        mixedPartial_coordX_of_two_le (by omega)
      simp [hz]
    simp [hbidiff]

lemma moyalStar_coordY_left (G : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    moyalStar coordY G p = (p.2 : ℂ) * G p - (Complex.I / 2) * partialX G p := by
  unfold moyalStar
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, moyalBidiff, mixedPartial, partialX_coordY, partialY_coordY,
      coordY]
    ring
  · intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    have hbidiff : moyalBidiff k coordY G p = 0 := by
      unfold moyalBidiff
      apply Finset.sum_eq_zero
      intro j hj
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hz : mixedPartial (k - j) j coordY = 0 :=
        mixedPartial_coordY_of_two_le (by omega)
      simp [hz]
    simp [hbidiff]

lemma moyalStar_coordX_right (G : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    moyalStar G coordX p = G p * (p.1 : ℂ) - (Complex.I / 2) * partialY G p := by
  unfold moyalStar
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, moyalBidiff, mixedPartial, partialX_coordX, partialY_coordX,
      coordX]
    ring
  · intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    have hbidiff : moyalBidiff k G coordX p = 0 := by
      unfold moyalBidiff
      apply Finset.sum_eq_zero
      intro j hj
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hz : mixedPartial j (k - j) coordX = 0 :=
        mixedPartial_coordX_of_two_le (by omega)
      simp [hz]
    simp [hbidiff]

lemma moyalStar_coordY_right (G : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    moyalStar G coordY p = G p * (p.2 : ℂ) + (Complex.I / 2) * partialX G p := by
  unfold moyalStar
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, moyalBidiff, mixedPartial, partialX_coordY, partialY_coordY,
      coordY]
  · intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    have hbidiff : moyalBidiff k G coordY p = 0 := by
      unfold moyalBidiff
      apply Finset.sum_eq_zero
      intro j hj
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hz : mixedPartial j (k - j) coordY = 0 :=
        mixedPartial_coordY_of_two_le (by omega)
      simp [hz]
    simp [hbidiff]

lemma partialY_P₀ (p : ℝ × ℝ) :
    partialY (ofRealFn (evalPoly P₀)) p = (-1 - 2 * (p.1 : ℂ) * (p.2 : ℂ)) := by
  unfold partialY ofRealFn
  have heq : (fun y : ℝ => (evalPoly P₀ (p.1, y) : ℂ)) =
      fun y : ℝ => (((-y + p.1 * (1 - p.1 ^ 2 - y ^ 2)) : ℝ) : ℂ) := by
    ext y
    simp [evalPoly_P₀]
  rw [heq]
  have hy1 : HasDerivAt (fun y : ℝ => -y) (-1) p.2 := (hasDerivAt_id' p.2).neg
  have hy2 : HasDerivAt (fun y : ℝ => 1 - p.1 ^ 2 - y ^ 2)
      (0 - (2 : ℕ) * p.2 ^ (2 - 1) * 1) p.2 :=
    (hasDerivAt_const p.2 (1 - p.1 ^ 2)).sub ((hasDerivAt_id' p.2).pow 2)
  have htot : HasDerivAt (fun y : ℝ => -y + p.1 * (1 - p.1 ^ 2 - y ^ 2))
      ((-1 : ℝ) + p.1 * (0 - (2 : ℕ) * p.2 ^ (2 - 1) * 1)) p.2 :=
    hy1.add (hy2.const_mul p.1)
  have hval : (-1 : ℝ) + p.1 * (0 - (2 : ℕ) * p.2 ^ (2 - 1) * 1) = -1 - 2 * p.1 * p.2 := by ring
  rw [hval] at htot
  rw [(hasDerivAt_ofReal_comp htot).deriv]
  push_cast
  ring

lemma partialX_Q₀ (p : ℝ × ℝ) :
    partialX (ofRealFn (evalPoly Q₀)) p = (1 - 2 * (p.1 : ℂ) * (p.2 : ℂ)) := by
  unfold partialX ofRealFn
  have heq : (fun x : ℝ => (evalPoly Q₀ (x, p.2) : ℂ)) =
      fun x : ℝ => (((x + p.2 * (1 - x ^ 2 - p.2 ^ 2)) : ℝ) : ℂ) := by
    ext x
    simp [evalPoly_Q₀]
  rw [heq]
  have hx1 : HasDerivAt (fun x : ℝ => x) 1 p.1 := hasDerivAt_id' p.1
  have hx2 : HasDerivAt (fun x : ℝ => 1 - x ^ 2 - p.2 ^ 2)
      ((0 - (2 : ℕ) * p.1 ^ (2 - 1) * 1) - 0) p.1 :=
    ((hasDerivAt_const p.1 (1 : ℝ)).sub ((hasDerivAt_id' p.1).pow 2)).sub
      (hasDerivAt_const p.1 (p.2 ^ 2))
  have htot : HasDerivAt (fun x : ℝ => x + p.2 * (1 - x ^ 2 - p.2 ^ 2))
      ((1 : ℝ) + p.2 * ((0 - (2 : ℕ) * p.1 ^ (2 - 1) * 1) - 0)) p.1 :=
    hx1.add (hx2.const_mul p.2)
  have hval : (1 : ℝ) + p.2 * ((0 - (2 : ℕ) * p.1 ^ (2 - 1) * 1) - 0) = 1 - 2 * p.1 * p.2 := by
    ring
  rw [hval] at htot
  rw [(hasDerivAt_ofReal_comp htot).deriv]
  push_cast
  ring

lemma moyalActionRight_on_γ₀ {p : ℝ × ℝ} (hp : p ∈ γ₀) :
    moyalActionRight P₀ Q₀ f₀ p = -Complex.I := by
  rw [γ₀_eq_unitCircle] at hp
  have hp_c : (p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 = 1 := by exact_mod_cast hp
  unfold moyalActionRight
  rw [partialX_f₀, partialY_f₀, moyalStar_coordX_left, moyalStar_coordY_left,
    partialY_P₀, partialX_Q₀]
  simp only [ofRealFn, evalPoly_P₀, evalPoly_Q₀]
  push_cast
  linear_combination ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * (-hp_c)

lemma moyalActionLeft_on_γ₀ {p : ℝ × ℝ} (hp : p ∈ γ₀) :
    moyalActionLeft P₀ Q₀ f₀ p = Complex.I := by
  rw [γ₀_eq_unitCircle] at hp
  have hp_c : (p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 = 1 := by exact_mod_cast hp
  unfold moyalActionLeft
  rw [partialX_f₀, partialY_f₀, moyalStar_coordX_right, moyalStar_coordY_right,
    partialY_P₀, partialX_Q₀]
  simp only [ofRealFn, evalPoly_P₀, evalPoly_Q₀]
  push_cast
  linear_combination ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * (-hp_c)

end DisproofMo169315

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_169315.main) := by
  intro hmain
  rcases hmain with hright | hleft
  · obtain ⟨p, hp, hzero⟩ :=
      hright DisproofMo169315.P₀ DisproofMo169315.Q₀ DisproofMo169315.γ₀ DisproofMo169315.f₀
        DisproofMo169315.isLimitCycle_γ₀ DisproofMo169315.contDiff_f₀
    rw [DisproofMo169315.moyalActionRight_on_γ₀ hp] at hzero
    exact neg_ne_zero.mpr Complex.I_ne_zero hzero
  · obtain ⟨p, hp, hzero⟩ :=
      hleft DisproofMo169315.P₀ DisproofMo169315.Q₀ DisproofMo169315.γ₀ DisproofMo169315.f₀
        DisproofMo169315.isLimitCycle_γ₀ DisproofMo169315.contDiff_f₀
    rw [DisproofMo169315.moyalActionLeft_on_γ₀ hp] at hzero
    exact Complex.I_ne_zero hzero
