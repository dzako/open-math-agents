import OMAStatements.S_mo_351318
import Mathlib


theorem Y351318_exp {n : ℕ} (a b x v : Fin n → ℝ) (t : ℝ) :
    OMA.S_mo_351318.objective a b (x + t • v) = OMA.S_mo_351318.objective a b x +
      t * OMA.S_mo_351318.linearChange a b x v + t ^ 2 * ∑ i, a i * v i ^ 2 := by
  unfold OMA.S_mo_351318.objective OMA.S_mo_351318.linearChange
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem Y351318_uniq {m n : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) (f : Fin m → ℝ)
    (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (x y : Fin n → ℝ)
    (hx : OMA.S_mo_351318.Candidate E f a b x) (hy : OMA.S_mo_351318.Candidate E f a b y)
    (hz : ∀ i, x i = 0 ↔ y i = 0) : x = y := by
  have hv : E.mulVec (y - x) = 0 := by
    rw [Matrix.mulVec_sub, hx.1.1, hy.1.1, sub_self]
  have h1 := hx.2 (y - x) hv (fun i hi => by simp [hi, (hz i).1 hi])
  have h2 := hy.2 (y - x) hv (fun i hi => by simp [hi, (hz i).2 hi])
  have h3 : ∑ i, a i * (y - x) i ^ 2 = 0 := by
    unfold OMA.S_mo_351318.linearChange at h1 h2
    have : ∑ i, a i * (y - x) i ^ 2 = (∑ i, 2 * (a i * y i - b i) * (y - x) i -
        ∑ i, 2 * (a i * x i - b i) * (y - x) i) / 2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.sub_apply]
      ring
    rw [this, h1, h2]; simp
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (ha i).le (sq_nonneg _))] at h3
  funext i
  have := h3 i (Finset.mem_univ i)
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (ha i).ne'
  · have : (y - x) i = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h
    simp only [Pi.sub_apply] at this
    linarith

theorem Y351318_fin {m n : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) (f : Fin m → ℝ)
    (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    {x | OMA.S_mo_351318.Candidate E f a b x}.Finite := by
  classical
  apply Set.Finite.of_finite_image (f := fun x : Fin n → ℝ => Finset.univ.filter (fun i => x i = 0))
  · exact Set.toFinite _
  · intro x hx y hy hxy
    apply Y351318_uniq E f a b ha x y hx hy
    intro i
    have := congrArg (fun s : Finset (Fin n) => i ∈ s) hxy
    simpa using this

theorem Y351318_cand {m n : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) (f : Fin m → ℝ)
    (a b : Fin n → ℝ) (x : Fin n → ℝ) (hx : OMA.S_mo_351318.Feasible E f x)
    (hmin : ∀ y, OMA.S_mo_351318.Feasible E f y →
      OMA.S_mo_351318.objective a b x ≤ OMA.S_mo_351318.objective a b y) :
    OMA.S_mo_351318.Candidate E f a b x := by
  refine ⟨hx, ?_⟩
  intro v hv hsupp
  have hev : ∀ᶠ t in nhds (0 : ℝ), ∀ i, 0 ≤ x i + t * v i := by
    rw [Filter.eventually_all]
    intro i
    by_cases h0 : x i = 0
    · exact Filter.Eventually.of_forall (fun t => by rw [h0, hsupp i h0]; simp)
    · have hpos : 0 < x i + 0 * v i := by
        have := lt_of_le_of_ne (hx.2 i) (Ne.symm h0); simpa using this
      have hc : Continuous (fun t : ℝ => x i + t * v i) := by fun_prop
      exact ((hc.tendsto 0).eventually_const_lt hpos).mono (fun t ht => ht.le)
  have hloc : IsLocalMin (fun t : ℝ => OMA.S_mo_351318.objective a b (x + t • v)) 0 := by
    apply hev.mono
    intro t ht
    simp only [zero_smul, add_zero]
    apply hmin
    refine ⟨?_, ?_⟩
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hv, smul_zero, add_zero, hx.1]
    · intro i
      simpa using ht i
  have hd : HasDerivAt (fun t : ℝ => OMA.S_mo_351318.objective a b (x + t • v))
      (OMA.S_mo_351318.linearChange a b x v) 0 := by
    have hfun : (fun t : ℝ => OMA.S_mo_351318.objective a b (x + t • v)) =
        fun t => OMA.S_mo_351318.objective a b x + t * OMA.S_mo_351318.linearChange a b x v +
          t ^ 2 * ∑ i, a i * v i ^ 2 := by
      funext t; exact Y351318_exp a b x v t
    rw [hfun]
    have := (((hasDerivAt_id (0 : ℝ)).mul_const (OMA.S_mo_351318.linearChange a b x v)).const_add
      (OMA.S_mo_351318.objective a b x)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (∑ i, a i * v i ^ 2))
    exact this.congr_deriv (by simp)
  exact hloc.hasDerivAt_eq_zero hd

theorem Y351318_bound (A B M y : ℝ) (hA : 0 < A) (hM : 0 ≤ M)
    (h : A * y ^ 2 - 2 * B * y ≤ M) : |y| ≤ 1 + (2 * |B| + M) / A := by
  set c := (2 * |B| + M) / A with hc
  have hAc : A * c = 2 * |B| + M := by rw [hc]; field_simp
  have hc0 : 0 ≤ c := by positivity
  by_contra hlt
  push Not at hlt
  have hy2 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
  have hBy : 2 * B * y ≤ 2 * |B| * |y| := by
    have := le_abs_self (B * y); rw [abs_mul] at this; linarith
  have hy1 : 1 < |y| := by linarith
  have h4 : A * |y| * (1 + c) < A * |y| * |y| := by
    apply mul_lt_mul_of_pos_left hlt; positivity
  nlinarith [mul_nonneg hM (sub_nonneg.2 hy1.le), mul_pos hA (lt_trans zero_lt_one hy1)]

theorem Y351318_exists {m n : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) (f : Fin m → ℝ)
    (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (x0 : Fin n → ℝ)
    (hx0 : OMA.S_mo_351318.Feasible E f x0) :
    ∃ x, OMA.S_mo_351318.Feasible E f x ∧ ∀ y, OMA.S_mo_351318.Feasible E f y →
      OMA.S_mo_351318.objective a b x ≤ OMA.S_mo_351318.objective a b y := by
  set C := OMA.S_mo_351318.objective a b x0
  set K : Set (Fin n → ℝ) := {y | OMA.S_mo_351318.Feasible E f y ∧
    OMA.S_mo_351318.objective a b y ≤ C}
  have hcont : Continuous (fun y : Fin n → ℝ => OMA.S_mo_351318.objective a b y) := by
    unfold OMA.S_mo_351318.objective; fun_prop
  have hclosed : IsClosed K := by
    apply IsClosed.inter
    · apply IsClosed.inter
      · apply isClosed_eq _ continuous_const
        exact (Matrix.mulVecLin E).continuous_of_finiteDimensional
      · show IsClosed {y : Fin n → ℝ | ∀ i, 0 ≤ y i}
        rw [Set.setOf_forall]
        exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
    · exact isClosed_le hcont continuous_const
  set D := ∑ i, b i ^ 2 / a i
  set M := |C + D|
  set R := ∑ i, (1 + (2 * |b i| + M) / a i)
  have hbdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨R, ?_⟩
    intro y hy
    have hR0 : ∀ i, 0 ≤ 1 + (2 * |b i| + M) / a i := fun i => by
      have := ha i; positivity
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _ => hR0 i))]
    intro i
    rw [Real.norm_eq_abs]
    have hu : ∀ j, 0 ≤ a j * y j ^ 2 - 2 * b j * y j + b j ^ 2 / a j := by
      intro j
      have := ha j
      have : a j * y j ^ 2 - 2 * b j * y j + b j ^ 2 / a j = a j * (y j - b j / a j) ^ 2 := by
        field_simp; ring
      rw [this]; positivity
    have hsum : ∑ j, (a j * y j ^ 2 - 2 * b j * y j + b j ^ 2 / a j) ≤ C + D := by
      rw [Finset.sum_add_distrib]
      have := hy.2
      unfold OMA.S_mo_351318.objective at this
      linarith
    have hi := Finset.single_le_sum (fun j _ => hu j) (Finset.mem_univ i) |>.trans hsum
    have hbi : 0 ≤ b i ^ 2 / a i := by have := ha i; positivity
    have h5 : a i * y i ^ 2 - 2 * b i * y i ≤ M := by
      have := le_abs_self (C + D); linarith
    have := Y351318_bound (a i) (b i) M (y i) (ha i) (abs_nonneg _) h5
    exact this.trans (Finset.single_le_sum (fun j _ => hR0 j) (Finset.mem_univ i))
  have hK : IsCompact K := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  obtain ⟨x, hxK, hxmin⟩ := hK.exists_isMinOn ⟨x0, hx0, le_refl _⟩ hcont.continuousOn
  refine ⟨x, hxK.1, ?_⟩
  intro y hy
  by_cases hyC : OMA.S_mo_351318.objective a b y ≤ C
  · exact hxmin ⟨hy, hyC⟩
  · push Not at hyC
    exact le_trans hxK.2 hyC.le

theorem OMA.solution : type_of% @OMA.S_mo_351318.main := by
  intro m n E f a b ha ⟨x0, hx0⟩
  obtain ⟨xs, hxs, hmin⟩ := Y351318_exists E f a b ha x0 hx0
  have hcand := Y351318_cand E f a b xs hxs hmin
  refine ⟨⟨xs, hcand⟩, Y351318_fin E f a b ha, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨hf, hm⟩
    exact ⟨Y351318_cand E f a b x hf hm, fun y hy => hm y hy.1⟩
  · rintro ⟨hc, hm⟩
    exact ⟨hc.1, fun y hy => (hm xs hcand).trans (hmin y hy)⟩
