import OMAStatements.S_mo_413704

open scoped ComplexConjugate

noncomputable section

private def psi (N : ℕ) [NeZero N] (a : ZMod N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (N : ℂ))

private lemma psi_zero (N : ℕ) [NeZero N] : psi N 0 = 1 := by
  simp [psi]

private lemma psi_add (N : ℕ) [NeZero N] (a b : ZMod N) :
    psi N (a + b) = psi N a * psi N b := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set q : ℕ := (a.val + b.val) / N
  have hdiv : (a + b).val + N * q = a.val + b.val := by
    rw [ZMod.val_add]
    exact Nat.mod_add_div (a.val + b.val) N
  have hdivC : ((a + b).val : ℂ) = (a.val : ℂ) + (b.val : ℂ) - (N : ℂ) * (q : ℂ) := by
    have := congrArg (fun n : ℕ => (n : ℂ)) hdiv
    push_cast at this
    linear_combination this
  unfold psi
  rw [← Complex.exp_add]
  have hexp :
      2 * Real.pi * Complex.I * ((a + b).val : ℂ) / (N : ℂ) =
        (2 * Real.pi * Complex.I * (a.val : ℂ) / (N : ℂ) +
          2 * Real.pi * Complex.I * (b.val : ℂ) / (N : ℂ)) +
          ((-q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hdivC]
    push_cast
    field_simp [hN]
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma norm_psi (N : ℕ) [NeZero N] (a : ZMod N) : ‖psi N a‖ = 1 := by
  unfold psi
  have h : (2 * Real.pi * Complex.I * (a.val : ℂ) / (N : ℂ)) =
      (((2 * Real.pi * (a.val : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma conj_psi (N : ℕ) [NeZero N] (a : ZMod N) : conj (psi N a) = psi N (-a) := by
  have h1 : psi N (-a) * psi N a = 1 := by
    rw [← psi_add, neg_add_cancel, psi_zero]
  have h2 : conj (psi N a) * psi N a = 1 := by
    rw [Complex.conj_mul']
    have hn : ‖psi N a‖ = 1 := norm_psi N a
    simp [hn]
  have hne : psi N a ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  exact mul_right_cancel₀ hne (h2.trans h1.symm)

private lemma psi_ne_one (N : ℕ) [NeZero N] {m : ZMod N} (hm : m ≠ 0) : psi N m ≠ 1 := by
  intro heq
  unfold psi at heq
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hm_pos : 0 < m.val :=
    Nat.pos_of_ne_zero (fun h => hm (ZMod.val_injective N (by simpa using h)))
  have hm_lt : m.val < N := ZMod.val_lt m
  have harg : (2 * Real.pi * Complex.I * (m.val : ℂ) / (N : ℂ)) =
      (((2 * Real.pi * (m.val : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_eq_one_iff] at heq
  obtain ⟨k, hk⟩ := heq
  have hk' : (2 * Real.pi * (m.val : ℝ) / (N : ℝ)) = (k : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simpa [Complex.ofReal_im, Complex.I_im, Complex.mul_im] using this
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hlt1 : (0 : ℝ) < (m.val : ℝ) / (N : ℝ) := by positivity
  have hlt2 : (m.val : ℝ) / (N : ℝ) < 1 := (div_lt_one hNpos).mpr (Nat.cast_lt.mpr hm_lt)
  have hdiv : (m.val : ℝ) / (N : ℝ) = k := by
    have : 2 * Real.pi * ((m.val : ℝ) / (N : ℝ)) = 2 * Real.pi * (k : ℝ) := by
      linear_combination hk'
    exact mul_left_cancel₀ hpi.ne' this
  rw [hdiv] at hlt1 hlt2
  have hk1 : (0 : ℤ) < k := Int.cast_pos.mp hlt1
  have hk2 : k < (1 : ℤ) := Int.cast_lt.mp (by simpa using hlt2)
  omega

private lemma sum_psi_mul (N : ℕ) [NeZero N] (m : ZMod N) :
    (∑ x : ZMod N, psi N (m * x)) = if m = 0 then (N : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [psi_zero, ZMod.card]
  · simp only [hm, ↓reduceIte]
    have hshift : (∑ x : ZMod N, psi N (m * x)) = ∑ x : ZMod N, psi N (m * (x + 1)) :=
      (Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun x => rfl)).symm
    have hmul : (∑ x : ZMod N, psi N (m * (x + 1))) =
        psi N m * ∑ x : ZMod N, psi N (m * x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_add, mul_one, add_comm, psi_add]
    have hEq : (psi N m - 1) * ∑ x : ZMod N, psi N (m * x) = 0 := by
      have := hshift.trans hmul
      linear_combination -this
    have hne : psi N m - 1 ≠ 0 := sub_ne_zero.mpr (psi_ne_one N hm)
    exact (mul_eq_zero.mp hEq).resolve_left hne

private def fourierVec (N : ℕ) [NeZero N] (k : ZMod N) : ZMod N → ℂ :=
  fun x => psi N (k * x)

private lemma innerPer_fourierVec (N : ℕ) [NeZero N] (k l : ZMod N) :
    OMA.S_mo_413704.innerPer N (fourierVec N k) (fourierVec N l) = if k = l then 1 else 0 := by
  unfold OMA.S_mo_413704.innerPer fourierVec
  have hsum : (∑ x : ZMod N, psi N (k * x) * conj (psi N (l * x))) =
      ∑ x : ZMod N, psi N ((k - l) * x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [conj_psi, ← psi_add]
    congr 1
    ring
  rw [hsum, sum_psi_mul]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  by_cases hkl : k = l
  · subst hkl
    simp [hN]
  · have hsub : k - l ≠ 0 := sub_ne_zero.mpr hkl
    simp [hkl, hsub]

private lemma linearIndependent_fourierVec (N : ℕ) [NeZero N] :
    LinearIndependent ℂ (fourierVec N) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg l
  have h0 : OMA.S_mo_413704.innerPer N (∑ k : ZMod N, g k • fourierVec N k) (fourierVec N l) = 0 := by
    rw [hg]
    simp [OMA.S_mo_413704.innerPer]
  have hlin :
      OMA.S_mo_413704.innerPer N (∑ k : ZMod N, g k • fourierVec N k) (fourierVec N l) =
        ∑ k : ZMod N, g k * OMA.S_mo_413704.innerPer N (fourierVec N k) (fourierVec N l) := by
    unfold OMA.S_mo_413704.innerPer
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [hlin] at h0
  simp only [innerPer_fourierVec, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at h0
  exact h0

theorem OMA.solution : type_of% @OMA.S_mo_413704.main := by
  intro N _
  have hli : LinearIndependent ℂ (fourierVec N) := linearIndependent_fourierVec N
  have hcard : Fintype.card (ZMod N) = Module.finrank ℂ (ZMod N → ℂ) := by
    rw [Module.finrank_pi_fintype]
    simp
  let b : Module.Basis (ZMod N) ℂ (ZMod N → ℂ) :=
    basisOfLinearIndependentOfCardEqFinrank hli hcard
  refine ⟨b, ?_, ?_, ?_⟩
  · intro k
    refine ⟨Complex.I * (N : ℂ) * (psi N k - 1), ?_⟩
    ext x
    simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank, OMA.S_mo_413704.diffOp,
      fourierVec, Pi.smul_apply, smul_eq_mul]
    have hx : psi N (k * (x + 1)) = psi N (k * x) * psi N k := by
      rw [mul_add, mul_one, psi_add]
    rw [hx]
    ring
  · intro k l
    simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank]
    exact innerPer_fourierVec N k l
  · intro k l
    simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hdiff :
        OMA.S_mo_413704.innerLit N (fourierVec N k) (fourierVec N l) -
            (if k = l then (1 : ℂ) else 0) =
          1 / (N : ℂ) := by
      rw [← innerPer_fourierVec N k l]
      unfold OMA.S_mo_413704.innerLit OMA.S_mo_413704.innerPer
      have h0k : fourierVec N k 0 = 1 := by simp [fourierVec, psi_zero]
      have h0l : fourierVec N l 0 = 1 := by simp [fourierVec, psi_zero]
      rw [h0k, h0l]
      simp [mul_add]
    rw [hdiff]
    simp
