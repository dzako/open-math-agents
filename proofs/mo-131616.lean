import OMAStatements.S_mo_131616

open OMA.S_mo_131616

private lemma f_lower {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (t : ℝ) :
    -(c ^ 2 / a) ≤ a * Real.exp (2 * t) - c * t := by
  by_cases ht0 : t ≤ 0
  · have h1 : 0 ≤ a * Real.exp (2 * t) := by positivity
    have h2 : 0 ≤ -(c * t) := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hc.le ht0)
    have h3 : 0 ≤ c ^ 2 / a := by positivity
    linarith
  · push_neg at ht0
    by_cases ht1 : t ≤ c / a
    · have h1 : 0 ≤ a * Real.exp (2 * t) := by positivity
      have h2 : c * t ≤ c ^ 2 / a := by
        calc c * t ≤ c * (c / a) := mul_le_mul_of_nonneg_left ht1 hc.le
          _ = c ^ 2 / a := by ring
      linarith
    · push_neg at ht1
      have hexp : t ^ 2 ≤ Real.exp (2 * t) := by
        have h1 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
        have h2 : t ≤ Real.exp t := by linarith
        have h3 : t ^ 2 ≤ (Real.exp t) ^ 2 := sq_le_sq' (by linarith) h2
        rw [show (2 : ℝ) * t = t + t by ring, Real.exp_add, ← sq]
        exact h3
      have h4 : c < a * t := by linarith [(div_lt_iff₀ ha).mp ht1]
      have h5 : 0 ≤ t * (a * t - c) := mul_nonneg ht0.le (by linarith)
      have h6 : 0 ≤ c ^ 2 / a := by positivity
      nlinarith

private lemma f_large {a c M : ℝ} (ha : 0 < a) (hc : 0 < c) (hM : 0 ≤ M) {t : ℝ}
    (ht : max (M / c + 1) (max ((c + 1) / a) (M + 1)) < |t|) :
    M < a * Real.exp (2 * t) - c * t := by
  have h1 : M / c + 1 < |t| := lt_of_le_of_lt (le_max_left _ _) ht
  have h2 : (c + 1) / a < |t| := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have h3 : M + 1 < |t| := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) ht
  rcases le_or_gt 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at h2 h3
    have hexp : t ^ 2 ≤ Real.exp (2 * t) := by
      have ha1 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
      have ha2 : t ≤ Real.exp t := by linarith
      have ha3 : t ^ 2 ≤ (Real.exp t) ^ 2 := sq_le_sq' (by linarith) ha2
      rw [show (2 : ℝ) * t = t + t by ring, Real.exp_add, ← sq]
      exact ha3
    have h4 : c + 1 < a * t := by linarith [(div_lt_iff₀ ha).mp h2]
    have h5 : M < t * (a * t - c) := by nlinarith
    nlinarith
  · rw [abs_of_neg ht0] at h1
    have h4 : M + c < c * (-t) := by
      calc M + c = c * (M / c + 1) := by field_simp
        _ < c * (-t) := mul_lt_mul_of_pos_left h1 hc
    have h5 : 0 < a * Real.exp (2 * t) := by positivity
    linarith

private lemma energy_ge_diag_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b y : Fin n → ℝ)
    (hA : ∀ i j, 0 < A i j) :
    ∑ i, (A i i / 2 * Real.exp (2 * y i) - b i * y i) ≤ energy A b y := by
  unfold energy
  have hle : ∑ i, A i i * Real.exp (2 * y i) ≤ ∑ i, ∑ j, A i j * Real.exp (y i + y j) := by
    apply Finset.sum_le_sum
    intro i _
    have hsingle : A i i * Real.exp (2 * y i) = A i i * Real.exp (y i + y i) := by
      ring_nf
    rw [hsingle]
    exact Finset.single_le_sum (f := fun j => A i j * Real.exp (y i + y j))
      (fun j _ => mul_nonneg (hA i j).le (Real.exp_pos _).le) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib]
  have hsum : ∑ i, A i i / 2 * Real.exp (2 * y i) = (∑ i, A i i * Real.exp (2 * y i)) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  linarith

private lemma energy_continuous {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    Continuous (energy A b) := by
  unfold energy
  fun_prop

theorem OMA.solution : type_of% @OMA.S_mo_131616.main := by
  intro n A b hA hAsym hb
  by_cases hn : n = 0
  · subst hn
    refine ⟨Fin.elim0, fun z => ?_, fun i => Fin.elim0 i⟩
    simp [energy]
  · have hpos : ∀ i, 0 < A i i / 2 := fun i => half_pos (hA i i)
    let L : Fin n → ℝ := fun i => -((b i) ^ 2 / (A i i / 2))
    let E0 : ℝ := energy A b 0
    let M : ℝ := max 0 (E0 - ∑ i : Fin n, L i + 1)
    let R_i : Fin n → ℝ := fun i =>
      max (M / b i + 1) (max ((b i + 1) / (A i i / 2)) (M + 1))
    let R : ℝ := Finset.univ.sup' ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩ R_i
    have hR_nonneg : 0 ≤ R := by
      have h0 : R_i ⟨0, Nat.pos_of_ne_zero hn⟩ ≤ R :=
        Finset.le_sup' R_i (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hn⟩)
      have h1 : 0 ≤ M + 1 := by
        have : 0 ≤ M := le_max_left _ _
        linarith
      have h2 : M + 1 ≤ R_i ⟨0, Nat.pos_of_ne_zero hn⟩ :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      linarith
    let K : Set (Fin n → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-R) R
    have hK_compact : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
    have hK_nonempty : K.Nonempty := ⟨0, fun _ _ => ⟨neg_nonpos.mpr hR_nonneg, hR_nonneg⟩⟩
    obtain ⟨y, _, hy_min⟩ := hK_compact.exists_isMinOn hK_nonempty (energy_continuous A b).continuousOn
    have hy_global : ∀ z, energy A b y ≤ energy A b z := by
      intro z
      by_cases hz : z ∈ K
      · exact hy_min hz
      · have hy0 : energy A b y ≤ E0 := hy_min (fun _ _ => ⟨neg_nonpos.mpr hR_nonneg, hR_nonneg⟩)
        simp only [K, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, not_forall,
          not_and, not_le] at hz
        obtain ⟨i0, hi0⟩ := hz
        have habs : R < |z i0| := by
          rcases lt_or_ge (z i0) (-R) with hlt | hge
          · rw [abs_of_neg (by linarith)]; linarith
          · have hlt : R < z i0 := hi0 hge
            rw [abs_of_nonneg (by linarith)]; exact hlt
        have hRi0 : R_i i0 ≤ R := Finset.le_sup' R_i (Finset.mem_univ i0)
        have hlarge : M < A i0 i0 / 2 * Real.exp (2 * z i0) - b i0 * z i0 :=
          f_large (hpos i0) (hb i0) (le_max_left _ _) (lt_of_le_of_lt hRi0 habs)
        have hlower : ∀ i, L i ≤ A i i / 2 * Real.exp (2 * z i) - b i * z i :=
          fun i => f_lower (hpos i) (hb i) (z i)
        have hsum_lower : (∑ i ∈ Finset.univ.erase i0, L i) ≤
            ∑ i ∈ Finset.univ.erase i0, (A i i / 2 * Real.exp (2 * z i) - b i * z i) :=
          Finset.sum_le_sum fun i _ => hlower i
        have hsplit1 : ∑ i : Fin n, L i = L i0 + ∑ i ∈ Finset.univ.erase i0, L i :=
          (Finset.add_sum_erase Finset.univ L (Finset.mem_univ i0)).symm
        have hsplit2 : ∑ i : Fin n, (A i i / 2 * Real.exp (2 * z i) - b i * z i) =
            (A i0 i0 / 2 * Real.exp (2 * z i0) - b i0 * z i0) +
              ∑ i ∈ Finset.univ.erase i0, (A i i / 2 * Real.exp (2 * z i) - b i * z i) :=
          (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)).symm
        have hL0 : L i0 ≤ 0 := by
          dsimp [L]
          have : 0 ≤ (b i0) ^ 2 / (A i0 i0 / 2) := div_nonneg (sq_nonneg _) (hpos i0).le
          linarith
        have hM_ge : E0 - ∑ i : Fin n, L i + 1 ≤ M := le_max_right _ _
        have hdiag := energy_ge_diag_sum A b z hA
        linarith
    refine ⟨y, hy_global, fun i => ?_⟩
    let g : ℝ → ℝ := fun t => energy A b (Function.update y i t)
    have hmin : IsLocalMin g (y i) := by
      refine Filter.Eventually.of_forall fun t => ?_
      simpa [g, Function.update_eq_self] using hy_global (Function.update y i t)
    have hderiv : HasDerivAt g ((∑ j, A i j * Real.exp (y i) * Real.exp (y j)) - b i) (y i) := by
      have hterm : ∀ k j : Fin n, HasDerivAt
          (fun t => A k j * Real.exp (Function.update y i t k + Function.update y i t j))
          (A k j * (((if k = i then (1 : ℝ) else 0) + (if j = i then (1 : ℝ) else 0)) *
            Real.exp (y k + y j))) (y i) := by
        intro k j
        have hk : HasDerivAt (fun t => Function.update y i t k)
            (if k = i then (1 : ℝ) else 0) (y i) := by
          by_cases hki : k = i
          · subst hki
            simpa using hasDerivAt_id' (y k)
          · simp [Function.update_of_ne hki, hki, hasDerivAt_const]
        have hj : HasDerivAt (fun t => Function.update y i t j)
            (if j = i then (1 : ℝ) else 0) (y i) := by
          by_cases hji : j = i
          · subst hji
            simpa using hasDerivAt_id' (y j)
          · simp [Function.update_of_ne hji, hji, hasDerivAt_const]
        have hadd := hk.add hj
        have hexp := hadd.exp
        simpa [Pi.add_apply, Function.update_eq_self, mul_assoc, mul_comm, mul_left_comm] using
          hexp.const_mul (A k j)
      have hsum1 : HasDerivAt
          (fun t => (∑ k, ∑ j, A k j * Real.exp (Function.update y i t k + Function.update y i t j)) / 2)
          ((∑ k, ∑ j, A k j * (((if k = i then (1 : ℝ) else 0) + (if j = i then (1 : ℝ) else 0)) *
            Real.exp (y k + y j))) / 2) (y i) := by
        have := HasDerivAt.sum fun k (_ : k ∈ Finset.univ) =>
          HasDerivAt.sum fun j (_ : j ∈ Finset.univ) => hterm k j
        simpa using this.div_const 2
      have hsum2 : HasDerivAt
          (fun t => ∑ k, b k * Function.update y i t k)
          (∑ k, b k * (if k = i then (1 : ℝ) else 0)) (y i) := by
        have hsum2_aux : ∀ k ∈ Finset.univ, HasDerivAt
            (fun t => b k * Function.update y i t k)
            (b k * (if k = i then (1 : ℝ) else 0)) (y i) := by
          intro k _
          by_cases hki : k = i
          · subst hki
            simpa using (hasDerivAt_id' (y k)).const_mul (b k)
          · simp [Function.update_of_ne hki, hki, hasDerivAt_const]
        have hderiv_sum := HasDerivAt.sum hsum2_aux
        have hfun : (∑ k : Fin n, fun t => b k * Function.update y i t k) =
            fun t => ∑ k : Fin n, b k * Function.update y i t k := by
          ext t
          simp
        rw [hfun] at hderiv_sum
        exact hderiv_sum
      have hsub := hsum1.sub hsum2
      have hval1 : (∑ k, ∑ j, A k j * (((if k = i then (1 : ℝ) else 0) + (if j = i then (1 : ℝ) else 0)) *
            Real.exp (y k + y j))) / 2 = ∑ j, A i j * Real.exp (y i) * Real.exp (y j) := by
        have hsplit : ∀ k j : Fin n,
            A k j * (((if k = i then (1 : ℝ) else 0) + (if j = i then (1 : ℝ) else 0)) *
              Real.exp (y k + y j)) =
            (if k = i then A k j * Real.exp (y k + y j) else 0) +
              (if j = i then A k j * Real.exp (y k + y j) else 0) := by
          intro k j
          split_ifs <;> ring
        simp_rw [hsplit, Finset.sum_add_distrib]
        have s1 : (∑ k : Fin n, ∑ j : Fin n, if k = i then A k j * Real.exp (y k + y j) else 0) =
            ∑ j : Fin n, A i j * Real.exp (y i + y j) := by
          simp
        have s2 : (∑ k : Fin n, ∑ j : Fin n, if j = i then A k j * Real.exp (y k + y j) else 0) =
            ∑ j : Fin n, A i j * Real.exp (y i + y j) := by
          simp_rw [Finset.sum_ite_eq', Finset.mem_univ, if_true]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hAsym j i, add_comm (y j) (y i)]
        rw [s1, s2]
        have hexp : ∀ j : Fin n, A i j * Real.exp (y i + y j) = A i j * Real.exp (y i) * Real.exp (y j) := by
          intro j
          rw [Real.exp_add]
          ring
        simp_rw [hexp]
        ring
      have hval2 : ∑ k : Fin n, b k * (if k = i then (1 : ℝ) else 0) = b i := by
        simp
      rw [hval1, hval2] at hsub
      exact hsub
    have hzero := hmin.hasDerivAt_eq_zero hderiv
    linarith
