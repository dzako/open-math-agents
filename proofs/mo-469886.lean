import OMAStatements.S_mo_469886

open unitInterval

private def toC (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (x 0 : ℂ) + (x 1 : ℂ) * Complex.I

private lemma toC_continuous : Continuous toC :=
  (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ => ℝ) 0)).add
    ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ => ℝ) 1)).mul continuous_const)

private lemma toC_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) : toC x ≠ 0 := by
  intro h
  apply hx
  ext i
  fin_cases i
  · simpa [toC] using congrArg Complex.re h
  · simpa [toC] using congrArg Complex.im h

private lemma arg_mul_exp {w : ℂ} (hw : w ≠ 0) :
    Complex.exp (w.arg * Complex.I) = w / (‖w‖ : ℂ) := by
  have h := Complex.norm_mul_exp_arg_mul_I w
  have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
  exact eq_div_of_mul_eq hn (by rw [mul_comm, h])

private lemma exp_mul_I_eq_one_of_abs_lt {θ : ℝ} (hbd : |θ| < 2 * Real.pi)
    (hexp : Complex.exp (θ * Complex.I) = 1) : θ = 0 := by
  rw [Complex.exp_eq_one_iff] at hexp
  rcases hexp with ⟨k, hk⟩
  have hk_real : (θ : ℂ) = k * (2 * Real.pi) :=
    mul_right_cancel₀ Complex.I_ne_zero (by simpa [mul_assoc] using hk)
  have hk_eq : θ = (k : ℝ) * (2 * Real.pi) := by exact_mod_cast hk_real
  have hk0 : k = 0 := by
    by_contra hkne
    have hkge : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
    have hge : 2 * Real.pi ≤ |(k : ℝ) * (2 * Real.pi)| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      nlinarith [Real.pi_pos]
    rw [← hk_eq] at hge
    linarith
  rw [hk0, Int.cast_zero, zero_mul] at hk_eq
  exact hk_eq

private lemma arg_exp_mul_I_small {θ : ℝ} (hbd : |θ| < Real.pi / 2) :
    (Complex.exp (θ * Complex.I)).arg = θ := by
  have hw : Complex.exp (θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hnorm : ‖Complex.exp (θ * Complex.I)‖ = 1 := by
    simp
  have hexp : Complex.exp ((((Complex.exp (θ * Complex.I)).arg - θ : ℝ) : ℂ) * Complex.I) = 1 := by
    push_cast
    rw [sub_mul, Complex.exp_sub, arg_mul_exp hw, hnorm]
    simp
  have harg_bd : |(Complex.exp (θ * Complex.I)).arg| ≤ Real.pi := Complex.abs_arg_le_pi _
  have hdiff : |(Complex.exp (θ * Complex.I)).arg - θ| < 2 * Real.pi := by
    calc |(Complex.exp (θ * Complex.I)).arg - θ|
        ≤ |(Complex.exp (θ * Complex.I)).arg| + |θ| := abs_sub _ _
      _ < Real.pi + Real.pi / 2 := add_lt_add_of_le_of_lt harg_bd hbd
      _ < 2 * Real.pi := by linarith [Real.pi_pos]
  linarith [exp_mul_I_eq_one_of_abs_lt hdiff hexp]

private lemma arg_inv_of_re_pos {w : ℂ} (hw : 0 < w.re) : (w⁻¹).arg = -w.arg := by
  have hne : w ≠ 0 := fun h => by simp [h] at hw
  have hre : 0 < (w⁻¹).re := by
    rw [Complex.inv_re]
    exact div_pos hw (Complex.normSq_pos.mpr hne)
  have hlt1 : |w.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  have hlt2 : |(w⁻¹).arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have hexp : Complex.exp ((((w⁻¹).arg + w.arg : ℝ) : ℂ) * Complex.I) = 1 := by
    push_cast
    rw [add_mul, Complex.exp_add, arg_mul_exp (inv_ne_zero hne), arg_mul_exp hne]
    have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne)
    rw [norm_inv, Complex.ofReal_inv]
    field_simp [hne, hn]
  have hbd : |(w⁻¹).arg + w.arg| < 2 * Real.pi := by
    calc |(w⁻¹).arg + w.arg| ≤ |(w⁻¹).arg| + |w.arg| := abs_add_le _ _
      _ < Real.pi / 2 + Real.pi / 2 := add_lt_add hlt2 hlt1
      _ < 2 * Real.pi := by linarith [Real.pi_pos]
  linarith [exp_mul_I_eq_one_of_abs_lt hbd hexp]

private lemma cocycle_zero {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : 0 < (b / a).re) (hbc : 0 < (c / b).re) (hca : 0 < (a / c).re) :
    (b / a).arg + (c / b).arg + (a / c).arg = 0 := by
  have h1 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hab)
  have h2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hbc)
  have h3 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hca)
  have hsum : |(b / a).arg + (c / b).arg + (a / c).arg| < 2 * Real.pi := by
    calc |(b / a).arg + (c / b).arg + (a / c).arg|
        ≤ |(b / a).arg + (c / b).arg| + |(a / c).arg| := abs_add_le _ _
      _ ≤ |(b / a).arg| + |(c / b).arg| + |(a / c).arg| := by gcongr; exact abs_add_le _ _
      _ < Real.pi / 2 + Real.pi / 2 + Real.pi / 2 := by linarith
      _ < 2 * Real.pi := by linarith [Real.pi_pos]
  have hexp : Complex.exp ((((b / a).arg + (c / b).arg + (a / c).arg : ℝ) : ℂ) * Complex.I) = 1 := by
    push_cast
    rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add,
      arg_mul_exp (div_ne_zero hb ha), arg_mul_exp (div_ne_zero hc hb),
      arg_mul_exp (div_ne_zero ha hc)]
    have hnorm : ‖b / a‖ * ‖c / b‖ * ‖a / c‖ = 1 := by
      simp only [norm_div]
      have hna0 : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
      have hnb0 : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
      have hnc0 : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
      field_simp [hna0, hnb0, hnc0]
    have hnormC : (‖b / a‖ : ℂ) * ‖c / b‖ * ‖a / c‖ = 1 := by exact_mod_cast hnorm
    calc (b / a / ‖b / a‖) * (c / b / ‖c / b‖) * (a / c / ‖a / c‖)
        = (b / a * (c / b) * (a / c)) / (‖b / a‖ * ‖c / b‖ * ‖a / c‖) := by ring
      _ = 1 / 1 := by rw [hnormC]; field_simp [ha, hb, hc]
      _ = 1 := div_one 1
  exact exp_mul_I_eq_one_of_abs_lt hsum hexp

private lemma square_cocycle_zero {a b c d : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hab : 0 < (b / a).re) (hbc : 0 < (c / b).re) (hac : 0 < (c / a).re)
    (hcd : 0 < (d / c).re) (hda : 0 < (a / d).re) :
    (b / a).arg + (c / b).arg + (d / c).arg + (a / d).arg = 0 := by
  have htri1 := cocycle_zero ha hb hc hab hbc (by
    rw [← inv_div c a, Complex.inv_re]
    exact div_pos hac (Complex.normSq_pos.mpr (div_ne_zero hc ha)))
  have htri2 := cocycle_zero ha hc hd hac hcd hda
  have hinv : (a / c).arg = -(c / a).arg := by
    rw [← inv_div c a]
    exact arg_inv_of_re_pos hac
  linarith

private lemma re_div_pos_of_dist_lt {u v : ℂ} (hu : u ≠ 0) (h : ‖v - u‖ < ‖u‖) :
    0 < (v / u).re := by
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have h1 : ‖v / u - 1‖ < 1 := by
    rw [div_sub_one hu, norm_div, div_lt_one hn]
    exact h
  have hre : |(v / u - 1).re| < 1 := (Complex.abs_re_le_norm (v / u - 1)).trans_lt h1
  have hsub := (abs_lt.mp hre).1
  simpa using hsub

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_469886.main) := by
  intro hmain
  have hsdr : OMA.S_mo_469886.IsStrongDeformationRetract
      (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) :=
    ⟨ContinuousMap.snd, fun _ => rfl, fun _ => trivial, fun _ _ _ => rfl⟩
  have hsc := hmain 2 Set.univ hsdr
  rcases hsc {(0 : EuclideanSpace ℝ (Fin 2))} isCompact_singleton (Set.subset_univ _) with
    ⟨D, hDcomp, _, _, hnull⟩
  rcases hDcomp.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin 2)) with ⟨R0, hDR0⟩
  let R : ℝ := max R0 1
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R0 1)
  have hDR : D ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R :=
    hDR0.trans (Metric.ball_subset_ball (le_max_left R0 1))
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let vec : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ =>
    (R * Real.cos θ) • e0 + (R * Real.sin θ) • e1
  have hvec_coord0 : ∀ θ, vec θ 0 = R * Real.cos θ := fun θ => by
    simp [vec, e0, e1]
  have hvec_coord1 : ∀ θ, vec θ 1 = R * Real.sin θ := fun θ => by
    simp [vec, e0, e1]
  have hvec_cont : Continuous vec :=
    ((continuous_const.mul Real.continuous_cos).smul continuous_const).add
      ((continuous_const.mul Real.continuous_sin).smul continuous_const)
  have hvec_norm : ∀ θ : ℝ, ‖vec θ‖ = R := by
    intro θ
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin 2, ‖vec θ i‖ ^ 2 = R ^ 2 := by
      simp only [Fin.sum_univ_two, hvec_coord0, hvec_coord1, Real.norm_eq_abs, sq_abs]
      calc (R * Real.cos θ) ^ 2 + (R * Real.sin θ) ^ 2
          = R ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = R ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
        _ = R ^ 2 := mul_one _
    rw [hsq, Real.sqrt_sq hRpos.le]
  let x₀ : EuclideanSpace ℝ (Fin 2) := vec 0
  have hγ0 : vec (2 * Real.pi * 0) = x₀ := by simp [x₀]
  have hγ1 : vec (2 * Real.pi * 1) = x₀ := by
    ext i
    fin_cases i
    · simp [x₀, hvec_coord0]
    · simp [x₀, hvec_coord1]
  let γ : Path x₀ x₀ :=
    { toFun := fun t => vec (2 * Real.pi * (t : ℝ))
      continuous_toFun := hvec_cont.comp (continuous_const.mul continuous_subtype_val)
      source' := hγ0
      target' := hγ1 }
  have hγD : ∀ t : I, γ t ∈ Set.univ \ D := by
    intro t
    refine ⟨trivial, fun htD => ?_⟩
    have hlt := Metric.mem_ball.mp (hDR htD)
    rw [dist_zero_right] at hlt
    have heq : ‖γ t‖ = R := hvec_norm _
    linarith
  rcases hnull x₀ γ hγD with ⟨F, hF0⟩
  let toCMap : C(EuclideanSpace ℝ (Fin 2), ℂ) := ⟨toC, toC_continuous⟩
  let g : C(I × I, ℂ) := toCMap.comp F.toContinuousMap
  have hg_ne : ∀ p : I × I, g p ≠ 0 := fun p => by
    change toC (F p) ≠ 0
    exact toC_ne_zero fun hp0 => (hF0 p).2 (by simp [hp0])
  have hg_pos : ∃ m : ℝ, 0 < m ∧ ∀ p : I × I, m ≤ ‖g p‖ := by
    have hcompI : IsCompact (Set.univ : Set (I × I)) := isCompact_univ
    rcases hcompI.exists_isMinOn ⟨(0, 0), trivial⟩ g.continuous.norm.continuousOn with
      ⟨p₀, _, hp₀⟩
    refine ⟨‖g p₀‖, norm_pos_iff.mpr (hg_ne p₀), fun p => hp₀ trivial⟩
  rcases hg_pos with ⟨m, hmpos, hmle⟩
  have huc : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous g.continuous
  rcases Metric.uniformContinuous_iff.mp huc m hmpos with ⟨δ, hδpos, hδ⟩
  rcases exists_nat_one_div_lt (by positivity : 0 < min (δ / 2) (1 / 8)) with ⟨N0, hN0⟩
  let N : ℕ := N0 + 1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos N0)
  have hN_inv : (1 : ℝ) / N < min (δ / 2) (1 / 8) := by
    simpa [N, Nat.cast_add, Nat.cast_one] using hN0
  have hN_delta : 2 * ((1 : ℝ) / N) < δ := by
    have := lt_of_lt_of_le hN_inv (min_le_left _ _)
    linarith
  have hN_eight : (1 : ℝ) / N < 1 / 8 := lt_of_lt_of_le hN_inv (min_le_right _ _)
  let pt : ℕ → ℕ → I × I := fun j k =>
    (⟨min 1 ((j : ℝ) / N), by
        have h0 : 0 ≤ (j : ℝ) / N := div_nonneg (Nat.cast_nonneg j) hN_pos.le
        exact ⟨le_min zero_le_one h0, min_le_left _ _⟩⟩,
     ⟨min 1 ((k : ℝ) / N), by
        have h0 : 0 ≤ (k : ℝ) / N := div_nonneg (Nat.cast_nonneg k) hN_pos.le
        exact ⟨le_min zero_le_one h0, min_le_left _ _⟩⟩)
  let val : ℕ → ℕ → ℂ := fun j k => g (pt j k)
  have hval_ne : ∀ j k, val j k ≠ 0 := fun j k => hg_ne (pt j k)
  have hpt_dist : ∀ j k j' k', j ≤ N → k ≤ N → j' ≤ N → k' ≤ N →
      (j' ≤ j + 1 ∧ j ≤ j' + 1) → (k' ≤ k + 1 ∧ k ≤ k' + 1) →
      0 < (val j' k' / val j k).re := by
    intro j k j' k' hj hk hj' hk' hjj hkk
    apply re_div_pos_of_dist_lt (hval_ne j k)
    rw [← Complex.dist_eq]
    refine lt_of_lt_of_le (hδ ?_) (hmle (pt j k))
    have hjN : (j : ℝ) / N ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hj)
    have hkN : (k : ℝ) / N ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hk)
    have hj'N : (j' : ℝ) / N ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hj')
    have hk'N : (k' : ℝ) / N ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hk')
    have hd1 : dist ((pt j' k').1 : ℝ) ((pt j k).1 : ℝ) ≤ 1 / N := by
      simp only [pt, min_eq_right hjN, min_eq_right hj'N, Real.dist_eq]
      rw [abs_le]
      have hle1 : (j' : ℝ) / N - (j : ℝ) / N ≤ 1 / N := by
        rw [← sub_div, div_le_div_iff_of_pos_right hN_pos]
        have : (j' : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast hjj.1
        linarith
      have hle2 : -(1 / N) ≤ (j' : ℝ) / N - (j : ℝ) / N := by
        rw [← sub_div, show -(1 / (N : ℝ)) = (-1 : ℝ) / N by ring,
          div_le_div_iff_of_pos_right hN_pos]
        have : (j : ℝ) ≤ (j' : ℝ) + 1 := by exact_mod_cast hjj.2
        linarith
      exact ⟨hle2, hle1⟩
    have hd2 : dist ((pt j' k').2 : ℝ) ((pt j k).2 : ℝ) ≤ 1 / N := by
      simp only [pt, min_eq_right hkN, min_eq_right hk'N, Real.dist_eq]
      rw [abs_le]
      have hle1 : (k' : ℝ) / N - (k : ℝ) / N ≤ 1 / N := by
        rw [← sub_div, div_le_div_iff_of_pos_right hN_pos]
        have : (k' : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hkk.1
        linarith
      have hle2 : -(1 / N) ≤ (k' : ℝ) / N - (k : ℝ) / N := by
        rw [← sub_div, show -(1 / (N : ℝ)) = (-1 : ℝ) / N by ring,
          div_le_div_iff_of_pos_right hN_pos]
        have : (k : ℝ) ≤ (k' : ℝ) + 1 := by exact_mod_cast hkk.2
        linarith
      exact ⟨hle2, hle1⟩
    have hprod : dist (pt j' k') (pt j k) ≤ 1 / N := by
      rw [Prod.dist_eq]
      exact max_le (by change dist ((pt j' k').1 : ℝ) ((pt j k).1 : ℝ) ≤ 1 / N; exact hd1)
        (by change dist ((pt j' k').2 : ℝ) ((pt j k).2 : ℝ) ≤ 1 / N; exact hd2)
    have h1N_pos : (0 : ℝ) < 1 / N := by positivity
    exact hprod.trans_lt (by linarith)
  have hsq : ∀ j < N, ∀ k < N,
      (val (j + 1) k / val j k).arg + (val (j + 1) (k + 1) / val (j + 1) k).arg +
      (val j (k + 1) / val (j + 1) (k + 1)).arg + (val j k / val j (k + 1)).arg = 0 := by
    intro j hj k hk
    exact square_cocycle_zero (hval_ne j k) (hval_ne (j + 1) k)
      (hval_ne (j + 1) (k + 1)) (hval_ne j (k + 1))
      (hpt_dist j k (j + 1) k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (hpt_dist (j + 1) k (j + 1) (k + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (hpt_dist j k (j + 1) (k + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (hpt_dist (j + 1) (k + 1) j (k + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (hpt_dist j (k + 1) j k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have htot : ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
      ((val (j + 1) k / val j k).arg + (val (j + 1) (k + 1) / val (j + 1) k).arg +
       (val j (k + 1) / val (j + 1) (k + 1)).arg + (val j k / val j (k + 1)).arg) = 0 :=
    Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun k hk =>
      hsq j (Finset.mem_range.mp hj) k (Finset.mem_range.mp hk)
  have hbot : ∀ k ≤ N, val 0 k = (R : ℂ) * Complex.exp ((2 * Real.pi * ((k : ℝ) / N)) * Complex.I) := by
    intro k hk
    have hkN : (k : ℝ) / N ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hk)
    have hpt0k : pt 0 k = (0, ⟨(k : ℝ) / N, by positivity, hkN⟩) := by
      ext <;> simp [pt, min_eq_right hkN]
    have hval0 : val 0 k = toC (F (pt 0 k)) := rfl
    rw [hval0, hpt0k, F.apply_zero]
    change toC (γ ⟨(k : ℝ) / N, by positivity, hkN⟩) = _
    simp only [γ, Path.coe_mk_mk, toC, hvec_coord0, hvec_coord1]
    rw [Complex.exp_mul_I]
    push_cast
    ring
  have htop : ∀ k ≤ N, val N k = (R : ℂ) := by
    intro k hk
    have hkN : (k : ℝ) / N ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hk)
    have hptNk : pt N k = (1, ⟨(k : ℝ) / N, by positivity, hkN⟩) := by
      ext <;> simp [pt, min_eq_right hkN]
    have hvalN : val N k = toC (F (pt N k)) := rfl
    rw [hvalN, hptNk, F.apply_one]
    change toC ((Path.refl x₀) ⟨(k : ℝ) / N, by positivity, hkN⟩) = _
    simp [x₀, toC, hvec_coord0, hvec_coord1]
  have hside0 : ∀ j ≤ N, val j 0 = (R : ℂ) := by
    intro j hj
    have hjN : (j : ℝ) / N ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hj)
    have hptj0 : pt j 0 = (⟨(j : ℝ) / N, by positivity, hjN⟩, 0) := by
      ext <;> simp [pt, min_eq_right hjN]
    have hvalj0 : val j 0 = toC (F (pt j 0)) := rfl
    have hF0' : F (⟨(j : ℝ) / N, by positivity, hjN⟩, 0) = x₀ := by
      have h := F.prop' ⟨(j : ℝ) / N, by positivity, hjN⟩ 0 (by simp)
      exact h.trans γ.source
    rw [hvalj0, hptj0, hF0']
    simp [x₀, toC, hvec_coord0, hvec_coord1]
  have hside1 : ∀ j ≤ N, val j N = (R : ℂ) := by
    intro j hj
    have hjN : (j : ℝ) / N ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hj)
    have hptjN : pt j N = (⟨(j : ℝ) / N, by positivity, hjN⟩, 1) := by
      ext <;> simp [pt, min_eq_right hjN]
    have hvaljN : val j N = toC (F (pt j N)) := rfl
    have hF1' : F (⟨(j : ℝ) / N, by positivity, hjN⟩, 1) = x₀ := by
      have h := F.prop' ⟨(j : ℝ) / N, by positivity, hjN⟩ 1 (by simp)
      exact h.trans γ.target
    rw [hvaljN, hptjN, hF1']
    simp [x₀, toC, hvec_coord0, hvec_coord1]
  have hside0_sum : ∑ j ∈ Finset.range N, (val (j + 1) 0 / val j 0).arg = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj1 : j + 1 ≤ N := Finset.mem_range.mp hj
    rw [hside0 (j + 1) hj1, hside0 j (Nat.le_of_succ_le hj1),
      div_self (Complex.ofReal_ne_zero.mpr hRpos.ne'), Complex.arg_one]
  have hside1_sum : ∑ j ∈ Finset.range N, (val (j + 1) N / val j N).arg = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj1 : j + 1 ≤ N := Finset.mem_range.mp hj
    rw [hside1 (j + 1) hj1, hside1 j (Nat.le_of_succ_le hj1),
      div_self (Complex.ofReal_ne_zero.mpr hRpos.ne'), Complex.arg_one]
  have htop_sum : ∑ k ∈ Finset.range N, (val N (k + 1) / val N k).arg = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk1 : k + 1 ≤ N := Finset.mem_range.mp hk
    rw [htop (k + 1) hk1, htop k (Nat.le_of_succ_le hk1),
      div_self (Complex.ofReal_ne_zero.mpr hRpos.ne'), Complex.arg_one]
  have hbot_step : ∀ k < N, (val 0 k / val 0 (k + 1)).arg = -(2 * Real.pi / N) := by
    intro k hk
    rw [hbot k hk.le, hbot (k + 1) hk]
    have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRpos.ne'
    have hquot : (R : ℂ) * Complex.exp ((2 * Real.pi * ((k : ℝ) / N)) * Complex.I) /
        ((R : ℂ) * Complex.exp ((2 * Real.pi * (((k + 1 : ℕ) : ℝ) / N)) * Complex.I)) =
        Complex.exp ((-(2 * Real.pi / N) : ℝ) * Complex.I) := by
      rw [mul_div_mul_left _ _ hR_ne, ← Complex.exp_sub]
      congr 1
      push_cast
      ring
    rw [hquot]
    refine arg_exp_mul_I_small ?_
    rw [abs_neg, abs_of_pos (by positivity)]
    have : (1 : ℝ) / N < 1 / 4 := hN_eight.trans (by norm_num)
    calc 2 * Real.pi / N = (2 * Real.pi) * (1 / N) := by ring
      _ < (2 * Real.pi) * (1 / 4) := mul_lt_mul_of_pos_left this (by positivity)
      _ = Real.pi / 2 := by ring
  have htele1 : ∀ k < N, ∑ j ∈ Finset.range N,
      ((val (j + 1) k / val j k).arg + (val j (k + 1) / val (j + 1) (k + 1)).arg) =
      ∑ j ∈ Finset.range N, (val (j + 1) k / val j k).arg -
      ∑ j ∈ Finset.range N, (val (j + 1) (k + 1) / val j (k + 1)).arg := by
    intro k hk
    rw [Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj1 : j + 1 ≤ N := Finset.mem_range.mp hj
    have hpos := hpt_dist j (k + 1) (j + 1) (k + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hinv : (val j (k + 1) / val (j + 1) (k + 1)) = (val (j + 1) (k + 1) / val j (k + 1))⁻¹ := by
      rw [inv_div]
    rw [hinv, arg_inv_of_re_pos hpos]
  have htele2 : ∀ j < N, ∑ k ∈ Finset.range N,
      ((val (j + 1) (k + 1) / val (j + 1) k).arg + (val j k / val j (k + 1)).arg) =
      ∑ k ∈ Finset.range N, (val (j + 1) (k + 1) / val (j + 1) k).arg -
      ∑ k ∈ Finset.range N, (val j (k + 1) / val j k).arg := by
    intro j hj
    rw [Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : k + 1 ≤ N := Finset.mem_range.mp hk
    have hpos := hpt_dist j k j (k + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hinv : (val j k / val j (k + 1)) = (val j (k + 1) / val j k)⁻¹ := by rw [inv_div]
    rw [hinv, arg_inv_of_re_pos hpos]
  have hsplit1 : ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
      ((val (j + 1) k / val j k).arg + (val j (k + 1) / val (j + 1) (k + 1)).arg) =
      ∑ j ∈ Finset.range N, (val (j + 1) 0 / val j 0).arg -
      ∑ j ∈ Finset.range N, (val (j + 1) N / val j N).arg := by
    rw [Finset.sum_comm]
    have hs1 : ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
        ((val (j + 1) k / val j k).arg + (val j (k + 1) / val (j + 1) (k + 1)).arg) =
        ∑ k ∈ Finset.range N,
          (∑ j ∈ Finset.range N, (val (j + 1) k / val j k).arg -
           ∑ j ∈ Finset.range N, (val (j + 1) (k + 1) / val j (k + 1)).arg) :=
      Finset.sum_congr rfl fun k hk => htele1 k (Finset.mem_range.mp hk)
    rw [hs1, Finset.sum_range_sub' (fun k => ∑ j ∈ Finset.range N, (val (j + 1) k / val j k).arg)]
  have hsplit2 : ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
      ((val (j + 1) (k + 1) / val (j + 1) k).arg + (val j k / val j (k + 1)).arg) =
      ∑ k ∈ Finset.range N, (val N (k + 1) / val N k).arg -
      ∑ k ∈ Finset.range N, (val 0 (k + 1) / val 0 k).arg := by
    have hs2 : ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        ((val (j + 1) (k + 1) / val (j + 1) k).arg + (val j k / val j (k + 1)).arg) =
        ∑ j ∈ Finset.range N,
          (∑ k ∈ Finset.range N, (val (j + 1) (k + 1) / val (j + 1) k).arg -
           ∑ k ∈ Finset.range N, (val j (k + 1) / val j k).arg) :=
      Finset.sum_congr rfl fun j hj => htele2 j (Finset.mem_range.mp hj)
    rw [hs2, Finset.sum_range_sub (fun j => ∑ k ∈ Finset.range N, (val j (k + 1) / val j k).arg)]
  have hsum_eq : ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
      ((val (j + 1) k / val j k).arg + (val (j + 1) (k + 1) / val (j + 1) k).arg +
       (val j (k + 1) / val (j + 1) (k + 1)).arg + (val j k / val j (k + 1)).arg) =
      (∑ j ∈ Finset.range N, (val (j + 1) 0 / val j 0).arg -
       ∑ j ∈ Finset.range N, (val (j + 1) N / val j N).arg) +
      (∑ k ∈ Finset.range N, (val N (k + 1) / val N k).arg -
       ∑ k ∈ Finset.range N, (val 0 (k + 1) / val 0 k).arg) := by
    rw [← hsplit1, ← hsplit2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hbot_sum : ∑ k ∈ Finset.range N, (val 0 (k + 1) / val 0 k).arg = 2 * Real.pi := by
    have hterm : ∀ k ∈ Finset.range N, (val 0 (k + 1) / val 0 k).arg = 2 * Real.pi / N := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have hpos' := hpt_dist 0 (k + 1) 0 k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have hinv : (val 0 (k + 1) / val 0 k) = (val 0 k / val 0 (k + 1))⁻¹ := by rw [inv_div]
      rw [hinv, arg_inv_of_re_pos hpos', hbot_step k hk', neg_neg]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ hN_pos.ne']
  rw [htot, hside0_sum, hside1_sum, htop_sum, hbot_sum] at hsum_eq
  linarith [Real.pi_pos]
