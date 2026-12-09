import OMAStatements.S_mo_509270

namespace OMA.P_mo_509270

open scoped Manifold ContDiff Topology

private noncomputable def cexF (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 0 ^ 2 - x 1 ^ 4, x 0 - x 1 ^ 2]

private noncomputable def cexP : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 - MvPolynomial.X 1 ^ 2]

private lemma cexF_smooth : ContDiff ℝ ∞ cexF := by
  rw [contDiff_pi]
  intro i
  have hp0 : ContDiff ℝ ∞ (fun x : Fin 2 → ℝ => x 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff
  have hp1 : ContDiff ℝ ∞ (fun x : Fin 2 → ℝ => x 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff
  fin_cases i
  · change ContDiff ℝ ∞ (fun x : Fin 2 → ℝ => x 0 ^ 2 - x 1 ^ 4)
    exact (hp0.pow 2).sub (hp1.pow 4)
  · change ContDiff ℝ ∞ (fun x : Fin 2 → ℝ => x 0 - x 1 ^ 2)
    exact hp0.sub (hp1.pow 2)

private lemma cexP_taylor :
    ∀ i, OMA.S_mo_509270.TaylorTruncation 2 (fun x => cexF x i) (cexP i) := by
  intro i
  fin_cases i
  · refine ⟨?_, ?_⟩
    · calc
        (cexP 0).totalDegree = (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree := rfl
        _ ≤ 2 * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ).totalDegree :=
            MvPolynomial.totalDegree_pow _ _
        _ = 2 * 1 := by rw [MvPolynomial.totalDegree_X]
        _ = 2 := by norm_num
    · rw [Asymptotics.isBigO_iff]
      refine ⟨1, Filter.eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) fun x hx => ?_⟩
      dsimp only
      have hnorm : ‖x‖ < 1 := by simpa using hx
      have hx1 : |x 1| ≤ ‖x‖ := norm_le_pi_norm x 1
      have hev : cexF x 0 - (cexP 0).eval x = -(x 1 ^ 4) := by
        simp [cexF, cexP]
      change ‖cexF x 0 - (cexP 0).eval x‖ ≤ 1 * ‖‖x‖ ^ (2 + 1)‖
      rw [hev, Real.norm_eq_abs, abs_neg, abs_pow, one_mul,
        Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) 3)]
      have h1 : |x 1| ≤ 1 := hx1.trans hnorm.le
      calc
        |x 1| ^ 4 = |x 1| * |x 1| ^ 3 := by ring
        _ ≤ 1 * |x 1| ^ 3 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (abs_nonneg _) 3)
        _ = |x 1| ^ 3 := one_mul _
        _ ≤ ‖x‖ ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hx1 3
  · refine ⟨?_, ?_⟩
    · have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by
        rw [MvPolynomial.totalDegree_X]
        norm_num
      have h1 : (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by
        refine (MvPolynomial.totalDegree_pow _ _).trans ?_
        rw [MvPolynomial.totalDegree_X]
      exact (MvPolynomial.totalDegree_sub _ _).trans (max_le h0 h1)
    · change (fun x : Fin 2 → ℝ => cexF x 1 - (cexP 1).eval x) =O[𝓝 0] fun x => ‖x‖ ^ (2 + 1)
      have hev : (fun x : Fin 2 → ℝ => cexF x 1 - (cexP 1).eval x) = 0 := by
        ext x
        simp [cexF, cexP]
      rw [hev]
      exact Asymptotics.isBigO_zero _ _

private lemma cexP_krull :
    ringKrullDim (MvPolynomial (Fin 2) ℝ ⧸ Ideal.span (Set.range cexP)) ≤
      ((2 - 2 : ℕ) : WithBot ℕ∞) := by
  let R := MvPolynomial (Fin 2) ℝ
  let I : Ideal R := Ideal.span (Set.range cexP)
  have hmem0 : MvPolynomial.X 0 ^ 2 ∈ I :=
    Ideal.subset_span ⟨0, rfl⟩
  have hmem1 : MvPolynomial.X 0 - MvPolynomial.X 1 ^ 2 ∈ I :=
    Ideal.subset_span ⟨1, rfl⟩
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ I := htop ▸ Submodule.mem_top
    have hle : I ≤ RingHom.ker (MvPolynomial.eval (0 : Fin 2 → ℝ)) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · change (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℝ).eval 0 = 0
        rw [map_pow, MvPolynomial.eval_X]
        norm_num
      · change (MvPolynomial.X 0 - MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℝ).eval 0 = 0
        rw [map_sub, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_X]
        norm_num
    have h0 : (1 : ℝ) = 0 := by
      have := hle h1
      simp at this
    norm_num at h0
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_ne_top
  let M₀ : Ideal R := Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}
  have hsub_M₀ : ∀ h : R, h - MvPolynomial.C (h.eval 0) ∈ M₀ := by
    intro h
    induction h using MvPolynomial.induction_on with
    | C a =>
      simp
    | add p q hp hq =>
      have heq : (p + q) - MvPolynomial.C ((p + q).eval 0) =
          (p - MvPolynomial.C (p.eval 0)) + (q - MvPolynomial.C (q.eval 0)) := by
        simp only [map_add]
        ring
      rw [heq]
      exact M₀.add_mem hp hq
    | mul_X p i _ =>
      have heval : (p * MvPolynomial.X i).eval 0 = 0 := by simp
      rw [heval, map_zero, sub_zero]
      have hXi : MvPolynomial.X i ∈ M₀ := by
        fin_cases i
        · exact Ideal.subset_span (by simp)
        · exact Ideal.subset_span (by simp)
      exact M₀.mul_mem_left p hXi
  have hprime_eq : ∀ P : PrimeSpectrum (R ⧸ I),
      Ideal.comap (Ideal.Quotient.mk I) P.asIdeal = M₀ := by
    intro P
    let M := Ideal.comap (Ideal.Quotient.mk I) P.asIdeal
    have hM_prime : M.IsPrime := P.isPrime.comap _
    have hIM : I ≤ M := fun x hx => by
      change Ideal.Quotient.mk I x ∈ P.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact P.asIdeal.zero_mem
    have hX0 : MvPolynomial.X 0 ∈ M := hM_prime.mem_of_pow_mem 2 (hIM hmem0)
    have hX1sq : MvPolynomial.X 1 ^ 2 ∈ M := by
      have hsub := M.sub_mem hX0 (hIM hmem1)
      have heq : (MvPolynomial.X 0 : R) - (MvPolynomial.X 0 - MvPolynomial.X 1 ^ 2) =
          MvPolynomial.X 1 ^ 2 := by ring
      rwa [heq] at hsub
    have hX1 : MvPolynomial.X 1 ∈ M := hM_prime.mem_of_pow_mem 2 hX1sq
    have hM0_le : M₀ ≤ M := by
      rw [Ideal.span_le]
      rintro x (rfl | rfl)
      · exact hX0
      · exact hX1
    refine le_antisymm ?_ hM0_le
    intro g hg
    have hg_diff : g - MvPolynomial.C (g.eval 0) ∈ M := hM0_le (hsub_M₀ g)
    have hC : MvPolynomial.C (g.eval 0) ∈ M := by
      have h := M.sub_mem hg hg_diff
      simpa using h
    have hev0 : g.eval 0 = 0 := by
      by_contra hne
      have h1 : (1 : R) ∈ M := by
        have hmul := M.mul_mem_left (MvPolynomial.C (g.eval 0)⁻¹) hC
        rw [← map_mul, inv_mul_cancel₀ hne, map_one] at hmul
        exact hmul
      exact hM_prime.ne_top (Ideal.eq_top_of_isUnit_mem M h1 isUnit_one)
    have hres := hsub_M₀ g
    rw [hev0, map_zero, sub_zero] at hres
    exact hres
  have hsub : Subsingleton (PrimeSpectrum (R ⧸ I)) := by
    refine ⟨fun P Q => ?_⟩
    have heq : Ideal.comap (Ideal.Quotient.mk I) P.asIdeal =
        Ideal.comap (Ideal.Quotient.mk I) Q.asIdeal := by
      rw [hprime_eq P, hprime_eq Q]
    exact PrimeSpectrum.ext (Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective heq)
  rw [ringKrullDim, Order.krullDim]
  refine iSup_le fun p => ?_
  by_cases hlen : p.length = 0
  · simp [hlen]
  · exfalso
    have hlt : p.toFun ⟨0, Nat.succ_pos _⟩ < p.toFun ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero hlen)⟩ :=
      p.step ⟨0, Nat.pos_of_ne_zero hlen⟩
    exact hlt.ne (Subsingleton.elim _ _)

private lemma smoothPiece_zero_countable {n : ℕ} {s : Set (Fin n → ℝ)}
    (hs : OMA.S_mo_509270.SmoothPiece 0 s) : s.Countable := by
  rcases hs with ⟨c, _, _⟩
  have hiso : ∀ y : s, IsOpen ({y} : Set s) := by
    intro y
    let φ := c.chartAt y
    have hsrc : φ.source = {y} := by
      ext y'
      constructor
      · intro hy'
        rw [Set.mem_singleton_iff]
        have hy : y ∈ φ.source := c.mem_chart_source y
        exact φ.injOn hy' hy (Subsingleton.elim (φ y') (φ y))
      · intro hy'
        rw [Set.mem_singleton_iff] at hy'
        rw [hy']
        exact c.mem_chart_source y
    rw [← hsrc]
    exact φ.open_source
  obtain ⟨B, hB_count, -, hB_basis⟩ := TopologicalSpace.exists_countable_basis (Fin n → ℝ)
  have hpick : ∀ y : s, ∃ b ∈ B, (y : Fin n → ℝ) ∈ b ∧ ∀ y' : s, (y' : Fin n → ℝ) ∈ b → y' = y := by
    intro y
    have hy_open : IsOpen ({y} : Set s) := hiso y
    rw [isOpen_induced_iff] at hy_open
    rcases hy_open with ⟨V, hV_open, hVs⟩
    have hyV : (y : Fin n → ℝ) ∈ V := by
      change y ∈ Subtype.val ⁻¹' V
      rw [hVs]
      exact Set.mem_singleton y
    obtain ⟨b, hbB, hyb, hbV⟩ := hB_basis.isOpen_iff.mp hV_open (y : Fin n → ℝ) hyV
    refine ⟨b, hbB, hyb, fun y' hy'b => ?_⟩
    have hy'V : y' ∈ Subtype.val ⁻¹' V := hbV hy'b
    rw [hVs, Set.mem_singleton_iff] at hy'V
    exact hy'V
  classical
  let pick : s → B := fun y => ⟨Classical.choose (hpick y), (Classical.choose_spec (hpick y)).1⟩
  have hpick_inj : Function.Injective pick := by
    intro y₁ y₂ heq
    have hspec1 := Classical.choose_spec (hpick y₁)
    have hspec2 := Classical.choose_spec (hpick y₂)
    have hb_eq : Classical.choose (hpick y₁) = Classical.choose (hpick y₂) := congrArg Subtype.val heq
    have hy2b1 : (y₂ : Fin n → ℝ) ∈ Classical.choose (hpick y₁) := hb_eq ▸ hspec2.2.1
    exact (hspec1.2.2 y₂ hy2b1).symm
  have : Countable B := hB_count.to_subtype
  have : Countable s := hpick_inj.countable
  exact Set.to_countable s

private lemma countablyManyPieces_zero_countable {n : ℕ} {s : Set (Fin n → ℝ)}
    (hs : OMA.S_mo_509270.CountablyManyPieces 0 s) : s.Countable := by
  rcases hs with ⟨pieces, dims, rfl, hpieces⟩
  refine Set.countable_iUnion fun i => ?_
  rcases hpieces i with ⟨hdim, hsp⟩
  have hd0 : dims i = 0 := Nat.eq_zero_of_le_zero hdim
  rw [hd0] at hsp
  exact smoothPiece_zero_countable hsp

end OMA.P_mo_509270

/-- Disproof of MO 509270 via the polynomial map `(x, y) ↦ (x^2 - y^4, x - y^2)` whose
degree-2 Taylor truncation `(x^2, x - y^2)` generates a Krull-dimension-0 ideal while its zero
set contains the 1-dimensional parabola `x = y^2`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509270.main) := by
  intro hmain
  obtain ⟨U, hU_open, h0U, hpieces⟩ :=
    hmain 2 2 2 OMA.P_mo_509270.cexF OMA.P_mo_509270.cexP le_rfl (by norm_num)
      OMA.P_mo_509270.cexF_smooth OMA.P_mo_509270.cexP_taylor OMA.P_mo_509270.cexP_krull
  have hcount : ({x | OMA.P_mo_509270.cexF x = 0} ∩ U).Countable :=
    OMA.P_mo_509270.countablyManyPieces_zero_countable (by simpa using hpieces)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  let r : ℝ := min (δ / 2) (1 / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (by norm_num)
  have hr_δ : r ≤ δ / 2 := min_le_left _ _
  have hr_half : r ≤ 1 / 2 := min_le_right _ _
  let γ : ℝ → Fin 2 → ℝ := fun t => ![t ^ 2, t]
  have hγ_inj : Function.Injective γ := fun t₁ t₂ h => by
    have := congrFun h 1
    simpa [γ] using this
  let emb : ℝ → ℝ := fun x => r / 2 + (r / Real.pi) * Real.arctan x
  have hemb_inj : Function.Injective emb := by
    intro x₁ x₂ h
    dsimp only [emb] at h
    have hmul : (r / Real.pi) * Real.arctan x₁ = (r / Real.pi) * Real.arctan x₂ := by linarith
    have hpi : r / Real.pi ≠ 0 := div_ne_zero hr_pos.ne' Real.pi_ne_zero
    exact Real.arctan_strictMono.injective (mul_left_cancel₀ hpi hmul)
  have hsub : Set.range (fun x : ℝ => γ (emb x)) ⊆ {x | OMA.P_mo_509270.cexF x = 0} ∩ U := by
    rintro _ ⟨x, rfl⟩
    have harctan1 : -(Real.pi / 2) < Real.arctan x := Real.neg_pi_div_two_lt_arctan x
    have harctan2 : Real.arctan x < Real.pi / 2 := Real.arctan_lt_pi_div_two x
    have hemb_pos : 0 < emb x := by
      dsimp only [emb]
      have hmul : -(r / 2) < (r / Real.pi) * Real.arctan x := by
        have h1 : (r / Real.pi) * (-(Real.pi / 2)) < (r / Real.pi) * Real.arctan x :=
          mul_lt_mul_of_pos_left harctan1 (div_pos hr_pos Real.pi_pos)
        have h2 : (r / Real.pi) * (-(Real.pi / 2)) = -(r / 2) := by
          field_simp [Real.pi_ne_zero]
        linarith
      linarith
    have hemb_lt : emb x < r := by
      dsimp only [emb]
      have hmul : (r / Real.pi) * Real.arctan x < r / 2 := by
        have h1 : (r / Real.pi) * Real.arctan x < (r / Real.pi) * (Real.pi / 2) :=
          mul_lt_mul_of_pos_left harctan2 (div_pos hr_pos Real.pi_pos)
        have h2 : (r / Real.pi) * (Real.pi / 2) = r / 2 := by
          field_simp [Real.pi_ne_zero]
        linarith
      linarith
    refine ⟨?_, hball ?_⟩
    · ext i
      fin_cases i <;> simp [OMA.P_mo_509270.cexF, γ]
      ring
    · rw [Metric.mem_ball, dist_zero_right]
      have hle_r : ‖γ (emb x)‖ ≤ r := by
        rw [Pi.norm_def]
        have hcoe : ∀ a b : NNReal, (a : ℝ) ≤ (b : ℝ) → a ≤ b := fun _ _ h => h
        have hr_le_coe : (Finset.univ.sup fun i => ‖γ (emb x) i‖₊) ≤ (⟨r, hr_pos.le⟩ : NNReal) := by
          refine Finset.sup_le fun i _ => hcoe _ _ ?_
          fin_cases i
          · change ‖emb x ^ 2‖ ≤ r
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have hsq : emb x ^ 2 < r ^ 2 := sq_lt_sq' (by linarith) hemb_lt
            have hr1 : r ^ 2 ≤ r := by nlinarith
            linarith
          · change ‖emb x‖ ≤ r
            rw [Real.norm_of_nonneg hemb_pos.le]
            exact hemb_lt.le
        exact NNReal.coe_le_coe.mpr hr_le_coe
      linarith
  have hcomp_inj : Function.Injective (fun x : ℝ => γ (emb x)) := hγ_inj.comp hemb_inj
  have hrange_count : (Set.range (fun x : ℝ => γ (emb x))).Countable := hcount.mono hsub
  let g : ℝ → Set.range (fun x : ℝ => γ (emb x)) := fun x => ⟨γ (emb x), Set.mem_range_self x⟩
  have hg_inj : Function.Injective g := fun x₁ x₂ h => hcomp_inj (congrArg Subtype.val h)
  have : Countable (Set.range (fun x : ℝ => γ (emb x))) := hrange_count.to_subtype
  exact not_countable hg_inj.countable
