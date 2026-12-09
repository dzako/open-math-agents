import OMAStatements.S_arxiv_2504_01151
import Mathlib

namespace OMA.S_arxiv_2504_01151

private noncomputable def northPole : S2 :=
  ⟨WithLp.equiv 2 (Fin 3 → ℝ) |>.symm ![0, 0, 1], by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]⟩

private noncomputable def southPole : S2 := -northPole

private noncomputable def eqPt : S2 :=
  ⟨WithLp.equiv 2 (Fin 3 → ℝ) |>.symm ![1, 0, 0], by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]⟩

private lemma north_ne_south : northPole ≠ southPole :=
  ne_neg_of_mem_unit_sphere ℝ northPole

private lemma eqPt_ne_north : eqPt ≠ northPole := by
  intro h
  have := congrArg (fun p : S2 => p.1 0) h
  simp [eqPt, northPole] at this

private lemma eqPt_ne_south : eqPt ≠ southPole := by
  intro h
  have := congrArg (fun p : S2 => p.1 0) h
  simp [eqPt, southPole, northPole] at this

private lemma exp_surjective (z : Circle) : ∃ t : ℝ, Circle.exp t = z := by
  refine ⟨Complex.arg (z : ℂ), ?_⟩
  apply Subtype.ext
  have hnorm : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
  have h1 := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  rw [hnorm] at h1
  simp at h1
  exact h1

private lemma main_proof : ∀ f : C(S2, Circle),
    ∃ phase : C(S2, ℝ), ∀ x, f x = Circle.exp (2 * Real.pi * phase x) := by
  intro f
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨by simp⟩
  let eN : OpenPartialHomeomorph S2 (EuclideanSpace ℝ (Fin 2)) := stereographic' 2 northPole
  let eS : OpenPartialHomeomorph S2 (EuclideanSpace ℝ (Fin 2)) := stereographic' 2 southPole
  have heN_symm_cont : Continuous eN.symm :=
    continuousOn_univ.mp (by simpa [eN] using eN.continuousOn_symm)
  have heS_symm_cont : Continuous eS.symm :=
    continuousOn_univ.mp (by simpa [eS] using eS.continuousOn_symm)
  let fN : C(EuclideanSpace ℝ (Fin 2), Circle) := f.comp ⟨eN.symm, heN_symm_cont⟩
  let fS : C(EuclideanSpace ℝ (Fin 2), Circle) := f.comp ⟨eS.symm, heS_symm_cont⟩
  obtain ⟨t0, ht0⟩ := exp_surjective (f eqPt)
  have heq_srcN : eqPt ∈ eN.source := by simp [eN, eqPt_ne_north]
  have heq_srcS : eqPt ∈ eS.source := by simp [eS, eqPt_ne_south]
  have hfN_eq : Circle.exp t0 = fN (eN eqPt) := by
    simp only [fN, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [eN.left_inv heq_srcN, ht0]
  have hfS_eq : Circle.exp t0 = fS (eS eqPt) := by
    simp only [fS, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [eS.left_inv heq_srcS, ht0]
  obtain ⟨FN, ⟨hFN0, hFN_lift⟩, _⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts fN (eN eqPt) t0 hfN_eq
  obtain ⟨FS, ⟨hFS0, hFS_lift⟩, _⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts fS (eS eqPt) t0 hfS_eq
  have hFN_exp : ∀ x : S2, x ≠ northPole → Circle.exp (FN (eN x)) = f x := by
    intro x hx
    have hsrc : x ∈ eN.source := by simp [eN, hx]
    have h1 := congr_fun hFN_lift (eN x)
    simp only [Function.comp_apply, fN, ContinuousMap.comp_apply, ContinuousMap.coe_mk] at h1
    rw [eN.left_inv hsrc] at h1
    exact h1
  have hFS_exp : ∀ x : S2, x ≠ southPole → Circle.exp (FS (eS x)) = f x := by
    intro x hx
    have hsrc : x ∈ eS.source := by simp [eS, hx]
    have h1 := congr_fun hFS_lift (eS x)
    simp only [Function.comp_apply, fS, ContinuousMap.comp_apply, ContinuousMap.coe_mk] at h1
    rw [eS.left_inv hsrc] at h1
    exact h1
  have hagree : ∀ x : S2, x ≠ northPole → x ≠ southPole → FN (eN x) = FS (eS x) := by
    let pS : EuclideanSpace ℝ (Fin 2) := eN southPole
    let V : Set (EuclideanSpace ℝ (Fin 2)) := {pS}ᶜ
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num
    have hV_conn : IsConnected V := isConnected_compl_singleton_of_one_lt_rank hrank pS
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun w =>
      (FN w - FS (eS (eN.symm w))) / (2 * Real.pi)
    have hmaps : ∀ w ∈ V, eN.symm w ∈ eS.source := by
      intro w hw
      simp only [eS, stereographic'_source, Set.mem_compl_iff, Set.mem_singleton_iff]
      intro hEq
      apply hw
      change w = eN southPole
      rw [← hEq, eN.right_inv (by simp [eN])]
    have hh_cont : ContinuousOn h V := by
      have h1 : ContinuousOn (fun w => FN w) V := FN.continuous.continuousOn
      have h2 : ContinuousOn (fun w => FS (eS (eN.symm w))) V := by
        refine FS.continuous.comp_continuousOn ?_
        exact eS.continuousOn.comp heN_symm_cont.continuousOn hmaps
      exact (h1.sub h2).div_const (2 * Real.pi)
    have himg_conn : IsPreconnected (h '' V) := hV_conn.isPreconnected.image h hh_cont
    have h_int : ∀ w ∈ V, ∃ k : ℤ, h w = k := by
      intro w hw
      have hsrcS : eN.symm w ∈ eS.source := hmaps w hw
      have hneS : eN.symm w ≠ southPole := by simpa [eS] using hsrcS
      have hneN : eN.symm w ≠ northPole := by
        have hmem : eN.symm w ∈ eN.source := eN.map_target (by simp [eN])
        simpa [eN] using hmem
      have h_exp1 : Circle.exp (FN w) = f (eN.symm w) := by
        have h1 := congr_fun hFN_lift w
        simpa [fN] using h1
      have h_exp2 : Circle.exp (FS (eS (eN.symm w))) = f (eN.symm w) :=
        hFS_exp (eN.symm w) hneS
      have heq_exp : Complex.exp ((FN w : ℂ) * Complex.I) =
          Complex.exp ((FS (eS (eN.symm w)) : ℂ) * Complex.I) := by
        have := congrArg Subtype.val (h_exp1.trans h_exp2.symm)
        simpa [Circle.coe_exp] using this
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq_exp
      refine ⟨k, ?_⟩
      have hk_re : FN w = FS (eS (eN.symm w)) + k * (2 * Real.pi) := by
        have him := congrArg Complex.im hk
        simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, sub_zero, Complex.add_im,
          Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
        linarith
      dsimp [h]
      rw [hk_re]
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      field_simp [hpi]
      ring
    have heq_in_V : eN eqPt ∈ V := by
      intro hEq
      have h1 : eqPt = southPole := by
        have hsrcS : southPole ∈ eN.source := by simp [eN, north_ne_south.symm]
        have := congrArg eN.symm hEq
        rwa [eN.left_inv heq_srcN, eN.left_inv hsrcS] at this
      exact eqPt_ne_south h1
    have hh_eqPt : h (eN eqPt) = 0 := by
      dsimp [h]
      rw [eN.left_inv heq_srcN, hFN0, hFS0, sub_self, zero_div]
    have h0_mem : (0 : ℝ) ∈ h '' V := ⟨eN eqPt, heq_in_V, hh_eqPt⟩
    intro x hxN hxS
    have hsrcN : x ∈ eN.source := by simp [eN, hxN]
    have hx_in_V : eN x ∈ V := by
      intro hEq
      have hsrcS : southPole ∈ eN.source := by simp [eN, north_ne_south.symm]
      have := congrArg eN.symm hEq
      rw [eN.left_inv hsrcN, eN.left_inv hsrcS] at this
      exact hxS this
    have hx_mem : h (eN x) ∈ h '' V := ⟨eN x, hx_in_V, rfl⟩
    obtain ⟨k, hk⟩ := h_int (eN x) hx_in_V
    have hk0 : k = 0 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have hle : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        have hhalf : (-1 / 2 : ℝ) ∈ Set.Icc (h (eN x)) 0 := ⟨by linarith, by norm_num⟩
        have hmem := himg_conn.Icc_subset hx_mem h0_mem hhalf
        obtain ⟨w, hwV, hwhalf⟩ := hmem
        obtain ⟨m, hm⟩ := h_int w hwV
        have hm_eq : (m : ℝ) = -1 / 2 := hm.symm.trans hwhalf
        have h2m_r : ((2 * m : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
        have h2m : (2 * m : ℤ) = -1 := by exact_mod_cast h2m_r
        omega
      · have hge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
        have hhalf : (1 / 2 : ℝ) ∈ Set.Icc 0 (h (eN x)) := ⟨by norm_num, by linarith⟩
        have hmem := himg_conn.Icc_subset h0_mem hx_mem hhalf
        obtain ⟨w, hwV, hwhalf⟩ := hmem
        obtain ⟨m, hm⟩ := h_int w hwV
        have hm_eq : (m : ℝ) = 1 / 2 := hm.symm.trans hwhalf
        have h2m_r : ((2 * m : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
        have h2m : (2 * m : ℤ) = 1 := by exact_mod_cast h2m_r
        omega
    have hh0 : h (eN x) = 0 := by rw [hk, hk0]; simp
    dsimp [h] at hh0
    rw [eN.left_inv hsrcN] at hh0
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    have hsub0 : FN (eN x) - FS (eS x) = 0 := (div_eq_zero_iff.mp hh0).resolve_right hpi
    linarith
  let φ : S2 → ℝ := fun x => if x = northPole then FS (eS x) else FN (eN x)
  have hφ_cont : Continuous φ := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hxN : x = northPole
    · subst hxN
      have hopen : IsOpen eS.source := eS.open_source
      have hmem : northPole ∈ eS.source := by simp [eS, north_ne_south]
      have hcont_at : ContinuousAt (fun y => FS (eS y)) northPole :=
        (FS.continuous.comp_continuousOn eS.continuousOn).continuousAt (hopen.mem_nhds hmem)
      refine hcont_at.congr ?_
      filter_upwards [hopen.mem_nhds hmem] with y hy
      have hyS : y ≠ southPole := by simpa [eS] using hy
      dsimp [φ]
      split_ifs with hyN
      · rfl
      · exact (hagree y hyN hyS).symm
    · have hopen : IsOpen eN.source := eN.open_source
      have hmem : x ∈ eN.source := by simp [eN, hxN]
      have hcont_at : ContinuousAt (fun y => FN (eN y)) x :=
        (FN.continuous.comp_continuousOn eN.continuousOn).continuousAt (hopen.mem_nhds hmem)
      refine hcont_at.congr ?_
      filter_upwards [hopen.mem_nhds hmem] with y hy
      have hyN : y ≠ northPole := by simpa [eN] using hy
      simp [φ, hyN]
  refine ⟨⟨fun x => φ x / (2 * Real.pi), hφ_cont.div_const (2 * Real.pi)⟩, fun x => ?_⟩
  simp only [ContinuousMap.coe_mk]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hpi]
  dsimp [φ]
  split_ifs with hxN
  · subst hxN
    exact (hFS_exp northPole north_ne_south).symm
  · exact (hFN_exp x hxN).symm

end OMA.S_arxiv_2504_01151

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_01151.main := OMA.S_arxiv_2504_01151.main_proof
