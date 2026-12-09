import OMAStatements.S_mo_495855

private lemma zero_of_abs_deriv_le_nonneg {g g' : ℝ → ℝ} {C : ℝ}
    (hg0 : g 0 = 0)
    (hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t)
    (hbound : ∀ t : ℝ, |g' t| ≤ C * |g t|) :
    ∀ t : ℝ, 0 ≤ t → g t = 0 := by
  let h : ℝ → ℝ := fun t => (g t) ^ 2 * Real.exp (-2 * C * t)
  have hderiv_h : ∀ t : ℝ,
      HasDerivAt h ((2 * g t * g' t - 2 * C * (g t) ^ 2) * Real.exp (-2 * C * t)) t := by
    intro t
    have h1 : HasDerivAt (fun s => (g s) ^ 2) (2 * g t * g' t) t := by
      have hm := (hderiv t).mul (hderiv t)
      have hfn : g * g = fun s => (g s) ^ 2 := by ext s; simp [Pi.mul_apply, sq]
      rw [hfn] at hm
      exact hm.congr_deriv (by ring)
    have h2 : HasDerivAt (fun s => Real.exp (-2 * C * s)) (Real.exp (-2 * C * t) * (-2 * C)) t := by
      have hlin : HasDerivAt (fun s => (-2 * C) * s) (-2 * C) t := by
        simpa using (hasDerivAt_id t).const_mul (-2 * C)
      exact hlin.exp
    have hm12 : HasDerivAt (fun s => (g s) ^ 2 * Real.exp (-2 * C * s))
        ((2 * g t * g' t - 2 * C * (g t) ^ 2) * Real.exp (-2 * C * t)) t :=
      (h1.mul h2).congr_deriv (by ring)
    exact hm12
  have hnonpos : ∀ t : ℝ, deriv h t ≤ 0 := by
    intro t
    rw [(hderiv_h t).deriv]
    have hmul : g t * g' t ≤ C * (g t) ^ 2 := by
      have h1 : g t * g' t ≤ |g t * g' t| := le_abs_self _
      have h2 : |g t * g' t| = |g t| * |g' t| := abs_mul _ _
      have h3 : |g t| * |g' t| ≤ |g t| * (C * |g t|) :=
        mul_le_mul_of_nonneg_left (hbound t) (abs_nonneg _)
      have h4 : |g t| * (C * |g t|) = C * (g t) ^ 2 := by
        rw [mul_left_comm, ← sq, sq_abs]
      linarith
    have hexp : 0 ≤ Real.exp (-2 * C * t) := (Real.exp_pos _).le
    have hcoeff : 2 * g t * g' t - 2 * C * (g t) ^ 2 ≤ 0 := by linarith
    exact mul_nonpos_of_nonpos_of_nonneg hcoeff hexp
  have hanti : Antitone h :=
    antitone_of_deriv_nonpos (fun t => (hderiv_h t).differentiableAt) hnonpos
  intro t ht
  have hle : h t ≤ h 0 := hanti ht
  have h0 : h 0 = 0 := by simp [h, hg0]
  have hnonneg : 0 ≤ h t := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hzero : h t = 0 := le_antisymm (hle.trans_eq h0) hnonneg
  rcases mul_eq_zero.mp hzero with hsq | hexp
  · exact sq_eq_zero_iff.mp hsq
  · exact absurd hexp (Real.exp_ne_zero _)

theorem OMA.solution : type_of% @OMA.S_mo_495855.main := by
  intro n F G x₀ hG hGx₀
  constructor
  · rintro ⟨x, hx0, hxd⟩ ⟨C, _, hC⟩
    refine ⟨x, ⟨hx0, hxd⟩, ?_⟩
    let g : ℝ → ℝ := fun t => G (x t)
    let g' : ℝ → ℝ := fun t => fderiv ℝ G (x t) (F (x t))
    have hg0 : g 0 = 0 := by simp [g, hx0, hGx₀]
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t =>
      (hG (x t)).hasFDerivAt.comp_hasDerivAt t (hxd t)
    have hg_bound : ∀ t : ℝ, |g' t| ≤ C * |g t| := by
      intro t
      simpa [g, g', Real.norm_eq_abs] using hC (x t)
    intro t
    rcases le_total 0 t with ht | ht
    · exact zero_of_abs_deriv_le_nonneg hg0 hg_deriv hg_bound t ht
    · let grev : ℝ → ℝ := fun s => g (-s)
      let grev' : ℝ → ℝ := fun s => -g' (-s)
      have hgrev0 : grev 0 = 0 := by simp [grev, hg0]
      have hgrev_deriv : ∀ s : ℝ, HasDerivAt grev (grev' s) s := by
        intro s
        have hneg : HasDerivAt (fun u : ℝ => -u) (-1) s := (hasDerivAt_id s).neg
        have hc : HasDerivAt (fun u => g (-u)) (grev' s) s :=
          ((hg_deriv (-s)).comp s hneg).congr_deriv (by ring)
        exact hc
      have hgrev_bound : ∀ s : ℝ, |grev' s| ≤ C * |grev s| := by
        intro s
        simpa [grev, grev', abs_neg] using hg_bound (-s)
      have hres := zero_of_abs_deriv_le_nonneg hgrev0 hgrev_deriv hgrev_bound (-t) (neg_nonneg.mpr ht)
      simpa [grev] using hres
  · intro hne ⟨x, ⟨hx0, hxd⟩, hxG⟩
    have hg_const : HasDerivAt (fun t => G (x t)) 0 0 := by
      have heq : (fun t => G (x t)) = fun _ => (0 : ℝ) := funext hxG
      rw [heq]
      exact hasDerivAt_const 0 0
    have hg_chain : HasDerivAt (fun t => G (x t)) (fderiv ℝ G (x 0) (F (x 0))) 0 :=
      (hG (x 0)).hasFDerivAt.comp_hasDerivAt 0 (hxd 0)
    have heq0 := hg_chain.unique hg_const
    rw [hx0] at heq0
    exact hne heq0
