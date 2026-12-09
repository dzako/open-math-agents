import OMAStatements.S_mo_407923
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Proof of mo-407923

We prove the Hilbert-space energy increment bound for any real inner product space `E`,
dictionary `A ⊆ E` with `‖a‖ ≤ 1`, target `f : E`, and threshold `ε > 0`.

Call `k : ℕ` achievable if there exist a finite subset `S ⊆ A` of cardinality `k` and a vector
`g ∈ Submodule.span ℝ (S : Set E)` such that `f - g` is orthogonal to `Submodule.span ℝ (S : Set E)`
and `(k : ℝ) * ε ^ 2 ≤ ‖g‖ ^ 2`. By Pythagoras, `‖f‖ ^ 2 = ‖g‖ ^ 2 + ‖f - g‖ ^ 2 ≥ k * ε ^ 2`, so
every achievable `k` satisfies `k ≤ ⌈(‖f‖ / ε) ^ 2⌉₊`. Since `0` is achievable (`S = ∅`, `g = 0`),
we take the largest achievable `k ≤ ⌈(‖f‖ / ε) ^ 2⌉₊` via `Nat.findGreatest`.

If some `a ∈ A` had `|inner ℝ (f - g) a| > ε`, then `a ∉ S`, and projecting `f` onto the
finite-dimensional subspace `Submodule.span ℝ (insert a S : Set E)` yields `g'` with
`‖g'‖ ^ 2 > ‖g‖ ^ 2 + ε ^ 2 ≥ (k + 1) * ε ^ 2`, contradicting maximality of `k`.
-/

private lemma norm_sq_eq_add_sub_sq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (h : inner ℝ (x - y) y = 0) :
    ‖x‖ ^ 2 = ‖y‖ ^ 2 + ‖x - y‖ ^ 2 := by
  have h1 : ‖y + (x - y)‖ ^ 2 = ‖y‖ ^ 2 + ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_comm, h, mul_zero, add_zero]
  simpa [add_sub_cancel] using h1

theorem OMA.solution : type_of% @OMA.S_mo_407923.main := by
  intro E _ _ A f ε hA hε
  classical
  let N : ℕ := ⌈(‖f‖ / ε) ^ 2⌉₊
  let P : ℕ → Prop := fun k =>
    ∃ (S : Finset E) (g : E),
      (↑S : Set E) ⊆ A ∧ S.card = k ∧
      g ∈ Submodule.span ℝ (S : Set E) ∧
      (∀ v ∈ Submodule.span ℝ (S : Set E), inner ℝ (f - g) v = 0) ∧
      (k : ℝ) * ε ^ 2 ≤ ‖g‖ ^ 2
  have hP0 : P 0 := by
    refine ⟨∅, 0, by simp, rfl, Submodule.zero_mem _, ?_, by simp⟩
    intro v hv
    simp only [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot] at hv
    simp [hv]
  have hbound : ∀ k, P k → k ≤ N := by
    rintro k ⟨S, g, -, -, hgW, horth, hkg⟩
    have hpyth : ‖f‖ ^ 2 = ‖g‖ ^ 2 + ‖f - g‖ ^ 2 :=
      norm_sq_eq_add_sub_sq f g (horth g hgW)
    have hgf : ‖g‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      have : 0 ≤ ‖f - g‖ ^ 2 := sq_nonneg _
      linarith
    have hkf : (k : ℝ) * ε ^ 2 ≤ ‖f‖ ^ 2 := le_trans hkg hgf
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    have hk_div : (k : ℝ) ≤ (‖f‖ / ε) ^ 2 := by
      rw [div_pow, le_div_iff₀ hε2]
      exact hkf
    exact Nat.cast_le.mp (le_trans hk_div (Nat.le_ceil _))
  let k : ℕ := Nat.findGreatest P N
  have hk_le : k ≤ N := Nat.findGreatest_le N
  have hPk : P k := Nat.findGreatest_spec (Nat.zero_le N) hP0
  rcases hPk with ⟨S, g, hSA, hScard, hgW, horth, hkg⟩
  have hpyth : ‖f‖ ^ 2 = ‖g‖ ^ 2 + ‖f - g‖ ^ 2 :=
    norm_sq_eq_add_sub_sq f g (horth g hgW)
  refine ⟨S, g, hSA, hScard ▸ hk_le, hgW, horth, ?_, hpyth⟩
  intro a ha
  by_contra hle
  have hlt : ε < |inner ℝ (f - g) a| := lt_of_not_ge hle
  have ha_not_mem : a ∉ S := by
    intro haS
    have haW : a ∈ Submodule.span ℝ (S : Set E) := Submodule.subset_span haS
    have hzero : inner ℝ (f - g) a = 0 := horth a haW
    rw [hzero, abs_zero] at hlt
    linarith
  let W : Submodule ℝ E := Submodule.span ℝ (S : Set E)
  let S' : Finset E := insert a S
  let W' : Submodule ℝ E := Submodule.span ℝ (S' : Set E)
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ S.finite_toSet
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  have : FiniteDimensional ℝ W' := FiniteDimensional.span_of_finite ℝ S'.finite_toSet
  have : CompleteSpace W' := FiniteDimensional.complete ℝ W'
  let a_par : E := W.starProjection a
  let a_perp : E := a - a_par
  have ha_par_mem : a_par ∈ W := W.starProjection_apply_mem a
  have ha_perp_orth : inner ℝ a_perp a_par = 0 :=
    W.starProjection_inner_eq_zero a a_par ha_par_mem
  have ha_pyth : ‖a‖ ^ 2 = ‖a_par‖ ^ 2 + ‖a_perp‖ ^ 2 :=
    norm_sq_eq_add_sub_sq a a_par ha_perp_orth
  have ha_perp_norm_sq_le : ‖a_perp‖ ^ 2 ≤ 1 := by
    have h1 : ‖a‖ ^ 2 ≤ 1 := by
      have ha1 : ‖a‖ ≤ 1 := hA a ha
      nlinarith [norm_nonneg a]
    have h2 : 0 ≤ ‖a_par‖ ^ 2 := sq_nonneg _
    linarith
  have hinner_eq : inner ℝ (f - g) a_perp = inner ℝ (f - g) a := by
    simp only [a_perp, inner_sub_right, horth a_par ha_par_mem, sub_zero]
  have ha_perp_ne : a_perp ≠ 0 := by
    intro h0
    rw [h0, inner_zero_right] at hinner_eq
    rw [← hinner_eq, abs_zero] at hlt
    linarith
  have ha_perp_sq_pos : 0 < ‖a_perp‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha_perp_ne)
  have hinc_gt : ε ^ 2 < (inner ℝ (f - g) a_perp) ^ 2 / ‖a_perp‖ ^ 2 := by
    rw [lt_div_iff₀ ha_perp_sq_pos]
    have hsq_lt : ε ^ 2 < (inner ℝ (f - g) a_perp) ^ 2 := by
      have h1 : ε < |inner ℝ (f - g) a_perp| := by rwa [hinner_eq]
      have h2 : ε ^ 2 < |inner ℝ (f - g) a_perp| ^ 2 := by nlinarith [abs_nonneg (inner ℝ (f - g) a_perp)]
      simpa [sq_abs] using h2
    have hε2_nonneg : 0 ≤ ε ^ 2 := sq_nonneg _
    nlinarith
  let t : ℝ := inner ℝ (f - g) a_perp / ‖a_perp‖ ^ 2
  let g₁ : E := g + t • a_perp
  have hWW' : W ≤ W' := Submodule.span_mono (by
    intro x hx
    exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx)))
  have hg₁_mem : g₁ ∈ W' := by
    have ha_mem' : a ∈ W' := Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self a S))
    have ha_perp_mem' : a_perp ∈ W' := W'.sub_mem ha_mem' (hWW' ha_par_mem)
    exact W'.add_mem (hWW' hgW) (W'.smul_mem t ha_perp_mem')
  have hfg₁ : ‖f - g₁‖ ^ 2 = ‖f - g‖ ^ 2 - (inner ℝ (f - g) a_perp) ^ 2 / ‖a_perp‖ ^ 2 := by
    have hsub : f - g₁ = (f - g) - t • a_perp := by
      simp only [g₁]
      abel
    rw [hsub, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hne : ‖a_perp‖ ^ 2 ≠ 0 := ne_of_gt ha_perp_sq_pos
    simp only [t]
    field_simp [hne]
    ring
  let g' : E := W'.starProjection f
  have hg'_mem : g' ∈ W' := W'.starProjection_apply_mem f
  have horth' : ∀ v ∈ W', inner ℝ (f - g') v = 0 := W'.starProjection_inner_eq_zero f
  have hmin : ‖f - g'‖ ^ 2 ≤ ‖f - g₁‖ ^ 2 := by
    have hdiff_mem : g' - g₁ ∈ W' := W'.sub_mem hg'_mem hg₁_mem
    have hsub_eq : (f - g₁) - (g' - g₁) = f - g' := by abel
    have hpyth_min : ‖f - g₁‖ ^ 2 = ‖g' - g₁‖ ^ 2 + ‖f - g'‖ ^ 2 := by
      have h0 : inner ℝ ((f - g₁) - (g' - g₁)) (g' - g₁) = 0 := by
        rw [hsub_eq]
        exact horth' (g' - g₁) hdiff_mem
      have h1 := norm_sq_eq_add_sub_sq (f - g₁) (g' - g₁) h0
      rwa [hsub_eq] at h1
    have hnn : 0 ≤ ‖g' - g₁‖ ^ 2 := sq_nonneg _
    linarith
  have hpyth' : ‖f‖ ^ 2 = ‖g'‖ ^ 2 + ‖f - g'‖ ^ 2 :=
    norm_sq_eq_add_sub_sq f g' (horth' g' hg'_mem)
  have hkg' : ((k + 1 : ℕ) : ℝ) * ε ^ 2 ≤ ‖g'‖ ^ 2 := by
    push_cast
    linarith
  have hPk1 : P (k + 1) := by
    refine ⟨S', g', ?_, ?_, hg'_mem, horth', hkg'⟩
    · intro x hx
      rw [Finset.coe_insert, Set.mem_insert_iff] at hx
      rcases hx with rfl | hx
      · exact ha
      · exact hSA hx
    · rw [Finset.card_insert_of_notMem ha_not_mem, hScard]
  have hk1_le : k + 1 ≤ N := hbound (k + 1) hPk1
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self k) hk1_le hPk1
