import OMAStatements.S_mo_436091
import Mathlib

/-!
# Proof for MathOverflow 436091

Source: https://mathoverflow.net/questions/436091

For `n ≥ 2` and `k ≥ 2`, choose a nonzero continuous linear functional `L : E →L[ℝ] ℝ` on
`E = EuclideanSpace ℝ (Fin n)` vanishing on `x 0 - x 1` (by taking a linear combination of two
orthonormal basis duals) and a vector `v : E` with `L v ≠ 0`. Define `f y = ∏ m : Fin (k - 1),
(L y - a m)` where `a 0 = L (x 0)` and `a m = L (x (m + 1))` for `m ≥ 1`. Then `f` is smooth,
vanishes at all `k` points `x 0, …, x (k - 1)`, and is a product of `k - 1` affine functionals so
its `k`-th Fréchet derivative vanishes identically on `E`. Taking `M = 0` in the hypothesized
inequality forces `f = 0` on `K`, contradicting that along the line `z₀ + t • v` inside an open
ball `B(z₀, r) ⊆ interior K` the product `f (z₀ + t • v)` has only finitely many zeros.
-/

namespace OMA.P_mo_436091

private lemma iteratedFDeriv_affine_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (c : ℝ) :
    ∀ d : ℕ, ∀ z : E, iteratedFDeriv ℝ (d + 2) (fun y => L y - c) z = 0 := by
  have hfderiv : fderiv ℝ (fun y => L y - c) = fun _ => L := by
    ext y v
    simp [(L.hasFDerivAt.sub_const c).fderiv]
  intro d
  induction d with
  | zero =>
      intro z
      ext m
      rw [iteratedFDeriv_two_apply, hfderiv, fderiv_const_apply]
      simp
  | succ d ih =>
      intro z
      ext m
      rw [iteratedFDeriv_succ_apply_left]
      have hconst : iteratedFDeriv ℝ (d + 2) (fun y => L y - c) = fun _ => 0 := funext ih
      rw [hconst, fderiv_const_apply]
      simp

private lemma iteratedFDeriv_prod_affine_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : E →L[ℝ] ℝ) :
    ∀ (m : ℕ) (a : Fin m → ℝ) (r : ℕ), m < r →
      ∀ z : E, iteratedFDeriv ℝ r (fun y => ∏ j : Fin m, (L y - a j)) z = 0 := by
  intro m
  induction m with
  | zero =>
      intro a r hr z
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      have h :=
        congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := E) (by omega : r ≠ 0) (1 : ℝ)) z
      simpa using h
  | succ m ih =>
      intro a r hr z
      have h_eq : (fun y => ∏ j : Fin (m + 1), (L y - a j)) =
          fun y => (L y - a 0) * (∏ j : Fin m, (L y - a j.succ)) := by
        ext y
        exact Fin.prod_univ_succ (fun j => L y - a j)
      rw [h_eq]
      let h : E → ℝ := fun y => L y - a 0
      let F : E → ℝ := fun y => ∏ j : Fin m, (L y - a j.succ)
      have hh_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h := L.contDiff.sub contDiff_const
      have hF_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F :=
        contDiff_prod (fun j _ => L.contDiff.sub contDiff_const)
      have hle := norm_iteratedFDeriv_mul_le hh_cd hF_cd z (n := r) (WithTop.coe_le_coe.mpr le_top)
      have hsum0 :
          ∑ i ∈ Finset.range (r + 1),
            (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i h z‖ * ‖iteratedFDeriv ℝ (r - i) F z‖ = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        rcases lt_or_ge i 2 with hi2 | hi2
        · have hF0 : iteratedFDeriv ℝ (r - i) F z = 0 := ih (a ∘ Fin.succ) (r - i) (by omega) z
          simp [hF0]
        · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hi2
          have hh0 : iteratedFDeriv ℝ i h z = 0 := by
            rw [hd]
            exact iteratedFDeriv_affine_eq_zero L (a 0) d z
          simp [hh0]
      rw [hsum0] at hle
      exact norm_le_zero_iff.mp hle

theorem mo_436091_proof : type_of% @OMA.S_mo_436091.main := by
  intro n k hn hk x K _ _ hint _ ⟨C, hC⟩
  let E := EuclideanSpace ℝ (Fin n)
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hb : Orthonormal ℝ b := b.orthonormal
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let e₀ : E := b i₀
  let e₁ : E := b i₁
  let u : E := x ⟨0, by omega⟩ - x ⟨1, by omega⟩
  have h_exists_Lv : ∃ (L : E →L[ℝ] ℝ) (v : E), L u = 0 ∧ L v ≠ 0 := by
    by_cases h1 : @inner ℝ E _ e₁ u = 0
    · refine ⟨innerSL ℝ e₁, e₁, ?_, ?_⟩
      · simpa [innerSL_apply_apply] using h1
      · rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, hb.1 i₁]
        norm_num
    · let w : E := (@inner ℝ E _ e₁ u) • e₀ - (@inner ℝ E _ e₀ u) • e₁
      refine ⟨innerSL ℝ w, e₀, ?_, ?_⟩
      · rw [innerSL_apply_apply]
        simp only [w, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
        ring
      · have he00 : @inner ℝ E _ e₀ e₀ = 1 := by
          rw [real_inner_self_eq_norm_sq, hb.1 i₀]
          norm_num
        have he10 : @inner ℝ E _ e₁ e₀ = 0 := hb.2 hi01.symm
        rw [innerSL_apply_apply]
        simp only [w, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
          he00, he10, mul_one, mul_zero, sub_zero]
        exact h1
  obtain ⟨L, v, hLu, hLv⟩ := h_exists_Lv
  let a : Fin (k - 1) → ℝ := fun m =>
    if m.val = 0 then L (x ⟨0, by omega⟩) else L (x ⟨m.val + 1, by omega⟩)
  let f : E → ℝ := fun y => ∏ m : Fin (k - 1), (L y - a m)
  have hf_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f :=
    contDiff_prod fun m _ => L.contDiff.sub contDiff_const
  have hf_roots : ∀ i : Fin k, f (x i) = 0 := by
    intro i
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin (k - 1))) ?_
      simp [a, hi_eq]
    · by_cases hi1 : i.val = 1
      · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
        have hLx : L (x ⟨1, by omega⟩) = L (x ⟨0, by omega⟩) := by
          have hsub : L (x ⟨0, by omega⟩) - L (x ⟨1, by omega⟩) = 0 := by
            rw [← L.map_sub]
            exact hLu
          exact (sub_eq_zero.mp hsub).symm
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin (k - 1))) ?_
        simp [a, hi_eq, hLx]
      · have hi2 : 2 ≤ i.val := by omega
        let m : Fin (k - 1) := ⟨i.val - 1, by omega⟩
        refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
        have hm0 : m.val ≠ 0 := by
          dsimp [m]
          omega
        have hm1 : (⟨m.val + 1, by omega⟩ : Fin k) = i := by
          apply Fin.ext
          dsimp [m]
          omega
        simp [a, hm0, hm1]
  have hf_deriv : ∀ z ∈ K, ‖iteratedFDeriv ℝ k f z‖ ≤ 0 := by
    intro z _
    have h0 := iteratedFDeriv_prod_affine_eq_zero L (k - 1) a k (by omega) z
    simp [f, h0]
  obtain ⟨z₀, hz₀⟩ := hint
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior z₀ hz₀
  let roots : Finset ℝ := Finset.univ.image (fun m : Fin (k - 1) => (a m - L z₀) / L v)
  have h_inf : (Set.Ioo (0 : ℝ) (r / (‖v‖ + 1))).Infinite := Set.Ioo_infinite (by positivity)
  obtain ⟨t, ht_Ioo, ht_not⟩ := h_inf.exists_notMem_finset roots
  let y₀ : E := z₀ + t • v
  have hy₀_ball : y₀ ∈ Metric.ball z₀ r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have h_eq : y₀ - z₀ = t • v := by simp [y₀]
    rw [h_eq, norm_smul, Real.norm_of_nonneg ht_Ioo.1.le]
    calc
      t * ‖v‖ ≤ t * (‖v‖ + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht_Ioo.1.le
      _ < (r / (‖v‖ + 1)) * (‖v‖ + 1) := mul_lt_mul_of_pos_right ht_Ioo.2 (by positivity)
      _ = r := div_mul_cancel₀ r (by positivity)
  have hy₀_K : y₀ ∈ K := interior_subset (hr_ball hy₀_ball)
  have hfy₀_ne : f y₀ ≠ 0 := by
    dsimp [f]
    refine Finset.prod_ne_zero_iff.mpr fun m _ => ?_
    have hm_not : t ≠ (a m - L z₀) / L v := fun h =>
      ht_not (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, h.symm⟩)
    have hL_y0 : L y₀ = L z₀ + t * L v := by
      simp [y₀, L.map_add, L.map_smul, smul_eq_mul]
    rw [hL_y0]
    intro hzero
    apply hm_not
    field_simp [hLv]
    linarith
  have h_le := hC f hf_cd hf_roots 0 hf_deriv y₀ hy₀_K
  rw [mul_zero] at h_le
  exact hfy₀_ne (abs_nonpos_iff.mp h_le)

end OMA.P_mo_436091

open OMA.P_mo_436091

theorem OMA.solution : type_of% @OMA.S_mo_436091.main := mo_436091_proof
