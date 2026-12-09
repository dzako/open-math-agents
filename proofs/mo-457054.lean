import OMAStatements.S_mo_457054
import Mathlib

namespace P11j0D457054
open Filter Set

theorem bound (X : ℝ → ℝ → ℝ) (x : ℝ)
    (hX : ∀ t, 0 ≤ t → HasDerivWithinAt (X x) (-(X x t) ^ 3) (Ici 0) t)
    (t : ℝ) (ht : 0 < t) : (X x t) ^ 2 ≤ 1 / (2 * t) := by
  have hd : ∀ s, 0 < s → HasDerivAt (X x) (-(X x s) ^ 3) s := fun s hs =>
    (hX s hs.le).hasDerivAt (Ici_mem_nhds hs)
  have hc : ContinuousOn (X x) (Icc 0 t) := fun s hs =>
    ((hX s hs.1).continuousWithinAt).mono Icc_subset_Ici_self
  set g := fun s => (X x s) ^ 2 with hg
  have hgd : ∀ s, 0 < s → HasDerivAt g (2 * X x s * (-(X x s) ^ 3)) s := by
    intro s hs
    have h := (hd s hs).pow 2
    show HasDerivAt (X x ^ 2) _ s
    exact h.congr_deriv (by first | ring | (norm_num; ring) | (simp; ring) | norm_num)
  have hgc : ContinuousOn g (Icc 0 t) := hc.pow 2
  have hanti : AntitoneOn g (Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hgc
    · intro s hs
      rw [interior_Icc] at hs
      exact (hgd s hs.1).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hgd s hs.1).deriv]
      have : 0 ≤ (X x s) ^ 4 := by positivity
      nlinarith
  by_contra hcon
  push Not at hcon
  have hpos : 0 < 1 / (2 * t) := by positivity
  have gpos : ∀ s ∈ Icc 0 t, g t ≤ g s := fun s hs => hanti hs ⟨ht.le, le_rfl⟩ hs.2
  have gpos' : ∀ s ∈ Icc 0 t, 0 < g s := fun s hs => by
    have := gpos s hs; simp only [hg] at this hcon ⊢; linarith
  set h := fun s => 1 / g s with hh
  have hhc : ContinuousOn h (Icc 0 t) := by
    apply ContinuousOn.div continuousOn_const hgc
    intro s hs; exact (gpos' s hs).ne'
  have hhd : ∀ s ∈ Ioo 0 t, HasDerivAt h 2 s := by
    intro s hs
    have g0 := gpos' s (Ioo_subset_Icc_self hs)
    have h' : HasDerivAt h ((0 * g s - 1 * (2 * X x s * -X x s ^ 3)) / g s ^ 2) s :=
      (hasDerivAt_const s (1:ℝ)).div (hgd s hs.1) g0.ne'
    refine h'.congr_deriv ?_
    have g0' : 0 < X x s ^ 2 := g0
    show (0 * X x s ^ 2 - 1 * (2 * X x s * -X x s ^ 3)) / (X x s ^ 2) ^ 2 = 2
    rw [div_eq_iff (by positivity)]
    ring
  obtain ⟨c, hc', hceq⟩ := exists_hasDerivAt_eq_slope h (fun _ => (2:ℝ)) ht hhc hhd
  have h0 : 0 ≤ h 0 := by
    have := gpos' 0 ⟨le_rfl, ht.le⟩
    simp only [hh]; positivity
  have ht' : h t = h 0 + 2 * t := by
    rw [sub_zero, eq_div_iff ht.ne'] at hceq; linarith
  have gt0 := gpos' t ⟨ht.le, le_rfl⟩
  have : 2 * t ≤ 1 / g t := by
    have : h t = 1 / g t := rfl
    linarith
  have : g t * (2 * t) ≤ 1 := by
    rw [le_div_iff₀ gt0] at this; linarith
  have : g t ≤ 1 / (2 * t) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  simp only [hg] at this
  linarith

end P11j0D457054

open Filter Set in
theorem OMA.solution : type_of% @OMA.S_mo_457054.main := by
  intro X _ hX t ht
  refine ⟨fun y => 1 / (1 + y ^ 2), ?_, ?_, ?_⟩
  · apply Continuous.div continuous_const (by fun_prop)
    intro y; positivity
  · have h1 : Tendsto (fun y : ℝ => 1 + y ^ 2) (cocompact ℝ) atTop := by
      apply tendsto_atTop_add_const_left
      have := tendsto_norm_cocompact_atTop (E := ℝ)
      have h2 : Tendsto (fun y : ℝ => ‖y‖ ^ 2) (cocompact ℝ) atTop :=
        (tendsto_pow_atTop (by norm_num)).comp this
      simpa [Real.norm_eq_abs, sq_abs] using h2
    have h2 := h1.inv_tendsto_atTop
    simp only [one_div]
    exact h2
  · intro hcon
    set c := 1 / (1 + 1 / (2 * t)) with hc
    have cpos : 0 < c := by positivity
    have hev := hcon.eventually (gt_mem_nhds cpos)
    obtain ⟨x, hx⟩ := hev.exists
    have hb := P11j0D457054.bound X x (hX x) t ht
    have : c ≤ 1 / (1 + X x t ^ 2) := by
      apply one_div_le_one_div_of_le (by positivity); linarith
    linarith
