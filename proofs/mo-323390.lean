import OMAStatements.S_mo_323390
import Mathlib

namespace OMA.S_mo_323390

private lemma circle_exp_inj_on_Ico (a : ℝ) :
    Set.InjOn Circle.exp (Set.Ico a (a + 2 * Real.pi)) := by
  intro x hx y hy hxy
  have hce : Complex.exp (x * Complex.I) = Complex.exp (y * Complex.I) := congrArg Subtype.val hxy
  rw [Complex.exp_eq_exp_iff_exists_int] at hce
  rcases hce with ⟨n, hn⟩
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hmul : (x : ℂ) * Complex.I = ((y + (n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination hn
  have hreal : x = y + (n : ℝ) * (2 * Real.pi) := by
    exact_mod_cast mul_right_cancel₀ hI hmul
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  have hpi : 0 < 2 * Real.pi := by positivity
  have hn0 : n = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith
    · have hge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt
      nlinarith
  subst hn0
  simp at hreal
  exact hreal

private lemma circle_double_points :
    ∀ M : Circle → ℝ, Continuous M → (∃ u v : Circle, M u ≠ M v) →
      {p : ℝ | IsDoublePoint M p}.Infinite := by
  intro M hM ⟨u0, v0, huv0⟩
  have hex : ∃ u v : Circle, M u < M v := by
    rcases lt_or_gt_of_ne huv0 with h | h
    · exact ⟨u0, v0, h⟩
    · exact ⟨v0, u0, h⟩
  rcases hex with ⟨u, v, huv⟩
  obtain ⟨α, hα⟩ := Circle.exp_surjective u
  obtain ⟨β0, hβ0⟩ := Circle.exp_surjective v
  let k : ℤ := Int.floor ((β0 - α) / (2 * Real.pi))
  let β : ℝ := β0 - (k : ℝ) * (2 * Real.pi)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hβ_ge : α ≤ β := by
    dsimp only [β, k]
    have hfl := Int.floor_le ((β0 - α) / (2 * Real.pi))
    have := (mul_le_mul_iff_left₀ h2pi).mpr hfl
    rw [div_mul_cancel₀ _ (ne_of_gt h2pi)] at this
    linarith
  have hβ_lt : β < α + 2 * Real.pi := by
    dsimp only [β, k]
    have hfl := Int.lt_floor_add_one ((β0 - α) / (2 * Real.pi))
    have := (mul_lt_mul_iff_left₀ h2pi).mpr hfl
    rw [div_mul_cancel₀ _ (ne_of_gt h2pi)] at this
    linarith
  have hβ_exp : Circle.exp β = v := by
    rw [← hβ0]
    apply Subtype.ext
    change Complex.exp (β * Complex.I) = Complex.exp (β0 * Complex.I)
    have heq : (β : ℂ) * Complex.I = (β0 : ℂ) * Complex.I + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp only [β]; push_cast; ring
    rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hα_lt_β : α < β := by
    rcases eq_or_lt_of_le hβ_ge with heq | hlt
    · exfalso
      have : u = v := by rw [← hα, ← hβ_exp, heq]
      rw [this] at huv
      exact lt_irrefl _ huv
    · exact hlt
  let f : ℝ → ℝ := M ∘ Circle.exp
  have hf_cont : Continuous f := hM.comp Circle.exp.continuous
  have hfα : f α = M u := by simp [f, hα]
  have hfβ : f β = M v := by simp [f, hβ_exp]
  have hfα2 : f (α + 2 * Real.pi) = M u := by
    have hexp : Circle.exp (α + 2 * Real.pi) = u := by
      rw [← hα]
      apply Subtype.ext
      change Complex.exp (((α + 2 * Real.pi : ℝ) : ℂ) * Complex.I) = Complex.exp (α * Complex.I)
      have heq : ((α + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
          (α : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by push_cast; ring
      rw [heq, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp [f, hexp]
  have hsub : Set.Ioo (M u) (M v) ⊆ {p : ℝ | IsDoublePoint M p} := by
    intro p hp
    have h1 : p ∈ Set.Icc (f α) (f β) := by
      rw [hfα, hfβ]; exact ⟨le_of_lt hp.1, le_of_lt hp.2⟩
    have h2 : p ∈ Set.Icc (f (α + 2 * Real.pi)) (f β) := by
      rw [hfα2, hfβ]; exact ⟨le_of_lt hp.1, le_of_lt hp.2⟩
    obtain ⟨t1, ht1_mem, ht1_eq⟩ :=
      intermediate_value_Icc (le_of_lt hα_lt_β) hf_cont.continuousOn h1
    obtain ⟨t2, ht2_mem, ht2_eq⟩ :=
      intermediate_value_Icc' (le_of_lt hβ_lt) hf_cont.continuousOn h2
    have ht1_ne_α : t1 ≠ α := by intro h; rw [h, hfα] at ht1_eq; linarith [hp.1]
    have ht1_ne_β : t1 ≠ β := by intro h; rw [h, hfβ] at ht1_eq; linarith [hp.2]
    have ht2_ne_β : t2 ≠ β := by intro h; rw [h, hfβ] at ht2_eq; linarith [hp.2]
    have ht2_ne_α2 : t2 ≠ α + 2 * Real.pi := by intro h; rw [h, hfα2] at ht2_eq; linarith [hp.1]
    have ht1_Ico : t1 ∈ Set.Ico α (α + 2 * Real.pi) :=
      ⟨ht1_mem.1, lt_trans (lt_of_le_of_ne ht1_mem.2 ht1_ne_β) hβ_lt⟩
    have ht2_Ico : t2 ∈ Set.Ico α (α + 2 * Real.pi) :=
      ⟨le_trans (le_of_lt hα_lt_β) ht2_mem.1, lt_of_le_of_ne ht2_mem.2 ht2_ne_α2⟩
    have ht1_lt_t2 : t1 < t2 :=
      lt_trans (lt_of_le_of_ne ht1_mem.2 ht1_ne_β) (lt_of_le_of_ne ht2_mem.1 (Ne.symm ht2_ne_β))
    refine ⟨Circle.exp t1, Circle.exp t2, ?_, ht1_eq, ht2_eq⟩
    intro heq
    have := circle_exp_inj_on_Ico α ht1_Ico ht2_Ico heq
    linarith
  exact (Set.Ioo_infinite huv).mono hsub

end OMA.S_mo_323390

theorem OMA.solution : type_of% @OMA.S_mo_323390.main :=
  OMA.S_mo_323390.circle_double_points
