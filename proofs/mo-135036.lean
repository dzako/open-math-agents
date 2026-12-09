import OMAStatements.S_mo_135036
namespace OMA.Aux_mo135036
lemma d1 (t : ℝ) : deriv (fun y : ℝ => 10 + (1 - t) * Real.arctan y) = fun y => (1 - t) * (1 / (1 + y ^ 2)) := by
  funext y
  have h := ((Real.hasDerivAt_arctan y).const_mul (1 - t)).const_add 10
  exact h.deriv
lemma d2 (t x : ℝ) : deriv (deriv (fun y : ℝ => 10 + (1 - t) * Real.arctan y)) x = (1 - t) * (-2 * x / (1 + x ^ 2) ^ 2) := by
  rw [d1]
  have hp : (1 + x ^ 2) ≠ 0 := by positivity
  have h0 : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).const_add 1)
  have h := (h0.inv hp).const_mul (1 - t)
  have : (fun y : ℝ => (1 - t) * (1 / (1 + y ^ 2))) = fun y => (1 - t) * (1 + y ^ 2)⁻¹ := by
    funext y; simp
  have h' : HasDerivAt (fun y : ℝ => (1 - t) * (1 + y ^ 2)⁻¹) ((1 - t) * (-(2 * x) / (1 + x ^ 2) ^ 2)) x := h
  rw [this, h'.deriv]
  field_simp
  try ring
lemma d3 (t x : ℝ) : deriv (fun s : ℝ => 10 + (1 - s) * Real.arctan x) t = -Real.arctan x := by
  have h := (((hasDerivAt_id t).const_sub 1).mul_const (Real.arctan x)).const_add 10
  simpa using h.deriv
end OMA.Aux_mo135036
theorem OMA.solution : type_of% @OMA.S_mo_135036.main := by
  intro u f c
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x t ht0 ht3
    have e1 : deriv (deriv (fun y => u (y, t))) x = (1 - t) * (-2 * x / (1 + x ^ 2) ^ 2) := OMA.Aux_mo135036.d2 t x
    have e2 : deriv (fun s => u (x, s)) t = -Real.arctan x := OMA.Aux_mo135036.d3 t x
    have hu : 0 < u (x, t) := by
      show 0 < 10 + (1 - t) * Real.arctan x
      have a1 := Real.arctan_lt_pi_div_two x
      have a2 := Real.neg_pi_div_two_lt_arctan x
      have := Real.pi_lt_four
      nlinarith [mul_pos (sub_pos.2 ht3) (sub_pos.2 ht3), mul_pos ht0 ht0]
    have hne : u (x, t) ≠ 0 := hu.ne'
    have : c (x, t) * u (x, t) = -2 * Real.arctan x + 2 * x * (1 - t) / (1 + x ^ 2) ^ 2 := by
      show (_ / (10 + (1 - t) * Real.arctan x)) * (10 + (1 - t) * Real.arctan x) = _
      exact div_mul_cancel₀ _ hne
    rw [e1, e2, this]
    show _ = -Real.arctan x
    have hp : (1 + x ^ 2) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  · intro a b h
    show 10 + (1 - 0) * Real.arctan a ≤ 10 + (1 - 0) * Real.arctan b
    have := Real.arctan_strictMono.monotone h
    linarith
  · intro t _ _ a b h
    show -Real.arctan b ≤ -Real.arctan a
    have := Real.arctan_strictMono.monotone h
    linarith
  · intro hm
    have := hm (show (0:ℝ) ≤ 1 by norm_num)
    have h2 : Real.arctan 0 < Real.arctan 1 := Real.arctan_strictMono (by norm_num)
    change 10 + (1 - 2) * Real.arctan 0 ≤ 10 + (1 - 2) * Real.arctan 1 at this
    linarith
