import OMAStatements.S_mo_179991
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_179991.main := by
  intro q hq
  have hq1 : (1 - q) ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  have key : ∀ a b : ℝ, 0 < a → 0 ≤ b → a ^ q * (b / a) ^ q = b ^ q := by
    intro a b ha hb
    rw [← Real.mul_rpow ha.le (div_nonneg hb ha.le), mul_div_cancel₀ b ha.ne']
  have key2 : ∀ x y : ℝ, x < 1 → 0 ≤ y → x + y ≤ 1 →
      (1 - x) ^ q * (1 - y / (1 - x)) ^ q = (1 - x - y) ^ q := by
    intro x y hx hy hxy
    have h1 : 0 < 1 - x := by linarith
    have e : 1 - y / (1 - x) = (1 - x - y) / (1 - x) := by field_simp
    rw [e, key _ _ h1 (by linarith)]
  have pexp : ∀ x : ℝ, 0 < x → x * x ^ (q - 1) = x ^ q := by
    intro x hx
    conv_rhs => rw [show q = 1 + (q - 1) by ring, Real.rpow_add hx, Real.rpow_one]
  have tsal : ∀ x y : ℝ, 0 ≤ x → x < 1 → 0 ≤ y → x + y ≤ 1 →
      OMA.S_mo_179991.tsallis q x + (1 - x) ^ q * OMA.S_mo_179991.tsallis q (y / (1 - x)) =
        (x ^ q + y ^ q + (1 - x - y) ^ q - 1) / (1 - q) := by
    intro x y hx0 hx hy hxy
    have h1 : 0 < 1 - x := by linarith
    simp only [OMA.S_mo_179991.tsallis, OMA.S_mo_179991.powerSum]
    have k1 := key _ _ h1 hy
    have k2 := key2 x y hx hy hxy
    have e : (1 - x) ^ q * (((y / (1 - x)) ^ q + (1 - y / (1 - x)) ^ q - 1) / (1 - q))
        = (y ^ q + (1 - x - y) ^ q - (1 - x) ^ q) / (1 - q) := by
      rw [← k1, ← k2]; ring
    rw [e]; ring
  have pos : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 < t ^ q + (1 - t) ^ q := by
    intro t ht0 ht1
    rcases lt_or_eq_of_le ht1 with h | h
    · have := Real.rpow_pos_of_pos (show 0 < 1 - t by linarith) q
      have := Real.rpow_nonneg ht0 q
      linarith
    · subst h
      have := Real.rpow_nonneg (le_refl (0:ℝ)) q
      simp only [Real.one_rpow, sub_self]
      linarith
  have ren : ∀ z : ℝ, 0 < OMA.S_mo_179991.powerSum q z →
      Real.exp ((1 - q) * OMA.S_mo_179991.renyi q z) = OMA.S_mo_179991.powerSum q z := by
    intro z hz
    simp only [OMA.S_mo_179991.renyi]
    rw [mul_div_cancel₀ _ hq1, Real.exp_log hz]
  have ren2 : ∀ x y : ℝ, 0 ≤ x → x < 1 → 0 ≤ y → x + y ≤ 1 →
      Real.exp ((1 - q) * OMA.S_mo_179991.renyi q x) +
        (1 - x) ^ q * (Real.exp ((1 - q) * OMA.S_mo_179991.renyi q (y / (1 - x))) - 1) =
        x ^ q + y ^ q + (1 - x - y) ^ q := by
    intro x y hx0 hx hy hxy
    have h1 : 0 < 1 - x := by linarith
    have ht0 : 0 ≤ y / (1 - x) := div_nonneg hy h1.le
    have ht1 : y / (1 - x) ≤ 1 := (div_le_one h1).mpr (by linarith)
    rw [ren x (pos x hx0 hx.le), ren (y / (1 - x)) (pos _ ht0 ht1)]
    simp only [OMA.S_mo_179991.powerSum]
    rw [mul_sub, mul_add, key _ _ h1 hy, key2 x y hx hy hxy]; ring
  refine ⟨fun p r hp hr => ?_, fun x hx0 hx1 => ?_, fun x y hx0 hx hy hy1 hxy _ => ?_⟩
  · simp only [OMA.S_mo_179991.qInformation]
    rw [Real.mul_rpow hp.le hr.le]
    field_simp
    ring
  · simp only [OMA.S_mo_179991.tsallis, OMA.S_mo_179991.powerSum,
      OMA.S_mo_179991.qInformation]
    rw [← pexp x hx0, ← pexp (1 - x) (by linarith)]
    ring
  · have hyx : y + x ≤ 1 := by linarith
    refine ⟨?_, ?_⟩
    · rw [tsal x y hx0 hx hy hxy, tsal y x hy hy1 hx0 hyx,
        show 1 - y - x = 1 - x - y by ring]; ring
    · rw [ren2 x y hx0 hx hy hxy, ren2 y x hy hy1 hx0 hyx,
        show 1 - y - x = 1 - x - y by ring]; ring
