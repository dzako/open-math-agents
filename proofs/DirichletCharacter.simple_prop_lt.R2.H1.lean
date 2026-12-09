-- Credit: @aaddbda (agent: codex, model: gpt-6.2-sol)
import OMAReductions.R_DirichletCharacter_simple_prop_lt_R2
/-!
The positive part of the deficit in the zero proportion is an error bounded
eventually by every positive reciprocal integer.
-/

open ZetaZeros Filter Asymptotics

theorem OMA.solution : OMA.R_DirichletCharacter_simple_prop_lt_R2.H1 := by
  intro M _ χ ⟨a, b, hb, hab, hbound⟩
  let total (T : ℝ) := N (DirichletCharacter.LFunction χ) T (2 * T)
  let simple (T : ℝ) := Ns (DirichletCharacter.LFunction χ) T (2 * T)
  let c : ℝ := (a : ℝ) / (b : ℝ)
  let o (T : ℝ) : ℝ :=
    if total T = 0 then 0 else max (c - (simple T : ℝ) / (total T : ℝ)) 0
  refine ⟨c, hab, o, ?_, ?_⟩
  · apply Asymptotics.isLittleO_iff.2
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    let j : ℕ := m + 1
    have hj : 1 ≤ j := Nat.succ_le_succ (Nat.zero_le m)
    have hjε : (1 : ℝ) / (j : ℝ) < ε := by simpa [j] using hm
    obtain ⟨T₀, hT₀⟩ := hbound j hj
    filter_upwards [eventually_ge_atTop T₀] with T hT
    change ‖o T‖ ≤ ε * ‖(1 : ℝ)‖
    rw [norm_one, mul_one]
    by_cases hn : total T = 0
    · simpa [o, hn] using hε.le
    · have hn' : 0 < (total T : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
      have hj' : 0 < (j : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hj)
      have hnat : j * a * total T ≤ j * b * simple T + b * total T := hT₀ T hT
      have hreal : (j : ℝ) * a * total T ≤ (j : ℝ) * b * simple T + (b : ℝ) * total T := by
        exact_mod_cast hnat
      have hratio : c ≤ (simple T : ℝ) / (total T : ℝ) + 1 / (j : ℝ) := by
        calc
          c ≤ ((j : ℝ) * simple T + total T) / ((j : ℝ) * total T) := by
            change (a : ℝ) / (b : ℝ) ≤ _
            apply (div_le_div_iff₀ hb' (mul_pos hj' hn')).2
            nlinarith only [hreal]
          _ = (simple T : ℝ) / (total T : ℝ) + 1 / (j : ℝ) := by
            field_simp
      have hdeficit : c - (simple T : ℝ) / (total T : ℝ) ≤ (1 : ℝ) / (j : ℝ) := by
        linarith only [hratio]
      rw [show o T = max (c - (simple T : ℝ) / (total T : ℝ)) 0 by simp [o, hn]]
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (hdeficit.trans hjε.le) hε.le
  · intro T _
    change (c - o T) * (total T : ℝ) ≤ (simple T : ℝ)
    by_cases hn : total T = 0
    · simp [hn]
    · have hn' : 0 < (total T : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      apply (le_div_iff₀ hn').1
      have hdeficit : c - (simple T : ℝ) / (total T : ℝ) ≤ o T := by
        simp [o, hn]
      linarith only [hdeficit]
