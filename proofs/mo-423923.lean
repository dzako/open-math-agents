import OMAStatements.S_mo_423923
import Mathlib

theorem bd0_423923 : OMA.S_mo_423923.BD (fun _ : ℝ × ℝ => (0:ℝ)) := by
  intro n; exact ⟨0, fun p => by simp [iteratedFDeriv_zero_fun]⟩

theorem bd1_423923 : OMA.S_mo_423923.BD (fun _ : ℝ × ℝ => (1:ℝ)) := by
  intro n
  refine ⟨1, fun p => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [iteratedFDeriv_const_of_ne hn.ne']; simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423923.main) := by
  intro h
  have hd1 : ∀ c x : ℝ, deriv (fun y : ℝ => y ^ 2 + c) x = 2 * x := by
    intro c x; simp
  have hu : ∀ t x : ℝ, 0 < t → 0 < x →
      OMA.S_mo_423923.dt (fun p : ℝ × ℝ => p.2) t x +
        OMA.S_mo_423923.dx (fun p : ℝ × ℝ => (fun _ => (0:ℝ)) p * p.2) t x -
        OMA.S_mo_423923.dx (fun p => OMA.S_mo_423923.dx
          (fun q : ℝ × ℝ => (fun _ => (1:ℝ)) q ^ 2 * q.2) p.1 p.2) t x / 2 = 0 := by
    intro t x _ _
    simp [OMA.S_mo_423923.dt, OMA.S_mo_423923.dx]
  have hv : ∀ t x : ℝ, 0 < t →
      OMA.S_mo_423923.dt (fun p : ℝ × ℝ => p.2 ^ 2 + p.1) t x -
        (fun _ => (0:ℝ)) (t, x) * OMA.S_mo_423923.dx (fun p : ℝ × ℝ => p.2 ^ 2 + p.1) t x -
        (fun _ => (1:ℝ)) (t, x) ^ 2 / 2 * OMA.S_mo_423923.dx (fun p => OMA.S_mo_423923.dx
          (fun p : ℝ × ℝ => p.2 ^ 2 + p.1) p.1 p.2) t x = 0 := by
    intro t x _
    simp only [OMA.S_mo_423923.dt, OMA.S_mo_423923.dx, hd1]
    simp
  have := h (fun _ => 0) (fun _ => 1) (fun p => p.2) (fun p => p.2 ^ 2 + p.1) (fun x => x)
    (fun x => x ^ 2) contDiff_const contDiff_const bd0_423923 bd1_423923
    ⟨1, one_pos, fun _ => le_rfl⟩ (by fun_prop) (by fun_prop) (fun x => rfl) (fun x => by simp)
    (fun t _ => rfl) hu hv 1 1 one_pos one_pos
  simp only [OMA.S_mo_423923.dt, OMA.S_mo_423923.dx, hd1] at this
  norm_num at this
  rw [show (fun y : ℝ => (y ^ 2 + 1) / 2 - y * (2 * y) / 2) = fun y => 1 / 2 - y ^ 2 / 2 from
    funext fun y => by ring] at this
  have hd : deriv (fun y : ℝ => 1 / 2 - y ^ 2 / 2) 1 = -1 := by
    have := ((hasDerivAt_pow 2 (1:ℝ)).div_const 2).const_sub (1 / 2)
    rw [this.deriv]; norm_num
  rw [hd] at this
  norm_num at this
