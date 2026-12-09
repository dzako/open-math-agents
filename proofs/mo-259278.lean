import OMAStatements.S_mo_259278
import Mathlib

/-!
With c = q / e^q, tower (n+1) = exp (c * tower n) and exp (c * e^q) = e^q. Induction gives
tower n < e^q and monotonicity. From 1 + x ≤ exp x one gets e^q - exp (c t) ≤ q (e^q - t),
hence the geometric error bound, and the limit follows by squeezing.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_259278.main := by
  intro q h₀ h₁
  obtain ⟨c, hc⟩ : ∃ c, c = q / Real.exp q := ⟨_, rfl⟩
  have he : 0 < Real.exp q := Real.exp_pos q
  have hcE : c * Real.exp q = q := by
    rw [hc]
    exact div_mul_cancel₀ q he.ne'
  have hcpos : 0 < c := by
    rw [hc]
    exact div_pos h₀ he
  have hT : ∀ n, OMA.S_mo_259278.tower q (n + 1)
      = Real.exp (c * OMA.S_mo_259278.tower q n) := by
    intro n
    rw [hc]
    exact (Real.exp_mul _ _).symm
  have h0 : OMA.S_mo_259278.tower q 0 = 1 := rfl
  have hlt : ∀ n, OMA.S_mo_259278.tower q n < Real.exp q := by
    intro n
    induction n with
    | zero =>
      rw [h0]
      exact Real.one_lt_exp_iff.2 h₀
    | succ n ih =>
      rw [hT]
      calc Real.exp (c * OMA.S_mo_259278.tower q n) < Real.exp (c * Real.exp q) :=
            Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left ih hcpos)
        _ = Real.exp q := by rw [hcE]
  have hmono : ∀ n, OMA.S_mo_259278.tower q n < OMA.S_mo_259278.tower q (n + 1) := by
    intro n
    induction n with
    | zero =>
      rw [hT 0, h0, mul_one]
      exact Real.one_lt_exp_iff.2 hcpos
    | succ n ih =>
      calc OMA.S_mo_259278.tower q (n + 1) = Real.exp (c * OMA.S_mo_259278.tower q n) := hT n
        _ < Real.exp (c * OMA.S_mo_259278.tower q (n + 1)) :=
            Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left ih hcpos)
        _ = OMA.S_mo_259278.tower q (n + 1 + 1) := (hT (n + 1)).symm
  have key : ∀ t : ℝ, Real.exp q - Real.exp (c * t) ≤ q * (Real.exp q - t) := by
    intro t
    have h1 := Real.add_one_le_exp (c * t - q)
    have h2 : Real.exp (c * t) = Real.exp q * Real.exp (c * t - q) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_left h1 he.le
    have h4 : Real.exp q * (c * t) = q * t := by
      rw [← mul_assoc, mul_comm (Real.exp q) c, hcE]
    linarith
  have herr : ∀ n : ℕ, Real.exp q - OMA.S_mo_259278.tower q n ≤ q ^ n * (Real.exp q - 1) := by
    intro n
    induction n with
    | zero => rw [h0, pow_zero, one_mul]
    | succ n ih =>
      rw [hT, pow_succ]
      calc Real.exp q - Real.exp (c * OMA.S_mo_259278.tower q n)
          ≤ q * (Real.exp q - OMA.S_mo_259278.tower q n) := key _
        _ ≤ q * (q ^ n * (Real.exp q - 1)) := mul_le_mul_of_nonneg_left ih h₀.le
        _ = q ^ n * q * (Real.exp q - 1) := by ring
  refine ⟨strictMono_nat_of_lt_succ hmono, fun n => ⟨(sub_pos.2 (hlt n)).le, herr n⟩, ?_⟩
  have hq := (tendsto_pow_atTop_nhds_zero_of_lt_one h₀.le h₁).mul_const (Real.exp q - 1)
  have hl := (tendsto_const_nhds :
    Tendsto (fun _ : ℕ => Real.exp q) atTop (𝓝 (Real.exp q))).sub hq
  rw [zero_mul, sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun n => sub_le_comm.1 (herr n)) (fun n => (hlt n).le)
