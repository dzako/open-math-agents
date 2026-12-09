import OMAReductions.R_oeis_a046747_R1_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a046747_R1_H2_R1_H1_R1.H1 := by
  classical
  intro h ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk1 : 1 ≤ k := by
    have : (0 : ℝ) < 1 / ε := one_div_pos.mpr hε
    have : (0 : ℝ) < k := this.trans hk
    exact_mod_cast this
  obtain ⟨N, hN⟩ := h k hk1
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  dsimp only
  have hle := hN n hn
  dsimp only at hle
  have hleR : (k : ℝ) * (((Finset.univ.filter fun B : Fin n → Fin (n + 1) → Bool =>
      (Function.Injective B ∧ ∀ i, B i ≠ fun _ => false) ∧
        ¬ LinearIndependent ℝ (fun i => (fun r j => if r j then (1 : ℝ) else 0) (B i))).card *
      2 ^ (n + 1) : ℕ) : ℝ) ≤
      ((2 * (n + 2).choose 2 * 2 ^ ((n + 1) * n) : ℕ) : ℝ) := by
    exact_mod_cast hle
  have h1k : 1 < ε * k := (div_lt_iff₀ hε).mp hk |>.trans_eq (mul_comm _ _)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hA_nonneg : (0 : ℝ) ≤ (((Finset.univ.filter fun B : Fin n → Fin (n + 1) → Bool =>
      (Function.Injective B ∧ ∀ i, B i ≠ fun _ => false) ∧
        ¬ LinearIndependent ℝ (fun i => (fun r j => if r j then (1 : ℝ) else 0) (B i))).card *
      2 ^ (n + 1) : ℕ) : ℝ) := by positivity
  nlinarith
