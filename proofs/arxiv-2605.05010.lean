import OMAStatements.S_arxiv_2605_05010
import Mathlib

-- Problem: Crossing limit cycles of discontinuous piecewise differential systems with Pleshkan's isochronous centers
-- Upstream: formal-conjectures statements/arxiv-2605.05010.lean:0 (declaration OMA.S_arxiv_2605_05010.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_05010.main := by
  have pw : ∀ (f : ℝ → ℝ) (f' t : ℝ) (n : ℕ), HasDerivAt f f' t →
      HasDerivAt (fun u => f u ^ n) ((n : ℝ) * f t ^ (n - 1) * f') t :=
    fun f f' t n h => h.pow n
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y t hdom hx hy
    simp only at hdom hx hy ⊢
    have hn : HasDerivAt (fun u => x u ^ 2 + y u ^ 2)
        (2 * x t * (-y t + x t ^ 3 - x t * y t ^ 2) + 2 * y t * (x t + x t ^ 2 * y t - y t ^ 3)) t :=
      ((hx.pow 2).add (hy.pow 2)).congr_deriv (by (try simp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]); push_cast; ring)
    have hd : HasDerivAt (fun u => 1 + 2 * x u * y u)
        (2 * ((-y t + x t ^ 3 - x t * y t ^ 2) * y t + x t * (x t + x t ^ 2 * y t - y t ^ 3))) t :=
      (((hx.const_mul 2).mul hy).const_add 1).congr_deriv (by ring)
    refine (hn.div hd hdom).congr_deriv ?_
    rw [div_eq_zero_iff]; left; ring
  · intro x y t hdom hx hy
    simp only at hdom hx hy ⊢
    have hn : HasDerivAt (fun u => (x u ^ 2 + y u ^ 2) ^ 2)
        (2 * (x t ^ 2 + y t ^ 2) * (2 * x t * (-y t + x t ^ 3 - 3 * x t * y t ^ 2) +
          2 * y t * (x t + 3 * x t ^ 2 * y t - y t ^ 3))) t :=
      (((hx.pow 2).add (hy.pow 2)).pow 2).congr_deriv (by (try simp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]); push_cast; ring)
    have hd : HasDerivAt (fun u => 1 + 4 * x u * y u)
        (4 * ((-y t + x t ^ 3 - 3 * x t * y t ^ 2) * y t +
          x t * (x t + 3 * x t ^ 2 * y t - y t ^ 3))) t :=
      (((hx.const_mul 4).mul hy).const_add 1).congr_deriv (by ring)
    refine (hn.div hd hdom).congr_deriv ?_
    rw [div_eq_zero_iff]; left; ring
  · intro x y t hdom hx hy
    simp only at hdom hx hy ⊢
    set P := -y t + 3 * x t ^ 2 * y t
    set Q := x t - 2 * x t ^ 3 + 9 * x t * y t ^ 2
    have hn : HasDerivAt (fun u => x u ^ 2 + y u ^ 2 - 4 * x u ^ 4 + 4 * x u ^ 6)
        (2 * x t * P + 2 * y t * Q - 16 * x t ^ 3 * P + 24 * x t ^ 5 * P) t :=
      ((((hx.pow 2).add (hy.pow 2)).sub ((hx.pow 4).const_mul 4)).add
        ((hx.pow 6).const_mul 4)).congr_deriv (by (try simp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]); push_cast; ring)
    have hd : HasDerivAt (fun u => (-1 + 3 * x u ^ 2) ^ 3)
        (3 * (-1 + 3 * x t ^ 2) ^ 2 * (6 * x t * P)) t :=
      ((((hx.pow 2).const_mul 3).const_add (-1)).pow 3).congr_deriv (by (try simp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]); push_cast; ring)
    refine (hn.div hd (pow_ne_zero 3 hdom)).congr_deriv ?_
    rw [div_eq_zero_iff]; left
    simp only [P, Q]; ring
  · intro x y t hdom hx hy
    simp only at hdom hx hy ⊢
    set P := -y t - 3 * x t ^ 2 * y t
    set Q := x t + 2 * x t ^ 3 - 9 * x t * y t ^ 2
    have hn : HasDerivAt (fun u => x u ^ 2 + y u ^ 2 + 4 * x u ^ 4 + 4 * x u ^ 6)
        (2 * x t * P + 2 * y t * Q + 16 * x t ^ 3 * P + 24 * x t ^ 5 * P) t :=
      ((((hx.pow 2).add (hy.pow 2)).add ((hx.pow 4).const_mul 4)).add
        ((hx.pow 6).const_mul 4)).congr_deriv (by (try simp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]); push_cast; ring)
    have hd : HasDerivAt (fun u => (1 + 3 * x u ^ 2) ^ 3)
        (3 * (1 + 3 * x t ^ 2) ^ 2 * (6 * x t * P)) t :=
      ((((hx.pow 2).const_mul 3).const_add 1).pow 3).congr_deriv (by (try simp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]); push_cast; ring)
    have hden : (1 + 3 * x t ^ 2) ^ 3 ≠ 0 := by positivity
    refine (hn.div hd hden).congr_deriv ?_
    rw [div_eq_zero_iff]; left
    simp only [P, Q]; ring
  · intro A B C D ω hD hω x y t hdom hx hy
    simp only at hdom hx hy ⊢
    set P := -A * x t - (4 * A ^ 2 + ω ^ 2) / (4 * D) * y t + B
    set Q := D * x t + A * y t + C
    have h1 : HasDerivAt (fun u => 4 * (D * x u + A * y u) ^ 2 + 8 * D * (C * x u - B * y u) +
        y u ^ 2 * ω ^ 2)
        (4 * (2 * (D * x t + A * y t) * (D * P + A * Q)) + 8 * D * (C * P - B * Q) +
          2 * y t * Q * ω ^ 2) t :=
      (((((hx.const_mul D).add (hy.const_mul A)).pow 2).const_mul 4).add
        ((((hx.const_mul C).sub (hy.const_mul B))).const_mul (8 * D)) |>.add
        ((hy.pow 2).mul_const (ω ^ 2))).congr_deriv (by (try simp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]); push_cast; ring)
    refine h1.congr_deriv ?_
    simp only [P, Q]
    field_simp
    ring

