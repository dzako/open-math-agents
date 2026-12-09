import OMAStatements.S_arxiv_2610_31655
import Mathlib

open OMA.S_arxiv_2610_31655 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_31655.main := by
  intro K A _ _ _ m q X E hq h1 h2 h3 i j hi hj
  have key : ∀ j, j ≤ m → E i * numerator q X E j =
      (if i < j then q⁻¹ else q) • (numerator q X E j * E i) := by
    intro j
    induction j with
    | zero => intro _; simp [numerator]
    | succ j ih =>
      intro hjm
      have hjm' : j < m := hjm
      have IH := ih hjm'.le
      simp only [numerator]
      set N := numerator q X E j with hN
      rcases lt_trichotomy i j with hij | hij | hij
      · rw [if_pos hij] at IH
        rw [if_pos (by omega)]
        have hEX := h2 i j hi hjm' hij.ne
        have hEE := h1 i j hij hjm'
        calc E i * (X j * E j - q⁻¹ • N)
            = (E i * X j) * E j - q⁻¹ • (E i * N) := by
              rw [mul_sub, mul_smul_comm, mul_assoc]
          _ = X j * (q⁻¹ • (E j * E i)) - q⁻¹ • (q⁻¹ • (N * E i)) := by
              rw [hEX, mul_assoc, hEE, IH]
          _ = q⁻¹ • ((X j * E j - q⁻¹ • N) * E i) := by
              rw [mul_smul_comm, sub_mul, smul_mul_assoc, smul_sub, mul_assoc]
      · subst hij
        rw [if_neg (lt_irrefl _)] at IH
        rw [if_pos (by omega)]
        have hEX := h3 i hjm'
        calc E i * (X i * E i - q⁻¹ • N)
            = (E i * X i) * E i - q⁻¹ • (E i * N) := by
              rw [mul_sub, mul_smul_comm, mul_assoc]
          _ = (q⁻¹ • (X i * E i) + (1 - q⁻¹ * q⁻¹) • N) * E i - q⁻¹ • (q • (N * E i)) := by
              rw [hEX, IH]
          _ = q⁻¹ • ((X i * E i - q⁻¹ • N) * E i) := by
              rw [smul_smul, inv_mul_cancel₀ hq, add_mul, smul_mul_assoc, smul_mul_assoc,
                sub_mul, smul_mul_assoc, smul_sub, smul_smul, sub_smul, one_smul]
              abel
      · rw [if_neg (by omega)] at IH
        rw [if_neg (by omega)]
        have hEX := h2 i j hi hjm' hij.ne'
        have hEE' := h1 j i hij hi
        have hEE : E i * E j = q • (E j * E i) := by
          rw [hEE', smul_smul, mul_inv_cancel₀ hq, one_smul]
        calc E i * (X j * E j - q⁻¹ • N)
            = (E i * X j) * E j - q⁻¹ • (E i * N) := by
              rw [mul_sub, mul_smul_comm, mul_assoc]
          _ = X j * (q • (E j * E i)) - q⁻¹ • (q • (N * E i)) := by
              rw [hEX, mul_assoc, hEE, IH]
          _ = q • ((X j * E j - q⁻¹ • N) * E i) := by
              rw [mul_smul_comm, sub_mul, smul_mul_assoc, smul_sub, mul_assoc, smul_smul,
                smul_smul, inv_mul_cancel₀ hq, mul_inv_cancel₀ hq, ← mul_assoc]
  have := key (j + 1) (by omega)
  simpa only [Nat.lt_succ_iff] using this
