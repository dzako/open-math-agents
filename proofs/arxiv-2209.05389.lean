import OMAStatements.S_arxiv_2209_05389

namespace OMA.S_arxiv_2209_05389

private lemma w_main : ∀ (N : ℕ) (s q lam A B C D : ℝ), 1 ≤ N → 0 < s → s ≤ 1 →
    2 + 4 * s / N < q → (N - 2 * s) * q < 2 * N →
    0 ≤ A → 0 ≤ B → 0 ≤ C → 0 ≤ D →
    A + B = lam * C + D →
    (N - 2 * s) * A + (N + 2) * B = N * lam * C + 2 * N / q * D →
    s * A = B + (q - 2) / (2 * q) * N * D ∧
    2 * (1 + s) * B - 2 * s * lam * C = (2 * N / q - (N - 2 * s)) * D ∧
    0 < kexp N s q ∧
    Φ lam q A B C D = (1 + s) / (2 * s) * (1 + kexp N s q) * B - (1 + kexp N s q) * lam / 2 * C ∧
    - (1 + kexp N s q) * lam / 2 * C ≤ Φ lam q A B C D := by
  intro N s q lam A B C D hN hs hs1 hq_lo hq_hi hA hB hC hD h1 h2
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hs_ne : s ≠ 0 := ne_of_gt hs
  have hq_pos : 0 < q := by
    have : 0 < 4 * s / N := div_pos (by linarith) hN_pos
    linarith
  have hq_ne : q ≠ 0 := ne_of_gt hq_pos
  have hden_pos : 0 < 2 * (N : ℝ) - ((N : ℝ) - 2 * s) * q := by linarith
  have hden_ne : 2 * (N : ℝ) - ((N : ℝ) - 2 * s) * q ≠ 0 := ne_of_gt hden_pos
  have hnum_pos : 0 < (q - 2) * (N : ℝ) - 4 * s := by
    have hmul : (2 + 4 * s / (N : ℝ)) * N < q * N := mul_lt_mul_of_pos_right hq_lo hN_pos
    have hsimp : (2 + 4 * s / (N : ℝ)) * N = 2 * N + 4 * s := by
      field_simp [hN_ne]
    linarith
  have heq1 : s * A = B + (q - 2) / (2 * q) * N * D := by
    field_simp [hq_ne]
    have h2' : ((N : ℝ) - 2 * s) * A * q + ((N : ℝ) + 2) * B * q =
        (N : ℝ) * lam * C * q + 2 * (N : ℝ) * D := by
      have := congrArg (· * q) h2
      field_simp [hq_ne] at this
      linarith
    linear_combination (N : ℝ) * q * h1 - h2'
  have heq2 : 2 * (1 + s) * B - 2 * s * lam * C = (2 * N / q - (N - 2 * s)) * D := by
    field_simp [hq_ne]
    have h2' : ((N : ℝ) - 2 * s) * A * q + ((N : ℝ) + 2) * B * q =
        (N : ℝ) * lam * C * q + 2 * (N : ℝ) * D := by
      have := congrArg (· * q) h2
      field_simp [hq_ne] at this
      linarith
    linear_combination h2' - ((N : ℝ) - 2 * s) * q * h1
  have hk_pos : 0 < kexp N s q := div_pos hnum_pos hden_pos
  have hPhi : Φ lam q A B C D =
      (1 + s) / (2 * s) * (1 + kexp N s q) * B - (1 + kexp N s q) * lam / 2 * C := by
    have h1k : 1 + kexp N s q = 2 * s * (q - 2) / (2 * (N : ℝ) - ((N : ℝ) - 2 * s) * q) := by
      unfold kexp
      rw [one_add_div hden_ne]
      congr 1; ring
    have hPhi1 : Φ lam q A B C D = (q - 2) / (2 * q) * D := by
      unfold Φ
      rw [h1]
      field_simp [hq_ne]
      ring
    have heq2' : 2 * (1 + s) * B - 2 * s * lam * C =
        (2 * (N : ℝ) - ((N : ℝ) - 2 * s) * q) / q * D := by
      rw [heq2]
      congr 1
      field_simp [hq_ne]
    rw [hPhi1]
    have hrhs : (1 + s) / (2 * s) * (1 + kexp N s q) * B - (1 + kexp N s q) * lam / 2 * C =
        (1 + kexp N s q) / (4 * s) * (2 * (1 + s) * B - 2 * s * lam * C) := by
      field_simp [hs_ne]; ring
    rw [hrhs, h1k, heq2']
    set den := 2 * (N : ℝ) - ((N : ℝ) - 2 * s) * q
    field_simp [hs_ne, hq_ne, hden_ne]
    ring
  refine ⟨heq1, heq2, hk_pos, hPhi, ?_⟩
  rw [hPhi]
  have hterm : 0 ≤ (1 + s) / (2 * s) * (1 + kexp N s q) * B := by positivity
  linarith

end OMA.S_arxiv_2209_05389

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_05389.main := OMA.S_arxiv_2209_05389.w_main
