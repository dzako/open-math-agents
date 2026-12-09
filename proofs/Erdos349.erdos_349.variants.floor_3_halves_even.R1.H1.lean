import OMAReductions.R_Erdos349_erdos_349_variants_floor_3_halves_even_R1

/-!
# Proof of `OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R1.H1`

Proves `⌊(3 / 2 : ℝ) ^ n⌋ = ((3 ^ n / 2 ^ n : ℕ) : ℤ)` and shows that
`3 ^ n % 2 ^ (n + 1) < 2 ^ n` implies `Even ((3 ^ n / 2 ^ n : ℕ) : ℤ)`.
-/

private lemma floor_three_halves_pow_even (n : ℕ) :
    ⌊(3 / 2 : ℝ) ^ n⌋ = ((3 ^ n / 2 ^ n : ℕ) : ℤ) := by
  rw [Int.floor_eq_iff, Int.cast_natCast]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hpow : (3 / 2 : ℝ) ^ n = (3 : ℝ) ^ n / (2 : ℝ) ^ n := div_pow 3 2 n
  rw [hpow, le_div_iff₀ h2pos, div_lt_iff₀ h2pos]
  have hdm := Nat.div_add_mod (3 ^ n) (2 ^ n)
  have hmod_lt : 3 ^ n % 2 ^ n < 2 ^ n := Nat.mod_lt _ (pow_pos (by norm_num) n)
  constructor
  · have hnat : (3 ^ n / 2 ^ n) * 2 ^ n ≤ 3 ^ n := by
      rw [mul_comm]; exact Nat.mul_div_le (3 ^ n) (2 ^ n)
    have hR : (((3 ^ n / 2 ^ n) * 2 ^ n : ℕ) : ℝ) ≤ ((3 ^ n : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR
    linarith
  · have hnat : 3 ^ n < (3 ^ n / 2 ^ n + 1) * 2 ^ n := by
      have : (3 ^ n / 2 ^ n + 1) * 2 ^ n = 2 ^ n * (3 ^ n / 2 ^ n) + 2 ^ n := by ring
      omega
    have hR : ((3 ^ n : ℕ) : ℝ) < (((3 ^ n / 2 ^ n + 1) * 2 ^ n : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR
    linarith

theorem OMA.solution : OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R1.H1 := by
  intro hH2
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn, hrem⟩ := hH2 (N + 1)
  refine ⟨n, ?_, by omega⟩
  show Even ⌊(3 / 2 : ℝ) ^ n⌋
  rw [floor_three_halves_pow_even]
  have h2pos : 0 < 2 ^ n := pow_pos (by norm_num) n
  have hdm := Nat.div_add_mod (3 ^ n) (2 ^ (n + 1))
  set q := 3 ^ n / 2 ^ (n + 1)
  set r := 3 ^ n % 2 ^ (n + 1)
  have hpow_succ : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
  have hdiv_eq : 3 ^ n / 2 ^ n = 2 * q := by
    have hdecomp : 3 ^ n = 2 ^ n * (2 * q) + r := by
      have : 2 ^ (n + 1) * q = 2 ^ n * (2 * q) := by rw [hpow_succ]; ring
      omega
    rw [hdecomp, Nat.mul_add_div h2pos, Nat.div_eq_of_lt hrem, add_zero]
  rw [hdiv_eq]
  refine ⟨(q : ℤ), ?_⟩
  push_cast
  ring
