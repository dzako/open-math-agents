import OMAReductions.R_Erdos87_erdos_87_parts_i_R1_H2_R1
import Mathlib

/-! Given `0 < ε < 1`, pick an integer `m ≥ 2` with `1 / m < ε`, so `1 - ε ≤ (m - 1) / m`. The
size hypothesis `|V| ≤ (1 - ε)^k R(k)` gives `m^k |V| ≤ (m - 1)^k R(k)`, and the integer form
then gives `(1 - ε)^k R(k) ≤ ((m - 1) / m)^k R(k) < R(G)`. -/

open Filter SimpleGraph

theorem OMA.solution : OMA.R_Erdos87_erdos_87_parts_i_R1_H2_R1.H1 := by
  intro h ε hε hε1
  set m : ℕ := ⌈1 / ε⌉₊ + 2 with hmdef
  have hm2 : 2 ≤ m := by omega
  have hmR : (0 : ℝ) < m := by positivity
  have hceil : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have hmgt : 1 / ε < m := by
    rw [hmdef]; push_cast; linarith
  have hεm : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).1 hmgt
  have hq : 1 - ε ≤ ((m : ℝ) - 1) / m := by
    rw [le_div_iff₀ hmR]; nlinarith
  obtain ⟨K, hK⟩ := h m hm2
  rw [Filter.eventually_atTop]
  refine ⟨K, ?_⟩
  intro k hk V _ G hχ hK1 hcard
  have hpow : (1 - ε) ^ k ≤ (((m : ℝ) - 1) / m) ^ k := pow_le_pow_left₀ (by linarith) hq k
  have hmk : (0 : ℝ) < (m : ℝ) ^ k := by positivity
  have key : ((m : ℝ) - 1) ^ k = (((m : ℝ) - 1) / m) ^ k * (m : ℝ) ^ k := by
    rw [div_pow, div_mul_cancel₀ _ hmk.ne']
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m)]; simp
  have step1 : m ^ k * Fintype.card V ≤ (m - 1) ^ k * diagonalRamsey k := by
    have : ((m ^ k * Fintype.card V : ℕ) : ℝ) ≤ (((m - 1) ^ k * diagonalRamsey k : ℕ) : ℝ) := by
      push_cast
      rw [hcast]
      calc (m : ℝ) ^ k * (Fintype.card V : ℝ)
          ≤ (m : ℝ) ^ k * ((1 - ε) ^ k * (diagonalRamsey k : ℝ)) := by gcongr
        _ ≤ (m : ℝ) ^ k * ((((m : ℝ) - 1) / m) ^ k * (diagonalRamsey k : ℝ)) := by gcongr
        _ = ((m : ℝ) - 1) ^ k * (diagonalRamsey k : ℝ) := by rw [key]; ring
    exact_mod_cast this
  have h2 := hK k hk V G hχ hK1 step1
  have h3 : ((m : ℝ) - 1) ^ k * (diagonalRamsey k : ℝ) <
      (m : ℝ) ^ k * (diagonalGraphRamsey G : ℝ) := by
    have := (Nat.cast_lt (α := ℝ)).2 h2
    push_cast at this
    rw [hcast] at this
    exact this
  show (1 - ε) ^ k * (diagonalRamsey k : ℝ) < (diagonalGraphRamsey G : ℝ)
  calc (1 - ε) ^ k * (diagonalRamsey k : ℝ)
      ≤ (((m : ℝ) - 1) / m) ^ k * (diagonalRamsey k : ℝ) := by gcongr
    _ = ((m : ℝ) - 1) ^ k * (diagonalRamsey k : ℝ) / (m : ℝ) ^ k := by
        rw [key]; field_simp
    _ < (diagonalGraphRamsey G : ℝ) := by
        rw [div_lt_iff₀ hmk]; linarith [h3, mul_comm ((m : ℝ) ^ k) (diagonalGraphRamsey G : ℝ)]
