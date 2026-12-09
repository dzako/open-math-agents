import OMAReductions.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R2

-- Step Erdos1191.erdos_1191.parts.ii.R2.H1.R2.H1: hypothesis H1 of reduction Erdos1191.erdos_1191.parts.ii.R2.H1.R2
-- Credit: @shingokmg
/-! Dense Sidon sets in every dyadic block, by the Erdős–Turán parabola.
For `j ≥ 5` Bertrand's postulate gives a prime `p ≥ 3` with `2 p^2 ≤ 2^j ≤ 8 p^2`. The block is
`{2^j + 2 p k + (k^2 mod p) : k < p}`. Equal sums of two marks agree in both base-`2p` digits, so
`k₁ + k₂` and `k₁^2 + k₂^2` agree modulo `p`, hence `2 (k₁ - k₃)(k₁ - k₄) = 0` in `ZMod p`, and `p` is odd.
The block has `p` elements, and `8 p^2 ≤ p^2 (j+1)^2` from `j ≥ 5`; so `d = 0`, `J = 5`. -/
namespace Erdos1191SidonBlocks

/-- The Erdős–Turán mark of `k` for the prime `p`: `2 p k + (k^2 mod p)`. -/
def mark (p k : ℕ) : ℕ := 2 * p * k + k ^ 2 % p

/-- The translated parabola inside the dyadic block starting at `2^j`. -/
def block (j p : ℕ) : Finset ℕ := (Finset.range p).image (fun k => 2 ^ j + mark p k)

theorem digit_eq {q S T x y : ℕ} (hx : x < q) (hy : y < q)
    (h : q * S + x = q * T + y) : S = T ∧ x = y := by
  have hST : S = T := by
    rcases lt_trichotomy S T with hlt | heq | hgt
    · have h1 : q * (S + 1) ≤ q * T := Nat.mul_le_mul_left q hlt
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
    · exact heq
    · have h1 : q * (T + 1) ≤ q * S := Nat.mul_le_mul_left q hgt
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
  subst hST
  exact ⟨rfl, by omega⟩

theorem mark_sidon {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {k1 k2 k3 k4 : ℕ}
    (h1 : k1 < p) (h2 : k2 < p) (h3 : k3 < p) (h4 : k4 < p)
    (h : mark p k1 + mark p k2 = mark p k3 + mark p k4) :
    (k1 = k3 ∧ k2 = k4) ∨ (k1 = k4 ∧ k2 = k3) := by
  have := Fact.mk hp
  have r1 := Nat.mod_lt (k1 ^ 2) hp.pos
  have r2 := Nat.mod_lt (k2 ^ 2) hp.pos
  have r3 := Nat.mod_lt (k3 ^ 2) hp.pos
  have r4 := Nat.mod_lt (k4 ^ 2) hp.pos
  have key : (2 * p) * (k1 + k2) + (k1 ^ 2 % p + k2 ^ 2 % p) =
      (2 * p) * (k3 + k4) + (k3 ^ 2 % p + k4 ^ 2 % p) := by
    unfold mark at h
    rw [Nat.mul_add, Nat.mul_add]
    omega
  obtain ⟨hs, hr⟩ := digit_eq (by omega) (by omega) key
  have zs : ((k1 : ZMod p) + k2) = k3 + k4 := by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) hs
  have zr : (k1 : ZMod p) ^ 2 + (k2 : ZMod p) ^ 2 = (k3 : ZMod p) ^ 2 + (k4 : ZMod p) ^ 2 := by
    have := congrArg (Nat.cast : ℕ → ZMod p) hr
    push_cast [ZMod.natCast_mod] at this
    exact this
  have two : (2 : ZMod p) ≠ 0 := by
    intro h2
    have h2' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
    rw [ZMod.natCast_eq_zero_iff] at h2'
    have := Nat.le_of_dvd (by norm_num) h2'
    omega
  have prod : 2 * (((k1 : ZMod p) - k3) * ((k1 : ZMod p) - k4)) = 0 := by
    linear_combination zr + ((k1 : ZMod p) - k2 - k3 - k4) * zs
  rcases mul_eq_zero.mp prod with h0 | h0
  · exact absurd h0 two
  rcases mul_eq_zero.mp h0 with h0 | h0
  · left
    have e := (ZMod.natCast_eq_natCast_iff' k1 k3 p).mp (sub_eq_zero.mp h0)
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h3] at e
    omega
  · right
    have e := (ZMod.natCast_eq_natCast_iff' k1 k4 p).mp (sub_eq_zero.mp h0)
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h4] at e
    omega

theorem mark_lt {p k : ℕ} (hk : k < p) : mark p k < 2 * p ^ 2 := by
  unfold mark
  have hr : k ^ 2 % p < p := Nat.mod_lt _ (by omega)
  have h1 : 2 * p * (k + 1) ≤ 2 * p * p := Nat.mul_le_mul_left _ hk
  nlinarith

theorem block_subset {j p : ℕ} (hp : 2 * p ^ 2 ≤ 2 ^ j) :
    block j p ⊆ Finset.Ico (2 ^ j) (2 ^ (j + 1)) := by
  intro a ha
  simp only [block, Finset.mem_image, Finset.mem_range] at ha
  obtain ⟨k, hk, rfl⟩ := ha
  have := mark_lt hk
  rw [Finset.mem_Ico, pow_succ]
  constructor <;> omega

theorem block_card {j p : ℕ} (hp : 0 < p) : (block j p).card = p := by
  unfold block
  rw [Finset.card_image_of_injective, Finset.card_range]
  intro k1 k2 h
  have h' : mark p k1 = mark p k2 := by simpa using h
  unfold mark at h'
  have a1 := Nat.mod_lt (k1 ^ 2) hp
  have a2 := Nat.mod_lt (k2 ^ 2) hp
  exact (digit_eq (q := 2 * p) (by omega) (by omega) h').1

theorem block_sidon {j p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∀ a ∈ block j p, ∀ b ∈ block j p, ∀ u ∈ block j p, ∀ v ∈ block j p,
      a + b = u + v → (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  intro a ha b hb u hu v hv h
  simp only [block, Finset.mem_image, Finset.mem_range] at ha hb hu hv
  obtain ⟨k1, h1, rfl⟩ := ha
  obtain ⟨k2, h2, rfl⟩ := hb
  obtain ⟨k3, h3, rfl⟩ := hu
  obtain ⟨k4, h4, rfl⟩ := hv
  have h' : mark p k1 + mark p k2 = mark p k3 + mark p k4 := by omega
  rcases mark_sidon hp hp3 h1 h2 h3 h4 h' with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · left; subst e1 e2; exact ⟨rfl, rfl⟩
  · right; subst e1 e2; exact ⟨rfl, rfl⟩

theorem exists_good (j : ℕ) (hj : 5 ≤ j) :
    ∃ p, p.Prime ∧ 3 ≤ p ∧ 2 * p ^ 2 ≤ 2 ^ j ∧ 2 ^ j ≤ 8 * p ^ 2 := by
  have h16 : 16 ≤ 2 ^ (j - 1) := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpow : 2 ^ j = 2 * 2 ^ (j - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  set m := Nat.sqrt (2 ^ (j - 1)) with hm
  have hm4 : 4 ≤ m := Nat.le_sqrt.mpr (by omega)
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (m / 2) (by omega)
  refine ⟨p, hp, by omega, ?_, ?_⟩
  · have hpm : p ≤ m := by omega
    have hmm : m * m ≤ 2 ^ (j - 1) := Nat.sqrt_le _
    have hpp : p * p ≤ m * m := Nat.mul_le_mul hpm hpm
    nlinarith
  · have hlt2 : 2 ^ (j - 1) < (m + 1) * (m + 1) := Nat.lt_succ_sqrt _
    have h2p : m + 1 ≤ 2 * p := by omega
    have hsq : (m + 1) * (m + 1) ≤ (2 * p) * (2 * p) := Nat.mul_le_mul h2p h2p
    nlinarith

end Erdos1191SidonBlocks

open Erdos1191SidonBlocks in
theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R2.H1 := by
  have hex : ∀ j : ℕ, ∃ p : ℕ, 5 ≤ j →
      (p.Prime ∧ 3 ≤ p ∧ 2 * p ^ 2 ≤ 2 ^ j ∧ 2 ^ j ≤ 8 * p ^ 2) := by
    intro j
    by_cases hj : 5 ≤ j
    · obtain ⟨p, hp⟩ := exists_good j hj
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose P hP using hex
  refine ⟨0, 5, fun j => if 5 ≤ j then block j (P j) else ∅, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : 5 ≤ j
    · dsimp only; rw [if_pos hj]
      exact block_subset (hP j hj).2.2.1
    · dsimp only; rw [if_neg hj]
      exact Finset.empty_subset _
  · intro j
    by_cases hj : 5 ≤ j
    · dsimp only; rw [if_pos hj]
      exact block_sidon (hP j hj).1 (hP j hj).2.1
    · dsimp only; rw [if_neg hj]
      intro a ha
      simp at ha
  · intro j hj
    dsimp only
    rw [if_pos hj, block_card (by have := (hP j hj).2.1; omega)]
    obtain ⟨_, _, _, h8⟩ := hP j hj
    have h6 : 6 ≤ j + 1 := by omega
    have hb : 8 ≤ (j + 1) ^ (2 * (0 + 1)) := by
      calc 8 ≤ 6 ^ 2 := by norm_num
        _ ≤ (j + 1) ^ 2 := Nat.pow_le_pow_left h6 2
    calc 2 ^ j ≤ 8 * P j ^ 2 := h8
      _ ≤ (j + 1) ^ (2 * (0 + 1)) * P j ^ 2 := Nat.mul_le_mul_right _ hb
      _ = P j ^ 2 * (j + 1) ^ (2 * (0 + 1)) := Nat.mul_comm _ _
