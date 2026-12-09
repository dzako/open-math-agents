import OMAStatements.S_arxiv_2003_09570
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_09570.main := by
  intro B _ S V U _ hS _ hiso hcomm hsum n z hz
  letI := CStarAlgebra.spectralOrder B
  letI := CStarAlgebra.spectralOrderedRing B
  set v := V n with hv
  set w : ℤ → B := fun a => ((U ^ a : unitary B) : B) with hw
  have wadd : ∀ a b, w (a + b) = w a * w b := fun a b => by simp [hw, zpow_add]
  have w0 : w 0 = 1 := by simp [hw]
  have wstar : ∀ a, star (w a) = w (-a) := fun a => by
    show star ((U ^ a : unitary B) : B) = ((U ^ (-a) : unitary B) : B)
    rw [zpow_neg, ← Unitary.star_eq_inv, Unitary.coe_star]
  have wnat : ∀ k : ℕ, ((U ^ k : unitary B) : B) = w k := fun k => by simp [hw, zpow_natCast]
  have hvv : star v * v = 1 := hiso n
  have h1 : v * w 1 = w (n : ℕ) * v := by
    have := hcomm n
    rw [wnat] at this
    simpa [hw] using this
  have F1 : ∀ q : ℤ, v * w q = w ((n : ℕ) * q) * v := by
    intro q
    induction q using Int.induction_on with
    | zero => simp [w0]
    | succ k ih =>
      rw [wadd, ← mul_assoc, ih, mul_assoc, h1, ← mul_assoc, ← wadd]
      congr 2 <;> ring
    | pred k ih =>
      have e : w (-((n : ℕ) : ℤ)) * w ((n : ℕ) : ℤ) = 1 := by rw [← wadd]; simp [w0]
      have e2 : w 1 * w (-1) = 1 := by rw [← wadd]; simp [w0]
      have hm1 : v * w (-1) = w (-((n : ℕ) : ℤ)) * v := by
        calc v * w (-1) = w (-((n : ℕ) : ℤ)) * (w ((n : ℕ) : ℤ) * v) * w (-1) := by
              rw [← mul_assoc, e, one_mul]
          _ = w (-((n : ℕ) : ℤ)) * (v * w 1) * w (-1) := by rw [h1]
          _ = w (-((n : ℕ) : ℤ)) * v * (w 1 * w (-1)) := by noncomm_ring
          _ = w (-((n : ℕ) : ℤ)) * v := by rw [e2, mul_one]
      rw [show -(k : ℤ) - 1 = -(k : ℤ) + -1 by ring, wadd, ← mul_assoc, ih, mul_assoc, hm1,
        ← mul_assoc, ← wadd]
      congr 2 <;> ring
  have hprod : ∀ a : ℤ, (star v * w a * v) * star (star v * w a * v) =
      star v * (w a * v * star v * star (w a)) * v := by
    intro a
    simp only [star_mul, star_star]
    noncomm_ring
  have hsum' : ∑ i ∈ Finset.range (n : ℕ),
      (star v * w i * v) * star (star v * w i * v) = 1 := by
    have := congrArg (fun x => star v * x * v) (hsum n)
    simp only [Finset.mul_sum, Finset.sum_mul, mul_one, hvv] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hprod, wnat]
  have hn1 : 1 < (n : ℕ) := hS n n.2
  obtain ⟨m, hm⟩ : ∃ m, (n : ℕ) = m + 1 := ⟨(n : ℕ) - 1, by omega⟩
  rw [hm, Finset.sum_range_succ'] at hsum'
  have hX0 : (star v * w ((0 : ℕ) : ℤ) * v) * star (star v * w ((0 : ℕ) : ℤ) * v) = 1 := by
    simp [w0, hvv]
  rw [hX0] at hsum'
  have hs0 : ∑ i ∈ Finset.range m,
      (star v * w ((i + 1 : ℕ) : ℤ) * v) * star (star v * w ((i + 1 : ℕ) : ℤ) * v) = 0 := by
    have := congrArg (fun x => x - 1) hsum'
    simpa using this
  have hnn : ∀ i ∈ Finset.range m,
      0 ≤ (star v * w ((i + 1 : ℕ) : ℤ) * v) * star (star v * w ((i + 1 : ℕ) : ℤ) * v) :=
    fun i _ => mul_star_self_nonneg _
  have hz0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hs0
  have hX : ∀ i < m, star v * w ((i + 1 : ℕ) : ℤ) * v = 0 := fun i hi =>
    (CStarRing.mul_star_self_eq_zero_iff _).1 (hz0 i (Finset.mem_range.2 hi))
  have hn0 : (0 : ℤ) < ((n : ℕ) : ℤ) := by omega
  have hr0 : 0 ≤ z % ((n : ℕ) : ℤ) := Int.emod_nonneg _ hn0.ne'
  have hrn : z % ((n : ℕ) : ℤ) < ((n : ℕ) : ℤ) := Int.emod_lt_of_pos _ hn0
  have hrne : z % ((n : ℕ) : ℤ) ≠ 0 := fun h => hz (Int.dvd_of_emod_eq_zero h)
  have hzdec : z = z % ((n : ℕ) : ℤ) + ((n : ℕ) : ℤ) * (z / ((n : ℕ) : ℤ)) := by
    have := Int.mul_ediv_add_emod z ((n : ℕ) : ℤ); linarith
  obtain ⟨i, hi⟩ : ∃ i : ℕ, z % ((n : ℕ) : ℤ) = ((i + 1 : ℕ) : ℤ) :=
    ⟨(z % ((n : ℕ) : ℤ)).toNat - 1, by omega⟩
  have him : i < m := by omega
  show star v * w z * v = 0
  calc star v * w z * v = star v * w (z % ((n : ℕ) : ℤ)) *
        (w (((n : ℕ) : ℤ) * (z / ((n : ℕ) : ℤ))) * v) := by
          conv_lhs => rw [hzdec]
          rw [wadd]
          noncomm_ring
    _ = star v * w (z % ((n : ℕ) : ℤ)) * (v * w (z / ((n : ℕ) : ℤ))) := by rw [F1]
    _ = (star v * w (z % ((n : ℕ) : ℤ)) * v) * w (z / ((n : ℕ) : ℤ)) := by noncomm_ring
    _ = 0 := by rw [hi, hX i him, zero_mul]
