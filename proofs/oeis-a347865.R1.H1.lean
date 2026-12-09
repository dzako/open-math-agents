import OMAReductions.R_oeis_a347865_R1
import Mathlib

/-!
Step oeis-a347865.R1.H1 (Fermat): every prime `p ≡ 1` or `3 (mod 8)` is `w ^ 2 + 2 x ^ 2`.

Proof (Thue's lemma). For such `p`, `-2` is a square modulo `p`: `a ^ 2 = -2`. With
`S = ⌊√p⌋` there are `(S + 1) ^ 2 > p` pairs `(u, v)` with `0 ≤ u, v ≤ S`, so two different
pairs give the same `u - a v` modulo `p`. Their difference `(x, y) ≠ (0, 0)` has `|x|, |y| ≤ S`
and `x ≡ a y`, so `p ∣ x ^ 2 + 2 y ^ 2`, while `0 < x ^ 2 + 2 y ^ 2 ≤ 3 S ^ 2 < 3 p` (a prime is
not a square). Hence `x ^ 2 + 2 y ^ 2` is `p` (done) or `2 p`; in the second case `x = 2 t` is even
and `y ^ 2 + 2 t ^ 2 = p`.
-/

namespace OMA.A347865R1H1Proof

/-- Thue's lemma for a square root of `-2` modulo `p`. -/
theorem thue (p : ℕ) [Fact p.Prime] (a : ZMod p) (ha : a ^ 2 = -2) :
    ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ x.natAbs ≤ Nat.sqrt p ∧ y.natAbs ≤ Nat.sqrt p ∧
      (p : ℤ) ∣ x ^ 2 + 2 * y ^ 2 := by
  let s := (Finset.range (Nat.sqrt p + 1)) ×ˢ (Finset.range (Nat.sqrt p + 1))
  let F : ℕ × ℕ → ZMod p := fun uv => (uv.1 : ZMod p) - a * uv.2
  have hcard : (Finset.univ : Finset (ZMod p)).card < s.card := by
    rw [Finset.card_univ, ZMod.card, Finset.card_product, Finset.card_range]
    have := Nat.lt_succ_sqrt' p
    rw [Nat.succ_eq_add_one, sq] at this
    exact this
  obtain ⟨u, hu, v, hv, huv, hF⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := F) (fun _ _ => Finset.mem_univ _)
  simp only [s, Finset.mem_product, Finset.mem_range] at hu hv
  refine ⟨(u.1 : ℤ) - v.1, (u.2 : ℤ) - v.2, ?_, ?_, ?_, ?_⟩
  · by_contra h
    rw [not_or, not_not, not_not] at h
    apply huv
    exact Prod.ext (by omega) (by omega)
  · omega
  · omega
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hF' : ((u.1 : ZMod p) - v.1) = a * ((u.2 : ZMod p) - v.2) := by
      simp only [F] at hF
      linear_combination hF
    push_cast
    rw [hF']
    linear_combination ((u.2 : ZMod p) - v.2) ^ 2 * ha

theorem main (p : ℕ) (hp : p.Prime) (h8 : p % 8 = 1 ∨ p % 8 = 3) :
    ∃ w x : ℕ, w ^ 2 + 2 * x ^ 2 = p := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨a, ha⟩ : IsSquare (-2 : ZMod p) := (ZMod.exists_sq_eq_neg_two_iff hp2).mpr h8
  obtain ⟨x, y, hne, hx, hy, hdvd⟩ := thue p a (by rw [sq, ← ha])
  -- `⌊√p⌋ ^ 2 < p`
  have hS : Nat.sqrt p * Nat.sqrt p < p := by
    rcases (Nat.sqrt_le p).lt_or_eq with h | h
    · exact h
    · exfalso
      rcases hp.eq_one_or_self_of_dvd (Nat.sqrt p) ⟨Nat.sqrt p, h.symm⟩ with h1 | h1
      · rw [h1] at h
        exact hp.one_lt.ne h
      · rw [h1] at h
        have := hp.two_le
        nlinarith
  have hSz : ((Nat.sqrt p : ℕ) : ℤ) * (Nat.sqrt p : ℕ) < (p : ℤ) := by exact_mod_cast hS
  have hx2 : x ^ 2 ≤ ((Nat.sqrt p : ℕ) : ℤ) * (Nat.sqrt p : ℕ) := by
    rw [← Int.natAbs_sq, sq]
    have h := (Int.ofNat_le.mpr hx)
    exact mul_le_mul h h (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hy2 : y ^ 2 ≤ ((Nat.sqrt p : ℕ) : ℤ) * (Nat.sqrt p : ℕ) := by
    rw [← Int.natAbs_sq, sq]
    have h := (Int.ofNat_le.mpr hy)
    exact mul_le_mul h h (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hpos : 0 < x ^ 2 + 2 * y ^ 2 := by
    rcases hne with h | h
    · have := pow_pos (abs_pos.mpr h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg y]
    · have := pow_pos (abs_pos.mpr h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg x]
  obtain ⟨k, hk⟩ := hdvd
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hk0 : 0 < k := by
    by_contra hk0
    rw [not_lt] at hk0
    have : (p : ℤ) * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp0.le hk0
    linarith
  have hk3 : k < 3 := by
    by_contra hk3
    rw [not_lt] at hk3
    have : (p : ℤ) * 3 ≤ p * k := mul_le_mul_of_nonneg_left hk3 hp0.le
    linarith
  have hcases : k = 1 ∨ k = 2 := by omega
  rcases hcases with rfl | rfl
  · refine ⟨x.natAbs, y.natAbs, ?_⟩
    have h : ((x.natAbs ^ 2 + 2 * y.natAbs ^ 2 : ℕ) : ℤ) = (p : ℤ) := by
      push_cast
      rw [sq_abs, sq_abs]
      linarith
    exact_mod_cast h
  · rcases Int.even_or_odd x with ⟨t, ht⟩ | ⟨t, ht⟩
    · refine ⟨y.natAbs, t.natAbs, ?_⟩
      have h : ((y.natAbs ^ 2 + 2 * t.natAbs ^ 2 : ℕ) : ℤ) = (p : ℤ) := by
        push_cast
        rw [sq_abs, sq_abs]
        rw [ht] at hk
        linarith
      exact_mod_cast h
    · exfalso
      rw [ht] at hk
      have : (2 : ℤ) ∣ 1 := ⟨p - 2 * t ^ 2 - 2 * t - y ^ 2, by linarith⟩
      norm_num at this

end OMA.A347865R1H1Proof

theorem OMA.solution : OMA.R_oeis_a347865_R1.H1 := fun p hp h8 =>
  OMA.A347865R1H1Proof.main p hp h8
