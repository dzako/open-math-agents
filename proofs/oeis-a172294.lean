import OMAStatements.S_oeis_a172294
import Mathlib

namespace OMA.P_oeis_a172294

open OMA.S_oeis_a172294

private theorem radius_bounds {n : ℕ} (hn : 0 < n) :
    0 < radius n ∧ shellStart (radius n) ≤ n ∧ n < shellStart (radius n + 1) := by
  have hs : 1 ≤ Nat.sqrt n := Nat.le_sqrt'.2 (by simpa using Nat.succ_le_of_lt hn)
  unfold radius shellStart
  exact ⟨by omega, Nat.le_sqrt'.1 (by omega), Nat.sqrt_lt'.1 (by omega)⟩

private theorem radius_eq_of_bounds {n r : ℕ} (hr : 0 < r)
    (hlo : shellStart r ≤ n) (hhi : n < shellStart (r + 1)) : radius n = r := by
  have h₁ : 2 * r - 1 ≤ Nat.sqrt n := Nat.le_sqrt'.2 hlo
  have h₂ : Nat.sqrt n < 2 * (r + 1) - 1 := Nat.sqrt_lt'.2 hhi
  unfold radius
  omega

private theorem shellStart_next {r : ℕ} (hr : 0 < r) :
    shellStart (r + 1) = shellStart r + 8 * r := by
  have h : 2 * r - 1 + 1 = 2 * r := by omega
  unfold shellStart
  rw [show 2 * (r + 1) - 1 = (2 * r - 1) + 2 by omega]
  nlinarith only [h]

private theorem shellPosition_succ {r t : ℕ} (hr : 0 < r) (ht : t + 1 < 8 * r) :
    adjacent (shellPosition r t) (shellPosition r (t + 1)) := by
  unfold shellPosition adjacent
  split_ifs
  all_goals first
    | omega
    | refine Or.inl ⟨rfl, Or.inl ?_⟩
      omega
    | refine Or.inl ⟨rfl, Or.inr ?_⟩
      omega
    | refine Or.inr ⟨rfl, Or.inl ?_⟩
      omega
    | refine Or.inr ⟨rfl, Or.inr ?_⟩
      omega

private theorem shellPosition_exit {r t : ℕ} (hr : 0 < r) (ht : t + 1 = 8 * r) :
    adjacent (shellPosition r t) (shellPosition (r + 1) 0) := by
  have h₂ : ¬ t < 2 * r := by omega
  have h₄ : ¬ t < 4 * r := by omega
  have h₆ : ¬ t < 6 * r := by omega
  have hs : 0 < 2 * (r + 1) := by omega
  simp [shellPosition, h₂, h₄, h₆, hs, adjacent]
  omega

private theorem consecutive (n : ℕ) :
    adjacent (spiralPosition n) (spiralPosition (n + 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold adjacent
    decide
  let r := radius n
  obtain ⟨hr, hlo, hhi⟩ : 0 < r ∧ shellStart r ≤ n ∧ n < shellStart (r + 1) := radius_bounds hn
  let t := n - shellStart r
  have hnt : shellStart r + t = n := by
    dsimp [t]
    omega
  have hend := shellStart_next hr
  have hn' : n + 1 ≠ 0 := by omega
  simp only [spiralPosition, if_neg hn.ne', if_neg hn']
  change adjacent (shellPosition r t)
    (shellPosition (radius (n + 1)) (n + 1 - shellStart (radius (n + 1))))
  by_cases hsame : n + 1 < shellStart (r + 1)
  · have hrad := radius_eq_of_bounds hr (by omega : shellStart r ≤ n + 1) hsame
    have hoff : n + 1 - shellStart r = t + 1 := by omega
    rw [hrad, hoff]
    exact shellPosition_succ hr (by omega)
  · have hcross : n + 1 = shellStart (r + 1) := by omega
    have hr' : 0 < r + 1 := by omega
    have hnext : n + 1 < shellStart (r + 1 + 1) := by
      rw [hcross, shellStart_next hr']
      omega
    have hrad := radius_eq_of_bounds hr' hcross.ge hnext
    have hoff : n + 1 - shellStart (r + 1) = 0 := by omega
    rw [hrad, hoff]
    exact shellPosition_exit hr (by omega)

private theorem adjacent_symm {a b : ℤ × ℤ} (h : adjacent a b) : adjacent b a := by
  rcases h with ⟨hxy, hstep⟩ | ⟨hyx, hstep⟩
  · exact Or.inl ⟨hxy.symm, hstep.symm⟩
  · exact Or.inr ⟨hyx.symm, hstep.symm⟩

theorem twinPrimes_of_jewels_infinite (hj : jewels.Infinite) :
    {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro b
  obtain ⟨n, hn, hbn⟩ := hj.exists_gt (b + 1)
  change (∀ m : ℕ, adjacent (spiralPosition n) (spiralPosition m) → m.Prime) at hn
  have hprev := consecutive (n - 1)
  rw [show n - 1 + 1 = n by omega] at hprev
  have hleft := hn (n - 1) (adjacent_symm hprev)
  have hright := hn (n + 1) (consecutive n)
  refine ⟨n - 1, ⟨hleft, ?_⟩, by omega⟩
  simpa only [show n - 1 + 2 = n + 1 by omega] using hright

end OMA.P_oeis_a172294

theorem OMA.solution : type_of% @OMA.S_oeis_a172294.main := by
  exact OMA.P_oeis_a172294.twinPrimes_of_jewels_infinite
