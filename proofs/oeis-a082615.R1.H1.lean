import OMAReductions.R_oeis_a082615_R1

open OMA.S_oeis_a082615

theorem OMA.solution : OMA.R_oeis_a082615_R1.H1 := by
  classical
  intro x hx _ _ hfirst i
  induction i with
  | zero => exact hfirst
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    let y := next^[i] x
    have hy : HasNext y := ih
    have hs : y < next y ∧ IsPal (next y) ∧ IsPalPrime (Nat.gcd y (next y)) := by
      simpa only [next, dif_pos hy] using Nat.find_spec hy
    exact OMA.A082615.hasNext_of_factor (by omega : 0 < next y)
      ⟨_, hs.2.2, Nat.gcd_dvd_right y (next y)⟩
