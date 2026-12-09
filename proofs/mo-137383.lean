import OMAStatements.S_mo_137383
import Mathlib

/-!
The statement is false. Take `ε = 1`, `k = 1` and the tuple `d = (0, 1)`. Its residues mod 2 cover
everything, so the local factor at `p = 2` vanishes and every partial product with `N ≥ 3` is `0`:
the only possible limit is `S = 0`. The bound then forces `primeTupleCount x d ≤ 0`, but `n = 2`
(with `2` and `3` prime) is counted as soon as `x ≥ 2`. Taking `x ≥ exp (exp 4)` makes the
condition `k + 1 ≤ (log log x)^(3/2)` hold.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137383.main) := by
  intro h
  obtain ⟨C, X, _, hX, hmain⟩ := h 1 one_pos
  have hxX : X ≤ max X (Real.exp (Real.exp 4)) := le_max_left _ _
  have hx4 : Real.exp (Real.exp 4) ≤ max X (Real.exp (Real.exp 4)) := le_max_right _ _
  generalize max X (Real.exp (Real.exp 4)) = x at hxX hx4
  have hx2 : (2:ℝ) ≤ x := hX.trans hxX
  have hxpos : 0 < x := by linarith
  have hlogx : Real.exp 4 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).2 hx4
  have hlog : 4 ≤ Real.log (Real.log x) :=
    (Real.le_log_iff_exp_le ((Real.exp_pos 4).trans_le hlogx)).2 hlogx
  have hk : ((1:ℕ):ℝ) + 1 ≤ Real.log (Real.log x) ^ ((1/2:ℝ) + 1) := by
    have h1 := Real.rpow_le_rpow_of_exponent_le (x := Real.log (Real.log x)) (by linarith)
      (show (1:ℝ) ≤ 1/2 + 1 by norm_num)
    rw [Real.rpow_one] at h1
    rw [Nat.cast_one]
    linarith
  have hd : StrictMono (![0, 1] : Fin (1 + 1) → ℤ) := by
    show ∀ a b : Fin (1 + 1), a < b → (![0, 1] : Fin (1 + 1) → ℤ) a < (![0, 1] : Fin (1 + 1) → ℤ) b
    decide
  have hcard : (Finset.univ.image
      (fun i => (![0, 1] : Fin (1 + 1) → ℤ) i % ((2:ℕ):ℤ))).card = 2 := by decide
  have hloc : OMA.S_mo_137383.localFactor (![0, 1] : Fin (1 + 1) → ℤ) 2 = 0 := by
    unfold OMA.S_mo_137383.localFactor
    rw [hcard]
    norm_num
  have hzero : ∀ N, 3 ≤ N → OMA.S_mo_137383.partialSeries (![0, 1] : Fin (1 + 1) → ℤ) N = 0 := by
    intro N hN
    unfold OMA.S_mo_137383.partialSeries
    exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), Nat.prime_two⟩)
      hloc
  have h0 : Filter.Tendsto (OMA.S_mo_137383.partialSeries (![0, 1] : Fin (1 + 1) → ℤ))
      Filter.atTop (nhds 0) := by
    refine Filter.Tendsto.congr' ?_
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (0:ℝ)) Filter.atTop (nhds 0))
    filter_upwards [Filter.eventually_ge_atTop 3] with N hN
    exact (hzero N hN).symm
  have hcount : 0 < OMA.S_mo_137383.primeTupleCount x (![0, 1] : Fin (1 + 1) → ℤ) := by
    unfold OMA.S_mo_137383.primeTupleCount
    refine Finset.card_pos.2 ⟨2, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by decide,
      Int.le_floor.2 (by exact_mod_cast hx2)⟩, Fin.forall_fin_two.2 ⟨⟨by decide, ?_⟩,
      ⟨by decide, ?_⟩⟩⟩⟩
    · rw [show (2 + (![0, 1] : Fin (1 + 1) → ℤ) 0).toNat = 2 by decide]
      exact Nat.prime_two
    · rw [show (2 + (![0, 1] : Fin (1 + 1) → ℤ) 1).toNat = 3 by decide]
      exact Nat.prime_three
  obtain ⟨S, hS, hbound⟩ := hmain x hxX 1 hk (![0, 1] : Fin (1 + 1) → ℤ) hd
  have hS0 : S = 0 := tendsto_nhds_unique hS h0
  rw [hS0, zero_mul, zero_mul, zero_div] at hbound
  have hpos : (0:ℝ) < OMA.S_mo_137383.primeTupleCount x (![0, 1] : Fin (1 + 1) → ℤ) := by
    exact_mod_cast hcount
  linarith
