import OMAStatements.S_oeis_a282679

section Disproof_oeis_a282679
open OMA.S_oeis_a282679

def applyR (r : ℕ) (c n s w e : Bool) : Bool :=
  Nat.testBit r (c.toNat + 2 * (w.toNat + e.toNat + n.toNat + s.toNat))

-- Each bit is one cell. The rule depends on whether zero, at least two,
-- or all four neighbors are on; the two rule tables differ only at an isolated on cell.
def updateBits (alt : Bool) (width c north south west east : ℕ) : ℕ :=
  let empty := (2 ^ width - 1) ^^^ (north ||| south ||| west ||| east)
  let pairs := (north &&& south) ||| (west &&& east) ||| ((north ||| south) &&& (west ||| east))
  let full := north &&& south &&& west &&& east
  (empty ||| pairs) ^^^ (c &&& (full ||| (if alt then empty else 0)))

lemma updateBits_spec (alt : Bool) (width c north south west east i : ℕ) (hi : i < width) :
    (updateBits alt width c north south west east).testBit i =
      applyR (if alt then 497 else 499) (c.testBit i) (north.testBit i) (south.testBit i)
        (west.testBit i) (east.testBit i) := by
  cases alt <;> simp [updateBits, hi]
  all_goals
    generalize c.testBit i = C
    generalize north.testBit i = N
    generalize south.testBit i = S
    generalize west.testBit i = W
    generalize east.testBit i = E
    revert C N S W E
    decide

-- The initial rectangle [-2n,n] × [-n,n] contains the dependency region of the final axis.
-- Each update removes one layer on all sides, shifting bit zero one cell to the right.
def rows (alt : Bool) (n : ℕ) : ℕ → List ℕ
  | 0 => (List.range (2 * n + 1)).map fun j => if j = n then 2 ^ n else 0
  | t + 1 =>
    let prev := rows alt n t
    (List.range (2 * (n - (t + 1)) + 1)).map fun j =>
      let north := prev.getD j 0
      let center := prev.getD (j + 1) 0
      let south := prev.getD (j + 2) 0
      updateBits alt (n + 2 * (n - (t + 1)) + 1) (center >>> 1) (north >>> 1)
        (south >>> 1) center (center >>> 2)

lemma rows_correct (alt : Bool) (n t : ℕ) (ht : t ≤ n) :
    ∀ j < 2 * (n - t) + 1, ∀ i < n + 2 * (n - t) + 1,
      ((rows alt n t).getD j 0).testBit i =
        state (if alt then 497 else 499) t ((i : ℤ) + t - n) ((j : ℤ) + t - n) := by
  induction t with
  | zero =>
    intro j hj i _
    simp only [rows, state, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (show j < 2 * n + 1 by omega)]
    by_cases h : j = n
    · simp [h, Nat.testBit_two_pow]
      omega
    · simp [h]
      omega
  | succ t ih =>
    intro j hj i hi
    simp only [rows, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
    simp only [Option.map_some, Option.getD_some, ← List.getD_eq_getElem?_getD]
    rw [updateBits_spec _ _ _ _ _ _ _ _ hi]
    simp only [Nat.testBit_shiftRight]
    repeat rw [ih (by omega) _ (by omega) _ (by omega)]
    simp only [state, step, applyR, Nat.cast_succ]
    congr 1
    congr 1 <;> push_cast <;> ring_nf

def axis (alt : Bool) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (((rows alt n n).getD 0 0).testBit i).toNat * 10 ^ (n - i)

lemma axis_correct (alt : Bool) (n : ℕ) : xaxisRight10 (if alt then 497 else 499) n = axis alt n := by
  unfold xaxisRight10 axis
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := rows_correct alt n n le_rfl 0 (by simp) i (by simpa using hi)
  have hx : (i : ℤ) + n - n = i := by ring
  simpa [hx] using congrArg (fun cell : Bool => cell.toNat * 10 ^ (n - i)) h.symm

end Disproof_oeis_a282679

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a282679.main) := fun h =>
  absurd ((axis_correct false 39).symm.trans ((h 39 (by decide)).trans (axis_correct true 39)))
    (by decide +kernel)
