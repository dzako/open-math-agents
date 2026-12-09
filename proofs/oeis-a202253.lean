import OMAStatements.S_oeis_a202253

/- R. H. Hardin's arrays and Clark Kimberling's formula (OEIS A202253).
Statement #12969, original proof #16968. The shifted differences have a common
residue r modulo three. Their two quotients i,j independently index a square. -/
open Finset OMA.S_oeis_a202253

private noncomputable def side (n : ℕ) (r : ℤ) := Icc (0 : ℤ) ((2 * (n : ℤ) - r) / 3)

private theorem grids (n : ℕ) : a n =
    ∑ r ∈ Icc (0 : ℤ) 2, (side n r).card ^ 2 := by
  let grid := (Icc (0 : ℤ) 2).sigma (fun r => side n r ×ˢ side n r)
  have count : (arrays n).card = grid.card := by
    apply card_nbij'
      (fun (x,y,z) => (⟨(x-y+n)%3, ( (x-y+n)/3, (y-z+n)/3 )⟩ : Σ _ : ℤ, ℤ × ℤ))
      (fun ⟨r,i,j⟩ => (2*i+j+r-n, j-i, n-i-2*j-r))
    · rintro ⟨x,y,z⟩ h
      simp [grid, arrays, side] at h ⊢
      omega
    · rintro ⟨r,i,j⟩ h
      simp [grid, arrays, side] at h ⊢
      omega
    · rintro ⟨x,y,z⟩ h
      simp [arrays] at h
      simp only [Prod.mk.injEq]
      omega
    · rintro ⟨r,i,j⟩ h
      simp [grid, side] at h
      have hr : (2*i+j+r-(n:ℤ)-(j-i)+n)%3 = r := by omega
      have hi : (2*i+j+r-(n:ℤ)-(j-i)+n)/3 = i := by omega
      have hj : (j-i-((n:ℤ)-i-2*j-r)+n)/3 = j := by omega
      dsimp only
      rw [hr, hi, hj]
  simpa [a, grid, card_sigma, card_product, pow_two] using count

theorem OMA.solution : type_of% @OMA.S_oeis_a202253.main := by
  intro n hn
  have sizes (r : ℕ) (hr : r ≤ 2) : (side n r).card = (2*n+3-r)/3 := by
    rw [side, Int.card_Icc]
    omega
  rw [grids, show Icc (0 : ℤ) 2 = {0, 1, 2} by decide]
  norm_num only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.sum_singleton, not_false_eq_true, or_self]
  have h0 := sizes 0 (by decide)
  have h1 := sizes 1 (by decide)
  have h2 := sizes 2 (by decide)
  norm_num only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2
  rw [h0, h1, h2]
  obtain ⟨k,s,hs,rfl⟩ : ∃ k s : ℕ, s < 3 ∧ n = 3*k+s :=
    ⟨n/3, n%3, by omega, by omega⟩
  have div (r : ℕ) (hr : r ≤ 2) : (2*(3*k+s)+3-r)/3 = 2*k+(2*s+3-r)/3 := by omega
  rw [div 0 (by decide), div 1 (by decide), div 2 (by decide),
    show 2*(3*k+s)^2+2*(3*k+s) = (2*s^2+2*s) + (6*k^2+4*k*s+2*k)*3 by ring,
    Nat.add_mul_div_right _ _ (by decide)]
  interval_cases s <;> norm_num <;> ring
