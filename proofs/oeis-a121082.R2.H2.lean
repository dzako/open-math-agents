import OMAReductions.R_oeis_a121082_R2
import Mathlib

-- The reflection approach follows @JohannesDav on A121087.R1.H1.

private theorem foldSigns (S : ℤ → ℤ → ℤ → Prop)
    (hs : ∀ x y z, S x y z → S x (-y) z ∧ S y x z ∧
        S (x+2*(z-x-y)) (y+2*(z-x-y)) (z+2*(z-x-y)))
    (x y z : ℤ) (h : S |x| |y| z) : S x y z := by
  have flipX {a b : ℤ} (k : S a b z) : S (-a) b z :=
    (hs _ _ _ (hs _ _ _ (hs _ _ _ k).2.1).1).2.1
  have h' : S x |y| z := by
    rcases le_or_gt 0 x with hx|hx
    · rwa [abs_of_nonneg hx] at h
    · rw [abs_of_neg hx] at h
      simpa only [neg_neg] using flipX h
  rcases le_or_gt 0 y with hy|hy
  · rwa [abs_of_nonneg hy] at h'
  · rw [abs_of_neg hy] at h'
    simpa only [neg_neg] using (hs _ _ _ h').1

theorem OMA.solution : OMA.R_oeis_a121082_R2.H2 := by
  intro a b c eq pos S root hs
  generalize he : c.toNat = n
  induction n using Nat.strong_induction_on generalizing a b c with
  | h n ih =>
    apply foldSigns S hs
    let x := |a|
    let y := |b|
    change S x y c
    have hx : 0 ≤ x := abs_nonneg _
    have hy : 0 ≤ y := abs_nonneg _
    have q : x^2 + y^2 + 1 = c^2 := by simpa [x,y,sq_abs] using eq
    by_cases wall : x + y ≤ c
    · by_cases zero : x+y = 0
      · have hx0 : x = 0 := by omega
        have hy0 : y = 0 := by omega
        rw [hx0,hy0] at q
        have hc1 : c = 1 := by nlinarith
        rwa [hx0,hy0,hc1]
      have ge : c ≤ x + y := by
        by_contra! h
        have hsq : (x+y+1)^2 ≤ c^2 := sq_le_sq' (by omega) (by omega)
        have hpos : 1 ≤ x+y := by omega
        nlinarith [mul_nonneg hx hy]
      have hc : c = x+y := by omega
      rw [hc] at q
      have impossible : 2*(x*y) = 1 := by linarith
      omega
    · let u := 2*(c-x-y)
      have hz : 0 < c+u := by
        by_contra! h
        unfold u at h
        have cmp : (3*c)^2 ≤ (2*(x+y))^2 := sq_le_sq' (by omega) (by omega)
        nlinarith [sq_nonneg (x-y)]
      have small : (c+u).toNat < n := by unfold u; omega
      have hq : (x+u)^2 + (y+u)^2 + 1 = (c+u)^2 := by unfold u; linarith
      have k := ih _ small _ _ _ hq hz rfl
      convert! (hs _ _ _ k).2.2 using 1 <;> unfold u <;> ring
