import OMAStatements.S_mo_76628
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Proof of non-UFD property of `ℤ[√-d]` for `d > 1` with `d ≡ 1 (mod 4)`

We show that `2` is irreducible in `ℤ[√-d]` (because `d ≥ 5` forces any element of norm
at most `4` to lie in `ℤ`), whereas `2 ∣ (1 + √-d)(1 - √-d) = 1 + d` while `2` divides
neither factor, violating primality of irreducibles in a unique factorization domain.
-/

namespace OMA.S_mo_76628_proof

private def normSq {d : ℕ} (z : ℤ√(-(d : ℤ))) : ℤ :=
  z.re ^ 2 + (d : ℤ) * z.im ^ 2

private lemma normSq_mul {d : ℕ} (x y : ℤ√(-(d : ℤ))) :
    normSq (x * y) = normSq x * normSq y := by
  dsimp [normSq]
  simp
  ring

private lemma irreducible_two {d : ℕ} (hd1 : 1 < d) (hd4 : d % 4 = 1) :
    Irreducible (2 : ℤ√(-(d : ℤ))) := by
  have hd5 : (5 : ℤ) ≤ d := by omega
  have h2 : normSq (2 : ℤ√(-(d : ℤ))) = 4 := by
    dsimp [normSq]
    simp
  have h1 : normSq (1 : ℤ√(-(d : ℤ))) = 1 := by
    dsimp [normSq]
    simp
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩
    have hmul : (2 : ℤ√(-(d : ℤ))) * (u⁻¹ : (ℤ√(-(d : ℤ)))ˣ) = 1 := by
      rw [← hu]
      exact u.mul_inv
    have hnorm := congrArg normSq hmul
    rw [normSq_mul, h2, h1] at hnorm
    omega
  · intro x y hxy
    have hnorm := congrArg normSq hxy
    rw [normSq_mul, h2] at hnorm
    have hx0 : 0 ≤ normSq x := by
      dsimp [normSq]
      positivity
    have hy0 : 0 ≤ normSq y := by
      dsimp [normSq]
      positivity
    have hx1 : 1 ≤ normSq x := by
      by_contra h
      have hx_z : normSq x = 0 := by omega
      rw [hx_z, zero_mul] at hnorm
      omega
    have hy1 : 1 ≤ normSq y := by
      by_contra h
      have hy_z : normSq y = 0 := by omega
      rw [hy_z, mul_zero] at hnorm
      omega
    have hx_le : normSq x ≤ 4 := by nlinarith
    have hy_le : normSq y ≤ 4 := by nlinarith
    have hx_im : x.im = 0 := by
      by_contra him
      have him2 : 1 ≤ x.im ^ 2 := by
        rcases (by omega : x.im ≤ -1 ∨ 1 ≤ x.im) with h | h <;> nlinarith
      have hx2 : 0 ≤ x.re ^ 2 := sq_nonneg x.re
      dsimp [normSq] at hx_le
      nlinarith
    have hy_im : y.im = 0 := by
      by_contra him
      have him2 : 1 ≤ y.im ^ 2 := by
        rcases (by omega : y.im ≤ -1 ∨ 1 ≤ y.im) with h | h <;> nlinarith
      have hy2 : 0 ≤ y.re ^ 2 := sq_nonneg y.re
      dsimp [normSq] at hy_le
      nlinarith
    have hx_eq : normSq x = x.re ^ 2 := by
      dsimp [normSq]
      rw [hx_im]
      ring
    have hy_eq : normSq y = y.re ^ 2 := by
      dsimp [normSq]
      rw [hy_im]
      ring
    rw [hx_eq] at hnorm hx_le
    rw [hy_eq] at hnorm hy_le
    have hx_bnd : -2 ≤ x.re ∧ x.re ≤ 2 := by constructor <;> nlinarith
    have hy_bnd : -2 ≤ y.re ∧ y.re ≤ 2 := by constructor <;> nlinarith
    have hre : x.re = 1 ∨ x.re = -1 ∨ y.re = 1 ∨ y.re = -1 := by
      rcases hx_bnd with ⟨hx1', hx2'⟩
      rcases hy_bnd with ⟨hy1', hy2'⟩
      interval_cases x.re <;> interval_cases y.re <;> omega
    rcases hre with h | h | h | h
    · left
      have hx : x = 1 := by ext <;> simp [h, hx_im]
      rw [hx]
      exact isUnit_one
    · left
      have hx : x = -1 := by ext <;> simp [h, hx_im]
      rw [hx]
      exact isUnit_one.neg
    · right
      have hy : y = 1 := by ext <;> simp [h, hy_im]
      rw [hy]
      exact isUnit_one
    · right
      have hy : y = -1 := by ext <;> simp [h, hy_im]
      rw [hy]
      exact isUnit_one.neg

end OMA.S_mo_76628_proof

open OMA.S_mo_76628_proof in
theorem OMA.solution : type_of% @OMA.S_mo_76628.main := by
  intro d hd1 hd4 hdom hufd
  let _ : IsDomain (ℤ√(-(d : ℤ))) := hdom
  let _ : UniqueFactorizationMonoid (ℤ√(-(d : ℤ))) := hufd
  have hp : Prime (2 : ℤ√(-(d : ℤ))) := (irreducible_two hd1 hd4).prime
  have hdvd : (2 : ℤ√(-(d : ℤ))) ∣ (⟨1, 1⟩ : ℤ√(-(d : ℤ))) * ⟨1, -1⟩ := by
    refine ⟨⟨((d : ℤ) + 1) / 2, 0⟩, ?_⟩
    ext
    · simp
      omega
    · simp
  rcases hp.dvd_or_dvd hdvd with ⟨z, hz⟩ | ⟨z, hz⟩
  · have hre := congrArg Zsqrtd.re hz
    simp at hre
    omega
  · have hre := congrArg Zsqrtd.re hz
    simp at hre
    omega
