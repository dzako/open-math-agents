import OMAReductions.R_mo_446494_R1

/-!
# Four integer-valued cubes, normalized without a degree cutoff

The normalization follows the translation in MathOverflow 446494 and the
unit dilation in mo-446494.R2.H2.R1 by @alecsadl3r-eng. For a slope prime
to three, arrange residues 4, 5 and 7 modulo 9 at inputs 0, 1 and 3.
All four polynomials must change residue from 1 to 2 on the first step,
and at least three must change residue even on the step from 0 to 3.
The latter rules out two polynomials with denominators prime to three.
Every pair sum is nonzero. Its degree plus twice the larger degree of
the pair must agree with the corresponding number for the other pair.
The remaining question has no slope or intercept parameters.
-/

namespace OMA.R_mo_446494_R1_H2_R1

open Polynomial

private lemma unit_inverse (P : ℤ) (hp : ¬ (3 : ℤ) ∣ P) :
    ∃ h : ℤ, P*h % 9 = 1 := by
  have h : P % 9 = 1 ∨ P % 9 = 2 ∨ P % 9 = 4 ∨ P % 9 = 5 ∨ P % 9 = 7 ∨ P % 9 = 8 := by omega
  rcases h with h | h | h | h | h | h
  · exact ⟨1, by omega⟩
  · exact ⟨5, by omega⟩
  · exact ⟨7, by omega⟩
  · exact ⟨2, by omega⟩
  · exact ⟨4, by omega⟩
  · exact ⟨8, by omega⟩

private lemma linear_degree (u v : ℚ) : (C u * X + C v).natDegree ≤ 1 := by
  exact natDegree_add_le_of_degree_le
    (by simpa using (natDegree_mul_le (p := C u) (q := (X : ℚ[X])))) (by simp)

private lemma pair_ne {A B : ℚ[X]} {u v : ℤ}
    (hu : A.eval 0 = (u : ℚ)) (hv : B.eval 0 = (v : ℚ))
    (h : u % 3 = 1) (k : v % 3 = 1) : A + B ≠ 0 := by
  intro e
  have eq := congrArg (eval 0) e
  rw [eval_add, hu, hv, eval_zero] at eq
  have z : u + v = 0 := by exact_mod_cast eq
  omega

/-- Restrictions imposed by the three fibers, with any ordering of the four coordinates. -/
def H1 : Prop :=
  ∀ w : Fin 4 → ℤ → ℤ,
    (∑ i, w i 0 ^ 3) % 9 = 4 →
    (∑ i, w i 1 ^ 3) % 9 = 5 →
    (∑ i, w i 3 ^ 3) % 9 = 7 →
    (∀ i, w i 0 % 3 = 1 ∧ w i 1 % 3 = 2) ∧
    ∀ σ : Equiv.Perm (Fin 4), w (σ 0) 3 % 3 ≠ 1 ∨ w (σ 1) 3 % 3 ≠ 1

/-- A degree identity for complementary pairs of cubes. -/
def H2 : Prop :=
  ∀ A B D E : ℚ[X], A + B ≠ 0 → D + E ≠ 0 →
    (A^3+B^3+(D^3+E^3)).natDegree ≤ 1 →
    (A+B).natDegree + 2 * max A.natDegree B.natDegree =
    (D+E).natDegree + 2 * max D.natDegree E.natDegree

/-- It remains to rule out cancellation to degree one under all the restrictions. -/
def H3 : Prop :=
  ∀ (f : Fin 4 → ℚ[X]) (w : Fin 4 → ℤ → ℤ),
    (∀ i (z : ℤ), (f i).eval (z : ℚ) = (w i z : ℚ)) →
    (∀ i, w i 0 % 3 = 1 ∧ w i 1 % 3 = 2) →
    (∀ σ : Equiv.Perm (Fin 4), w (σ 0) 3 % 3 ≠ 1 ∨ w (σ 1) 3 % 3 ≠ 1) →
    (∀ σ : Equiv.Perm (Fin 4),
      (f (σ 0) + f (σ 1)).natDegree + 2 * max (f (σ 0)).natDegree (f (σ 1)).natDegree =
      (f (σ 2) + f (σ 3)).natDegree + 2 * max (f (σ 2)).natDegree (f (σ 3)).natDegree) →
    2 ≤ (∑ i, f i ^ 3).natDegree

theorem main : H1 → H2 → H3 → OMA.R_mo_446494_R1.H2 := by
  intro residues balance rest a P Q integer _ eq
  by_contra hp
  obtain ⟨h, hh⟩ := unit_inverse P hp
  let s := h * (4 - Q)
  have hs : (P*s+Q) % 9 = 4 := by
    have d : 9 ∣ P*h-1 := by omega
    obtain ⟨k,hk⟩ := d
    have he : P*s+Q = 4+9*(k*(4-Q)) := by
      dsimp [s]
      linear_combination (4-Q) * hk
    omega
  let t : ℚ[X] := C (h : ℚ) * X + C (s : ℚ)
  let f (i : Fin 4) := (a i).comp t
  choose v hv using integer
  let w (i : Fin 4) (z : ℤ) := v i (h*z+s)
  have val (i : Fin 4) (z : ℤ) : (f i).eval (z : ℚ) = (w i z : ℚ) := by
    simp [f, eval_comp, t, w, ← hv]
  have sums (z : ℤ) : (∑ i, w i z ^ 3) = P*h*z+(P*s+Q) := by
    have he := congrArg (eval ((h*z+s : ℤ) : ℚ)) eq
    simp only [eval_finsetSum, eval_pow, hv, eval_add, eval_mul, eval_C, eval_X] at he
    have h' : (∑ i, w i z ^ 3) = P*(h*z+s)+Q := by
      dsimp [w]
      exact_mod_cast he
    rw [h']; ring
  obtain ⟨start, jump⟩ := residues w (by rw [sums]; omega)
    (by rw [sums]; omega) (by rw [sums]; omega)
  have deg : (∑ i, f i ^ 3).natDegree ≤ 1 := by
    have he : ∑ i, f i ^ 3 = C ((P : ℚ)*h) * X + C ((P : ℚ)*s + Q) := by
      calc
        _ = (∑ i, a i ^ 3).comp t := by simp [f, sum_comp, pow_comp]
        _ = _ := by rw [eq]; simp [add_comp, mul_comp, t, map_add, map_mul]; ring
    rw [he]
    exact linear_degree _ _
  have nz (i j : Fin 4) : f i + f j ≠ 0 :=
    pair_ne (by simpa using val i 0) (by simpa using val j 0) (start i).1 (start j).1
  have large := rest f w val start jump (by
    intro σ
    apply balance _ _ _ _ (nz _ _) (nz _ _)
    have he := Equiv.sum_comp σ (fun i => f i ^ 3)
    rw [Fin.sum_univ_four] at he
    rw [← he] at deg
    rwa [← add_assoc])
  omega

end OMA.R_mo_446494_R1_H2_R1
