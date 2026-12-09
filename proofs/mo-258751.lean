import OMAStatements.S_mo_258751
import Mathlib

/-!
Disproof for mo-258751: not every homomorphism from the binary dihedral group `Q_8` to `SU(2)`
factors through the standard embedding `ι : Q_8 → SU(2)` followed by a homomorphism
`SU(2) → SU(2)`.

Credit: the answer at https://mathoverflow.net/questions/258751 notes that, already for
cyclic groups, there are homomorphisms to `G` not arising from homomorphisms `SL_2 → G`. The
counterexample below, for the binary dihedral group, is elementary and written for this file.

* Let `ψ : Q_8 → SU(2)` be the sign character with kernel `⟨a 1⟩`: `ψ (a k) = 1` and
  `ψ (xa k) = -1`. Its values are central, so it is a homomorphism.
* If `ψ = φ ∘ ι`, then `φ A = ψ (a 1) = 1` and `φ X = ψ (xa 0) = -1`.
* But `A` and `X` are conjugate in `SU(2)`: `g A = X g` for `g = (1 + i + j + k) / 2`, i.e.
  `g = !![(1 + i)/2, (1 + i)/2; (-1 + i)/2, (1 - i)/2]`. Hence `φ X = φ g * φ A * (φ g)⁻¹ = 1`,
  a contradiction. Continuity of `φ` is not used, so even abstract homomorphisms fail.
-/

open OMA.S_mo_258751

namespace OMA.P_mo_258751

/-- `-1` lies in `SU(2)`. -/
theorem negOne_mem : (-1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · simp
  · simp [Matrix.det_neg]

/-- The central element `-1` of `SU(2)`. -/
def mOne : SU2 := ⟨-1, negOne_mem⟩

theorem mOne_mul_mOne : mOne * mOne = 1 := by
  apply Subtype.ext
  show (-1 : Matrix (Fin 2) (Fin 2) ℂ) * (-1) = 1
  simp

theorem mOne_ne_one : mOne ≠ 1 := by
  intro h
  have h2 := congrArg (fun M : SU2 => (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  change (-1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 at h2
  simp at h2
  norm_num at h2

/-- The sign character of `Q_8` with kernel `⟨a 1⟩`, as a function. -/
def psiFun : QuaternionGroup 2 → SU2
  | QuaternionGroup.a _ => 1
  | QuaternionGroup.xa _ => mOne

/-- The sign character as a homomorphism `Q_8 →* SU(2)`. -/
def psi : QuaternionGroup 2 →* SU2 where
  toFun := psiFun
  map_one' := rfl
  map_mul' := by
    rintro (i | i) (j | j) <;> simp [psiFun, mOne_mul_mOne]

/-- The conjugating element `(1 + i + j + k) / 2`, as a matrix. -/
noncomputable def matG : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩; ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩]

theorem matG_mem : matG ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matG, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.ext_iff] <;>
      norm_num
  · simp [matG, Matrix.det_fin_two, Complex.ext_iff] <;> norm_num

noncomputable def G : SU2 := ⟨matG, matG_mem⟩

theorem G_mul_A : G * A = X * G := by
  apply Subtype.ext
  show matG * !![Complex.I, 0; 0, -Complex.I] = !![(0 : ℂ), 1; -1, 0] * matG
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matG, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num

theorem val_one_four : (1 : ZMod (2 * 2)).val = 1 := by decide

end OMA.P_mo_258751

open OMA.P_mo_258751 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258751.main) := by
  intro hmain
  obtain ⟨φ, -, hφ⟩ := hmain psi
  have hA : φ A = 1 := by
    have h := hφ (QuaternionGroup.a 1)
    have e : iota (QuaternionGroup.a 1) = A := by
      simp only [iota, val_one_four, pow_one]
    rw [e] at h
    exact h.symm
  have hX : φ X = mOne := by
    have h := hφ (QuaternionGroup.xa 0)
    have e : iota (QuaternionGroup.xa 0) = X := by
      simp [iota]
    rw [e] at h
    exact h.symm
  have hc : φ G * φ A = φ X * φ G := by
    rw [← map_mul, ← map_mul, G_mul_A]
  rw [hA, hX, mul_one] at hc
  have : mOne = 1 := by
    have h2 := congrArg (fun t => t * (φ G)⁻¹) hc
    simpa using h2.symm
  exact mOne_ne_one this
