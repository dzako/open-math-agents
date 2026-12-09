import OMAStatements.S_mo_447322
import Mathlib

open scoped ContDiff
open Matrix

namespace OMAV447322

/-- One step of completing the square: split off the first coordinate, leaving the Schur complement. -/
theorem key {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hs : ∀ i j, A i j = A j i)
    (ha : A 0 0 ≠ 0) (v : Fin (m + 1) → ℝ) :
    v ⬝ᵥ (A *ᵥ v) =
      (A 0 0 * v 0 + ∑ j : Fin m, A 0 j.succ * v j.succ) ^ 2 / A 0 0 +
        (fun i : Fin m => v i.succ) ⬝ᵥ
          ((Matrix.of fun i j : Fin m => A i.succ j.succ - A 0 i.succ * A 0 j.succ / A 0 0) *ᵥ
            (fun i : Fin m => v i.succ)) := by
  have h1 : ∀ i : Fin m, A i.succ 0 = A 0 i.succ := fun i => hs _ _
  have h2 : ∑ i : Fin m, v i.succ * (A 0 i.succ * v 0 + ∑ j : Fin m, A i.succ j.succ * v j.succ) =
      v 0 * ∑ j : Fin m, A 0 j.succ * v j.succ +
        ∑ i : Fin m, v i.succ * ∑ j : Fin m, A i.succ j.succ * v j.succ := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have h3 : ∑ i : Fin m, v i.succ *
        ∑ j : Fin m, (A i.succ j.succ - A 0 i.succ * A 0 j.succ / A 0 0) * v j.succ =
      ∑ i : Fin m, v i.succ * ∑ j : Fin m, A i.succ j.succ * v j.succ -
        (∑ j : Fin m, A 0 j.succ * v j.succ) * (∑ j : Fin m, A 0 j.succ * v j.succ) / A 0 0 := by
    have e : ∀ i : Fin m, v i.succ *
          ∑ j : Fin m, (A i.succ j.succ - A 0 i.succ * A 0 j.succ / A 0 0) * v j.succ =
        v i.succ * ∑ j : Fin m, A i.succ j.succ * v j.succ -
          (A 0 i.succ * v i.succ) * (∑ j : Fin m, A 0 j.succ * v j.succ) / A 0 0 := by
      intro i
      have e2 : ∀ j : Fin m, (A i.succ j.succ - A 0 i.succ * A 0 j.succ / A 0 0) * v j.succ =
          A i.succ j.succ * v j.succ - (A 0 i.succ / A 0 0) * (A 0 j.succ * v j.succ) := by
        intro j
        ring
      simp only [e2, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Matrix.of_apply, h1]
  rw [h2, h3]
  field_simp
  ring

/-- The Schur complement of a positive definite matrix is positive definite. -/
theorem schur_posDef {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hA : A.PosDef) :
    (Matrix.of fun i j : Fin m => A i.succ j.succ - A 0 i.succ * A 0 j.succ / A 0 0).PosDef := by
  have hs : ∀ i j, A i j = A j i := fun i j => by simpa using hA.1.apply j i
  have ha : 0 < A 0 0 := hA.diag_pos
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext fun i j => ?_) ?_
  · simp only [Matrix.of_apply, star_trivial]
    rw [hs j.succ i.succ]
    ring
  · intro x hx
    let w : Fin (m + 1) → ℝ := Fin.cons (-(∑ j : Fin m, A 0 j.succ * x j) / A 0 0) x
    have hw : w ≠ 0 := by
      intro h
      apply hx
      funext i
      have h' := congrFun h i.succ
      simpa [w] using h'
    have hpos := hA.dotProduct_mulVec_pos hw
    have k := key A hs ha.ne' w
    have e0 : A 0 0 * w 0 + ∑ j : Fin m, A 0 j.succ * w j.succ = 0 := by
      simp only [w, Fin.cons_zero, Fin.cons_succ]
      field_simp
      ring
    have ew : (fun i : Fin m => w i.succ) = x := by
      funext i
      simp [w]
    rw [star_trivial] at hpos ⊢
    rw [k, e0, ew] at hpos
    simpa using hpos

/-- The induction on the size m. -/
theorem sos (n : ℕ) : ∀ (m : ℕ) (u : (Fin n → ℝ) → Fin m → ℝ)
    (H : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ),
    (∀ i, ContDiff ℝ ω (fun z => u z i)) →
    (∀ i j, ContDiff ℝ ω (fun z => H z i j)) →
    (∀ z, (H z).PosDef) →
    ∃ g : Fin m → (Fin n → ℝ) → ℝ, (∀ k, ContDiff ℝ ω (g k)) ∧
      ∀ z, u z ⬝ᵥ (H z *ᵥ u z) = ∑ k, (g k z) ^ 2 := by
  intro m
  induction m with
  | zero =>
    intro u H _ _ _
    exact ⟨fun _ _ => 0, fun k => k.elim0, fun z => by simp [dotProduct]⟩
  | succ m ih =>
    intro u H hu hH hpd
    have ha : ∀ z, 0 < H z 0 0 := fun z => (hpd z).diag_pos
    have hs : ∀ z i j, H z i j = H z j i := fun z i j => by simpa using (hpd z).1.apply j i
    have hS : ∀ i j : Fin m, ContDiff ℝ ω
        (fun z => H z i.succ j.succ - H z 0 i.succ * H z 0 j.succ / H z 0 0) := fun i j =>
      (hH i.succ j.succ).sub
        (((hH 0 i.succ).mul (hH 0 j.succ)).div (hH 0 0) (fun z => (ha z).ne'))
    obtain ⟨g, hg, hgs⟩ := ih (fun z i => u z i.succ)
      (fun z => Matrix.of fun i j : Fin m =>
        H z i.succ j.succ - H z 0 i.succ * H z 0 j.succ / H z 0 0)
      (fun i => hu i.succ) (fun i j => hS i j) (fun z => schur_posDef (H z) (hpd z))
    have cs : ContDiff ℝ ω (fun z => Real.sqrt (H z 0 0)) :=
      (hH 0 0).sqrt (fun z => (ha z).ne')
    have cb : ContDiff ℝ ω
        (fun z => H z 0 0 * u z 0 + ∑ j : Fin m, H z 0 j.succ * u z j.succ) :=
      ((hH 0 0).mul (hu 0)).add (ContDiff.sum (fun j _ => (hH 0 j.succ).mul (hu j.succ)))
    have cg : ContDiff ℝ ω
        (fun z => (H z 0 0 * u z 0 + ∑ j : Fin m, H z 0 j.succ * u z j.succ) /
          Real.sqrt (H z 0 0)) :=
      cb.div cs (fun z => (Real.sqrt_pos.2 (ha z)).ne')
    refine ⟨(Fin.cons
      (fun z => (H z 0 0 * u z 0 + ∑ j : Fin m, H z 0 j.succ * u z j.succ) /
        Real.sqrt (H z 0 0)) g : Fin (m + 1) → (Fin n → ℝ) → ℝ), ?_, ?_⟩
    · intro k
      refine Fin.cases ?_ (fun i => ?_) k
      · simpa using cg
      · simpa using hg i
    · intro z
      rw [key (H z) (hs z) (ha z).ne' (u z), Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hgs z, div_pow, Real.sq_sqrt (ha z).le]

end OMAV447322

theorem OMA.solution : type_of% @OMA.S_mo_447322.main := by
  intro n m u H hu hH hpd
  exact OMAV447322.sos n m u H hu hH hpd
