import OMAStatements.S_mo_171442
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_171442.main := by
  intro b hb hmono hb0 s
  have hint : ∀ x y : ℝ, IntervalIntegrable b MeasureTheory.volume x y :=
    fun x y => hb.intervalIntegrable x y
  have key : ∀ r, b s * r - OMA.S_mo_171442.Psi b r ≤ b s * s - OMA.S_mo_171442.Psi b s := by
    intro r
    unfold OMA.S_mo_171442.Psi
    have hsub : (∫ u in (0:ℝ)..r, b u) - ∫ u in (0:ℝ)..s, b u = ∫ u in s..r, b u :=
      intervalIntegral.integral_interval_sub_left (hint 0 r) (hint 0 s)
    rcases le_total s r with h | h
    · have h1 : ∫ u in s..r, b s ≤ ∫ u in s..r, b u :=
        intervalIntegral.integral_mono_on h intervalIntegrable_const (hint s r)
          (fun u hu => hmono hu.1)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      nlinarith
    · have h1 : ∫ u in r..s, b u ≤ ∫ u in r..s, b s :=
        intervalIntegral.integral_mono_on h (hint r s) intervalIntegrable_const
          (fun u hu => hmono hu.2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      have hsym : ∫ u in s..r, b u = -∫ u in r..s, b u := intervalIntegral.integral_symm r s
      nlinarith
  have hbdd : BddAbove (Set.range fun r => b s * r - OMA.S_mo_171442.Psi b r) :=
    ⟨_, Set.forall_mem_range.mpr key⟩
  have h2 : OMA.S_mo_171442.PsiStar b (b s) = b s * s - OMA.S_mo_171442.Psi b s :=
    le_antisymm (ciSup_le key) (le_ciSup hbdd s)
  rw [h2]
  ring
