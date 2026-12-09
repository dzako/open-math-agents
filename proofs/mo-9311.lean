import OMAStatements.S_mo_9311
import Mathlib
open OMA.S_mo_9311 in
theorem OMA.solution : type_of% @OMA.S_mo_9311.main := by
  intro m n x y B C data hB hC
  refine ⟨fun i j => ?_, ?_, fun i i' j j' hi hj => ?_⟩
  · simp [interpolate, hB.1, hC.1, ite_mul, mul_ite]
  · have hBd : ∀ k, ContDiff ℝ 2 (B k) := fun k => (hB.2 k).1
    have hCd : ∀ l, ContDiff ℝ 2 (C l) := fun l => (hC.2 l).1
    unfold interpolate
    apply ContDiff.sum
    intro k _
    apply ContDiff.sum
    intro l _
    exact contDiff_const.mul (((hBd k).comp contDiff_fst).mul ((hCd l).comp contDiff_snd))
  · have hb := fun k => (hB.2 k).2 i i' hi
    have hc := fun l => (hC.2 l).2 j j' hj
    choose aB haB using hb
    choose aC haC using hc
    refine ⟨fun r s => ∑ k, ∑ l, data k l * aB k r * aC l s, fun u hu v hv => ?_⟩
    unfold interpolate
    simp only [haB _ u hu, haC _ v hv]
    simp only [Finset.mul_sum, Finset.sum_mul]
    trans ∑ k, ∑ l, ∑ r : Fin 4, ∑ s : Fin 4,
      data k l * aB k r * aC l s * (u ^ (r : ℕ) * v ^ (s : ℕ))
    · refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => by ring))
    · symm
      calc (∑ r : Fin 4, ∑ s : Fin 4, ∑ k, ∑ l,
            data k l * aB k r * aC l s * (u ^ (r : ℕ) * v ^ (s : ℕ)))
          = ∑ r : Fin 4, ∑ k, ∑ s : Fin 4, ∑ l,
            data k l * aB k r * aC l s * (u ^ (r : ℕ) * v ^ (s : ℕ)) :=
            Finset.sum_congr rfl (fun r _ => Finset.sum_comm)
        _ = ∑ k, ∑ r : Fin 4, ∑ s : Fin 4, ∑ l,
            data k l * aB k r * aC l s * (u ^ (r : ℕ) * v ^ (s : ℕ)) := Finset.sum_comm
        _ = ∑ k, ∑ r : Fin 4, ∑ l, ∑ s : Fin 4,
            data k l * aB k r * aC l s * (u ^ (r : ℕ) * v ^ (s : ℕ)) :=
            Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun r _ => Finset.sum_comm))
        _ = ∑ k, ∑ l, ∑ r : Fin 4, ∑ s : Fin 4,
            data k l * aB k r * aC l s * (u ^ (r : ℕ) * v ^ (s : ℕ)) :=
            Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
