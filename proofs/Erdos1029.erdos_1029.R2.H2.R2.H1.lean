import OMAReductions.R_Erdos1029_erdos_1029_R2_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R2_H2_R2.H1 := by
  intro f ε K S hstep hsum k m hk hkm
  have key : ∀ m, k ≤ m → f k ≤ Real.exp (∑ j ∈ Finset.Ico k m, ε j) * f m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      obtain ⟨hf, he, hle⟩ := hstep m (by omega)
      rw [Finset.sum_Ico_succ_top hm, Real.exp_add, mul_assoc]
      calc f k ≤ Real.exp (∑ j ∈ Finset.Ico k m, ε j) * f m := ih
        _ ≤ Real.exp (∑ j ∈ Finset.Ico k m, ε j) * (Real.exp (ε m) * f (m + 1)) := by gcongr
  have h1 := key m hkm
  have hfm : 0 ≤ f m := (hstep m (by omega)).1
  have hs : ∑ j ∈ Finset.Ico k m, ε j ≤ S := by
    calc ∑ j ∈ Finset.Ico k m, ε j ≤ ∑ j ∈ Finset.Ico K m, ε j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hk)
            (fun j hj _ => (hstep j (Finset.mem_Ico.mp hj).1).2.1)
      _ ≤ S := hsum m (by omega)
  calc f k ≤ Real.exp (∑ j ∈ Finset.Ico k m, ε j) * f m := h1
    _ ≤ Real.exp S * f m := by gcongr
