import OMAStatements.S_mo_332062
import Mathlib

open OMA.S_mo_332062 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332062.main) := by
  rintro ⟨C, hC, h⟩
  classical
  set p : lp (fun _ : ℕ => ℝ) 1 := lp.single 1 0 (1:ℝ) with hpdef
  have hpv : ∀ i, p i = if i = 0 then 1 else 0 := by
    intro i
    simp [hpdef, Pi.single_apply]
  have hnn : ∀ i, 0 ≤ p i := by
    intro i; rw [hpv]; split_ifs <;> norm_num
  have hanti : Antitone p := by
    intro i j hij
    show p j ≤ p i
    rw [hpv, hpv]
    by_cases hj : j = 0
    · have : i = 0 := by omega
      simp [hj, this]
    · simp only [hj, if_false]; split_ifs <;> norm_num
  have hnorm : ‖p‖ = 1 := by
    rw [hpdef, lp.norm_single (by norm_num)]; simp
  have hphi : phi p (1/2) = 0 := by
    unfold phi
    rw [Finset.sum_eq_zero]
    · exact Real.zero_rpow (by norm_num)
    · intro i hi
      have : i ≠ 0 := by
        have := (Finset.mem_Ico.mp hi).1; omega
      rw [hpv, if_neg this]
      exact Real.zero_rpow (by norm_num)
  -- upper bound K t ≤ t
  have hKup : ∀ t, 0 ≤ t → kFunctional p t ≤ t := by
    intro t ht
    unfold kFunctional
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro v ⟨a, b, -, rfl⟩
      positivity
    · refine ⟨0, lp.single 2 0 (1:ℝ), ?_, ?_⟩
      · intro i
        rw [hpv]
        simp [Pi.single_apply]
      · rw [lp.norm_single (by norm_num)]; simp
  have hK1 : 1 ≤ kFunctional p 1 := by
    unfold kFunctional
    apply le_csInf
    · exact ⟨_, p, 0, fun i => by simp, rfl⟩
    · rintro v ⟨a, b, hab, rfl⟩
      have h1 := lp.norm_apply_le_norm (by norm_num) a 0
      have h2 := lp.norm_apply_le_norm (by norm_num) b 0
      have h0 := hab 0
      rw [hpv, if_pos rfl] at h0
      rw [Real.norm_eq_abs] at h1 h2
      have := abs_add_le (a 0) (b 0)
      rw [h0, abs_one] at this
      linarith
  have hpsi : (1/2 : ℝ) ≤ psi p (1/2) := by
    unfold psi
    apply le_csInf
    · exact ⟨1, by norm_num, by linarith⟩
    · rintro t ⟨ht, hKt⟩
      have := hKup t ht
      linarith
  have := h p (1/2) hnn hanti hnorm (by norm_num) (by norm_num)
  rw [hphi, mul_zero] at this
  linarith
