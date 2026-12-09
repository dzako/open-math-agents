import OMAStatements.S_mo_312044
import Mathlib

open Filter Set OMA.S_mo_312044

theorem OMA.solution : type_of% @OMA.S_mo_312044.main := by
  intro G _ S _ _ _ hgrowth M hM hall
  obtain ⟨C, r, hC, hr, hb⟩ := hgrowth
  have hpos : ∀ n : ℕ, (0 : ℝ) < (({g : G | wordLength S g = n}).ncard : ℝ) := by
    intro n
    have h1 := (hb n).1
    have h2 : (0 : ℝ) < r ^ n / C := div_pos (pow_pos (by linarith) n) (by linarith)
    linarith
  have h := hall 0
  have heq : (fun n : ℕ =>
      (({g : G | wordLength S g = n ∧ (0 : Additive G →+ ℝ) (Additive.ofMul g) ∈ Icc (-M) M}).ncard
        : ℝ) / (({g : G | wordLength S g = n}).ncard : ℝ)) = fun _ => 1 := by
    funext n
    have hset : {g : G | wordLength S g = n ∧ (0 : Additive G →+ ℝ) (Additive.ofMul g) ∈ Icc (-M) M}
        = {g : G | wordLength S g = n} := by
      ext g
      simp only [Set.mem_setOf_eq, AddMonoidHom.zero_apply, Set.mem_Icc]
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, by linarith, hM⟩
    rw [hset, div_self (hpos n).ne']
  rw [heq] at h
  have := tendsto_nhds_unique h tendsto_const_nhds
  norm_num at this
