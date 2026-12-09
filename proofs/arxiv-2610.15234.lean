import OMAStatements.S_arxiv_2610_15234
import Mathlib
theorem hq2aux_2610_conv (p : ℕ) [hp : Fact p.Prime] (q : ℚ) (h : ‖(q : ℚ_[p])‖ ≤ 1) :
    ¬ p ∣ q.den := by
  intro hd
  have e : ∀ k : ℤ, ‖((k : ℚ_[p]))‖ = ‖((k : ℤ_[p]))‖ := fun k => by
    rw [← PadicInt.padic_norm_e_of_padicInt]; push_cast; rfl
  have hnum : ¬ (p : ℤ) ∣ q.num := by
    intro hn
    have h1 : p ∣ q.num.natAbs := Int.ofNat_dvd_left.1 hn
    exact hp.out.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h1 q.reduced) hd)
  have h1 : ‖((q.num : ℤ) : ℚ_[p])‖ = 1 := by
    rw [e]
    exact le_antisymm (PadicInt.norm_le_one _)
      (not_lt.1 (fun hlt => hnum ((PadicInt.norm_int_lt_one_iff_dvd _).1 hlt)))
  have h2 : ‖(((q.den : ℤ)) : ℚ_[p])‖ < 1 := by
    rw [e]
    exact (PadicInt.norm_int_lt_one_iff_dvd _).2 (Int.natCast_dvd_natCast.2 hd)
  have hq : (q : ℚ_[p]) = ((q.num : ℤ) : ℚ_[p]) / (((q.den : ℤ)) : ℚ_[p]) := by
    rw [Rat.cast_def]; push_cast; rfl
  have hden : 0 < ‖(((q.den : ℤ)) : ℚ_[p])‖ := by
    rw [norm_pos_iff]; exact_mod_cast q.den_nz
  rw [hq, norm_div, h1, div_le_one hden] at h
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_15234.main := by
  intro p _ a n ha
  apply hq2aux_2610_conv p
  have hx : ‖(a : ℚ_[p])‖ ≤ 1 := Padic.norm_rat_le_one ha
  let x : ℤ_[p] := ⟨(a : ℚ_[p]), hx⟩
  have h1 : ((Ring.choose a n : ℚ) : ℚ_[p]) = Ring.choose (a : ℚ_[p]) n :=
    Ring.map_choose (Rat.castHom ℚ_[p]) a n
  have h2 : ((Ring.choose x n : ℤ_[p]) : ℚ_[p]) = Ring.choose (x : ℚ_[p]) n :=
    Ring.map_choose PadicInt.Coe.ringHom x n
  rw [h1, show (a : ℚ_[p]) = (x : ℚ_[p]) from rfl, ← h2, PadicInt.padic_norm_e_of_padicInt]
  exact PadicInt.norm_le_one _
