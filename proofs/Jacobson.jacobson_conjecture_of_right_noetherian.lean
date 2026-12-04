import FormalConjectures.Wikipedia.Jacobson

/-! Herstein's right-Noetherian counterexample to Jacobson's conjecture via upper triangular `2×2` matrices over `ℚ_[2]` with top-left entry in `ℤ_[2]`. -/

namespace HersteinRing

open Matrix

noncomputable def S : Subring (Matrix (Fin 2) (Fin 2) ℚ_[2]) where
  carrier := {M | M 1 0 = 0 ∧ ‖M 0 0‖ ≤ 1}
  mul_mem' := by
    rintro A B ⟨hA1, hA2⟩ ⟨hB1, hB2⟩
    exact ⟨by simp [mul_apply, Fin.sum_univ_two, hA1, hB1], by
      simpa [mul_apply, Fin.sum_univ_two, hB1] using mul_le_one₀ hA2 (norm_nonneg _) hB2⟩
  one_mem' := by simp
  add_mem' := by
    rintro A B ⟨hA1, hA2⟩ ⟨hB1, hB2⟩
    exact ⟨by simp [hA1, hB1], (Padic.nonarchimedean _ _).trans (max_le hA2 hB2)⟩
  zero_mem' := by simp
  neg_mem' := by rintro A ⟨h1, h2⟩; exact ⟨by simp [h1], by simpa using h2⟩

abbrev R := ↥S

lemma mem_jac (M : R) (h0 : ‖M.1 0 0‖ < 1) (h11 : M.1 1 1 = 0) : M ∈ Ring.jacobson R := by
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  intro y
  set t := y.1 0 0 * M.1 0 0 with ht_def
  have ht : ‖t‖ < 1 := by
    rw [ht_def, norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right y.2.2 (norm_nonneg _) h0
  have h1t : ‖1 + t‖ = 1 := by rw [Padic.add_eq_max_of_ne] <;> simp [ht.le, ht.ne']
  have hne : 1 + t ≠ 0 := fun h => by simp [h] at h1t
  refine ⟨⟨!![(1 + t)⁻¹, -((1 + t)⁻¹ * (y.1 0 0 * M.1 0 1)); 0, 1],
    by change _ = 0 ∧ _; simp [h1t]⟩, ?_⟩
  rw [Submodule.mem_bot]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mul_apply, Fin.sum_univ_two, y.2.1, M.2.1, h11, -cons_mul]
  all_goals first | ring1 | (rw [mul_assoc, ← ht_def]; field_simp; ring)

noncomputable def e (β : ℚ_[2]) : R := ⟨!![0, β; 0, 0], by change _ = 0 ∧ _; simp⟩

lemma e_mem : ∀ (n : ℕ) (β : ℚ_[2]), e β ∈ Ring.jacobson R ^ n
  | 0, _ => by rw [Submodule.pow_zero, Ideal.one_eq_top]; trivial
  | 1, _ => by rw [Submodule.pow_one]; exact mem_jac _ (by simp [e]) (by simp [e])
  | n + 2, β => by
    rw [Submodule.pow_succ' _ n.succ_ne_zero]
    have h2 : ‖(2 : ℚ_[2])‖ < 1 := by simpa using Padic.norm_p_lt_one (p := 2)
    convert Submodule.mul_mem_mul
      (mem_jac ⟨!![2, 0; 0, 0], by change _ = 0 ∧ _; simp [h2.le]⟩ (by simpa using h2) (by simp))
      (e_mem (n + 1) (β / 2)) using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e]
    field_simp

noncomputable def P (N : Submodule Rᵐᵒᵖ R) : Ideal ℤ_[2] where
  carrier := {a | ∃ m ∈ N, m.1 0 0 = a}
  add_mem' := by rintro _ _ ⟨m, hm, ha⟩ ⟨n, hn, hb⟩; exact ⟨m + n, N.add_mem hm hn, by simp [ha, hb]⟩
  zero_mem' := ⟨0, N.zero_mem, by simp⟩
  smul_mem' := by
    rintro s _ ⟨m, hm, ha⟩
    refine ⟨m * ⟨!![(s : ℚ_[2]), 0; 0, 0], by change _ = 0 ∧ _; simp [PadicInt.norm_le_one]⟩,
      by simpa [op_smul_eq_mul] using N.smul_mem (MulOpposite.op _) hm, ?_⟩
    simp [mul_apply, Fin.sum_univ_two, ha, mul_comm, -cons_mul]

noncomputable def Q (N : Submodule Rᵐᵒᵖ R) : Submodule ℚ_[2] (ℚ_[2] × ℚ_[2]) where
  carrier := {v | ∃ m ∈ N, m.1 0 0 = 0 ∧ m.1 0 1 = v.1 ∧ m.1 1 1 = v.2}
  add_mem' := by
    rintro _ _ ⟨m, hm, h1, h2, h3⟩ ⟨n, hn, k1, k2, k3⟩
    exact ⟨m + n, N.add_mem hm hn, by simp [h1, k1], by simp [h2, k2], by simp [h3, k3]⟩
  zero_mem' := ⟨0, N.zero_mem, by simp, by simp, by simp⟩
  smul_mem' := by
    rintro t _ ⟨m, hm, h1, h2, h3⟩
    refine ⟨m * ⟨!![0, 0; 0, t], by change _ = 0 ∧ _; simp⟩,
      by simpa [op_smul_eq_mul] using N.smul_mem (MulOpposite.op _) hm, ?_, ?_, ?_⟩
    all_goals simp [mul_apply, Fin.sum_univ_two, h1, h2, h3, m.2.1, mul_comm, -cons_mul]

lemma PQ_strictMono : StrictMono (fun N : Submodule Rᵐᵒᵖ R => (P N, Q N)) := by
  intro N N' hlt
  refine lt_of_le_of_ne ⟨fun _ ⟨m, hm, h⟩ => ⟨m, hlt.le hm, h⟩, fun _ ⟨m, hm, h⟩ => ⟨m, hlt.le hm, h⟩⟩ fun heq => hlt.ne (le_antisymm hlt.le fun m' hm' => ?_)
  obtain ⟨hP, hQ⟩ := Prod.mk.inj heq
  obtain ⟨m, hm, hmm⟩ : (⟨m'.1 0 0, m'.2.2⟩ : ℤ_[2]) ∈ P N := hP ▸ ⟨m', hm', rfl⟩
  obtain ⟨d, hdN, d1, d2, d3⟩ : ((m' - m).1 0 1, (m' - m).1 1 1) ∈ Q N :=
    hQ ▸ ⟨m' - m, N'.sub_mem hm' (hlt.le hm), by simp [hmm], rfl, rfl⟩
  have hdeq : d = m' - m := by
    ext i j; fin_cases i <;> fin_cases j
    · simpa [hmm] using d1
    · exact d2
    · exact d.2.1.trans (m' - m).2.1.symm
    · exact d3
  simpa [hdeq] using N.add_mem hdN hm

end HersteinRing

theorem OMA.solution : type_of% @Jacobson.jacobson_conjecture_of_right_noetherian := by
  intro h
  have : IsRightNoetherianRing HersteinRing.R :=
    isNoetherian_iff'.mpr HersteinRing.PQ_strictMono.wellFoundedGT
  have he : HersteinRing.e 1 ∈ ⨅ n : ℕ, Ring.jacobson HersteinRing.R ^ n :=
    Submodule.mem_iInf _ |>.mpr (HersteinRing.e_mem · 1)
  rw [h HersteinRing.R, Submodule.zero_eq_bot, Submodule.mem_bot] at he
  simpa [HersteinRing.e] using congrArg (fun M : HersteinRing.R => M.1 0 1) he
