import OMAStatements.S_mo_145841
import Mathlib

theorem L145841 {X : Type*} (f : X → ℝ) (a : ℝ) : OMA.S_mo_145841.level id f a = f ⁻¹' {a} := by
  ext x
  simp only [OMA.S_mo_145841.level, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff]
  have h : ∀ n : ℕ, 1 ≤ n → birkhoffAverage ℝ id f n x = f x := by
    intro n hn
    simp only [birkhoffAverage, birkhoffSum, Function.iterate_id, id, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, smul_eq_mul]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  rw [Filter.tendsto_congr' (Filter.eventually_atTop.2 ⟨1, h⟩), tendsto_const_nhds_iff]

theorem C145841 : ∃ e : ℝ × ℝ ≃ ℝ, ∀ p, 0 < e p ↔ 0 < p.1 := by
  classical
  set U : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ with hU
  have hUc : Uᶜ = Set.Iic (0 : ℝ) ×ˢ Set.univ := by
    ext p; simp [hU]
  have c1 : Cardinal.mk U = Cardinal.mk (Set.Ioi (0 : ℝ)) := by
    rw [Cardinal.mk_congr (Equiv.Set.prod _ _), Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id,
      Cardinal.mk_univ, Cardinal.mk_real, Cardinal.mk_Ioi_real, Cardinal.continuum_mul_self]
  have c2 : Cardinal.mk (Uᶜ : Set (ℝ × ℝ)) = Cardinal.mk ((Set.Ioi (0 : ℝ))ᶜ : Set ℝ) := by
    rw [hUc, Set.compl_Ioi, Cardinal.mk_congr (Equiv.Set.prod _ _), Cardinal.mk_prod, Cardinal.lift_id,
      Cardinal.lift_id, Cardinal.mk_univ, Cardinal.mk_real, Cardinal.mk_Iic_real, Cardinal.continuum_mul_self]
  obtain ⟨e1⟩ := Cardinal.eq.1 c1
  obtain ⟨e2⟩ := Cardinal.eq.1 c2
  let e : ℝ × ℝ ≃ ℝ := (Equiv.Set.sumCompl U).symm.trans
    ((Equiv.sumCongr e1 e2).trans (Equiv.Set.sumCompl (Set.Ioi (0 : ℝ))))
  refine ⟨e, fun p => ?_⟩
  by_cases hp : p ∈ U
  · have : e p = e1 ⟨p, hp⟩ := by
      simp [e, Equiv.Set.sumCompl_symm_apply_of_mem hp]
    rw [this]
    have h1 := (e1 ⟨p, hp⟩).2
    have h2 : 0 < p.1 := by simpa [hU] using hp
    simp only [Set.mem_Ioi] at h1
    exact ⟨fun _ => h2, fun _ => h1⟩
  · have : e p = e2 ⟨p, hp⟩ := by
      simp [e, Equiv.Set.sumCompl_symm_apply_of_notMem hp]
    rw [this]
    have h1 := (e2 ⟨p, hp⟩).2
    have h2 : ¬ 0 < p.1 := by simpa [hU] using hp
    simp only [Set.mem_compl_iff, Set.mem_Ioi] at h1
    exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩

theorem OMA.solution : type_of% @OMA.S_mo_145841.main := by
  obtain ⟨e, he⟩ := C145841
  refine ⟨id, e, fun a => ?_, ?_, ?_⟩
  · rw [L145841, L145841]
    have : e ⁻¹' {a} = {e.symm a} := by ext p; simp [Equiv.eq_symm_apply]
    rw [this]
    simp [dimH_singleton]
  · simp_rw [L145841]
    have : (⋃ (a : ℝ) (_ : 0 < a), (id : ℝ → ℝ) ⁻¹' {a}) = Set.Ioi 0 := by ext x; simp
    rw [this, Real.dimH_of_nonempty_interior (by rw [interior_Ioi]; exact ⟨1, Set.mem_Ioi.2 one_pos⟩)]
    simp
  · simp_rw [L145841]
    have : (⋃ (a : ℝ) (_ : 0 < a), e ⁻¹' {a}) = {p : ℝ × ℝ | 0 < p.1} := by ext p; simp [he]
    rw [this, Real.dimH_of_nonempty_interior]
    · simp [Module.finrank_prod]
    · rw [(isOpen_lt continuous_const continuous_fst).interior_eq]; exact ⟨(1, 0), by simp⟩
