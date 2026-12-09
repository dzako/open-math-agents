import OMAStatements.S_mo_277648

/-!
# Proof of MathOverflow 277648

We prove both statements about the iterated cross-product map in `ℝ^3`:
1. The set of pairwise cross products of `Set.range v` and of `signed v` both equal
   `signed (crosses v)`.
2. For any triple `v` with `D = v 0 ⬝ᵥ (v 1 ⨯₃ v 2) ≠ 0`, `crosses (crosses v) = D • v`,
   and scaling commutes homogeneously with `crosses` (degree 2) and `radius` (absolute degree 1).
   Hence `step (step v) = (D / |D| * (radius v)⁻¹) • v`, and taking `step` once more squares out
   the sign factor `D / |D|`, giving `step (step (step v)) = step v`.
-/

namespace OMA.P277648

open Matrix OMA.S_mo_277648

lemma crosses_smul (c : ℝ) (w : Triple) : crosses (c • w) = (c ^ 2) • crosses w := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [crosses, crossProduct, Pi.smul_apply, smul_eq_mul] <;> ring

lemma crosses_crosses (v : Triple) : crosses (crosses v) = (v 0 ⬝ᵥ (v 1 ⨯₃ v 2)) • v := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [crosses, crossProduct, dotProduct, Fin.sum_univ_three] <;> ring

lemma radius_nonneg (w : Triple) : 0 ≤ radius w := by
  dsimp [radius]
  exact le_trans (norm_nonneg _) (le_max_left _ _)

lemma radius_smul (c : ℝ) (w : Triple) : radius (c • w) = |c| * radius w := by
  dsimp [radius]
  simp only [norm_smul, Real.norm_eq_abs, mul_max_of_nonneg _ _ (abs_nonneg c)]

lemma radius_pos_of_ne_zero (w : Triple) (i : Fin 3) (hi : w i ≠ 0) : 0 < radius w := by
  have hlp : WithLp.toLp 2 (w i) ≠ 0 := by
    intro h
    apply hi
    ext k
    exact congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z k) h
  have hnorm : 0 < ‖WithLp.toLp 2 (w i)‖ := norm_pos_iff.mpr hlp
  dsimp [radius]
  fin_cases i
  · exact lt_of_lt_of_le hnorm (le_max_left _ _)
  · exact lt_of_lt_of_le hnorm (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact lt_of_lt_of_le hnorm (le_trans (le_max_right _ _) (le_max_right _ _))

lemma normalize_pos_smul {c : ℝ} (hc : 0 < c) (w : Triple) :
    normalize (c • w) = normalize w := by
  dsimp [OMA.S_mo_277648.normalize]
  rw [radius_smul, abs_of_pos hc, mul_inv, smul_smul]
  have hc0 : c ≠ 0 := hc.ne'
  by_cases hw : radius w = 0
  · simp [hw]
  · congr 1
    field_simp [hc0, hw]

end OMA.P277648

section Solution
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_277648.main := by
  refine ⟨?_, ?_⟩
  · intro v
    have hrange_sub : {z | ∃ a ∈ Set.range v, ∃ b ∈ Set.range v, a ⨯₃ b = z} ⊆
        OMA.S_mo_277648.signed (OMA.S_mo_277648.crosses v) := by
      rintro z ⟨a, ⟨i, rfl⟩, b, ⟨j, rfl⟩, rfl⟩
      fin_cases i <;> fin_cases j
      · left; ext k; fin_cases k <;> simp [crossProduct] <;> ring
      · right; refine ⟨2, Or.inl rfl⟩
      · right; refine ⟨1, Or.inr ?_⟩
        ext k; fin_cases k <;> simp [OMA.S_mo_277648.crosses, crossProduct] <;> ring
      · right; refine ⟨2, Or.inr ?_⟩
        ext k; fin_cases k <;> simp [OMA.S_mo_277648.crosses, crossProduct] <;> ring
      · left; ext k; fin_cases k <;> simp [crossProduct] <;> ring
      · right; refine ⟨0, Or.inl rfl⟩
      · right; refine ⟨1, Or.inl rfl⟩
      · right; refine ⟨0, Or.inr ?_⟩
        ext k; fin_cases k <;> simp [OMA.S_mo_277648.crosses, crossProduct] <;> ring
      · left; ext k; fin_cases k <;> simp [crossProduct] <;> ring
    have hsub_range : OMA.S_mo_277648.signed (OMA.S_mo_277648.crosses v) ⊆
        {z | ∃ a ∈ Set.range v, ∃ b ∈ Set.range v, a ⨯₃ b = z} := by
      intro z hz
      rcases hz with rfl | ⟨i, rfl | rfl⟩
      · refine ⟨v 0, ⟨0, rfl⟩, v 0, ⟨0, rfl⟩, ?_⟩
        ext k; fin_cases k <;> simp [crossProduct] <;> ring
      · fin_cases i
        · exact ⟨v 1, ⟨1, rfl⟩, v 2, ⟨2, rfl⟩, rfl⟩
        · exact ⟨v 2, ⟨2, rfl⟩, v 0, ⟨0, rfl⟩, rfl⟩
        · exact ⟨v 0, ⟨0, rfl⟩, v 1, ⟨1, rfl⟩, rfl⟩
      · fin_cases i
        · refine ⟨v 2, ⟨2, rfl⟩, v 1, ⟨1, rfl⟩, ?_⟩
          ext k; fin_cases k <;> simp [OMA.S_mo_277648.crosses, crossProduct] <;> ring
        · refine ⟨v 0, ⟨0, rfl⟩, v 2, ⟨2, rfl⟩, ?_⟩
          ext k; fin_cases k <;> simp [OMA.S_mo_277648.crosses, crossProduct] <;> ring
        · refine ⟨v 1, ⟨1, rfl⟩, v 0, ⟨0, rfl⟩, ?_⟩
          ext k; fin_cases k <;> simp [OMA.S_mo_277648.crosses, crossProduct] <;> ring
    have hsigned_sub : {z | ∃ a ∈ OMA.S_mo_277648.signed v,
        ∃ b ∈ OMA.S_mo_277648.signed v, a ⨯₃ b = z} ⊆
        OMA.S_mo_277648.signed (OMA.S_mo_277648.crosses v) := by
      rintro z ⟨a, ha, b, hb, rfl⟩
      have hmul_sub : ∀ x y, x ⨯₃ y ∈ OMA.S_mo_277648.signed (OMA.S_mo_277648.crosses v) →
          (-x) ⨯₃ y ∈ OMA.S_mo_277648.signed (OMA.S_mo_277648.crosses v) := by
        intro x y hxy
        have hneg : (-x) ⨯₃ y = -(x ⨯₃ y) := by
          ext k; fin_cases k <;> simp [crossProduct]
        rw [hneg]
        rcases hxy with h0 | ⟨m, hm | hm⟩
        · left; simp [h0]
        · right; exact ⟨m, Or.inr (congrArg Neg.neg hm)⟩
        · right; exact ⟨m, Or.inl (by simp [hm])⟩
      have hmul_sub_r : ∀ x y, x ⨯₃ y ∈ OMA.S_mo_277648.signed (OMA.S_mo_277648.crosses v) →
          x ⨯₃ (-y) ∈ OMA.S_mo_277648.signed (OMA.S_mo_277648.crosses v) := by
        intro x y hxy
        have hneg : x ⨯₃ (-y) = -(x ⨯₃ y) := by
          ext k; fin_cases k <;> simp [crossProduct] <;> ring
        rw [hneg]
        rcases hxy with h0 | ⟨m, hm | hm⟩
        · left; simp [h0]
        · right; exact ⟨m, Or.inr (congrArg Neg.neg hm)⟩
        · right; exact ⟨m, Or.inl (by simp [hm])⟩
      rcases ha with rfl | ⟨i, rfl | rfl⟩
      · left; ext k; fin_cases k <;> simp [crossProduct]
      · rcases hb with rfl | ⟨j, rfl | rfl⟩
        · left; ext k; fin_cases k <;> simp [crossProduct]
        · exact hrange_sub ⟨v i, ⟨i, rfl⟩, v j, ⟨j, rfl⟩, rfl⟩
        · exact hmul_sub_r _ _ (hrange_sub ⟨v i, ⟨i, rfl⟩, v j, ⟨j, rfl⟩, rfl⟩)
      · rcases hb with rfl | ⟨j, rfl | rfl⟩
        · left; ext k; fin_cases k <;> simp [crossProduct]
        · exact hmul_sub _ _ (hrange_sub ⟨v i, ⟨i, rfl⟩, v j, ⟨j, rfl⟩, rfl⟩)
        · exact hmul_sub _ _ (hmul_sub_r _ _ (hrange_sub ⟨v i, ⟨i, rfl⟩, v j, ⟨j, rfl⟩, rfl⟩))
    have hsub_signed : OMA.S_mo_277648.signed (OMA.S_mo_277648.crosses v) ⊆
        {z | ∃ a ∈ OMA.S_mo_277648.signed v, ∃ b ∈ OMA.S_mo_277648.signed v, a ⨯₃ b = z} := by
      intro z hz
      obtain ⟨a, ⟨i, rfl⟩, b, ⟨j, rfl⟩, hab⟩ := hsub_range hz
      exact ⟨v i, Or.inr ⟨i, Or.inl rfl⟩, v j, Or.inr ⟨j, Or.inl rfl⟩, hab⟩
    exact ⟨Set.Subset.antisymm hrange_sub hsub_range, Set.Subset.antisymm hsigned_sub hsub_signed⟩
  · intro v hdet
    let D : ℝ := v 0 ⬝ᵥ (v 1 ⨯₃ v 2)
    have hD : D ≠ 0 := hdet
    have hv0 : v 0 ≠ 0 := by
      intro h0
      apply hD
      dsimp [D]
      simp [h0, dotProduct]
    have hcr0 : (OMA.S_mo_277648.crosses v) 0 ≠ 0 := by
      intro h0
      apply hD
      dsimp [D]
      have h0' : v 1 ⨯₃ v 2 = 0 := h0
      simp [h0', dotProduct]
    have hr0_pos : 0 < OMA.S_mo_277648.radius v := OMA.P277648.radius_pos_of_ne_zero v 0 hv0
    have hr1_pos : 0 < OMA.S_mo_277648.radius (OMA.S_mo_277648.crosses v) :=
      OMA.P277648.radius_pos_of_ne_zero _ 0 hcr0
    let r0 := OMA.S_mo_277648.radius v
    let r1 := OMA.S_mo_277648.radius (OMA.S_mo_277648.crosses v)
    have hstep1 : OMA.S_mo_277648.step v = r1⁻¹ • OMA.S_mo_277648.crosses v := rfl
    have hstep2 : OMA.S_mo_277648.step (OMA.S_mo_277648.step v) =
        (D / |D| * r0⁻¹) • v := by
      change OMA.S_mo_277648.normalize (OMA.S_mo_277648.crosses (OMA.S_mo_277648.step v)) = _
      rw [hstep1, OMA.P277648.crosses_smul, OMA.P277648.crosses_crosses, smul_smul]
      dsimp [OMA.S_mo_277648.normalize]
      rw [OMA.P277648.radius_smul, smul_smul]
      congr 1
      have habs : |r1⁻¹ ^ 2 * D| = r1⁻¹ ^ 2 * |D| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      rw [habs]
      have hr10 : r1 ≠ 0 := hr1_pos.ne'
      have hr00 : r0 ≠ 0 := hr0_pos.ne'
      have hDabs : |D| ≠ 0 := abs_ne_zero.mpr hD
      change (r1⁻¹ ^ 2 * |D| * r0)⁻¹ * (r1⁻¹ ^ 2 * D) = D / |D| * r0⁻¹
      field_simp [hr10, hr00, hDabs]
    change OMA.S_mo_277648.normalize
        (OMA.S_mo_277648.crosses (OMA.S_mo_277648.step (OMA.S_mo_277648.step v))) =
      OMA.S_mo_277648.normalize (OMA.S_mo_277648.crosses v)
    rw [hstep2, OMA.P277648.crosses_smul]
    have hsq : (D / |D| * r0⁻¹) ^ 2 = r0⁻¹ ^ 2 := by
      rw [mul_pow, div_pow, sq_abs]
      have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
      rw [div_self hD2, one_mul]
    rw [hsq]
    have hc_pos : 0 < r0⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hr0_pos)
    exact OMA.P277648.normalize_pos_smul hc_pos (OMA.S_mo_277648.crosses v)

end Solution
