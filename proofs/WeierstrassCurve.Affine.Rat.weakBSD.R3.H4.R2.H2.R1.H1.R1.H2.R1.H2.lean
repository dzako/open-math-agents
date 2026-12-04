import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H2_R1

/-!
Proof of `WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H1.R1.H2.R1.H2`:
Over any finite field `F`, a Weierstrass curve `W` has between `1` and `2 * |F| + 1`
affine nonsingular points, so `|(|F| : ℝ) + 1 - #W| ≤ |F|`.
-/

private lemma card_quad_roots_le_two {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (b c : F) :
    (Finset.univ.filter (fun y : F => y ^ 2 + b * y + c = 0)).card ≤ 2 := by
  classical
  let S := Finset.univ.filter (fun y : F => y ^ 2 + b * y + c = 0)
  by_cases hne : S.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    have h0 : y₀ ^ 2 + b * y₀ + c = 0 := (Finset.mem_filter.mp hy₀).2
    have hsub : S ⊆ ({y₀, -(y₀ + b)} : Finset F) := by
      intro y hy
      have h1 : y ^ 2 + b * y + c = 0 := (Finset.mem_filter.mp hy).2
      have hfac : (y - y₀) * (y + y₀ + b) = 0 := by linear_combination h1 - h0
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases mul_eq_zero.mp hfac with h | h
      · left; exact sub_eq_zero.mp h
      · right; linear_combination h
    calc
      S.card ≤ ({y₀, -(y₀ + b)} : Finset F).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  · change S.card ≤ 2
    rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro F _ _ W
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let f : W.toAffine.Point → Option (F × F) := fun P =>
    match P with
    | .zero => none
    | .some x y _ => some (x, y)
  have hf_inj : Function.Injective f := by
    intro P Q h
    cases P <;> cases Q <;> simp [f] at h
    · rfl
    · obtain ⟨rfl, rfl⟩ := h
      rfl
  have _ : Finite W.toAffine.Point := Finite.of_injective f hf_inj
  let _ : Fintype W.toAffine.Point := Fintype.ofFinite W.toAffine.Point
  have hcard_F : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
  have hcard_P : Nat.card W.toAffine.Point = Fintype.card W.toAffine.Point :=
    Nat.card_eq_fintype_card
  rw [hcard_F, hcard_P]
  have hpos : 1 ≤ Fintype.card W.toAffine.Point := by
    have _ : Nonempty W.toAffine.Point := ⟨.zero⟩
    exact Fintype.card_pos
  let good : Finset (F × F) :=
    Finset.univ.filter (fun p : F × F =>
      p.2 ^ 2 + (W.a₁ * p.1 + W.a₃) * p.2 + (-(p.1 ^ 3 + W.a₂ * p.1 ^ 2 + W.a₄ * p.1 + W.a₆)) = 0)
  let target : Finset (Option (F × F)) := insert none (good.image some)
  have himg : Finset.univ.image f ⊆ target := by
    intro o ho
    obtain ⟨P, -, rfl⟩ := Finset.mem_image.mp ho
    cases P with
    | zero =>
      exact Finset.mem_insert_self none _
    | some x y h =>
      apply Finset.mem_insert_of_mem
      apply Finset.mem_image_of_mem
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
      have heq : y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) = 0 :=
        (W.toAffine.equation_iff' x y).mp h.1
      linear_combination heq
  have hgood_card : good.card ≤ 2 * Fintype.card F := by
    have hsplit :
        good.card = ∑ x : F, (Finset.univ.filter (fun y : F =>
          y ^ 2 + (W.a₁ * x + W.a₃) * y + (-(x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) = 0)).card := by
      have heq_bi :
          good = Finset.univ.biUnion (fun x : F =>
            (Finset.univ.filter (fun y : F =>
              y ^ 2 + (W.a₁ * x + W.a₃) * y + (-(x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) = 0)).image
              (fun y => (x, y))) := by
        ext ⟨x, y⟩
        simp [good]
      rw [heq_bi, Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro x _
        rw [Finset.card_image_of_injective]
        intro y₁ y₂ h
        exact Prod.mk.inj h |>.2
      · intro x₁ _ x₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨y₁, -, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨y₂, -, h2⟩ := Finset.mem_image.mp hp2
        exact hne (Prod.mk.inj h2).1.symm
    rw [hsplit]
    calc
      ∑ x : F, (Finset.univ.filter (fun y : F =>
          y ^ 2 + (W.a₁ * x + W.a₃) * y + (-(x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) = 0)).card
          ≤ ∑ _x : F, 2 := Finset.sum_le_sum fun x _ => card_quad_roots_le_two _ _
      _ = 2 * Fintype.card F := by simp [mul_comm]
  have hle : Fintype.card W.toAffine.Point ≤ 2 * Fintype.card F + 1 := by
    calc
      Fintype.card W.toAffine.Point = (Finset.univ.image f).card := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
      _ ≤ target.card := Finset.card_le_card himg
      _ ≤ (good.image some).card + 1 := Finset.card_insert_le _ _
      _ ≤ good.card + 1 := by gcongr; exact Finset.card_image_le
      _ ≤ 2 * Fintype.card F + 1 := by omega
  have hposR : (1 : ℝ) ≤ (Fintype.card W.toAffine.Point : ℝ) := by exact_mod_cast hpos
  have hleR : (Fintype.card W.toAffine.Point : ℝ) ≤ 2 * (Fintype.card F : ℝ) + 1 := by
    exact_mod_cast hle
  rw [abs_le]
  constructor <;> linarith
