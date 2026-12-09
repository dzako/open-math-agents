import OMAStatements.S_mo_448551
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_448551.main := by
  constructor
  · haveI : Countable (ℚ ⊕ₗ Unit) := inferInstanceAs (Countable (ℚ ⊕ Unit))
    haveI : Countable ((ℚ ⊕ₗ Unit) ⊕ₗ ℚ) := inferInstanceAs (Countable ((ℚ ⊕ₗ Unit) ⊕ ℚ))
    exact Order.iso_of_countable_dense _ _
  · haveI : NoMaxOrder (Set.Iio (0 : ℚ)) := ⟨fun x => ⟨⟨x.1 / 2, by
        have := x.2; simp only [Set.mem_Iio] at this ⊢; linarith⟩, by
        have := x.2; simp only [Set.mem_Iio] at this
        show x.1 < x.1 / 2; linarith⟩⟩
    haveI : Nonempty (Set.Iio (0 : ℚ)) := ⟨⟨-1, by norm_num⟩⟩
    obtain ⟨g⟩ := Order.iso_of_countable_dense ℚ (Set.Iio (0 : ℚ))
    let F : WithTop (WithBot ℚ) → WithBot ℚ := fun a =>
      match a with
      | none => ((0 : ℚ) : WithBot ℚ)
      | some none => ⊥
      | some (some q) => (((g q) : ℚ) : WithBot ℚ)
    have hF : StrictMono F := by
      intro a b hab
      match a, b with
      | none, b => exact absurd hab (not_lt_of_ge le_top)
      | some none, none => exact WithBot.bot_lt_coe _
      | some (some q), none => exact WithBot.coe_lt_coe.mpr (g q).2
      | some none, some none => exact absurd hab (lt_irrefl _)
      | some (some q), some none =>
        exact absurd (WithTop.coe_lt_coe.mp hab) (not_lt_of_ge bot_le)
      | some none, some (some r) => exact WithBot.bot_lt_coe _
      | some (some q), some (some r) =>
        have h1 : q < r := WithBot.coe_lt_coe.mp (WithTop.coe_lt_coe.mp hab)
        exact WithBot.coe_lt_coe.mpr (g.strictMono h1)
    refine ⟨OrderEmbedding.ofStrictMono F hF, ?_⟩
    intro a b hba ha
    obtain ⟨c, rfl⟩ := ha
    have hle : F c ≤ ((0 : ℚ) : WithBot ℚ) := by
      match c with
      | none => exact le_rfl
      | some none => exact bot_le
      | some (some q) => exact WithBot.coe_le_coe.mpr (g q).2.le
    have hb : b ≤ ((0 : ℚ) : WithBot ℚ) := hba.trans hle
    match b with
    | none => exact ⟨some none, rfl⟩
    | some r =>
      have hr : r ≤ 0 := WithBot.coe_le_coe.mp hb
      rcases hr.lt_or_eq with hr | hr
      · refine ⟨some (some (g.symm ⟨r, hr⟩)), ?_⟩
        show (((g (g.symm ⟨r, hr⟩)) : ℚ) : WithBot ℚ) = _
        rw [OrderIso.apply_symm_apply]
        rfl
      · exact ⟨none, by rw [hr]; rfl⟩
