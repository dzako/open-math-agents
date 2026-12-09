import OMAStatements.S_mo_50572

namespace OMA.P_mo_50572

open OMA.S_mo_50572

private def G : SwitchGraph (Fin 3) where
  edges := fun
    | 0 => {0, 1}
    | 1 => {1, 2}
    | 2 => {2}
  weights := fun x y => if x = y then 1 else 0
  switches := {0, 1}
  next := fun
    | 0, false => 0
    | 0, true => 1
    | 1, false => 1
    | 1, true => 2
    | _, _ => 2
  target := 2
  weights_nonneg := fun x y => by
    split_ifs <;> norm_num
  weights_zero := fun x y h => by
    fin_cases x <;> fin_cases y <;> simp_all
  weights_sum := fun x => by
    fin_cases x <;> simp
  target_edges := rfl
  target_not_switch := by decide
  switch_edges := by
    intro x hx
    fin_cases x <;> simp_all

private lemma hitWithin_le_one (p : Policy (Fin 3)) :
    ∀ (n : ℕ) (x : Fin 3), hitWithin G p n x ≤ 1
  | 0, x => by
    dsimp only [hitWithin]
    split_ifs <;> norm_num
  | n + 1, x => by
    fin_cases x
    · have h0 : hitWithin G p n 0 ≤ 1 := hitWithin_le_one p n 0
      have h1 : hitWithin G p n 1 ≤ 1 := hitWithin_le_one p n 1
      have hp0 : 0 ≤ (p 0 : ℝ) := (p 0).2.1
      have hp1 : (p 0 : ℝ) ≤ 1 := (p 0).2.2
      change (1 - (p 0 : ℝ)) * hitWithin G p n 0 + (p 0 : ℝ) * hitWithin G p n 1 ≤ 1
      nlinarith
    · have h1 : hitWithin G p n 1 ≤ 1 := hitWithin_le_one p n 1
      have h2 : hitWithin G p n 2 ≤ 1 := hitWithin_le_one p n 2
      have hp0 : 0 ≤ (p 1 : ℝ) := (p 1).2.1
      have hp1 : (p 1 : ℝ) ≤ 1 := (p 1).2.2
      change (1 - (p 1 : ℝ)) * hitWithin G p n 1 + (p 1 : ℝ) * hitWithin G p n 2 ≤ 1
      nlinarith
    · change (1 : ℝ) ≤ 1
      exact le_rfl

private def p0 : Policy (Fin 3) := fun _ => ⟨0, by norm_num, by norm_num⟩
private def q1 : Policy (Fin 3) := fun _ => ⟨1, by norm_num, by norm_num⟩

private lemma hitWithin_zero_of_p0_zero (p : Policy (Fin 3)) (hp0 : (p 0 : ℝ) = 0) :
    ∀ n : ℕ, hitWithin G p n 0 = 0
  | 0 => rfl
  | n + 1 => by
    change (1 - (p 0 : ℝ)) * hitWithin G p n 0 + (p 0 : ℝ) * hitWithin G p n 1 = 0
    rw [hp0, hitWithin_zero_of_p0_zero p hp0 n]
    ring

private lemma hitWithin_zero_of_p1_zero (p : Policy (Fin 3)) (hp1 : (p 1 : ℝ) = 0) :
    ∀ n : ℕ, hitWithin G p n 0 = 0 ∧ hitWithin G p n 1 = 0
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    have ⟨h0, h1⟩ := hitWithin_zero_of_p1_zero p hp1 n
    constructor
    · change (1 - (p 0 : ℝ)) * hitWithin G p n 0 + (p 0 : ℝ) * hitWithin G p n 1 = 0
      rw [h0, h1]
      ring
    · change (1 - (p 1 : ℝ)) * hitWithin G p n 1 + (p 1 : ℝ) * hitWithin G p n 2 = 0
      rw [hp1, h1]
      ring

private lemma hitWithin_q1_two : hitWithin G q1 2 0 = 1 := by
  have h2 : hitWithin G q1 0 2 = 1 := rfl
  have h1 : hitWithin G q1 1 1 = 1 := by
    change (1 - (1 : ℝ)) * hitWithin G q1 0 1 + (1 : ℝ) * hitWithin G q1 0 2 = 1
    rw [h2]
    ring
  change (1 - (1 : ℝ)) * hitWithin G q1 1 0 + (1 : ℝ) * hitWithin G q1 1 1 = 1
  rw [h1]
  ring

end OMA.P_mo_50572

theorem OMA.solution : type_of% @OMA.S_mo_50572.main := by
  refine ⟨Fin 3, inferInstance, inferInstance, OMA.P_mo_50572.G, 0, ?_,
    OMA.P_mo_50572.p0, OMA.P_mo_50572.q1, ?_, ?_⟩
  · have h01 : (1 : Fin 3) ∈ OMA.P_mo_50572.G.edges 0 := by decide
    have h12 : (2 : Fin 3) ∈ OMA.P_mo_50572.G.edges 1 := by decide
    intro x
    fin_cases x
    · exact ⟨.refl, .head h01 (.single h12)⟩
    · exact ⟨.single h01, .single h12⟩
    · exact ⟨.head h01 (.single h12), .refl⟩
  · have hrp0 : OMA.S_mo_50572.reach OMA.P_mo_50572.G OMA.P_mo_50572.p0 0 = 0 := by
      unfold OMA.S_mo_50572.reach
      simp [OMA.P_mo_50572.hitWithin_zero_of_p0_zero OMA.P_mo_50572.p0 rfl]
    intro x hx p' hp'
    rw [hrp0]
    have hzero : ∀ n : ℕ, OMA.S_mo_50572.hitWithin OMA.P_mo_50572.G p' n 0 = 0 := by
      fin_cases x
      · have hp1 : (p' 1 : ℝ) = 0 := by
          have := hp' 1 (by decide) (by decide)
          exact congrArg Subtype.val this
        exact fun n => (OMA.P_mo_50572.hitWithin_zero_of_p1_zero p' hp1 n).1
      · have hp0 : (p' 0 : ℝ) = 0 := by
          have := hp' 0 (by decide) (by decide)
          exact congrArg Subtype.val this
        exact OMA.P_mo_50572.hitWithin_zero_of_p0_zero p' hp0
      · exfalso
        exact (by decide : (2 : Fin 3) ∉ OMA.P_mo_50572.G.switches) hx
    unfold OMA.S_mo_50572.reach
    simp [hzero]
  · have hrp0 : OMA.S_mo_50572.reach OMA.P_mo_50572.G OMA.P_mo_50572.p0 0 = 0 := by
      unfold OMA.S_mo_50572.reach
      simp [OMA.P_mo_50572.hitWithin_zero_of_p0_zero OMA.P_mo_50572.p0 rfl]
    have hbdd : BddAbove (Set.range fun n : ℕ =>
        OMA.S_mo_50572.hitWithin OMA.P_mo_50572.G OMA.P_mo_50572.q1 n 0) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact OMA.P_mo_50572.hitWithin_le_one OMA.P_mo_50572.q1 n 0
    have h1le : (1 : ℝ) ≤ OMA.S_mo_50572.reach OMA.P_mo_50572.G OMA.P_mo_50572.q1 0 := by
      rw [← OMA.P_mo_50572.hitWithin_q1_two]
      exact le_ciSup hbdd 2
    linarith
