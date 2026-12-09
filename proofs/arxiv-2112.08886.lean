import OMAStatements.S_arxiv_2112_08886

open OMA.S_arxiv_2112_08886

private lemma ereal_sub_le_iff (r : ℝ) (a b : EReal) :
    (r : EReal) - a ≤ b ↔ (r : EReal) - b ≤ a := by
  induction a using EReal.rec with
  | bot =>
    induction b using EReal.rec with
    | bot => simp
    | coe b => simp [← EReal.coe_sub]
    | top => simp
  | coe a =>
    induction b using EReal.rec with
    | bot => simp [← EReal.coe_sub]
    | coe b =>
      simp only [← EReal.coe_sub, EReal.coe_le_coe_iff]
      constructor <;> intro h <;> linarith
    | top => simp
  | top =>
    induction b using EReal.rec with
    | bot => simp
    | coe b => simp
    | top => simp

private lemma ereal_sub_anti (r : ℝ) {a b : EReal} (h : a ≤ b) :
    (r : EReal) - b ≤ (r : EReal) - a := by
  induction a using EReal.rec with
  | bot => simp
  | coe a =>
    induction b using EReal.rec with
    | bot => exact (not_le_of_gt (EReal.bot_lt_coe a) h).elim
    | coe b =>
      rw [EReal.coe_le_coe_iff] at h
      simp only [← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
    | top => simp
  | top =>
    induction b using EReal.rec with
    | bot => exact (not_le_of_gt (by simp : (⊥ : EReal) < ⊤) h).elim
    | coe b => exact (not_le_of_gt (EReal.coe_lt_top b) h).elim
    | top => simp

private lemma rightConj_leftConj_le {X Y : Type} (Φ : X → Y → ℝ) (f : X → EReal) :
    rightConj Φ (leftConj Φ f) ≤ f := by
  intro x
  unfold rightConj
  refine iSup_le fun y => ?_
  rw [ereal_sub_le_iff]
  exact le_iSup (fun x' => (Φ x' y : EReal) - f x') x

private lemma leftConj_rightConj_le {X Y : Type} (Φ : X → Y → ℝ) (g : Y → EReal) :
    leftConj Φ (rightConj Φ g) ≤ g := by
  intro y
  unfold leftConj
  refine iSup_le fun x => ?_
  rw [ereal_sub_le_iff]
  exact le_iSup (fun y' => (Φ x y' : EReal) - g y') y

private lemma rightConj_anti {X Y : Type} (Φ : X → Y → ℝ) {g₁ g₂ : Y → EReal} (h : g₁ ≤ g₂) :
    rightConj Φ g₂ ≤ rightConj Φ g₁ := by
  intro x
  unfold rightConj
  exact iSup_le fun y => le_trans (ereal_sub_anti (Φ x y) (h y)) (le_iSup (fun y => (Φ x y : EReal) - g₁ y) y)

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_08886.main := by
  intro X Y _ _ Φ f
  have h2 : rightConj Φ (leftConj Φ f) = f ↔ ∃ g : Y → EReal, f = rightConj Φ g := by
    constructor
    · intro h
      exact ⟨leftConj Φ f, h.symm⟩
    · rintro ⟨g, rfl⟩
      exact le_antisymm (rightConj_leftConj_le Φ (rightConj Φ g))
        (rightConj_anti Φ (leftConj_rightConj_le Φ g))
  have h1 : leftConvex Φ f ↔ ∃ g : Y → EReal, f = rightConj Φ g := by
    constructor
    · rintro ⟨S, rfl⟩
      let g : Y → EReal := fun y => ⨅ r : {r : ℝ // (y, r) ∈ S}, (r.1 : EReal)
      refine ⟨g, funext fun x => le_antisymm ?_ ?_⟩
      · unfold envelope rightConj
        refine iSup_le fun p => ?_
        have hle : g p.1.1 ≤ (p.1.2 : EReal) := iInf_le (fun r : {r : ℝ // (p.1.1, r) ∈ S} => (r.1 : EReal)) ⟨p.1.2, p.2⟩
        calc ((Φ x p.1.1 - p.1.2 : ℝ) : EReal)
            = (Φ x p.1.1 : EReal) - (p.1.2 : EReal) := EReal.coe_sub _ _
          _ ≤ (Φ x p.1.1 : EReal) - g p.1.1 := ereal_sub_anti (Φ x p.1.1) hle
          _ ≤ ⨆ y, (Φ x y : EReal) - g y := le_iSup (fun y => (Φ x y : EReal) - g y) p.1.1
      · unfold rightConj
        refine iSup_le fun y => ?_
        rw [ereal_sub_le_iff]
        refine le_iInf fun r => ?_
        rw [← ereal_sub_le_iff, ← EReal.coe_sub]
        exact le_iSup (fun p : S => ((Φ x p.1.1 - p.1.2 : ℝ) : EReal)) ⟨(y, r.1), r.2⟩
    · rintro ⟨g, rfl⟩
      let S : Set (Y × ℝ) := {p | g p.1 ≤ (p.2 : EReal)}
      refine ⟨S, funext fun x => le_antisymm ?_ ?_⟩
      · unfold rightConj
        refine iSup_le fun y => ?_
        induction hgy : g y using EReal.rec with
        | bot =>
          rw [EReal.sub_bot (EReal.coe_ne_bot _)]
          by_contra hlt
          have hne_top : envelope Φ S x ≠ ⊤ := fun htop => hlt (by rw [htop])
          induction henv : envelope Φ S x using EReal.rec with
          | bot =>
            have hmem : (y, (0 : ℝ)) ∈ S := by simp [S, hgy]
            have hle : ((Φ x y - 0 : ℝ) : EReal) ≤ envelope Φ S x :=
              le_iSup (fun p : S => ((Φ x p.1.1 - p.1.2 : ℝ) : EReal)) ⟨(y, 0), hmem⟩
            rw [henv] at hle
            exact not_le_of_gt (EReal.bot_lt_coe _) hle
          | coe M =>
            have hmem : (y, Φ x y - (M + 1)) ∈ S := by simp [S, hgy]
            have hle : ((Φ x y - (Φ x y - (M + 1)) : ℝ) : EReal) ≤ envelope Φ S x :=
              le_iSup (fun p : S => ((Φ x p.1.1 - p.1.2 : ℝ) : EReal)) ⟨(y, Φ x y - (M + 1)), hmem⟩
            rw [henv, EReal.coe_le_coe_iff] at hle
            linarith
          | top => exact hne_top henv
        | coe r =>
          have hmem : (y, r) ∈ S := by simp [S, hgy]
          rw [← EReal.coe_sub]
          exact le_iSup (fun p : S => ((Φ x p.1.1 - p.1.2 : ℝ) : EReal)) ⟨(y, r), hmem⟩
        | top =>
          simp
      · unfold envelope rightConj
        refine iSup_le fun p => ?_
        have hmem : g p.1.1 ≤ (p.1.2 : EReal) := p.2
        calc ((Φ x p.1.1 - p.1.2 : ℝ) : EReal)
            = (Φ x p.1.1 : EReal) - (p.1.2 : EReal) := EReal.coe_sub _ _
          _ ≤ (Φ x p.1.1 : EReal) - g p.1.1 := ereal_sub_anti (Φ x p.1.1) hmem
          _ ≤ ⨆ y, (Φ x y : EReal) - g y := le_iSup (fun y => (Φ x y : EReal) - g y) p.1.1
  exact ⟨h1.trans h2.symm, h2⟩
