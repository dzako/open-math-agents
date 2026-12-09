import OMAStatements.S_arxiv_2104_02766

open OMA.S_arxiv_2104_02766

private lemma holonomy_gauge {V E G : Type} [Group G] {src dst : E → V}
    (g : V → G) (f : E → G) : ∀ {u v : V} (w : Walk src dst u v),
    holonomy (fun e => g (src e) * f e * (g (dst e))⁻¹) w = g u * holonomy f w * (g v)⁻¹
  | _, _, .nil v => by simp [holonomy]
  | _, _, .forward e p => by
    simp only [holonomy]
    rw [holonomy_gauge g f p]
    group
  | _, _, .backward e p => by
    simp only [holonomy]
    rw [holonomy_gauge g f p]
    group

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_02766.main := by
  intro V E P G X _ _ _ _ _ _ _ _ D
  have hflat : ∀ (g : V → G) (c : (E → G) × (P → X)),
      FullyFlat D c → FullyFlat D (gaugeTransform D g c) := by
    intro g c ⟨hb, he⟩
    constructor
    · intro p
      dsimp [gaugeTransform]
      rw [holonomy_gauge g c.1 (D.boundary p), hb p]
      group
    · intro e
      dsimp [gaugeTransform]
      rw [holonomy_gauge g c.1 (D.leftPath e), holonomy_gauge g c.1 (D.rightPath e)]
      have hl : (g (D.base (D.left e)) * holonomy c.1 (D.leftPath e) * (g (D.src e))⁻¹)⁻¹ •
          (g (D.base (D.left e)) • c.2 (D.left e)) =
          g (D.src e) • ((holonomy c.1 (D.leftPath e))⁻¹ • c.2 (D.left e)) := by
        rw [smul_smul, smul_smul]
        congr 1
        group
      have hr : (g (D.base (D.right e)) * holonomy c.1 (D.rightPath e) * (g (D.src e))⁻¹)⁻¹ •
          (g (D.base (D.right e)) • c.2 (D.right e)) =
          g (D.src e) • ((holonomy c.1 (D.rightPath e))⁻¹ • c.2 (D.right e)) := by
        rw [smul_smul, smul_smul]
        congr 1
        group
      rw [hl, hr, he e]
  let act : MulAction (V → G) {c : (E → G) × (P → X) // FullyFlat D c} :=
    { smul := fun g c => ⟨gaugeTransform D g c.1, hflat g c.1 c.2⟩
      one_smul := fun c => by
        apply Subtype.ext
        exact Prod.ext
          (funext fun e => by
            change (1 : V → G) (D.src e) * c.1.1 e * ((1 : V → G) (D.dst e))⁻¹ = c.1.1 e
            simp)
          (funext fun p => by
            change (1 : V → G) (D.base p) • c.1.2 p = c.1.2 p
            simp)
      mul_smul := fun g₁ g₂ c => by
        apply Subtype.ext
        exact Prod.ext
          (funext fun e => by
            change (g₁ * g₂) (D.src e) * c.1.1 e * ((g₁ * g₂) (D.dst e))⁻¹ =
              g₁ (D.src e) * (g₂ (D.src e) * c.1.1 e * (g₂ (D.dst e))⁻¹) * (g₁ (D.dst e))⁻¹
            simp only [Pi.mul_apply, mul_inv_rev]
            group)
          (funext fun p => by
            change (g₁ * g₂) (D.base p) • c.1.2 p = g₁ (D.base p) • (g₂ (D.base p) • c.1.2 p)
            simp only [Pi.mul_apply, mul_smul]) }
  exact ⟨act, fun _ _ => rfl⟩
