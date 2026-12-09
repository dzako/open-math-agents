import OMAStatements.S_arxiv_2206_04152
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_04152.main := by
  intro G _ A₁ S₀ S₁ _ hS₀ _ hfin
  have hword : ∀ g : G, ∃ l : List G, (∀ x ∈ l, x ∈ S₀ ∨ x⁻¹ ∈ S₀) ∧ l.prod = g := by
    intro g
    have hg : g ∈ Subgroup.closure (S₀ : Set G) := by rw [hS₀]; exact Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact ⟨[x], by simpa using Or.inl hx, by simp⟩
    | one => exact ⟨[], by simp, by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨l1, h1, e1⟩ := hx
      obtain ⟨l2, h2, e2⟩ := hy
      refine ⟨l1 ++ l2, ?_, by simp [e1, e2]⟩
      intro z hz
      rw [List.mem_append] at hz
      rcases hz with hz | hz
      exacts [h1 z hz, h2 z hz]
    | inv x _ hx =>
      obtain ⟨l, h, e⟩ := hx
      refine ⟨(l.map (fun y => y⁻¹)).reverse, ?_, ?_⟩
      · intro z hz
        simp only [List.mem_reverse, List.mem_map] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        rcases h y hy with h1 | h1
        · right; simpa using h1
        · left; exact h1
      · rw [← e, List.prod_inv_reverse]
  have : Finite (G ⧸ A₁) := Subgroup.finite_quotient_of_finiteIndex
  letI := Fintype.ofFinite (G ⧸ A₁)
  choose w hw using fun q : G ⧸ A₁ => hword q.out
  refine ⟨Finset.univ.sup (fun q => (w q).length), ?_⟩
  intro v u
  refine ⟨w ((v⁻¹ * u : G) : G ⧸ A₁), (hw _).1,
    Finset.le_sup (f := fun q => (w q).length) (Finset.mem_univ _),
    u⁻¹ * v * (((v⁻¹ * u : G) : G ⧸ A₁)).out, ?_, ?_⟩
  · have h1 : (((((v⁻¹ * u : G) : G ⧸ A₁)).out : G) : G ⧸ A₁) = ((v⁻¹ * u : G) : G ⧸ A₁) :=
      QuotientGroup.out_eq' _
    rw [QuotientGroup.eq] at h1
    have := A₁.inv_mem h1
    simpa [mul_assoc] using this
  · rw [(hw _).2]; group
