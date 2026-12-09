import OMAStatements.S_arxiv_2203_15079
import Mathlib

open OMA.S_arxiv_2203_15079

private def IsEdgeDiffSum {V : Type} [DecidableEq V] (G : SimpleGraph V) (D : V → ℤ) : Prop :=
  ∃ edges : List (V × V), (∀ e ∈ edges, G.Adj e.1 e.2) ∧
    (edges.map (fun e => vertexDivisor e.1 - vertexDivisor e.2)).sum = D

private lemma isEdgeDiffSum_zero {V : Type} [DecidableEq V] (G : SimpleGraph V) :
    IsEdgeDiffSum G 0 :=
  ⟨[], by simp, by simp⟩

private lemma isEdgeDiffSum_add {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {D₁ D₂ : V → ℤ} (h₁ : IsEdgeDiffSum G D₁) (h₂ : IsEdgeDiffSum G D₂) :
    IsEdgeDiffSum G (D₁ + D₂) := by
  rcases h₁ with ⟨e₁, ha₁, hs₁⟩
  rcases h₂ with ⟨e₂, ha₂, hs₂⟩
  refine ⟨e₁ ++ e₂, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h | h
    · exact ha₁ e h
    · exact ha₂ e h
  · simp [List.map_append, List.sum_append, hs₁, hs₂]

private lemma isEdgeDiffSum_neg {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {D : V → ℤ} (h : IsEdgeDiffSum G D) :
    IsEdgeDiffSum G (-D) := by
  rcases h with ⟨edges, ha, hs⟩
  refine ⟨edges.map (fun e => (e.2, e.1)), ?_, ?_⟩
  · intro e he
    rcases List.mem_map.mp he with ⟨e', he', rfl⟩
    exact (ha e' he').symm
  · rw [← hs, List.map_map]
    clear ha hs
    induction edges with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_def] at ih ⊢
      rw [ih]
      abel

private lemma isEdgeDiffSum_zsmul {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {D : V → ℤ} (h : IsEdgeDiffSum G D) (c : ℤ) :
    IsEdgeDiffSum G (c • D) := by
  induction c using Int.induction_on with
  | zero => simpa using isEdgeDiffSum_zero G
  | succ n ih =>
    rw [add_smul, one_smul]
    exact isEdgeDiffSum_add G ih h
  | pred n ih =>
    rw [sub_smul, one_smul, sub_eq_add_neg]
    exact isEdgeDiffSum_add G ih (isEdgeDiffSum_neg G h)

private lemma isEdgeDiffSum_walk {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {u w : V} (p : G.Walk u w) :
    IsEdgeDiffSum G (vertexDivisor u - vertexDivisor w) := by
  induction p with
  | nil => simpa using isEdgeDiffSum_zero G
  | @cons u v w hadj p ih =>
    have hstep : IsEdgeDiffSum G (vertexDivisor u - vertexDivisor v) :=
      ⟨[(u, v)], by simp [hadj], by simp⟩
    have hsum := isEdgeDiffSum_add G hstep ih
    simpa [sub_add_sub_cancel] using hsum

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_15079.main := by
  intro V _ _ G hG D hsum
  obtain ⟨v₀⟩ := hG.nonempty
  have hdecomp : D = ∑ v : V, (D v) • (vertexDivisor v - vertexDivisor v₀) := by
    ext w
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, vertexDivisor,
      Pi.single_apply, mul_sub, Finset.sum_sub_distrib]
    have h1 : (∑ v : V, D v * (if w = v then (1 : ℤ) else 0)) = D w := by
      simp [mul_ite]
    have h2 : (∑ v : V, D v * (if w = v₀ then (1 : ℤ) else 0)) = 0 := by
      rw [← Finset.sum_mul, hsum, zero_mul]
    rw [h1, h2, sub_zero]
  rw [hdecomp]
  refine Finset.sum_induction (fun v => (D v) • (vertexDivisor v - vertexDivisor v₀))
    (IsEdgeDiffSum G) (fun _ _ ha hb => isEdgeDiffSum_add G ha hb) (isEdgeDiffSum_zero G) ?_
  intro v _
  obtain ⟨p⟩ := hG v v₀
  exact isEdgeDiffSum_zsmul G (isEdgeDiffSum_walk G p) (D v)
