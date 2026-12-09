import OMAStatements.S_arxiv_1905_07554
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_07554.main := by
  intro L _ _ G _ hG h0 n xs hlen hxs y hy
  have key : ∀ ys : List L, (∀ x ∈ ys, x ∈ G 0) →
      ys.foldr (fun x z => ⁅x, z⁆) y ∈ G (n - ys.length) ∧
      (n < ys.length → ys.foldr (fun x z => ⁅x, z⁆) y = 0) := by
    intro ys
    induction ys with
    | nil =>
      intro _
      simp only [List.foldr_nil, List.length_nil, Nat.sub_zero]
      exact ⟨hy, fun h => absurd h (Nat.not_lt_zero _)⟩
    | cons x rest ih =>
      intro hall
      have hx : x ∈ G 0 := hall x (List.mem_cons_self ..)
      have hrest : ∀ x ∈ rest, x ∈ G 0 := fun a ha => hall a (List.mem_cons_of_mem _ ha)
      obtain ⟨hz, hz0⟩ := ih hrest
      simp only [List.foldr_cons, List.length_cons]
      rcases lt_trichotomy n rest.length with hlt | heq | hgt
      · rw [hz0 hlt, lie_zero]
        exact ⟨Submodule.zero_mem _, fun _ => rfl⟩
      · have hz' : rest.foldr (fun x z => ⁅x, z⁆) y ∈ G 0 := by
          have : n - rest.length = 0 := by omega
          rw [this] at hz; exact hz
        rw [h0 x hx _ hz']
        exact ⟨Submodule.zero_mem _, fun _ => rfl⟩
      · have hm := hG 0 (n - rest.length) (Or.inr (by omega)) x hx _ hz
        have e : 0 + (n - rest.length) - 1 = n - (rest.length + 1) := by omega
        rw [e] at hm
        exact ⟨hm, fun h => absurd h (by omega)⟩
  exact (key xs hxs).2 (by omega)
