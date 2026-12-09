import OMAStatements.S_mo_298971
import Mathlib
theorem OMA.part1 {A : Type*} (f g : OMA.S_mo_298971.Operation A) (S : Set A)
    (hd : OMA.S_mo_298971.Distributes f g) (hg : OMA.S_mo_298971.ClosedUnder g S) :
    OMA.S_mo_298971.ClosedUnder g (OMA.S_mo_298971.closure f S) := by
  have L : ∀ i : ℕ, ∀ y : Fin g.1 → A,
      (∀ j : Fin g.1, j.val < i → y j ∈ OMA.S_mo_298971.closure f S) →
      (∀ j : Fin g.1, i ≤ j.val → y j ∈ S) → g.2 y ∈ OMA.S_mo_298971.closure f S := by
    intro i
    induction i with
    | zero =>
      intro y _ hS
      exact OMA.S_mo_298971.Generated.base (hg y (fun j => hS j (Nat.zero_le _)))
    | succ i ih =>
      intro y hc hS
      by_cases hi : i < g.1
      · have key : ∀ a, OMA.S_mo_298971.Generated f S a →
            g.2 (Function.update y ⟨i, hi⟩ a) ∈ OMA.S_mo_298971.closure f S := by
          intro a ha
          induction ha with
          | base hs =>
            apply ih
            · intro j hj
              rw [Function.update_of_ne (Fin.ne_of_val_ne (show j.val ≠ i by omega))]
              exact hc j (by omega)
            · intro j hj
              by_cases hji : j = ⟨i, hi⟩
              · subst hji; rw [Function.update_self]; exact hs
              · rw [Function.update_of_ne hji]
                exact hS j (by have : j.val ≠ i := fun h => hji (Fin.ext h); omega)
          | step x _ ihx =>
            rw [hd]
            exact OMA.S_mo_298971.Generated.step _ ihx
        have := key (y ⟨i, hi⟩) (hc ⟨i, hi⟩ (Nat.lt_succ_self i))
        rwa [Function.update_eq_self] at this
      · apply ih y
        · intro j hj; exact hc j (by omega)
        · intro j hj
          exact hS j (by have := j.2; omega)
  intro y hy
  exact L g.1 y (fun j _ => hy j) (fun j hj => by have := j.2; exact absurd hj (by omega))

theorem OMA.closedClosure {A : Type*} (f : OMA.S_mo_298971.Operation A) (S : Set A) :
    OMA.S_mo_298971.ClosedUnder f (OMA.S_mo_298971.closure f S) :=
  fun x hx => OMA.S_mo_298971.Generated.step x hx

theorem OMA.foldPres {A : Type*} (g : OMA.S_mo_298971.Operation A) :
    ∀ (fs : List (OMA.S_mo_298971.Operation A)) (T : Set A),
      (∀ f ∈ fs, OMA.S_mo_298971.Distributes f g) → OMA.S_mo_298971.ClosedUnder g T →
      OMA.S_mo_298971.ClosedUnder g
        (fs.foldl (fun T f => OMA.S_mo_298971.closure f T) T) := by
  intro fs
  induction fs with
  | nil => intro T _ h; exact h
  | cons f fs ih =>
    intro T hd hT
    simp only [List.foldl_cons]
    exact ih _ (fun f' hf' => hd f' (List.mem_cons_of_mem _ hf'))
      (OMA.part1 f g T (hd f (by simp)) hT)

theorem OMA.solution : type_of% @OMA.S_mo_298971.main := by
  refine ⟨fun f g S hd hg => OMA.part1 f g S hd hg, ?_⟩
  intro A fs
  induction fs with
  | nil => intro S _ g hg; simp at hg
  | cons f fs ih =>
    intro S hp g hg
    rw [List.pairwise_cons] at hp
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hg with rfl | hg'
    · exact OMA.foldPres g fs _ hp.1 (OMA.closedClosure g S)
    · exact ih _ hp.2 g hg'
