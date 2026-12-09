import OMAStatements.S_mo_469845

open SimpleGraph OMA.S_mo_469845

namespace OMA.X_mo_469845

private def padded {V : Type} (G : SimpleGraph V) (W : Type) :
    SimpleGraph (V ⊕ W) := G ⊕g (⊥ : SimpleGraph W)

private def includeLeft {V W : Type} (G : SimpleGraph V) : G ↪g padded G W :=
  ⟨Function.Embedding.inl, fun {_ _} => Iff.rfl⟩

private theorem adj_left {V W : Type} {G : SimpleGraph V} {x y : V ⊕ W}
    (h : (padded G W).Adj x y) : (∃ v, x = Sum.inl v) ∧ (∃ v, y = Sum.inl v) := by
  cases x <;> cases y <;> simp_all [padded, SimpleGraph.sum]

private noncomputable def retractLeft {V W : Type} [Nonempty V] (G : SimpleGraph V) :
    padded G W →g G := by
  let v₀ := Classical.choice (inferInstance : Nonempty V)
  refine ⟨Sum.elim id (fun _ => v₀), ?_⟩
  intro x y h
  obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := adj_left h
  exact h

private theorem supports_left {V W : Type} {G : SimpleGraph V} {x y : V ⊕ W}
    (p : (padded G W).Walk x y) (hx : ∃ a, x = Sum.inl a) :
    ∀ z ∈ p.support, ∃ a, z = Sum.inl a := by
  induction p with
  | nil =>
    intro z hz
    simpa using (show z = _ by simpa using hz) ▸ hx
  | cons hadj p ih =>
    intro z hz
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with he | hm
    · exact he.symm ▸ hx
    · exact ih (adj_left hadj).2 z hm

private theorem restore {V W : Type} [Nonempty V] (G : SimpleGraph V) {a b : V}
    (p : (padded G W).Walk (Sum.inl a) (Sum.inl b)) :
    (p.map (retractLeft G)).map (includeLeft G).toHom = p := by
  apply Walk.support_injective
  simp only [Walk.support_map, List.map_map]
  calc
    _ = p.support.map id := by
      apply List.map_congr_left
      intro z hz
      obtain ⟨c, rfl⟩ := supports_left p ⟨a,rfl⟩ z hz
      rfl
    _ = _ := List.map_id _

private theorem no_right_cycle {V W : Type} (G : SimpleGraph V) {w : W}
    (p : (padded G W).Walk (Sum.inr w) (Sum.inr w)) (h : p.IsCycle) : False := by
  obtain ⟨⟨z, hz⟩, _⟩ := adj_left (p.adj_snd h.not_nil)
  cases hz

private noncomputable def projectCycles {V W : Type} [Nonempty V] (G : SimpleGraph V) :
    RootedCycles (padded G W) → RootedCycles G
  | ⟨Sum.inl a, p, hp⟩ =>
    ⟨a, p.map (retractLeft G), Walk.IsCycle.of_map (f := (includeLeft G).toHom) ((restore G p).symm ▸ hp)⟩
  | ⟨Sum.inr _, p, hp⟩ => False.elim (no_right_cycle G p hp)

private def includeCycles {V W : Type} (G : SimpleGraph V) :
    RootedCycles G → RootedCycles (padded G W)
  | ⟨a, p, hp⟩ => ⟨Sum.inl a, p.map (includeLeft G).toHom, hp.map Sum.inl_injective⟩

private theorem project_inj {V W : Type} [Nonempty V] (G : SimpleGraph V) :
    Function.Injective (@projectCycles V W _ G) := by
  apply Function.LeftInverse.injective (g := includeCycles G)
  rintro ⟨a, p, hp⟩
  cases a with
  | inl a =>
    simp only [projectCycles,includeCycles]
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (restore G p)))
  | inr w => exact False.elim (no_right_cycle G p hp)

private theorem finiteCycles {V : Type} [Fintype V] (G : SimpleGraph V) :
    Finite (RootedCycles G) := by
  classical
  haveI (v : V) : Finite {p : G.Walk v v // p.IsCycle} := by
    apply Finite.of_injective (fun p : {p : G.Walk v v // p.IsCycle} =>
      (⟨p.1, by
        have hlen := p.2.isPath_tail.length_lt
        have ht := p.1.length_tail_add_one p.2.not_nil
        omega⟩ : {p : G.Walk v v // p.length < Fintype.card V + 1}))
    intro p q h
    exact Subtype.ext (congrArg (fun q : {q : G.Walk v v // q.length < Fintype.card V + 1} => q.1) h)
  unfold RootedCycles
  infer_instance

end OMA.X_mo_469845

open OMA.X_mo_469845

theorem OMA.solution : type_of% @OMA.S_mo_469845.main := by
  intro V _ _ G
  let n := Nat.card (RootedCycles G)
  refine ⟨n, padded G (Fin n), ⟨includeLeft G⟩, ?_⟩
  haveI := finiteCycles G
  have hc : Nat.card (RootedCycles (padded G (Fin n))) ≤ n :=
    Nat.card_le_card_of_injective (projectCycles G) (project_inj G)
  exact hc.trans (by simp)
