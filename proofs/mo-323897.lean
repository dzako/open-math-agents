import OMAStatements.S_mo_323897
import Mathlib

open OMA.S_mo_323897

section
variable {V C : Type} {G : SimpleGraph V} {color : V → V → C} {wanted : V → C}

theorem mo323897_wv (hsym : ∀ u v, G.Adj u v → color u v = color v u)
    (M : {M : G.Subgraph // Realizes color wanted M}) {u v : V} (h : M.1.Adj u v) :
    wanted v = wanted u := by
  rw [← M.2.2 v u (M.1.adj_symm h), ← M.2.2 u v h, hsym v u (M.1.adj_sub (M.1.adj_symm h))]

def mo323897_phi (hsym : ∀ u v, G.Adj u v → color u v = color v u)
    (M : {M : G.Subgraph // Realizes color wanted M}) (a : C) :
    {M' : (colorGraph G color wanted a).Subgraph // M'.IsPerfectMatching} :=
  ⟨{ verts := Set.univ
     Adj := fun u v => M.1.Adj u.1 v.1
     adj_sub := fun {u v} h => ⟨M.1.adj_sub h, (M.2.2 _ _ h).trans u.2,
        (M.2.2 _ _ (M.1.adj_symm h)).trans v.2⟩
     edge_vert := fun _ => trivial
     symm := ⟨fun _ _ h => M.1.adj_symm h⟩ },
   ⟨fun v _ => by
      obtain ⟨w, hw, uniq⟩ := M.2.1.1 (M.2.1.2 v.1)
      have hwa : wanted w = a := (mo323897_wv hsym M hw).trans v.2
      exact ⟨⟨w, hwa⟩, hw, fun y hy => Subtype.ext (uniq y.1 hy)⟩,
    fun _ => trivial⟩⟩

def mo323897_psi
    (Ms : (a : C) → {M : (colorGraph G color wanted a).Subgraph // M.IsPerfectMatching}) :
    {M : G.Subgraph // Realizes color wanted M} :=
  ⟨{ verts := Set.univ
     Adj := fun u v => ∃ a, ∃ (hu : wanted u = a) (hv : wanted v = a), (Ms a).1.Adj ⟨u, hu⟩ ⟨v, hv⟩
     adj_sub := fun {u v} h => by
       obtain ⟨a, hu, hv, h⟩ := h
       exact ((Ms a).1.adj_sub h).1
     edge_vert := fun _ => trivial
     symm := ⟨fun u v h => by
       obtain ⟨a, hu, hv, h⟩ := h
       exact ⟨a, hv, hu, (Ms a).1.adj_symm h⟩⟩ },
   ⟨⟨fun v _ => by
      obtain ⟨w, hw, uniq⟩ := (Ms (wanted v)).2.1 ((Ms (wanted v)).2.2 ⟨v, rfl⟩)
      refine ⟨w.1, ⟨wanted v, rfl, w.2, hw⟩, ?_⟩
      rintro y ⟨b, hb, hy, hadj⟩
      subst hb
      exact congrArg Subtype.val (uniq ⟨y, hy⟩ hadj),
    fun _ => trivial⟩,
    fun u v h => by
      obtain ⟨a, hu, hv, h⟩ := h
      rw [hu]
      exact ((Ms a).1.adj_sub h).2.1⟩⟩

def mo323897_equiv (hsym : ∀ u v, G.Adj u v → color u v = color v u) :
    {M : G.Subgraph // Realizes color wanted M} ≃
      ((a : C) → {M : (colorGraph G color wanted a).Subgraph // M.IsPerfectMatching}) where
  toFun := mo323897_phi hsym
  invFun := mo323897_psi
  left_inv := fun M => by
    apply Subtype.ext
    apply SimpleGraph.Subgraph.ext
    · exact (Set.eq_univ_of_forall M.2.1.2).symm
    · funext u v
      apply propext
      constructor
      · rintro ⟨a, hu, hv, h⟩
        exact h
      · intro h
        exact ⟨wanted u, rfl, mo323897_wv hsym M h, h⟩
  right_inv := fun Ms => by
    funext a
    apply Subtype.ext
    apply SimpleGraph.Subgraph.ext
    · exact (Set.eq_univ_of_forall (Ms a).2.2).symm
    · funext u v
      apply propext
      constructor
      · rintro ⟨b, hu, hv, h⟩
        have hb : b = a := hu.symm.trans u.2
        subst hb
        exact h
      · intro h
        exact ⟨a, u.2, v.2, h⟩
end

theorem OMA.solution : type_of% @OMA.S_mo_323897.main := by
  intro n k G color wanted hsym
  exact ⟨mo323897_equiv hsym⟩
