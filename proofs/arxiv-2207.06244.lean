import OMAStatements.S_arxiv_2207_06244
import Mathlib

namespace OMA.P_arxiv_2207_06244

open SimpleGraph
open OMA.S_arxiv_2207_06244

lemma ws_nil {V : Type*} {G : SimpleGraph V} (sign : Sym2 V → ℤˣ) (u : V) :
    walkSign sign (Walk.nil : G.Walk u u) = 1 := by
  simp [walkSign]

lemma ws_cons {V : Type*} {G : SimpleGraph V} (sign : Sym2 V → ℤˣ) {u v w : V}
    (h : G.Adj u v) (p : G.Walk v w) :
    walkSign sign (Walk.cons h p) = sign s(u, v) * walkSign sign p := by
  simp [walkSign]

lemma ws_append {V : Type*} {G : SimpleGraph V} (sign : Sym2 V → ℤˣ) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    walkSign sign (p.append q) = walkSign sign p * walkSign sign q := by
  simp [walkSign, Walk.edges_append, List.prod_append]

lemma ws_reverse {V : Type*} {G : SimpleGraph V} (sign : Sym2 V → ℤˣ) {u v : V}
    (p : G.Walk u v) : walkSign sign p.reverse = walkSign sign p := by
  simp [walkSign, Walk.edges_reverse, List.map_reverse, List.prod_reverse]

lemma ws_copy {V : Type*} {G : SimpleGraph V} (sign : Sym2 V → ℤˣ) {u v u' v' : V}
    (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    walkSign sign (p.copy hu hv) = walkSign sign p := by
  simp [walkSign, Walk.edges_copy]

lemma path_edge_sign {V : Type*} {G : SimpleGraph V} (sign : Sym2 V → ℤˣ) {a u : V}
    (q : G.Walk a u) (hq : q.IsPath) (he : s(u, a) ∈ q.edges) :
    walkSign sign q = sign s(u, a) := by
  cases q with
  | nil => simp at he
  | cons h r =>
    rename_i b
    rw [Walk.cons_isPath_iff] at hq
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with he | he
    · rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, _⟩
      · subst h2; exact (h.ne rfl).elim
      · subst h1
        have hr : r = Walk.nil := Walk.eq_nil_iff_nil.mpr (Walk.isPath_iff_nil.mp hq.1)
        subst hr
        rw [ws_cons, ws_nil, mul_one, Sym2.eq_swap]
    · exact absurd (Walk.snd_mem_support_of_mem_edges r he) hq.2

lemma ws_bypass {V : Type*} {G : SimpleGraph V} [DecidableEq V] (sign : Sym2 V → ℤˣ)
    (hc : ∀ (v : V) (c : G.Walk v v), c.IsCycle → walkSign sign c = 1)
    {u v : V} (p : G.Walk u v) : walkSign sign p.bypass = walkSign sign p := by
  induction p with
  | nil => rfl
  | cons ha p ih =>
    rename_i u a w
    simp only [Walk.bypass]
    split_ifs with hs
    · have htp : (p.bypass.takeUntil u hs).IsPath := (p.bypass_isPath).takeUntil hs
      have key : sign s(u, a) * walkSign sign (p.bypass.takeUntil u hs) = 1 := by
        by_cases he : s(u, a) ∈ (p.bypass.takeUntil u hs).edges
        · rw [path_edge_sign sign _ htp he]
          exact Int.units_mul_self _
        · have := hc u (Walk.cons ha (p.bypass.takeUntil u hs))
            ((Walk.cons_isCycle_iff _ ha).mpr ⟨htp, he⟩)
          rwa [ws_cons] at this
      have hsplit : walkSign sign p.bypass = walkSign sign (p.bypass.takeUntil u hs) *
          walkSign sign (p.bypass.dropUntil u hs) := by
        rw [← ws_append, Walk.take_spec]
      rw [ws_cons, ← ih, hsplit, ← mul_assoc, key, one_mul]
    · rw [ws_cons, ws_cons, ih]

lemma ws_label {V : Type*} {G : SimpleGraph V} (sign : Sym2 V → ℤˣ) (label : V → ℤˣ)
    (hl : ∀ (u v : V), G.Adj u v → sign s(u, v) = label u * label v)
    {u v : V} (p : G.Walk u v) : walkSign sign p = label u * label v := by
  induction p with
  | nil => rw [ws_nil]; exact (Int.units_mul_self _).symm
  | cons h p ih =>
    rename_i a b c
    rw [ws_cons, ih, hl a b h]
    calc label a * label b * (label b * label c)
        = label a * (label b * label b) * label c := by
          simp only [mul_assoc]
      _ = label a * label c := by rw [Int.units_mul_self, mul_one]

theorem solution_main : type_of% @OMA.S_arxiv_2207_06244.main := by
  intro V G sign
  classical
  constructor
  · intro hc
    have closed : ∀ (v : V) (c : G.Walk v v), walkSign sign c = 1 := by
      intro v c
      rw [← ws_bypass sign hc c]
      have := Walk.eq_nil_iff_nil.mpr (Walk.isPath_iff_nil.mp c.bypass_isPath)
      rw [this]
      exact ws_nil sign v
    have same : ∀ {u v : V} (p q : G.Walk u v), walkSign sign p = walkSign sign q := by
      intro u v p q
      have h := closed u (p.append q.reverse)
      rw [ws_append, ws_reverse] at h
      calc walkSign sign p
          = walkSign sign p * (walkSign sign q * walkSign sign q) := by
            rw [Int.units_mul_self, mul_one]
        _ = walkSign sign q := by rw [← mul_assoc, h, one_mul]
    let root : V → V := fun v => Quot.out (G.connectedComponentMk v)
    have hreach : ∀ v, G.Reachable (root v) v := by
      intro v
      apply ConnectedComponent.exact
      exact Quot.out_eq (G.connectedComponentMk v)
    let label : V → ℤˣ := fun v => walkSign sign (hreach v).some
    have hlab : ∀ v (p : G.Walk (root v) v), label v = walkSign sign p := by
      intro v p
      exact same _ _
    refine ⟨label, ?_⟩
    intro u v h
    have hr : root u = root v := by
      show Quot.out (G.connectedComponentMk u) = Quot.out (G.connectedComponentMk v)
      rw [ConnectedComponent.sound h.reachable]
    let p : G.Walk (root u) u := (hreach u).some
    have hv := hlab v (((p.concat h).copy hr rfl))
    rw [ws_copy, Walk.concat_eq_append, ws_append, ws_cons, ws_nil, mul_one] at hv
    have hu : label u = walkSign sign p := rfl
    rw [hv, hu, ← mul_assoc, Int.units_mul_self, one_mul]
  · rintro ⟨label, hl⟩ v c _
    rw [ws_label sign label hl c]
    exact Int.units_mul_self _

end OMA.P_arxiv_2207_06244

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_06244.main :=
  OMA.P_arxiv_2207_06244.solution_main
