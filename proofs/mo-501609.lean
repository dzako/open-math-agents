import OMAStatements.S_mo_501609

/-!
Proof of MathOverflow 501609 (`OMA.S_mo_501609.main`):
Every finite simple graph with a nested (type 2) haven of order `k` also has a
touching (type 1) haven of order `k`.

Architecture (completely self-contained):
1. Connected vertex subsets, separators, and components of `G - X`.
2. Vertex Menger theorem via Goring's edge-deletion induction.
3. Tree-decompositions and leaf-admissible Bellenbaum-Diestel duality:
   if `G` has no bramble of order >= `k` (`k >= 1`), then `G` admits a
   tree-decomposition with all bags of size < `k`.
4. Every type 2 haven of order `k` obstructs any tree-decomposition with all
   bags of size < `k` (via edge orientation and a sink in the finite tree).
5. Every bramble of order >= `k` induces a type 1 haven of order `k`.
-/

namespace MO501609

open OMA.S_mo_501609

section BasicGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite vertex subset is connected if the induced subgraph on it is connected. -/
abbrev Conn (G : SimpleGraph V) (S : Finset V) : Prop :=
  (G.induce (S : Set V)).Connected

omit [Fintype V] [DecidableEq V] in
lemma conn_nonempty {G : SimpleGraph V} {S : Finset V} (h : Conn G S) : S.Nonempty := by
  rcases h.nonempty with ⟨x, hx⟩
  exact ⟨x, hx⟩

omit [Fintype V] [DecidableEq V] in
lemma conn_singleton (G : SimpleGraph V) (v : V) : Conn G {v} := by
  have : Nonempty (({v} : Finset V) : Set V) := ⟨⟨v, Finset.mem_singleton_self v⟩⟩
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
  simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
  subst hx hy
  exact SimpleGraph.Reachable.refl _

omit [Fintype V] [DecidableEq V] in
lemma conn_mono {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {S : Finset V} (h : Conn G₁ S) :
    Conn G₂ S := by
  have : Nonempty (S : Set V) := h.nonempty
  refine ⟨fun x y => ?_⟩
  rcases h.preconnected x y with ⟨w⟩
  let f : G₁.induce (S : Set V) →g G₂.induce (S : Set V) :=
    { toFun := id
      map_rel' := fun hab => hle hab }
  exact ⟨w.map f⟩

omit [Fintype V] [DecidableEq V] in
lemma reachable_induce_mono {G : SimpleGraph V} {S T : Finset V} (hST : S ⊆ T)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (hr : (G.induce (S : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    (G.induce (T : Set V)).Reachable ⟨u, hST hu⟩ ⟨v, hST hv⟩ := by
  rcases hr with ⟨w⟩
  let f : G.induce (S : Set V) →g G.induce (T : Set V) :=
    { toFun := fun x => ⟨x.1, hST x.2⟩
      map_rel' := fun h => h }
  exact ⟨w.map f⟩

omit [Fintype V] in
lemma conn_union_inter {G : SimpleGraph V} {A B : Finset V}
    (hA : Conn G A) (hB : Conn G B) (hAB : (A ∩ B).Nonempty) : Conn G (A ∪ B) := by
  rcases hAB with ⟨z, hz⟩
  rw [Finset.mem_inter] at hz
  have : Nonempty ((A ∪ B : Finset V) : Set V) := ⟨⟨z, Finset.mem_union_left B hz.1⟩⟩
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
  have hxz : (G.induce ((A ∪ B : Finset V) : Set V)).Reachable
      ⟨x, hx⟩ ⟨z, Finset.mem_union_left B hz.1⟩ := by
    rcases Finset.mem_union.mp hx with hxA | hxB
    · exact reachable_induce_mono Finset.subset_union_left hxA hz.1
        (hA.preconnected ⟨x, hxA⟩ ⟨z, hz.1⟩)
    · exact reachable_induce_mono Finset.subset_union_right hxB hz.2
        (hB.preconnected ⟨x, hxB⟩ ⟨z, hz.2⟩)
  have hzy : (G.induce ((A ∪ B : Finset V) : Set V)).Reachable
      ⟨z, Finset.mem_union_left B hz.1⟩ ⟨y, hy⟩ := by
    rcases Finset.mem_union.mp hy with hyA | hyB
    · exact reachable_induce_mono Finset.subset_union_left hz.1 hyA
        (hA.preconnected ⟨z, hz.1⟩ ⟨y, hyA⟩)
    · exact reachable_induce_mono Finset.subset_union_right hz.2 hyB
        (hB.preconnected ⟨z, hz.2⟩ ⟨y, hyB⟩)
  exact hxz.trans hzy

omit [Fintype V] in
lemma conn_union_adj {G : SimpleGraph V} {A B : Finset V}
    (hA : Conn G A) (hB : Conn G B) {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hadj : G.Adj a b) :
    Conn G (A ∪ B) := by
  have : Nonempty ((A ∪ B : Finset V) : Set V) := ⟨⟨a, Finset.mem_union_left B ha⟩⟩
  have hab : (G.induce ((A ∪ B : Finset V) : Set V)).Reachable
      ⟨a, Finset.mem_union_left B ha⟩ ⟨b, Finset.mem_union_right A hb⟩ :=
    SimpleGraph.Adj.reachable hadj
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
  have hxa : (G.induce ((A ∪ B : Finset V) : Set V)).Reachable
      ⟨x, hx⟩ ⟨a, Finset.mem_union_left B ha⟩ := by
    rcases Finset.mem_union.mp hx with hxA | hxB
    · exact reachable_induce_mono Finset.subset_union_left hxA ha
        (hA.preconnected ⟨x, hxA⟩ ⟨a, ha⟩)
    · exact (reachable_induce_mono Finset.subset_union_right hxB hb
        (hB.preconnected ⟨x, hxB⟩ ⟨b, hb⟩)).trans hab.symm
  have hay : (G.induce ((A ∪ B : Finset V) : Set V)).Reachable
      ⟨a, Finset.mem_union_left B ha⟩ ⟨y, hy⟩ := by
    rcases Finset.mem_union.mp hy with hyA | hyB
    · exact reachable_induce_mono Finset.subset_union_left ha hyA
        (hA.preconnected ⟨a, ha⟩ ⟨y, hyA⟩)
    · exact hab.trans (reachable_induce_mono Finset.subset_union_right hb hyB
        (hB.preconnected ⟨b, hb⟩ ⟨y, hyB⟩))
  exact hxa.trans hay

omit [Fintype V] [DecidableEq V] in
lemma walk_of_reachable_induce {G : SimpleGraph V} {S : Finset V} {u v : V}
    (hu : u ∈ S) (hv : v ∈ S)
    (hr : (G.induce (S : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    ∃ p : G.Walk u v, ∀ x ∈ p.support, x ∈ S := by
  rcases hr with ⟨w⟩
  have hgo : ∀ {a b : (S : Set V)} (q : (G.induce (S : Set V)).Walk a b),
      ∃ p : G.Walk a.1 b.1, ∀ x ∈ p.support, x ∈ S := by
    intro a b q
    induction q with
    | nil => exact ⟨.nil, by simp⟩
    | @cons x y z hadj rest ih =>
      rcases ih with ⟨p, hp⟩
      have hadj' : G.Adj x.1 y.1 := hadj
      refine ⟨.cons hadj' p, ?_⟩
      intro r hr
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hr
      rcases hr with rfl | hr'
      · exact x.2
      · exact hp r hr'
  exact hgo w

omit [Fintype V] [DecidableEq V] in
lemma walk_induce_of_subset {G : SimpleGraph V} {S : Finset V} {u v : V}
    (p : G.Walk u v) (hp : ∀ x ∈ p.support, x ∈ S) :
    (G.induce (S : Set V)).Reachable ⟨u, hp u p.start_mem_support⟩ ⟨v, hp v p.end_mem_support⟩ := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hadj rest ih =>
    have ha : a ∈ S := hp a (by simp)
    have hb : b ∈ S := hp b (by simp)
    have hrest : ∀ x ∈ rest.support, x ∈ S := fun x hx => hp x (by simp [hx])
    exact (SimpleGraph.Adj.reachable (G := G.induce (S : Set V))
      (u := ⟨a, ha⟩) (v := ⟨b, hb⟩) hadj).trans (ih hrest)

omit [Fintype V] in
lemma conn_walk_support {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    Conn G p.support.toFinset := by
  have : Nonempty (p.support.toFinset : Set V) :=
    ⟨⟨u, List.mem_toFinset.mpr p.start_mem_support⟩⟩
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
  have hxu : (G.induce (p.support.toFinset : Set V)).Reachable
      ⟨u, List.mem_toFinset.mpr p.start_mem_support⟩ ⟨x, hx⟩ := by
    have hmem : x ∈ p.support := List.mem_toFinset.mp hx
    exact walk_induce_of_subset (p.takeUntil x hmem) (fun z hz =>
      List.mem_toFinset.mpr (SimpleGraph.Walk.support_takeUntil_subset_support p hmem hz))
  have hyu : (G.induce (p.support.toFinset : Set V)).Reachable
      ⟨u, List.mem_toFinset.mpr p.start_mem_support⟩ ⟨y, hy⟩ := by
    have hmem : y ∈ p.support := List.mem_toFinset.mp hy
    exact walk_induce_of_subset (p.takeUntil y hmem) (fun z hz =>
      List.mem_toFinset.mpr (SimpleGraph.Walk.support_takeUntil_subset_support p hmem hz))
  exact hxu.symm.trans hyu

omit [Fintype V] in
lemma nodup_takeUntil_not_end {G : SimpleGraph V} {a b x : V} (p : G.Walk a b)
    (hp : p.IsPath) (hx : x ∈ p.support) (hxb : x ≠ b) :
    b ∉ (p.takeUntil x hx).support := by
  intro hb
  have hspec := SimpleGraph.Walk.take_spec p hx
  have hnodup : p.support.Nodup := hp.support_nodup
  rw [← hspec, SimpleGraph.Walk.support_append] at hnodup
  have hdrop_tail : b ∈ (p.dropUntil x hx).support.tail := by
    cases hq : p.dropUntil x hx with
    | nil => exact absurd rfl hxb
    | cons _ rest =>
      simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
      exact rest.end_mem_support
  exact (List.nodup_append.mp hnodup).2.2 b hb b hdrop_tail rfl

omit [Fintype V] in
lemma nodup_dropUntil_not_start {G : SimpleGraph V} {a b x : V} (p : G.Walk a b)
    (hp : p.IsPath) (hx : x ∈ p.support) (hxa : x ≠ a) :
    a ∉ (p.dropUntil x hx).support := by
  intro ha
  have hrev_path : p.reverse.IsPath := hp.reverse
  have hx_rev : x ∈ p.reverse.support := by
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]; exact hx
  have hspec := SimpleGraph.Walk.take_spec p hx
  have hnodup : p.support.Nodup := hp.support_nodup
  rw [← hspec, SimpleGraph.Walk.support_append] at hnodup
  have htake_mem : a ∈ (p.takeUntil x hx).support := (p.takeUntil x hx).start_mem_support
  have hdrop_tail : a ∈ (p.dropUntil x hx).support.tail := by
    cases hq : p.dropUntil x hx with
    | nil =>
      rw [hq] at ha
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at ha
      exact absurd ha.symm hxa
    | cons _ rest =>
      rw [hq] at ha
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at ha
      rcases ha with rfl | ha'
      · exact absurd rfl hxa
      · simpa using ha'
  exact (List.nodup_append.mp hnodup).2.2 a htake_mem a hdrop_tail rfl

/-- Shortest-walk trimming: inside a connected set `P` hitting `A` and `B`, extract a simple path
from `a ∈ A` to `b ∈ B` supported in `P` whose only vertex in `A` is `a` and only vertex in `B` is `b`. -/
lemma trim_path_of_conn {G : SimpleGraph V} {P A B : Finset V}
    (hP : Conn G P) (hPA : (P ∩ A).Nonempty) (hPB : (P ∩ B).Nonempty) :
    ∃ (a b : V) (p : G.Walk a b),
      p.IsPath ∧ a ∈ P ∧ a ∈ A ∧ b ∈ P ∧ b ∈ B ∧
      (∀ x ∈ p.support, x ∈ P) ∧
      (∀ x ∈ p.support, x ∈ A → x = a) ∧
      (∀ x ∈ p.support, x ∈ B → x = b) := by
  classical
  have hex : ∃ n : ℕ, ∃ (a b : V) (p : G.Walk a b),
      a ∈ P ∧ a ∈ A ∧ b ∈ P ∧ b ∈ B ∧ (∀ x ∈ p.support, x ∈ P) ∧ p.length = n := by
    rcases hPA with ⟨a, ha⟩
    rcases hPB with ⟨b, hb⟩
    rw [Finset.mem_inter] at ha hb
    rcases walk_of_reachable_induce ha.1 hb.1 (hP.preconnected ⟨a, ha.1⟩ ⟨b, hb.1⟩) with ⟨p, hp⟩
    exact ⟨p.length, a, b, p, ha.1, ha.2, hb.1, hb.2, hp, rfl⟩
  let n := Nat.find hex
  have hmin : ∀ m < n, ¬ ∃ (a b : V) (p : G.Walk a b),
      a ∈ P ∧ a ∈ A ∧ b ∈ P ∧ b ∈ B ∧ (∀ x ∈ p.support, x ∈ P) ∧ p.length = m :=
    fun m hm => Nat.find_min hex hm
  rcases Nat.find_spec hex with ⟨a, b, p, haP, haA, hbP, hbB, hpP, hplen⟩
  have hplen' : p.length = n := hplen
  have hpA : ∀ x ∈ p.support, x ∈ A → x = a := by
    intro x hx hxA
    by_contra hne
    let q := p.dropUntil x hx
    have hq_lt : q.length < n := by
      rw [← hplen']
      have hsum := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec p hx)
      rw [SimpleGraph.Walk.length_append] at hsum
      have hpos : 0 < (p.takeUntil x hx).length := by
        cases htk : p.takeUntil x hx with
        | nil => exact absurd rfl hne
        | cons _ _ => simp
      dsimp only [q]
      omega
    exact hmin q.length hq_lt ⟨x, b, q, hpP x hx, hxA, hbP, hbB,
      fun z hz => hpP z (SimpleGraph.Walk.support_dropUntil_subset_support p hx hz), rfl⟩
  have hpB : ∀ x ∈ p.support, x ∈ B → x = b := by
    intro x hx hxB
    by_contra hne
    let q := p.takeUntil x hx
    have hq_lt : q.length < n := by
      rw [← hplen']
      have hsum := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec p hx)
      rw [SimpleGraph.Walk.length_append] at hsum
      have hpos : 0 < (p.dropUntil x hx).length := by
        cases hdr : p.dropUntil x hx with
        | nil => exact absurd rfl hne
        | cons _ _ => simp
      dsimp only [q]
      omega
    exact hmin q.length hq_lt ⟨a, x, q, haP, haA, hpP x hx, hxB,
      fun z hz => hpP z (SimpleGraph.Walk.support_takeUntil_subset_support p hx hz), rfl⟩
  let q := p.toPath
  have hsub : ∀ x ∈ q.1.support, x ∈ p.support :=
    fun x hx => SimpleGraph.Walk.support_bypass_subset_support p hx
  exact ⟨a, b, q.1, q.2, haP, haA, hbP, hbB,
    fun x hx => hpP x (hsub x hx),
    fun x hx hxA => hpA x (hsub x hx) hxA,
    fun x hx hxB => hpB x (hsub x hx) hxB⟩

/-- `S` separates `A` from `B` in `G`: every walk from `A` to `B` hits `S`. -/
def Separates (G : SimpleGraph V) (A B S : Finset V) : Prop :=
  ∀ u ∈ A, ∀ v ∈ B, ∀ p : G.Walk u v, ∃ x ∈ p.support, x ∈ S

omit [Fintype V] [DecidableEq V] in
lemma separates_symm {G : SimpleGraph V} {A B S : Finset V}
    (h : Separates G A B S) : Separates G B A S := by
  intro u hu v hv p
  rcases h v hv u hu p.reverse with ⟨x, hx, hxS⟩
  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx
  exact ⟨x, hx, hxS⟩

omit [Fintype V] in
/-- Every walk visiting `Z` has a prefix hitting `Z` for the first time. -/
lemma walk_first_hit {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (Z : Finset V)
    (hhit : ∃ x ∈ p.support, x ∈ Z) :
    ∃ (w : V) (hw : w ∈ p.support), w ∈ Z ∧
      ∀ x ∈ (p.takeUntil w hw).support, x ∈ Z → x = w := by
  induction p with
  | nil =>
    rcases hhit with ⟨x, hx, hxZ⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    subst hx
    refine ⟨x, by simp, hxZ, ?_⟩
    intro y hy _
    simpa using hy
  | @cons a b c hadj rest ih =>
    by_cases haZ : a ∈ Z
    · refine ⟨a, by simp, haZ, ?_⟩
      intro y hy _
      simpa using hy
    · have hhit' : ∃ x ∈ rest.support, x ∈ Z := by
        rcases hhit with ⟨x, hx, hxZ⟩
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact absurd hxZ haZ
        · exact ⟨x, hx, hxZ⟩
      rcases ih hhit' with ⟨w, hw, hwZ, hfirst⟩
      have hw' : w ∈ (SimpleGraph.Walk.cons hadj rest).support := by simp [hw]
      have hne : a ≠ w := fun h => haZ (h ▸ hwZ)
      refine ⟨w, hw', hwZ, ?_⟩
      intro x hx hxZ
      have htake : (SimpleGraph.Walk.cons hadj rest).takeUntil w hw' =
          SimpleGraph.Walk.cons hadj (rest.takeUntil w hw) := by
        simp [SimpleGraph.Walk.takeUntil, hne]
      rw [htake] at hx
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact absurd hxZ haZ
      · exact hfirst x hx hxZ

/-- Connected component of `G - X` containing `c` as a `Finset V`. -/
noncomputable def compFinset (G : SimpleGraph V) (X : Finset V) (c : V) : Finset V := by
  classical
  exact Finset.univ.filter fun v =>
    ∃ (hc : c ∉ X) (hv : v ∉ X), (G.induce {x : V | x ∉ X}).Reachable ⟨c, hc⟩ ⟨v, hv⟩

lemma mem_compFinset_iff {G : SimpleGraph V} {X : Finset V} {c v : V} :
    v ∈ compFinset G X c ↔
      ∃ (hc : c ∉ X) (hv : v ∉ X), (G.induce {x : V | x ∉ X}).Reachable ⟨c, hc⟩ ⟨v, hv⟩ := by
  classical
  simp [compFinset]

lemma self_mem_compFinset {G : SimpleGraph V} {X : Finset V} {c : V} (hc : c ∉ X) :
    c ∈ compFinset G X c :=
  mem_compFinset_iff.mpr ⟨hc, hc, SimpleGraph.Reachable.refl _⟩

lemma compFinset_disjoint {G : SimpleGraph V} {X : Finset V} {c : V} :
    Disjoint (compFinset G X c) X := by
  rw [Finset.disjoint_left]
  intro v hv hvX
  rcases mem_compFinset_iff.mp hv with ⟨_, hv', _⟩
  exact hv' hvX

lemma compFinset_adj_mem {G : SimpleGraph V} {X : Finset V} {c u v : V}
    (hu : u ∈ compFinset G X c) (hadj : G.Adj u v) (hvX : v ∉ X) :
    v ∈ compFinset G X c := by
  rcases mem_compFinset_iff.mp hu with ⟨hc, huX, hr⟩
  exact mem_compFinset_iff.mpr ⟨hc, hvX, hr.trans (SimpleGraph.Adj.reachable hadj)⟩

lemma compFinset_eq_of_mem {G : SimpleGraph V} {X : Finset V} {c₁ c₂ : V}
    (h : c₂ ∈ compFinset G X c₁) : compFinset G X c₁ = compFinset G X c₂ := by
  rcases mem_compFinset_iff.mp h with ⟨hc₁, hc₂, hr12⟩
  ext v
  simp only [mem_compFinset_iff]
  constructor
  · rintro ⟨_, hv, hr1v⟩
    exact ⟨hc₂, hv, hr12.symm.trans hr1v⟩
  · rintro ⟨_, hv, hr2v⟩
    exact ⟨hc₁, hv, hr12.trans hr2v⟩

lemma compFinset_conn {G : SimpleGraph V} {X : Finset V} {c : V} (hc : c ∉ X) :
    Conn G (compFinset G X c) := by
  have : Nonempty ((compFinset G X c : Finset V) : Set V) := ⟨⟨c, self_mem_compFinset hc⟩⟩
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
  rcases mem_compFinset_iff.mp hu with ⟨_, huX, hcu⟩
  rcases mem_compFinset_iff.mp hv with ⟨_, hvX, hcv⟩
  rcases (hcu.symm.trans hcv) with ⟨w⟩
  have hw_sub : ∀ x ∈ (w.map (SimpleGraph.Embedding.induce {x : V | x ∉ X}).toHom).support,
      x ∈ compFinset G X c := by
    intro x hx
    rw [SimpleGraph.Walk.support_map] at hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    have hyr : (G.induce {x : V | x ∉ X}).Reachable ⟨u, huX⟩ y := ⟨w.takeUntil y hy⟩
    exact mem_compFinset_iff.mpr ⟨hc, y.2, hcu.trans hyr⟩
  exact walk_induce_of_subset _ hw_sub

lemma compFinset_isComponentOf {G : SimpleGraph V} {X : Finset V} {c : V} (hc : c ∉ X) :
    IsComponentOf G X (compFinset G X c : Set V) := by
  refine ⟨c, hc, ?_⟩
  ext v
  simp only [Finset.mem_coe, mem_compFinset_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, hv, hr⟩ => ⟨hv, hr⟩, fun ⟨hv, hr⟩ => ⟨hc, hv, hr⟩⟩

lemma isComponentOf_eq_compFinset {G : SimpleGraph V} {X : Finset V} {C : Set V}
    (h : IsComponentOf G X C) : ∃ c, c ∉ X ∧ C = (compFinset G X c : Set V) := by
  rcases h with ⟨c, hc, rfl⟩
  refine ⟨c, hc, ?_⟩
  ext v
  simp only [Finset.mem_coe, mem_compFinset_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hv, hr⟩ => ⟨hc, hv, hr⟩, fun ⟨_, hv, hr⟩ => ⟨hv, hr⟩⟩

/-- Touching relation on `Finset V`. -/
def TouchFin (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, a = b ∨ G.Adj a b

omit [Fintype V] [DecidableEq V] in
lemma touchFin_symm {G : SimpleGraph V} {A B : Finset V} (h : TouchFin G A B) :
    TouchFin G B A := by
  rcases h with ⟨a, ha, b, hb, rfl | hadj⟩
  · exact ⟨a, hb, a, ha, Or.inl rfl⟩
  · exact ⟨b, hb, a, ha, Or.inr hadj.symm⟩

omit [Fintype V] [DecidableEq V] in
lemma touchFin_to_touch {G : SimpleGraph V} {A B : Finset V} (h : TouchFin G A B) :
    Touch G (A : Set V) (B : Set V) := by
  rcases h with ⟨a, ha, b, hb, hrel⟩
  exact ⟨a, ha, b, hb, hrel⟩

end BasicGraph

/-! ### Section 2: Vertex Menger Theorem (Goring's edge-deletion induction) -/

section Menger

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma walk_in_deleteEdges_of_avoid_edge {G : SimpleGraph V} {u v a b : V}
    (p : G.Walk a b) (havoid : ∀ (x y : V), s(x, y) ∈ p.edges → s(x, y) ≠ s(u, v)) :
    ∃ q : (G.deleteEdges {s(u, v)}).Walk a b, q.support = p.support := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons x y z hadj rest ih =>
    have hne : s(x, y) ≠ s(u, v) := havoid x y (by simp)
    have hadj' : (G.deleteEdges {s(u, v)}).Adj x y := by
      simp [SimpleGraph.deleteEdges_adj, hadj, hne]
    have hrest : ∀ (x' y' : V), s(x', y') ∈ rest.edges → s(x', y') ≠ s(u, v) :=
      fun x' y' hm => havoid x' y' (by simp [hm])
    rcases ih hrest with ⟨q, hq⟩
    exact ⟨.cons hadj' q, by simp [hq]⟩

omit [Fintype V] [DecidableEq V] in
lemma edge_mem_of_not_avoid {G : SimpleGraph V} {u v a b : V} (p : G.Walk a b)
    (he : s(u, v) ∈ p.edges) : u ∈ p.support ∧ v ∈ p.support :=
  ⟨SimpleGraph.Walk.fst_mem_support_of_mem_edges p he,
   SimpleGraph.Walk.snd_mem_support_of_mem_edges p he⟩

/-- Vertex Menger theorem in terms of pairwise disjoint connected `Finset V` sets. -/
theorem menger (G : SimpleGraph V) (A B : Finset V) (m : ℕ)
    (hsep : ∀ S : Finset V, Separates G A B S → m ≤ S.card) :
    ∃ P : Fin m → Finset V,
      (∀ i, Conn G (P i)) ∧
      (∀ i, (P i ∩ A).Nonempty) ∧
      (∀ i, (P i ∩ B).Nonempty) ∧
      Pairwise (fun i j => Disjoint (P i) (P j)) := by
  classical
  suffices h : ∀ k : ℕ, ∀ (G : SimpleGraph V), Nat.card G.edgeSet ≤ k →
      ∀ (A B : Finset V) (m : ℕ),
        (∀ S : Finset V, Separates G A B S → m ≤ S.card) →
        ∃ P : Fin m → Finset V,
          (∀ i, Conn G (P i)) ∧
          (∀ i, (P i ∩ A).Nonempty) ∧
          (∀ i, (P i ∩ B).Nonempty) ∧
          Pairwise (fun i j => Disjoint (P i) (P j)) from
    h (Nat.card G.edgeSet) G le_rfl A B m hsep
  intro k
  induction k with
  | zero =>
    intro G hG0 A B m hsep
    have hno : ∀ u v : V, ¬ G.Adj u v := by
      intro u v hadj
      have hmem : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
      have hpos : 0 < G.edgeFinset.card := Finset.card_pos.mpr ⟨s(u, v), hmem⟩
      rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at hG0
      omega
    have hAB : Separates G A B (A ∩ B) := by
      intro u hu v hv p
      cases p with
      | nil => exact ⟨u, by simp, Finset.mem_inter.mpr ⟨hu, hv⟩⟩
      | cons hadj _ => exact absurd hadj (hno _ _)
    have hm : m ≤ (A ∩ B).card := hsep (A ∩ B) hAB
    let e := (A ∩ B).equivFin
    let f : Fin m → {x : V // x ∈ A ∩ B} := fun i => e.symm ⟨i.1, lt_of_lt_of_le i.2 hm⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      have h1 := e.symm.injective hij
      exact Fin.ext (Fin.mk.inj h1)
    refine ⟨fun i => {(f i).1}, fun i => conn_singleton G _, ?_, ?_, ?_⟩
    · intro i
      exact ⟨(f i).1, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, (Finset.mem_inter.mp (f i).2).1⟩⟩
    · intro i
      exact ⟨(f i).1, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, (Finset.mem_inter.mp (f i).2).2⟩⟩
    · intro i j hij
      rw [Finset.disjoint_singleton]
      intro heq
      exact hij (hf_inj (Subtype.ext heq))
  | succ k ih =>
    intro G hGk A B m hsep
    by_cases h0 : Nat.card G.edgeSet ≤ k
    · exact ih G h0 A B m hsep
    have hGcard : G.edgeFinset.card = Nat.card G.edgeSet := by
      rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
    have hpos : 0 < G.edgeFinset.card := by omega
    rcases Finset.card_pos.mp hpos with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv_adj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      have huv_ne : u ≠ v := huv_adj.ne
      let G' : SimpleGraph V := G.deleteEdges {s(u, v)}
      have hG'_le : G' ≤ G := SimpleGraph.deleteEdges_le _
      have hG'_card : Nat.card G'.edgeSet ≤ k := by
        rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
        have hsub : G'.edgeFinset ⊆ G.edgeFinset.erase s(u, v) := by
          intro x hx
          rw [Finset.mem_erase, SimpleGraph.mem_edgeFinset]
          rw [SimpleGraph.mem_edgeFinset] at hx
          simp only [G', SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at hx
          exact ⟨hx.2, hx.1⟩
        have h1 : G'.edgeFinset.card ≤ (G.edgeFinset.erase s(u, v)).card := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem he] at h1
        omega
      by_cases hG'_sep : ∀ S : Finset V, Separates G' A B S → m ≤ S.card
      · rcases ih G' hG'_card A B m hG'_sep with ⟨P, hPconn, hPA, hPB, hPdisj⟩
        exact ⟨P, fun i => conn_mono hG'_le (hPconn i), hPA, hPB, hPdisj⟩
      push Not at hG'_sep
      rcases hG'_sep with ⟨S', hS'sep, hS'lt⟩
      have huS' : u ∉ S' := by
        intro hu
        have hsepG : Separates G A B S' := by
          intro a ha b hb p
          by_cases huse : s(u, v) ∈ p.edges
          · exact ⟨u, (edge_mem_of_not_avoid p huse).1, hu⟩
          · rcases walk_in_deleteEdges_of_avoid_edge p (fun x y hm heq => huse (heq ▸ hm)) with ⟨q, hq⟩
            rcases hS'sep a ha b hb q with ⟨x, hx, hxS'⟩
            exact ⟨x, hq ▸ hx, hxS'⟩
        have := hsep S' hsepG
        omega
      have hvS' : v ∉ S' := by
        intro hv
        have hsepG : Separates G A B S' := by
          intro a ha b hb p
          by_cases huse : s(u, v) ∈ p.edges
          · exact ⟨v, (edge_mem_of_not_avoid p huse).2, hv⟩
          · rcases walk_in_deleteEdges_of_avoid_edge p (fun x y hm heq => huse (heq ▸ hm)) with ⟨q, hq⟩
            rcases hS'sep a ha b hb q with ⟨x, hx, hxS'⟩
            exact ⟨x, hq ▸ hx, hxS'⟩
        have := hsep S' hsepG
        omega
      have hsep_Su : Separates G A B (insert u S') := by
        intro a ha b hb p
        by_cases huse : s(u, v) ∈ p.edges
        · exact ⟨u, (edge_mem_of_not_avoid p huse).1, Finset.mem_insert_self _ _⟩
        · rcases walk_in_deleteEdges_of_avoid_edge p (fun x y hm heq => huse (heq ▸ hm)) with ⟨q, hq⟩
          rcases hS'sep a ha b hb q with ⟨x, hx, hxS'⟩
          exact ⟨x, hq ▸ hx, Finset.mem_insert_of_mem hxS'⟩
      have hS'_card : S'.card + 1 = m := by
        have h1 : m ≤ (insert u S').card := hsep _ hsep_Su
        rw [Finset.card_insert_of_notMem huS'] at h1
        omega
      let Z : Finset V := insert u (insert v S')
      have hAZ : ∀ T : Finset V, Separates G' A Z T → m ≤ T.card := by
        intro T hT
        apply hsep T
        intro a ha b hb p
        have hhitZ : ∃ x ∈ p.support, x ∈ Z := by
          rcases hsep_Su a ha b hb p with ⟨x, hx, hxSu⟩
          rcases Finset.mem_insert.mp hxSu with hx_eq | hxS'
          · exact ⟨x, hx, hx_eq ▸ Finset.mem_insert_self _ _⟩
          · exact ⟨x, hx, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxS')⟩
        rcases walk_first_hit p Z hhitZ with ⟨w, hw, hwZ, hfirst⟩
        let ppre := p.takeUntil w hw
        have havoid : ∀ x y : V, s(x, y) ∈ ppre.edges → s(x, y) ≠ s(u, v) := by
          intro x y hmem heq
          have hpair := edge_mem_of_not_avoid ppre (heq ▸ hmem)
          have huw : u = w := hfirst u hpair.1 (Finset.mem_insert_self _ _)
          have hvw : v = w := hfirst v hpair.2 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          exact huv_ne (huw.trans hvw.symm)
        rcases walk_in_deleteEdges_of_avoid_edge ppre havoid with ⟨q, hq⟩
        rcases hT a ha w hwZ q with ⟨x, hx, hxT⟩
        rw [hq] at hx
        exact ⟨x, SimpleGraph.Walk.support_takeUntil_subset_support p hw hx, hxT⟩
      have hZB : ∀ T : Finset V, Separates G' Z B T → m ≤ T.card := by
        intro T hT
        apply hsep T
        intro a ha b hb p
        have hsep_Su_rev := separates_symm hsep_Su
        have hhitZ : ∃ x ∈ p.reverse.support, x ∈ Z := by
          rcases hsep_Su_rev b hb a ha p.reverse with ⟨x, hx, hxSu⟩
          rcases Finset.mem_insert.mp hxSu with hx_eq | hxS'
          · exact ⟨x, hx, hx_eq ▸ Finset.mem_insert_self _ _⟩
          · exact ⟨x, hx, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxS')⟩
        rcases walk_first_hit p.reverse Z hhitZ with ⟨w, hw, hwZ, hfirst⟩
        let ppre := p.reverse.takeUntil w hw
        have havoid : ∀ x y : V, s(x, y) ∈ ppre.edges → s(x, y) ≠ s(u, v) := by
          intro x y hmem heq
          have hpair := edge_mem_of_not_avoid ppre (heq ▸ hmem)
          have huw : u = w := hfirst u hpair.1 (Finset.mem_insert_self _ _)
          have hvw : v = w := hfirst v hpair.2 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          exact huv_ne (huw.trans hvw.symm)
        rcases walk_in_deleteEdges_of_avoid_edge ppre havoid with ⟨q, hq⟩
        rcases separates_symm hT b hb w hwZ q with ⟨x, hx, hxT⟩
        rw [hq] at hx
        have hxrev : x ∈ p.reverse.support := SimpleGraph.Walk.support_takeUntil_subset_support p.reverse hw hx
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hxrev
        exact ⟨x, hxrev, hxT⟩
      rcases ih G' hG'_card A Z m hAZ with ⟨P0, hP0c, hP0A, hP0Z, hP0d⟩
      rcases ih G' hG'_card Z B m hZB with ⟨Q0, hQ0c, hQ0Z, hQ0B, hQ0d⟩
      have hPtrim : ∀ i : Fin m, ∃ (a z : V) (p : G'.Walk a z),
          p.IsPath ∧ a ∈ A ∧ z ∈ Z ∧ p.support.toFinset ⊆ P0 i ∧
          (∀ x ∈ p.support, x ∈ Z → x = z) := by
        intro i
        rcases trim_path_of_conn (hP0c i) (hP0A i) (hP0Z i) with
          ⟨a, z, p, hpPath, _, haA, _, hzZ, hpP0, _, hpZ⟩
        exact ⟨a, z, p, hpPath, haA, hzZ, fun x hx => hpP0 x (List.mem_toFinset.mp hx), hpZ⟩
      have hQtrim : ∀ j : Fin m, ∃ (z b : V) (q : G'.Walk z b),
          q.IsPath ∧ z ∈ Z ∧ b ∈ B ∧ q.support.toFinset ⊆ Q0 j ∧
          (∀ x ∈ q.support, x ∈ Z → x = z) := by
        intro j
        rcases trim_path_of_conn (hQ0c j) (hQ0Z j) (hQ0B j) with
          ⟨z, b, q, hqPath, _, hzZ, _, hbB, hqQ0, hqZ, _⟩
        exact ⟨z, b, q, hqPath, hzZ, hbB, fun x hx => hqQ0 x (List.mem_toFinset.mp hx), hqZ⟩
      choose pa pz pwalk hpPath hpaA hpzZ hpSub hpUniq using hPtrim
      choose qz qb qwalk hqPath hqzZ hqbB hqSub hqUniq using hQtrim
      let P : Fin m → Finset V := fun i => (pwalk i).support.toFinset
      let Q : Fin m → Finset V := fun j => (qwalk j).support.toFinset
      have hPdisj : Pairwise (fun i j => Disjoint (P i) (P j)) :=
        fun i j hij => (hP0d hij).mono (hpSub i) (hpSub j)
      have hQdisj : Pairwise (fun i j => Disjoint (Q i) (Q j)) :=
        fun i j hij => (hQ0d hij).mono (hqSub i) (hqSub j)
      have hpz_inj : Function.Injective pz := by
        intro i j hij
        by_contra hne
        have hm1 : pz i ∈ P i := List.mem_toFinset.mpr (pwalk i).end_mem_support
        have hm2 : pz i ∈ P j := hij ▸ List.mem_toFinset.mpr (pwalk j).end_mem_support
        exact Finset.disjoint_left.mp (hPdisj hne) hm1 hm2
      have hqz_inj : Function.Injective qz := by
        intro i j hij
        by_contra hne
        have hm1 : qz i ∈ Q i := List.mem_toFinset.mpr (qwalk i).start_mem_support
        have hm2 : qz i ∈ Q j := hij ▸ List.mem_toFinset.mpr (qwalk j).start_mem_support
        exact Finset.disjoint_left.mp (hQdisj hne) hm1 hm2
      have hPQ_inter : ∀ (i j : Fin m) (x : V), x ∈ P i → x ∈ Q j → x ∈ S' := by
        intro i j x hxP hxQ
        by_contra hxS'
        have hxP' : x ∈ (pwalk i).support := List.mem_toFinset.mp hxP
        have hxQ' : x ∈ (qwalk j).support := List.mem_toFinset.mp hxQ
        rcases hS'sep (pa i) (hpaA i) (qb j) (hqbB j)
            (((pwalk i).takeUntil x hxP').append ((qwalk j).dropUntil x hxQ')) with ⟨y, hy, hyS'⟩
        have hyZ : y ∈ Z := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyS')
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hy
        rcases hy with hy1 | hy2
        · have hy1' : y ∈ (pwalk i).support :=
            SimpleGraph.Walk.support_takeUntil_subset_support _ hxP' hy1
          have hyz : y = pz i := hpUniq i y hy1' hyZ
          have hne_x : x ≠ pz i := fun h => hxS' (h ▸ hyz ▸ hyS')
          exact nodup_takeUntil_not_end (pwalk i) (hpPath i) hxP' hne_x (hyz ▸ hy1)
        · have hy2_sup : y ∈ ((qwalk j).dropUntil x hxQ').support := List.mem_of_mem_tail hy2
          have hy2' : y ∈ (qwalk j).support :=
            SimpleGraph.Walk.support_dropUntil_subset_support _ hxQ' hy2_sup
          have hyz : y = qz j := hqUniq j y hy2' hyZ
          have hne_x : x ≠ qz j := fun h => hxS' (h ▸ hyz ▸ hyS')
          exact nodup_dropUntil_not_start (qwalk j) (hqPath j) hxQ' hne_x (hyz ▸ hy2_sup)
      -- Cardinality counting in Z = {u, v} ∪ S'
      let EP : Finset V := Finset.univ.image pz
      let EQ : Finset V := Finset.univ.image qz
      have hEP_card : EP.card = m := by
        rw [Finset.card_image_of_injective _ hpz_inj, Finset.card_fin]
      have hEQ_card : EQ.card = m := by
        rw [Finset.card_image_of_injective _ hqz_inj, Finset.card_fin]
      have hEP_sub : EP ⊆ Z := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact hpzZ i
      have hEQ_sub : EQ ⊆ Z := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        exact hqzZ j
      have hnot_u : ¬ (u ∈ EP ∧ u ∈ EQ) := by
        rintro ⟨hu1, hu2⟩
        rcases Finset.mem_image.mp hu1 with ⟨i, _, hi⟩
        rcases Finset.mem_image.mp hu2 with ⟨j, _, hj⟩
        have h1 : u ∈ P i := hi ▸ List.mem_toFinset.mpr (pwalk i).end_mem_support
        have h2 : u ∈ Q j := hj ▸ List.mem_toFinset.mpr (qwalk j).start_mem_support
        exact huS' (hPQ_inter i j u h1 h2)
      have hnot_v : ¬ (v ∈ EP ∧ v ∈ EQ) := by
        rintro ⟨hv1, hv2⟩
        rcases Finset.mem_image.mp hv1 with ⟨i, _, hi⟩
        rcases Finset.mem_image.mp hv2 with ⟨j, _, hj⟩
        have h1 : v ∈ P i := hi ▸ List.mem_toFinset.mpr (pwalk i).end_mem_support
        have h2 : v ∈ Q j := hj ▸ List.mem_toFinset.mpr (qwalk j).start_mem_support
        exact hvS' (hPQ_inter i j v h1 h2)
      have hEP_uv : (EP ∩ {u, v}).card ≥ 1 := by
        have hsub : EP ⊆ S' ∪ (EP ∩ {u, v}) := by
          intro x hx
          have hxZ := hEP_sub hx
          simp only [Z, Finset.mem_insert] at hxZ
          rcases hxZ with rfl | rfl | hxS'
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by simp⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by simp⟩)
          · exact Finset.mem_union_left _ hxS'
        have h1 : EP.card ≤ (S' ∪ (EP ∩ {u, v})).card := Finset.card_le_card hsub
        have h2 := Finset.card_union_le S' (EP ∩ {u, v})
        omega
      have hEQ_uv : (EQ ∩ {u, v}).card ≥ 1 := by
        have hsub : EQ ⊆ S' ∪ (EQ ∩ {u, v}) := by
          intro x hx
          have hxZ := hEQ_sub hx
          simp only [Z, Finset.mem_insert] at hxZ
          rcases hxZ with rfl | rfl | hxS'
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by simp⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by simp⟩)
          · exact Finset.mem_union_left _ hxS'
        have h1 : EQ.card ≤ (S' ∪ (EQ ∩ {u, v})).card := Finset.card_le_card hsub
        have h2 := Finset.card_union_le S' (EQ ∩ {u, v})
        omega
      have hdisj_uv : Disjoint (EP ∩ {u, v}) (EQ ∩ {u, v}) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_inter] at hx1 hx2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
        rcases hx1.2 with rfl | rfl
        · exact hnot_u ⟨hx1.1, hx2.1⟩
        · exact hnot_v ⟨hx1.1, hx2.1⟩
      have hsum_uv : (EP ∩ {u, v}).card + (EQ ∩ {u, v}).card ≤ 2 := by
        rw [← Finset.card_union_of_disjoint hdisj_uv]
        have hsub : (EP ∩ {u, v}) ∪ (EQ ∩ {u, v}) ⊆ ({u, v} : Finset V) := by
          intro x hx
          rcases Finset.mem_union.mp hx with h1 | h2
          · exact (Finset.mem_inter.mp h1).2
          · exact (Finset.mem_inter.mp h2).2
        exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
      have hEP_uv_eq : (EP ∩ {u, v}).card = 1 := by omega
      have hEQ_uv_eq : (EQ ∩ {u, v}).card = 1 := by omega
      have hEP_S' : S' ⊆ EP := by
        have hsub : EP ⊆ S' ∪ (EP ∩ {u, v}) := by
          intro x hx
          have hxZ := hEP_sub hx
          simp only [Z, Finset.mem_insert] at hxZ
          rcases hxZ with rfl | rfl | hxS'
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by simp⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by simp⟩)
          · exact Finset.mem_union_left _ hxS'
        have hdisjS : Disjoint S' (EP ∩ {u, v}) := by
          rw [Finset.disjoint_left]
          intro x hxS hx2
          have hxv := (Finset.mem_inter.mp hx2).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxv
          rcases hxv with rfl | rfl
          · exact huS' hxS
          · exact hvS' hxS
        have hcard_eq : EP.card = (S' ∪ (EP ∩ {u, v})).card := by
          rw [Finset.card_union_of_disjoint hdisjS, hEP_card, hEP_uv_eq, hS'_card]
        have heq := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
        rw [heq]
        exact Finset.subset_union_left
      have hEQ_S' : S' ⊆ EQ := by
        have hsub : EQ ⊆ S' ∪ (EQ ∩ {u, v}) := by
          intro x hx
          have hxZ := hEQ_sub hx
          simp only [Z, Finset.mem_insert] at hxZ
          rcases hxZ with rfl | rfl | hxS'
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by simp⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by simp⟩)
          · exact Finset.mem_union_left _ hxS'
        have hdisjS : Disjoint S' (EQ ∩ {u, v}) := by
          rw [Finset.disjoint_left]
          intro x hxS hx2
          have hxv := (Finset.mem_inter.mp hx2).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxv
          rcases hxv with rfl | rfl
          · exact huS' hxS
          · exact hvS' hxS
        have hcard_eq : EQ.card = (S' ∪ (EQ ∩ {u, v})).card := by
          rw [Finset.card_union_of_disjoint hdisjS, hEQ_card, hEQ_uv_eq, hS'_card]
        have heq := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
        rw [heq]
        exact Finset.subset_union_left
      -- Match each i : Fin m to a unique j : Fin m
      have hmatch : ∀ i : Fin m, ∃ j : Fin m,
          (pz i ∈ S' ∧ qz j = pz i) ∨
          (pz i = u ∧ qz j = v) ∨
          (pz i = v ∧ qz j = u) := by
        intro i
        have hmemZ := hpzZ i
        simp only [Z, Finset.mem_insert] at hmemZ
        rcases hmemZ with hpu | hpv | hpS
        · have huEP : u ∈ EP := hpu ▸ Finset.mem_image_of_mem pz (Finset.mem_univ i)
          have hvEQ : v ∈ EQ := by
            rcases Finset.card_eq_one.mp hEQ_uv_eq with ⟨w, hw⟩
            have hw_mem : w ∈ EQ ∩ {u, v} := hw ▸ Finset.mem_singleton_self w
            rw [Finset.mem_inter] at hw_mem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
            rcases hw_mem.2 with rfl | rfl
            · exact absurd ⟨huEP, hw_mem.1⟩ hnot_u
            · exact hw_mem.1
          rcases Finset.mem_image.mp hvEQ with ⟨j, _, hj⟩
          exact ⟨j, Or.inr (Or.inl ⟨hpu, hj⟩)⟩
        · have hvEP : v ∈ EP := hpv ▸ Finset.mem_image_of_mem pz (Finset.mem_univ i)
          have huEQ : u ∈ EQ := by
            rcases Finset.card_eq_one.mp hEQ_uv_eq with ⟨w, hw⟩
            have hw_mem : w ∈ EQ ∩ {u, v} := hw ▸ Finset.mem_singleton_self w
            rw [Finset.mem_inter] at hw_mem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
            rcases hw_mem.2 with rfl | rfl
            · exact hw_mem.1
            · exact absurd ⟨hvEP, hw_mem.1⟩ hnot_v
          rcases Finset.mem_image.mp huEQ with ⟨j, _, hj⟩
          exact ⟨j, Or.inr (Or.inr ⟨hpv, hj⟩)⟩
        · have hmemEQ : pz i ∈ EQ := hEQ_S' hpS
          rcases Finset.mem_image.mp hmemEQ with ⟨j, _, hj⟩
          exact ⟨j, Or.inl ⟨hpS, hj⟩⟩
      choose σ hσ using hmatch
      have hσ_inj : Function.Injective σ := by
        intro i₁ i₂ heq
        have h1 := hσ i₁
        have h2 := hσ i₂
        rw [heq] at h1
        rcases h1 with ⟨h1S, h1q⟩ | ⟨h1u, h1v⟩ | ⟨h1v, h1u⟩
        · rcases h2 with ⟨_, h2q⟩ | ⟨_, h2v⟩ | ⟨_, h2u⟩
          · exact hpz_inj (h1q.symm.trans h2q)
          · exact absurd (h1q.symm.trans h2v ▸ h1S) hvS'
          · exact absurd (h1q.symm.trans h2u ▸ h1S) huS'
        · rcases h2 with ⟨h2S, h2q⟩ | ⟨h2u, _⟩ | ⟨_, h2u⟩
          · exact absurd (h2q.symm.trans h1v ▸ h2S) hvS'
          · exact hpz_inj (h1u.trans h2u.symm)
          · exact absurd (h2u.symm.trans h1v) huv_ne
        · rcases h2 with ⟨h2S, h2q⟩ | ⟨_, h2v⟩ | ⟨h2v, _⟩
          · exact absurd (h2q.symm.trans h1u ▸ h2S) huS'
          · exact absurd (h1u.symm.trans h2v) huv_ne
          · exact hpz_inj (h1v.trans h2v.symm)
      refine ⟨fun i => P i ∪ Q (σ i), ?_, ?_, ?_, ?_⟩
      · intro i
        have hPc : Conn G (P i) := conn_mono hG'_le (conn_walk_support (pwalk i))
        have hQc : Conn G (Q (σ i)) := conn_mono hG'_le (conn_walk_support (qwalk (σ i)))
        have hp_end : pz i ∈ P i := List.mem_toFinset.mpr (pwalk i).end_mem_support
        have hq_start : qz (σ i) ∈ Q (σ i) := List.mem_toFinset.mpr (qwalk (σ i)).start_mem_support
        rcases hσ i with ⟨_, hqeq⟩ | ⟨hpu, hqv⟩ | ⟨hpv, hqu⟩
        · exact conn_union_inter hPc hQc ⟨pz i, Finset.mem_inter.mpr ⟨hp_end, hqeq ▸ hq_start⟩⟩
        · exact conn_union_adj hPc hQc (hpu ▸ hp_end) (hqv ▸ hq_start) huv_adj
        · exact conn_union_adj hPc hQc (hpv ▸ hp_end) (hqu ▸ hq_start) huv_adj.symm
      · intro i
        exact ⟨pa i, Finset.mem_inter.mpr
          ⟨Finset.mem_union_left _ (List.mem_toFinset.mpr (pwalk i).start_mem_support), hpaA i⟩⟩
      · intro i
        exact ⟨qb (σ i), Finset.mem_inter.mpr
          ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr (qwalk (σ i)).end_mem_support), hqbB (σ i)⟩⟩
      · intro i₁ i₂ hne
        rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
        refine ⟨⟨hPdisj hne, ?_⟩, ⟨?_, hQdisj (fun h => hne (hσ_inj h))⟩⟩
        · rw [Finset.disjoint_left]
          intro x hxP hxQ
          have hxS' : x ∈ S' := hPQ_inter i₁ (σ i₂) x hxP hxQ
          have hxZ : x ∈ Z := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxS')
          have h1 : x = pz i₁ := hpUniq i₁ x (List.mem_toFinset.mp hxP) hxZ
          have h2 : x = qz (σ i₂) := hqUniq (σ i₂) x (List.mem_toFinset.mp hxQ) hxZ
          have hσ2 := hσ i₂
          rcases hσ2 with ⟨_, hqeq⟩ | ⟨_, hqv⟩ | ⟨_, hqu⟩
          · exact hne (hpz_inj (h1.symm.trans (h2.trans hqeq)))
          · exact hvS' (hqv ▸ h2 ▸ hxS')
          · exact huS' (hqu ▸ h2 ▸ hxS')
        · rw [Finset.disjoint_left]
          intro x hxQ hxP
          have hxS' : x ∈ S' := hPQ_inter i₂ (σ i₁) x hxP hxQ
          have hxZ : x ∈ Z := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxS')
          have h1 : x = pz i₂ := hpUniq i₂ x (List.mem_toFinset.mp hxP) hxZ
          have h2 : x = qz (σ i₁) := hqUniq (σ i₁) x (List.mem_toFinset.mp hxQ) hxZ
          have hσ1 := hσ i₁
          rcases hσ1 with ⟨_, hqeq⟩ | ⟨_, hqv⟩ | ⟨_, hqu⟩
          · exact hne (hpz_inj (hqeq.symm.trans (h2.symm.trans h1)))
          · exact hvS' (hqv ▸ h2 ▸ hxS')
          · exact huS' (hqu ▸ h2 ▸ hxS')

/-- Reindexed Menger theorem: when `|X|` separates `X` from `B`, there are pairwise disjoint
connected sets `P x` (`x ∈ X`) with `x ∈ P x` and `(P x ∩ B).Nonempty`. -/
lemma menger_indexed (G : SimpleGraph V) (X B : Finset V)
    (hsep : ∀ S : Finset V, Separates G X B S → X.card ≤ S.card) :
    ∃ P : V → Finset V,
      (∀ x ∈ X, Conn G (P x)) ∧
      (∀ x ∈ X, x ∈ P x) ∧
      (∀ x ∈ X, (P x ∩ B).Nonempty) ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (P x) (P y)) := by
  classical
  rcases menger G X B X.card hsep with ⟨Q, hQc, hQX, hQB, hQd⟩
  have hpick : ∀ i : Fin X.card, ∃ x : {v : V // v ∈ X}, x.1 ∈ Q i := by
    intro i
    rcases hQX i with ⟨x, hx⟩
    rw [Finset.mem_inter] at hx
    exact ⟨⟨x, hx.2⟩, hx.1⟩
  choose f hf using hpick
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have h1 : (f i).1 ∈ Q i := hf i
    have h2 : (f i).1 ∈ Q j := hij ▸ hf j
    exact Finset.disjoint_left.mp (hQd hne) h1 h2
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp⟩
  let e : Fin X.card ≃ {v : V // v ∈ X} := Equiv.ofBijective f hf_bij
  refine ⟨fun x => if hx : x ∈ X then Q (e.symm ⟨x, hx⟩) else ∅, ?_, ?_, ?_, ?_⟩
  · intro x hx; simp [hx, hQc]
  · intro x hx
    simp only [hx, ↓reduceDIte]
    have h1 : (f (e.symm ⟨x, hx⟩)).1 ∈ Q (e.symm ⟨x, hx⟩) := hf _
    have h2 : f (e.symm ⟨x, hx⟩) = ⟨x, hx⟩ := e.apply_symm_apply ⟨x, hx⟩
    simpa [h2] using h1
  · intro x hx; simp [hx, hQB]
  · intro x hx y hy hxy
    simp only [hx, hy, ↓reduceDIte]
    apply hQd
    intro heq
    have h1 := congrArg e heq
    simp only [Equiv.apply_symm_apply, Subtype.mk.injEq] at h1
    exact hxy h1

end Menger

/-! ### Section 3: Tree-Decompositions & Leaf-Admissible Bellenbaum-Diestel Duality -/

section TreeDecomp

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A finite tree-decomposition of the induced subgraph of `G` on `H : Finset V`. -/
structure TreeDecompOn (G : SimpleGraph V) (H : Finset V) where
  T : Type
  instFin : Fintype T
  instDec : DecidableEq T
  adj : SimpleGraph T
  isTree : adj.IsTree
  bag : T → Finset V
  bag_sub : ∀ t, bag t ⊆ H
  coverV : ∀ v ∈ H, ∃ t : T, v ∈ bag t
  coverE : ∀ u ∈ H, ∀ v ∈ H, G.Adj u v → ∃ t : T, u ∈ bag t ∧ v ∈ bag t
  conn : ∀ v ∈ H, (adj.induce {t : T | v ∈ bag t}).Connected

/-- A bramble in `G`: a finite family of pairwise touching connected subsets of `V`. -/
def IsBramble (G : SimpleGraph V) (B : Finset (Finset V)) : Prop :=
  (∀ b ∈ B, Conn G b) ∧ ∀ b₁ ∈ B, ∀ b₂ ∈ B, TouchFin G b₁ b₂

/-- `X` covers a bramble `B` if it intersects every member of `B`. -/
def Covers (B : Finset (Finset V)) (X : Finset V) : Prop :=
  ∀ b ∈ B, (b ∩ X).Nonempty

/-- Number of neighbors of `t` in a finite simple graph `adj`. -/
noncomputable def deg (T : Type) [Fintype T] (adj : SimpleGraph T) (t : T) : ℕ := by
  classical
  exact (adj.neighborFinset t).card

lemma deg_eq_card_neighborFinset {T : Type} [Fintype T] (adj : SimpleGraph T)
    (t : T) [Fintype (adj.neighborSet t)] :
    deg T adj t = (adj.neighborFinset t).card := by
  unfold deg
  congr 1
  ext x
  simp [SimpleGraph.mem_neighborFinset]

/-- Leaf-admissibility of a tree-decomposition with respect to a bramble `B` and bound `k`. -/
def LeafAdmissible (G : SimpleGraph V) (k : ℕ) (B : Finset (Finset V))
    {H : Finset V} (D : TreeDecompOn G H) : Prop :=
  letI := D.instFin
  ∀ t : D.T, (D.bag t).card < k ∨ (deg D.T D.adj t ≤ 1 ∧ ¬ Covers B (D.bag t))

lemma exists_adj_mem_tail_of_ne {T : Type} {adj : SimpleGraph T} {u v : T}
    (p : adj.Walk u v) (huv : u ≠ v) : ∃ y, adj.Adj u y ∧ y ∈ p.support.tail := by
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ y _ hadj _ => exact ⟨y, hadj, by simp⟩

lemma conn_remove_leaves {T : Type} [Fintype T] [DecidableEq T]
    {adj : SimpleGraph T} (U S : Set T)
    (hU : (adj.induce U).Connected) (hSU : S ⊆ U) (hS_ne : S.Nonempty)
    (hleaves : ∀ t ∈ U, t ∉ S → deg T adj t ≤ 1) :
    (adj.induce S).Connected := by
  classical
  have : Nonempty S := hS_ne.to_subtype
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
  rcases hU.preconnected ⟨a, hSU ha⟩ ⟨b, hSU hb⟩ with ⟨w⟩
  let q := (w.map (SimpleGraph.Embedding.induce U).toHom).toPath
  have hqU : ∀ x ∈ q.1.support, x ∈ U := by
    intro x hx
    have hx' := SimpleGraph.Walk.support_bypass_subset_support _ hx
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hx'
    rcases hx' with ⟨y, _, rfl⟩
    exact y.2
  have hqS : ∀ x ∈ q.1.support, x ∈ S := by
    intro x hx
    by_cases hxa : x = a
    · exact hxa ▸ ha
    by_cases hxb : x = b
    · exact hxb ▸ hb
    by_contra hxS
    have hdeg1 : (adj.neighborFinset x).card ≤ 1 := hleaves x (hqU x hx) hxS
    let p1 := q.1.takeUntil x hx
    let p2 := q.1.dropUntil x hx
    rcases exists_adj_mem_tail_of_ne p1.reverse hxa with ⟨y₁, hy₁adj, hy₁tail⟩
    rcases exists_adj_mem_tail_of_ne p2 hxb with ⟨y₂, hy₂adj, hy₂tail⟩
    have hy₁mem : y₁ ∈ p1.support := by
      have hm : y₁ ∈ p1.reverse.support := List.mem_of_mem_tail hy₁tail
      rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hm
    have hy12 : y₁ ≠ y₂ := by
      intro heq
      have hspec := SimpleGraph.Walk.take_spec q.1 hx
      have hnodup := q.2.support_nodup
      rw [← hspec, SimpleGraph.Walk.support_append] at hnodup
      exact (List.nodup_append.mp hnodup).2.2 y₁ hy₁mem y₂ hy₂tail heq
    have hsub : ({y₁, y₂} : Finset T) ⊆ adj.neighborFinset x := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl
      · exact hy₁adj
      · exact hy₂adj
    have hcard : 2 ≤ (adj.neighborFinset x).card := by
      calc 2 = ({y₁, y₂} : Finset T).card := (Finset.card_pair hy12).symm
        _ ≤ (adj.neighborFinset x).card := Finset.card_le_card hsub
    omega
  have hlift : ∀ {u v : T} (p : adj.Walk u v) (hp : ∀ x ∈ p.support, x ∈ S),
      (adj.induce S).Reachable ⟨u, hp u p.start_mem_support⟩ ⟨v, hp v p.end_mem_support⟩ := by
    intro u v p hp
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hadj rest ih =>
      have hx : x ∈ S := hp x (by simp)
      have hy : y ∈ S := hp y (by simp)
      exact (SimpleGraph.Adj.reachable (G := adj.induce S) (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) hadj).trans
        (ih fun w hw => hp w (by simp [hw]))
  exact hlift q.1 hqS

omit [Fintype V] in
lemma conn_union_bags {G : SimpleGraph V} {H : Finset V} (D : TreeDecompOn G H)
    {P : Finset V} (hPH : P ⊆ H) (hP : Conn G P) :
    (D.adj.induce {t : D.T | (D.bag t ∩ P).Nonempty}).Connected := by
  let U : Set D.T := {t : D.T | (D.bag t ∩ P).Nonempty}
  rcases conn_nonempty hP with ⟨v₀, hv₀⟩
  rcases D.coverV v₀ (hPH hv₀) with ⟨t₀, ht₀⟩
  have : Nonempty U := ⟨⟨t₀, ⟨v₀, Finset.mem_inter.mpr ⟨ht₀, hv₀⟩⟩⟩⟩
  have hreach_same : ∀ (v : V) (hvP : v ∈ P) (t₁ t₂ : D.T)
      (h1 : v ∈ D.bag t₁) (h2 : v ∈ D.bag t₂),
      (D.adj.induce U).Reachable
        ⟨t₁, ⟨v, Finset.mem_inter.mpr ⟨h1, hvP⟩⟩⟩
        ⟨t₂, ⟨v, Finset.mem_inter.mpr ⟨h2, hvP⟩⟩⟩ := by
    intro v hvP t₁ t₂ h1 h2
    rcases (D.conn v (hPH hvP)).preconnected ⟨t₁, h1⟩ ⟨t₂, h2⟩ with ⟨w⟩
    let f : D.adj.induce {t : D.T | v ∈ D.bag t} →g D.adj.induce U :=
      { toFun := fun x => ⟨x.1, ⟨v, Finset.mem_inter.mpr ⟨x.2, hvP⟩⟩⟩
        map_rel' := fun h => h }
    exact ⟨w.map f⟩
  refine ⟨fun ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ => ?_⟩
  rcases ht₁ with ⟨u, hu⟩
  rcases ht₂ with ⟨v, hv⟩
  rw [Finset.mem_inter] at hu hv
  rcases walk_of_reachable_induce hu.2 hv.2 (hP.preconnected ⟨u, hu.2⟩ ⟨v, hv.2⟩) with ⟨p, hp⟩
  have hstep : ∀ {a b : V} (w : G.Walk a b) (hw : ∀ x ∈ w.support, x ∈ P)
      (s₁ s₂ : D.T) (hs₁ : a ∈ D.bag s₁) (hs₂ : b ∈ D.bag s₂),
      (D.adj.induce U).Reachable
        ⟨s₁, ⟨a, Finset.mem_inter.mpr ⟨hs₁, hw a w.start_mem_support⟩⟩⟩
        ⟨s₂, ⟨b, Finset.mem_inter.mpr ⟨hs₂, hw b w.end_mem_support⟩⟩⟩ := by
    intro a b w
    induction w with
    | nil =>
      intro hw s₁ s₂ hs₁ hs₂
      exact hreach_same _ (hw _ (by simp)) s₁ s₂ hs₁ hs₂
    | @cons x y z hadj rest ih =>
      intro hw s₁ s₂ hs₁ hs₂
      have hxP : x ∈ P := hw x (by simp)
      have hyP : y ∈ P := hw y (by simp)
      rcases D.coverE x (hPH hxP) y (hPH hyP) hadj with ⟨s₃, hs₃x, hs₃y⟩
      have h1 := hreach_same x hxP s₁ s₃ hs₁ hs₃x
      have h2 := ih (fun q hq => hw q (by simp [hq])) s₃ s₂ hs₃y hs₂
      exact h1.trans h2
  exact hstep p hp t₁ t₂ hu.1 hv.1

/-- Glue a finite family of rooted leaf-admissible tree-decompositions on components of `G - X`
at a central bag `X`. -/
lemma glue_treeDecomp {G : SimpleGraph V} {k : ℕ} {B : Finset (Finset V)}
    {X : Finset V} (hXk : X.card < k)
    (Comps : Finset (Finset V))
    (_hComps_disj : ∀ C ∈ Comps, Disjoint C X)
    (hComps_pair : ∀ C₁ ∈ Comps, ∀ C₂ ∈ Comps, C₁ ≠ C₂ → Disjoint C₁ C₂)
    (hComps_cover : ∀ v : V, v ∉ X → ∃ C ∈ Comps, v ∈ C)
    (hComps_adj : ∀ C ∈ Comps, ∀ u ∈ C, ∀ v : V, G.Adj u v → v ∈ C ∪ X)
    (hPieces : ∀ C ∈ Comps, ∃ (D : TreeDecompOn G (C ∪ X)) (r : D.T),
      D.bag r = X ∧ LeafAdmissible G k B D) :
    ∃ D : TreeDecompOn G Finset.univ, LeafAdmissible G k B D := by
  classical
  choose D r hr_bag hr_adm using hPieces
  let T : Type := Option (Σ C : {C // C ∈ Comps}, (D C.1 C.2).T)
  let _ : ∀ C : {C // C ∈ Comps}, Fintype (D C.1 C.2).T := fun C => (D C.1 C.2).instFin
  let _ : ∀ C : {C // C ∈ Comps}, DecidableEq (D C.1 C.2).T := fun C => (D C.1 C.2).instDec
  let adj : SimpleGraph T :=
    { Adj := fun a b =>
        match a, b with
        | none, some ⟨C, t⟩ => t = r C.1 C.2
        | some ⟨C, t⟩, none => t = r C.1 C.2
        | some ⟨C₁, t₁⟩, some ⟨C₂, t₂⟩ => ∃ h : C₁ = C₂, (D C₁.1 C₁.2).adj.Adj t₁ (h ▸ t₂)
        | none, none => False
      symm := ⟨fun a b hab => by
        cases a with
        | none =>
          cases b with
          | none => exact hab
          | some x => exact hab
        | some x =>
          cases b with
          | none => exact hab
          | some y =>
            rcases x with ⟨C₁, t₁⟩; rcases y with ⟨C₂, t₂⟩
            rcases hab with ⟨rfl, hadj⟩
            exact ⟨rfl, hadj.symm⟩⟩
      loopless := ⟨fun a ha => by
        cases a with
        | none => exact ha
        | some x =>
          rcases x with ⟨C, t⟩
          rcases ha with ⟨_, hadj⟩
          exact hadj.ne rfl⟩ }
  have hliftC : ∀ (C : {C // C ∈ Comps}) (t₁ t₂ : (D C.1 C.2).T),
      (D C.1 C.2).adj.Reachable t₁ t₂ →
      adj.Reachable (some ⟨C, t₁⟩) (some ⟨C, t₂⟩) := by
    intro C t₁ t₂ hr
    rcases hr with ⟨w⟩
    let f : (D C.1 C.2).adj →g adj :=
      { toFun := fun t => some ⟨C, t⟩
        map_rel' := fun h => ⟨rfl, h⟩ }
    exact ⟨w.map f⟩
  have hconn : adj.Connected := by
    have : Nonempty T := ⟨none⟩
    refine ⟨fun a b => ?_⟩
    have hto : ∀ z : T, adj.Reachable z none := by
      intro z
      cases z with
      | none => exact SimpleGraph.Reachable.refl _
      | some x =>
        rcases x with ⟨C, t⟩
        have h1 : adj.Reachable (some ⟨C, t⟩) (some ⟨C, r C.1 C.2⟩) :=
          hliftC C t (r C.1 C.2) ((D C.1 C.2).isTree.connected.preconnected t (r C.1 C.2))
        have h2 : adj.Adj (some ⟨C, r C.1 C.2⟩) none := rfl
        exact h1.trans h2.reachable
    exact (hto a).trans (hto b).symm
  have hisTree : adj.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    -- Count edges of adj = |Comps| + ∑ C, |(D C).adj.edgeSet|
    let bridgeEdge : {C // C ∈ Comps} → Sym2 T :=
      fun C => s(none, some ⟨C, r C.1 C.2⟩)
    let innerEdge : (Σ C : {C // C ∈ Comps}, (D C.1 C.2).adj.edgeSet) → Sym2 T :=
      fun ⟨C, ⟨e, _⟩⟩ => e.map (fun t => some ⟨C, t⟩)
    let sumEdge : {C // C ∈ Comps} ⊕ (Σ C : {C // C ∈ Comps}, (D C.1 C.2).adj.edgeSet) → adj.edgeSet :=
      fun x => match x with
      | Sum.inl C => ⟨bridgeEdge C, rfl⟩
      | Sum.inr ⟨C, ⟨e, he⟩⟩ =>
        ⟨e.map (fun t => some ⟨C, t⟩), by
          induction e using Sym2.ind with
          | _ t₁ t₂ =>
            exact ⟨rfl, he⟩⟩
    have hbij : Function.Bijective sumEdge := by
      constructor
      · intro x₁ x₂ heq
        cases x₁ with
        | inl C₁ =>
          cases x₂ with
          | inl C₂ =>
            have h1 := congrArg Subtype.val heq
            simp only [sumEdge, bridgeEdge, Sym2.eq_iff,
              reduceCtorEq, false_and, or_false, true_and] at h1
            exact congrArg Sum.inl (Sigma.mk.inj (Option.some.inj h1)).1
          | inr y₂ =>
            rcases y₂ with ⟨C₂, ⟨e₂, he₂⟩⟩
            have h1 := congrArg Subtype.val heq
            induction e₂ using Sym2.ind with
            | _ t₁ t₂ =>
              simp only [sumEdge, bridgeEdge, Sym2.map_mk, Sym2.eq_iff,
                reduceCtorEq, false_and, or_self] at h1
        | inr y₁ =>
          cases x₂ with
          | inl C₂ =>
            rcases y₁ with ⟨C₁, ⟨e₁, he₁⟩⟩
            have h1 := congrArg Subtype.val heq
            induction e₁ using Sym2.ind with
            | _ t₁ t₂ =>
              simp only [sumEdge, bridgeEdge, Sym2.map_mk, Sym2.eq_iff,
                reduceCtorEq, false_and, and_false, or_self] at h1
          | inr y₂ =>
            rcases y₁ with ⟨C₁, ⟨e₁, he₁⟩⟩
            rcases y₂ with ⟨C₂, ⟨e₂, he₂⟩⟩
            have h1 := congrArg Subtype.val heq
            induction e₁ using Sym2.ind with
            | _ t₁ t₂ =>
              induction e₂ using Sym2.ind with
              | _ s₁ s₂ =>
                simp only [sumEdge, Sym2.map_mk, Sym2.eq_iff] at h1
                rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
                · rcases Sigma.mk.inj (Option.some.inj ha) with ⟨rfl, ht1⟩
                  rcases Sigma.mk.inj (Option.some.inj hb) with ⟨_, ht2⟩
                  simp only [heq_eq_eq] at ht1 ht2
                  subst ht1 ht2
                  rfl
                · rcases Sigma.mk.inj (Option.some.inj ha) with ⟨rfl, ht1⟩
                  rcases Sigma.mk.inj (Option.some.inj hb) with ⟨_, ht2⟩
                  simp only [heq_eq_eq] at ht1 ht2
                  subst ht1 ht2
                  congr 1; congr 1; exact Subtype.ext Sym2.eq_swap
      · intro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ a b =>
          cases a with
          | none =>
            cases b with
            | none => exact False.elim he
            | some x =>
              rcases x with ⟨C, t⟩
              have ht : t = r C.1 C.2 := he
              subst ht
              exact ⟨Sum.inl C, rfl⟩
          | some x =>
            cases b with
            | none =>
              rcases x with ⟨C, t⟩
              have ht : t = r C.1 C.2 := he
              subst ht
              refine ⟨Sum.inl C, Subtype.ext ?_⟩
              exact Sym2.eq_swap
            | some y =>
              rcases x with ⟨C₁, t₁⟩; rcases y with ⟨C₂, t₂⟩
              rcases he with ⟨rfl, hadj⟩
              exact ⟨Sum.inr ⟨C₁, ⟨s(t₁, t₂), hadj⟩⟩, rfl⟩
    have hcard_e : Fintype.card adj.edgeSet =
        Fintype.card {C // C ∈ Comps} + ∑ C : {C // C ∈ Comps}, Fintype.card (D C.1 C.2).adj.edgeSet := by
      rw [← Fintype.card_of_bijective hbij, Fintype.card_sum, Fintype.card_sigma]
    have hcard_T : Fintype.card T = 1 + ∑ C : {C // C ∈ Comps}, Fintype.card (D C.1 C.2).T := by
      rw [Fintype.card_option, Fintype.card_sigma, add_comm]
    have htree_C : ∀ C : {C // C ∈ Comps},
        Fintype.card (D C.1 C.2).adj.edgeSet + 1 = Fintype.card (D C.1 C.2).T := by
      intro C
      have h1 := ((SimpleGraph.isTree_iff_connected_and_card (G := (D C.1 C.2).adj)).mp
        (D C.1 C.2).isTree).2
      simpa [Nat.card_eq_fintype_card] using h1
    rw [hcard_e, hcard_T]
    have hsum : ∑ C : {C // C ∈ Comps}, (Fintype.card (D C.1 C.2).adj.edgeSet + 1) =
        ∑ C : {C // C ∈ Comps}, Fintype.card (D C.1 C.2).T :=
      Finset.sum_congr rfl (fun C _ => htree_C C)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum
    omega
  let bag : T → Finset V := fun a =>
    match a with
    | none => X
    | some ⟨C, t⟩ => (D C.1 C.2).bag t
  have hcoverV : ∀ v ∈ (Finset.univ : Finset V), ∃ t : T, v ∈ bag t := by
    intro v _
    by_cases hvX : v ∈ X
    · exact ⟨none, hvX⟩
    · rcases hComps_cover v hvX with ⟨C, hC, hvC⟩
      rcases (D C hC).coverV v (Finset.mem_union_left X hvC) with ⟨t, ht⟩
      exact ⟨some ⟨⟨C, hC⟩, t⟩, ht⟩
  have hcoverE : ∀ u ∈ (Finset.univ : Finset V), ∀ v ∈ (Finset.univ : Finset V),
      G.Adj u v → ∃ t : T, u ∈ bag t ∧ v ∈ bag t := by
    intro u _ v _ hadj
    by_cases huX : u ∈ X
    · by_cases hvX : v ∈ X
      · exact ⟨none, huX, hvX⟩
      · rcases hComps_cover v hvX with ⟨C, hC, hvC⟩
        rcases (D C hC).coverE u (Finset.mem_union_right C huX) v
          (Finset.mem_union_left X hvC) hadj with ⟨t, ht⟩
        exact ⟨some ⟨⟨C, hC⟩, t⟩, ht⟩
    · rcases hComps_cover u huX with ⟨C, hC, huC⟩
      have hvCX : v ∈ C ∪ X := hComps_adj C hC u huC v hadj
      rcases (D C hC).coverE u (Finset.mem_union_left X huC) v hvCX hadj with ⟨t, ht⟩
      exact ⟨some ⟨⟨C, hC⟩, t⟩, ht⟩
  have hconnBag : ∀ v ∈ (Finset.univ : Finset V),
      (adj.induce {t : T | v ∈ bag t}).Connected := by
    intro v _
    by_cases hvX : v ∈ X
    · have : Nonempty ({t : T | v ∈ bag t}) := ⟨⟨none, hvX⟩⟩
      refine ⟨fun a b => ?_⟩
      have hto : ∀ z : {t : T | v ∈ bag t},
          (adj.induce {t : T | v ∈ bag t}).Reachable z ⟨none, hvX⟩ := by
        rintro ⟨z, hz⟩
        cases z with
        | none => exact SimpleGraph.Reachable.refl _
        | some x =>
          rcases x with ⟨C, t⟩
          have hr_mem : v ∈ (D C.1 C.2).bag (r C.1 C.2) := (hr_bag C.1 C.2).symm ▸ hvX
          rcases ((D C.1 C.2).conn v (Finset.mem_union_right C.1 hvX)).preconnected
            ⟨t, hz⟩ ⟨r C.1 C.2, hr_mem⟩ with ⟨w⟩
          let f : (D C.1 C.2).adj.induce {s | v ∈ (D C.1 C.2).bag s} →g
              adj.induce {s : T | v ∈ bag s} :=
            { toFun := fun s => ⟨some ⟨C, s.1⟩, s.2⟩
              map_rel' := fun h => ⟨rfl, h⟩ }
          have h1 : (adj.induce {s : T | v ∈ bag s}).Reachable
              ⟨some ⟨C, t⟩, hz⟩ ⟨some ⟨C, r C.1 C.2⟩, hr_mem⟩ := ⟨w.map f⟩
          have h2 : (adj.induce {s : T | v ∈ bag s}).Adj
              ⟨some ⟨C, r C.1 C.2⟩, hr_mem⟩ ⟨none, hvX⟩ := rfl
          exact h1.trans h2.reachable
      exact (hto a).trans (hto b).symm
    · rcases hComps_cover v hvX with ⟨C₀, hC₀, hvC₀⟩
      have honly : ∀ (C : {C // C ∈ Comps}) (t : (D C.1 C.2).T),
          v ∈ (D C.1 C.2).bag t → C = ⟨C₀, hC₀⟩ := by
        intro C t hvt
        have hsub := (D C.1 C.2).bag_sub t hvt
        rcases Finset.mem_union.mp hsub with hvC | hvX'
        · by_contra hne
          have hne' : C.1 ≠ C₀ := fun h => hne (Subtype.ext h)
          exact Finset.disjoint_left.mp (hComps_pair C.1 C.2 C₀ hC₀ hne') hvC hvC₀
        · exact absurd hvX' hvX
      rcases (D C₀ hC₀).coverV v (Finset.mem_union_left X hvC₀) with ⟨t₀, ht₀⟩
      have : Nonempty ({t : T | v ∈ bag t}) := ⟨⟨some ⟨⟨C₀, hC₀⟩, t₀⟩, ht₀⟩⟩
      refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
      cases a with
      | none => exact absurd ha hvX
      | some x =>
        cases b with
        | none => exact absurd hb hvX
        | some y =>
          rcases x with ⟨C₁, t₁⟩; rcases y with ⟨C₂, t₂⟩
          have h1 : C₁ = ⟨C₀, hC₀⟩ := honly C₁ t₁ ha
          have h2 : C₂ = ⟨C₀, hC₀⟩ := honly C₂ t₂ hb
          subst h1 h2
          rcases ((D C₀ hC₀).conn v (Finset.mem_union_left X hvC₀)).preconnected
            ⟨t₁, ha⟩ ⟨t₂, hb⟩ with ⟨w⟩
          let f : (D C₀ hC₀).adj.induce {s | v ∈ (D C₀ hC₀).bag s} →g
              adj.induce {s : T | v ∈ bag s} :=
            { toFun := fun s => ⟨some ⟨⟨C₀, hC₀⟩, s.1⟩, s.2⟩
              map_rel' := fun h => ⟨rfl, h⟩ }
          exact ⟨w.map f⟩
  let Dfull : TreeDecompOn G Finset.univ :=
    { T := T
      instFin := inferInstance
      instDec := inferInstance
      adj := adj
      isTree := hisTree
      bag := bag
      bag_sub := fun _ _ _ => Finset.mem_univ _
      coverV := hcoverV
      coverE := hcoverE
      conn := hconnBag }
  refine ⟨Dfull, ?_⟩
  intro a
  cases a with
  | none => exact Or.inl hXk
  | some x =>
    rcases x with ⟨C, t⟩
    by_cases hlt : ((D C.1 C.2).bag t).card < k
    · exact Or.inl hlt
    · have htr : t ≠ r C.1 C.2 := by
        intro heq
        exact hlt (by rw [heq, hr_bag]; exact hXk)
      rcases hr_adm C.1 C.2 t with hlt' | ⟨hdeg, hncov⟩
      · exact Or.inl hlt'
      · right
        refine ⟨?_, hncov⟩
        have hsub : adj.neighborFinset (some ⟨C, t⟩) ⊆
            ((D C.1 C.2).adj.neighborFinset t).image (fun t' => (some ⟨C, t'⟩ : T)) := by
          intro b hb
          rw [SimpleGraph.mem_neighborFinset] at hb
          cases b with
          | none => exact absurd hb htr
          | some y =>
            rcases y with ⟨C', t'⟩
            rcases hb with ⟨rfl, hadj'⟩
            exact Finset.mem_image_of_mem _ (by rw [SimpleGraph.mem_neighborFinset]; exact hadj')
        have h1 : (adj.neighborFinset (some ⟨C, t⟩)).card ≤
            (((D C.1 C.2).adj.neighborFinset t).image (fun t' => (some ⟨C, t'⟩ : T))).card :=
          Finset.card_le_card hsub
        change deg T adj (some ⟨C, t⟩) ≤ 1
        rw [deg_eq_card_neighborFinset]
        rw [deg_eq_card_neighborFinset] at hdeg
        exact (h1.trans Finset.card_image_le).trans hdeg

/-- Bellenbaum-Diestel duality: if `k >= 1` and every bramble in `G` has a cover of size `< k`,
then every bramble `B` admits a leaf-admissible tree-decomposition of `G`. -/
theorem bellenbaum_diestel (G : SimpleGraph V) (k : ℕ) (_hk : 1 ≤ k)
    (hnobram : ∀ B : Finset (Finset V), IsBramble G B → ∃ X : Finset V, Covers B X ∧ X.card < k) :
    ∀ B : Finset (Finset V), IsBramble G B →
      ∃ D : TreeDecompOn G Finset.univ, LeafAdmissible G k B D := by
  classical
  suffices h : ∀ n : ℕ, ∀ B : Finset (Finset V),
      Fintype.card (Finset V) - B.card ≤ n → IsBramble G B →
      ∃ D : TreeDecompOn G Finset.univ, LeafAdmissible G k B D from
    fun B hB => h (Fintype.card (Finset V) - B.card) B le_rfl hB
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B hn hB
    -- Pick a minimum-size cover X of B
    have hex : ∃ m : ℕ, ∃ X : Finset V, Covers B X ∧ X.card = m := by
      rcases hnobram B hB with ⟨X, hXcov, _⟩
      exact ⟨X.card, X, hXcov, rfl⟩
    let l := Nat.find hex
    rcases Nat.find_spec hex with ⟨X, hXcov, hXcard⟩
    have hXmin : ∀ S : Finset V, Covers B S → X.card ≤ S.card := by
      intro S hScov
      rw [hXcard]
      exact Nat.find_min' hex ⟨S, hScov, rfl⟩
    have hXk : X.card < k := by
      rcases hnobram B hB with ⟨X₀, hX₀cov, hX₀lt⟩
      exact lt_of_le_of_lt (hXmin X₀ hX₀cov) hX₀lt
    let Comps : Finset (Finset V) := (Finset.univ \ X).image (compFinset G X)
    have hComps_disj : ∀ C ∈ Comps, Disjoint C X := by
      intro C hC
      rcases Finset.mem_image.mp hC with ⟨c, _, rfl⟩
      exact compFinset_disjoint
    have hComps_pair : ∀ C₁ ∈ Comps, ∀ C₂ ∈ Comps, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
      intro C₁ hC₁ C₂ hC₂ hne
      rcases Finset.mem_image.mp hC₁ with ⟨c₁, _, rfl⟩
      rcases Finset.mem_image.mp hC₂ with ⟨c₂, _, rfl⟩
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      exact hne ((compFinset_eq_of_mem hv₁).trans (compFinset_eq_of_mem hv₂).symm)
    have hComps_cover : ∀ v : V, v ∉ X → ∃ C ∈ Comps, v ∈ C := by
      intro v hvX
      exact ⟨compFinset G X v, Finset.mem_image_of_mem _ (by simp [hvX]), self_mem_compFinset hvX⟩
    have hComps_adj : ∀ C ∈ Comps, ∀ u ∈ C, ∀ v : V, G.Adj u v → v ∈ C ∪ X := by
      intro C hC u hu v hadj
      rcases Finset.mem_image.mp hC with ⟨c, _, rfl⟩
      by_cases hvX : v ∈ X
      · exact Finset.mem_union_right _ hvX
      · exact Finset.mem_union_left _ (compFinset_adj_mem hu hadj hvX)
    -- Check if we already get a B-admissible decomposition of G from some B ∪ {C}
    by_cases halready : ∃ D : TreeDecompOn G Finset.univ, LeafAdmissible G k B D
    · exact halready
    -- Otherwise, build a rooted B-admissible piece for each component C ∈ Comps
    apply glue_treeDecomp hXk Comps hComps_disj hComps_pair hComps_cover hComps_adj
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨c₀, hc₀_mem, rfl⟩
    have hc₀ : c₀ ∉ X := (Finset.mem_sdiff.mp hc₀_mem).2
    let C := compFinset G X c₀
    have hCconn : Conn G C := compFinset_conn hc₀
    have hCdisj : Disjoint C X := compFinset_disjoint
    by_cases htouch : ∀ b ∈ B, TouchFin G b C
    · -- Case 2: C touches every b ∈ B, so B' = insert C B is a strictly larger bramble
      have hCnotB : C ∉ B := by
        intro hCB
        rcases hXcov C hCB with ⟨v, hv⟩
        rw [Finset.mem_inter] at hv
        exact Finset.disjoint_left.mp hCdisj hv.1 hv.2
      let B' : Finset (Finset V) := insert C B
      have hB'bram : IsBramble G B' := by
        refine ⟨?_, ?_⟩
        · intro b hb
          rcases Finset.mem_insert.mp hb with rfl | hbB
          · exact hCconn
          · exact hB.1 b hbB
        · intro b₁ hb₁ b₂ hb₂
          rcases Finset.mem_insert.mp hb₁ with rfl | hb₁B
          · rcases Finset.mem_insert.mp hb₂ with rfl | hb₂B
            · exact ⟨c₀, self_mem_compFinset hc₀, c₀, self_mem_compFinset hc₀, Or.inl rfl⟩
            · exact touchFin_symm (htouch b₂ hb₂B)
          · rcases Finset.mem_insert.mp hb₂ with rfl | hb₂B
            · exact htouch b₁ hb₁B
            · exact hB.2 b₁ hb₁B b₂ hb₂B
      have hB'card : B'.card = B.card + 1 := Finset.card_insert_of_notMem hCnotB
      have hB'le : B'.card ≤ Fintype.card (Finset V) := Finset.card_le_univ B'
      have hlt : Fintype.card (Finset V) - B'.card < n := by omega
      rcases ih (Fintype.card (Finset V) - B'.card) hlt B' le_rfl hB'bram with ⟨D', hD'adm⟩
      let _ := D'.instFin
      let _ := D'.instDec
      have hnotAdm : ¬ LeafAdmissible G k B D' := fun h => halready ⟨D', h⟩
      simp only [LeafAdmissible] at hnotAdm
      push Not at hnotAdm
      rcases hnotAdm with ⟨s, hs_card, hs_bad⟩
      have hs_adm' := hD'adm s
      have hs_leaf : deg D'.T D'.adj s ≤ 1 ∧ ¬ Covers B' (D'.bag s) := by
        rcases hs_adm' with hlt_s | hleaf_s
        · omega
        · exact hleaf_s
      have hs_covB : Covers B (D'.bag s) := hs_bad hs_leaf.1
      have hs_disjC : Disjoint C (D'.bag s) := by
        rw [Finset.disjoint_iff_inter_eq_empty]
        by_contra hne
        have hne' : (C ∩ D'.bag s).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
        apply hs_leaf.2
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hbB
        · exact hne'
        · exact hs_covB b hbB
      -- Build G_out with all edges touching C removed
      let Gout : SimpleGraph V :=
        { Adj := fun u v => G.Adj u v ∧ u ∉ C ∧ v ∉ C
          symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
          loopless := ⟨fun _ ⟨h1, _, _⟩ => h1.ne rfl⟩ }
      have hGout_le : Gout ≤ G := fun _ _ h => h.1
      have hsep_out : ∀ S : Finset V, Separates Gout X (D'.bag s) S → X.card ≤ S.card := by
        intro S hS
        apply hXmin S
        intro b hbB
        rcases hXcov b hbB with ⟨x₀, hx₀⟩
        rcases hs_covB b hbB with ⟨z₀, hz₀⟩
        rw [Finset.mem_inter] at hx₀ hz₀
        rcases walk_of_reachable_induce hx₀.1 hz₀.1 ((hB.1 b hbB).preconnected ⟨x₀, hx₀.1⟩ ⟨z₀, hz₀.1⟩) with
          ⟨p, hp⟩
        -- Take the last hit of X along p (first hit of X along p.reverse)
        have hhitX : ∃ w ∈ p.reverse.support, w ∈ X :=
          ⟨x₀, by rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]; exact p.start_mem_support, hx₀.2⟩
        rcases walk_first_hit p.reverse X hhitX with ⟨x₁, hx₁, hx₁X, hfirstX⟩
        let q0 := (p.reverse.takeUntil x₁ hx₁).toPath
        let suf := q0.1.reverse
        have hq0_sub : ∀ y ∈ q0.1.support, y ∈ (p.reverse.takeUntil x₁ hx₁).support :=
          fun y hy => SimpleGraph.Walk.support_bypass_subset_support _ hy
        have hsuf_sub : ∀ y ∈ suf.support, y ∈ b := by
          intro y hy
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hy
          have hy' := SimpleGraph.Walk.support_takeUntil_subset_support p.reverse hx₁ (hq0_sub y hy)
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hy'
          exact hp y hy'
        have hsuf_noC : ∀ y ∈ suf.support, y ∉ C := by
          have hpath_noC : ∀ {u₀ v₀ : V} (q : G.Walk u₀ v₀),
              q.IsPath → u₀ ∉ C → (∀ y ∈ q.support, y ∈ X → y = v₀) →
              ∀ y ∈ q.support, y ∉ C := by
            intro u₀ v₀ q
            induction q with
            | nil =>
              intro _ hu₀C _ y hy
              simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hy
              exact hy ▸ hu₀C
            | @cons a₁ b₁ v₀ hadj rest ihq =>
              intro hqP ha₁C hqX y hy
              have ha₁_ne : a₁ ≠ v₀ := by
                intro heq
                have hnodup := hqP.support_nodup
                rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
                exact hnodup.1 (heq ▸ rest.end_mem_support)
              have ha₁X : a₁ ∉ X := fun h => ha₁_ne (hqX a₁ (by simp) h)
              have hb₁C : b₁ ∉ C := fun h => ha₁C (compFinset_adj_mem h hadj.symm ha₁X)
              simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
              rcases hy with rfl | hy'
              · exact ha₁C
              · exact ihq hqP.of_cons hb₁C (fun z hz => hqX z (by
                  rw [SimpleGraph.Walk.support_cons, List.mem_cons]; exact Or.inr hz)) y hy'
          have hz₀C : z₀ ∉ C := fun h => Finset.disjoint_left.mp hs_disjC h hz₀.2
          intro y hy
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hy
          exact hpath_noC q0.1 q0.2 hz₀C (fun z hz => hfirstX z (hq0_sub z hz)) y hy
        -- Lift suf into Gout
        have hlift_out : ∀ {u₁ v₁ : V} (w : G.Walk u₁ v₁) (hw : ∀ y ∈ w.support, y ∉ C),
            ∃ q : Gout.Walk u₁ v₁, q.support = w.support := by
          intro u₁ v₁ w hw
          induction w with
          | nil => exact ⟨.nil, rfl⟩
          | @cons a₁ b₁ c₁ hadj rest ihw =>
            have hadj' : Gout.Adj a₁ b₁ := ⟨hadj, hw a₁ (by simp), hw b₁ (by simp)⟩
            rcases ihw (fun y hy => hw y (by simp [hy])) with ⟨q, hq⟩
            exact ⟨.cons hadj' q, by simp [hq]⟩
        rcases hlift_out suf hsuf_noC with ⟨q, hq⟩
        rcases hS x₁ hx₁X z₀ hz₀.2 q with ⟨y, hy, hyS⟩
        exact ⟨y, Finset.mem_inter.mpr ⟨hsuf_sub y (hq ▸ hy), hyS⟩⟩
      rcases menger_indexed Gout X (D'.bag s) hsep_out with ⟨P, hPc, hPx, hPs, hPdisj⟩
      have hP_disjC : ∀ x ∈ X, Disjoint (P x) C := by
        intro x hx
        rw [Finset.disjoint_left]
        intro v hvP hvC
        rcases walk_of_reachable_induce (hPx x hx) hvP ((hPc x hx).preconnected ⟨x, hPx x hx⟩ ⟨v, hvP⟩) with
          ⟨w, _⟩
        cases w with
        | nil => exact Finset.disjoint_left.mp hCdisj hvC hx
        | cons hadj rest =>
          -- last vertex v ∈ C, so the last edge touches C, impossible in Gout!
          have : ∀ {a₁ b₁ : V} (q : Gout.Walk a₁ b₁), a₁ ∉ C → b₁ ∉ C := by
            intro a₁ b₁ q
            induction q with
            | nil => exact id
            | cons h _ ihq => intro _; exact ihq h.2.2
          exact this (.cons hadj rest) (fun h => Finset.disjoint_left.mp hCdisj h hx) hvC
      -- Define the contracted bags W on the same tree D'.T, D'.adj with root s
      let isBigCLeaf : D'.T → Prop := fun q => q ≠ s ∧ k ≤ (D'.bag q).card ∧ (D'.bag q ∩ C).Nonempty
      let W : D'.T → Finset V := fun q =>
        if q = s then X
        else if isBigCLeaf q then D'.bag q ∩ (C ∪ X)
        else (D'.bag q ∩ C) ∪ X.filter (fun x => (D'.bag q ∩ P x).Nonempty)
      have hW_sub : ∀ q : D'.T, W q ⊆ C ∪ X := by
        intro q v hv
        simp only [W] at hv
        split_ifs at hv
        · exact Finset.mem_union_right C hv
        · exact (Finset.mem_inter.mp hv).2
        · rcases Finset.mem_union.mp hv with h1 | h2
          · exact Finset.mem_union_left X (Finset.mem_inter.mp h1).2
          · exact Finset.mem_union_right C (Finset.mem_filter.mp h2).1
      have hW_s : W s = X := by simp [W]
      have hW_coverV : ∀ v ∈ C ∪ X, ∃ q : D'.T, v ∈ W q := by
        intro v hv
        rcases Finset.mem_union.mp hv with hvC | hvX
        · rcases D'.coverV v (Finset.mem_univ v) with ⟨q, hq⟩
          have hqs : q ≠ s := fun heq => Finset.disjoint_left.mp hs_disjC hvC (heq ▸ hq)
          refine ⟨q, ?_⟩
          simp only [W, hqs, ↓reduceIte]
          split_ifs
          · exact Finset.mem_inter.mpr ⟨hq, Finset.mem_union_left X hvC⟩
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hq, hvC⟩)
        · exact ⟨s, hW_s ▸ hvX⟩
      have hW_coverE : ∀ u ∈ C ∪ X, ∀ v ∈ C ∪ X, G.Adj u v → ∃ q : D'.T, u ∈ W q ∧ v ∈ W q := by
        intro u hu v hv hadj
        rcases D'.coverE u (Finset.mem_univ u) v (Finset.mem_univ v) hadj with ⟨q, hqu, hqv⟩
        refine ⟨q, ?_⟩
        by_cases hqs : q = s
        · subst hqs
          have huX : u ∈ X := by
            rcases Finset.mem_union.mp hu with huC | huX
            · exact absurd huC (fun h => Finset.disjoint_left.mp hs_disjC h hqu)
            · exact huX
          have hvX : v ∈ X := by
            rcases Finset.mem_union.mp hv with hvC | hvX
            · exact absurd hvC (fun h => Finset.disjoint_left.mp hs_disjC h hqv)
            · exact hvX
          simp [hW_s, huX, hvX]
        · simp only [W, hqs, ↓reduceIte]
          split_ifs
          · exact ⟨Finset.mem_inter.mpr ⟨hqu, hu⟩, Finset.mem_inter.mpr ⟨hqv, hv⟩⟩
          · constructor
            · rcases Finset.mem_union.mp hu with huC | huX
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hqu, huC⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
                  ⟨huX, ⟨u, Finset.mem_inter.mpr ⟨hqu, hPx u huX⟩⟩⟩)
            · rcases Finset.mem_union.mp hv with hvC | hvX
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hqv, hvC⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
                  ⟨hvX, ⟨v, Finset.mem_inter.mpr ⟨hqv, hPx v hvX⟩⟩⟩)
      have hW_conn : ∀ v ∈ C ∪ X, (D'.adj.induce {q : D'.T | v ∈ W q}).Connected := by
        intro v hv
        rcases Finset.mem_union.mp hv with hvC | hvX
        · have heq : {q : D'.T | v ∈ W q} = {q : D'.T | v ∈ D'.bag q} := by
            ext q
            simp only [Set.mem_ofPred_eq, W]
            by_cases hqs : q = s
            · subst hqs
              simp only [↓reduceIte]
              constructor
              · intro hvX; exact absurd hvX (Finset.disjoint_left.mp hCdisj hvC)
              · intro hvs; exact absurd hvs (Finset.disjoint_left.mp hs_disjC hvC)
            · simp only [hqs, ↓reduceIte]
              split_ifs
              · exact ⟨fun h => (Finset.mem_inter.mp h).1,
                       fun h => Finset.mem_inter.mpr ⟨h, Finset.mem_union_left X hvC⟩⟩
              · constructor
                · intro h
                  rcases Finset.mem_union.mp h with h1 | h2
                  · exact (Finset.mem_inter.mp h1).1
                  · exact absurd (Finset.mem_filter.mp h2).1 (Finset.disjoint_left.mp hCdisj hvC)
                · intro h
                  exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, hvC⟩)
          rw [heq]
          exact D'.conn v (Finset.mem_univ v)
        · -- v ∈ X: {q | v ∈ W q} is obtained from connected {q | (D'.bag q ∩ P v).Nonempty} by removing leaves
          let U : Set D'.T := {q : D'.T | (D'.bag q ∩ P v).Nonempty}
          have hUconn : (D'.adj.induce U).Connected :=
            conn_union_bags D' (fun _ _ => Finset.mem_univ _) (conn_mono hGout_le (hPc v hvX))
          have hSU : {q : D'.T | v ∈ W q} ⊆ U := by
            intro q hq
            simp only [Set.mem_ofPred_eq, W] at hq
            by_cases hqs : q = s
            · subst hqs
              exact by
                rcases hPs v hvX with ⟨w, hw⟩
                rw [Finset.mem_inter] at hw
                exact ⟨w, Finset.mem_inter.mpr ⟨hw.2, hw.1⟩⟩
            · simp only [hqs, ↓reduceIte] at hq
              split_ifs at hq
              · exact ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hq).1, hPx v hvX⟩⟩
              · rcases Finset.mem_union.mp hq with h1 | h2
                · exact absurd hvX (Finset.disjoint_left.mp hCdisj (Finset.mem_inter.mp h1).2)
                · exact (Finset.mem_filter.mp h2).2
          have hvs : v ∈ W s := by rw [hW_s]; exact hvX
          have hSne : ({q : D'.T | v ∈ W q}).Nonempty := ⟨s, hvs⟩
          refine conn_remove_leaves U {q : D'.T | v ∈ W q} hUconn hSU hSne ?_
          intro q hqU hqS
          by_cases hqs : q = s
          · exact absurd (hqs ▸ hvs) hqS
          by_cases hbig : isBigCLeaf q
          · rcases hD'adm q with hltq | ⟨hdegq, _⟩
            · exact absurd hltq (not_lt.mpr hbig.2.1)
            · exact hdegq
          · exfalso
            apply hqS
            simp only [Set.mem_ofPred_eq, W, hqs, hbig, ↓reduceIte]
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvX, hqU⟩)
      let DC : TreeDecompOn G (C ∪ X) :=
        { T := D'.T
          instFin := D'.instFin
          instDec := D'.instDec
          adj := D'.adj
          isTree := D'.isTree
          bag := W
          bag_sub := hW_sub
          coverV := hW_coverV
          coverE := hW_coverE
          conn := hW_conn }
      refine ⟨DC, s, hW_s, ?_⟩
      intro q
      by_cases hqs : q = s
      · left; change (W q).card < k; rw [hqs, hW_s]; exact hXk
      by_cases hbig : isBigCLeaf q
      · -- q is a big C-leaf: leaf of D' and D'.bag q misses some b ∈ B
        have hq_adm := hD'adm q
        have hq_leaf : deg D'.T D'.adj q ≤ 1 ∧ ¬ Covers B' (D'.bag q) := by
          rcases hq_adm with hltq | hleafq
          · exact absurd hltq (not_lt.mpr hbig.2.1)
          · exact hleafq
        right
        refine ⟨hq_leaf.1, ?_⟩
        intro hcovB
        apply hq_leaf.2
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hbB
        · rw [Finset.inter_comm]; exact hbig.2.2
        · rcases hcovB b hbB with ⟨w, hw⟩
          rw [Finset.mem_inter] at hw
          have hw' : w ∈ D'.bag q := by
            have hWq_eq : W q = D'.bag q ∩ (C ∪ X) := by simp [W, hqs, hbig]
            have hwW : w ∈ W q := hw.2
            rw [hWq_eq] at hwW
            exact (Finset.mem_inter.mp hwW).1
          exact ⟨w, Finset.mem_inter.mpr ⟨hw.1, hw'⟩⟩
      · -- Third branch: either |D'.bag q| < k (so |W q| ≤ |D'.bag q| < k), or D'.bag q ∩ C = ∅ (so W q ⊆ X)
        left
        have hWq : W q = (D'.bag q ∩ C) ∪ X.filter (fun x => (D'.bag q ∩ P x).Nonempty) := by
          simp [W, hqs, hbig]
        by_cases hqC : (D'.bag q ∩ C).Nonempty
        · have hqlt : (D'.bag q).card < k := by
            by_contra hge
            exact hbig ⟨hqs, not_lt.mp hge, hqC⟩
          -- Prove (W q).card ≤ (D'.bag q).card by injecting W q into D'.bag q
          have hinj : (W q).card ≤ (D'.bag q).card := by
            have hpick : ∀ v ∈ W q, ∃ y ∈ D'.bag q,
                (v ∈ C ∧ y = v) ∨ (v ∈ X ∧ y ∈ P v) := by
              intro v hv
              rw [hWq] at hv
              rcases Finset.mem_union.mp hv with h1 | h2
              · rw [Finset.mem_inter] at h1
                exact ⟨v, h1.1, Or.inl ⟨h1.2, rfl⟩⟩
              · rw [Finset.mem_filter] at h2
                rcases h2.2 with ⟨y, hy⟩
                rw [Finset.mem_inter] at hy
                exact ⟨y, hy.1, Or.inr ⟨h2.1, hy.2⟩⟩
            let φ : {v // v ∈ W q} → {y // y ∈ D'.bag q} := fun v =>
              ⟨(hpick v.1 v.2).choose, (hpick v.1 v.2).choose_spec.1⟩
            have hφ_inj : Function.Injective φ := by
              intro v₁ v₂ heq
              have h1 := (hpick v₁.1 v₁.2).choose_spec.2
              have h2 := (hpick v₂.1 v₂.2).choose_spec.2
              have hval : (hpick v₁.1 v₁.2).choose = (hpick v₂.1 v₂.2).choose := congrArg Subtype.val heq
              rcases h1 with ⟨hv₁C, hy₁⟩ | ⟨hv₁X, hy₁⟩
              · rcases h2 with ⟨_, hy₂⟩ | ⟨hv₂X, hy₂⟩
                · exact Subtype.ext (hy₁.symm.trans (hval.trans hy₂))
                · exfalso
                  have : v₁.1 ∈ P v₂.1 := hy₁ ▸ hval ▸ hy₂
                  exact Finset.disjoint_left.mp (hP_disjC v₂.1 hv₂X) this hv₁C
              · rcases h2 with ⟨hv₂C, hy₂⟩ | ⟨hv₂X, hy₂⟩
                · exfalso
                  have : v₂.1 ∈ P v₁.1 := hy₂ ▸ hval.symm ▸ hy₁
                  exact Finset.disjoint_left.mp (hP_disjC v₁.1 hv₁X) this hv₂C
                · by_contra hne
                  have hne' : v₁.1 ≠ v₂.1 := fun h => hne (Subtype.ext h)
                  exact Finset.disjoint_left.mp (hPdisj v₁.1 hv₁X v₂.1 hv₂X hne') hy₁ (hval ▸ hy₂)
            have hcard := Fintype.card_le_of_injective φ hφ_inj
            simpa using hcard
          exact lt_of_le_of_lt hinj hqlt
        · have hsubX : W q ⊆ X := by
            intro v hv
            rw [hWq] at hv
            rcases Finset.mem_union.mp hv with h1 | h2
            · exact absurd ⟨v, h1⟩ hqC
            · exact (Finset.mem_filter.mp h2).1
          exact lt_of_le_of_lt (Finset.card_le_card hsubX) hXk
    · -- Case 1: C does not touch some b₀ ∈ B -> 2-node tree {false, true}
      push Not at htouch
      rcases htouch with ⟨b₀, hb₀B, hnotouch⟩
      let NC : Finset V := X.filter (fun x => ∃ c ∈ C, G.Adj c x)
      let bag2 : Bool → Finset V := fun b => if b then C ∪ NC else X
      let adj2 : SimpleGraph Bool :=
        { Adj := fun a b => a ≠ b
          symm := ⟨fun _ _ h => h.symm⟩
          loopless := ⟨fun _ h => h rfl⟩ }
      have hisTree2 : adj2.IsTree := by
        rw [SimpleGraph.isTree_iff_connected_and_card]
        refine ⟨?_, ?_⟩
        · refine ⟨fun a b => ?_⟩
          by_cases h : a = b
          · subst h; exact SimpleGraph.Reachable.refl _
          · exact SimpleGraph.Adj.reachable h
        · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          have h1 : Fintype.card adj2.edgeSet = 1 := by
            rw [Fintype.card_eq_one_iff]
            refine ⟨⟨s(false, true), by decide⟩, ?_⟩
            rintro ⟨e, he⟩
            induction e using Sym2.ind with
            | _ a b =>
              cases a <;> cases b
              · exact absurd rfl he
              · rfl
              · exact Subtype.ext Sym2.eq_swap
              · exact absurd rfl he
          rw [h1]
          decide
      let D2 : TreeDecompOn G (C ∪ X) :=
        { T := Bool
          instFin := inferInstance
          instDec := inferInstance
          adj := adj2
          isTree := hisTree2
          bag := bag2
          bag_sub := fun b v hv => by
            cases b
            · exact Finset.mem_union_right C hv
            · rcases Finset.mem_union.mp hv with h1 | h2
              · exact Finset.mem_union_left X h1
              · exact Finset.mem_union_right C (Finset.mem_filter.mp h2).1
          coverV := fun v hv => by
            rcases Finset.mem_union.mp hv with h1 | h2
            · exact ⟨true, Finset.mem_union_left NC h1⟩
            · exact ⟨false, h2⟩
          coverE := fun u hu v hv hadj => by
            rcases Finset.mem_union.mp hu with huC | huX
            · rcases Finset.mem_union.mp hv with hvC | hvX
              · exact ⟨true, Finset.mem_union_left NC huC, Finset.mem_union_left NC hvC⟩
              · exact ⟨true, Finset.mem_union_left NC huC,
                  Finset.mem_union_right C (Finset.mem_filter.mpr ⟨hvX, ⟨u, huC, hadj⟩⟩)⟩
            · rcases Finset.mem_union.mp hv with hvC | hvX
              · exact ⟨true, Finset.mem_union_right C (Finset.mem_filter.mpr ⟨huX, ⟨v, hvC, hadj.symm⟩⟩),
                  Finset.mem_union_left NC hvC⟩
              · exact ⟨false, huX, hvX⟩
          conn := fun v hv => by
            rcases Finset.mem_union.mp hv with hvC | hvX
            · have : Nonempty {b : Bool | v ∈ bag2 b} := ⟨⟨true, Finset.mem_union_left NC hvC⟩⟩
              refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
              by_cases hab : a = b
              · subst hab; exact SimpleGraph.Reachable.refl _
              · exact SimpleGraph.Adj.reachable hab
            · have : Nonempty {b : Bool | v ∈ bag2 b} := ⟨⟨false, hvX⟩⟩
              refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
              by_cases hab : a = b
              · subst hab; exact SimpleGraph.Reachable.refl _
              · exact SimpleGraph.Adj.reachable hab }
      refine ⟨D2, false, rfl, ?_⟩
      intro b
      cases b
      · exact Or.inl hXk
      · right
        refine ⟨?_, ?_⟩
        · have hsub : adj2.neighborFinset true ⊆ {false} := by
            intro x hx
            rw [SimpleGraph.mem_neighborFinset] at hx
            cases x
            · simp
            · exact absurd rfl hx
          change deg Bool adj2 true ≤ 1
          rw [deg_eq_card_neighborFinset]
          exact (Finset.card_le_card hsub).trans (le_of_eq (Finset.card_singleton false))
        · intro hcov
          rcases hcov b₀ hb₀B with ⟨v, hv⟩
          rw [Finset.mem_inter] at hv
          rcases Finset.mem_union.mp hv.2 with hvC | hvNC
          · exact hnotouch ⟨v, hv.1, v, hvC, Or.inl rfl⟩
          · rcases (Finset.mem_filter.mp hvNC).2 with ⟨c, hcC, hadj⟩
            exact hnotouch ⟨v, hv.1, c, hcC, Or.inr hadj.symm⟩

end TreeDecomp

/-! ### Section 4: Type 2 Haven Obstructs Bounded-Width Tree-Decompositions -/

section Haven2Obstructs

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Every finite tree with an edge orientation has a sink. -/
lemma exists_sink_of_isTree :
    ∀ n : ℕ, ∀ (T : Type) [Fintype T] [DecidableEq T] (adj : SimpleGraph T),
      Fintype.card T = n → adj.IsTree →
      ∀ (dir : T → T → Prop),
        (∀ u v, adj.Adj u v → dir u v ∨ dir v u) →
        (∀ u v, ¬ (dir u v ∧ dir v u)) →
        ∃ t : T, ∀ s : T, adj.Adj t s → dir s t := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T _ _ adj hcard hTree dir htot hanti
    classical
    by_cases hsub : Subsingleton T
    · rcases hTree.connected.nonempty with ⟨t⟩
      exact ⟨t, fun s hadj => absurd (Subsingleton.elim t s) hadj.ne⟩
    have : Nontrivial T := not_subsingleton_iff_nontrivial.mp hsub
    rcases hTree.exists_vert_degree_one_of_nontrivial with ⟨v, hvdeg⟩
    have hcard1 : (adj.neighborFinset v).card = 1 := hvdeg
    rcases Finset.card_eq_one.mp hcard1 with ⟨w, hw⟩
    have hvw : adj.Adj v w := by
      have hwm : w ∈ adj.neighborFinset v := hw ▸ Finset.mem_singleton_self w
      rw [SimpleGraph.mem_neighborFinset] at hwm
      exact hwm
    have hv_uniq : ∀ u : T, adj.Adj v u → u = w := by
      intro u hu
      have hum : u ∈ adj.neighborFinset v := by rw [SimpleGraph.mem_neighborFinset]; exact hu
      rw [hw, Finset.mem_singleton] at hum
      exact hum
    rcases htot v w hvw with hvw_dir | hwv_dir
    · -- Delete v and apply IH to T \ {v}
      let T' := {x : T // x ≠ v}
      let adj' : SimpleGraph T' := adj.induce {x : T | x ≠ v}
      have hconn' : adj'.Connected :=
        hTree.connected.induce_compl_singleton_of_degree_eq_one hvdeg
      have hTree' : adj'.IsTree := ⟨hconn', hTree.isAcyclic.induce _⟩
      have hcard' : Fintype.card T' < n := by
        have h1 : Fintype.card T' = Fintype.card T - 1 := by
          change Fintype.card {x : T // ¬ x = v} = Fintype.card T - 1
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        have hpos : 0 < Fintype.card T := Fintype.card_pos_iff.mpr hTree.connected.nonempty
        omega
      rcases ih (Fintype.card T') hcard' T' adj' rfl hTree'
          (fun a b => dir a.1 b.1)
          (fun a b hab => htot a.1 b.1 hab)
          (fun a b => hanti a.1 b.1) with ⟨⟨t, htne⟩, ht_sink⟩
      refine ⟨t, fun s hts => ?_⟩
      by_cases hsv : s = v
      · subst hsv
        have htw : t = w := hv_uniq t hts.symm
        exact htw ▸ hvw_dir
      · exact ht_sink ⟨s, hsv⟩ hts
    · exact ⟨v, fun s hvs => (hv_uniq s hvs) ▸ hwv_dir⟩

/-- The `t`-side of removing edge `{s, t}` in a tree `adj`. -/
def treeSide {T : Type} (adj : SimpleGraph T) (s t : T) : Set T :=
  {u : T | ∃ p : adj.Walk t u, s ∉ p.support}

lemma treeSide_disjoint {T : Type} [DecidableEq T] {adj : SimpleGraph T} (hTree : adj.IsTree)
    {s t : T} (hst : adj.Adj s t) :
    Disjoint (treeSide adj s t) (treeSide adj t s) := by
  rw [Set.disjoint_left]
  intro u hu1 hu2
  rcases hu1 with ⟨p1, hp1⟩
  rcases hu2 with ⟨p2, hp2⟩
  let q1 := p1.toPath
  let q2 := p2.toPath
  have hq1s : s ∉ q1.1.support := fun h => hp1 (SimpleGraph.Walk.support_bypass_subset_support p1 h)
  have hq2t : t ∉ q2.1.support := fun h => hp2 (SimpleGraph.Walk.support_bypass_subset_support p2 h)
  -- Two paths from s to u: (s -> t -> q1) and q2
  have hpath1 : (SimpleGraph.Walk.cons hst q1.1).IsPath :=
    SimpleGraph.Walk.IsPath.cons q1.2 hq1s
  have heq : (⟨.cons hst q1.1, hpath1⟩ : adj.Path s u) = q2 :=
    @Subsingleton.elim _ (hTree.isAcyclic.subsingleton_path s u) _ _
  have ht_mem : t ∈ (SimpleGraph.Walk.cons hst q1.1).support := by simp
  have ht_q2 : t ∈ q2.1.support := by
    have hval : (SimpleGraph.Walk.cons hst q1.1) = q2.1 := congrArg Subtype.val heq
    exact hval ▸ ht_mem
  exact hq2t ht_q2

lemma treeSide_union {T : Type} [DecidableEq T] {adj : SimpleGraph T} (hTree : adj.IsTree)
    {s t : T} (hst : adj.Adj s t) (u : T) :
    u ∈ treeSide adj s t ∨ u ∈ treeSide adj t s := by
  rcases hTree.connected.preconnected s u with ⟨w⟩
  let p := w.toPath
  by_cases ht : t ∈ p.1.support
  · left
    refine ⟨p.1.dropUntil t ht, ?_⟩
    exact nodup_dropUntil_not_start p.1 p.2 ht hst.ne'
  · right
    exact ⟨p.1, ht⟩

lemma treeSide_adj_closed {T : Type} {adj : SimpleGraph T}
    {s t u v : T} (hu : u ∈ treeSide adj s t) (huv : adj.Adj u v)
    (hne : v ≠ s) : v ∈ treeSide adj s t := by
  rcases hu with ⟨p, hp⟩
  refine ⟨p.concat huv, ?_⟩
  rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton]
  rintro (hs | rfl)
  · exact hp hs
  · exact hne rfl

lemma treeSide_bag_inter {G : SimpleGraph V} (D : TreeDecompOn G Finset.univ)
    {s t : D.T} (hst : D.adj.Adj s t) {v : V}
    {u₁ u₂ : D.T} (hu₁ : u₁ ∈ treeSide D.adj s t) (hu₂ : u₂ ∈ treeSide D.adj t s)
    (hv₁ : v ∈ D.bag u₁) (hv₂ : v ∈ D.bag u₂) :
    v ∈ D.bag s ∩ D.bag t := by
  let _ := D.instDec
  rcases (D.conn v (Finset.mem_univ v)).preconnected ⟨u₁, hv₁⟩ ⟨u₂, hv₂⟩ with ⟨w⟩
  let p := w.map (SimpleGraph.Embedding.induce {u : D.T | v ∈ D.bag u}).toHom
  have hp_bag : ∀ x ∈ p.support, v ∈ D.bag x := by
    intro x hx
    dsimp only [p] at hx
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hx
    rcases hx with ⟨y, _, rfl⟩
    exact y.2
  -- Walk p starts in side s t and ends in side t s, so must traverse edge {s, t}
  have hcross : ∀ {a b : D.T} (q : D.adj.Walk a b),
      a ∈ treeSide D.adj s t → b ∈ treeSide D.adj t s →
      s ∈ q.support ∧ t ∈ q.support := by
    intro a b q
    induction q with
    | nil =>
      intro h1 h2
      exact False.elim (Set.disjoint_left.mp (treeSide_disjoint D.isTree hst) h1 h2)
    | @cons x y z hxy rest ih =>
      intro hx hz
      by_cases hys : y = s
      · have hxs : D.adj.Adj x s := hys ▸ hxy
        have hxt : x = t := by
          by_contra hne
          rcases hx with ⟨px, hpx⟩
          let qx := px.toPath
          have hqxs : s ∉ qx.1.support := fun h => hpx (SimpleGraph.Walk.support_bypass_subset_support px h)
          have h1 : (SimpleGraph.Walk.cons hst qx.1).IsPath :=
            SimpleGraph.Walk.IsPath.cons qx.2 hqxs
          have h2 : (SimpleGraph.Walk.cons hxs.symm .nil).IsPath :=
            SimpleGraph.Walk.IsPath.cons .nil (by simp [hxs.ne'])
          have heq : (⟨.cons hst qx.1, h1⟩ : D.adj.Path s x) = ⟨.cons hxs.symm .nil, h2⟩ :=
            @Subsingleton.elim _ (D.isTree.isAcyclic.subsingleton_path s x) _ _
          have hlen := congrArg (fun r => r.1.length) heq
          simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen
          have hq0 : qx.1.length = 0 := by omega
          exact hne (SimpleGraph.Walk.eq_of_length_eq_zero hq0).symm
        refine ⟨?_, ?_⟩
        · simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
          exact Or.inr (hys ▸ rest.start_mem_support)
        · simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
          exact Or.inl hxt.symm
      · have hy : y ∈ treeSide D.adj s t := treeSide_adj_closed hx hxy hys
        rcases ih hy hz with ⟨hsr, htr⟩
        exact ⟨by simp [hsr], by simp [htr]⟩
  rcases hcross p hu₁ hu₂ with ⟨hs_mem, ht_mem⟩
  exact Finset.mem_inter.mpr ⟨hp_bag s hs_mem, hp_bag t ht_mem⟩

/-- A type 2 haven of order `k` precludes any tree-decomposition with all bags of size `< k`. -/
theorem not_treeDecomp_of_haven2 {G : SimpleGraph V} {k : ℕ} {β : Finset V → Set V}
    (hβ : IsHaven2 G k β) (D : TreeDecompOn G Finset.univ)
    (hwidth : ∀ t : D.T, (D.bag t).card < k) : False := by
  let _ := D.instFin
  let _ := D.instDec
  let dir : D.T → D.T → Prop := fun s t =>
    D.adj.Adj s t ∧ ∃ v ∈ β (D.bag s ∩ D.bag t), ∃ u ∈ treeSide D.adj s t, v ∈ D.bag u
  have hS_lt : ∀ s t : D.T, (D.bag s ∩ D.bag t).card < k := fun s t =>
    lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_left) (hwidth s)
  have htot : ∀ s t : D.T, D.adj.Adj s t → dir s t ∨ dir t s := by
    intro s t hst
    rcases isComponentOf_eq_compFinset (hβ.1 (D.bag s ∩ D.bag t) (hS_lt s t)) with ⟨c, hc, hceq⟩
    have hc_mem : c ∈ β (D.bag s ∩ D.bag t) := by
      rw [hceq, Finset.mem_coe]; exact self_mem_compFinset hc
    rcases D.coverV c (Finset.mem_univ c) with ⟨u, hu⟩
    rcases treeSide_union D.isTree hst u with h1 | h2
    · exact Or.inl ⟨hst, c, hc_mem, u, h1, hu⟩
    · refine Or.inr ⟨hst.symm, c, ?_, u, h2, hu⟩
      rwa [Finset.inter_comm]
  have hanti : ∀ s t : D.T, ¬ (dir s t ∧ dir t s) := by
    rintro s t ⟨⟨hst, v₁, hv₁β, u₁, hu₁, hv₁u⟩, ⟨_, v₂, hv₂β, u₂, hu₂, hv₂u⟩⟩
    rw [Finset.inter_comm] at hv₂β
    let S := D.bag s ∩ D.bag t
    rcases isComponentOf_eq_compFinset (hβ.1 S (hS_lt s t)) with ⟨c, hc, hceq⟩
    rw [hceq, Finset.mem_coe] at hv₁β hv₂β
    rcases walk_of_reachable_induce hv₁β hv₂β
      ((compFinset_conn hc).preconnected ⟨v₁, hv₁β⟩ ⟨v₂, hv₂β⟩) with ⟨p, hp⟩
    -- Every vertex of p is disjoint from S, so all bags covering p stay on the same side of {s, t}
    have hside_stay : ∀ {a b : V} (q : G.Walk a b),
        (∀ x ∈ q.support, x ∉ S) →
        (∃ u ∈ treeSide D.adj s t, a ∈ D.bag u) →
        ∀ u' : D.T, b ∈ D.bag u' → u' ∈ treeSide D.adj s t := by
      intro a b q
      induction q with
      | nil =>
        intro hno ⟨u, hu, hau⟩ u' hau'
        rcases treeSide_union D.isTree hst u' with h1 | h2
        · exact h1
        · exact absurd (treeSide_bag_inter D hst hu h2 hau hau') (hno _ (by simp))
      | @cons x y z hadj rest ih =>
        intro hno ⟨u, hu, hxu⟩ u' hzu'
        rcases D.coverE x (Finset.mem_univ x) y (Finset.mem_univ y) hadj with ⟨w, hwx, hwy⟩
        have hw_side : w ∈ treeSide D.adj s t := by
          rcases treeSide_union D.isTree hst w with h1 | h2
          · exact h1
          · exact absurd (treeSide_bag_inter D hst hu h2 hxu hwx) (hno x (by simp))
        exact ih (fun r hr => hno r (by simp [hr])) ⟨w, hw_side, hwy⟩ u' hzu'
    have hp_noS : ∀ x ∈ p.support, x ∉ S :=
      fun x hx => Finset.disjoint_left.mp compFinset_disjoint (hp x hx)
    have hu₂_side1 : u₂ ∈ treeSide D.adj s t := hside_stay p hp_noS ⟨u₁, hu₁, hv₁u⟩ u₂ hv₂u
    exact Set.disjoint_left.mp (treeSide_disjoint D.isTree hst) hu₂_side1 hu₂
  rcases exists_sink_of_isTree (Fintype.card D.T) D.T D.adj rfl D.isTree dir htot hanti with
    ⟨t₀, ht₀_sink⟩
  rcases isComponentOf_eq_compFinset (hβ.1 (D.bag t₀) (hwidth t₀)) with ⟨v, hv_not, hveq⟩
  have hvβ : v ∈ β (D.bag t₀) := by rw [hveq, Finset.mem_coe]; exact self_mem_compFinset hv_not
  rcases D.coverV v (Finset.mem_univ v) with ⟨u, hvu⟩
  have hu_ne : u ≠ t₀ := fun h => hv_not (h ▸ hvu)
  rcases D.isTree.connected.preconnected t₀ u with ⟨w⟩
  let p := w.toPath
  cases hp : p.1 with
  | nil => exact hu_ne (by
      have := congrArg SimpleGraph.Walk.length hp
      simp only [SimpleGraph.Walk.length_nil] at this
      exact (SimpleGraph.Walk.eq_of_length_eq_zero this).symm)
  | @cons _ t₁ _ ht₀₁ rest =>
    have hu_side : u ∈ treeSide D.adj t₀ t₁ := by
      refine ⟨rest, ?_⟩
      have hnodup := p.2.support_nodup
      rw [hp, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
      exact hnodup.1
    have hv_sub : v ∈ β (D.bag t₀ ∩ D.bag t₁) :=
      hβ.2 (D.bag t₀ ∩ D.bag t₁) (D.bag t₀) Finset.inter_subset_left (hwidth t₀) hvβ
    have hdir01 : dir t₀ t₁ := ⟨ht₀₁, v, hv_sub, u, hu_side, hvu⟩
    exact hanti t₀ t₁ ⟨hdir01, ht₀_sink t₁ ht₀₁⟩

end Haven2Obstructs

/-! ### Section 5: Bramble of Order >= k -> Type 1 Haven & Main Theorem -/

section BrambleToHaven1

variable {V : Type} [Fintype V] [DecidableEq V]

lemma haven1_of_bramble {G : SimpleGraph V} {k : ℕ} {B : Finset (Finset V)}
    (hB : IsBramble G B) (hord : ∀ X : Finset V, X.card < k → ¬ Covers B X) :
    ∃ β : Finset V → Set V, IsHaven1 G k β := by
  classical
  have hpick : ∀ X : Finset V, X.card < k → ∃ b ∈ B, Disjoint b X := by
    intro X hXk
    have hnc := hord X hXk
    simp only [Covers] at hnc
    push Not at hnc
    rcases hnc with ⟨b, hbB, hemp⟩
    exact ⟨b, hbB, Finset.disjoint_iff_inter_eq_empty.mpr hemp⟩
  let β : Finset V → Set V := fun X =>
    if hX : X.card < k then
      let b := (hpick X hX).choose
      let c := (conn_nonempty (hB.1 b (hpick X hX).choose_spec.1)).choose
      (compFinset G X c : Set V)
    else ∅
  have hb_sub : ∀ (X : Finset V) (hX : X.card < k),
      ((hpick X hX).choose : Set V) ⊆ β X := by
    intro X hX v hv
    simp only [β, hX, ↓reduceDIte, Finset.mem_coe]
    let b := (hpick X hX).choose
    have hbB : b ∈ B := (hpick X hX).choose_spec.1
    have hbDisj : Disjoint b X := (hpick X hX).choose_spec.2
    let c := (conn_nonempty (hB.1 b hbB)).choose
    have hc_mem : c ∈ b := (conn_nonempty (hB.1 b hbB)).choose_spec
    have hcX : c ∉ X := Finset.disjoint_left.mp hbDisj hc_mem
    have hvX : v ∉ X := Finset.disjoint_left.mp hbDisj hv
    have hr := (hB.1 b hbB).preconnected ⟨c, hc_mem⟩ ⟨v, hv⟩
    rcases hr with ⟨w⟩
    let f : G.induce (b : Set V) →g G.induce {x : V | x ∉ X} :=
      { toFun := fun x => ⟨x.1, Finset.disjoint_left.mp hbDisj x.2⟩
        map_rel' := fun h => h }
    exact mem_compFinset_iff.mpr ⟨hcX, hvX, ⟨w.map f⟩⟩
  refine ⟨β, ?_, ?_⟩
  · intro X hX
    simp only [β, hX, ↓reduceDIte]
    let b := (hpick X hX).choose
    have hbB : b ∈ B := (hpick X hX).choose_spec.1
    have hbDisj : Disjoint b X := (hpick X hX).choose_spec.2
    let c := (conn_nonempty (hB.1 b hbB)).choose
    have hc_mem : c ∈ b := (conn_nonempty (hB.1 b hbB)).choose_spec
    exact compFinset_isComponentOf (Finset.disjoint_left.mp hbDisj hc_mem)
  · intro X Y hX hY
    let bX := (hpick X hX).choose
    let bY := (hpick Y hY).choose
    have htouch := hB.2 bX (hpick X hX).choose_spec.1 bY (hpick Y hY).choose_spec.1
    rcases htouch with ⟨a, ha, b, hb, hrel⟩
    exact ⟨a, hb_sub X hX ha, b, hb_sub Y hY hb, hrel⟩

end BrambleToHaven1

end MO501609

theorem OMA.solution : type_of% @OMA.S_mo_501609.main := by
  intro V _ _ G k ⟨β, hβ⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨β, ?_, ?_⟩
    · intro X hX; exact absurd hX (Nat.not_lt_zero _)
    · intro X _ hX; exact absurd hX (Nat.not_lt_zero _)
  · by_cases hbram : ∃ B : Finset (Finset V), MO501609.IsBramble G B ∧
        ∀ X : Finset V, X.card < k → ¬ MO501609.Covers B X
    · rcases hbram with ⟨B, hB, hord⟩
      exact MO501609.haven1_of_bramble hB hord
    · exfalso
      push Not at hbram
      have hnobram : ∀ B : Finset (Finset V), MO501609.IsBramble G B →
          ∃ X : Finset V, MO501609.Covers B X ∧ X.card < k := by
        intro B hB
        rcases hbram B hB with ⟨X, hXk, hcov⟩
        exact ⟨X, hcov, hXk⟩
      have hemp : MO501609.IsBramble G ∅ := ⟨fun _ h => absurd h (Finset.notMem_empty _),
        fun _ h => absurd h (Finset.notMem_empty _)⟩
      rcases MO501609.bellenbaum_diestel G k hk hnobram ∅ hemp with ⟨D, hDadm⟩
      have hwidth : ∀ t : D.T, (D.bag t).card < k := by
        intro t
        rcases hDadm t with hlt | ⟨_, hnc⟩
        · exact hlt
        · exact absurd (fun _ hb => absurd hb (Finset.notMem_empty _)) hnc
      exact MO501609.not_treeDecomp_of_haven2 hβ D hwidth
