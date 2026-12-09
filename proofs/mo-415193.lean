import OMAStatements.S_mo_415193
import Mathlib

namespace OMA.Sol_mo_415193

open SimpleGraph OMA.S_mo_415193

section general

variable {V : Type*}

lemma adj_iff_not_compl (G : SimpleGraph V) {u v : V} : G.Adj u v ↔ u ≠ v ∧ ¬ Gᶜ.Adj u v := by
  rw [compl_adj]
  constructor
  · intro h
    exact ⟨G.ne_of_adj h, fun h' => h'.2 h⟩
  · rintro ⟨hne, h⟩
    by_contra h'
    exact h ⟨hne, h'⟩

lemma path_eq {T : SimpleGraph V} (hA : T.IsAcyclic) {v w : V} (p q : T.Walk v w)
    (hp : p.IsPath) (hq : q.IsPath) : p = q :=
  congrArg Subtype.val (hA.path_unique ⟨p, hp⟩ ⟨q, hq⟩)

lemma no_triangle {T : SimpleGraph V} (hA : T.IsAcyclic) {a b c : V} (hab : T.Adj a b)
    (hbc : T.Adj b c) (hca : T.Adj c a) : False := by
  have hp : (Walk.cons hca.symm Walk.nil : T.Walk a c).IsPath := by
    simp [Walk.cons_isPath_iff, hca.ne.symm]
  have hq : (Walk.cons hab (Walk.cons hbc Walk.nil) : T.Walk a c).IsPath := by
    simp [Walk.cons_isPath_iff, hab.ne, hbc.ne, hca.ne.symm]
  have := congrArg Walk.length (path_eq hA _ _ hp hq)
  simp at this

lemma no_square {T : SimpleGraph V} (hA : T.IsAcyclic) {a b c d : V} (hab : T.Adj a b)
    (hbc : T.Adj b c) (hcd : T.Adj c d) (hda : T.Adj d a) (hac : a ≠ c) (hbd : b ≠ d) :
    False := by
  have hp : (Walk.cons hab (Walk.cons hbc Walk.nil) : T.Walk a c).IsPath := by
    simp [Walk.cons_isPath_iff, hab.ne, hbc.ne, hac]
  have hq : (Walk.cons hda.symm (Walk.cons hcd.symm Walk.nil) : T.Walk a c).IsPath := by
    simp [Walk.cons_isPath_iff, hda.ne.symm, hcd.ne.symm, hac]
  have := congrArg (fun r : T.Walk a c => r.getVert 1) (path_eq hA _ _ hp hq)
  simp at this
  exact hbd this

lemma no_pentagon {T : SimpleGraph V} (hA : T.IsAcyclic) {a b c d e : V} (hab : T.Adj a b)
    (hbc : T.Adj b c) (hcd : T.Adj c d) (hde : T.Adj d e) (hea : T.Adj e a)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) (hbe : b ≠ e) (hce : c ≠ e) : False := by
  have hp : (Walk.cons hab (Walk.cons hbc Walk.nil) : T.Walk a c).IsPath := by
    simp [Walk.cons_isPath_iff, hab.ne, hbc.ne, hac]
  have hq : (Walk.cons hea.symm (Walk.cons hde.symm (Walk.cons hcd.symm Walk.nil)) :
      T.Walk a c).IsPath := by
    simp [Walk.cons_isPath_iff, hea.ne.symm, hde.ne.symm, hcd.ne.symm, hac, had, hce.symm]
  have := congrArg Walk.length (path_eq hA _ _ hp hq)
  simp at this

/-- Shortest walks have no shortcut edges. -/
lemma sc_adj {T : SimpleGraph V} {u v : V} (p : T.Walk u v) (hp : p.length = T.dist u v)
    {i j : ℕ} (hij : i < j) (hj : j ≤ p.length) (hadj : T.Adj (p.getVert i) (p.getVert j)) :
    j = i + 1 := by
  have h1 := T.dist_le ((p.take i).append (Walk.cons hadj (p.drop j)))
  simp only [Walk.length_append, Walk.length_cons, Walk.take_length, Walk.drop_length] at h1
  have : i ⊓ p.length = i := inf_of_le_left (by omega)
  omega

lemma sc_ne {T : SimpleGraph V} {u v : V} (p : T.Walk u v) (hp : p.length = T.dist u v)
    {i j : ℕ} (hij : i < j) (hj : j ≤ p.length) (heq : p.getVert i = p.getVert j) : False := by
  have h1 := T.dist_le ((p.take i).append ((p.drop j).copy heq.symm rfl))
  simp only [Walk.length_append, Walk.length_copy, Walk.take_length, Walk.drop_length] at h1
  have : i ⊓ p.length = i := inf_of_le_left (by omega)
  omega

lemma shortest_isPath {T : SimpleGraph V} {u v : V} (p : T.Walk u v)
    (hp : p.length = T.dist u v) : p.IsPath := by
  rw [← Walk.IsPath.getVert_injOn_iff]
  intro i hi j hj heq
  simp only [Set.mem_setOf_eq] at hi hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact sc_ne p hp h hj heq
  · exact sc_ne p hp h hi heq.symm

/-- In a tree, a vertex has at most one neighbour closer to a given root. -/
lemma parent_unique {T : SimpleGraph V} (hT : T.IsTree) (c : V) {x y1 y2 : V}
    (h1 : T.Adj x y1) (h2 : T.Adj x y2) (d1 : T.dist c y1 + 1 = T.dist c x)
    (d2 : T.dist c y2 + 1 = T.dist c x) : y1 = y2 := by
  obtain ⟨q1, hq1⟩ := hT.connected.exists_walk_length_eq_dist y1 c
  obtain ⟨q2, hq2⟩ := hT.connected.exists_walk_length_eq_dist y2 c
  have e1 : (Walk.cons h1 q1).length = T.dist x c := by
    simp [hq1, T.dist_comm (u := y1), T.dist_comm (u := x), d1]
  have e2 : (Walk.cons h2 q2).length = T.dist x c := by
    simp [hq2, T.dist_comm (u := y2), T.dist_comm (u := x), d2]
  have := path_eq hT.isAcyclic _ _ (shortest_isPath _ e1) (shortest_isPath _ e2)
  have := congrArg (fun r : T.Walk x c => r.getVert 1) this
  simpa using this

/-- `NoSpanningBiclique G` says exactly that the complement is connected. -/
lemma nsb_iff [Nonempty V] (G : SimpleGraph V) : NoSpanningBiclique G ↔ Gᶜ.Connected := by
  constructor
  · intro h
    rw [connected_iff]
    refine ⟨fun u v => ?_, inferInstance⟩
    by_contra huv
    obtain ⟨a, ha, b, hb, hab⟩ := h {w | Gᶜ.Reachable u w} ⟨u, Reachable.refl u⟩ ⟨v, huv⟩
    have hne : a ≠ b := by
      rintro rfl
      exact hb ha
    exact hb (ha.trans (Adj.reachable ((compl_adj G a b).mpr ⟨hne, hab⟩)))
  · intro h S ⟨s, hs⟩ ⟨t, ht⟩
    obtain ⟨p⟩ := h.preconnected s t
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart S hs ht
    exact ⟨d.fst, hd1, d.snd, hd2, ((compl_adj G _ _).mp d.adj).2⟩

lemma three_le_card {s : Set V} [Finite s] {a b c : V} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ Nat.card s := by
  rw [Nat.card_coe_set_eq]
  have : 2 < s.ncard := (Set.two_lt_ncard_iff (Set.toFinite s)).mpr ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
  omega

lemma two_le_card {s : Set V} [Finite s] {a b : V} (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) : 2 ≤ Nat.card s := by
  rw [Nat.card_coe_set_eq]
  have : 1 < s.ncard := (Set.one_lt_ncard_iff (Set.toFinite s)).mpr ⟨a, b, ha, hb, hab⟩
  omega

end general

section part1

lemma part1 (n : ℕ) (G : SimpleGraph (Fin n)) (hn : 0 < n) :
    (Gᶜ.IsTree ↔ NoSpanningBiclique G ∧
        ∀ H : SimpleGraph (Fin n), G ≤ H → NoSpanningBiclique H → G = H) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [isTree_iff_minimal_connected, nsb_iff]
  constructor
  · intro h
    refine ⟨h.prop, fun H hGH hH => ?_⟩
    rw [nsb_iff] at hH
    have hle : Hᶜ ≤ Gᶜ := compl_le_compl hGH
    have := h.le_of_le hH hle
    exact compl_injective (le_antisymm this hle)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun y hy hle => ?_⟩
    have hGy : G ≤ yᶜ := by
      intro u v huv
      rw [compl_adj]
      exact ⟨G.ne_of_adj huv, fun h => ((compl_adj G u v).mp (hle h)).2 huv⟩
    have := h2 yᶜ hGy (by rw [nsb_iff, compl_compl]; exact hy)
    rw [this, compl_compl]

end part1

section part2

variable {V : Type} [Fintype V]

lemma partA (G : SimpleGraph V) (hT : Gᶜ.IsTree) :
    ∃ c : V → Bool, ∀ u v, u ≠ v → c u = c v → G.Adj u v := by
  classical
  obtain ⟨C⟩ := hT.colorable_two
  refine ⟨fun u => decide (C u = 0), fun u v hne hc => ?_⟩
  rw [adj_iff_not_compl]
  refine ⟨hne, fun h => C.valid h ?_⟩
  simp only [decide_eq_decide] at hc
  have h1 := (C u).isLt
  have h2 := (C v).isLt
  apply Fin.ext
  by_cases h : C u = 0
  · rw [h, hc.mp h]
  · have h' : C v ≠ 0 := fun h' => h (hc.mpr h')
    have a1 : (C u).val ≠ 0 := fun e => h (Fin.ext e)
    have a2 : (C v).val ≠ 0 := fun e => h' (Fin.ext e)
    omega

lemma partC (G : SimpleGraph V) (hT : Gᶜ.IsTree) (h2 : 2 ≤ Fintype.card V) :
    (¬ G.Connected ↔ ∃ v, (∀ w, ¬ G.Adj v w) ∧
        ∀ u w, u ≠ v → w ≠ v → u ≠ w → G.Adj u w) := by
  have hA := hT.isAcyclic
  constructor
  · intro hG
    haveI : Nonempty V := hT.connected.nonempty
    rw [connected_iff] at hG
    have : ¬ G.Preconnected := fun h => hG ⟨h, inferInstance⟩
    simp only [Preconnected, not_forall] at this
    obtain ⟨x, y, hxy⟩ := this
    set A : Set V := {z | G.Reachable x z} with hA_def
    have K : ∀ a ∈ A, ∀ b ∉ A, Gᶜ.Adj a b := by
      intro a ha b hb
      rw [compl_adj]
      refine ⟨fun e => hb (e ▸ ha), fun h => hb ?_⟩
      exact Reachable.trans ha h.reachable
    have hxA : x ∈ A := Reachable.refl x
    have hyA : y ∉ A := hxy
    by_cases c1 : ∀ x' ∈ A, x' = x
    · refine ⟨x, fun w hw => ?_, fun u w hu hw huw => ?_⟩
      · have := c1 w hw.reachable
        subst this
        exact G.irrefl hw
      · have hu' : u ∉ A := fun h => hu (c1 u h)
        have hw' : w ∉ A := fun h => hw (c1 w h)
        rw [adj_iff_not_compl]
        exact ⟨huw, fun h => no_triangle hA (K x hxA u hu') h (K x hxA w hw').symm⟩
    · push Not at c1
      obtain ⟨x', hx'A, hx'⟩ := c1
      by_cases c2 : ∀ y' ∉ A, y' = y
      · refine ⟨y, fun w hw => ?_, fun u w hu hw huw => ?_⟩
        · by_cases hwA : w ∈ A
          · exact hyA (Reachable.trans hwA hw.symm.reachable)
          · have := c2 w hwA
            subst this
            exact G.irrefl hw
        · have hu' : u ∈ A := by
            by_contra h
            exact hu (c2 u h)
          have hw' : w ∈ A := by
            by_contra h
            exact hw (c2 w h)
          rw [adj_iff_not_compl]
          exact ⟨huw, fun h => no_triangle hA h (K w hw' y hyA) (K u hu' y hyA).symm⟩
      · push Not at c2
        obtain ⟨y', hy'A, hy'⟩ := c2
        exact (no_square hA (K x hxA y hyA) (K x' hx'A y hyA).symm (K x' hx'A y' hy'A)
          (K x hxA y' hy'A).symm hx'.symm hy'.symm).elim
  · rintro ⟨v, hv, -⟩ hG
    obtain ⟨u, hu⟩ : ∃ u, u ≠ v := by
      by_contra h
      push Not at h
      have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => (h a).trans (h b).symm)
      omega
    obtain ⟨p⟩ := hG.preconnected v u
    cases p with
    | nil => exact hu rfl
    | cons h _ => exact hv _ h

lemma c4_half {T : SimpleGraph V} (hT : T.IsTree) (hd : ∀ x y, T.dist x y ≤ 3)
    {a b c d : V} (hac : T.Adj a c) (hbd : T.Adj b d) (nbc : ¬ T.Adj b c)
    (nab : ¬ T.Adj a b) (dab : a ≠ b) (h : T.dist a d = T.dist a b + 1) : False := by
  have hb0 : T.dist a b ≠ 0 := fun e => dab ((hT.connected a b).dist_eq_zero_iff.mp e)
  have hb1 : T.dist a b ≠ 1 := fun e => nab (dist_eq_one_iff_adj.mp e)
  have h3 := hd a d
  have hab2 : T.dist a b = 2 := by omega
  have hdc := hT.dist_eq_dist_add_one_of_adj d hac.symm
  have hdc2 : T.dist d c = 2 := by
    have := hd d c
    rw [T.dist_comm (u := d) (v := a)] at hdc
    omega
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist c d
  rw [T.dist_comm, hdc2] at hq
  have hcm : T.Adj c (q.getVert 1) := by
    have := q.adj_getVert_succ (i := 0) (by omega)
    simpa using this
  have hmd : T.Adj (q.getVert 1) d := by
    have := q.adj_getVert_succ (i := 1) (by omega)
    rwa [show q.getVert (1 + 1) = d by rw [show 1 + 1 = q.length by omega]; exact q.getVert_length] at this
  have ham := hT.dist_eq_dist_add_one_of_adj a hmd
  have ham' := hd a (q.getVert 1)
  have hpar := parent_unique hT a (x := d) (y1 := b) (y2 := q.getVert 1) hbd.symm hmd.symm
    (by omega) (by omega)
  rw [← hpar] at hcm
  exact nbc hcm.symm

lemma partB (G : SimpleGraph V) (hT : Gᶜ.IsTree) : (Chordal G ↔ Gᶜ.diam ≤ 3) := by
  classical
  have hA := hT.isAcyclic
  have hconn := hT.connected
  haveI : Nonempty V := hconn.nonempty
  have hed : Gᶜ.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  constructor
  · intro hC
    by_contra hd
    push Not at hd
    obtain ⟨u, v, huv⟩ := Gᶜ.exists_dist_eq_diam
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
    have hlen : 4 ≤ p.length := by omega
    have adj01 : Gᶜ.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ (by omega)
    have adj34 : Gᶜ.Adj (p.getVert 3) (p.getVert 4) := p.adj_getVert_succ (by omega)
    have nadj : ∀ i j, i + 2 ≤ j → j ≤ 4 → ¬ Gᶜ.Adj (p.getVert i) (p.getVert j) := by
      intro i j h1 h2 h
      have := sc_adj p hp (i := i) (j := j) (by omega) (by omega) h
      omega
    have dne : ∀ i j, i < j → j ≤ 4 → p.getVert i ≠ p.getVert j :=
      fun i j h1 h2 h => sc_ne p hp h1 (by omega) h
    have g : ∀ i j, i + 2 ≤ j → j ≤ 4 → G.Adj (p.getVert i) (p.getVert j) := fun i j h1 h2 =>
      (adj_iff_not_compl G).mpr ⟨dne i j (by omega) h2, nadj i j h1 h2⟩
    have ng : ∀ i j, Gᶜ.Adj (p.getVert i) (p.getVert j) → ¬ G.Adj (p.getVert i) (p.getVert j) :=
      fun i j h h' => ((adj_iff_not_compl G).mp h').2 h
    have H03 := g 0 3 (by norm_num) (by norm_num)
    have H04 := g 0 4 (by norm_num) (by norm_num)
    have H13 := g 1 3 (by norm_num) (by norm_num)
    have H14 := g 1 4 (by norm_num) (by norm_num)
    have N01 := ng 0 1 adj01
    have N34 := ng 3 4 adj34
    have N10 : ¬ G.Adj (p.getVert 1) (p.getVert 0) := fun h => N01 h.symm
    have N43 : ¬ G.Adj (p.getVert 4) (p.getVert 3) := fun h => N34 h.symm
    have D01 := dne 0 1 (by norm_num) (by norm_num)
    have D03 := dne 0 3 (by norm_num) (by norm_num)
    have D04 := dne 0 4 (by norm_num) (by norm_num)
    have D13 := dne 1 3 (by norm_num) (by norm_num)
    have D14 := dne 1 4 (by norm_num) (by norm_num)
    have D34 := dne 3 4 (by norm_num) (by norm_num)
    simp only [Walk.getVert_zero] at H03 H04 N01 N10 D01 D03 D04
    apply hC 0
    let f : Fin (0 + 4) → V := ![p.getVert 0, p.getVert 3, p.getVert 1, p.getVert 4]
    have finj : Function.Injective f := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all [f, Ne.symm]
    refine ⟨⟨⟨f, finj⟩, ?_⟩⟩
    intro x y
    fin_cases x <;> fin_cases y <;>
      simp [f, H03, H04, H13, H14, H03.symm, H04.symm, H13.symm, H14.symm, N01, N10, N34, N43,
        cycleGraph_adj] <;> decide
  · intro hd k ⟨f⟩
    have hdist : ∀ x y, Gᶜ.dist x y ≤ 3 := fun x y => (dist_le_diam hed).trans hd
    have finj := f.injective
    have hf : ∀ x y, G.Adj (f x) (f y) ↔ (cycleGraph (k + 4)).Adj x y := fun x y => f.map_rel_iff
    have tadj : ∀ x y, x ≠ y → ¬ (cycleGraph (k + 4)).Adj x y → Gᶜ.Adj (f x) (f y) :=
      fun x y hne hc => (compl_adj G _ _).mpr ⟨fun e => hne (finj e), fun h => hc ((hf x y).mp h)⟩
    have tnadj : ∀ x y, (cycleGraph (k + 4)).Adj x y → ¬ Gᶜ.Adj (f x) (f y) :=
      fun x y hc h => ((compl_adj G _ _).mp h).2 ((hf x y).mpr hc)
    have subv : ∀ a b : Fin (k + 4), (a - b).val =
        if b ≤ a then a.val - b.val else (k + 4) + a.val - b.val := by
      intro a b
      split_ifs with h
      · exact Fin.coe_sub_iff_le.mpr h
      · exact Fin.coe_sub_iff_lt.mpr (not_le.mp h)
    have cadj : ∀ x y : Fin (k + 4), (cycleGraph (k + 4)).Adj x y ↔
        (x.val + 1 = y.val ∨ y.val + 1 = x.val ∨ (x.val = 0 ∧ y.val = k + 3) ∨
          (y.val = 0 ∧ x.val = k + 3)) := by
      intro x y
      have hx := x.isLt
      have hy := y.isLt
      rw [cycleGraph_adj', subv, subv]
      split_ifs with h1 h2 h2 <;> simp only [Fin.le_iff_val_le_val] at h1 h2 <;> omega
    let v : ℕ → V := fun i => if h : i < k + 4 then f ⟨i, h⟩ else f ⟨0, by omega⟩
    have T : ∀ i j, i < k + 4 → j < k + 4 → i ≠ j →
        ¬ (i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j = k + 3) ∨ (j = 0 ∧ i = k + 3)) →
        Gᶜ.Adj (v i) (v j) := by
      intro i j hi hj hne hc
      simp only [v, dif_pos hi, dif_pos hj]
      exact tadj _ _ (fun e => hne (congrArg Fin.val e)) (by rw [cadj]; exact hc)
    have N : ∀ i j, i < k + 4 → j < k + 4 →
        (i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j = k + 3) ∨ (j = 0 ∧ i = k + 3)) →
        ¬ Gᶜ.Adj (v i) (v j) := by
      intro i j hi hj hc
      simp only [v, dif_pos hi, dif_pos hj]
      exact tnadj _ _ (by rw [cadj]; exact hc)
    have D : ∀ i j, i < k + 4 → j < k + 4 → i ≠ j → v i ≠ v j := by
      intro i j hi hj hne e
      simp only [v, dif_pos hi, dif_pos hj] at e
      exact hne (congrArg Fin.val (finj e))
    rcases k with _ | _ | k
    · have h02 := T 0 2 (by omega) (by omega) (by omega) (by omega)
      have h13 := T 1 3 (by omega) (by omega) (by omega) (by omega)
      have n01 := N 0 1 (by omega) (by omega) (by omega)
      have n12 := N 1 2 (by omega) (by omega) (by omega)
      have n23 := N 2 3 (by omega) (by omega) (by omega)
      have n30 := N 3 0 (by omega) (by omega) (by omega)
      rcases hT.dist_eq_dist_add_one_of_adj (v 0) h13 with e | e
      · exact c4_half hT hdist (a := v 0) (b := v 3) (c := v 2) (d := v 1) h02 h13.symm
          (fun h => n23 h.symm) (fun h => n30 h.symm) (D 0 3 (by omega) (by omega) (by omega)) e
      · exact c4_half hT hdist (a := v 0) (b := v 1) (c := v 2) (d := v 3) h02 h13 n12 n01
          (D 0 1 (by omega) (by omega) (by omega)) e
    · exact no_pentagon hA (a := v 0) (b := v 3) (c := v 1) (d := v 4) (e := v 2)
        (T 0 3 (by omega) (by omega) (by omega) (by omega))
        (T 3 1 (by omega) (by omega) (by omega) (by omega))
        (T 1 4 (by omega) (by omega) (by omega) (by omega))
        (T 4 2 (by omega) (by omega) (by omega) (by omega))
        (T 2 0 (by omega) (by omega) (by omega) (by omega))
        (D 0 1 (by omega) (by omega) (by omega)) (D 0 4 (by omega) (by omega) (by omega))
        (D 3 4 (by omega) (by omega) (by omega)) (D 3 2 (by omega) (by omega) (by omega))
        (D 1 2 (by omega) (by omega) (by omega))
    · exact no_triangle hA (a := v 0) (b := v 2) (c := v 4)
        (T 0 2 (by omega) (by omega) (by omega) (by omega))
        (T 2 4 (by omega) (by omega) (by omega) (by omega))
        (T 4 0 (by omega) (by omega) (by omega) (by omega))

end part2


section paths

variable {W : Type}

lemma pathShape_empty [IsEmpty W] (H : SimpleGraph W) : PathShape H :=
  ⟨0, ⟨⟨Equiv.equivOfIsEmpty (Fin 0) W, fun {a} {_} => a.elim0⟩⟩⟩

lemma deg_le_two_of_path {m : ℕ} (H : SimpleGraph W) (e : pathGraph m ≃g H) (v : W) :
    Nat.card (H.neighborSet v) ≤ 2 := by
  have key : ∀ w ∈ H.neighborSet v, (e.symm w).val + 1 = (e.symm v).val ∨
      (e.symm v).val + 1 = (e.symm w).val := by
    intro w hw
    have : (pathGraph m).Adj (e.symm v) (e.symm w) := e.symm.map_rel_iff.mpr hw
    rw [pathGraph_adj] at this
    omega
  let g : H.neighborSet v → Bool := fun w => decide ((e.symm w.1).val < (e.symm v).val)
  have hg : Function.Injective g := by
    rintro ⟨w1, h1⟩ ⟨w2, h2⟩ h
    have k1 := key w1 h1
    have k2 := key w2 h2
    simp only [g, decide_eq_decide] at h
    apply Subtype.ext
    apply e.symm.injective
    apply Fin.ext
    show (e.symm w1).val = (e.symm w2).val
    by_cases hc : (e.symm w1).val < (e.symm v).val
    · have := h.mp hc
      omega
    · have := mt h.mpr hc
      omega
  have := Nat.card_le_card_of_injective g hg
  simpa using this

lemma path_of_tree [Finite W] (H : SimpleGraph W) (hA : H.IsAcyclic) (hP : H.Preconnected)
    (hdeg : ∀ v, Nat.card (H.neighborSet v) ≤ 2) : PathShape H := by
  rcases isEmpty_or_nonempty W with hW | hW
  · exact pathShape_empty H
  have hconn : H.Connected := ⟨hP⟩
  have hT : H.IsTree := ⟨hconn, hA⟩
  have hed : H.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  obtain ⟨u, v, huv⟩ := H.exists_dist_eq_diam
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  have hdiam : ∀ x y, H.dist x y ≤ p.length := fun x y => by
    rw [hp, huv]
    exact dist_le_diam hed
  have cover : ∀ w, w ∈ p.support := by
    intro w
    by_contra hw
    obtain ⟨q⟩ := hP w u
    obtain ⟨d, -, hd1, hd2⟩ := q.exists_boundary_dart {x | x ∉ p.support} hw
      (by simp [p.start_mem_support])
    simp only [Set.mem_setOf_eq, not_not] at hd1 hd2
    obtain ⟨i, hi, hil⟩ := Walk.mem_support_iff_exists_getVert.mp hd2
    have hadj : H.Adj (p.getVert i) d.fst := by rw [hi]; exact d.adj.symm
    have hy : ∀ j, d.fst ≠ p.getVert j := fun j e => hd1 (e ▸ p.getVert_mem_support j)
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      rw [Walk.getVert_zero] at hadj
      have e1 := hT.dist_eq_dist_add_one_of_adj v hadj
      have e0 : H.dist v u = p.length := by rw [H.dist_comm, hp]
      have hb := hdiam v d.fst
      have hL : 1 ≤ p.length := by omega
      have hz : H.Adj u (p.getVert 1) := by
        have := p.adj_getVert_succ (i := 0) (by omega)
        simpa using this
      have hzd : H.dist (p.getVert 1) v ≤ p.length - 1 := by
        have := H.dist_le (p.drop 1)
        rwa [Walk.drop_length] at this
      have e2 := hT.dist_eq_dist_add_one_of_adj v hz
      rw [H.dist_comm (u := p.getVert 1)] at hzd
      have := parent_unique hT v (x := u) (y1 := d.fst) (y2 := p.getVert 1) hadj hz
        (by omega) (by omega)
      exact hy 1 this
    rcases eq_or_lt_of_le hil with hL | hlt
    · rw [hL, Walk.getVert_length] at hadj
      have e1 := hT.dist_eq_dist_add_one_of_adj u hadj
      have hb := hdiam u d.fst
      have hz : H.Adj v (p.getVert (p.length - 1)) := by
        have := p.adj_getVert_succ (i := p.length - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega), Walk.getVert_length] at this
        exact this.symm
      have hzd : H.dist u (p.getVert (p.length - 1)) ≤ p.length - 1 := by
        have := H.dist_le (p.take (p.length - 1))
        rw [Walk.take_length] at this
        have h' : (p.length - 1) ⊓ p.length = p.length - 1 := inf_of_le_left (by omega)
        omega
      have e2 := hT.dist_eq_dist_add_one_of_adj u hz
      have := parent_unique hT u (x := v) (y1 := d.fst) (y2 := p.getVert (p.length - 1))
        hadj hz (by omega) (by omega)
      exact hy _ this
    · have a1 : H.Adj (p.getVert i) (p.getVert (i - 1)) := by
        have := p.adj_getVert_succ (i := i - 1) (by omega)
        rw [Nat.sub_add_cancel hpos] at this
        exact this.symm
      have a2 : H.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ hlt
      have hne : p.getVert (i - 1) ≠ p.getVert (i + 1) := fun e => sc_ne p hp (by omega) (by omega) e
      have := three_le_card (s := H.neighborSet (p.getVert i)) a1 a2 hadj hne (hy _).symm
        (hy _).symm
      have := hdeg (p.getVert i)
      omega
  have hinj : ∀ i j, i ≤ p.length → j ≤ p.length → p.getVert i = p.getVert j → i = j := by
    intro i j hi hj h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact sc_ne p hp h' hj h
    · exact sc_ne p hp h' hi h.symm
  let e : Fin (p.length + 1) → W := fun i => p.getVert i
  have he : Function.Bijective e := by
    constructor
    · intro i j h
      exact Fin.ext (hinj _ _ (by omega) (by omega) h)
    · intro w
      obtain ⟨n, hn, hnl⟩ := Walk.mem_support_iff_exists_getVert.mp (cover w)
      exact ⟨⟨n, by omega⟩, hn⟩
  refine ⟨p.length + 1, ⟨⟨Equiv.ofBijective e he, ?_⟩⟩⟩
  intro a b
  simp only [Equiv.ofBijective_apply, pathGraph_adj]
  show H.Adj (p.getVert a) (p.getVert b) ↔ _
  constructor
  · intro h
    rcases lt_trichotomy a.val b.val with hab | hab | hab
    · left
      exact (sc_adj p hp hab (by omega) h).symm
    · exfalso
      rw [hab] at h
      exact H.irrefl h
    · right
      exact (sc_adj p hp hab (by omega) h.symm).symm
  · rintro (h | h)
    · rw [← h]
      exact p.adj_getVert_succ (by omega)
    · rw [← h]
      exact (p.adj_getVert_succ (by omega)).symm

lemma partD [Finite W] (G : SimpleGraph W) (hT : Gᶜ.IsTree) :
    (PathShape Gᶜ ↔ ∀ v, codegree G v ≤ 2) := by
  constructor
  · rintro ⟨m, ⟨e⟩⟩ v
    exact deg_le_two_of_path _ e v
  · intro h
    exact path_of_tree _ hT.isAcyclic hT.connected.preconnected h

lemma spider_T (G : SimpleGraph W) {k : ℕ} (f : (spider k)ᶜ ↪g G) (a b) :
    Gᶜ.Adj (f a) (f b) ↔ (spider k).Adj a b := by
  rw [compl_adj, f.map_rel_iff, compl_adj, f.injective.ne_iff]
  constructor
  · rintro ⟨hne, h⟩
    by_contra h'
    exact h ⟨hne, h'⟩
  · intro h
    exact ⟨(spider k).ne_of_adj h, fun h' => h'.2 h⟩

lemma spider_emb [Finite W] (G : SimpleGraph W) (hT : Gᶜ.IsTree) (k : ℕ) (c : W)
    (L : Fin 3 → ℕ → W)
    (h0 : 0 < k → ∀ i, Gᶜ.Adj c (L i 0))
    (hstep : ∀ i j, j + 1 < k → Gᶜ.Adj (L i j) (L i (j + 1)))
    (hd0 : 0 < k → ∀ i i', i ≠ i' → L i 0 ≠ L i' 0)
    (hnb1 : 1 < k → ∀ i, L i 1 ≠ c)
    (hnb : ∀ i j, j + 2 < k → L i (j + 2) ≠ L i j) :
    Nonempty ((spider k)ᶜ ↪g G) := by
  have hconn := hT.connected
  have hdepth : ∀ j, j < k → ∀ i, Gᶜ.dist c (L i j) = j + 1 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hk i
      rcases j with _ | _ | j
      · exact dist_eq_one_iff_adj.mpr (h0 hk i)
      · have d0 := ih 0 (by omega) (by omega) i
        rcases hT.dist_eq_dist_add_one_of_adj c (hstep i 0 hk) with e | e <;>
          simp only [zero_add] at e ⊢
        · exfalso
          have : Gᶜ.dist c (L i 1) = 0 := by omega
          exact hnb1 hk i ((hconn c _).dist_eq_zero_iff.mp this).symm
        · omega
      · have d1 := ih (j + 1) (by omega) (by omega) i
        have d0 := ih j (by omega) (by omega) i
        rcases hT.dist_eq_dist_add_one_of_adj c (hstep i (j + 1) hk) with e | e <;>
          simp only [show j + 1 + 1 = j + 2 from rfl] at e ⊢
        · exfalso
          exact hnb i j hk (parent_unique hT c (x := L i (j + 1)) (y1 := L i (j + 2))
            (y2 := L i j) (hstep i (j + 1) hk) (hstep i j (by omega)).symm (by omega)
            (by omega))
        · omega
  have hleg : ∀ j, j < k → ∀ i i', L i j = L i' j → i = i' := by
    intro j
    induction j with
    | zero =>
      intro hk i i' h
      by_contra hne
      exact hd0 hk i i' hne h
    | succ j ih =>
      intro hk i i' h
      apply ih (by omega)
      have a1 := (hstep i j hk).symm
      have a2 := (hstep i' j hk).symm
      rw [← h] at a2
      exact parent_unique hT c a1 a2 (by rw [hdepth j (by omega) i, hdepth (j + 1) hk i])
        (by rw [hdepth j (by omega) i', hdepth (j + 1) hk i])
  let F : Option (Fin 3 × Fin k) → W := fun a => match a with
    | none => c
    | some x => L x.1 x.2.val
  let dep : Option (Fin 3 × Fin k) → ℕ := fun a => match a with
    | none => 0
    | some x => x.2.val + 1
  have hdF : ∀ a, Gᶜ.dist c (F a) = dep a := by
    rintro (_ | x)
    · simp [F, dep]
    · exact hdepth x.2.val x.2.isLt x.1
  have Finj : Function.Injective F := by
    intro a b h
    have hd : dep a = dep b := by rw [← hdF a, ← hdF b, h]
    rcases a with _ | x <;> rcases b with _ | y
    · rfl
    · simp [dep] at hd
    · simp [dep] at hd
    · simp only [dep, add_left_inj] at hd
      simp only [F] at h
      rw [hd] at h
      have := hleg y.2.val y.2.isLt x.1 y.1 h
      have h2 : x.2 = y.2 := Fin.ext hd
      rw [Prod.ext_iff.mpr ⟨this, h2⟩]
  have fwd : ∀ a b, (spider k).Adj a b → Gᶜ.Adj (F a) (F b) := by
    rintro (_ | ⟨i, j⟩) (_ | ⟨i', j'⟩) h <;> simp only [spider, spiderAdj] at h
    · simp only [F]
      rw [show j'.val = 0 from h]
      exact h0 (by omega) i'
    · simp only [F]
      rw [show j.val = 0 from h]
      exact (h0 (by omega) i).symm
    · obtain ⟨rfl, h | h⟩ := h
      · simp only [F]
        rw [← h]
        exact hstep i j.val (by omega)
      · simp only [F]
        rw [← h]
        exact (hstep i j'.val (by omega)).symm
  have back : ∀ a b, Gᶜ.Adj (F a) (F b) → dep b = dep a + 1 → (spider k).Adj a b := by
    intro a b h hd
    rcases b with _ | ⟨i, j⟩
    · simp [dep] at hd
    · obtain ⟨j, hj⟩ := j
      rcases j with _ | j
      · rcases a with _ | x
        · show spiderAdj none (some (i, ⟨0, hj⟩))
          simp [spiderAdj]
        · simp [dep] at hd
      · have hpar : Gᶜ.Adj (F (some (i, ⟨j + 1, hj⟩))) (F (some (i, ⟨j, by omega⟩))) :=
          (hstep i j hj).symm
        have hFa : F a = F (some (i, ⟨j, by omega⟩)) :=
          parent_unique hT c (x := F (some (i, ⟨j + 1, hj⟩))) (y1 := F a)
          (y2 := F (some (i, ⟨j, by omega⟩))) h.symm hpar
          (by have e1 := hdF a; have e2 := hdF (some (i, ⟨j + 1, hj⟩)); omega)
          (by
            have e2 := hdF (some (i, ⟨j + 1, hj⟩))
            have e3 := hdF (some (i, ⟨j, by omega⟩))
            simp only [dep] at e2 e3
            omega)
        have ha : a = some (i, ⟨j, by omega⟩) := Finj hFa
        rw [ha]
        show spiderAdj (some (i, ⟨j, by omega⟩)) (some (i, ⟨j + 1, hj⟩))
        simp [spiderAdj]
  have iffT : ∀ a b, Gᶜ.Adj (F a) (F b) ↔ (spider k).Adj a b := by
    intro a b
    refine ⟨fun h => ?_, fwd a b⟩
    rcases hT.dist_eq_dist_add_one_of_adj c h with e | e
    · rw [hdF, hdF] at e
      exact (back b a h.symm e).symm
    · rw [hdF, hdF] at e
      exact back a b h e
  refine ⟨⟨⟨F, Finj⟩, fun {a b} => ?_⟩⟩
  show G.Adj (F a) (F b) ↔ (spider k)ᶜ.Adj a b
  rw [adj_iff_not_compl G, iffT, Finj.ne_iff, compl_adj]

lemma adjT' (G : SimpleGraph W) (a b : {v : W // codegree G v ≠ 1}) :
    (deleteCodegreeOne G)ᶜ.Adj a b ↔ Gᶜ.Adj a.1 b.1 := by
  simp [deleteCodegreeOne, compl_adj, Subtype.ext_iff]

lemma codeg_ne_one_of_two [Finite W] (G : SimpleGraph W) {v a b : W} (ha : Gᶜ.Adj v a)
    (hb : Gᶜ.Adj v b) (hab : a ≠ b) : codegree G v ≠ 1 := by
  have := two_le_card (s := Gᶜ.neighborSet v) ha hb hab
  unfold codegree
  omega

lemma exists_other [Finite W] (G : SimpleGraph W) {v x : W} (hv : codegree G v ≠ 1)
    (hx : Gᶜ.Adj v x) : ∃ y, Gᶜ.Adj v y ∧ y ≠ x := by
  by_contra h
  push Not at h
  have hs : Gᶜ.neighborSet v = {x} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy => h y hy⟩
  apply hv
  unfold codegree
  rw [hs]
  simp

lemma lift_reach [Finite W] (G : SimpleGraph W) : ∀ {x y : W} (P : Gᶜ.Walk x y), P.IsPath →
    ∀ (hx : codegree G x ≠ 1) (hy : codegree G y ≠ 1),
      (deleteCodegreeOne G)ᶜ.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  intro x y P
  induction P with
  | nil => intro _ hx hy; exact Reachable.refl _
  | @cons a z b h q ih =>
    intro hP hx hy
    have hq : q.IsPath := hP.of_cons
    have hz : codegree G z ≠ 1 := by
      cases q with
      | nil => exact hy
      | @cons _ z2 _ h' q' =>
        have ha : a ∉ (Walk.cons h' q').support := ((Walk.cons_isPath_iff _ _).mp hP).2
        have hz2 : z2 ≠ a := by
          intro e
          apply ha
          subst e
          simp
        exact codeg_ne_one_of_two G h.symm h' hz2.symm
    exact (Adj.reachable ((adjT' G ⟨a, hx⟩ ⟨z, hz⟩).mpr h)).trans (ih hq hz hy)

lemma T'_acyclic [Finite W] (G : SimpleGraph W) (hT : Gᶜ.IsTree) :
    (deleteCodegreeOne G)ᶜ.IsAcyclic := by
  let f : (deleteCodegreeOne G)ᶜ →g Gᶜ := ⟨Subtype.val, fun h => (adjT' G _ _).mp h⟩
  exact IsAcyclic.comap f Subtype.val_injective hT.isAcyclic

lemma T'_preconnected [Finite W] (G : SimpleGraph W) (hT : Gᶜ.IsTree) :
    (deleteCodegreeOne G)ᶜ.Preconnected := by
  intro a b
  obtain ⟨P, hP⟩ := hT.connected.exists_walk_length_eq_dist a.1 b.1
  exact lift_reach G P (shortest_isPath P hP) a.2 b.2

lemma partE [Finite W] (G : SimpleGraph W) (hT : Gᶜ.IsTree) :
    (PathShape (deleteCodegreeOne G)ᶜ ↔ ¬ Nonempty ((spider 2)ᶜ ↪g G)) := by
  constructor
  · rintro ⟨m, ⟨e⟩⟩ ⟨f⟩
    have hT1 := spider_T G f
    have cu : ∀ i : Fin 3, Gᶜ.Adj (f none) (f (some (i, 0))) := fun i =>
      (hT1 _ _).mpr (by simp [spider, spiderAdj])
    have uw : ∀ i : Fin 3, Gᶜ.Adj (f (some (i, 0))) (f (some (i, 1))) := fun i =>
      (hT1 _ _).mpr (by simp [spider, spiderAdj])
    have hu : ∀ i : Fin 3, codegree G (f (some (i, 0))) ≠ 1 := fun i =>
      codeg_ne_one_of_two G (cu i).symm (uw i) (fun e => by simpa using f.injective e)
    have hc : codegree G (f none) ≠ 1 :=
      codeg_ne_one_of_two G (cu 0) (cu 1) (fun e => by simpa using f.injective e)
    have hne : ∀ i j : Fin 3, i ≠ j →
        (⟨f (some (i, 0)), hu i⟩ : {v // codegree G v ≠ 1}) ≠ ⟨f (some (j, 0)), hu j⟩ := by
      intro i j hij e
      have := f.injective (Subtype.ext_iff.mp e)
      simp only [Option.some.injEq, Prod.mk.injEq, and_true] at this
      exact hij this
    have h3 := three_le_card (s := (deleteCodegreeOne G)ᶜ.neighborSet ⟨f none, hc⟩)
      (a := ⟨f (some (0, 0)), hu 0⟩) (b := ⟨f (some (1, 0)), hu 1⟩)
      (c := ⟨f (some (2, 0)), hu 2⟩) ((adjT' G _ _).mpr (cu 0)) ((adjT' G _ _).mpr (cu 1))
      ((adjT' G _ _).mpr (cu 2)) (hne 0 1 (by decide)) (hne 0 2 (by decide))
      (hne 1 2 (by decide))
    have := deg_le_two_of_path _ e ⟨f none, hc⟩
    omega
  · intro hns
    apply path_of_tree _ (T'_acyclic G hT) (T'_preconnected G hT)
    intro c
    by_contra hgt
    push Not at hgt
    rw [Nat.card_coe_set_eq] at hgt
    obtain ⟨a1, a2, a3, h1, h2, h3, d12, d13, d23⟩ :=
      (Set.two_lt_ncard_iff (Set.toFinite _)).mp hgt
    have t1 : Gᶜ.Adj c.1 a1.1 := (adjT' G _ _).mp h1
    have t2 : Gᶜ.Adj c.1 a2.1 := (adjT' G _ _).mp h2
    have t3 : Gᶜ.Adj c.1 a3.1 := (adjT' G _ _).mp h3
    obtain ⟨b1, s1, n1⟩ := exists_other G a1.2 t1.symm
    obtain ⟨b2, s2, n2⟩ := exists_other G a2.2 t2.symm
    obtain ⟨b3, s3, n3⟩ := exists_other G a3.2 t3.symm
    let A : Fin 3 → W := ![a1.1, a2.1, a3.1]
    let B : Fin 3 → W := ![b1, b2, b3]
    let L : Fin 3 → ℕ → W := fun i j => if j = 0 then A i else B i
    apply hns
    apply spider_emb G hT 2 c.1 L
    · intro _ i
      fin_cases i <;> simp [L, A, t1, t2, t3]
    · intro i j hj
      obtain rfl : j = 0 := by omega
      fin_cases i <;> simp [L, A, B, s1, s2, s3]
    · intro _ i i' hii'
      have e12 : a1.1 ≠ a2.1 := fun e => d12 (Subtype.ext e)
      have e13 : a1.1 ≠ a3.1 := fun e => d13 (Subtype.ext e)
      have e23 : a2.1 ≠ a3.1 := fun e => d23 (Subtype.ext e)
      fin_cases i <;> fin_cases i' <;> simp_all [L, A, Ne.symm]
    · intro _ i
      fin_cases i <;> simp [L, B, n1, n2, n3]
    · intro i j hj
      omega

lemma partF [Finite W] (G : SimpleGraph W) (hT : Gᶜ.IsTree) :
    (PathShape (deleteCodegreeOne (deleteCodegreeOne G))ᶜ ↔
      ¬ Nonempty ((spider 3)ᶜ ↪g G)) := by
  rcases isEmpty_or_nonempty {v : W // codegree G v ≠ 1} with hS | hS
  · constructor
    · rintro - ⟨f⟩
      have hT1 := spider_T G f
      have c0 : Gᶜ.Adj (f none) (f (some (0, 0))) := (hT1 _ _).mpr (by simp [spider, spiderAdj])
      have c1 : Gᶜ.Adj (f none) (f (some (1, 0))) := (hT1 _ _).mpr (by simp [spider, spiderAdj])
      have hc := codeg_ne_one_of_two G c0 c1 (fun e => by simpa using f.injective e)
      exact hS.false ⟨_, hc⟩
    · intro _
      exact pathShape_empty _
  · have hT' : (deleteCodegreeOne G)ᶜ.IsTree := ⟨⟨T'_preconnected G hT⟩, T'_acyclic G hT⟩
    rw [partE (deleteCodegreeOne G) hT']
    apply not_congr
    constructor
    · rintro ⟨g⟩
      have hg := spider_T _ g
      have A0 : ∀ i : Fin 3, Gᶜ.Adj (g none).1 (g (some (i, 0))).1 := fun i =>
        (adjT' G _ _).mp ((hg _ _).mpr (by simp [spider, spiderAdj]))
      have A1 : ∀ i : Fin 3, Gᶜ.Adj (g (some (i, 0))).1 (g (some (i, 1))).1 := fun i =>
        (adjT' G _ _).mp ((hg _ _).mpr (by simp [spider, spiderAdj]))
      choose d hd1 hd2 using fun i : Fin 3 => exists_other G (g (some (i, 1))).2 (A1 i).symm
      have ginj : ∀ a b, (g a).1 = (g b).1 → a = b := fun a b e => g.injective (Subtype.ext e)
      let L : Fin 3 → ℕ → W := fun i j =>
        if j = 0 then (g (some (i, 0))).1 else if j = 1 then (g (some (i, 1))).1 else d i
      apply spider_emb G hT 3 (g none).1 L
      · intro _ i
        simp [L, A0]
      · intro i j hj
        rcases j with _ | _ | j
        · simp [L, A1]
        · simp [L, hd1]
        · omega
      · intro _ i i' hii' e
        simp only [L, if_pos] at e
        have := ginj _ _ e
        simp only [Option.some.injEq, Prod.mk.injEq, and_true] at this
        exact hii' this
      · intro _ i e
        simp only [L] at e
        simp only [one_ne_zero, if_false, if_true] at e
        have := ginj _ _ e
        simp at this
      · intro i j hj
        obtain rfl : j = 0 := by omega
        simp [L, hd2]
    · rintro ⟨f⟩
      have hT1 := spider_T G f
      have a01 : ∀ i : Fin 3, Gᶜ.Adj (f none) (f (some (i, 0))) := fun i =>
        (hT1 _ _).mpr (by simp [spider, spiderAdj])
      have a12 : ∀ i : Fin 3, Gᶜ.Adj (f (some (i, 0))) (f (some (i, 1))) := fun i =>
        (hT1 _ _).mpr (by simp [spider, spiderAdj])
      have a23 : ∀ i : Fin 3, Gᶜ.Adj (f (some (i, 1))) (f (some (i, 2))) := fun i =>
        (hT1 _ _).mpr (by simp [spider, spiderAdj])
      have finj : ∀ a b, f a = f b → a = b := fun a b e => f.injective e
      have hc : codegree G (f none) ≠ 1 :=
        codeg_ne_one_of_two G (a01 0) (a01 1) (fun e => by simpa using finj _ _ e)
      have h0 : ∀ i : Fin 3, codegree G (f (some (i, 0))) ≠ 1 := fun i =>
        codeg_ne_one_of_two G (a01 i).symm (a12 i) (fun e => by simpa using finj _ _ e)
      have h1 : ∀ i : Fin 3, codegree G (f (some (i, 1))) ≠ 1 := fun i =>
        codeg_ne_one_of_two G (a12 i).symm (a23 i) (fun e => by simpa using finj _ _ e)
      let L : Fin 3 → ℕ → {v : W // codegree G v ≠ 1} := fun i j =>
        if j = 0 then ⟨f (some (i, 0)), h0 i⟩ else ⟨f (some (i, 1)), h1 i⟩
      apply spider_emb (deleteCodegreeOne G) hT' 2 ⟨f none, hc⟩ L
      · intro _ i
        simp only [L, if_pos]
        exact (adjT' G _ _).mpr (a01 i)
      · intro i j hj
        obtain rfl : j = 0 := by omega
        simp only [L, if_pos, one_ne_zero, if_false]
        exact (adjT' G _ _).mpr (a12 i)
      · intro _ i i' hii' e
        simp only [L, if_pos, Subtype.mk.injEq] at e
        have := finj _ _ e
        simp only [Option.some.injEq, Prod.mk.injEq, and_true] at this
        exact hii' this
      · intro _ i e
        simp only [L, one_ne_zero, if_false, Subtype.mk.injEq] at e
        have := finj _ _ e
        simp at this
      · intro i j hj
        omega

end paths

end OMA.Sol_mo_415193

open OMA.Sol_mo_415193 in
theorem OMA.solution : type_of% @OMA.S_mo_415193.main := by
  refine ⟨fun n G hn => part1 n G hn, fun n G hT => ⟨partA G hT, partB G hT,
    fun h2 => partC G hT (by simpa using h2), partD G hT, partE G hT, partF G hT⟩⟩
