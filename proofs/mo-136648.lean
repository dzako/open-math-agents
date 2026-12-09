import OMAStatements.S_mo_136648

namespace OMA.S_mo_136648_Proof

open OMA.S_mo_136648

section Helpers

private lemma level_eq_zero_iff {k : ℕ} {d : Fin k → ℕ} (v : Vertex d) :
    level (d := d) v = 0 ↔ v = root d := by
  rcases v with ⟨⟩ | ⟨_, _⟩
  · simp [level, root]
  · simp [level, root]

private noncomputable def relabelGraph {V : Type*} (G : SimpleGraph V) (e : Equiv.Perm V) :
    SimpleGraph V where
  Adj x y := G.Adj (e.symm x) (e.symm y)
  symm := ⟨fun _ _ h => G.adj_symm h⟩
  loopless := ⟨fun _ h => G.ne_of_adj h rfl⟩

private noncomputable def isoOfRelabel {V : Type*} (G : SimpleGraph V) (e : Equiv.Perm V) :
    G ≃g relabelGraph G e where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    simp [relabelGraph]

private lemma relabelGraph_eq_of_Iso {V : Type*} {G J : SimpleGraph V} (e : G ≃g J) :
    relabelGraph G e.toEquiv = J := by
  ext x y
  change G.Adj (e.symm x) (e.symm y) ↔ J.Adj x y
  rw [← e.map_rel_iff, RelIso.apply_symm_apply, RelIso.apply_symm_apply]

private lemma iso_connected {V : Type*} {G J : SimpleGraph V} (e : G ≃g J)
    (hconn : G.Connected) : J.Connected := by
  have : Nonempty V := hconn.nonempty
  refine ⟨fun u v => ?_⟩
  obtain ⟨w⟩ := hconn (e.symm u) (e.symm v)
  exact ⟨(w.map ⟨e, fun h => e.map_rel_iff.mpr h⟩).copy (by simp) (by simp)⟩

private lemma iso_dist_eq {V : Type*} {G J : SimpleGraph V} (e : G ≃g J)
    (hconn : G.Connected) (u v : V) :
    J.dist (e u) (e v) = G.dist u v := by
  have hconnJ := iso_connected e hconn
  apply le_antisymm
  · obtain ⟨w, hw⟩ := (hconn u v).exists_walk_length_eq_dist
    have hlen : (w.map ⟨e, fun h => e.map_rel_iff.mpr h⟩).length = G.dist u v := by
      simpa using hw
    exact (SimpleGraph.dist_le (w.map ⟨e, fun h => e.map_rel_iff.mpr h⟩)).trans_eq hlen
  · obtain ⟨w, hw⟩ := (hconnJ (e u) (e v)).exists_walk_length_eq_dist
    let w' := (w.map ⟨e.symm, fun h => e.symm.map_rel_iff.mpr h⟩).copy
      (RelIso.symm_apply_apply e u) (RelIso.symm_apply_apply e v)
    have hlen : w'.length = J.dist (e u) (e v) := by
      simpa [w'] using hw
    exact (SimpleGraph.dist_le w').trans_eq hlen

private lemma iso_edist_eq {V : Type*} {G J : SimpleGraph V} (e : G ≃g J) (u v : V) :
    J.edist (e u) (e v) = G.edist u v := by
  apply le_antisymm
  · unfold SimpleGraph.edist
    refine le_iInf fun w => ?_
    have hlen : (w.map ⟨e, fun h => e.map_rel_iff.mpr h⟩).length = w.length := by simp
    rw [← hlen]
    exact iInf_le _ (w.map ⟨e, fun h => e.map_rel_iff.mpr h⟩)
  · unfold SimpleGraph.edist
    refine le_iInf fun w => ?_
    let w' := (w.map ⟨e.symm, fun h => e.symm.map_rel_iff.mpr h⟩).copy
      (RelIso.symm_apply_apply e u) (RelIso.symm_apply_apply e v)
    have hlen : w'.length = w.length := by simp [w']
    rw [← hlen]
    exact iInf_le _ w'

private lemma ediam_ne_top_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) : G.ediam ≠ ⊤ := by
  classical
  have hed : ∀ u v : V, G.edist u v < ⊤ := fun u v => by
    obtain ⟨w⟩ := hconn u v
    unfold SimpleGraph.edist
    exact lt_of_le_of_lt (iInf_le _ w) (WithTop.coe_lt_top w.length)
  have hsup : ∀ s : Finset (V × V),
      (∀ p ∈ s, G.edist p.1 p.2 < ⊤) → s.sup (fun p => G.edist p.1 p.2) < ⊤ := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      rw [Finset.sup_insert]
      exact max_lt (hs p (Finset.mem_insert_self p s))
        (ih fun q hq => hs q (Finset.mem_insert_of_mem hq))
  have hlt : G.ediam < ⊤ := by
    unfold SimpleGraph.ediam SimpleGraph.eccent
    refine lt_of_le_of_lt ?_ (hsup Finset.univ fun p _ => hed p.1 p.2)
    exact iSup_le fun u => iSup_le fun v =>
      Finset.le_sup (f := fun p : V × V => G.edist p.1 p.2) (Finset.mem_univ (u, v))
  exact hlt.ne

private lemma iso_diam_eq {V : Type*} {G J : SimpleGraph V} (e : G ≃g J) :
    G.diam = J.diam := by
  have hediam : G.ediam = J.ediam := by
    apply le_antisymm
    · unfold SimpleGraph.ediam SimpleGraph.eccent
      refine iSup_le fun x => iSup_le fun y => ?_
      rw [← iso_edist_eq e x y]
      exact le_trans (le_iSup (fun v => J.edist (e x) v) (e y))
        (le_iSup (fun u => ⨆ v, J.edist u v) (e x))
    · unfold SimpleGraph.ediam SimpleGraph.eccent
      refine iSup_le fun x => iSup_le fun y => ?_
      have h := iso_edist_eq e (e.symm x) (e.symm y)
      rw [RelIso.apply_symm_apply, RelIso.apply_symm_apply] at h
      rw [h]
      exact le_trans (le_iSup (fun v => G.edist (e.symm x) v) (e.symm y))
        (le_iSup (fun u => ⨆ v, G.edist u v) (e.symm x))
  unfold SimpleGraph.diam
  rw [hediam]

private lemma adj_dist_eq_one {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} (h : G.Adj u v) : G.dist u v = 1 := by
  have hle : G.dist u v ≤ 1 := SimpleGraph.dist_le (SimpleGraph.Walk.cons h .nil)
  have hne : G.dist u v ≠ 0 := fun h0 =>
    G.ne_of_adj h (hconn.dist_eq_zero_iff.mp h0)
  omega

private lemma dist_triangle_conn {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (u v w : V) : G.dist u w ≤ G.dist u v + G.dist v w := by
  obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := (hconn v w).exists_walk_length_eq_dist
  have hle := SimpleGraph.dist_le (p.append q)
  rw [SimpleGraph.Walk.length_append, hp, hq] at hle
  exact hle

private lemma walk_level_le {k : ℕ} {d : Fin k → ℕ} {G : Graph d}
    (h1 : ∀ u v : Vertex d, G.Adj u v → level (d := d) u ≤ level (d := d) v + 1)
    {u v : Vertex d} (w : G.Walk u v) :
    level (d := d) v ≤ level (d := d) u + w.length := by
  induction w with
  | nil => simp
  | @cons a b c hab _ ih =>
    have hba : level (d := d) b ≤ level (d := d) a + 1 := h1 b a (G.adj_symm hab)
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma dist_root_eq_level {k : ℕ} {d : Fin k → ℕ} {G : Graph d}
    (hconn : G.Connected) (hfix : fixedLayers d G) (v : Vertex d) :
    G.dist (root d) v = level (d := d) v := by
  apply le_antisymm
  · suffices h : ∀ m : ℕ, ∀ x : Vertex d, level (d := d) x = m → G.dist (root d) x ≤ m from
      h _ v rfl
    intro m
    induction m with
    | zero =>
      intro x hx
      rw [(level_eq_zero_iff x).mp hx]
      simp
    | succ m ih =>
      intro x hx
      have hne : x ≠ root d := fun h => by
        rw [h] at hx
        simp [level, root] at hx
      obtain ⟨u, hxu, hu⟩ := hfix.2 x hne
      have hum : level (d := d) u = m := by omega
      have hdu : G.dist (root d) u ≤ m := ih u hum
      have huv : G.dist u x = 1 := adj_dist_eq_one hconn (G.adj_symm hxu)
      have htri := dist_triangle_conn hconn (root d) u x
      omega
  · obtain ⟨w, hw⟩ := (hconn (root d) v).exists_walk_length_eq_dist
    have hle := walk_level_le hfix.1 w
    rw [← hw]
    simpa [level, root] using hle

private lemma walk_snoc_exists {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v)
    (hlen : 0 < w.length) :
    ∃ b : V, ∃ w' : G.Walk u b, G.Adj v b ∧ w'.length + 1 = w.length := by
  induction w with
  | nil => simp at hlen
  | @cons a b c hab w0 ih =>
    cases w0 with
    | nil => exact ⟨a, .nil, G.adj_symm hab, by simp⟩
    | @cons x y z hxy w1 =>
      obtain ⟨d, w', hzd, hdlen⟩ := ih (by simp)
      exact ⟨d, .cons hab w', hzd, by simp [hdlen]⟩

private lemma fixedLayers_of_dist_eq_level {k : ℕ} {d : Fin k → ℕ} {G : Graph d}
    (hconn : G.Connected) (hdist : ∀ v : Vertex d, G.dist (root d) v = level (d := d) v) :
    fixedLayers d G := by
  constructor
  · intro u v huv
    have htri := dist_triangle_conn hconn (root d) v u
    have hvu : G.dist v u = 1 := adj_dist_eq_one hconn (G.adj_symm huv)
    rw [hdist u, hdist v, hvu] at htri
    exact htri
  · intro v hv
    have hpos : 0 < G.dist (root d) v := by
      rw [pos_iff_ne_zero]
      intro h0
      exact hv ((hconn.dist_eq_zero_iff.mp h0).symm)
    obtain ⟨w, hw⟩ := (hconn (root d) v).exists_walk_length_eq_dist
    have hlen : 0 < w.length := by omega
    obtain ⟨u, w', hvu, hwlen⟩ := walk_snoc_exists w hlen
    have hdu_le : G.dist (root d) u ≤ w'.length := SimpleGraph.dist_le w'
    have htri : G.dist (root d) v ≤ G.dist (root d) u + 1 := by
      have := dist_triangle_conn hconn (root d) u v
      rwa [adj_dist_eq_one hconn (G.adj_symm hvu)] at this
    have hdu : G.dist (root d) u + 1 = G.dist (root d) v := by omega
    refine ⟨u, hvu, ?_⟩
    rwa [← hdist u, ← hdist v]

private lemma profile_of_fixedLayers {k : ℕ} {d : Fin k → ℕ} {G : Graph d}
    (hconn : G.Connected) (hfix : fixedLayers d G) : profile d G (root d) := by
  intro i
  have heq : {v : Vertex d | G.dist (root d) v = i.val + 1} =
      Set.range (fun j : Fin (d i) => (Sum.inr ⟨i, j⟩ : Vertex d)) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    rw [dist_root_eq_level hconn hfix v]
    rcases v with ⟨⟩ | ⟨i', j'⟩
    · simp [level]
    · simp only [level, Nat.succ.injEq]
      constructor
      · intro hval
        have hi : i' = i := Fin.ext hval
        subst hi
        exact ⟨j', rfl⟩
      · rintro ⟨j, hj⟩
        have h1 : i' = i := by
          have := Sigma.ext_iff.mp (Sum.inr.inj hj)
          exact this.1.symm
        exact congrArg Fin.val h1
  rw [heq]
  have hinj : Function.Injective (fun j : Fin (d i) => (Sum.inr ⟨i, j⟩ : Vertex d)) := by
    intro a b hab
    have hs := Sum.inr.inj hab
    exact eq_of_heq (Sigma.ext_iff.mp hs).2
  rw [Set.ncard_range_of_injective hinj, Nat.card_fin]

private lemma graphConditions_iso_iff {k : ℕ} {d : Fin k → ℕ} {trees : Bool} {cap : Option ℕ}
    {G J : Graph d} (e : G ≃g J) :
    graphConditions trees cap G ↔ graphConditions trees cap J := by
  have hconn_iff : G.Connected ↔ J.Connected :=
    ⟨iso_connected e, iso_connected e.symm⟩
  have hcap_iff : (∀ c, cap = some c → ∀ v, (G.neighborSet v).ncard ≤ c) ↔
      (∀ c, cap = some c → ∀ v, (J.neighborSet v).ncard ≤ c) := by
    have hdeg : ∀ v : Vertex d, (J.neighborSet (e v)).ncard = (G.neighborSet v).ncard := by
      intro v
      refine Set.ncard_congr (fun x _ => e.symm x) ?_ ?_ ?_
      · intro x hx
        simpa [SimpleGraph.mem_neighborSet] using e.symm.map_rel_iff.mpr hx
      · intro x y _ _ hxy
        exact e.symm.injective hxy
      · intro u hu
        refine ⟨e u, ?_, by simp⟩
        simpa [SimpleGraph.mem_neighborSet] using e.map_rel_iff.mpr hu
    constructor
    · intro h c hc v
      rw [← e.apply_symm_apply v, hdeg]
      exact h c hc (e.symm v)
    · intro h c hc v
      rw [← hdeg v]
      exact h c hc (e v)
  constructor
  · rintro ⟨hconn, hdiam, htree, hcap⟩
    refine ⟨(hconn_iff.mp hconn), ?_, ?_, hcap_iff.mp hcap⟩
    · rw [← iso_diam_eq e, hdiam]
    · intro ht
      have hGt := htree ht
      refine ⟨hconn_iff.mp hconn, fun v c hc => ?_⟩
      have hc_map := hc.map (f := ⟨e.symm, fun h => e.symm.map_rel_iff.mpr h⟩) e.symm.injective
      exact hGt.isAcyclic _ hc_map
  · rintro ⟨hconn, hdiam, htree, hcap⟩
    refine ⟨(hconn_iff.mpr hconn), ?_, ?_, hcap_iff.mpr hcap⟩
    · rw [iso_diam_eq e, hdiam]
    · intro ht
      have hJt := htree ht
      refine ⟨hconn_iff.mpr hconn, fun v c hc => ?_⟩
      have hc_map := hc.map (f := ⟨e, fun h => e.map_rel_iff.mpr h⟩) e.injective
      exact hJt.isAcyclic _ hc_map

private lemma profile_iso_iff {k : ℕ} {d : Fin k → ℕ} {G J : Graph d} (e : G ≃g J)
    (hconn : G.Connected) (r : Vertex d) : profile d G r ↔ profile d J (e r) := by
  refine forall_congr' fun i => ?_
  have hncard : {v : Vertex d | J.dist (e r) v = i.val + 1}.ncard =
      {v : Vertex d | G.dist r v = i.val + 1}.ncard := by
    refine Set.ncard_congr (fun v _ => e.symm v) ?_ ?_ ?_
    · intro v hv
      have h := iso_dist_eq e hconn r (e.symm v)
      rw [RelIso.apply_symm_apply] at h
      exact h.symm.trans hv
    · intro x y _ _ hxy
      exact e.symm.injective hxy
    · intro u hu
      refine ⟨e u, ?_, by simp⟩
      simpa [iso_dist_eq e hconn r u] using hu
  rw [hncard]

private lemma relabelGraph_dist {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (e : Equiv.Perm V) (u v : V) :
    (relabelGraph G e).dist (e u) (e v) = G.dist u v :=
  iso_dist_eq (isoOfRelabel G e) hconn u v

private lemma relabelGraph_profile {k : ℕ} {d : Fin k → ℕ} {G : Graph d}
    (hconn : G.Connected) (e : Equiv.Perm (Vertex d)) (r : Vertex d) :
    profile d G r ↔ profile d (relabelGraph G e) (e r) :=
  profile_iso_iff (isoOfRelabel G e) hconn r

private lemma ncard_profile_iso {k : ℕ} {d : Fin k → ℕ} {G J : Graph d} (e : G ≃g J)
    (hconn : G.Connected) :
    {v : Vertex d | profile d G v}.ncard = {v : Vertex d | profile d J v}.ncard := by
  refine Set.ncard_congr (fun v _ => e v) ?_ ?_ ?_
  · intro v hv
    exact (profile_iso_iff e hconn v).mp hv
  · intro u v _ _ huv
    exact e.injective huv
  · intro w hw
    refine ⟨e.symm w, (profile_iso_iff e hconn (e.symm w)).mpr (by simpa using hw), by simp⟩

private lemma isoClass_mem_iff {k : ℕ} (d : Fin k → ℕ) (rooted : Bool) (G J : Graph d) :
    J ∈ isoClass d rooted G ↔ isoClass d rooted J = isoClass d rooted G := by
  constructor
  · rintro ⟨e, he⟩
    ext K
    constructor
    · rintro ⟨e', he'⟩
      refine ⟨e.trans e', fun hr => ?_⟩
      change e' (e (root d)) = root d
      rw [he hr, he' hr]
    · rintro ⟨e', he'⟩
      refine ⟨e.symm.trans e', fun hr => ?_⟩
      have hes : e.symm (root d) = root d :=
        (congrArg e.symm (he hr).symm).trans (RelIso.symm_apply_apply e (root d))
      change e' (e.symm (root d)) = root d
      rw [hes, he' hr]
  · intro h
    rw [← h]
    exact ⟨SimpleGraph.Iso.refl, fun _ => rfl⟩

private lemma automorphisms_iso_eq {k : ℕ} (d : Fin k → ℕ) (rooted : Bool) {G J : Graph d}
    (e : G ≃g J) (he : rooted = true → e (root d) = root d) :
    automorphisms d rooted G = automorphisms d rooted J := by
  unfold automorphisms
  let σ : Equiv.Perm (Vertex d) := e.toEquiv
  have hσ : ∀ x, e x = σ x := fun _ => rfl
  refine Set.ncard_congr (fun p _ => σ * p * σ.symm) ?_ ?_ ?_
  · intro p ⟨hpr, hpadj⟩
    refine ⟨fun hr => ?_, fun u v => ?_⟩
    · simp only [Equiv.Perm.mul_apply]
      have her : σ (root d) = root d := he hr
      have hes : σ.symm (root d) = root d := (Equiv.symm_apply_eq σ).mpr her.symm
      rw [hes, hpr hr, her]
    · simp only [Equiv.Perm.mul_apply]
      have h1 : J.Adj (σ (p (σ.symm u))) (σ (p (σ.symm v))) ↔
          G.Adj (p (σ.symm u)) (p (σ.symm v)) := e.map_rel_iff
      have h2 : J.Adj u v ↔ G.Adj (σ.symm u) (σ.symm v) := by
        simpa [hσ] using (e.map_rel_iff (a := σ.symm u) (b := σ.symm v))
      rw [h1, hpadj, ← h2]
  · intro p q _ _ hpq
    ext x
    have := congrArg (fun f : Equiv.Perm (Vertex d) => σ.symm (f (σ x))) hpq
    simpa using this
  · intro q ⟨hqr, hqadj⟩
    refine ⟨σ.symm * q * σ, ⟨fun hr => ?_, fun u v => ?_⟩, ?_⟩
    · simp only [Equiv.Perm.mul_apply]
      have her : σ (root d) = root d := he hr
      have hes : σ.symm (root d) = root d := (Equiv.symm_apply_eq σ).mpr her.symm
      rw [her, hqr hr, hes]
    · simp only [Equiv.Perm.mul_apply]
      have h1 : G.Adj (σ.symm (q (σ u))) (σ.symm (q (σ v))) ↔ J.Adj (q (σ u)) (q (σ v)) :=
        e.symm.map_rel_iff
      have h2 : J.Adj (σ u) (σ v) ↔ G.Adj u v := e.map_rel_iff
      rw [h1, hqadj, h2]
    · ext x
      simp

end Helpers

section Bijections

private def levelPermAt {k : ℕ} {d : Fin k → ℕ}
    (σ : {σ : Equiv.Perm (Vertex d) // ∀ x, level (d := d) (σ x) = level (d := d) x})
    (i : Fin k) (j : Fin (d i)) : Fin (d i) :=
  match h : σ.1 (Sum.inr ⟨i, j⟩) with
  | .inl _ => False.elim (by
      have := σ.2 (Sum.inr ⟨i, j⟩)
      rw [h] at this
      simp [level] at this)
  | .inr ⟨i', j'⟩ =>
    have hi : i' = i := Fin.ext (by
      have := σ.2 (Sum.inr ⟨i, j⟩)
      rw [h] at this
      simpa [level] using this)
    cast (congrArg Fin (congrArg d hi)) j'

private lemma sum_inr_levelPermAt {k : ℕ} {d : Fin k → ℕ}
    (σ : {σ : Equiv.Perm (Vertex d) // ∀ x, level (d := d) (σ x) = level (d := d) x})
    (i : Fin k) (j : Fin (d i)) :
    Sum.inr ⟨i, levelPermAt σ i j⟩ = σ.1 (Sum.inr ⟨i, j⟩) := by
  unfold levelPermAt
  split
  · contradiction
  · rename_i i' j' h
    have hi : i' = i := Fin.ext (by
      have := σ.2 (Sum.inr ⟨i, j⟩)
      rw [h] at this
      simpa [level] using this)
    subst hi
    exact h.symm

private lemma levelPermAt_symm_eq {k : ℕ} {d : Fin k → ℕ}
    (σ : {σ : Equiv.Perm (Vertex d) // ∀ x, level (d := d) (σ x) = level (d := d) x}) :
    let σ' : {σ : Equiv.Perm (Vertex d) // ∀ x, level (d := d) (σ x) = level (d := d) x} :=
      ⟨σ.1.symm, fun x => by
        have := σ.2 (σ.1.symm x)
        simpa using this.symm⟩
    ∀ i j, levelPermAt σ' i (levelPermAt σ i j) = j := by
  intro σ' i j
  have h := sum_inr_levelPermAt σ' i (levelPermAt σ i j)
  rw [sum_inr_levelPermAt σ i j] at h
  have hsym : σ'.1 (σ.1 (Sum.inr ⟨i, j⟩)) = Sum.inr ⟨i, j⟩ := Equiv.symm_apply_apply _ _
  rw [hsym] at h
  have hs := Sum.inr.inj h
  exact eq_of_heq (Sigma.ext_iff.mp hs).2

private def invLevelPerm {k : ℕ} {d : Fin k → ℕ}
    (σ : {σ : Equiv.Perm (Vertex d) // ∀ x, level (d := d) (σ x) = level (d := d) x}) :
    {σ : Equiv.Perm (Vertex d) // ∀ x, level (d := d) (σ x) = level (d := d) x} :=
  ⟨σ.1.symm, fun x => by have := σ.2 (σ.1.symm x); simpa using this.symm⟩

private def mkLevelPerm {k : ℕ} {d : Fin k → ℕ}
    (τ : ∀ i : Fin k, Equiv.Perm (Fin (d i))) :
    {σ : Equiv.Perm (Vertex d) // ∀ x, level (d := d) (σ x) = level (d := d) x} :=
  ⟨{ toFun := fun x =>
       match x with
       | .inl u => .inl u
       | .inr ⟨i, j⟩ => .inr ⟨i, τ i j⟩
     invFun := fun x =>
       match x with
       | .inl u => .inl u
       | .inr ⟨i, j⟩ => .inr ⟨i, (τ i).symm j⟩
     left_inv := fun x => by rcases x with u | ⟨i, j⟩ <;> simp
     right_inv := fun x => by rcases x with u | ⟨i, j⟩ <;> simp },
   fun x => by rcases x with u | ⟨i, j⟩ <;> simp [level]⟩

private noncomputable def levelPermEquiv {k : ℕ} (d : Fin k → ℕ) :
    {σ : Equiv.Perm (Vertex d) // ∀ x, level (d := d) (σ x) = level (d := d) x} ≃
      (∀ i : Fin k, Equiv.Perm (Fin (d i))) where
  toFun σ i :=
    { toFun := levelPermAt σ i
      invFun := levelPermAt (invLevelPerm σ) i
      left_inv := fun j => levelPermAt_symm_eq σ i j
      right_inv := fun j => by
        have h := levelPermAt_symm_eq (invLevelPerm σ) i j
        have h1 : ∀ a b, levelPermAt (invLevelPerm (invLevelPerm σ)) a b = levelPermAt σ a b := by
          intro a b
          have hs := (sum_inr_levelPermAt (invLevelPerm (invLevelPerm σ)) a b).trans
            (by simp [invLevelPerm]; exact (sum_inr_levelPermAt σ a b).symm)
          exact eq_of_heq (Sigma.ext_iff.mp (Sum.inr.inj hs)).2
        dsimp [invLevelPerm] at h ⊢
        simpa [h1] using h }
  invFun τ := mkLevelPerm τ
  left_inv σ := by
    ext x
    rcases x with ⟨⟩ | ⟨i, j⟩
    · have h0 : level (d := d) (σ.1 (root d)) = 0 := by simpa [root, level] using σ.2 (root d)
      exact ((level_eq_zero_iff (σ.1 (root d))).mp h0).symm
    · exact sum_inr_levelPermAt σ i j
  right_inv τ := by
    refine funext fun i => Equiv.Perm.ext fun j => ?_
    change levelPermAt (mkLevelPerm τ) i j = τ i j
    have h := sum_inr_levelPermAt (mkLevelPerm τ) i j
    dsimp [mkLevelPerm] at h
    exact eq_of_heq (Sigma.ext_iff.mp (Sum.inr.inj h)).2

private lemma card_levelPerm {k : ℕ} (d : Fin k → ℕ) :
    Nat.card {σ : Equiv.Perm (Vertex d) // ∀ x, level (d := d) (σ x) = level (d := d) x} =
      ∏ i : Fin k, (d i).factorial := by
  classical
  rw [Nat.card_congr (levelPermEquiv d), Nat.card_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

private lemma exists_dist_perm_of_profile {k : ℕ} {d : Fin k → ℕ} {G : Graph d}
    (hconn : G.Connected) (hdiam : G.diam = k) {r : Vertex d} (hprof : profile d G r) :
    ∃ π : Equiv.Perm (Vertex d), ∀ v : Vertex d, G.dist r v = level (d := d) (π v) := by
  classical
  have hmem_layer : ∀ i : Fin k,
      ∃ e : {v : Vertex d | G.dist r v = i.val + 1} ≃ Fin (d i), True := by
    intro i
    have hcard : Fintype.card {v : Vertex d | G.dist r v = i.val + 1} = Fintype.card (Fin (d i)) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
        hprof i, Nat.card_fin]
    exact ⟨Fintype.equivOfCardEq hcard, trivial⟩
  choose layerEquiv _ using hmem_layer
  have hdist_le : ∀ v : Vertex d, G.dist r v ≤ k := fun v =>
    (SimpleGraph.dist_le_diam (ediam_ne_top_of_connected hconn)).trans_eq hdiam
  have hdv_lt : ∀ v : Vertex d, v ≠ r → G.dist r v - 1 < k := fun v hvr => by
    have hpos : 0 < G.dist r v := pos_iff_ne_zero.mpr fun h0 =>
      hvr (hconn.dist_eq_zero_iff.mp h0).symm
    have := hdist_le v
    omega
  have hv_case : ∀ v : Vertex d, v = r ∨ ∃ i : Fin k, G.dist r v = i.val + 1 := by
    intro v
    by_cases hvr : v = r
    · exact Or.inl hvr
    · right
      have hpos : 0 < G.dist r v := pos_iff_ne_zero.mpr fun h0 =>
        hvr (hconn.dist_eq_zero_iff.mp h0).symm
      exact ⟨⟨G.dist r v - 1, hdv_lt v hvr⟩, by dsimp; omega⟩
  let toF : Vertex d → Vertex d := fun v =>
    if hvr : v = r then Sum.inl ()
    else
      let i : Fin k := ⟨G.dist r v - 1, hdv_lt v hvr⟩
      have hdv : G.dist r v = i.val + 1 := by
        have hpos : 0 < G.dist r v := pos_iff_ne_zero.mpr fun h0 =>
          hvr (hconn.dist_eq_zero_iff.mp h0).symm
        dsimp [i]; omega
      Sum.inr ⟨i, layerEquiv i ⟨v, hdv⟩⟩
  let invF : Vertex d → Vertex d := fun x =>
    match x with
    | .inl _ => r
    | .inr ⟨i, j⟩ => ((layerEquiv i).symm j).1
  refine ⟨⟨toF, invF, ?_, ?_⟩, ?_⟩
  · intro v
    rcases hv_case v with rfl | ⟨i, hi⟩
    · simp [toF, invF]
    · have hvr : v ≠ r := fun h => by subst h; simp at hi
      dsimp only [toF, invF]
      rw [dif_neg hvr]
      dsimp only
      rw [Equiv.symm_apply_apply]
  · intro x
    rcases x with ⟨⟩ | ⟨i, j⟩
    · simp [toF, invF]
    · dsimp only [invF]
      let u := ((layerEquiv i).symm j).1
      have hu_dist : G.dist r u = i.val + 1 := ((layerEquiv i).symm j).2
      have hur : u ≠ r := fun h => by rw [h] at hu_dist; simp at hu_dist
      dsimp only [toF]
      rw [dif_neg hur]
      have hid : (⟨G.dist r u - 1, hdv_lt u hur⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
      have h_any : ∀ (i' : Fin k) (_ : i' = i) (hpf : G.dist r u = i'.val + 1),
          (⟨i', layerEquiv i' ⟨u, hpf⟩⟩ : Σ x : Fin k, Fin (d x)) =
            ⟨i, layerEquiv i ⟨u, hu_dist⟩⟩ := by
        rintro _ rfl _
        rfl
      rw [h_any _ hid _]
      have hu_sub : (⟨u, hu_dist⟩ : {v : Vertex d | G.dist r v = i.val + 1}) =
          (layerEquiv i).symm j := Subtype.ext rfl
      rw [hu_sub, Equiv.apply_symm_apply]
  · intro v
    rcases hv_case v with rfl | ⟨i, hi⟩
    · simp [toF, level]
    · have hvr : v ≠ r := fun h => by subst h; simp at hi
      dsimp only [Equiv.coe_fn_mk, toF]
      rw [dif_neg hvr]
      simp only [level]
      omega

private lemma doubleCount_class {k : ℕ} (d : Fin k → ℕ) (rooted trees : Bool) (cap : Option ℕ)
    (G₀ : Graph d) (hG₀ : graphConditions trees cap G₀ ∧ fixedLayers d G₀) :
    ({G : Graph d | graphConditions trees cap G ∧ fixedLayers d G ∧
        isoClass d rooted G = isoClass d rooted G₀}.ncard : ℚ) *
      ((automorphisms d rooted G₀ : ℚ) /
        (if rooted = true then 1 else ({v : Vertex d | profile d G₀ v}.ncard : ℚ))) =
      ∏ i : Fin k, ((d i).factorial : ℚ) := by
  classical
  let Fiber := {G : Graph d | graphConditions trees cap G ∧ fixedLayers d G ∧
      isoClass d rooted G = isoClass d rooted G₀}
  let Roots := {r : Vertex d | (rooted = true → r = root d) ∧ profile d G₀ r}
  let LevelPerm := {σ : Equiv.Perm (Vertex d) // ∀ x, level (d := d) (σ x) = level (d := d) x}
  let Aut := {p : Equiv.Perm (Vertex d) |
      (rooted = true → p (root d) = root d) ∧ ∀ u v, G₀.Adj (p u) (p v) ↔ G₀.Adj u v}
  let GoodPerms := {π : Equiv.Perm (Vertex d) |
      (rooted = true → π (root d) = root d) ∧ fixedLayers d (relabelGraph G₀ π)}
  have hG₀_conn : G₀.Connected := hG₀.1.1
  have hG₀_diam : G₀.diam = k := hG₀.1.2.1
  have hG₀_prof : profile d G₀ (root d) := profile_of_fixedLayers hG₀_conn hG₀.2
  have hroots_eq : (Roots.ncard : ℚ) =
      if rooted = true then 1 else ({v : Vertex d | profile d G₀ v}.ncard : ℚ) := by
    by_cases hr : rooted = true
    · rw [if_pos hr]
      have hset : Roots = {root d} := by
        ext r
        simp only [Roots, Set.mem_ofPred_eq, hr, forall_true_left, Set.mem_singleton_iff]
        exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hG₀_prof⟩⟩
      rw [hset, Set.ncard_singleton, Nat.cast_one]
    · rw [if_neg hr]
      have hset : Roots = {v : Vertex d | profile d G₀ v} := by
        ext r
        simp [Roots, hr]
      rw [hset]
  have hex_base : ∀ r : Roots,
      ∃ π : Equiv.Perm (Vertex d), ∀ v : Vertex d, G₀.dist r.1 v = level (d := d) (π v) :=
    fun r => exists_dist_perm_of_profile hG₀_conn hG₀_diam r.2.2
  choose basePerm hbasePerm using hex_base
  have hbase_root : ∀ r : Roots, basePerm r r.1 = root d := fun r =>
    (level_eq_zero_iff _).mp (by simpa using (hbasePerm r r.1).symm)
  have e1 : GoodPerms ≃ Roots × LevelPerm :=
    { toFun := fun π =>
        let r_val := π.1.symm (root d)
        have hr_mem : r_val ∈ Roots := by
          have he := isoOfRelabel G₀ π.1
          have hprof_rel : profile d (relabelGraph G₀ π.1) (root d) :=
            profile_of_fixedLayers ((graphConditions_iso_iff he).mp hG₀.1).1 π.2.2
          have hprof_r : profile d G₀ r_val := by
            rw [relabelGraph_profile hG₀_conn π.1 r_val]
            simpa [r_val] using hprof_rel
          refine ⟨fun hr => ?_, hprof_r⟩
          dsimp [r_val]
          exact (Equiv.symm_apply_eq π.1).mpr (π.2.1 hr).symm
        let r : Roots := ⟨r_val, hr_mem⟩
        let σ := π.1 * (basePerm r).symm
        have hσ_lvl : ∀ x, level (d := d) (σ x) = level (d := d) x := fun x => by
          have he := isoOfRelabel G₀ π.1
          have hdist := dist_root_eq_level ((graphConditions_iso_iff he).mp hG₀.1).1 π.2.2 (σ x)
          have hdist_iso := relabelGraph_dist hG₀_conn π.1 r_val ((basePerm r).symm x)
          have hr_map : π.1 r_val = root d := Equiv.apply_symm_apply _ _
          have h1 : (relabelGraph G₀ π.1).dist (root d) (σ x) =
              G₀.dist r_val ((basePerm r).symm x) := by
            rw [← hr_map]
            exact hdist_iso
          rw [← hdist, h1, hbasePerm r ((basePerm r).symm x), Equiv.apply_symm_apply]
        (r, ⟨σ, hσ_lvl⟩)
      invFun := fun ⟨r, σ⟩ =>
        let π := σ.1 * basePerm r
        have hσ_root : σ.1 (root d) = root d :=
          (level_eq_zero_iff _).mp (by simpa [level, root] using σ.2 (root d))
        have hπ_root : rooted = true → π (root d) = root d := fun hr => by
          have hr_eq : r.1 = root d := r.2.1 hr
          calc
            π (root d) = σ.1 (basePerm r (root d)) := rfl
            _ = σ.1 (basePerm r r.1) := by rw [hr_eq]
            _ = σ.1 (root d) := by rw [hbase_root r]
            _ = root d := hσ_root
        have hπ_fix : fixedLayers d (relabelGraph G₀ π) := by
          have he := isoOfRelabel G₀ π
          refine fixedLayers_of_dist_eq_level ((graphConditions_iso_iff he).mp hG₀.1).1 fun x => ?_
          have hdist_iso := relabelGraph_dist hG₀_conn π r.1 (π.symm x)
          have hπr : π r.1 = root d := by
            change σ.1 (basePerm r r.1) = root d
            rw [hbase_root r, hσ_root]
          have h1 : (relabelGraph G₀ π).dist (root d) x = G₀.dist r.1 (π.symm x) := by
            calc
              (relabelGraph G₀ π).dist (root d) x = (relabelGraph G₀ π).dist (π r.1) (π (π.symm x)) := by
                rw [hπr, Equiv.apply_symm_apply]
              _ = G₀.dist r.1 (π.symm x) := hdist_iso
          rw [h1, hbasePerm r (π.symm x)]
          have h2 : level (d := d) (basePerm r (π.symm x)) =
              level (d := d) (σ.1 (basePerm r (π.symm x))) := (σ.2 _).symm
          have h3 : σ.1 (basePerm r (π.symm x)) = x := by
            change π (π.symm x) = x
            exact Equiv.apply_symm_apply _ _
          rw [h2, h3]
        ⟨π, ⟨hπ_root, hπ_fix⟩⟩
      left_inv := fun π => by
        ext x
        change π.1 ((basePerm _).symm (basePerm _ x)) = π.1 x
        simp
      right_inv := fun ⟨r, σ⟩ => by
        dsimp only
        have hσ_root : σ.1 (root d) = root d :=
          (level_eq_zero_iff _).mp (by simpa [level, root] using σ.2 (root d))
        have hsym : (σ.1 * basePerm r).symm (root d) = r.1 := by
          change (basePerm r).symm (σ.1.symm (root d)) = r.1
          have hσs : σ.1.symm (root d) = root d := (Equiv.symm_apply_eq σ.1).mpr hσ_root.symm
          rw [hσs]
          exact (Equiv.symm_apply_eq (basePerm r)).mpr (hbase_root r).symm
        refine Prod.ext (Subtype.ext hsym) (Subtype.ext ?_)
        have hr_any : ∀ hmem, (⟨(σ.1 * basePerm r).symm (root d), hmem⟩ : Roots) = r :=
          fun _ => Subtype.ext hsym
        ext x
        change (σ.1 * basePerm r) ((basePerm _).symm x) = σ.1 x
        rw [hr_any _]
        simp }
  have hex_iso : ∀ G : Fiber, ∃ e : G₀ ≃g G.1, rooted = true → e (root d) = root d := by
    intro G
    have hmem : G.1 ∈ isoClass d rooted G₀ := by
      rw [isoClass_mem_iff]
      exact G.2.2.2
    exact hmem
  choose baseIso hbaseIso using hex_iso
  have e2 : GoodPerms ≃ Fiber × Aut :=
    { toFun := fun π =>
        let G_val := relabelGraph G₀ π.1
        have hG_mem : G_val ∈ Fiber := by
          let he := isoOfRelabel G₀ π.1
          refine ⟨(graphConditions_iso_iff he).mp hG₀.1, π.2.2, ?_⟩
          refine (isoClass_mem_iff d rooted G₀ G_val).mp ⟨he, fun hr => ?_⟩
          change π.1 (root d) = root d
          exact π.2.1 hr
        let G : Fiber := ⟨G_val, hG_mem⟩
        let a := (baseIso G).toEquiv.symm * π.1
        have ha_mem : a ∈ Aut := by
          refine ⟨fun hr => ?_, fun u v => ?_⟩
          · change (baseIso G).symm (π.1 (root d)) = root d
            rw [π.2.1 hr]
            exact (congrArg (baseIso G).symm (hbaseIso G hr).symm).trans
              (RelIso.symm_apply_apply (baseIso G) (root d))
          · simp only [a, Equiv.Perm.mul_apply]
            have h1 : (G.1).Adj (π.1 u) (π.1 v) ↔
                G₀.Adj ((baseIso G).symm (π.1 u)) ((baseIso G).symm (π.1 v)) :=
              (baseIso G).symm.map_rel_iff.symm
            have h2 : (G.1).Adj (π.1 u) (π.1 v) ↔ G₀.Adj u v := by
              change (relabelGraph G₀ π.1).Adj (π.1 u) (π.1 v) ↔ G₀.Adj u v
              simp [relabelGraph]
            exact h1.symm.trans h2
        (G, ⟨a, ha_mem⟩)
      invFun := fun ⟨G, a⟩ =>
        let π := (baseIso G).toEquiv * a.1
        have hπ_root : rooted = true → π (root d) = root d := fun hr => by
          simp [π, a.2.1 hr, hbaseIso G hr]
        have hrel : relabelGraph G₀ π = G.1 := by
          have ha_adj : relabelGraph G₀ π = relabelGraph G₀ (baseIso G).toEquiv := by
            ext x y
            simp only [relabelGraph]
            change G₀.Adj (a.1.symm ((baseIso G).symm x)) (a.1.symm ((baseIso G).symm y)) ↔
              G₀.Adj ((baseIso G).symm x) ((baseIso G).symm y)
            have h := a.2.2 (a.1.symm ((baseIso G).symm x)) (a.1.symm ((baseIso G).symm y))
            simpa using h.symm
          rw [ha_adj, relabelGraph_eq_of_Iso (baseIso G)]
        have hπ_fix : fixedLayers d (relabelGraph G₀ π) := by
          rw [hrel]
          exact G.2.2.1
        ⟨π, ⟨hπ_root, hπ_fix⟩⟩
      left_inv := fun π => by
        ext x
        change (baseIso _).toEquiv ((baseIso _).toEquiv.symm (π.1 x)) = π.1 x
        exact Equiv.apply_symm_apply _ _
      right_inv := fun ⟨G, a⟩ => by
        dsimp only
        have hrel : relabelGraph G₀ ((baseIso G).toEquiv * a.1) = G.1 := by
          have ha_adj : relabelGraph G₀ ((baseIso G).toEquiv * a.1) =
              relabelGraph G₀ (baseIso G).toEquiv := by
            ext u v
            simp only [relabelGraph]
            change G₀.Adj (a.1.symm ((baseIso G).symm u)) (a.1.symm ((baseIso G).symm v)) ↔
              G₀.Adj ((baseIso G).symm u) ((baseIso G).symm v)
            have h := a.2.2 (a.1.symm ((baseIso G).symm u)) (a.1.symm ((baseIso G).symm v))
            simpa using h.symm
          rw [ha_adj, relabelGraph_eq_of_Iso (baseIso G)]
        refine Prod.ext (Subtype.ext hrel) (Subtype.ext ?_)
        have hG_any : ∀ hmem,
            (⟨relabelGraph G₀ ((baseIso G).toEquiv * a.1), hmem⟩ : Fiber) = G :=
          fun _ => Subtype.ext hrel
        ext x
        change ((baseIso _).toEquiv.symm * ((baseIso G).toEquiv * a.1)) x = a.1 x
        rw [hG_any _]
        exact RelIso.symm_apply_apply (baseIso G) (a.1 x) }
  have hcard1 : Nat.card GoodPerms = Roots.ncard * (∏ i : Fin k, (d i).factorial) := by
    rw [Nat.card_congr e1, Nat.card_prod, Nat.card_coe_set_eq, card_levelPerm]
  have hcard2 : Nat.card GoodPerms = Fiber.ncard * automorphisms d rooted G₀ := by
    rw [Nat.card_congr e2, Nat.card_prod, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    rfl
  have hnat : Fiber.ncard * automorphisms d rooted G₀ = Roots.ncard * (∏ i : Fin k, (d i).factorial) :=
    hcard2.symm.trans hcard1
  have hroots_pos : (Roots.ncard : ℚ) ≠ 0 := by
    have hfin : Roots.toFinset.Nonempty := ⟨root d, Set.mem_toFinset.mpr ⟨fun _ => rfl, hG₀_prof⟩⟩
    have hpos : 0 < Roots.ncard := by
      rw [← Set.coe_toFinset Roots, Set.ncard_coe_finset]
      exact hfin.card_pos
    exact Nat.cast_ne_zero.mpr hpos.ne'
  have hq := congrArg (Nat.cast (R := ℚ)) hnat
  push_cast at hq
  rw [← hroots_eq]
  field_simp
  exact hq

private lemma classCount_eq_labeledSum {k : ℕ} (d : Fin k → ℕ) (rooted trees : Bool)
    (cap : Option ℕ) :
    (classCount d rooted trees cap : ℚ) = labeledSum d rooted trees cap := by
  classical
  let Valid : Set (Graph d) := {G : Graph d | graphConditions trees cap G ∧
    ∃ r : Vertex d, (rooted = true → r = root d) ∧ profile d G r}
  let FixedFin : Finset (Graph d) :=
    Finset.univ.filter fun G => graphConditions trees cap G ∧ fixedLayers d G
  let ValidFin : Finset (Graph d) := Finset.univ.filter (· ∈ Valid)
  let ClassesFin : Finset (Set (Graph d)) := ValidFin.image (isoClass d rooted)
  have hclass_card : classCount d rooted trees cap = ClassesFin.card := by
    unfold classCount
    have himg : isoClass d rooted '' Valid = (ClassesFin : Set (Set (Graph d))) := by
      ext C
      simp [ClassesFin, ValidFin, Valid]
    rw [himg, Set.ncard_coe_finset]
  let w : Graph d → ℚ := fun G =>
    (automorphisms d rooted G : ℚ) /
      (if rooted = true then 1 else ({v : Vertex d | profile d G v}.ncard : ℚ))
  have hlabeled : labeledSum d rooted trees cap =
      (∑ G ∈ FixedFin, w G) / (∏ i : Fin k, ((d i).factorial : ℚ)) := by
    unfold labeledSum
    rw [Finset.sum_filter]
  have hmaps : ∀ G ∈ FixedFin, isoClass d rooted G ∈ ClassesFin := by
    intro G hG
    rw [Finset.mem_filter] at hG
    rcases hG with ⟨_, hcond, hfix⟩
    refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    exact ⟨hcond, root d, fun _ => rfl, profile_of_fixedLayers hcond.1 hfix⟩
  have hfib_sum := Finset.sum_fiberwise_of_maps_to hmaps w
  have hclass_val : ∀ C ∈ ClassesFin,
      ∑ G ∈ FixedFin.filter (fun G => isoClass d rooted G = C), w G =
        ∏ i : Fin k, ((d i).factorial : ℚ) := by
    intro C hC
    rw [Finset.mem_image] at hC
    rcases hC with ⟨G₀, hG₀_mem, rfl⟩
    rw [Finset.mem_filter] at hG₀_mem
    rcases hG₀_mem.2 with ⟨hG₀_cond, r₀, hr₀_root, hr₀_prof⟩
    obtain ⟨π₀, hπ₀⟩ := exists_dist_perm_of_profile hG₀_cond.1 hG₀_cond.2.1 hr₀_prof
    let G₁ := relabelGraph G₀ π₀
    let he₁ : G₀ ≃g G₁ := isoOfRelabel G₀ π₀
    have hπ₀_root : π₀ r₀ = root d := (level_eq_zero_iff _).mp (by simpa using (hπ₀ r₀).symm)
    have he₁_root : rooted = true → he₁ (root d) = root d := fun hr => by
      change π₀ (root d) = root d
      calc
        π₀ (root d) = π₀ r₀ := congrArg π₀ (hr₀_root hr).symm
        _ = root d := hπ₀_root
    have hG₁_cond : graphConditions trees cap G₁ := (graphConditions_iso_iff he₁).mp hG₀_cond
    have hG₁_fix : fixedLayers d G₁ := by
      refine fixedLayers_of_dist_eq_level hG₁_cond.1 fun x => ?_
      have hdist := relabelGraph_dist hG₀_cond.1 π₀ r₀ (π₀.symm x)
      rw [hπ₀_root, Equiv.apply_symm_apply] at hdist
      rw [hdist, hπ₀ (π₀.symm x), Equiv.apply_symm_apply]
    have hG₁_cls : isoClass d rooted G₁ = isoClass d rooted G₀ :=
      (isoClass_mem_iff d rooted G₀ G₁).mp ⟨he₁, he₁_root⟩
    let FibSet : Set (Graph d) :=
      {G : Graph d | graphConditions trees cap G ∧ fixedLayers d G ∧
        isoClass d rooted G = isoClass d rooted G₁}
    have hfib_eq : FixedFin.filter (fun G => isoClass d rooted G = isoClass d rooted G₀) =
        FibSet.toFinset := by
      ext G
      simp [FixedFin, FibSet, hG₁_cls, and_assoc]
    have hw_const : ∀ G ∈ FixedFin.filter (fun G => isoClass d rooted G = isoClass d rooted G₀),
        w G = w G₁ := by
      intro G hG
      rw [Finset.mem_filter] at hG
      have hG_cls : G ∈ isoClass d rooted G₁ := by
        rw [isoClass_mem_iff, hG₁_cls]
        exact hG.2
      rcases hG_cls with ⟨e, he⟩
      simp only [w, automorphisms_iso_eq d rooted e he, ncard_profile_iso e hG₁_cond.1]
    rw [Finset.sum_congr rfl hw_const, Finset.sum_const, nsmul_eq_mul, hfib_eq,
      ← Set.ncard_coe_finset, Set.coe_toFinset]
    exact doubleCount_class d rooted trees cap G₁ ⟨hG₁_cond, hG₁_fix⟩
  rw [hclass_card, hlabeled, ← hfib_sum, Finset.sum_congr rfl hclass_val, Finset.sum_const,
    nsmul_eq_mul]
  have hden_ne : (∏ i : Fin k, ((d i).factorial : ℚ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d i))
  exact (mul_div_cancel_right₀ (ClassesFin.card : ℚ) hden_ne).symm

end Bijections

end OMA.S_mo_136648_Proof

/-- Proof of all three parts of `OMA.S_mo_136648.main` via the unified Orbit-Stabilizer
double-counting identity `classCount = labeledSum`. -/
theorem OMA.solution : type_of% @OMA.S_mo_136648.main := by
  intro k d c
  exact ⟨OMA.S_mo_136648_Proof.classCount_eq_labeledSum d true true none,
    OMA.S_mo_136648_Proof.classCount_eq_labeledSum d true true (some c),
    OMA.S_mo_136648_Proof.classCount_eq_labeledSum d false false none⟩
