import OMAStatements.S_mo_159627
import Mathlib

/-!
# Disproof for mo-159627: Genus is not superadditive under edge-disjoint subgraphs sharing ≤ 2 vertices

Counterexample on `Fin 9`:
* `H 0` is `K_{3,3}` on `{0, 1, 2} × {3, 4, 5}` (`V = 6, E = 9`, connected, bipartite, min degree 3).
* `H 1` is `K_5` on `{0, 1, 6, 7, 8}` (`V = 5, E = 10`, connected, min degree 4).
* `G = H 0 ∪ H 1` has `V = 9, E = 19`, is connected, and admits a 10-face rotation system,
  so `genus G ≤ 1`.
* `H 0` and `H 1` share no edges and meet only in `{0, 1}` (`ncard = 2`), yet
  `1 ≤ genus (H 0).coe` (bipartite + min degree 3 gives face lengths ≥ 4, so `4F ≤ 18 ⇒ F ≤ 4 < 5`)
  and `1 ≤ genus (H 1).coe` (min degree 4 gives face lengths ≥ 3, so `3F ≤ 20 ⇒ F ≤ 6 < 7`).
  Thus `2 ≤ genus (H 0).coe + genus (H 1).coe ≤ genus G ≤ 1`, contradiction.
-/

namespace OMA.P_mo_159627

open SimpleGraph OMA.S_mo_159627

/-! ## Explicit graphs and rotation tables on `Fin 9` -/

private def adj0 (u v : Fin 9) : Bool :=
  (u.val < 3 && 3 ≤ v.val && v.val < 6) || (v.val < 3 && 3 ≤ u.val && u.val < 6)

private def adj1 (u v : Fin 9) : Bool :=
  u != v && (u.val ≤ 1 || 6 ≤ u.val) && (v.val ≤ 1 || 6 ≤ v.val)

private def adjG (u v : Fin 9) : Bool :=
  adj0 u v || adj1 u v

private lemma adjG_symm : ∀ u v : Fin 9, adjG u v = true → adjG v u = true := by decide
private lemma adjG_loopless : ∀ u : Fin 9, adjG u u ≠ true := by decide
private lemma adj0_symm : ∀ u v : Fin 9, adj0 u v = true → adj0 v u = true := by decide
private lemma adj0_sub : ∀ u v : Fin 9, adj0 u v = true → adjG u v = true := by decide
private lemma adj0_vert : ∀ u v : Fin 9, adj0 u v = true → u.val < 6 := by decide
private lemma adj1_symm : ∀ u v : Fin 9, adj1 u v = true → adj1 v u = true := by decide
private lemma adj1_sub : ∀ u v : Fin 9, adj1 u v = true → adjG u v = true := by decide
private lemma adj1_vert : ∀ u v : Fin 9, adj1 u v = true → u.val ≤ 1 ∨ 6 ≤ u.val := by
  intro u v h
  have hb : ∀ a b : Fin 9, adj1 a b = true → (a.val ≤ 1 || 6 ≤ a.val) = true := by decide
  simpa [Bool.or_eq_true, decide_eq_true_eq] using hb u v h

private def G : SimpleGraph (Fin 9) where
  Adj u v := adjG u v = true
  symm := ⟨fun u v h => adjG_symm u v h⟩
  loopless := ⟨fun u h => adjG_loopless u h⟩

private def H0 : G.Subgraph where
  verts := {v : Fin 9 | v.val < 6}
  Adj u v := adj0 u v = true
  adj_sub {u v} h := adj0_sub u v h
  edge_vert {u v} h := adj0_vert u v h
  symm := ⟨fun {u v} h => adj0_symm u v h⟩

private def H1 : G.Subgraph where
  verts := {v : Fin 9 | v.val ≤ 1 ∨ 6 ≤ v.val}
  Adj u v := adj1 u v = true
  adj_sub {u v} h := adj1_sub u v h
  edge_vert {u v} h := adj1_vert u v h
  symm := ⟨fun {u v} h => adj1_symm u v h⟩

private def H : Fin 2 → G.Subgraph
  | 0 => H0
  | 1 => H1

private lemma H_edge_disjoint_and_verts :
    ∀ i j : Fin 2, i ≠ j →
      Disjoint (H i).edgeSet (H j).edgeSet ∧ ((H i).verts ∩ (H j).verts).ncard ≤ 2 := by
  intro i j hij
  have hinter : (H0.verts ∩ H1.verts).ncard ≤ 2 := by
    have heq : H0.verts ∩ H1.verts = ({0, 1} : Set (Fin 9)) := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        H0, H1]
      fin_cases v <;> simp <;> omega
    rw [heq, Set.ncard_pair (by decide : (0 : Fin 9) ≠ 1)]
  have hdisj : Disjoint H0.edgeSet H1.edgeSet := by
    rw [Set.disjoint_left]
    intro e he0 he1
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Subgraph.mem_edgeSet] at he0 he1
      have hno : ∀ a b : Fin 9, ¬ (adj0 a b = true ∧ adj1 a b = true) := by decide
      exact hno u v ⟨he0, he1⟩
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact ⟨hdisj, hinter⟩
  · refine ⟨hdisj.symm, ?_⟩
    rwa [Set.inter_comm]
  · exact absurd rfl hij

/-! ## Generic helpers for rotations, cycle membership, and edge counts -/

private lemma dart_finite {α : Type} [Finite α] (K : SimpleGraph α) : Finite K.Dart :=
  Finite.of_injective (fun d : K.Dart => d.toProd) (fun _ _ h => Dart.ext _ _ h)

private lemma edgeSet_ncard_of_pairs {V : Type} [DecidableEq V] (K : SimpleGraph V)
    {m : ℕ} (pairs : Fin m → V × V)
    (hanti : ∀ i j : Fin m, ¬ ((pairs i).1 = (pairs j).2 ∧ (pairs i).2 = (pairs j).1))
    (hinj : Function.Injective pairs)
    (hadj : ∀ i : Fin m, K.Adj (pairs i).1 (pairs i).2)
    (hcov : ∀ u v : V, K.Adj u v → ∃ i : Fin m, s((pairs i).1, (pairs i).2) = s(u, v)) :
    K.edgeSet.ncard = m := by
  let f : Fin m → Sym2 V := fun i => s((pairs i).1, (pairs i).2)
  have hf_inj : Function.Injective f := by
    intro i j hij
    simp only [f, Sym2.eq_iff] at hij
    rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hinj (Prod.ext h1 h2)
    · exact absurd ⟨h1, h2⟩ (hanti i j)
  have hset : K.edgeSet = ↑(Finset.univ.image f) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and, mem_edgeSet]
      constructor
      · exact hcov u v
      · rintro ⟨i, hi⟩
        have he : s(u, v) ∈ K.edgeSet := by
          rw [← hi]
          exact hadj i
        exact he
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]

private lemma sameCycle_of_iterate {α : Type} (σ : Equiv.Perm α) (k : ℕ) (x : α) :
    σ.SameCycle x ((σ^[k]) x) :=
  ⟨(k : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩

private def rotFromTables {α : Type} (K : SimpleGraph α)
    (next prev : α → α → α)
    (hnext_adj : ∀ u v, K.Adj u v → K.Adj u (next u v))
    (hprev_adj : ∀ u v, K.Adj u v → K.Adj u (prev u v))
    (hleft : ∀ u v, K.Adj u v → prev u (next u v) = v)
    (hright : ∀ u v, K.Adj u v → next u (prev u v) = v) :
    Equiv.Perm K.Dart where
  toFun d := ⟨(d.fst, next d.fst d.snd), hnext_adj d.fst d.snd d.adj⟩
  invFun d := ⟨(d.fst, prev d.fst d.snd), hprev_adj d.fst d.snd d.adj⟩
  left_inv d := Dart.ext _ _ (Prod.ext rfl (hleft d.fst d.snd d.adj))
  right_inv d := Dart.ext _ _ (Prod.ext rfl (hright d.fst d.snd d.adj))

private lemma isRotation_of_tables {α : Type} [Finite α] (K : SimpleGraph α)
    (next prev : α → α → α)
    (h1 : ∀ u v, K.Adj u v → K.Adj u (next u v))
    (h2 : ∀ u v, K.Adj u v → K.Adj u (prev u v))
    (h3 : ∀ u v, K.Adj u v → prev u (next u v) = v)
    (h4 : ∀ u v, K.Adj u v → next u (prev u v) = v)
    (m : ℕ)
    (hreach : ∀ u v w, K.Adj u v → K.Adj u w → ∃ k : Fin m, (next u)^[k.val] v = w) :
    IsRotation K (rotFromTables K next prev h1 h2 h3 h4) := by
  letI : Finite K.Dart := dart_finite K
  let σ := rotFromTables K next prev h1 h2 h3 h4
  have hfst : ∀ d : K.Dart, (σ d).fst = d.fst := fun _ => rfl
  have hfst_pow : ∀ (n : ℕ) (d : K.Dart), ((σ^[n]) d).fst = d.fst := by
    intro n d
    induction n generalizing d with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', hfst, ih]
  have hsnd_pow : ∀ (n : ℕ) (d : K.Dart), ((σ^[n]) d).snd = (next d.fst)^[n] d.snd := by
    intro n d
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change next ((σ^[n]) d).fst ((σ^[n]) d).snd = _
      rw [hfst_pow, ih]
  intro d d'
  constructor
  · intro hsc
    obtain ⟨n, hn⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hsc
    rw [Equiv.Perm.coe_pow] at hn
    rw [← hn]
    exact (hfst_pow n d).symm
  · intro hfd
    obtain ⟨k, hk⟩ := hreach d.fst d.snd d'.snd d.adj (hfd ▸ d'.adj)
    have hpow_eq : (σ^[k.val]) d = d' := Dart.ext _ _ (Prod.ext ((hfst_pow k.val d).trans hfd) (by rw [hsnd_pow, hk]))
    rw [← hpow_eq]
    exact sameCycle_of_iterate σ k.val d

/-! ## Genus upper bound `genus G ≤ 1` via explicit 10-face rotation on `Fin 9` -/

private def nextG (u v : Fin 9) : Fin 9 :=
  match u.val, v.val with
  | 0, 8 => 1 | 0, 1 => 3 | 0, 3 => 4 | 0, 4 => 7 | 0, 7 => 6 | 0, 6 => 5 | 0, 5 => 8
  | 1, 6 => 8 | 1, 8 => 3 | 1, 3 => 0 | 1, 0 => 7 | 1, 7 => 4 | 1, 4 => 5 | 1, 5 => 6
  | 2, 5 => 4 | 2, 4 => 3 | 2, 3 => 5
  | 3, 2 => 0 | 3, 0 => 1 | 3, 1 => 2
  | 4, 2 => 1 | 4, 1 => 0 | 4, 0 => 2
  | 5, 1 => 2 | 5, 2 => 0 | 5, 0 => 1
  | 6, 8 => 1 | 6, 1 => 0 | 6, 0 => 7 | 6, 7 => 8
  | 7, 6 => 0 | 7, 0 => 1 | 7, 1 => 8 | 7, 8 => 6
  | 8, 6 => 7 | 8, 7 => 0 | 8, 0 => 1 | 8, 1 => 6
  | _, _ => v

private def prevG (u v : Fin 9) : Fin 9 :=
  match u.val, v.val with
  | 0, 1 => 8 | 0, 3 => 1 | 0, 4 => 3 | 0, 7 => 4 | 0, 6 => 7 | 0, 5 => 6 | 0, 8 => 5
  | 1, 8 => 6 | 1, 3 => 8 | 1, 0 => 3 | 1, 7 => 0 | 1, 4 => 7 | 1, 5 => 4 | 1, 6 => 5
  | 2, 4 => 5 | 2, 3 => 4 | 2, 5 => 3
  | 3, 0 => 2 | 3, 1 => 0 | 3, 2 => 1
  | 4, 1 => 2 | 4, 0 => 1 | 4, 2 => 0
  | 5, 2 => 1 | 5, 0 => 2 | 5, 1 => 0
  | 6, 1 => 8 | 6, 0 => 1 | 6, 7 => 0 | 6, 8 => 7
  | 7, 0 => 6 | 7, 1 => 0 | 7, 8 => 1 | 7, 6 => 8
  | 8, 7 => 6 | 8, 0 => 7 | 8, 1 => 0 | 8, 6 => 1
  | _, _ => v

private lemma nextG_adj : ∀ u v : Fin 9, adjG u v = true → adjG u (nextG u v) = true := by decide
private lemma prevG_adj : ∀ u v : Fin 9, adjG u v = true → adjG u (prevG u v) = true := by decide
private lemma nextG_left : ∀ u v : Fin 9, adjG u v = true → prevG u (nextG u v) = v := by decide
private lemma nextG_right : ∀ u v : Fin 9, adjG u v = true → nextG u (prevG u v) = v := by decide
private lemma nextG_reach : ∀ u v w : Fin 9, adjG u v = true → adjG u w = true →
    ∃ k : Fin 7, (nextG u)^[k.val] v = w := by decide

private def σG : Equiv.Perm G.Dart :=
  rotFromTables G nextG prevG nextG_adj prevG_adj nextG_left nextG_right

private lemma σG_isRot : IsRotation G σG :=
  isRotation_of_tables G nextG prevG nextG_adj prevG_adj nextG_left nextG_right 7 nextG_reach

private def faceStepG (p : Fin 9 × Fin 9) : Fin 9 × Fin 9 :=
  (p.2, nextG p.2 p.1)

private def repGProd : Fin 10 → Fin 9 × Fin 9
  | 0 => (0, 1)
  | 1 => (0, 3)
  | 2 => (0, 4)
  | 3 => (0, 5)
  | 4 => (0, 6)
  | 5 => (0, 7)
  | 6 => (0, 8)
  | 7 => (1, 5)
  | 8 => (1, 8)
  | 9 => (6, 8)

private lemma repGProd_adj : ∀ i : Fin 10, adjG (repGProd i).1 (repGProd i).2 = true := by decide

private def faceIdG (p : Fin 9 × Fin 9) : Fin 10 :=
  match p.1.val, p.2.val with
  | 0, 1 => 0 | 1, 7 => 0 | 7, 8 => 0 | 8, 0 => 0
  | 0, 3 => 1 | 3, 1 => 1 | 1, 0 => 1
  | 0, 4 => 2 | 4, 2 => 2 | 2, 3 => 2 | 3, 0 => 2
  | 0, 5 => 3 | 5, 1 => 3 | 1, 6 => 3 | 6, 0 => 3
  | 0, 6 => 4 | 6, 7 => 4 | 7, 0 => 4
  | 0, 7 => 5 | 7, 1 => 5 | 1, 4 => 5 | 4, 0 => 5
  | 0, 8 => 6 | 8, 1 => 6 | 1, 3 => 6 | 3, 2 => 6 | 2, 5 => 6 | 5, 0 => 6
  | 1, 5 => 7 | 5, 2 => 7 | 2, 4 => 7 | 4, 1 => 7
  | 1, 8 => 8 | 8, 6 => 8 | 6, 1 => 8
  | 6, 8 => 9 | 8, 7 => 9 | 7, 6 => 9
  | _, _ => 0

private lemma faceStepG_pow (k : ℕ) (d : G.Dart) :
    (((facePerm G σG)^[k]) d).toProd = faceStepG^[k] d.toProd := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

private lemma numFaces_σG : numFaces G σG = 10 := by
  have hiso : {v : Fin 9 | ∀ w : Fin 9, ¬ G.Adj v w} = ∅ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
    exact (show ∀ a : Fin 9, ∃ b : Fin 9, adjG a b = true by decide) v
  rw [numFaces, hiso, Set.ncard_empty, add_zero]
  let φ := facePerm G σG
  let repG : Fin 10 → G.Dart := fun i => ⟨repGProd i, repGProd_adj i⟩
  have hstep_id : ∀ u v : Fin 9, adjG u v = true → faceIdG (faceStepG (u, v)) = faceIdG (u, v) := by
    decide
  have hpow_id : ∀ (n : ℕ) (d : G.Dart), faceIdG ((φ^[n]) d).toProd = faceIdG d.toProd := by
    intro n d
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hcur : faceIdG (φ ((φ^[n]) d)).toProd = faceIdG ((φ^[n]) d).toProd :=
        hstep_id ((φ^[n]) d).fst ((φ^[n]) d).snd ((φ^[n]) d).adj
      exact hcur.trans ih
  letI : Finite G.Dart := dart_finite G
  have hwell : ∀ d d' : G.Dart, φ.SameCycle d d' → faceIdG d.toProd = faceIdG d'.toProd := by
    intro d d' hsc
    obtain ⟨n, hn⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hsc
    rw [Equiv.Perm.coe_pow] at hn
    rw [← hn, hpow_id]
  have hcyc : ∀ u v : Fin 9, adjG u v = true →
      ∃ k : Fin 6, faceStepG^[k.val] (repGProd (faceIdG (u, v))) = (u, v) := by
    decide
  let equivF : Quotient (Equiv.Perm.SameCycle.setoid φ) ≃ Fin 10 :=
    { toFun := Quotient.lift (fun d => faceIdG d.toProd) hwell
      invFun := fun i => Quotient.mk _ (repG i)
      left_inv := by
        intro q
        induction q using Quotient.ind with
        | _ d =>
          apply Quotient.sound
          obtain ⟨k, hk⟩ := hcyc d.fst d.snd d.adj
          have hpe : (φ^[k.val]) (repG (faceIdG d.toProd)) = d := by
            apply Dart.ext
            rw [faceStepG_pow]
            exact hk
          have hs : φ.SameCycle (repG (faceIdG d.toProd)) d := by
            have hs0 := sameCycle_of_iterate φ k.val (repG (faceIdG d.toProd))
            rwa [hpe] at hs0
          exact hs
      right_inv := by
        intro i
        fin_cases i <;> rfl }
  rw [Nat.card_congr equivF, Nat.card_eq_fintype_card, Fintype.card_fin]

private def edgesGPairs (i : Fin 19) : Fin 9 × Fin 9 :=
  match i.val with
  | 0  => (0, 3) | 1  => (0, 4) | 2  => (0, 5)
  | 3  => (1, 3) | 4  => (1, 4) | 5  => (1, 5)
  | 6  => (2, 3) | 7  => (2, 4) | 8  => (2, 5)
  | 9  => (0, 1) | 10 => (0, 6) | 11 => (0, 7) | 12 => (0, 8)
  | 13 => (1, 6) | 14 => (1, 7) | 15 => (1, 8)
  | 16 => (6, 7) | 17 => (6, 8) | _  => (7, 8)

private lemma genus_G_le_one : genus G ≤ 1 := by
  apply Nat.sInf_le
  refine ⟨σG, σG_isRot, ?_⟩
  have hV : Nat.card (Fin 9) = 9 := by simp
  have hE : G.edgeSet.ncard = 19 := by
    refine edgeSet_ncard_of_pairs G edgesGPairs
      (by decide) (fun i j hij => (show ∀ a b : Fin 19, edgesGPairs a = edgesGPairs b → a = b by decide) i j hij)
      (show ∀ a : Fin 19, adjG (edgesGPairs a).1 (edgesGPairs a).2 = true by decide)
      (fun u v huv => (show ∀ a b : Fin 9, adjG a b = true →
        ∃ i : Fin 19, s((edgesGPairs i).1, (edgesGPairs i).2) = s(a, b) by decide) u v huv)
  have hC : Nat.card G.ConnectedComponent = 1 := by
    have hG_adj : ∀ a b : Fin 9, adjG a b = true → G.Adj a b := fun _ _ h => h
    have hreach : ∀ v : Fin 9, G.Reachable 0 v := by
      intro v
      fin_cases v
      · exact Reachable.refl 0
      · exact Adj.reachable (hG_adj 0 1 (by decide))
      · exact (Adj.reachable (hG_adj 0 3 (by decide))).trans (Adj.reachable (hG_adj 3 2 (by decide)))
      · exact Adj.reachable (hG_adj 0 3 (by decide))
      · exact Adj.reachable (hG_adj 0 4 (by decide))
      · exact Adj.reachable (hG_adj 0 5 (by decide))
      · exact Adj.reachable (hG_adj 0 6 (by decide))
      · exact Adj.reachable (hG_adj 0 7 (by decide))
      · exact Adj.reachable (hG_adj 0 8 (by decide))
    have huniv : ∀ c : G.ConnectedComponent, c = G.connectedComponentMk 0 := by
      intro c
      induction c using ConnectedComponent.ind with
      | _ v => exact ConnectedComponent.eq.mpr (hreach v).symm
    letI : Unique G.ConnectedComponent :=
      { default := G.connectedComponentMk 0
        uniq := huniv }
    exact Nat.card_unique
  rw [hV, hE, numFaces_σG, hC]
  norm_num

/-! ## General face-length lower bounds for genus -/

private lemma sigma_ne_self_of_deg_ge_two {α : Type} [Finite α] (K : SimpleGraph α)
    (hdeg : ∀ v : α, ∃ w₁ w₂ : α, w₁ ≠ w₂ ∧ K.Adj v w₁ ∧ K.Adj v w₂)
    {σ : Equiv.Perm K.Dart} (hrot : IsRotation K σ) :
    ∀ d : K.Dart, σ d ≠ d := by
  intro d hfix
  obtain ⟨w₁, w₂, hw, ha1, ha2⟩ := hdeg d.fst
  have hex : ∃ d' : K.Dart, d' ≠ d ∧ d'.fst = d.fst := by
    by_cases h1 : d.snd = w₁
    · refine ⟨⟨(d.fst, w₂), ha2⟩, ?_, rfl⟩
      intro heq
      apply hw
      rw [← h1]
      exact congrArg (fun x : K.Dart => x.snd) heq.symm
    · refine ⟨⟨(d.fst, w₁), ha1⟩, ?_, rfl⟩
      intro heq
      apply h1
      exact (congrArg (fun x : K.Dart => x.snd) heq).symm
  obtain ⟨d', hne, hfst⟩ := hex
  have hfix_pow : ∀ m : ℕ, (σ^[m]) d = d := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, hfix]
  have hsc : σ.SameCycle d d' := (hrot d d').mpr hfst.symm
  letI : Finite K.Dart := dart_finite K
  obtain ⟨n, hn⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hsc
  rw [Equiv.Perm.coe_pow] at hn
  exact hne (hn.symm.trans (hfix_pow n))

private lemma sigma_fst_eq {α : Type} (K : SimpleGraph α)
    {σ : Equiv.Perm K.Dart} (hrot : IsRotation K σ) (d : K.Dart) :
    (σ d).fst = d.fst := by
  have hsc : σ.SameCycle d (σ d) := sameCycle_of_iterate σ 1 d
  exact ((hrot d (σ d)).mp hsc).symm

private lemma card_quot_mul_le_card_dart {α : Type} [Finite α] (K : SimpleGraph α)
    (φ : Equiv.Perm K.Dart) (m : ℕ)
    (hfiber : ∀ d : K.Dart, ∃ f : Fin m → K.Dart, Function.Injective f ∧ ∀ i, φ.SameCycle d (f i)) :
    m * Nat.card (Quotient (Equiv.Perm.SameCycle.setoid φ)) ≤ Nat.card K.Dart := by
  classical
  letI : Finite K.Dart := dart_finite K
  letI := Fintype.ofFinite K.Dart
  have hle_fib : ∀ q : Quotient (Equiv.Perm.SameCycle.setoid φ),
      m ≤ Fintype.card {d : K.Dart // Quotient.mk _ d = q} := by
    intro q
    obtain ⟨d, hd⟩ := Quotient.exists_rep q
    obtain ⟨f, hinj, hsame⟩ := hfiber d
    let g : Fin m → {x : K.Dart // Quotient.mk _ x = q} := fun i =>
      ⟨f i, hd ▸ (Quotient.sound (hsame i)).symm⟩
    have hginj : Function.Injective g := by
      intro i j hij
      exact hinj (congrArg Subtype.val hij)
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective g hginj
  have hsum : m * Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid φ)) ≤
      ∑ q : Quotient (Equiv.Perm.SameCycle.setoid φ),
        Fintype.card {d : K.Dart // Quotient.mk _ d = q} := by
    calc
      m * Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid φ))
          = ∑ _q : Quotient (Equiv.Perm.SameCycle.setoid φ), m := by simp [mul_comm]
      _ ≤ ∑ q : Quotient (Equiv.Perm.SameCycle.setoid φ),
            Fintype.card {d : K.Dart // Quotient.mk _ d = q} := Finset.sum_le_sum (fun q _ => hle_fib q)
  have hcard_eq : (∑ q : Quotient (Equiv.Perm.SameCycle.setoid φ),
        Fintype.card {d : K.Dart // Quotient.mk _ d = q}) = Fintype.card K.Dart := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk (Equiv.Perm.SameCycle.setoid φ)))
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact hsum.trans_eq hcard_eq

private lemma numFaces_le_of_deg_ge_two {α : Type} [Finite α] (K : SimpleGraph α)
    (hdeg : ∀ v : α, ∃ w₁ w₂ : α, w₁ ≠ w₂ ∧ K.Adj v w₁ ∧ K.Adj v w₂)
    {σ : Equiv.Perm K.Dart} (hrot : IsRotation K σ) :
    3 * numFaces K σ ≤ Nat.card K.Dart := by
  let φ := facePerm K σ
  have hiso : {v : α | ∀ w : α, ¬ K.Adj v w} = ∅ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
    obtain ⟨w₁, _, _, ha1, _⟩ := hdeg v
    exact ⟨w₁, ha1⟩
  rw [numFaces, hiso, Set.ncard_empty, add_zero]
  refine card_quot_mul_le_card_dart K φ 3 ?_
  intro d
  have hφ_fst : ∀ x : K.Dart, (φ x).fst = x.snd := fun x => sigma_fst_eq K hrot x.symm
  have h01 : d ≠ φ d := by
    intro h
    have hf : d.fst = (φ d).fst := congrArg (fun x : K.Dart => x.fst) h
    rw [hφ_fst] at hf
    exact d.adj.ne hf
  have h02 : d ≠ φ (φ d) := by
    intro h
    have h1 : (φ d).fst = d.snd := hφ_fst d
    have h2 : (φ d).snd = d.fst := by rw [← hφ_fst (φ d), ← h]
    have hsymm : φ d = d.symm := Dart.ext _ _ (Prod.ext h1 h2)
    change σ d.symm = d.symm at hsymm
    exact sigma_ne_self_of_deg_ge_two K hdeg hrot d.symm hsymm
  have h12 : φ d ≠ φ (φ d) := fun h => h01 (φ.injective h)
  let f : Fin 3 → K.Dart
    | 0 => d
    | 1 => φ d
    | 2 => φ (φ d)
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    all_goals first
      | exact absurd hij h01 | exact absurd hij h02 | exact absurd hij h12
      | exact absurd hij.symm h01 | exact absurd hij.symm h02 | exact absurd hij.symm h12
  · intro i
    fin_cases i
    · exact Equiv.Perm.SameCycle.rfl
    · exact sameCycle_of_iterate φ 1 d
    · exact sameCycle_of_iterate φ 2 d

private lemma numFaces_le_of_deg_ge_two_triangleFree {α : Type} [Finite α] (K : SimpleGraph α)
    (hdeg : ∀ v : α, ∃ w₁ w₂ : α, w₁ ≠ w₂ ∧ K.Adj v w₁ ∧ K.Adj v w₂)
    (htf : ∀ a b c : α, ¬ (K.Adj a b ∧ K.Adj b c ∧ K.Adj c a))
    {σ : Equiv.Perm K.Dart} (hrot : IsRotation K σ) :
    4 * numFaces K σ ≤ Nat.card K.Dart := by
  let φ := facePerm K σ
  have hiso : {v : α | ∀ w : α, ¬ K.Adj v w} = ∅ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
    obtain ⟨w₁, _, _, ha1, _⟩ := hdeg v
    exact ⟨w₁, ha1⟩
  rw [numFaces, hiso, Set.ncard_empty, add_zero]
  refine card_quot_mul_le_card_dart K φ 4 ?_
  intro d
  have hφ_fst : ∀ x : K.Dart, (φ x).fst = x.snd := fun x => sigma_fst_eq K hrot x.symm
  have h01 : d ≠ φ d := by
    intro h
    have hf : d.fst = (φ d).fst := congrArg (fun x : K.Dart => x.fst) h
    rw [hφ_fst] at hf
    exact d.adj.ne hf
  have h02 : d ≠ φ (φ d) := by
    intro h
    have h1 : (φ d).fst = d.snd := hφ_fst d
    have h2 : (φ d).snd = d.fst := by rw [← hφ_fst (φ d), ← h]
    have hsymm : φ d = d.symm := Dart.ext _ _ (Prod.ext h1 h2)
    change σ d.symm = d.symm at hsymm
    exact sigma_ne_self_of_deg_ge_two K hdeg hrot d.symm hsymm
  have h03 : d ≠ φ (φ (φ d)) := by
    intro h
    have ha : K.Adj d.fst (φ d).fst := by rw [hφ_fst]; exact d.adj
    have hb : K.Adj (φ d).fst (φ (φ d)).fst := hφ_fst (φ d) ▸ (φ d).adj
    have hc : K.Adj (φ (φ d)).fst d.fst := by
      have hf3 : (φ (φ (φ d))).fst = (φ (φ d)).snd := hφ_fst (φ (φ d))
      rw [← h] at hf3
      rw [hf3]
      exact (φ (φ d)).adj
    exact htf d.fst (φ d).fst (φ (φ d)).fst ⟨ha, hb, hc⟩
  have h12 : φ d ≠ φ (φ d) := fun h => h01 (φ.injective h)
  have h13 : φ d ≠ φ (φ (φ d)) := fun h => h02 (φ.injective h)
  have h23 : φ (φ d) ≠ φ (φ (φ d)) := fun h => h01 (φ.injective (φ.injective h))
  let f : Fin 4 → K.Dart
    | 0 => d
    | 1 => φ d
    | 2 => φ (φ d)
    | 3 => φ (φ (φ d))
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    all_goals first
      | exact absurd hij h01 | exact absurd hij h02 | exact absurd hij h03
      | exact absurd hij h12 | exact absurd hij h13 | exact absurd hij h23
      | exact absurd hij.symm h01 | exact absurd hij.symm h02 | exact absurd hij.symm h03
      | exact absurd hij.symm h12 | exact absurd hij.symm h13 | exact absurd hij.symm h23
  · intro i
    fin_cases i
    · exact Equiv.Perm.SameCycle.rfl
    · exact sameCycle_of_iterate φ 1 d
    · exact sameCycle_of_iterate φ 2 d
    · exact sameCycle_of_iterate φ 3 d

/-! ## `1 ≤ genus H0.coe` (`K_{3,3}`) -/

private def eH0 : Fin 6 ≃ H0.verts where
  toFun i := ⟨⟨i.val, by omega⟩, show i.val < 6 by omega⟩
  invFun v := ⟨v.1.val, v.2⟩
  left_inv i := by ext; rfl
  right_inv v := by ext; rfl

private def adjK0 (u v : Fin 6) : Bool :=
  (u.val < 3 && 3 ≤ v.val) || (v.val < 3 && 3 ≤ u.val)

private lemma adjK0_symm : ∀ u v : Fin 6, adjK0 u v = true → adjK0 v u = true := by decide
private lemma adjK0_loopless : ∀ u : Fin 6, adjK0 u u ≠ true := by decide

private def K0 : SimpleGraph (Fin 6) where
  Adj u v := adjK0 u v = true
  symm := ⟨fun u v h => adjK0_symm u v h⟩
  loopless := ⟨fun u h => adjK0_loopless u h⟩

private lemma H0_adj_iff (u v : Fin 6) : H0.coe.Adj (eH0 u) (eH0 v) ↔ K0.Adj u v := by
  change adj0 ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ = true ↔ adjK0 u v = true
  fin_cases u <;> fin_cases v <;> decide

private lemma H0_adj_symm_iff (u v : H0.verts) : H0.coe.Adj u v ↔ K0.Adj (eH0.symm u) (eH0.symm v) := by
  have hu : eH0 (eH0.symm u) = u := eH0.apply_symm_apply u
  have hv : eH0 (eH0.symm v) = v := eH0.apply_symm_apply v
  conv_lhs => rw [← hu, ← hv]
  exact H0_adj_iff (eH0.symm u) (eH0.symm v)

private lemma K0_walk_to_H0 {a b : Fin 6} (w : K0.Walk a b) : H0.coe.Reachable (eH0 a) (eH0 b) := by
  induction w with
  | nil => exact Reachable.refl _
  | @cons x y _ hxy _ ih => exact (Adj.reachable ((H0_adj_iff x y).mpr hxy)).trans ih

private def nextK0 (u v : Fin 6) : Fin 6 :=
  match u.val, v.val with
  | 0, 3 => 4 | 0, 4 => 5 | 0, 5 => 3
  | 1, 4 => 3 | 1, 3 => 5 | 1, 5 => 4
  | 2, 5 => 3 | 2, 3 => 4 | 2, 4 => 5
  | 3, 0 => 1 | 3, 1 => 2 | 3, 2 => 0
  | 4, 0 => 1 | 4, 1 => 2 | 4, 2 => 0
  | 5, 0 => 1 | 5, 1 => 2 | 5, 2 => 0
  | _, _ => v

private def prevK0 (u v : Fin 6) : Fin 6 :=
  match u.val, v.val with
  | 0, 4 => 3 | 0, 5 => 4 | 0, 3 => 5
  | 1, 3 => 4 | 1, 5 => 3 | 1, 4 => 5
  | 2, 3 => 5 | 2, 4 => 3 | 2, 5 => 4
  | 3, 1 => 0 | 3, 2 => 1 | 3, 0 => 2
  | 4, 1 => 0 | 4, 2 => 1 | 4, 0 => 2
  | 5, 1 => 0 | 5, 2 => 1 | 5, 0 => 2
  | _, _ => v

private def edgesK0Pairs : Fin 9 → Fin 6 × Fin 6
  | 0 => (0, 3) | 1 => (0, 4) | 2 => (0, 5)
  | 3 => (1, 3) | 4 => (1, 4) | 5 => (1, 5)
  | 6 => (2, 3) | 7 => (2, 4) | 8 => (2, 5)

private lemma one_le_genus_H0 : 1 ≤ genus H0.coe := by
  classical
  have hV : Nat.card H0.verts = 6 := by
    rw [Nat.card_congr eH0.symm, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hE : H0.coe.edgeSet.ncard = 9 := by
    let pairs0 : Fin 9 → H0.verts × H0.verts := fun i => (eH0 (edgesK0Pairs i).1, eH0 (edgesK0Pairs i).2)
    refine edgeSet_ncard_of_pairs H0.coe pairs0 ?_ ?_ ?_ ?_
    · intro i j ⟨h1, h2⟩
      exact (show ∀ a b : Fin 9, ¬ ((edgesK0Pairs a).1 = (edgesK0Pairs b).2 ∧
        (edgesK0Pairs a).2 = (edgesK0Pairs b).1) by decide) i j ⟨eH0.injective h1, eH0.injective h2⟩
    · intro i j hij
      exact (show ∀ a b : Fin 9, edgesK0Pairs a = edgesK0Pairs b → a = b by decide) i j
        (Prod.ext (eH0.injective (congrArg Prod.fst hij)) (eH0.injective (congrArg Prod.snd hij)))
    · intro i
      rw [H0_adj_iff]
      exact (show ∀ a : Fin 9, adjK0 (edgesK0Pairs a).1 (edgesK0Pairs a).2 = true by decide) i
    · intro u v huv
      rw [H0_adj_symm_iff] at huv
      obtain ⟨i, hi⟩ := (show ∀ a b : Fin 6, adjK0 a b = true →
        ∃ i : Fin 9, s((edgesK0Pairs i).1, (edgesK0Pairs i).2) = s(a, b) by decide)
        (eH0.symm u) (eH0.symm v) huv
      refine ⟨i, ?_⟩
      have hm := congrArg (Sym2.map eH0) hi
      simpa only [pairs0, Sym2.map_mk, eH0.apply_symm_apply] using hm
  have hC : Nat.card H0.coe.ConnectedComponent = 1 := by
    have hK0_adj : ∀ a b : Fin 6, adjK0 a b = true → K0.Adj a b := fun _ _ h => h
    have hreach : ∀ v : H0.verts, H0.coe.Reachable (eH0 0) v := by
      intro v
      rw [← eH0.apply_symm_apply v]
      have h0 : ∀ w : Fin 6, K0.Reachable 0 w := by
        intro w
        fin_cases w
        · exact Reachable.refl 0
        · exact (Adj.reachable (hK0_adj 0 3 (by decide))).trans (Adj.reachable (hK0_adj 3 1 (by decide)))
        · exact (Adj.reachable (hK0_adj 0 3 (by decide))).trans (Adj.reachable (hK0_adj 3 2 (by decide)))
        · exact Adj.reachable (hK0_adj 0 3 (by decide))
        · exact Adj.reachable (hK0_adj 0 4 (by decide))
        · exact Adj.reachable (hK0_adj 0 5 (by decide))
      obtain ⟨w0⟩ := h0 (eH0.symm v)
      exact K0_walk_to_H0 w0
    have huniv : ∀ c : H0.coe.ConnectedComponent, c = H0.coe.connectedComponentMk (eH0 0) := by
      intro c
      induction c using ConnectedComponent.ind with
      | _ v => exact ConnectedComponent.eq.mpr (hreach v).symm
    letI : Unique H0.coe.ConnectedComponent :=
      { default := H0.coe.connectedComponentMk (eH0 0)
        uniq := huniv }
    exact Nat.card_unique
  have hD : Nat.card H0.coe.Dart = 18 := by
    let eD : H0.coe.Dart ≃ {p : Fin 6 × Fin 6 // adjK0 p.1 p.2 = true} :=
      { toFun := fun d => ⟨(eH0.symm d.fst, eH0.symm d.snd), (H0_adj_symm_iff _ _).mp d.adj⟩
        invFun := fun p => ⟨(eH0 p.1.1, eH0 p.1.2), (H0_adj_iff _ _).mpr p.2⟩
        left_inv := fun d => Dart.ext _ _ (Prod.ext (eH0.apply_symm_apply _) (eH0.apply_symm_apply _))
        right_inv := fun p => Subtype.ext (Prod.ext (eH0.symm_apply_apply _) (eH0.symm_apply_apply _)) }
    rw [Nat.card_congr eD, Nat.card_eq_fintype_card]
    decide
  let next0 : H0.verts → H0.verts → H0.verts := fun u v => eH0 (nextK0 (eH0.symm u) (eH0.symm v))
  let prev0 : H0.verts → H0.verts → H0.verts := fun u v => eH0 (prevK0 (eH0.symm u) (eH0.symm v))
  have h1k : ∀ a b : Fin 6, adjK0 a b = true → adjK0 a (nextK0 a b) = true := by decide
  have h2k : ∀ a b : Fin 6, adjK0 a b = true → adjK0 a (prevK0 a b) = true := by decide
  have h3k : ∀ a b : Fin 6, adjK0 a b = true → prevK0 a (nextK0 a b) = b := by decide
  have h4k : ∀ a b : Fin 6, adjK0 a b = true → nextK0 a (prevK0 a b) = b := by decide
  have h1 : ∀ u v, H0.coe.Adj u v → H0.coe.Adj u (next0 u v) := by
    intro u v huv
    rw [H0_adj_symm_iff] at huv ⊢
    dsimp [next0]; rw [eH0.symm_apply_apply]
    exact h1k _ _ huv
  have h2 : ∀ u v, H0.coe.Adj u v → H0.coe.Adj u (prev0 u v) := by
    intro u v huv
    rw [H0_adj_symm_iff] at huv ⊢
    dsimp [prev0]; rw [eH0.symm_apply_apply]
    exact h2k _ _ huv
  have h3 : ∀ u v, H0.coe.Adj u v → prev0 u (next0 u v) = v := by
    intro u v huv
    rw [H0_adj_symm_iff] at huv
    dsimp [next0, prev0]; rw [eH0.symm_apply_apply]
    rw [h3k _ _ huv, eH0.apply_symm_apply]
  have h4 : ∀ u v, H0.coe.Adj u v → next0 u (prev0 u v) = v := by
    intro u v huv
    rw [H0_adj_symm_iff] at huv
    dsimp [next0, prev0]; rw [eH0.symm_apply_apply]
    rw [h4k _ _ huv, eH0.apply_symm_apply]
  have hreach0 : ∀ u v w, H0.coe.Adj u v → H0.coe.Adj u w → ∃ k : Fin 3, (next0 u)^[k.val] v = w := by
    intro u v w huv huw
    rw [H0_adj_symm_iff] at huv huw
    have hr : ∀ a b c : Fin 6, adjK0 a b = true → adjK0 a c = true →
        ∃ k : Fin 3, (nextK0 a)^[k.val] b = c := by decide
    obtain ⟨k, hk⟩ := hr (eH0.symm u) (eH0.symm v) (eH0.symm w) huv huw
    refine ⟨k, ?_⟩
    have hpow : ∀ n, (next0 u)^[n] v = eH0 ((nextK0 (eH0.symm u))^[n] (eH0.symm v)) := by
      intro n
      induction n with
      | zero => simp [eH0.apply_symm_apply]
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        dsimp [next0]
        rw [eH0.symm_apply_apply]
    rw [hpow, hk, eH0.apply_symm_apply]
  let σ0 := rotFromTables H0.coe next0 prev0 h1 h2 h3 h4
  have hrot0 : IsRotation H0.coe σ0 := isRotation_of_tables H0.coe next0 prev0 h1 h2 h3 h4 3 hreach0
  have hnonempty : {g : ℕ | ∃ σ : Equiv.Perm H0.coe.Dart, IsRotation H0.coe σ ∧
      (Nat.card H0.verts : ℤ) - (H0.coe.edgeSet.ncard : ℤ) + (numFaces H0.coe σ : ℤ) =
        2 * (Nat.card H0.coe.ConnectedComponent : ℤ) - 2 * (g : ℤ)}.Nonempty := by
    refine ⟨2, σ0, hrot0, ?_⟩
    have hfaces : numFaces H0.coe σ0 = 1 := by
      have hiso : {v : H0.verts | ∀ w : H0.verts, ¬ H0.coe.Adj v w} = ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
        have hex : ∀ a : Fin 6, ∃ b : Fin 6, adjK0 a b = true := by decide
        obtain ⟨b, hb⟩ := hex (eH0.symm v)
        refine ⟨eH0 b, (H0_adj_symm_iff v (eH0 b)).mpr ?_⟩
        rw [eH0.symm_apply_apply]
        exact hb
      rw [numFaces, hiso, Set.ncard_empty, add_zero]
      let φ := facePerm H0.coe σ0
      let d0 : H0.coe.Dart := ⟨(eH0 0, eH0 3), (H0_adj_iff 0 3).mpr (show adjK0 0 3 = true by decide)⟩
      let step0 : Fin 6 × Fin 6 → Fin 6 × Fin 6 := fun p => (p.2, nextK0 p.2 p.1)
      have hpow : ∀ n (d : H0.coe.Dart),
          (eH0.symm ((φ^[n]) d).fst, eH0.symm ((φ^[n]) d).snd) =
            step0^[n] (eH0.symm d.fst, eH0.symm d.snd) := by
        intro n d
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
          change (eH0.symm (((φ^[n]) d).snd), eH0.symm (next0 ((φ^[n]) d).snd ((φ^[n]) d).fst)) = _
          dsimp [next0, step0]
          rw [eH0.symm_apply_apply]
      have hsame : ∀ d : H0.coe.Dart, φ.SameCycle d0 d := by
        intro d
        have hcyc : ∀ a b : Fin 6, adjK0 a b = true → ∃ k : Fin 18, step0^[k.val] (0, 3) = (a, b) := by
          decide
        obtain ⟨k, hk⟩ := hcyc (eH0.symm d.fst) (eH0.symm d.snd) ((H0_adj_symm_iff _ _).mp d.adj)
        have hp := hpow k.val d0
        change (eH0.symm ((φ^[k.val]) d0).fst, eH0.symm ((φ^[k.val]) d0).snd) =
          step0^[k.val] (eH0.symm (eH0 0), eH0.symm (eH0 3)) at hp
        rw [eH0.symm_apply_apply, eH0.symm_apply_apply, hk] at hp
        have hpe : (φ^[k.val]) d0 = d := Dart.ext _ _ (Prod.ext
          (eH0.symm.injective (congrArg Prod.fst hp))
          (eH0.symm.injective (congrArg Prod.snd hp)))
        exact hpe ▸ sameCycle_of_iterate φ k.val d0
      have huniv : ∀ q : Quotient (Equiv.Perm.SameCycle.setoid φ), q = Quotient.mk _ d0 := by
        intro q
        induction q using Quotient.ind with
        | _ d => exact (Quotient.sound (hsame d)).symm
      letI : Unique (Quotient (Equiv.Perm.SameCycle.setoid φ)) :=
        { default := Quotient.mk _ d0
          uniq := huniv }
      exact Nat.card_unique
    rw [hV, hE, hC, hfaces]
    norm_num
  refine le_csInf hnonempty ?_
  rintro g ⟨σ, hrot, heuler⟩
  by_contra hlt
  have hg0 : g = 0 := by omega
  subst hg0
  have hdeg : ∀ v : H0.verts, ∃ w₁ w₂ : H0.verts, w₁ ≠ w₂ ∧ H0.coe.Adj v w₁ ∧ H0.coe.Adj v w₂ := by
    intro v
    have hk : ∀ a : Fin 6, ∃ b₁ b₂ : Fin 6, b₁ ≠ b₂ ∧ adjK0 a b₁ = true ∧ adjK0 a b₂ = true := by
      decide
    obtain ⟨b₁, b₂, hne, ha1, ha2⟩ := hk (eH0.symm v)
    refine ⟨eH0 b₁, eH0 b₂, fun h => hne (eH0.injective h), ?_, ?_⟩
    · rw [H0_adj_symm_iff, eH0.symm_apply_apply]; exact ha1
    · rw [H0_adj_symm_iff, eH0.symm_apply_apply]; exact ha2
  have htf : ∀ a b c : H0.verts, ¬ (H0.coe.Adj a b ∧ H0.coe.Adj b c ∧ H0.coe.Adj c a) := by
    rintro a b c ⟨hab, hbc, hca⟩
    rw [H0_adj_symm_iff] at hab hbc hca
    have hktf : ∀ x y z : Fin 6, ¬ (adjK0 x y = true ∧ adjK0 y z = true ∧ adjK0 z x = true) := by
      decide
    exact hktf _ _ _ ⟨hab, hbc, hca⟩
  have hfaces_le := numFaces_le_of_deg_ge_two_triangleFree H0.coe hdeg htf hrot
  rw [hD] at hfaces_le
  rw [hV, hE, hC] at heuler
  omega

/-! ## `1 ≤ genus H1.coe` (`K_5`) -/

private def eH1 : Fin 5 ≃ H1.verts where
  toFun
    | 0 => ⟨0, by simp [H1]⟩
    | 1 => ⟨1, by simp [H1]⟩
    | 2 => ⟨6, by simp [H1]⟩
    | 3 => ⟨7, by simp [H1]⟩
    | 4 => ⟨8, by simp [H1]⟩
  invFun v :=
    match v.1.val with
    | 0 => 0
    | 1 => 1
    | 6 => 2
    | 7 => 3
    | _ => 4
  left_inv i := by fin_cases i <;> rfl
  right_inv v := by
    rcases v with ⟨x, hx⟩
    fin_cases x
    · rfl
    · rfl
    · exact False.elim (by simp [H1] at hx)
    · exact False.elim (by simp [H1] at hx)
    · exact False.elim (by simp [H1] at hx)
    · exact False.elim (by simp [H1] at hx)
    · rfl
    · rfl
    · rfl

private def K1 : SimpleGraph (Fin 5) := ⊤

private lemma H1_adj_iff (u v : Fin 5) : H1.coe.Adj (eH1 u) (eH1 v) ↔ K1.Adj u v := by
  change adj1 (eH1 u).1 (eH1 v).1 = true ↔ u ≠ v
  fin_cases u <;> fin_cases v <;> decide

private lemma H1_adj_symm_iff (u v : H1.verts) : H1.coe.Adj u v ↔ K1.Adj (eH1.symm u) (eH1.symm v) := by
  have hu : eH1 (eH1.symm u) = u := eH1.apply_symm_apply u
  have hv : eH1 (eH1.symm v) = v := eH1.apply_symm_apply v
  conv_lhs => rw [← hu, ← hv]
  exact H1_adj_iff (eH1.symm u) (eH1.symm v)

private def nextK1 (u v : Fin 5) : Fin 5 :=
  match u.val, v.val with
  | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 4 | 0, 4 => 1
  | 1, 0 => 2 | 1, 2 => 3 | 1, 3 => 4 | 1, 4 => 0
  | 2, 0 => 1 | 2, 1 => 3 | 2, 3 => 4 | 2, 4 => 0
  | 3, 0 => 1 | 3, 1 => 2 | 3, 2 => 4 | 3, 4 => 0
  | 4, 0 => 1 | 4, 1 => 3 | 4, 3 => 2 | 4, 2 => 0
  | _, _ => v

private def prevK1 (u v : Fin 5) : Fin 5 :=
  match u.val, v.val with
  | 0, 2 => 1 | 0, 3 => 2 | 0, 4 => 3 | 0, 1 => 4
  | 1, 2 => 0 | 1, 3 => 2 | 1, 4 => 3 | 1, 0 => 4
  | 2, 1 => 0 | 2, 3 => 1 | 2, 4 => 3 | 2, 0 => 4
  | 3, 1 => 0 | 3, 2 => 1 | 3, 4 => 2 | 3, 0 => 4
  | 4, 1 => 0 | 4, 3 => 1 | 4, 2 => 3 | 4, 0 => 2
  | _, _ => v

private def edgesK1Pairs : Fin 10 → Fin 5 × Fin 5
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4)
  | 4 => (1, 2) | 5 => (1, 3) | 6 => (1, 4)
  | 7 => (2, 3) | 8 => (2, 4)
  | 9 => (3, 4)

private lemma one_le_genus_H1 : 1 ≤ genus H1.coe := by
  classical
  have hV : Nat.card H1.verts = 5 := by
    rw [Nat.card_congr eH1.symm, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hE : H1.coe.edgeSet.ncard = 10 := by
    let pairs1 : Fin 10 → H1.verts × H1.verts := fun i => (eH1 (edgesK1Pairs i).1, eH1 (edgesK1Pairs i).2)
    refine edgeSet_ncard_of_pairs H1.coe pairs1 ?_ ?_ ?_ ?_
    · intro i j ⟨h1, h2⟩
      exact (show ∀ a b : Fin 10, ¬ ((edgesK1Pairs a).1 = (edgesK1Pairs b).2 ∧
        (edgesK1Pairs a).2 = (edgesK1Pairs b).1) by decide) i j ⟨eH1.injective h1, eH1.injective h2⟩
    · intro i j hij
      exact (show ∀ a b : Fin 10, edgesK1Pairs a = edgesK1Pairs b → a = b by decide) i j
        (Prod.ext (eH1.injective (congrArg Prod.fst hij)) (eH1.injective (congrArg Prod.snd hij)))
    · intro i
      rw [H1_adj_iff]
      exact (show ∀ a : Fin 10, (edgesK1Pairs a).1 ≠ (edgesK1Pairs a).2 by decide) i
    · intro u v huv
      rw [H1_adj_symm_iff] at huv
      obtain ⟨i, hi⟩ := (show ∀ a b : Fin 5, a ≠ b →
        ∃ i : Fin 10, s((edgesK1Pairs i).1, (edgesK1Pairs i).2) = s(a, b) by decide)
        (eH1.symm u) (eH1.symm v) huv
      refine ⟨i, ?_⟩
      have hm := congrArg (Sym2.map eH1) hi
      simpa only [pairs1, Sym2.map_mk, eH1.apply_symm_apply] using hm
  have hC : Nat.card H1.coe.ConnectedComponent = 1 := by
    have hreach : ∀ v : H1.verts, H1.coe.Reachable (eH1 0) v := by
      intro v
      by_cases hv : v = eH1 0
      · rw [hv]
      · refine Adj.reachable ?_
        rw [H1_adj_symm_iff, eH1.symm_apply_apply]
        intro h
        exact hv (eH1.symm.injective h.symm)
    have huniv : ∀ c : H1.coe.ConnectedComponent, c = H1.coe.connectedComponentMk (eH1 0) := by
      intro c
      induction c using ConnectedComponent.ind with
      | _ v => exact ConnectedComponent.eq.mpr (hreach v).symm
    letI : Unique H1.coe.ConnectedComponent :=
      { default := H1.coe.connectedComponentMk (eH1 0)
        uniq := huniv }
    exact Nat.card_unique
  have hD : Nat.card H1.coe.Dart = 20 := by
    let eD : H1.coe.Dart ≃ {p : Fin 5 × Fin 5 // p.1 ≠ p.2} :=
      { toFun := fun d => ⟨(eH1.symm d.fst, eH1.symm d.snd), (H1_adj_symm_iff _ _).mp d.adj⟩
        invFun := fun p => ⟨(eH1 p.1.1, eH1 p.1.2), (H1_adj_iff _ _).mpr p.2⟩
        left_inv := fun d => Dart.ext _ _ (Prod.ext (eH1.apply_symm_apply _) (eH1.apply_symm_apply _))
        right_inv := fun p => Subtype.ext (Prod.ext (eH1.symm_apply_apply _) (eH1.symm_apply_apply _)) }
    rw [Nat.card_congr eD, Nat.card_eq_fintype_card]
    decide
  let next1 : H1.verts → H1.verts → H1.verts := fun u v => eH1 (nextK1 (eH1.symm u) (eH1.symm v))
  let prev1 : H1.verts → H1.verts → H1.verts := fun u v => eH1 (prevK1 (eH1.symm u) (eH1.symm v))
  have h1k : ∀ a b : Fin 5, a ≠ b → a ≠ nextK1 a b := by decide
  have h2k : ∀ a b : Fin 5, a ≠ b → a ≠ prevK1 a b := by decide
  have h3k : ∀ a b : Fin 5, a ≠ b → prevK1 a (nextK1 a b) = b := by decide
  have h4k : ∀ a b : Fin 5, a ≠ b → nextK1 a (prevK1 a b) = b := by decide
  have h1 : ∀ u v, H1.coe.Adj u v → H1.coe.Adj u (next1 u v) := by
    intro u v huv
    rw [H1_adj_symm_iff] at huv ⊢
    dsimp [next1]; rw [eH1.symm_apply_apply]
    exact h1k _ _ huv
  have h2 : ∀ u v, H1.coe.Adj u v → H1.coe.Adj u (prev1 u v) := by
    intro u v huv
    rw [H1_adj_symm_iff] at huv ⊢
    dsimp [prev1]; rw [eH1.symm_apply_apply]
    exact h2k _ _ huv
  have h3 : ∀ u v, H1.coe.Adj u v → prev1 u (next1 u v) = v := by
    intro u v huv
    rw [H1_adj_symm_iff] at huv
    dsimp [next1, prev1]; rw [eH1.symm_apply_apply]
    rw [h3k _ _ huv, eH1.apply_symm_apply]
  have h4 : ∀ u v, H1.coe.Adj u v → next1 u (prev1 u v) = v := by
    intro u v huv
    rw [H1_adj_symm_iff] at huv
    dsimp [next1, prev1]; rw [eH1.symm_apply_apply]
    rw [h4k _ _ huv, eH1.apply_symm_apply]
  have hreach1 : ∀ u v w, H1.coe.Adj u v → H1.coe.Adj u w → ∃ k : Fin 4, (next1 u)^[k.val] v = w := by
    intro u v w huv huw
    rw [H1_adj_symm_iff] at huv huw
    have hr : ∀ a b c : Fin 5, a ≠ b → a ≠ c → ∃ k : Fin 4, (nextK1 a)^[k.val] b = c := by decide
    obtain ⟨k, hk⟩ := hr (eH1.symm u) (eH1.symm v) (eH1.symm w) huv huw
    refine ⟨k, ?_⟩
    have hpow : ∀ n, (next1 u)^[n] v = eH1 ((nextK1 (eH1.symm u))^[n] (eH1.symm v)) := by
      intro n
      induction n with
      | zero => simp [eH1.apply_symm_apply]
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        dsimp [next1]
        rw [eH1.symm_apply_apply]
    rw [hpow, hk, eH1.apply_symm_apply]
  let σ1 := rotFromTables H1.coe next1 prev1 h1 h2 h3 h4
  have hrot1 : IsRotation H1.coe σ1 := isRotation_of_tables H1.coe next1 prev1 h1 h2 h3 h4 4 hreach1
  have hnonempty : {g : ℕ | ∃ σ : Equiv.Perm H1.coe.Dart, IsRotation H1.coe σ ∧
      (Nat.card H1.verts : ℤ) - (H1.coe.edgeSet.ncard : ℤ) + (numFaces H1.coe σ : ℤ) =
        2 * (Nat.card H1.coe.ConnectedComponent : ℤ) - 2 * (g : ℤ)}.Nonempty := by
    refine ⟨3, σ1, hrot1, ?_⟩
    have hfaces : numFaces H1.coe σ1 = 1 := by
      have hiso : {v : H1.verts | ∀ w : H1.verts, ¬ H1.coe.Adj v w} = ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
        have hex : ∀ a : Fin 5, ∃ b : Fin 5, a ≠ b := by decide
        obtain ⟨b, hb⟩ := hex (eH1.symm v)
        refine ⟨eH1 b, (H1_adj_symm_iff v (eH1 b)).mpr ?_⟩
        rw [eH1.symm_apply_apply]
        exact hb
      rw [numFaces, hiso, Set.ncard_empty, add_zero]
      let φ := facePerm H1.coe σ1
      let d0 : H1.coe.Dart := ⟨(eH1 0, eH1 1), (H1_adj_iff 0 1).mpr (show (0 : Fin 5) ≠ 1 by decide)⟩
      let step1 : Fin 5 × Fin 5 → Fin 5 × Fin 5 := fun p => (p.2, nextK1 p.2 p.1)
      have hpow : ∀ n (d : H1.coe.Dart),
          (eH1.symm ((φ^[n]) d).fst, eH1.symm ((φ^[n]) d).snd) =
            step1^[n] (eH1.symm d.fst, eH1.symm d.snd) := by
        intro n d
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
          change (eH1.symm (((φ^[n]) d).snd), eH1.symm (next1 ((φ^[n]) d).snd ((φ^[n]) d).fst)) = _
          dsimp [next1, step1]
          rw [eH1.symm_apply_apply]
      have hsame : ∀ d : H1.coe.Dart, φ.SameCycle d0 d := by
        intro d
        have hcyc : ∀ a b : Fin 5, a ≠ b → ∃ k : Fin 20, step1^[k.val] (0, 1) = (a, b) := by
          decide
        obtain ⟨k, hk⟩ := hcyc (eH1.symm d.fst) (eH1.symm d.snd) ((H1_adj_symm_iff _ _).mp d.adj)
        have hp := hpow k.val d0
        change (eH1.symm ((φ^[k.val]) d0).fst, eH1.symm ((φ^[k.val]) d0).snd) =
          step1^[k.val] (eH1.symm (eH1 0), eH1.symm (eH1 1)) at hp
        rw [eH1.symm_apply_apply, eH1.symm_apply_apply, hk] at hp
        have hpe : (φ^[k.val]) d0 = d := Dart.ext _ _ (Prod.ext
          (eH1.symm.injective (congrArg Prod.fst hp))
          (eH1.symm.injective (congrArg Prod.snd hp)))
        exact hpe ▸ sameCycle_of_iterate φ k.val d0
      have huniv : ∀ q : Quotient (Equiv.Perm.SameCycle.setoid φ), q = Quotient.mk _ d0 := by
        intro q
        induction q using Quotient.ind with
        | _ d => exact (Quotient.sound (hsame d)).symm
      letI : Unique (Quotient (Equiv.Perm.SameCycle.setoid φ)) :=
        { default := Quotient.mk _ d0
          uniq := huniv }
      exact Nat.card_unique
    rw [hV, hE, hC, hfaces]
    norm_num
  refine le_csInf hnonempty ?_
  rintro g ⟨σ, hrot, heuler⟩
  by_contra hlt
  have hg0 : g = 0 := by omega
  subst hg0
  have hdeg : ∀ v : H1.verts, ∃ w₁ w₂ : H1.verts, w₁ ≠ w₂ ∧ H1.coe.Adj v w₁ ∧ H1.coe.Adj v w₂ := by
    intro v
    have hk : ∀ a : Fin 5, ∃ b₁ b₂ : Fin 5, b₁ ≠ b₂ ∧ a ≠ b₁ ∧ a ≠ b₂ := by decide
    obtain ⟨b₁, b₂, hne, ha1, ha2⟩ := hk (eH1.symm v)
    refine ⟨eH1 b₁, eH1 b₂, fun h => hne (eH1.injective h), ?_, ?_⟩
    · rw [H1_adj_symm_iff, eH1.symm_apply_apply]; exact ha1
    · rw [H1_adj_symm_iff, eH1.symm_apply_apply]; exact ha2
  have hfaces_le := numFaces_le_of_deg_ge_two H1.coe hdeg hrot
  rw [hD] at hfaces_le
  rw [hV, hE, hC] at heuler
  omega

end OMA.P_mo_159627

/-- Disproof of `OMA.S_mo_159627.main`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159627.main) := by
  intro h
  open OMA.P_mo_159627 OMA.S_mo_159627 in
  have hle := h (Fin 9) G 2 H H_edge_disjoint_and_verts
  have h0 : 1 ≤ genus (H 0).coe := one_le_genus_H0
  have h1 : 1 ≤ genus (H 1).coe := one_le_genus_H1
  have hG : genus G ≤ 1 := genus_G_le_one
  rw [Fin.sum_univ_two] at hle
  omega
