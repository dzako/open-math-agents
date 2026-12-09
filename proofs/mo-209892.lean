import OMAStatements.S_mo_209892
import Mathlib

namespace OMA.P_mo_209892
open OMA.S_mo_209892 Relation

theorem gset {α : Type} {n : ℕ} (a : Vector α n) (i j : Fin n) (x : α) :
    (a.set i x i.isLt).get j = if i = j then x else a.get j := by
  simp only [Vector.get_eq_getElem, Vector.getElem_set]
  split_ifs <;> simp_all [Fin.ext_iff]

theorem grep {α : Type} {n : ℕ} (j : Fin n) (x : α) : (Vector.replicate n x).get j = x := by
  simp [Vector.get_eq_getElem]

theorem sum_upd {n : ℕ} (g h : Fin n → ℕ) (q : Fin n) (hh : ∀ x, x ≠ q → h x = g x) :
    ∑ x, h x + g q = ∑ x, g x + h q := by
  rw [← Finset.add_sum_erase _ h (Finset.mem_univ q), ← Finset.add_sum_erase _ g (Finset.mem_univ q)]
  rw [Finset.sum_congr rfl (fun x hx => hh x (Finset.ne_of_mem_erase hx))]
  ring

def nb {n : ℕ} (a : Adjacency n) (x y : Fin n) : Prop := y ∈ a.get x

def U {n : ℕ} (a : Adjacency n) (L : Labels n) : ℕ :=
  ∑ v : Fin n, if L.get v = none then (a.get v).length + 1 else 0

def Phi {n : ℕ} (a : Adjacency n) (st : List (List (Fin n))) (L : Labels n) : ℕ :=
  (st.map (fun l => l.length + 1)).sum + U a L

theorem U_set {n : ℕ} (a : Adjacency n) (L : Labels n) (v r : Fin n) (hv : L.get v = none) :
    U a L = U a (L.set v (some r) v.isLt) + ((a.get v).length + 1) := by
  have := sum_upd (fun x => if L.get x = none then (a.get x).length + 1 else 0)
    (fun x => if (L.set v (some r) v.isLt).get x = none then (a.get x).length + 1 else 0) v
    (fun x hx => by simp only [gset, if_neg (Ne.symm hx)])
  have hg : (if L.get v = none then (a.get v).length + 1 else 0) = (a.get v).length + 1 := by simp [hv]
  have hh : (if (L.set v (some r) v.isLt).get v = none then (a.get v).length + 1 else 0) = 0 := by simp [gset]
  rw [hg, hh] at this
  simp only [U]
  omega

theorem U_le {n : ℕ} (a : Adjacency n) (L : Labels n) : U a L ≤ ∑ v : Fin n, ((a.get v).length + 1) := by
  apply Finset.sum_le_sum; intro v _; split_ifs <;> omega

structure WI {n : ℕ} (a : Adjacency n) (L0 : Labels n) (root : Fin n)
    (st : List (List (Fin n))) (L : Labels n) : Prop where
  i1 : ∀ v, L0.get v ≠ none → L.get v = L0.get v
  i2 : ∀ v, L0.get v = none → L.get v = none ∨ (L.get v = some root ∧ ReflTransGen (nb a) root v)
  i3 : ∀ v, L0.get v = none → L.get v ≠ none → ∀ y, nb a v y → L.get y ≠ none ∨ ∃ l ∈ st, y ∈ l
  i4 : ∀ l ∈ st, ∀ x ∈ l, ReflTransGen (nb a) root x
  i5 : L.get root ≠ none ∨ ∃ l ∈ st, root ∈ l

theorem walk_spec {n : ℕ} (a : Adjacency n) (L0 : Labels n) (root : Fin n) :
    ∀ (fuel : ℕ) (st : List (List (Fin n))) (L : Labels n) (w : ℕ),
      Phi a st L ≤ fuel → WI a L0 root st L →
      (walk a root fuel st L w).2 + U a (walk a root fuel st L w).1 = w + Phi a st L ∧
        WI a L0 root [] (walk a root fuel st L w).1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro st L w hP hW
    cases st with
    | nil => simp only [walk]; exact ⟨by simp [Phi], hW⟩
    | cons l more => simp [Phi] at hP
  | succ k ih =>
    intro st L w hP hW
    match st, hP, hW with
    | [], hP, hW => simp only [walk]; exact ⟨by simp [Phi], hW⟩
    | [] :: more, hP, hW =>
      have e : walk a root (k+1) ([] :: more) L w = walk a root k more L (w+1) := by simp [walk]
      rw [e]
      have h1 : Phi a ([] :: more) L = Phi a more L + 1 := by simp [Phi]; ring
      have hW' : WI a L0 root more L :=
        { i1 := hW.i1, i2 := hW.i2
          i3 := fun v h0 h1 y hy => (hW.i3 v h0 h1 y hy).imp_right (fun ⟨l, hl, hyl⟩ => by
            rcases List.mem_cons.1 hl with rfl | hl
            · simp at hyl
            · exact ⟨l, hl, hyl⟩)
          i4 := fun l hl => hW.i4 l (List.mem_cons_of_mem _ hl)
          i5 := hW.i5.imp_right (fun ⟨l, hl, hyl⟩ => by
            rcases List.mem_cons.1 hl with rfl | hl
            · simp at hyl
            · exact ⟨l, hl, hyl⟩) }
      obtain ⟨e1, e2⟩ := ih more L (w+1) (by omega) hW'
      exact ⟨by omega, e2⟩
    | (v :: vs) :: more, hP, hW =>
      by_cases hv : L.get v = none
      · have e : walk a root (k+1) ((v :: vs) :: more) L w =
            walk a root k (a.get v :: vs :: more) (L.set v (some root) v.isLt) (w+1) := by
          simp [walk, hv]
        rw [e]
        have hU := U_set a L v root hv
        have h1 : Phi a ((v :: vs) :: more) L = Phi a (a.get v :: vs :: more) (L.set v (some root) v.isLt) + 1 := by
          simp only [Phi, List.map_cons, List.sum_cons, List.length_cons]; omega
        have hL' : ∀ x, (L.set v (some root) v.isLt).get x = if v = x then some root else L.get x :=
          fun x => gset L v x (some root)
        have hW' : WI a L0 root (a.get v :: vs :: more) (L.set v (some root) v.isLt) :=
          { i1 := by
              intro x hx; rw [hL']; split_ifs with hvx
              · subst hvx; exact absurd ((hW.i1 v hx).symm.trans hv) hx
              · exact hW.i1 x hx
            i2 := by
              intro x hx; rw [hL']; split_ifs with hvx
              · subst hvx; right
                exact ⟨rfl, hW.i4 _ (List.mem_cons_self ..) _ (List.mem_cons_self ..)⟩
              · exact hW.i2 x hx
            i3 := by
              intro x hx hlab y hy
              by_cases hvx : v = x
              · subst hvx; right; exact ⟨a.get v, List.mem_cons_self .., hy⟩
              · rw [hL', if_neg hvx] at hlab
                rcases hW.i3 x hx hlab y hy with h | ⟨l, hl, hyl⟩
                · left; rw [hL']; split_ifs <;> simp [h]
                · rcases List.mem_cons.1 hl with rfl | hl
                  · rcases List.mem_cons.1 hyl with rfl | hyl
                    · left; rw [hL', if_pos rfl]; simp
                    · right; exact ⟨vs, by simp, hyl⟩
                  · right; exact ⟨l, by simp [hl], hyl⟩
            i4 := by
              intro l hl x hx
              simp only [List.mem_cons] at hl
              rcases hl with rfl | rfl | hl
              · exact (hW.i4 _ (List.mem_cons_self ..) v (List.mem_cons_self ..)).tail hx
              · exact hW.i4 _ (List.mem_cons_self ..) x (List.mem_cons_of_mem _ hx)
              · exact hW.i4 l (List.mem_cons_of_mem _ hl) x hx
            i5 := by
              by_cases hvr : v = root
              · left; rw [hL', if_pos hvr]; simp
              · rcases hW.i5 with h | ⟨l, hl, hrl⟩
                · left; rw [hL']; split_ifs <;> simp [h]
                · right
                  rcases List.mem_cons.1 hl with rfl | hl
                  · rcases List.mem_cons.1 hrl with h | h
                    · exact absurd h.symm hvr
                    · exact ⟨vs, by simp, h⟩
                  · exact ⟨l, by simp [hl], hrl⟩ }
        obtain ⟨e1, e2⟩ := ih _ _ (w+1) (by omega) hW'
        exact ⟨by omega, e2⟩
      · have e : walk a root (k+1) ((v :: vs) :: more) L w = walk a root k (vs :: more) L (w+1) := by
          simp [walk, hv]
        rw [e]
        have h1 : Phi a ((v :: vs) :: more) L = Phi a (vs :: more) L + 1 := by
          simp only [Phi, List.map_cons, List.sum_cons, List.length_cons]; omega
        have hW' : WI a L0 root (vs :: more) L :=
          { i1 := hW.i1, i2 := hW.i2
            i3 := by
              intro x hx hlab y hy
              rcases hW.i3 x hx hlab y hy with h | ⟨l, hl, hyl⟩
              · exact Or.inl h
              · rcases List.mem_cons.1 hl with rfl | hl
                · rcases List.mem_cons.1 hyl with rfl | hyl
                  · exact Or.inl hv
                  · exact Or.inr ⟨vs, by simp, hyl⟩
                · exact Or.inr ⟨l, by simp [hl], hyl⟩
            i4 := by
              intro l hl x hx
              rcases List.mem_cons.1 hl with rfl | hl
              · exact hW.i4 _ (List.mem_cons_self ..) x (List.mem_cons_of_mem _ hx)
              · exact hW.i4 l (List.mem_cons_of_mem _ hl) x hx
            i5 := by
              rcases hW.i5 with h | ⟨l, hl, hrl⟩
              · exact Or.inl h
              · rcases List.mem_cons.1 hl with rfl | hl
                · rcases List.mem_cons.1 hrl with h | h
                  · subst h; exact Or.inl hv
                  · exact Or.inr ⟨vs, by simp, h⟩
                · exact Or.inr ⟨l, by simp [hl], hrl⟩ }
        obtain ⟨e1, e2⟩ := ih _ _ (w+1) (by omega) hW'
        exact ⟨by omega, e2⟩

open Classical in
theorem walk_res {n : ℕ} (a : Adjacency n) (L0 : Labels n) (root : Fin n) (fuel w : ℕ)
    (hsym : ∀ x y, nb a x y → nb a y x)
    (hC : ∀ v y, L0.get v ≠ none → nb a v y → L0.get y = L0.get v)
    (hf : Phi a [[root]] L0 ≤ fuel) :
    (walk a root fuel [[root]] L0 w).2 + U a (walk a root fuel [[root]] L0 w).1 = w + 2 + U a L0 ∧
    ∀ v, (walk a root fuel [[root]] L0 w).1.get v =
      if L0.get root = none ∧ ReflTransGen (nb a) root v then some root else L0.get v := by
  have hW0 : WI a L0 root [[root]] L0 :=
    { i1 := fun v _ => rfl
      i2 := fun v h => Or.inl h
      i3 := fun v h1 h2 => absurd h1 h2
      i4 := fun l hl x hx => by
        simp only [List.mem_singleton] at hl; subst hl
        simp only [List.mem_singleton] at hx; subst hx; exact ReflTransGen.refl
      i5 := Or.inr ⟨[root], by simp, by simp⟩ }
  obtain ⟨e1, hW⟩ := walk_spec a L0 root fuel [[root]] L0 w hf hW0
  refine ⟨by simp [Phi] at e1 ⊢; omega, ?_⟩
  generalize (walk a root fuel [[root]] L0 w).1 = L at hW ⊢
  have i3 : ∀ x, L0.get x = none → L.get x ≠ none → ∀ y, nb a x y → L.get y ≠ none :=
    fun x h1 h2 y hy => (hW.i3 x h1 h2 y hy).resolve_right (by simp)
  have i5 : L.get root ≠ none := hW.i5.resolve_right (by simp)
  have hN : L0.get root = none → ∀ v, ReflTransGen (nb a) root v → L0.get v = none ∧ L.get v ≠ none := by
    intro h0 v hr
    induction hr with
    | refl => exact ⟨h0, i5⟩
    | tail _ hxy ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨?_, i3 _ ih1 ih2 _ hxy⟩
      by_contra hc
      have := hC _ _ hc (hsym _ _ hxy)
      rw [this] at ih1
      exact hc ih1
  have hM : L0.get root ≠ none → ∀ v, ReflTransGen (nb a) root v → L0.get v ≠ none := by
    intro h0 v hr
    induction hr with
    | refl => exact h0
    | tail _ hxy ih => rw [hC _ _ ih hxy]; exact ih
  intro v
  by_cases h0 : L0.get v = none
  · rcases hW.i2 v h0 with h | ⟨h, hr⟩
    · rw [h]; split_ifs with hc
      · exact absurd h (hN hc.1 v hc.2).2
      · exact h0.symm
    · rw [h]; split_ifs with hc
      · rfl
      · exfalso
        have hrn : L0.get root ≠ none := fun hh => hc ⟨hh, hr⟩
        exact hM hrn v hr h0
  · rw [hW.i1 v h0]; split_ifs with hc
    · exact absurd (hN hc.1 v hc.2).1 h0
    · rfl

def LI {n : ℕ} (a : Adjacency n) (L : Labels n) : Prop :=
  (∀ v y, L.get v ≠ none → nb a v y → L.get y = L.get v) ∧
  (∀ v r, L.get v = some r → ReflTransGen (nb a) r v)

def step {n : ℕ} (a : Adjacency n) (state : Labels n × ℕ) (v : Fin n) : Labels n × ℕ :=
  walk a v (5 * n + 2) [[v]] state.1 state.2

open Classical in
theorem fold_spec {n : ℕ} (a : Adjacency n) (hsym : ∀ x y, nb a x y → nb a y x)
    (hU : ∀ L : Labels n, U a L ≤ 5 * n) :
    ∀ (rs : List (Fin n)) (s : Labels n × ℕ), LI a s.1 →
      LI a (rs.foldl (step a) s).1 ∧ (∀ v ∈ rs, (rs.foldl (step a) s).1.get v ≠ none) ∧
        (∀ v, s.1.get v ≠ none → (rs.foldl (step a) s).1.get v ≠ none) ∧
        (rs.foldl (step a) s).2 + U a (rs.foldl (step a) s).1 = s.2 + 2 * rs.length + U a s.1 := by
  intro rs
  induction rs with
  | nil => intro s hs; simp only [List.foldl_nil]; exact ⟨hs, by simp, fun v h => h, by simp⟩
  | cons v rs ih =>
    intro s hs
    simp only [List.foldl_cons]
    obtain ⟨e1, e2⟩ := walk_res a s.1 v (5*n+2) s.2 hsym hs.1
      (by have := hU s.1; simp [Phi]; omega)
    have hst : step a s v = walk a v (5 * n + 2) [[v]] s.1 s.2 := rfl
    rw [← hst] at e1 e2
    generalize step a s v = s' at e1 e2 ⊢
    have hLI : LI a s'.1 := by
      constructor
      · intro x y hx hxy
        rw [e2 x] at hx ⊢; rw [e2 y]
        by_cases cx : (s.1.get v = none ∧ ReflTransGen (nb a) v x)
        · have cy : s.1.get v = none ∧ ReflTransGen (nb a) v y := ⟨cx.1, cx.2.tail hxy⟩
          rw [if_pos cx, if_pos cy]
        · rw [if_neg cx] at hx ⊢
          by_cases cy : (s.1.get v = none ∧ ReflTransGen (nb a) v y)
          · exact absurd ⟨cy.1, cy.2.tail (hsym _ _ hxy)⟩ cx
          · rw [if_neg cy]; exact hs.1 x y hx hxy
      · intro x r hx
        rw [e2 x] at hx
        split_ifs at hx with cx
        · simp only [Option.some.injEq] at hx; subst hx; exact cx.2
        · exact hs.2 x r hx
    obtain ⟨f1, f2, f3, f4⟩ := ih s' hLI
    refine ⟨f1, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · apply f3; rw [e2]; split_ifs with hc
        · simp
        · intro h; exact hc ⟨h, ReflTransGen.refl⟩
      · exact f2 x hx
    · intro x hx; apply f3; rw [e2]; split_ifs
      · simp
      · exact hx
    · simp only [List.length_cons] at f4 ⊢; omega

theorem mem_addEdge {n : ℕ} (a : Adjacency n) (e : Edge n) (x y : Fin n) :
    y ∈ (addEdge a e).get x ↔ y ∈ a.get x ∨ (x = e.1 ∧ y = e.2) ∨ (x = e.2 ∧ y = e.1) := by
  obtain ⟨p, q⟩ := e
  simp only [addEdge, gset]
  by_cases h1 : q = x <;> by_cases h2 : p = x <;> simp only [h1, h2, if_true, if_false, List.mem_cons] <;>
    subst_vars <;> tauto

theorem mem_fold {n : ℕ} : ∀ (es : List (Edge n)) (a : Adjacency n) (x y : Fin n),
    y ∈ (es.foldl addEdge a).get x ↔ y ∈ a.get x ∨ (x, y) ∈ es ∨ (y, x) ∈ es := by
  intro es
  induction es with
  | nil => simp
  | cons e es ih =>
    intro a x y
    rw [List.foldl_cons, ih, mem_addEdge]
    obtain ⟨p, q⟩ := e
    simp only [List.mem_cons, Prod.mk.injEq]
    tauto

theorem deg_addEdge {n : ℕ} (a : Adjacency n) (e : Edge n) :
    ∑ x, ((addEdge a e).get x).length = ∑ x, (a.get x).length + 2 := by
  obtain ⟨p, q⟩ := e
  have h1 := sum_upd (fun x => (a.get x).length)
    (fun x => ((a.set p (q :: a.get p) p.isLt).get x).length) p
    (fun x hx => by simp only [gset, if_neg (Ne.symm hx)])
  have h2 := sum_upd (fun x => ((a.set p (q :: a.get p) p.isLt).get x).length)
    (fun x => (((a.set p (q :: a.get p) p.isLt).set q (p :: (a.set p (q :: a.get p) p.isLt).get q) q.isLt).get x).length) q
    (fun x hx => by simp only [gset, if_neg (Ne.symm hx)])
  have e1 : ((a.set p (q :: a.get p) p.isLt).get p).length = (a.get p).length + 1 := by simp [gset]
  have e2 : (((a.set p (q :: a.get p) p.isLt).set q (p :: (a.set p (q :: a.get p) p.isLt).get q) q.isLt).get q).length
      = ((a.set p (q :: a.get p) p.isLt).get q).length + 1 := by simp [gset]
  simp only [e1, e2] at h1 h2
  show ∑ x, (((a.set p (q :: a.get p) p.isLt).set q (p :: (a.set p (q :: a.get p) p.isLt).get q) q.isLt).get x).length = _
  omega

theorem deg_fold {n : ℕ} : ∀ (es : List (Edge n)) (a : Adjacency n),
    ∑ x, ((es.foldl addEdge a).get x).length = ∑ x, (a.get x).length + 2 * es.length := by
  intro es
  induction es with
  | nil => simp
  | cons e es ih => intro a; rw [List.foldl_cons, ih, deg_addEdge]; simp only [List.length_cons]; ring

def rep {n : ℕ} (L : Labels n) (x : Fin n) : Fin n := (L.get x).getD x

def Hb {n : ℕ} (s : State n) (x y : Fin n) : Prop := y = rep s.labels x ∨ (x, y) ∈ s.batch

def cl {n : ℕ} (P : Fin n → Fin n → Prop) : Fin n → Fin n → Prop :=
  ReflTransGen (fun x y => P x y ∨ P y x)

theorem cl_symm {n : ℕ} {P : Fin n → Fin n → Prop} {u v : Fin n} (h : cl P u v) : cl P v u := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hxy ih => exact ReflTransGen.trans (ReflTransGen.single hxy.symm) ih

theorem cl_of {n : ℕ} {P Q : Fin n → Fin n → Prop} (h : ∀ x y, P x y → cl Q x y) {u v : Fin n}
    (hp : cl P u v) : cl Q u v := by
  induction hp with
  | refl => exact ReflTransGen.refl
  | tail _ hxy ih =>
    rcases hxy with h1 | h1
    · exact ih.trans (h _ _ h1)
    · exact ih.trans (cl_symm (h _ _ h1))

theorem cl_mono {n : ℕ} {P Q : Fin n → Fin n → Prop} (h : ∀ x y, P x y → Q x y) {u v : Fin n}
    (hp : cl P u v) : cl Q u v :=
  cl_of (fun x y hxy => ReflTransGen.single (Or.inl (h x y hxy))) hp

theorem cl_add {n : ℕ} {A B R : Fin n → Fin n → Prop} (h : ∀ u v, cl A u v ↔ cl B u v) (u v : Fin n) :
    cl (fun x y => A x y ∨ R x y) u v ↔ cl (fun x y => B x y ∨ R x y) u v := by
  constructor
  · apply cl_of; intro x y hxy
    rcases hxy with h1 | h1
    · exact cl_mono (fun _ _ h => Or.inl h) ((h x y).1 (ReflTransGen.single (Or.inl h1)))
    · exact ReflTransGen.single (Or.inl (Or.inr h1))
  · apply cl_of; intro x y hxy
    rcases hxy with h1 | h1
    · exact cl_mono (fun _ _ h => Or.inl h) ((h x y).2 (ReflTransGen.single (Or.inl h1)))
    · exact ReflTransGen.single (Or.inl (Or.inr h1))

theorem cl_congr {n : ℕ} {A B : Fin n → Fin n → Prop} (h : ∀ x y, A x y ↔ B x y) : cl A = cl B := by
  have : A = B := funext fun x => funext fun y => propext (h x y)
  rw [this]

theorem lb_spec {n : ℕ} (L : Labels n) (b : List (Edge n)) (hb : b.length ≤ n) :
    (labelBatch L b).2 ≤ 5 * n + 2 * b.length ∧ (∀ v, (labelBatch L b).1.get v ≠ none) ∧
      LI (buildAdj (batchEdges L b)) (labelBatch L b).1 ∧
      (∀ x y, nb (buildAdj (batchEdges L b)) x y ↔
        (y = rep L x ∨ (x, y) ∈ b) ∨ (x = rep L y ∨ (y, x) ∈ b)) := by
  set a := buildAdj (batchEdges L b) with ha
  have hmem : ∀ x y, (x, y) ∈ batchEdges L b ↔ (y = rep L x ∨ (x, y) ∈ b) := by
    intro x y
    simp only [batchEdges, List.mem_append, List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq, rep]
    constructor
    · rintro (⟨v, rfl, rfl⟩ | h)
      · exact Or.inl rfl
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl ⟨x, rfl, h.symm⟩
      · exact Or.inr h
  have hnb : ∀ x y, nb a x y ↔ (y = rep L x ∨ (x, y) ∈ b) ∨ (x = rep L y ∨ (y, x) ∈ b) := by
    intro x y
    simp only [nb, ha, buildAdj]
    rw [mem_fold, hmem, hmem]
    simp [grep]
  have hsym : ∀ x y, nb a x y → nb a y x := by
    intro x y h; rw [hnb] at h ⊢; tauto
  have hlen : (batchEdges L b).length = n + b.length := by simp [batchEdges]
  have hdeg : ∑ x, (a.get x).length = 2 * (n + b.length) := by
    rw [ha, buildAdj, deg_fold, hlen]; simp [grep]
  have htot : ∑ v : Fin n, ((a.get v).length + 1) = 2 * (n + b.length) + n := by
    rw [Finset.sum_add_distrib, hdeg]; simp
  have hU : ∀ L' : Labels n, U a L' ≤ 5 * n := fun L' => by have := U_le a L'; omega
  have hLI0 : LI a (Vector.replicate n none, 0).1 := by
    constructor
    · intro v y hv; simp [grep] at hv
    · intro v r hv; simp [grep] at hv
  have hlb : labelBatch L b = (List.finRange n).foldl (step a) (Vector.replicate n none, 0) := rfl
  obtain ⟨f1, f2, _, f4⟩ := fold_spec a hsym hU (List.finRange n) _ hLI0
  rw [← hlb] at f1 f2 f4
  have hU0 : U a (Vector.replicate n none) = 2 * (n + b.length) + n := by
    simp only [U, grep, if_true]; exact htot
  rw [hU0] at f4
  simp only [List.length_finRange] at f4
  refine ⟨by omega, fun v => f2 v (List.mem_finRange v), f1, hnb⟩

theorem flush_spec {n : ℕ} (s : State n) (hb : s.batch.length ≤ n) :
    (flush s).batch = [] ∧ (flush s).count = 0 ∧
    (flush s).work ≤ s.work + 3 * n + s.count + 5 * n + 2 * s.batch.length ∧
    (∀ u v, (flush s).labels.get u = (flush s).labels.get v ↔ cl (Hb s) u v) ∧
    (∀ u v, cl (Hb (flush s)) u v ↔ cl (Hb s) u v) := by
  obtain ⟨g1, g2, g3, g4⟩ := lb_spec s.labels s.batch hb
  set a := buildAdj (batchEdges s.labels s.batch)
  have hL : (flush s).labels = (labelBatch s.labels s.batch).1 := rfl
  set L' := (labelBatch s.labels s.batch).1
  have hR : ∀ u v, ReflTransGen (nb a) u v ↔ cl (Hb s) u v := by
    intro u v
    have : nb a = fun x y => Hb s x y ∨ Hb s y x := funext fun x => funext fun y => propext (g4 x y)
    rw [this]; rfl
  have hsymR : ∀ u v, ReflTransGen (nb a) u v → ReflTransGen (nb a) v u := by
    intro u v h; rw [hR] at h ⊢; exact cl_symm h
  have heq : ∀ u v, L'.get u = L'.get v ↔ ReflTransGen (nb a) u v := by
    intro u v
    constructor
    · intro h
      obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 (g2 u)
      have hu := g3.2 u r hr
      have hv := g3.2 v r (h ▸ hr)
      exact (hsymR _ _ hu).trans hv
    · intro h
      induction h with
      | refl => rfl
      | tail _ hxy ih => rw [ih]; exact (g3.1 _ _ (g2 _) hxy).symm
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · show s.work + 3 * n + s.count + (labelBatch s.labels s.batch).2 ≤ _; omega
  · intro u v; rw [hL, heq, hR]
  · intro u v
    rw [← hR]
    constructor
    · intro h
      apply (hR u v).2
      apply cl_of _ h
      intro x y hxy
      rcases hxy with hxy | hxy
      · rw [← hR]
        obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 (g2 x)
        have hyr : y = r := by
          rw [hxy]; show ((flush s).labels.get x).getD x = r; rw [hL]; show (L'.get x).getD x = r; rw [hr]; rfl
        subst hyr
        exact hsymR _ _ (g3.2 x _ hr)
      · simp [flush] at hxy
    · intro h
      obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 (g2 u)
      have hv : L'.get v = some r := ((heq u v).2 h) ▸ hr
      have hu' : Hb (flush s) u r := Or.inl (by show r = (L'.get u).getD u; rw [hr]; rfl)
      have hv' : Hb (flush s) v r := Or.inl (by show r = (L'.get v).getD v; rw [hv]; rfl)
      have s1 : cl (Hb (flush s)) u r := ReflTransGen.single (Or.inl hu')
      have s2 : cl (Hb (flush s)) r v := ReflTransGen.single (Or.inr hv')
      exact ReflTransGen.trans s1 s2

structure J {n : ℕ} (s : State n) (P : Fin n → Fin n → Prop) (m : ℕ) : Prop where
  hc : s.count = s.batch.length
  hlt : s.count < n
  hw : s.work + 11 * s.count ≤ m
  hcl : ∀ u v, cl (Hb s) u v ↔ cl P u v

theorem J_congr {n : ℕ} {s : State n} {P Q : Fin n → Fin n → Prop} {m m' : ℕ}
    (h : ∀ x y, P x y ↔ Q x y) (hm : m ≤ m') (hJ : J s P m) : J s Q m' :=
  { hc := hJ.hc, hlt := hJ.hlt, hw := le_trans hJ.hw hm
    hcl := by rw [← cl_congr h]; exact hJ.hcl }

theorem readEdge_spec {n : ℕ} (s : State n) (P : Fin n → Fin n → Prop) (m : ℕ) (e : Edge n)
    (hJ : J s P m) : J (readEdge s e) (fun x y => P x y ∨ (x, y) = e) (m + 12) := by
  have ht : ∀ u v, cl (Hb (⟨s.labels, e :: s.batch, s.count + 1, s.work + 1⟩ : State n)) u v ↔
      cl (fun x y => P x y ∨ (x, y) = e) u v := by
    intro u v
    have : Hb (⟨s.labels, e :: s.batch, s.count + 1, s.work + 1⟩ : State n) =
        fun x y => Hb s x y ∨ (x, y) = e := by
      funext x y; apply propext; simp only [Hb, List.mem_cons]; tauto
    rw [this]
    exact cl_add hJ.hcl u v
  have hc := hJ.hc; have hlt := hJ.hlt; have hw := hJ.hw
  unfold readEdge
  simp only []
  split_ifs with hn
  · have hn' : s.count + 1 = n := hn
    obtain ⟨k1, k2, k3, _, k5⟩ := flush_spec (⟨s.labels, e :: s.batch, s.count + 1, s.work + 1⟩ : State n)
      (by simp only [List.length_cons]; omega)
    exact { hc := by rw [k1, k2]; rfl
            hlt := by rw [k2]; omega
            hw := by rw [k2]; simp only [List.length_cons] at k3; omega
            hcl := fun u v => (k5 u v).trans (ht u v) }
  · have hn' : s.count + 1 ≠ n := hn
    exact { hc := by show s.count + 1 = (e :: s.batch).length; simp only [List.length_cons]; omega
            hlt := by show s.count + 1 < n; omega
            hw := by show s.work + 1 + 11 * (s.count + 1) ≤ m + 12; omega
            hcl := ht }

theorem row_spec {n : ℕ} (u : Fin n) : ∀ (vs : List (Fin n)) (s : State n) (P : Fin n → Fin n → Prop) (m : ℕ),
    J s P m → J (vs.foldl (fun state v => readEdge state (u, v)) s)
      (fun x y => P x y ∨ (x = u ∧ y ∈ vs)) (m + 12 * vs.length) := by
  intro vs
  induction vs with
  | nil => intro s P m hJ; simp only [List.foldl_nil]; exact J_congr (fun x y => by simp) (by simp) hJ
  | cons v vs ih =>
    intro s P m hJ
    simp only [List.foldl_cons]
    have := ih _ _ _ (readEdge_spec s P m (u, v) hJ)
    refine J_congr ?_ (by simp only [List.length_cons]; omega) this
    intro x y; simp only [List.mem_cons, Prod.mk.injEq]; tauto

theorem rows_spec {n : ℕ} (rows : Rows n) : ∀ (us : List (Fin n)) (s : State n)
    (P : Fin n → Fin n → Prop) (m : ℕ), J s P m →
    J (us.foldl (fun state u => (rows u).foldl (fun state v => readEdge state (u, v))
        { state with work := state.work + 1 }) s)
      (fun x y => P x y ∨ (x ∈ us ∧ y ∈ rows x)) (m + (us.map fun u => 1 + 12 * (rows u).length).sum) := by
  intro us
  induction us with
  | nil => intro s P m hJ; simp only [List.foldl_nil]; exact J_congr (fun x y => by simp) (by simp) hJ
  | cons u us ih =>
    intro s P m hJ
    simp only [List.foldl_cons]
    have hA : J { s with work := s.work + 1 } P (m + 1) :=
      { hc := hJ.hc, hlt := hJ.hlt, hw := by have := hJ.hw; simp only; omega, hcl := hJ.hcl }
    have hB := row_spec u (rows u) _ _ _ hA
    have hC := ih _ _ _ hB
    refine J_congr ?_ (by simp only [List.map_cons, List.sum_cons]; omega) hC
    intro x y; simp only [List.mem_cons]
    constructor
    · rintro ((h | ⟨rfl, h⟩) | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inl rfl, h⟩
      · exact Or.inr ⟨Or.inr h1, h2⟩
    · rintro (h | ⟨rfl | h1, h2⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨rfl, h2⟩)
      · exact Or.inr ⟨h1, h2⟩

theorem sum_map_aux {n : ℕ} (rows : Rows n) : ∀ l : List (Fin n),
    (l.map fun u => 1 + 12 * (rows u).length).sum = l.length + 12 * (l.map fun u => (rows u).length).sum := by
  intro l; induction l with
  | nil => simp
  | cons u l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

end OMA.P_mo_209892

open OMA.P_mo_209892 OMA.S_mo_209892 Relation in
theorem OMA.solution : type_of% @OMA.S_mo_209892.main := by
  intro n rows
  cases n with
  | zero =>
    refine ⟨?_, ?_, by simp only [workingWords]; omega⟩
    · simp [answer, WeaklyConnected]
    · simp [run, flush, labelBatch]
  | succ k =>
    have hJ0 : J (⟨Vector.replicate (k+1) none, [], 0, 0⟩ : State (k+1)) (fun _ _ => False) 0 :=
      { hc := rfl, hlt := by show 0 < k + 1; omega, hw := by simp
        hcl := by
          intro u v
          have h1 : ∀ x y, Hb (⟨Vector.replicate (k+1) none, [], 0, 0⟩ : State (k+1)) x y → x = y := by
            intro x y h
            rcases h with h | h
            · simp [rep, grep] at h; exact h.symm
            · simp at h
          constructor
          · intro h
            have : u = v := by
              induction h with
              | refl => rfl
              | tail _ hxy ih =>
                rcases hxy with h | h
                · exact ih.trans (h1 _ _ h)
                · exact ih.trans (h1 _ _ h).symm
            subst this; exact ReflTransGen.refl
          · intro h
            have : u = v := by
              induction h with
              | refl => rfl
              | tail _ hxy ih => simp at hxy
            subst this; exact ReflTransGen.refl }
    have hJ := rows_spec rows (List.finRange (k+1)) _ _ 0 hJ0
    have hrun : run rows = flush ((List.finRange (k+1)).foldl (fun state u =>
        (rows u).foldl (fun state v => readEdge state (u, v)) { state with work := state.work + 1 })
        ⟨Vector.replicate (k+1) none, [], 0, 0⟩) := rfl
    rw [hrun]
    set s := (List.finRange (k+1)).foldl (fun state u =>
        (rows u).foldl (fun state v => readEdge state (u, v)) { state with work := state.work + 1 })
        (⟨Vector.replicate (k+1) none, [], 0, 0⟩ : State (k+1)) with hs
    clear_value s
    have hc := hJ.hc
    have hlt := hJ.hlt
    have hw := hJ.hw
    obtain ⟨F1, F2, F3, F4, F5⟩ := flush_spec s (by omega)
    have hsum := sum_map_aux rows (List.finRange (k+1))
    simp only [List.length_finRange] at hsum
    have hP : ∀ u v, cl (fun x y => False ∨ (x ∈ List.finRange (k+1) ∧ y ∈ rows x)) u v ↔
        cl (fun x y => y ∈ rows x) u v := by
      intro u v
      rw [cl_congr (B := fun x y => y ∈ rows x) (fun x y => by simp)]
    refine ⟨?_, ?_, by simp only [workingWords]; omega⟩
    · rw [show answer (flush s).labels = true ↔ ∀ v, (flush s).labels.get v = (flush s).labels.get 0 by
        simp [answer]]
      simp only [F4, hJ.hcl, hP]
      constructor
      · intro h
        exact ⟨by omega, fun u v => ReflTransGen.trans (h u) (cl_symm (h v))⟩
      · rintro ⟨_, h⟩ v
        exact h v 0
    · unfold edgeCount
      omega
