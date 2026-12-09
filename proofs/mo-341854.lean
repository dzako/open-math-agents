import OMAStatements.S_mo_341854

/-!
# Quadratic products of complex involutions

Source: https://mathoverflow.net/questions/341854
Credit: @tharunekam

We select independent representatives of the rank-one orientations by Rado's
linear independence theorem. For each subfamily a coordinate specialization
exhibits a full-rank minor. A single point avoiding the finitely many determinant
zeros then meets every rank requirement. Rank-one idempotents supply involutions
by the transformation `P ↦ 1 − 2P`.
-/

namespace MO341854

open OMA.S_mo_341854

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Vec (n : ℕ) := Fin n → ℂ
abbrev Edge (k : ℕ) := {p : Fin k × Fin k // p.1 < p.2}

noncomputable def pair {n : ℕ} (Q : Mat n) (x y : Vec n) : ℂ :=
  dotProduct (Matrix.vecMul x Q.adjugate) y

end MO341854

namespace MO341854.Rectangular

open OMA.S_mo_341854

def options {n k : ℕ} (v w : Fin k → Vec n) (Q : Mat n) : Idx k → Set (Mat n)
  | .inl _ => {Q}
  | .inr (.inl i) => {Matrix.vecMulVec (v i) (w i)}
  | .inr (.inr e) => {Matrix.vecMulVec (v e.1.1) (w e.1.2), Matrix.vecMulVec (v e.1.2) (w e.1.1)}

end MO341854.Rectangular

namespace MO341854.Rectangular

open OMA.S_mo_341854

/-- An oriented column of the rank-one choice family. -/
def column {n k : ℕ} (v w : Fin k → Vec n) (Q : Mat n) : Idx k → Bool → Mat n
  | .inl _, _ => Q
  | .inr (.inl i), _ => Matrix.vecMulVec (v i) (w i)
  | .inr (.inr e), true => Matrix.vecMulVec (v e.1.1) (w e.1.2)
  | .inr (.inr e), false => Matrix.vecMulVec (v e.1.2) (w e.1.1)

theorem column_mem {n k : ℕ} (v w : Fin k → Vec n) (Q : Mat n) (i : Idx k) (b : Bool) :
    column v w Q i b ∈ options v w Q i := by
  rcases i with u | i | e <;> cases b <;> simp [column, options]

end MO341854.Rectangular

namespace MO341854.Counting

open Finset

/-- An undirected edge, represented by its two endpoints in increasing order. -/
abbrev Edge (k : ℕ) := {p : Fin k × Fin k // p.1 < p.2}

def endpoints {k : ℕ} (e : Edge k) : Finset (Fin k) := {e.1.1, e.1.2}

def internal {k : ℕ} (E : Finset (Edge k)) (J : Finset (Fin k)) : Finset (Edge k) :=
  E.filter (fun e => e.1.1 ∈ J ∧ e.1.2 ∈ J)

private theorem endpoints_card {k : ℕ} (e : Edge k) : (endpoints e).card = 2 := by
  simp [endpoints, e.2.ne]

private theorem endpoints_sub {k : ℕ} (e : Edge k) (J : Finset (Fin k)) :
    endpoints e ⊆ J ↔ e.1.1 ∈ J ∧ e.1.2 ∈ J := by
  simp [endpoints, Finset.insert_subset_iff, Finset.singleton_subset_iff]

private theorem endpoints_injective {k : ℕ} : Function.Injective (@endpoints k) := by
  rintro ⟨⟨a,b⟩, hab⟩ ⟨⟨c,d⟩, hcd⟩ h
  change ({a,b} : Finset (Fin k)) = {c,d} at h
  have h₁ : a ∈ ({c,d} : Finset (Fin k)) := h ▸ (by simp)
  have h₂ : b ∈ ({c,d} : Finset (Fin k)) := h ▸ (by simp)
  simp only [mem_insert, mem_singleton] at h₁ h₂
  change a < b at hab
  change c < d at hcd
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> subst_vars <;> simp_all <;> omega

private theorem twice_choose_two (n : ℕ) : n.choose 2 * 2 = n * (n-1) := by
  cases n with
  | zero => simp
  | succ n => simpa using (Nat.add_one_mul_choose_eq n 1).symm

/-- If a random n-set contains at least half of the edges in expectation,
some n-set contains at least half of any prescribed edge family. -/
theorem exists_half_internal {n k : ℕ} (hn : 2 ≤ n) (hnk : n ≤ k)
    (hdensity : k * (k - 1) ≤ 2 * (n * (n - 1))) (E : Finset (Edge k)) :
    ∃ J : Finset (Fin k), J.card = n ∧ E.card ≤ 2 * (internal E J).card := by
  classical
  let F := (univ : Finset (Fin k)).powersetCard n
  have hF : F.Nonempty := by
    apply Finset.card_pos.mp
    simpa [F, card_powersetCard] using Nat.choose_pos hnk
  have hFcard : F.card = k.choose n := by simp [F, card_powersetCard]
  have hdeg (e : Edge k) :
      (F.filter (fun J => endpoints e ⊆ J)).card = (k-2).choose (n-2) := by
    have := card_filter_powersetCard_subset (endpoints e) (univ : Finset (Fin k)) n
      (subset_univ _) (by simpa [endpoints_card] using hn)
    simpa [F, endpoints_card] using this
  have hsum : (∑ J ∈ F, (internal E J).card) = E.card * (k-2).choose (n-2) := by
    let r := fun (e : Edge k) (J : Finset (Fin k)) => endpoints e ⊆ J
    have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r (s := E) (t := F)
    calc
      _ = ∑ e ∈ E, (F.filter (fun J => endpoints e ⊆ J)).card := by
        simpa only [r, bipartiteAbove, bipartiteBelow, endpoints_sub, internal] using h.symm
      _ = _ := by simp [hdeg]
  have hp : 0 < n.choose 2 := Nat.choose_pos hn
  have hpair : k.choose 2 ≤ 2 * n.choose 2 := by
    rw [← twice_choose_two k, ← twice_choose_two n] at hdensity
    omega
  have hratio : k.choose n ≤ 2 * (k-2).choose (n-2) := by
    apply Nat.le_of_mul_le_mul_right (c := n.choose 2)
    calc
      k.choose n * n.choose 2 = k.choose 2 * (k-2).choose (n-2) := Nat.choose_mul hn
      _ ≤ (2 * n.choose 2) * (k-2).choose (n-2) := Nat.mul_le_mul_right _ hpair
      _ = (2 * (k-2).choose (n-2)) * n.choose 2 := by ring
    exact hp
  have htotal : (∑ _J ∈ F, E.card) ≤ ∑ J ∈ F, 2 * (internal E J).card := by
    rw [sum_const, nsmul_eq_mul, hFcard, ← mul_sum, hsum]
    calc
      k.choose n * E.card ≤ (2 * (k-2).choose (n-2)) * E.card :=
        Nat.mul_le_mul_right E.card hratio
      _ = 2 * (E.card * (k-2).choose (n-2)) := by ring
  obtain ⟨J,hJ,h⟩ := exists_le_of_sum_le hF htotal
  exact ⟨J,(mem_powersetCard.mp hJ).2,h⟩

/-- Edges of E outside J inject into the pairs of all vertices outside the induced clique. -/
theorem outside_edges_le {k : ℕ} (E : Finset (Edge k)) (J : Finset (Fin k)) :
    E.card - (internal E J).card ≤ k.choose 2 - J.card.choose 2 := by
  classical
  let allPairs := (univ : Finset (Fin k)).powersetCard 2
  have hsub : J.powersetCard 2 ⊆ allPairs := by
    intro p hp
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hp).2⟩
  have h : (E \ internal E J).card ≤ (allPairs \ J.powersetCard 2).card := by
    apply card_le_card_of_injOn endpoints _ endpoints_injective.injOn
    intro e he
    obtain ⟨heE,heJ⟩ := mem_sdiff.mp he
    apply mem_sdiff.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _,endpoints_card e⟩, ?_⟩
    intro hin
    apply heJ
    exact mem_filter.mpr ⟨heE,(endpoints_sub e J).mp (mem_powersetCard.mp hin).1⟩
  have hin : internal E J ⊆ E := filter_subset _ E
  rw [card_sdiff_of_subset hin, card_sdiff_of_subset hsub] at h
  simpa only [allPairs, card_powersetCard, card_univ, Fintype.card_fin] using h

/-- The simultaneous inequalities for the quadratic matrix-basis dimension identity. -/
theorem exists_balanced_subset {n k : ℕ} (hn : 2 ≤ n) (hnk : n ≤ k)
    (hsize : n ^ 2 = 1 + k * (k+1) / 2) (E : Finset (Edge k)) :
    ∃ J : Finset (Fin k), J.card = n ∧ E.card ≤ 2 * (internal E J).card ∧
      E.card - (internal E J).card ≤ n*(n+1)/2 - (k+1) := by
  have hsucc (a : ℕ) : (a+1).choose 2 = a*(a+1)/2 := by
    simp [Nat.choose_two_right, Nat.mul_comm]
  have hkey (a : ℕ) : (a+1).choose 2 = a.choose 2 + a := by
    simpa [Nat.add_comm] using (Nat.choose_succ_succ' a 1)
  rw [← hsucc, hkey] at hsize
  have hnprod := twice_choose_two n
  have hkprod := twice_choose_two k
  have hnsub : n-1+1=n := by omega
  have hksub : k-1+1=k := by omega
  have hnident : n*(n-1)+n=n^2 := by
    nlinarith [congrArg (n*·) hnsub]
  have hkident : k*(k-1)+k=k^2 := by
    nlinarith [congrArg (k*·) hksub]
  have hprob : k*(k-1) ≤ 2*(n*(n-1)) := by omega
  obtain ⟨J,hcard,hint⟩ := exists_half_internal hn hnk hprob E
  refine ⟨J,hcard,hint,?_⟩
  have hout := outside_edges_le E J
  rw [hcard] at hout
  rw [← hsucc, hkey]
  omega

/-- In the nontrivial dimension cases there are at least n vertices. -/
theorem vertices_le_generators {n k : ℕ} (hn : 2 ≤ n)
    (hsize : n ^ 2 = 1 + k * (k+1) / 2) : n ≤ k := by
  by_contra! h
  have bound : k*(k+1) ≤ (n-1)*n := Nat.mul_le_mul (by omega) (by omega)
  have hpred : n-1+1=n := by omega
  have hprod : (n-1)*n+n = n^2 := by nlinarith [congrArg (·*n) hpred]
  omega

end MO341854.Counting

namespace MO341854.CellLabels

open OMA.S_mo_341854

/-- A distinct matrix cell for every selected index, with all edges realized by
orientations of selected internal edges and all selected internal loops fixed. -/
structure Labels {n k : ℕ} (s : Finset (Idx k)) where
  J : Finset (Fin k)
  tag : Fin k → Fin n
  cell : (↑s) ↪ Fin n × Fin n
  loop_eq : ∀ (i : Fin k) (_ : i ∈ J) (hi : Sum.inr (Sum.inl i) ∈ s),
    cell ⟨_,hi⟩ = (tag i, tag i)
  edge_eq : ∀ (e : Edge k) (he : Sum.inr (Sum.inr e) ∈ s),
    ∃ a : Edge k, Sum.inr (Sum.inr a) ∈ s ∧ a.1.1 ∈ J ∧ a.1.2 ∈ J ∧
      (cell ⟨_,he⟩ = (tag a.1.1,tag a.1.2) ∨ cell ⟨_,he⟩ = (tag a.1.2,tag a.1.1))

end MO341854.CellLabels

namespace MO341854.CellLabels

open OMA.S_mo_341854 Finset

/-- Both directions of the edges in a simple graph are different ordered pairs. -/
private def oriented {k : ℕ} (e : Edge k) (b : Bool) : Fin k × Fin k :=
  if b then (e.1.1,e.1.2) else (e.1.2,e.1.1)

private theorem oriented_inj {k : ℕ} {e f : Edge k} {b d : Bool}
    (h : oriented e b = oriented f d) : e = f ∧ b = d := by
  obtain ⟨⟨x,y⟩, hxy⟩ := e
  obtain ⟨⟨u,v⟩, huv⟩ := f
  change x < y at hxy
  change u < v at huv
  cases b <;> cases d <;> simp_all [oriented] <;> omega

private theorem card_idx (k : ℕ) : Fintype.card (Idx k) = 1+k*(k+1)/2 := by
  classical
  have hpair : Fintype.card (Edge k) = k.choose 2 := by
    rw [Fintype.card_subtype]
    simpa using card_product_filter_lt (s := (univ : Finset (Fin k)))
  change Fintype.card (Unit ⊕ Fin k ⊕ Edge k) = _
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, hpair]
  have h := Nat.choose_succ_succ' k 1
  rw [Nat.choose_one_right,Nat.choose_two_right (k+1)] at h
  simpa [Nat.mul_comm] using h.symm

theorem exists_labels {n k : ℕ} (hn : 2 ≤ n)
    (hsize : n ^ 2 = 1 + k*(k+1)/2) (s : Finset (Idx k)) : Nonempty (Labels (n:=n) s) := by
  classical
  let E : Finset (Edge k) := s.toRight.toRight
  have hnk := Counting.vertices_le_generators hn hsize
  obtain ⟨J,hJ,hhalf,_⟩ := Counting.exists_balanced_subset hn hnk hsize E
  let I : Finset (Fin k) := s.toRight.toLeft ∩ J
  let T := Counting.internal E J
  let label := Fintype.equivFinOfCardEq (show Fintype.card (↑J) = n by simpa using hJ)
  let tag (i : Fin k) : Fin n := if hi : i ∈ J then label ⟨i,hi⟩ else ⟨0,by omega⟩
  have hinj : Set.InjOn tag (J : Set (Fin k)) := by
    intro i hi j hj h
    change i ∈ J at hi
    change j ∈ J at hj
    have hlabel : label ⟨i,hi⟩ = label ⟨j,hj⟩ := by simpa [tag,hi,hj] using h
    exact congrArg Subtype.val (label.injective hlabel)
  obtain ⟨pick : (↑E) ↪ (↑T) × Bool⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (↑E) ≤ Fintype.card ((↑T) × Bool) by simpa [T,Nat.mul_comm] using hhalf)
  let anchor : (↑I ⊕ ↑E) → ↑s
    | .inl i => ⟨.inr (.inl i.1), mem_toRight.mp (mem_toLeft.mp (mem_inter.mp i.2).1)⟩
    | .inr e => ⟨.inr (.inr e.1), mem_toRight.mp (mem_toRight.mp e.2)⟩
  have anchor_inj : Function.Injective anchor := by
    intro a b h
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj (Sum.inr.inj (congrArg Subtype.val h))))
      | inr f => simp [anchor,Subtype.ext_iff] at h
    | inr e =>
      cases b with
      | inl j => simp [anchor,Subtype.ext_iff] at h
      | inr f => exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val h))))
  let raw : (↑I ⊕ ↑E) → Fin k × Fin k
    | .inl i => (i.1,i.1)
    | .inr e => oriented (pick e).1.1 (pick e).2
  have inside (x : ↑I ⊕ ↑E) : (raw x).1 ∈ J ∧ (raw x).2 ∈ J := by
    cases x with
    | inl i => exact ⟨(mem_inter.mp i.2).2,(mem_inter.mp i.2).2⟩
    | inr e =>
      have hends := (mem_filter.mp (pick e).1.2).2
      cases h : (pick e).2 <;> simp [raw,oriented,h] <;> tauto
  have offdiag (e : ↑E) : (raw (.inr e)).1 ≠ (raw (.inr e)).2 := by
    have hlt := (pick e).1.1.2
    cases h : (pick e).2 <;> simp [raw,oriented,h] <;> omega
  have raw_inj : Function.Injective raw := by
    intro a b h
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (Subtype.ext (congrArg Prod.fst h))
      | inr f =>
        exact False.elim (offdiag f (by rw [← h]))
    | inr e =>
      cases b with
      | inl j => exact False.elim (offdiag e (by rw [h]))
      | inr f =>
        obtain ⟨hef,hb⟩ := oriented_inj h
        exact congrArg Sum.inr (pick.injective (Prod.ext (Subtype.ext hef) hb))
  let fixed (x : ↑I ⊕ ↑E) := (tag (raw x).1,tag (raw x).2)
  have fixed_inj : Function.Injective fixed := by
    intro a b h
    exact raw_inj (Prod.ext (hinj (inside a).1 (inside b).1 (congrArg Prod.fst h))
      (hinj (inside a).2 (inside b).2 (congrArg Prod.snd h)))
  have htotal : s.card ≤ n*n := by
    have h := card_le_univ s
    rw [card_idx, ← hsize, pow_two] at h
    exact h
  obtain ⟨base : (↑s) ↪ Fin n × Fin n⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa using htotal : Fintype.card (↑s) ≤ Fintype.card (Fin n × Fin n))
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (base ∘ anchor) fixed
    (base.injective.comp anchor_inj) fixed_inj
  let cell := base.trans σ.toEmbedding
  have hext (x : ↑I ⊕ ↑E) : cell (anchor x) = fixed x := hσ x
  refine ⟨{ J := J, tag := tag, cell := cell, loop_eq := ?_, edge_eq := ?_ }⟩
  · intro i hiJ hi
    have hiI : i ∈ I := mem_inter.mpr ⟨mem_toLeft.mpr (mem_toRight.mpr hi),hiJ⟩
    exact hext (.inl ⟨i,hiI⟩)
  · intro e he
    let x : ↑E := ⟨e,mem_toRight.mpr (mem_toRight.mpr he)⟩
    let a := (pick x).1.1
    have ha := mem_filter.mp (pick x).1.2
    refine ⟨a, mem_toRight.mp (mem_toRight.mp ha.1), ha.2.1, ha.2.2, ?_⟩
    have hc := hext (.inr x)
    cases hb : (pick x).2 with
    | true => exact Or.inl (by simpa only [fixed,raw,oriented,hb,Bool.false_eq_true,if_false,if_true, Prod.fst, Prod.snd] using hc)
    | false => exact Or.inr (by simpa only [fixed,raw,oriented,hb,Bool.false_eq_true,if_false,if_true, Prod.fst, Prod.snd] using hc)

end MO341854.CellLabels

namespace MO341854.Local

open OMA.S_mo_341854
open Rectangular

private def unitVec {n : ℕ} (i : Fin n) : Vec n := fun r => if i = r then 1 else 0

private theorem outer_unitVec {n : ℕ} (i j : Fin n) :
    Matrix.vecMulVec (unitVec i) (unitVec j) = Matrix.single i j (1 : ℂ) := by
  ext r c
  by_cases hi : i = r <;> by_cases hj : j = c <;>
    simp [Matrix.vecMulVec_apply, unitVec, hi, hj]

/-- Choose one concrete parameter value for an arbitrary subfamily. At that
value the selected columns are distinct matrix units, giving an identity minor. -/
theorem witness_of_labels {n k : ℕ} (s : Finset (Idx k))
    (lab : CellLabels.Labels (n := n) s) :
    ∃ (v w : Fin k → Vec n) (Q : Mat n) (cell : ↑s ↪ Fin n × Fin n)
      (src : ↑s → ↑s) (flip : ↑s → Bool), ∀ x : ↑s,
      column v w Q (src x).1 (flip x) = Matrix.single (cell x).1 (cell x).2 (1 : ℂ) := by
  classical
  let loop (i : Fin k) : Idx k := .inr (.inl i)
  let origin : Idx k := .inl ()
  let coords (i : Fin k) : Fin n × Fin n :=
    if i ∈ lab.J then (lab.tag i,lab.tag i)
    else if h : loop i ∈ s then lab.cell ⟨loop i,h⟩ else (lab.tag i,lab.tag i)
  let v (i : Fin k) := unitVec (coords i).1
  let w (i : Fin k) := unitVec (coords i).2
  let Q : Mat n := if h : origin ∈ s then
    Matrix.single (lab.cell ⟨origin,h⟩).1 (lab.cell ⟨origin,h⟩).2 (1:ℂ) else 0
  have tag_at (i : Fin k) (hi : i ∈ lab.J) : coords i = (lab.tag i,lab.tag i) := by
    simp [coords, hi]
  have loop_at (i : Fin k) (hi : loop i ∈ s) : coords i = lab.cell ⟨loop i,hi⟩ := by
    by_cases hin : i ∈ lab.J
    · rw [tag_at i hin]
      exact (lab.loop_eq i hin hi).symm
    · simp [coords, hin, hi]
  have selectable (x : ↑s) : ∃ (y : ↑s) (b : Bool),
      column v w Q y.1 b = Matrix.single (lab.cell x).1 (lab.cell x).2 (1:ℂ) := by
    rcases x with ⟨u | i | e,hx⟩
    · cases u
      refine ⟨⟨origin,hx⟩,true,?_⟩
      change Q = _
      have ho : origin ∈ s := hx
      simp [Q, ho, origin]
    · refine ⟨⟨loop i,hx⟩, true, ?_⟩
      change Matrix.vecMulVec (unitVec (coords i).1) (unitVec (coords i).2) = _
      rw [outer_unitVec, loop_at i hx]
    · obtain ⟨a,ha,h₁,h₂,hcase⟩ := lab.edge_eq e hx
      rcases hcase with h | h
      · refine ⟨⟨.inr (.inr a),ha⟩,true,?_⟩
        change Matrix.vecMulVec (unitVec (coords a.1.1).1) (unitVec (coords a.1.2).2) = _
        rw [outer_unitVec, tag_at _ h₁, tag_at _ h₂, h]
      · refine ⟨⟨.inr (.inr a),ha⟩,false,?_⟩
        change Matrix.vecMulVec (unitVec (coords a.1.2).1) (unitVec (coords a.1.1).2) = _
        rw [outer_unitVec, tag_at _ h₁, tag_at _ h₂, h]
  choose src flip he using selectable
  exact ⟨v,w,Q,lab.cell,src,flip,he⟩

end MO341854.Local

namespace MO341854.Local
open OMA.S_mo_341854

/-- Every selected family admits a parameter specialization with a full-size identity minor. -/
theorem exists_local_witness {n k : ℕ} (hn : 2 ≤ n)
    (hsize : n^2 = 1+k*(k+1)/2) (s : Finset (Idx k)) :
    ∃ (v w : Fin k → Vec n) (Q : Mat n) (cell : ↑s ↪ Fin n × Fin n)
      (src : ↑s → ↑s) (flip : ↑s → Bool), ∀ x : ↑s,
      Rectangular.column v w Q (src x).1 (flip x) = Matrix.single (cell x).1 (cell x).2 (1 : ℂ) := by
  obtain ⟨lab⟩ := CellLabels.exists_labels hn hsize s
  exact witness_of_labels s lab

end MO341854.Local

namespace MO341854
namespace LinearHall

open Module Submodule

variable {K V ι : Type} [Field K] [AddCommGroup V] [Module K V]

def familySpan (K : Type) [Field K] [Module K V] (options : ι → Set V) (s : Finset ι) :
    Submodule K V := span K (⋃ i ∈ (s : Set ι), options i)

def Good (K : Type) [Field K] [Module K V] (options : ι → Set V) : Prop :=
  ∀ s : Finset ι, s.card ≤ finrank K (familySpan K options s)

private theorem familySpan_empty (o : ι → Set V) : familySpan K o ∅ = ⊥ := by
  unfold familySpan
  rw [Finset.coe_empty, Set.biUnion_empty, Submodule.span_empty]

private theorem familySpan_mono (options : ι → Set V) {s t : Finset ι} (h : s ⊆ t) :
    familySpan K options s ≤ familySpan K options t := by
  apply span_mono
  simp only [Set.iUnion_subset_iff, Finset.mem_coe]
  exact fun i hi => Set.subset_iUnion_of_subset i (Set.subset_iUnion_of_subset (h hi) le_rfl)

private theorem familySpan_union [DecidableEq ι] (options : ι → Set V) (s t : Finset ι) :
    familySpan K options (s ∪ t) = familySpan K options s ⊔ familySpan K options t := by
  unfold familySpan
  rw [Finset.coe_union, Set.biUnion_union, Submodule.span_union]

private theorem familySpan_insert [DecidableEq ι] (options : ι → Set V) (i : ι) (s : Finset ι) :
    familySpan K options (insert i s) = span K (options i) ⊔ familySpan K options s := by
  simp [familySpan, Submodule.span_union]

private theorem familySpan_congr {g h : ι → Set V} {s : Finset ι} (he : ∀ i ∈ s, g i = h i) :
    familySpan K g s = familySpan K h s := by
  unfold familySpan
  congr 1
  exact Set.iUnion_congr fun i => Set.iUnion_congr fun hi => he i hi

variable [FiniteDimensional K V]

private theorem tight_union [DecidableEq ι] {o : ι → Set V} (h : Good K o)
    {s t : Finset ι} (hs : finrank K (familySpan K o s) = s.card)
    (ht : finrank K (familySpan K o t) = t.card) :
    finrank K (familySpan K o (s ∪ t)) = (s ∪ t).card := by
  have hxy : familySpan K o (s ∩ t) ≤ familySpan K o s ⊓ familySpan K o t :=
    le_inf (familySpan_mono o Finset.inter_subset_left) (familySpan_mono o Finset.inter_subset_right)
  have hcap := (h (s ∩ t)).trans (Submodule.finrank_mono hxy)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (familySpan K o s) (familySpan K o t)
  rw [hs, ht, ← familySpan_union] at hdim
  have hcard := Finset.card_union_add_card_inter s t
  have hlow := h (s ∪ t)
  omega

private theorem shrink_one [Fintype ι] [DecidableEq ι] {o : ι → Set V} (h : Good K o)
    (j : ι) : ∃ v ∈ o j, Good K (fun i => if i = j then {v} else o i) := by
  classical
  let T : Finset (Finset ι) := Finset.univ.filter fun s =>
    j ∉ s ∧ finrank K (familySpan K o s) = s.card
  let U := T.biUnion id
  have closure (B : Finset (Finset ι))
      (hb : ∀ s ∈ B, j ∉ s ∧ finrank K (familySpan K o s) = s.card) :
      j ∉ B.biUnion id ∧ finrank K (familySpan K o (B.biUnion id)) = (B.biUnion id).card := by
    induction B using Finset.induction_on with
    | empty =>
      rw [Finset.biUnion_empty, familySpan_empty]
      simp
    | @insert s B hs ih =>
      have ha := hb s (Finset.mem_insert_self ..)
      have hu := ih (fun b hmem => hb b (Finset.mem_insert_of_mem hmem))
      rw [Finset.biUnion_insert]
      exact ⟨fun hj => (Finset.mem_union.mp hj).elim ha.1 hu.1, tight_union h ha.2 hu.2⟩
  obtain ⟨hju, htu⟩ := closure T (fun s hs => (Finset.mem_filter.mp hs).2)
  change j ∉ U at hju
  change finrank K (familySpan K o U) = U.card at htu
  have maximal {s : Finset ι} (hs : j ∉ s) (ht : finrank K (familySpan K o s) = s.card) :
      s ⊆ U := fun i hi => Finset.mem_biUnion.mpr
        ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, ht⟩, hi⟩
  have hex : ∃ v ∈ o j, v ∉ familySpan K o U := by
    by_contra! hn
    have hle : span K (o j) ≤ familySpan K o U := span_le.mpr hn
    have hbound := h (insert j U)
    rw [familySpan_insert, sup_eq_right.mpr hle, Finset.card_insert_of_notMem hju] at hbound
    omega
  obtain ⟨v, hv, hnot⟩ := hex
  refine ⟨v, hv, fun s => ?_⟩
  let o' : ι → Set V := fun i => if i = j then {v} else o i
  have unchanged {t : Finset ι} (ht : j ∉ t) : familySpan K o' t = familySpan K o t := by
    apply familySpan_congr
    intro i hi
    have hij : i ≠ j := fun he => ht (he ▸ hi)
    simp [o', hij]
  change s.card ≤ finrank K (familySpan K o' s)
  by_cases hjs : j ∈ s
  · let t := s.erase j
    have hjt : j ∉ t := Finset.notMem_erase _ _
    have hst : insert j t = s := Finset.insert_erase hjs
    rw [← hst, Finset.card_insert_of_notMem hjt, familySpan_insert, unchanged hjt]
    have he : o' j = {v} := by simp [o']
    rw [he, sup_comm]
    by_cases ht : finrank K (familySpan K o t) = t.card
    · have hvout : v ∉ familySpan K o t := fun hv' =>
        hnot (familySpan_mono o (maximal hjt ht) hv')
      rw [Submodule.finrank_sup_span_singleton hvout, ht]
    · have hle : familySpan K o t ≤ familySpan K o t ⊔ span K {v} := le_sup_left
      have hlo := h t
      have hsup := Submodule.finrank_mono hle
      omega
  · rw [unchanged hjs]
    exact h s

end LinearHall

open Module Submodule LinearHall

/-- Linear Hall (Rado) for a finite family of sets of vectors in finite dimension. -/
theorem linearHall {K V ι : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype ι] (options : ι → Set V)
    (rank_condition : ∀ s : Finset ι,
      s.card ≤ finrank K (span K (⋃ i ∈ (s : Set ι), options i))) :
    ∃ f : ι → V, (∀ i, f i ∈ options i) ∧ LinearIndependent K f := by
  classical
  have progressively (s : Finset ι) :
      ∃ f : ι → V, (∀ i ∈ s, f i ∈ options i) ∧
        Good K (fun i => if i ∈ s then {f i} else options i) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 0, by simp, ?_⟩
      have he : (fun i : ι => if i ∈ (∅ : Finset ι) then {(0 : V)} else options i) = options := by
        funext i; simp
      rw [he]
      exact rank_condition
    | @insert j s hjs ih =>
      obtain ⟨f, hf, hgood⟩ := ih
      obtain ⟨v, hv, hg⟩ := LinearHall.shrink_one hgood j
      rw [if_neg hjs] at hv
      let g := Function.update f j v
      refine ⟨g, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hmem
        · simpa [g] using hv
        · have hij : i ≠ j := fun he => hjs (he ▸ hmem)
          simpa [g, hij] using hf i hmem
      · convert hg using 1
        funext i
        by_cases hij : i = j
        · subst i; simp [g]
        · simp [hij, g]
  obtain ⟨f, hf, hg⟩ := progressively Finset.univ
  refine ⟨f, fun i => hf i (Finset.mem_univ i), ?_⟩
  apply linearIndependent_iff_card_le_finrank_span.mpr
  have he : (fun i : ι => if i ∈ (Finset.univ : Finset ι) then {f i} else options i) =
      (fun i => {f i}) := by funext i; simp
  rw [he] at hg
  have hspan : familySpan K (fun i => {f i}) Finset.univ = span K (Set.range f) := by
    unfold familySpan
    rw [Finset.coe_univ, Set.biUnion_univ, Set.iUnion_singleton_eq_range]
  have hlast := hg Finset.univ
  rw [hspan, Finset.card_univ] at hlast
  exact hlast

end MO341854

namespace MO341854.Rectangular

open OMA.S_mo_341854

private theorem idx_card (k : ℕ) : Fintype.card (Idx k) = 1 + k * (k+1) / 2 := by
  classical
  have hpair : Fintype.card (Edge k) = k.choose 2 := by
    rw [Fintype.card_subtype]
    simpa using Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin k)))
  change Fintype.card (Unit ⊕ Fin k ⊕ Edge k) = _
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, hpair]
  have h := Nat.choose_succ_succ' k 1
  rw [Nat.choose_one_right, Nat.choose_two_right (k+1)] at h
  simpa [Nat.mul_comm] using h.symm

private noncomputable def proj {n : ℕ} (Q : Mat n) (x y : Vec n) : Mat n :=
  (pair Q y x)⁻¹ • Matrix.vecMulVec x (Matrix.vecMul y Q.adjugate)

private theorem proj_mul {n : ℕ} (Q : Mat n) (x y u z : Vec n) :
    proj Q x y * proj Q u z =
      ((pair Q y x)⁻¹ * (pair Q z u)⁻¹ * pair Q y u) •
        (Matrix.vecMulVec x z * Q.adjugate) := by
  rw [proj, proj, Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec,
    Matrix.vecMulVec_smul, Matrix.vecMulVec_mul, smul_smul, smul_smul, pair]
  rfl

private theorem proj_idem {n : ℕ} (Q : Mat n) (x y : Vec n) (hx : pair Q y x ≠ 0) :
    proj Q x y * proj Q x y = proj Q x y := by
  rw [proj_mul, Matrix.vecMulVec_mul, proj]
  congr 1
  field_simp

private def reflect {n : ℕ} (P : Mat n) : Mat n := 1 - (2 : ℂ) • P

private theorem reflect_square {n : ℕ} (P : Mat n) (h : P * P = P) :
    reflect P * reflect P = 1 := by
  simp only [reflect, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    h, smul_smul]
  module

private theorem reflect_span {n k : ℕ} (P : Fin k → Mat n) (o : Edge k → Bool) :
    Submodule.span ℂ (Set.range (products P o)) ≤
      Submodule.span ℂ (Set.range (products (fun i => reflect (P i)) o)) := by
  let T := Submodule.span ℂ (Set.range (products (fun i => reflect (P i)) o))
  have hcol (i : Idx k) : products (fun i => reflect (P i)) o i ∈ T :=
    Submodule.subset_span ⟨i, rfl⟩
  have h1 : (1 : Mat n) ∈ T := hcol (.inl ())
  have hr (i : Fin k) : reflect (P i) ∈ T := hcol (.inr (.inl i))
  have hp (i : Fin k) : P i ∈ T := by
    apply (T.smul_mem_iff (show (2 : ℂ) ≠ 0 by norm_num)).mp
    simpa [reflect] using T.sub_mem h1 (hr i)
  have hprod (i j : Fin k) (hij : reflect (P i) * reflect (P j) ∈ T) : P i * P j ∈ T := by
    apply (T.smul_mem_iff (show (4 : ℂ) ≠ 0 by norm_num)).mp
    have hh := T.add_mem (T.sub_mem (T.sub_mem hij (hr i)) (hr j)) h1
    convert hh using 1
    simp only [reflect, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
      smul_smul]
    module
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  rcases i with _ | i | e
  · exact h1
  · exact hp i
  · have he := hcol (.inr (.inr e))
    cases ho : o e <;> simp only [products, ho, Bool.false_eq_true, if_false, if_true] at he ⊢ <;>
      exact hprod _ _ he

/-- Independent representatives of the rank-one orientation choices give involutory generators. -/
theorem involutions_of_representatives {n k : ℕ} (h : n ^ 2 = 1 + k * (k+1) / 2)
    (v w : Fin k → Vec n) (Q : Mat n) (hQ : Q.det ≠ 0)
    (hp : ∀ i j, pair Q (w i) (v j) ≠ 0)
    (f : Idx k → Mat n) (hf : ∀ a, f a ∈ options v w Q a) (hli : LinearIndependent ℂ f) :
    ∃ (M : Fin k → Mat n) (o : Edge k → Bool), (∀ i, M i * M i = 1) ∧
      LinearIndependent ℂ (products M o) ∧ Submodule.span ℂ (Set.range (products M o)) = ⊤ := by
  classical
  have hc : Fintype.card (Idx k) = Module.finrank ℂ (Mat n) := by
    rw [idx_card, ← h, Module.finrank_matrix]
    simp [pow_two]
  let P (i : Fin k) := proj Q (v i) (w i)
  let o (e : Edge k) : Bool := decide (f (.inr (.inr e)) = Matrix.vecMulVec (v e.1.1) (w e.1.2))
  let T := Submodule.span ℂ (Set.range (products P o))
  have hcol (i : Idx k) : products P o i ∈ T := Submodule.subset_span ⟨i, rfl⟩
  have h1 : (1 : Mat n) ∈ T := hcol (.inl ())
  have hprod {i j : Fin k} (hij : P i * P j ∈ T) : Matrix.vecMulVec (v i) (w j) * Q.adjugate ∈ T := by
    change proj Q (v i) (w i) * proj Q (v j) (w j) ∈ T at hij
    rw [proj_mul] at hij
    exact (T.smul_mem_iff (mul_ne_zero (mul_ne_zero (inv_ne_zero (hp i i)) (inv_ne_zero (hp j j))) (hp i j))).mp hij
  have hfadj (a : Idx k) : f a * Q.adjugate ∈ T := by
    rcases a with u | i | e
    · have he : f (.inl u) = Q := by simpa [options] using hf (.inl u)
      rw [he, Matrix.mul_adjugate]
      exact T.smul_mem _ h1
    · have he : f (.inr (.inl i)) = Matrix.vecMulVec (v i) (w i) := by
        simpa [options] using hf (.inr (.inl i))
      rw [he, Matrix.vecMulVec_mul]
      exact (T.smul_mem_iff (inv_ne_zero (hp i i))).mp (hcol (.inr (.inl i)))
    · have he := hf (.inr (.inr e))
      change _ = _ ∨ _ = _ at he
      by_cases hforward : f (.inr (.inr e)) = Matrix.vecMulVec (v e.1.1) (w e.1.2)
      · rw [hforward]
        apply hprod
        simpa [products, o, hforward] using hcol (.inr (.inr e))
      · rw [he.resolve_left hforward]
        apply hprod
        simpa [products, o, hforward] using hcol (.inr (.inr e))
  have hspan := hli.span_eq_top_of_card_eq_finrank' hc
  have maps (X : Mat n) : X * Q.adjugate ∈ T := by
    have hx : X ∈ Submodule.span ℂ (Set.range f) := by rw [hspan]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨a, rfl⟩ := hx; exact hfadj a
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact T.add_mem hx hy
    | smul c x _ hx => rw [Matrix.smul_mul]; exact T.smul_mem c hx
  have htop : ⊤ ≤ T := by
    intro X _
    have hh := maps (X * Q)
    rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, mul_one] at hh
    exact (T.smul_mem_iff hQ).mp hh
  have ht := htop.trans (reflect_span P o)
  refine ⟨fun i => reflect (P i), o, fun i => reflect_square _ (proj_idem _ _ _ (hp i i)), ?_, top_le_iff.mp ht⟩
  exact linearIndependent_of_top_le_span_of_card_eq_finrank ht hc

end MO341854.Rectangular

namespace MO341854.Rectangular

open OMA.S_mo_341854

/-- Extract an independent transversal and carry it through the reflection construction. -/
theorem involutions_of_hall {n k : ℕ} (h : n ^ 2 = 1 + k * (k+1) / 2)
    (v w : Fin k → Vec n) (Q : Mat n) (hQ : Q.det ≠ 0)
    (hp : ∀ i j, pair Q (w i) (v j) ≠ 0)
    (hr : ∀ s : Finset (Idx k), s.card ≤ Module.finrank ℂ
      (Submodule.span ℂ (⋃ i ∈ (s : Set (Idx k)), options v w Q i))) :
    ∃ (M : Fin k → Mat n) (o : Edge k → Bool), (∀ i, M i * M i = 1) ∧
      LinearIndependent ℂ (products M o) ∧ Submodule.span ℂ (Set.range (products M o)) = ⊤ := by
  obtain ⟨f, hf, hli⟩ := linearHall (options v w Q) hr
  exact involutions_of_representatives h v w Q hQ hp f hf hli

/-- The unique one-dimensional case consists of the identity matrix alone. -/
private theorem one_dimensional :
    ∃ (M : Fin 0 → Mat 1) (o : Edge 0 → Bool), (∀ i, M i * M i = 1) ∧
      LinearIndependent ℂ (products M o) ∧ Submodule.span ℂ (Set.range (products M o)) = ⊤ := by
  let M : Fin 0 → Mat 1 := Fin.elim0
  let o : Edge 0 → Bool := fun e => e.1.1.elim0
  let S := Submodule.span ℂ (Set.range (products M o))
  have h1 : (1 : Mat 1) ∈ S := Submodule.subset_span ⟨Sum.inl (), rfl⟩
  have htop : ⊤ ≤ S := by
    intro A _
    convert S.smul_mem (A 0 0) h1 using 1
    ext i j
    fin_cases i
    fin_cases j
    simp
  refine ⟨M, o, (fun i => i.elim0), ?_, top_le_iff.mp htop⟩
  apply linearIndependent_of_top_le_span_of_card_eq_finrank htop
  simp [Idx, Module.finrank_matrix]

/-- Use one common choice of parameters for the Hall ranks and the nonzero pairings. -/
theorem solution_of_generic_parameters
    (generic : ∀ n k : ℕ, 2 ≤ n → n ^ 2 = 1 + k * (k+1) / 2 →
      ∃ (v w : Fin k → Vec n) (Q : Mat n), Q.det ≠ 0 ∧
        (∀ i j, pair Q (w i) (v j) ≠ 0) ∧
        ∀ s : Finset (Idx k), s.card ≤ Module.finrank ℂ
          (Submodule.span ℂ (⋃ i ∈ (s : Set (Idx k)), options v w Q i))) :
    type_of% @OMA.S_mo_341854.main := by
  intro n k h
  by_cases hn : 2 ≤ n
  · obtain ⟨v, w, Q, hQ, hp, hr⟩ := generic n k hn h
    exact involutions_of_hall h v w Q hQ hp hr
  · interval_cases n
    · omega
    · have hk : k = 0 := by
        by_contra! hpos
        have hprod : 1 * 2 ≤ k * (k+1) := Nat.mul_le_mul (by omega) (by omega)
        norm_num at h
        omega
      subst k
      exact one_dimensional

end MO341854.Rectangular

namespace MO341854.Generic

open OMA.S_mo_341854 MO341854.Rectangular MvPolynomial

private abbrev Param (n k : ℕ) := (Fin k × Fin n) ⊕ (Fin k × Fin n) ⊕ (Fin n × Fin n)
private abbrev Pol (n k : ℕ) := MvPolynomial (Param n k) ℂ

private def left {n k : ℕ} {R : Type} (t : Param n k → R) (i : Fin k) (a : Fin n) : R := t (.inl (i,a))
private def right {n k : ℕ} {R : Type} (t : Param n k → R) (i : Fin k) (a : Fin n) : R := t (.inr (.inl (i,a)))
private def base {n k : ℕ} {R : Type} (t : Param n k → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of (fun a b => t (.inr (.inr (a,b))))
private def params {n k : ℕ} (v w : Fin k → Vec n) (Q : Mat n) : Param n k → ℂ
  | .inl (i,a) => v i a
  | .inr (.inl (i,a)) => w i a
  | .inr (.inr (a,b)) => Q a b

private noncomputable def pcol {n k : ℕ} : Idx k → Bool → Matrix (Fin n) (Fin n) (Pol n k)
  | .inl _, _ => base X
  | .inr (.inl i), _ => Matrix.vecMulVec (left X i) (right X i)
  | .inr (.inr e), true => Matrix.vecMulVec (left X e.1.1) (right X e.1.2)
  | .inr (.inr e), false => Matrix.vecMulVec (left X e.1.2) (right X e.1.1)

private theorem eval_col {n k : ℕ} (t : Param n k → ℂ) (i : Idx k) (b : Bool) (a c : Fin n) :
    eval t (pcol i b a c) = column (left t) (right t) (base t) i b a c := by
  rcases i with u | i | e <;> cases b <;> simp [pcol, column, base, Matrix.vecMulVec_apply, left, right]

private noncomputable def pmat {n k : ℕ} (s : Finset (Idx k)) (src : s → s) (o : s → Bool)
    (cell : s ↪ Fin n × Fin n) : Matrix s s (Pol n k) :=
  Matrix.of (fun i j => pcol (src j).1 (o j) (cell i).1 (cell i).2)

private noncomputable def minorMatrix {n k : ℕ} (s : Finset (Idx k)) (src : s → s) (o : s → Bool)
    (cell : s ↪ Fin n × Fin n) (v w : Fin k → Vec n) (Q : Mat n) : Matrix s s ℂ :=
  Matrix.of (fun i j => column v w Q (src j).1 (o j) (cell i).1 (cell i).2)

private theorem eval_mat {n k : ℕ} (s : Finset (Idx k)) (src : s → s) (o : s → Bool)
    (cell : s ↪ Fin n × Fin n) (t : Param n k → ℂ) :
    eval t (pmat s src o cell).det = (minorMatrix s src o cell (left t) (right t) (base t)).det := by
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  exact eval_col t _ _ _ _

private theorem rank_from_minor {n k : ℕ} (s : Finset (Idx k)) (src : s → s) (o : s → Bool)
    (cell : s ↪ Fin n × Fin n) (v w : Fin k → Vec n) (Q : Mat n)
    (h : (minorMatrix s src o cell v w Q).det ≠ 0) :
    s.card ≤ Module.finrank ℂ (Submodule.span ℂ (⋃ i ∈ (s : Set (Idx k)), Rectangular.options v w Q i)) := by
  let f (j : s) := column v w Q (src j).1 (o j)
  let proj : Mat n →ₗ[ℂ] (s → ℂ) :=
    { toFun := fun A i => A (cell i).1 (cell i).2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : LinearIndependent ℂ f := LinearIndependent.of_comp proj
    (Matrix.linearIndependent_cols_of_det_ne_zero h)
  have hsub : Submodule.span ℂ (Set.range f) ≤
      Submodule.span ℂ (⋃ i ∈ (s : Set (Idx k)), Rectangular.options v w Q i) := by
    apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    exact Set.mem_iUnion.mpr ⟨(src j).1, Set.mem_iUnion.mpr ⟨(src j).2, column_mem _ _ _ _ _⟩⟩
  simpa [finrank_span_eq_card hi] using Submodule.finrank_mono hsub

private noncomputable def ppair {n k : ℕ} (i j : Fin k) : Pol n k :=
  dotProduct (Matrix.vecMul (right X i) (base (n:=n) (k:=k) X).adjugate) (left X j)

private theorem eval_base {n k : ℕ} (t : Param n k → ℂ) :
    (eval t).mapMatrix (base X) = base t := by
  ext a b
  exact eval_X _

private theorem eval_pair {n k : ℕ} (t : Param n k → ℂ) (i j : Fin k) :
    eval t (ppair (n:=n) i j) = pair (base t) (right t i) (left t j) := by
  have ha := (eval t).map_adjugate (base (n:=n) (k:=k) X)
  rw [eval_base] at ha
  have hentry (a b : Fin n) := congrArg (fun M : Mat n => M a b) ha
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at hentry
  simp [ppair, pair, Matrix.vecMul, dotProduct, hentry, right, left]

private theorem specialize_one {n k : ℕ} (s : Finset (Idx k)) (src : s → s) (o : s → Bool)
    (cell : s ↪ Fin n × Fin n) (v w : Fin k → Vec n) (Q : Mat n)
    (h : ∀ x : s, column v w Q (src x).1 (o x) = Matrix.single (cell x).1 (cell x).2 (1 : ℂ)) :
    minorMatrix s src o cell v w Q = 1 := by
  classical
  ext i j
  change column v w Q (src j).1 (o j) (cell i).1 (cell i).2 = _
  rw [h]
  by_cases he : i = j
  · subst j; simp
  · have hne : ¬ ((cell j).1 = (cell i).1 ∧ (cell j).2 = (cell i).2) := fun hh =>
      he (cell.injective (Prod.ext hh.1 hh.2)).symm
    simp [Matrix.single, hne, he]

private theorem avoid_zero {σ ι : Type} [Fintype ι] (p : ι → MvPolynomial σ ℂ)
    (hp : ∀ i, p i ≠ 0) : ∃ x : σ → ℂ, ∀ i, eval x (p i) ≠ 0 := by
  classical
  have hprod : ∏ i, p i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hp i)
  by_contra! bad
  apply hprod
  apply MvPolynomial.funext
  intro x
  obtain ⟨i, hi⟩ := bad x
  simp only [map_prod, map_zero]
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi

/-- One specialization meets all the local minor tests and the nondegeneracy conditions. -/
theorem parameters_of_local {n k : ℕ} (hn : 2 ≤ n)
    (witness : ∀ s : Finset (Idx k), ∃ (v w : Fin k → Vec n) (Q : Mat n)
      (cell : s ↪ Fin n × Fin n) (src : s → s) (o : s → Bool),
      ∀ x : s, column v w Q (src x).1 (o x) = Matrix.single (cell x).1 (cell x).2 (1 : ℂ)) :
    ∃ (v w : Fin k → Vec n) (Q : Mat n), Q.det ≠ 0 ∧
      (∀ i j, pair Q (w i) (v j) ≠ 0) ∧ ∀ s : Finset (Idx k),
      s.card ≤ Module.finrank ℂ (Submodule.span ℂ (⋃ i ∈ (s : Set (Idx k)), Rectangular.options v w Q i)) := by
  classical
  choose v w Q cell src o h using witness
  let test : Unit ⊕ (Fin k × Fin k) ⊕ Finset (Idx k) → Pol n k
    | .inl _ => (base (n:=n) (k:=k) X).det
    | .inr (.inl ij) => ppair ij.1 ij.2
    | .inr (.inr s) => (pmat s (src s) (o s) (cell s)).det
  have ht : ∀ u, test u ≠ 0 := by
    rintro (u | ⟨i,j⟩ | s) hz
    · let t := params (n:=n) (k:=k) (fun _ => 0) (fun _ => 0) 1
      have hh := congrArg (eval t) hz
      change eval t (base (n:=n) (k:=k) X).det = _ at hh
      rw [RingHom.map_det, eval_base] at hh
      change (1 : Mat n).det = eval t 0 at hh
      simp at hh
    · let t := params (n:=n) (k:=k) (fun _ _ => 1) (fun _ _ => 1) 1
      have hh := congrArg (eval t) hz
      change eval t (ppair (n:=n) i j) = _ at hh
      rw [eval_pair] at hh
      change pair (1 : Mat n) (fun _ => 1) (fun _ => 1) = eval t 0 at hh
      have hne : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      apply hne
      simpa [pair, dotProduct] using hh
    · let t := params (v s) (w s) (Q s)
      have hh := congrArg (eval t) hz
      change eval t (pmat s (src s) (o s) (cell s)).det = _ at hh
      rw [eval_mat] at hh
      change (minorMatrix s (src s) (o s) (cell s) (v s) (w s) (Q s)).det = eval t 0 at hh
      rw [specialize_one _ _ _ _ _ _ _ (h s), Matrix.det_one, map_zero] at hh
      exact one_ne_zero hh
  obtain ⟨t, htest⟩ := avoid_zero test ht
  refine ⟨left t, right t, base t, ?_, ?_, ?_⟩
  · have hh := htest (.inl ())
    change eval t (base (n:=n) (k:=k) X).det ≠ 0 at hh
    rwa [RingHom.map_det, eval_base] at hh
  · intro i j
    exact (eval_pair t i j) ▸ htest (.inr (.inl (i,j)))
  · intro s
    apply rank_from_minor s (src s) (o s) (cell s)
    rw [← eval_mat]
    exact htest (.inr (.inr s))

end MO341854.Generic

theorem OMA.solution : type_of% @OMA.S_mo_341854.main := by
  apply MO341854.Rectangular.solution_of_generic_parameters
  intro n k hn hsize
  exact MO341854.Generic.parameters_of_local hn (MO341854.Local.exists_local_witness hn hsize)
