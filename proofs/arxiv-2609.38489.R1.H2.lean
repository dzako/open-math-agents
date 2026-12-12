import OMAReductions.R_arxiv_2609_38489_R1

/-!
Explicit Lean verification of the lower bound in Proposition 3.4 of
Fedor Karpelevitch, arXiv:2609.38489.

Source of the split data: Fedor Karpelevitch, Reproduction materials for
certified exact bounds in two-defective quantitative group testing, version 1.0.0.
https://doi.org/10.5281/zenodo.23006289
Copyright (c) 2026 Fedor Karpelevitch, to the extent copyright or related rights apply.
Original evidence licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The sb-192-136-k10 tree and smaller sb trees are transformed into a shared
proof graph. Component order follows the parent. Terminal star embeddings
are expanded to individual tests so every branch ends with at most one edge.

In each integer the four bytes from low to high give the selected sizes
of the two shores, followed by their unselected sizes. Each application of
grow checks its three children by definitional equality.
-/

open Finset OMA.S_arxiv_2609_38489

namespace GroupSearch

private abbrev R := List (ℕ × ℕ)

private def addR (a b : ℕ) (L : R) : R :=
  if a = 0 ∨ b = 0 then L else if b ≤ a then (a,b)::L else (b,a)::L

variable {n : ℕ}

private def across (A B p : Finset (Fin n)) : Prop :=
  ∃ x ∈ A, ∃ y ∈ B, p = {x,y}

private def fits : R → Finset (Fin n) → (Finset (Fin n) → Prop) → Prop
  | [], _, E => ∀ p, ¬ E p
  | (a,b)::L, V, E =>
    ∃ A B : Finset (Fin n), A ⊆ V ∧ B ⊆ V ∧ Disjoint A B ∧ A.card = a ∧ B.card = b ∧
      fits L (V \ (A ∪ B)) (fun p => E p ∧ ¬ across A B p)

private theorem shrink {L : R} {W V : Finset (Fin n)} {D E : Finset (Fin n) → Prop}
    (h : fits L W D) (sub : W ⊆ V) (incl : ∀ p, E p → D p) : fits L V E := by
  induction L generalizing W V D E with
  | nil => exact fun p hp => h p (incl p hp)
  | cons r L ih =>
    obtain ⟨a,b⟩ := r
    obtain ⟨A,B,u,v,d,x,y,t⟩ := h
    exact ⟨A,B,u.trans sub,v.trans sub,d,x,y,ih t (sdiff_subset_sdiff sub (Subset.refl _))
      (fun p h => ⟨incl p h.1,h.2⟩)⟩

private theorem joinR {L : R} {V A B : Finset (Fin n)} {E : Finset (Fin n) → Prop}
    (u : A ⊆ V) (v : B ⊆ V) (d : Disjoint A B)
    (h : fits L (V \ (A ∪ B)) (fun p => E p ∧ ¬ across A B p)) :
    fits (addR A.card B.card L) V E := by
  unfold addR
  split
  · rename_i e
    refine shrink h sdiff_subset (fun p hp => ⟨hp,?_⟩)
    rintro ⟨x,hx,y,hy,_⟩
    rcases e with e|e
    · simp [card_eq_zero.mp e] at hx
    · simp [card_eq_zero.mp e] at hy
  split
  · exact ⟨A,B,u,v,d,rfl,rfl,h⟩
  · refine ⟨B,A,v,u,d.symm,rfl,rfl,?_⟩
    rw [union_comm B A]
    refine shrink h (Subset.refl _) (fun p hp => ⟨hp.1,?_⟩)
    rintro ⟨x,hx,y,hy,rfl⟩
    exact hp.2 ⟨y,hy,x,hx,pair_comm _ _⟩

private theorem pairhit {x y : Fin n} (h : x ≠ y) (t : Finset (Fin n)) :
    (({x,y} : Finset (Fin n)) ∩ t).card =
      (if x ∈ t then 1 else 0) + (if y ∈ t then 1 else 0) := by
  by_cases a : x ∈ t <;> by_cases b : y ∈ t <;>
    simp [insert_inter_of_mem,insert_inter_of_notMem,a,b,h]


private theorem pick {a : ℕ} (V : Finset (Fin n)) (h : a ≤ V.card) :
    ∃ T ⊆ V, T.card = a := by
  obtain ⟨T,ht⟩ := card_pos.mp (show 0 < (V.powersetCard a).card by
    rw [card_powersetCard]
    exact Nat.choose_pos h)
  exact ⟨T,mem_powersetCard.mp ht⟩

private def ax (z : ℕ) := z % 256
private def bx (z : ℕ) := z / 256 % 256
private def ay (z : ℕ) := z / 65536 % 256
private def byy (z : ℕ) := z / 16777216

private def parent : List ℕ → R
  | [] => []
  | z::l => (ax z + ay z, bx z + byy z)::parent l

private def yes : List ℕ → R
  | [] => []
  | z::l => addR (ax z) (bx z) (yes l)

private def no : List ℕ → R
  | [] => []
  | z::l => addR (ay z) (byy z) (no l)

private def mid : List ℕ → R
  | [] => []
  | z::l => addR (ax z) (byy z) (addR (ay z) (bx z) (mid l))

private theorem zones {A B I J t : Finset (Fin n)}
    (d : Disjoint A B) (a : ∀ x ∈ A, x ∈ t ↔ x ∈ I)
    (b : ∀ y ∈ B, y ∈ t ↔ y ∈ J) (p : Finset (Fin n)) (e : across A B p) :
    ((p ∩ t).card = 2 → across I J p) ∧
    ((p ∩ t).card = 0 → across (A \ I) (B \ J) p) ∧
    ((p ∩ t).card = 1 → across I (B \ J) p ∨ across (A \ I) J p) := by
  obtain ⟨x,hx,y,hy,rfl⟩ := e
  have ne : x ≠ y := by rintro rfl; exact disjoint_left.mp d hx hy
  simp only [pairhit ne,a x hx,b y hy]
  by_cases l : x ∈ I <;> by_cases r : y ∈ J <;> simp [l,r]
  · exact ⟨x,l,y,r,rfl⟩
  · exact Or.inl ⟨x,l,y,mem_sdiff.mpr ⟨hy,r⟩,rfl⟩
  · exact Or.inr ⟨x,mem_sdiff.mpr ⟨hx,l⟩,y,r,rfl⟩
  · exact ⟨x,mem_sdiff.mpr ⟨hx,l⟩,y,mem_sdiff.mpr ⟨hy,r⟩,rfl⟩

private theorem realize (l : List ℕ) {V : Finset (Fin n)} {E : Finset (Fin n) → Prop}
    (h : fits (parent l) V E) :
    ∃ T : Finset (Fin n), ∀ t : Finset (Fin n), (∀ x ∈ V, x ∈ t ↔ x ∈ T) →
      fits (yes l) V (fun p => E p ∧ (p ∩ t).card = 2) ∧
      fits (mid l) V (fun p => E p ∧ (p ∩ t).card = 1) ∧
      fits (no l) V (fun p => E p ∧ (p ∩ t).card = 0) := by
  induction l generalizing V E with
  | nil => exact ⟨∅,fun _ _ => ⟨fun p e => h p e.1,fun p e => h p e.1,fun p e => h p e.1⟩⟩
  | cons z l ih =>
    rw [parent,fits] at h
    obtain ⟨A,B,u,v,d,ha,hb,r⟩ := h
    obtain ⟨I,i,ai⟩ := pick A (show ax z ≤ A.card by omega)
    obtain ⟨J,j,bj⟩ := pick B (show bx z ≤ B.card by omega)
    obtain ⟨T,ht⟩ := ih r
    let W := V \ (A ∪ B)
    refine ⟨I ∪ J ∪ (T ∩ W),?_⟩
    intro t agree
    have dd := disjoint_left.mp d
    have a (x) (hx : x ∈ A) : x ∈ t ↔ x ∈ I := by
      rw [agree x (u hx)]
      simp [W,hx,show x ∉ J from fun e => dd hx (j e)]
    have b (x) (hx : x ∈ B) : x ∈ t ↔ x ∈ J := by
      rw [agree x (v hx)]
      simp [W,hx,show x ∉ I from fun e => dd (i e) hx]
    have w (x) (hx : x ∈ W) : x ∈ t ↔ x ∈ T := by
      rw [agree x (mem_sdiff.mp hx).1]
      have m := (mem_sdiff.mp hx).2
      simp [hx,show x ∉ I from fun e => m (mem_union_left _ (i e)),
        show x ∉ J from fun e => m (mem_union_right _ (j e))]
    obtain ⟨Y,M,N⟩ := ht t w
    have ca : (A \ I).card = ay z := by rw [card_sdiff_of_subset i]; omega
    have cb : (B \ J).card = byy z := by rw [card_sdiff_of_subset j]; omega
    have p := zones d a b
    rw [yes,no,mid,← ai,← bj,← ca,← cb]
    refine ⟨?_,?_,?_⟩
    · apply joinR (i.trans u) (j.trans v) (d.mono i j)
      refine shrink Y (sdiff_subset_sdiff (Subset.refl _) (union_subset_union i j)) ?_
      exact fun q e => ⟨⟨e.1.1,fun f => e.2 ((p q f).1 e.1.2)⟩,e.1.2⟩
    · apply joinR (i.trans u) (sdiff_subset.trans v) (d.mono i sdiff_subset)
      apply joinR _ _ (d.mono sdiff_subset j)
      · refine shrink M ?_ ?_
        · intro x hx
          simp only [mem_sdiff,mem_union] at *
          grind
        · intro q e
          refine ⟨⟨e.1.1.1,fun f => ?_⟩,e.1.1.2⟩
          exact (p q f).2.2 e.1.1.2 |>.elim e.1.2 e.2
      · intro x hx
        simp only [mem_sdiff,mem_union] at *
        grind
      · intro x hx
        simp only [mem_sdiff,mem_union] at *
        grind
    · apply joinR (sdiff_subset.trans u) (sdiff_subset.trans v) (d.mono sdiff_subset sdiff_subset)
      refine shrink N (sdiff_subset_sdiff (Subset.refl _) (union_subset_union sdiff_subset sdiff_subset)) ?_
      exact fun q e => ⟨⟨e.1.1,fun f => e.2 ((p q f).2.1 e.1.2)⟩,e.1.2⟩


private def Wins (k : ℕ) (l : R) : Prop :=
  ∀ {n : ℕ} (V : Finset (Fin n)) (E : Finset (Finset (Fin n))),
    fits l V (fun p => p ∈ E) → searchable n k E

private theorem grow {k : ℕ} (l : List ℕ)
    (y : Wins k (yes l)) (m : Wins k (mid l)) (z : Wins k (no l)) :
    Wins (k+1) (parent l) := by
  intro n V E h
  obtain ⟨T,ht⟩ := realize l h
  obtain ⟨Y,M,N⟩ := ht T (fun _ _ => Iff.rfl)
  rw [searchable]
  refine ⟨T,?_⟩
  intro a
  fin_cases a
  · exact z V _ (shrink N (Subset.refl _) (fun _ e => mem_filter.mp e))
  · exact m V _ (shrink M (Subset.refl _) (fun _ e => mem_filter.mp e))
  · exact y V _ (shrink Y (Subset.refl _) (fun _ e => mem_filter.mp e))

private theorem tiny (k : ℕ) (E : Finset (Finset (Fin n))) (h : E.card ≤ 1) : searchable n k E := by
  induction k generalizing E with
  | zero => rwa [searchable]
  | succ k ih =>
    rw [searchable]
    exact ⟨∅,fun _ => ih _ ((card_filter_le _ _).trans h)⟩

private theorem blank {k : ℕ} : Wins k [] := by
  intro n V E h
  apply tiny
  exact card_le_one.mpr fun p hp => False.elim (h p hp)

private theorem one {k : ℕ} : Wins k [(1,1)] := by
  intro n V E h
  obtain ⟨A,B,_,_,_,ha,hb,z⟩ := h
  obtain ⟨x,rfl⟩ := card_eq_one.mp ha
  obtain ⟨y,rfl⟩ := card_eq_one.mp hb
  have eq (p) (hp : p ∈ E) : p = {x,y} := by
    have e : across {x} {y} p := by_contra fun m => z p ⟨hp,m⟩
    simpa [across] using e
  exact tiny k E (card_le_one.mpr fun p hp q hq => (eq p hp).trans (eq q hq).symm)
private theorem g0 : Wins 1 [(2,1)] := grow (k := 0) [16842753] blank one one
private theorem g1 : Wins 2 [(2,1)] := grow (k := 1) [16908288] blank blank g0
private theorem g2 : Wins 1 [(1,1),(2,1)] := grow (k := 0) [257,16842753] one one one
private theorem g3 : Wins 1 [(1,1),(1,1),(1,1)] := grow (k := 0) [16842752,16777217,257] one one one
private theorem g4 : Wins 2 [(2,2),(3,1)] := grow (k := 1) [16843009,65794] g2 g3 one
private theorem g5 : Wins 2 [(3,2)] := grow (k := 1) [16908545] one g2 g0
private theorem g6 : Wins 3 [(5,3)] := grow (k := 2) [33751298] g1 g4 g5
private theorem g7 : Wins 3 [(5,2),(3,3)] := grow (k := 2) [33751042,16777731] g5 g4 g5
private theorem g8 : Wins 3 [(3,2)] := grow (k := 2) [515] g5 blank blank
private theorem g9 : Wins 4 [(8,5)] := grow (k := 3) [33751813] g6 g7 g8
private theorem g10 : Wins 5 [(8,5)] := grow (k := 4) [1288] g9 blank blank
private theorem g11 : Wins 1 [(1,1),(1,1)] := grow (k := 0) [16842752,257] one blank one
private theorem g12 : Wins 2 [(2,2)] := grow (k := 1) [16843009] one g11 one
private theorem g13 : Wins 3 [(2,2),(4,2)] := grow (k := 2) [514,33751041] g12 g1 g5
private theorem g14 : Wins 1 [(2,1),(1,1)] := grow (k := 0) [16842753,257] one one one
private theorem g15 : Wins 2 [(3,1),(2,1),(2,2)] := grow (k := 1) [65794,16908288,16843009] g14 g3 g14
private theorem g16 : Wins 2 [(1,1),(3,2)] := grow (k := 1) [257,16908545] g11 g2 g0
private theorem g17 : Wins 3 [(4,3),(5,2)] := grow (k := 2) [16843267,33751042] g5 g15 g16
private theorem g18 : Wins 4 [(2,2),(9,5)] := grow (k := 3) [514,50659844] g13 g17 g6
private theorem g19 : Wins 2 [(2,2),(3,1),(2,1)] := grow (k := 1) [16843009,65794,16908288] g2 g3 g2
private theorem g20 : Wins 2 [(3,2),(1,1)] := grow (k := 1) [16908545,257] g11 g2 g0
private theorem g21 : Wins 3 [(5,2),(4,3)] := grow (k := 2) [33751042,16843267] g5 g19 g20
private theorem g22 : Wins 2 [(2,1),(3,1)] := grow (k := 1) [258,16908289] g0 one g0
private theorem g23 : Wins 3 [(2,1),(4,2),(3,1)] := grow (k := 2) [258,33751041,259] g22 g1 g5
private theorem g24 : Wins 2 [(3,1),(2,1)] := grow (k := 1) [16908289,258] g0 one g0
private theorem g25 : Wins 2 [(3,1),(4,1)] := grow (k := 1) [65794,16908290] g0 g2 g0
private theorem g26 : Wins 2 [(4,1)] := grow (k := 1) [16908290] blank g0 g0
private theorem g27 : Wins 3 [(7,2),(2,1)] := grow (k := 2) [17039619,258] g24 g25 g26
private theorem g28 : Wins 4 [(6,2),(7,2),(5,5)] := grow (k := 3) [66053,34013184,33620740] g21 g23 g27
private theorem g29 : Wins 2 [(3,1),(2,1),(2,1)] := grow (k := 1) [65794,16908288,131328] g0 g2 g0
private theorem g30 : Wins 3 [(4,3),(4,2)] := grow (k := 2) [16843267,33751041] g5 g29 g16
private theorem g31 : Wins 2 [(3,2),(2,1)] := grow (k := 1) [16908545,258] g2 g2 g0
private theorem g32 : Wins 3 [(4,4)] := grow (k := 2) [50462978] g1 g31 g5
private theorem g33 : Wins 4 [(7,6)] := grow (k := 3) [67371523] g8 g30 g32
private theorem g34 : Wins 5 [(9,8),(14,5)] := grow (k := 4) [101122562,328969] g18 g28 g33
private theorem g35 : Wins 2 [(3,1)] := grow (k := 1) [16908289] blank one g0
private theorem g36 : Wins 2 [(3,1),(1,1)] := grow (k := 1) [16908289,257] one one g0
private theorem g37 : Wins 3 [(4,2)] := grow (k := 2) [16843011] g35 g36 one
private theorem g38 : Wins 4 [(9,5)] := grow (k := 3) [50659844] g37 g17 g6
private theorem g39 : Wins 2 [(2,1),(1,1)] := grow (k := 1) [16908288,257] one blank g0
private theorem g40 : Wins 3 [(5,3),(1,1)] := grow (k := 2) [33751298,257] g39 g4 g5
private theorem g41 : Wins 2 [(4,1),(1,1),(3,1)] := grow (k := 1) [16908290,16842752,65794] g0 g14 g14
private theorem g42 : Wins 2 [(1,1),(2,1),(3,1),(2,1),(1,1)] := grow (k := 1) [16842752,16908288,65794,131328,257] g14 g2 g2
private theorem g43 : Wins 3 [(5,1),(4,3),(4,1),(4,1)] := grow (k := 2) [65796,33751297,16908290,65795] g41 g42 g31
private theorem g44 : Wins 2 [(4,1),(2,1)] := grow (k := 1) [16908290,258] g0 g0 g0
private theorem g45 : Wins 3 [(4,1),(4,4)] := grow (k := 2) [260,50462978] g44 g31 g5
private theorem g46 : Wins 4 [(9,4),(5,5)] := grow (k := 3) [17040133,67371265] g40 g43 g45
private theorem g47 : Wins 3 [(5,2)] := grow (k := 2) [16908547] g35 g24 g1
private theorem g48 : Wins 4 [(5,4)] := grow (k := 3) [33554949] g47 g47 blank
private theorem g49 : Wins 5 [(14,9)] := grow (k := 4) [67437833] g38 g46 g48
private theorem g50 : Wins 6 [(22,14)] := grow (k := 5) [151913736] g10 g34 g49
private theorem g51 : Wins 7 [(22,14)] := grow (k := 6) [236322816] blank blank g50
private theorem g52 : Wins 4 [(4,2)] := grow (k := 3) [33554436] blank g37 blank
private theorem g53 : Wins 3 [(5,2),(5,2)] := grow (k := 2) [33751042,16908547] g35 g19 g31
private theorem g54 : Wins 4 [(10,4)] := grow (k := 3) [33882629] g47 g53 g47
private theorem g55 : Wins 5 [(4,2),(10,4)] := grow (k := 4) [516,67764224] g52 blank g54
private theorem g56 : Wins 2 [(3,2),(2,1),(1,1)] := grow (k := 1) [16908545,258,16842752] g2 g2 g14
private theorem g57 : Wins 2 [(2,1),(2,2),(3,1)] := grow (k := 1) [16908288,16843009,65794] g2 g3 g14
private theorem g58 : Wins 3 [(4,2),(5,3),(1,1)] := grow (k := 2) [66051,33751298,257] g56 g57 g5
private theorem g59 : Wins 2 [(2,1),(1,1),(2,1),(1,1)] := grow (k := 1) [16908288,16842752,258,257] g14 blank g14
private theorem g60 : Wins 2 [(1,1),(1,1),(3,1)] := grow (k := 1) [257,16842752,16908289] one one g2
private theorem g61 : Wins 3 [(3,2),(3,1),(3,1),(4,1)] := grow (k := 2) [16843010,16842754,259,16973825] g22 g59 g60
private theorem g62 : Wins 2 [(2,2),(2,1)] := grow (k := 1) [16843009,258] g2 g11 one
private theorem g63 : Wins 3 [(4,3)] := grow (k := 2) [33685762] g1 g62 g12
private theorem g64 : Wins 4 [(7,2),(6,3),(5,4)] := grow (k := 3) [197124,66309,50594049] g58 g61 g63
private theorem g65 : Wins 2 [(2,1),(3,1),(2,1)] := grow (k := 1) [16908288,65794,131328] g0 g2 g0
private theorem g66 : Wins 3 [(3,2),(5,2)] := grow (k := 2) [33685505,16908547] g35 g65 g62
private theorem g67 : Wins 4 [(3,2),(10,4)] := grow (k := 3) [515,33882629] g66 g53 g47
private theorem g68 : Wins 5 [(10,8),(15,4)] := grow (k := 4) [33752583,67764229] g33 g64 g67
private theorem g69 : Wins 2 [(3,1),(3,1)] := grow (k := 1) [16908289,65794] g0 g11 g0
private theorem g70 : Wins 3 [(6,2)] := grow (k := 2) [16974083] g35 g69 g35
private theorem g71 : Wins 3 [(6,1)] := grow (k := 2) [17039362] blank g1 g26
private theorem g72 : Wins 4 [(6,3)] := grow (k := 3) [16777734] g70 g71 blank
private theorem g73 : Wins 3 [(2,1),(7,2)] := grow (k := 2) [258,17039619] g22 g25 g26
private theorem g74 : Wins 2 [(2,1),(4,1),(1,1)] := grow (k := 1) [258,16908290,16842752] g0 g0 g14
private theorem g75 : Wins 2 [(2,1),(2,1),(3,1),(1,1),(1,1)] := grow (k := 1) [16908288,131328,65794,16842752,257] g14 g14 g14
private theorem g76 : Wins 3 [(4,2),(4,1),(7,1),(2,2)] := grow (k := 2) [16908546,260,17039363,16843009] g74 g75 g74
private theorem g77 : Wins 2 [(2,1),(2,1)] := grow (k := 1) [16908288,258] g0 blank g0
private theorem g78 : Wins 3 [(4,4),(2,1)] := grow (k := 2) [50462978,258] g77 g31 g5
private theorem g79 : Wins 4 [(6,5),(9,3)] := grow (k := 3) [67371266,16908807] g73 g76 g78
private theorem g80 : Wins 5 [(15,8)] := grow (k := 4) [84476678] g72 g79 g38
private theorem g81 : Wins 6 [(4,2),(25,12)] := grow (k := 5) [516,135201802] g55 g68 g80
private theorem g82 : Wins 3 [(7,2)] := grow (k := 2) [17039619] g35 g25 g26
private theorem g83 : Wins 2 [(3,1),(2,2)] := grow (k := 1) [65794,16843009] g14 g3 one
private theorem g84 : Wins 3 [(7,1),(5,2)] := grow (k := 2) [196868,33751042] g26 g83 g5
private theorem g85 : Wins 3 [(5,1)] := grow (k := 2) [17039361] blank one g26
private theorem g86 : Wins 4 [(12,3)] := grow (k := 3) [17105415] g82 g84 g85
private theorem g87 : Wins 3 [(6,1),(5,3)] := grow (k := 2) [131332,33751298] g44 g57 g5
private theorem g88 : Wins 3 [(6,1),(2,2)] := grow (k := 2) [16973827,514] g12 g35 g35
private theorem g89 : Wins 4 [(12,1),(5,3),(9,2)] := grow (k := 3) [393478,773,34013186] g87 g88 g82
private theorem g90 : Wins 3 [(2,1)] := grow (k := 2) [16908288] blank blank g1
private theorem g91 : Wins 4 [(5,1),(8,2)] := grow (k := 3) [261,34013185] g85 g90 g82
private theorem g92 : Wins 5 [(17,4),(17,2)] := grow (k := 4) [17105676,34078729] g86 g89 g91
private theorem g93 : Wins 3 [(7,1)] := grow (k := 2) [17039363] blank g35 g26
private theorem g94 : Wins 3 [(7,1),(7,1)] := grow (k := 2) [17039363,196868] g26 g69 g26
private theorem g95 : Wins 4 [(14,2)] := grow (k := 3) [17236231] g93 g94 g93
private theorem g96 : Wins 4 [(2,1)] := grow (k := 3) [16908288] blank blank g90
private theorem g97 : Wins 5 [(2,1),(14,2)] := grow (k := 4) [16908288,526] g95 blank g96
private theorem g98 : Wins 3 [(2,2)] := grow (k := 2) [514] g12 blank blank
private theorem g99 : Wins 4 [(2,2)] := grow (k := 3) [33554434] blank g98 blank
private theorem g100 : Wins 4 [(9,2)] := grow (k := 3) [33751046] blank g70 g8
private theorem g101 : Wins 5 [(11,2)] := grow (k := 4) [34144258] blank g99 g100
private theorem g102 : Wins 6 [(17,4),(18,2),(25,2)] := grow (k := 5) [1041,66065,34275342] g92 g97 g101
private theorem g103 : Wins 2 [(2,1),(3,2)] := grow (k := 1) [258,16908545] g14 g2 g0
private theorem g104 : Wins 2 [(2,1),(3,1),(1,1),(2,1)] := grow (k := 1) [16908288,65794,257,131328] g14 g2 g0
private theorem g105 : Wins 2 [(3,1),(2,1),(3,1)] := grow (k := 1) [16908289,258,16842754] g0 g2 g14
private theorem g106 : Wins 3 [(5,2),(3,2),(3,1),(5,1)] := grow (k := 2) [16974082,515,16908289,16973826] g103 g104 g105
private theorem g107 : Wins 3 [(2,2),(5,3)] := grow (k := 2) [514,33751298] g62 g4 g5
private theorem g108 : Wins 4 [(7,5),(6,4)] := grow (k := 3) [33686277,50659585] g40 g106 g107
private theorem g109 : Wins 5 [(11,11)] := grow (k := 4) [84149767] g33 g108 g48
private theorem g110 : Wins 3 [(2,1),(4,2)] := grow (k := 2) [258,16843011] g22 g36 one
private theorem g111 : Wins 4 [(2,1),(9,5)] := grow (k := 3) [258,50659844] g110 g17 g6
private theorem g112 : Wins 2 [(1,1),(2,2)] := grow (k := 1) [257,16843009] g11 g11 one
private theorem g113 : Wins 3 [(5,1),(5,2)] := grow (k := 2) [65796,33751042] g26 g112 g5
private theorem g114 : Wins 2 [(2,1),(4,1)] := grow (k := 1) [258,16908290] g0 g0 g0
private theorem g115 : Wins 2 [(1,1),(1,1)] := grow (k := 1) [16842752,257] one blank one
private theorem g116 : Wins 2 [(4,1),(3,1)] := grow (k := 1) [16908290,65794] g0 g14 g0
private theorem g117 : Wins 3 [(2,1),(4,1),(5,1),(4,1)] := grow (k := 2) [258,260,17039361,16973825] g114 g115 g116
private theorem g118 : Wins 2 [(1,1),(3,1)] := grow (k := 1) [257,16908289] one one g0
private theorem g119 : Wins 3 [(4,2),(5,1),(4,1)] := grow (k := 2) [66051,16842756,16973825] g5 g74 g118
private theorem g120 : Wins 4 [(5,2),(9,1),(9,2),(5,2)] := grow (k := 3) [33816577,17104900,17039621,517] g113 g117 g119
private theorem g121 : Wins 3 [(4,2),(2,2)] := grow (k := 2) [33751041,514] g12 g1 g5
private theorem g122 : Wins 4 [(9,5),(2,2)] := grow (k := 3) [50659844,514] g121 g17 g6
private theorem g123 : Wins 5 [(11,6),(11,7)] := grow (k := 4) [84476162,33686793] g111 g120 g122
private theorem g124 : Wins 2 [(2,1),(2,2)] := grow (k := 1) [258,16843009] g14 g11 one
private theorem g125 : Wins 3 [(5,2),(3,2)] := grow (k := 2) [16908547,33685505] g35 g29 g124
private theorem g126 : Wins 4 [(7,5)] := grow (k := 3) [33686277] g6 g125 g98
private theorem g127 : Wins 4 [(7,1)] := grow (k := 3) [17235968] blank blank g93
private theorem g128 : Wins 5 [(7,6)] := grow (k := 4) [16778503] g126 g127 blank
private theorem g129 : Wins 6 [(18,17)] := grow (k := 5) [101124875] g109 g123 g128
private theorem g130 : Wins 7 [(22,19),(25,14)] := grow (k := 6) [286392836,33557529] g81 g102 g129
private theorem g131 : Wins 3 [(8,1)] := grow (k := 2) [17039364] blank g26 g26
private theorem g132 : Wins 4 [(9,1),(5,1)] := grow (k := 3) [17301505,261] g85 one g131
private theorem g133 : Wins 5 [(10,6)] := grow (k := 4) [16844041] g38 g132 one
private theorem g134 : Wins 3 [(4,4),(5,1)] := grow (k := 2) [50462978,65796] g114 g56 g5
private theorem g135 : Wins 4 [(7,6),(5,1)] := grow (k := 3) [67371523,17104896] g8 g30 g134
private theorem g136 : Wins 3 [(4,2),(5,3),(2,1)] := grow (k := 2) [66051,33751298,16908288] g31 g57 g31
private theorem g137 : Wins 2 [(3,1),(3,1),(2,1)] := grow (k := 1) [16908289,16842754,258] g0 g2 g14
private theorem g138 : Wins 2 [(1,1),(3,1),(2,1),(2,1),(1,1)] := grow (k := 1) [16842752,65794,16908288,131328,257] g14 g2 g2
private theorem g139 : Wins 2 [(3,1),(2,1),(2,1),(2,1)] := grow (k := 1) [16908289,16842753,65793,258] g2 g3 g14
private theorem g140 : Wins 3 [(4,1),(3,2),(3,1),(4,2),(3,1),(2,1)] := grow (k := 2) [65795,16777475,16973824,16908546,16908289,16908288] g137 g138 g139
private theorem g141 : Wins 2 [(3,1),(1,1),(4,1)] := grow (k := 1) [65794,16842752,16908290] g0 g2 g2
private theorem g142 : Wins 3 [(3,1),(4,3),(7,1)] := grow (k := 2) [16973824,16843267,17039363] g5 g105 g141
private theorem g143 : Wins 4 [(7,3),(6,3),(5,5),(9,1)] := grow (k := 3) [16974340,66309,67305730,17235970] g136 g140 g142
private theorem g144 : Wins 3 [(3,3),(4,2)] := grow (k := 2) [50462721,66051] g5 g24 g5
private theorem g145 : Wins 4 [(3,3),(9,5)] := grow (k := 3) [771,50659844] g144 g17 g6
private theorem g146 : Wins 5 [(10,9),(14,6)] := grow (k := 4) [50529799,84476165] g135 g143 g145
private theorem g147 : Wins 6 [(24,15)] := grow (k := 5) [151913994] g133 g146 g49
private theorem g148 : Wins 4 [(12,2)] := grow (k := 3) [33947654] blank g70 g70
private theorem g149 : Wins 4 [(12,2),(12,2)] := grow (k := 3) [34013189,328199] g82 g53 g82
private theorem g150 : Wins 5 [(24,4)] := grow (k := 4) [34341388] g148 g149 g148
private theorem g151 : Wins 4 [(15,1)] := grow (k := 3) [17301511] blank g93 g131
private theorem g152 : Wins 5 [(15,1)] := grow (k := 4) [17760256] blank blank g151
private theorem g153 : Wins 6 [(24,4),(15,1)] := grow (k := 5) [1048,16777231] g150 g152 blank
private theorem g154 : Wins 3 [(4,1)] := grow (k := 2) [17039360] blank blank g26
private theorem g155 : Wins 4 [(4,1)] := grow (k := 3) [17039360] blank blank g154
private theorem g156 : Wins 5 [(4,1)] := grow (k := 4) [17039360] blank blank g155
private theorem g157 : Wins 6 [(4,1)] := grow (k := 5) [17039360] blank blank g156
private theorem g158 : Wins 7 [(25,19)] := grow (k := 6) [67178264] g147 g153 g157
private theorem g159 : Wins 8 [(47,33)] := grow (k := 7) [320409110] g51 g130 g158
private theorem g160 : Wins 2 [(3,1),(1,1),(2,1),(3,1)] := grow (k := 1) [16908289,257,258,16842754] g2 g2 g14
private theorem g161 : Wins 2 [(4,1),(2,1),(2,1)] := grow (k := 1) [16908290,16842753,258] g0 g14 g14
private theorem g162 : Wins 3 [(7,1),(3,2),(3,2),(5,1)] := grow (k := 2) [17039363,16908545,515,16908291] g16 g160 g161
private theorem g163 : Wins 3 [(3,1),(5,3)] := grow (k := 2) [259,33751298] g24 g4 g5
private theorem g164 : Wins 4 [(10,3),(7,4)] := grow (k := 3) [16974343,50659586] g27 g162 g163
private theorem g165 : Wins 4 [(4,1),(7,3)] := grow (k := 3) [17039360,16777735] g82 g93 g154
private theorem g166 : Wins 5 [(4,1),(17,7)] := grow (k := 4) [17039360,50791434] g54 g164 g165
private theorem g167 : Wins 3 [(6,1),(3,2)] := grow (k := 2) [17039362,515] g5 g1 g26
private theorem g168 : Wins 3 [(3,1),(4,2)] := grow (k := 2) [259,33751041] g35 g1 g5
private theorem g169 : Wins 4 [(9,1),(7,2),(7,2)] := grow (k := 3) [16973830,33816579,519] g82 g167 g168
private theorem g170 : Wins 3 [(7,2),(1,1)] := grow (k := 2) [17039619,257] g36 g25 g26
private theorem g171 : Wins 4 [(7,2),(6,2),(1,1)] := grow (k := 3) [519,33947648,257] g170 blank g70
private theorem g172 : Wins 4 [(6,2),(16,1)] := grow (k := 3) [518,17301512] g70 g131 g131
private theorem g173 : Wins 5 [(9,1),(13,4),(17,1),(7,2)] := grow (k := 4) [265,33948167,17825793,519] g169 g171 g172
private theorem g174 : Wins 2 [(1,1),(3,1),(2,1),(1,1)] := grow (k := 1) [16842752,16908289,258,257] g14 one g2
private theorem g175 : Wins 3 [(5,1),(4,3),(4,1)] := grow (k := 2) [17039361,16843267,16973825] g5 g174 g41
private theorem g176 : Wins 4 [(9,4),(5,4)] := grow (k := 3) [17040133,67371009] g6 g175 g45
private theorem g177 : Wins 4 [(4,4),(2,1)] := grow (k := 3) [1028,16777218] g32 g90 blank
private theorem g178 : Wins 5 [(13,9),(2,1)] := grow (k := 4) [67372297,16908288] g38 g176 g177
private theorem g179 : Wins 6 [(14,13),(19,8)] := grow (k := 5) [151847937,16910097] g166 g173 g178
private theorem g180 : Wins 2 [(1,1),(4,1)] := grow (k := 1) [257,16908290] one g0 g0
private theorem g181 : Wins 3 [(2,1),(4,3),(7,1)] := grow (k := 2) [258,16843267,17039363] g103 g105 g180
private theorem g182 : Wins 2 [(1,1),(3,1),(4,1)] := grow (k := 1) [16842752,65794,16908290] g0 g2 g2
private theorem g183 : Wins 2 [(3,1),(4,1),(1,1)] := grow (k := 1) [65794,16908290,16842752] g0 g2 g14
private theorem g184 : Wins 3 [(4,1),(3,1),(7,1),(8,1),(1,1)] := grow (k := 2) [16973825,259,196868,17039364,16842752] g25 g182 g183
private theorem g185 : Wins 3 [(1,1),(8,1),(7,1)] := grow (k := 2) [16842752,17039364,196868] g26 g116 g180
private theorem g186 : Wins 4 [(2,1),(5,4),(15,2),(8,1)] := grow (k := 3) [258,16843524,17301767,17235969] g181 g184 g185
private theorem g187 : Wins 2 [(2,1),(3,1),(2,2)] := grow (k := 1) [16908288,65794,16843009] g14 g3 g14
private theorem g188 : Wins 3 [(4,4),(4,1),(2,2)] := grow (k := 2) [50462978,65795,514] g187 g56 g5
private theorem g189 : Wins 2 [(1,1),(3,1),(1,1),(4,1)] := grow (k := 1) [16842752,65794,257,16908290] g14 g2 g2
private theorem g190 : Wins 2 [(2,1),(1,1),(2,1),(3,1),(1,1)] := grow (k := 1) [16908288,16842752,131328,65794,257] g14 g14 g14
private theorem g191 : Wins 3 [(1,1),(4,1),(4,1),(4,3),(5,1)] := grow (k := 2) [257,16908290,65795,33751297,65796] g189 g190 g103
private theorem g192 : Wins 2 [(3,2),(1,1),(2,1)] := grow (k := 1) [16908545,16842752,258] g2 g2 g14
private theorem g193 : Wins 3 [(3,2),(4,1),(1,1),(5,3)] := grow (k := 2) [515,16908290,257,33751298] g192 g57 g103
private theorem g194 : Wins 4 [(3,2),(5,1),(5,5),(9,4),(2,2)] := grow (k := 3) [33751040,17039361,16843780,50659588,514] g188 g191 g193
private theorem g195 : Wins 3 [(5,3),(4,2)] := grow (k := 2) [33751298,66051] g103 g19 g5
private theorem g196 : Wins 4 [(5,3),(9,5)] := grow (k := 3) [773,50659844] g195 g17 g6
private theorem g197 : Wins 5 [(7,4),(14,9),(17,2),(8,1)] := grow (k := 4) [50659586,84476933,131599,264] g186 g194 g196
private theorem g198 : Wins 2 [(2,1),(3,1),(3,1)] := grow (k := 1) [258,16908289,16842754] g0 g2 g14
private theorem g199 : Wins 3 [(3,2),(6,2),(4,1)] := grow (k := 2) [33685505,16974083,260] g25 g198 g4
private theorem g200 : Wins 2 [(1,1),(1,1),(2,1),(2,1),(3,1)] := grow (k := 1) [16842752,257,16908288,131328,65794] g2 g14 g2
private theorem g201 : Wins 2 [(1,1),(2,1),(2,1),(4,1)] := grow (k := 1) [257,16842753,258,16908290] g2 g2 g2
private theorem g202 : Wins 3 [(3,2),(2,2),(2,1),(4,2),(7,1)] := grow (k := 2) [515,16843009,16908288,16908546,17039363] g192 g200 g201
private theorem g203 : Wins 3 [(2,2),(7,2),(2,1)] := grow (k := 2) [514,17039619,258] g19 g25 g26
private theorem g204 : Wins 4 [(5,4),(7,2),(11,3),(2,1)] := grow (k := 3) [33686019,66054,34013444,16908288] g199 g202 g203
private theorem g205 : Wins 2 [(1,1),(3,2),(2,1)] := grow (k := 1) [16842752,16908545,258] g2 g2 g2
private theorem g206 : Wins 3 [(1,1),(2,2),(5,2),(5,2),(2,1)] := grow (k := 2) [16842752,514,33751042,16908547,258] g19 g19 g205
private theorem g207 : Wins 2 [(2,1),(3,2),(1,1)] := grow (k := 1) [258,16908545,16842752] g14 g2 g14
private theorem g208 : Wins 2 [(2,1),(2,1),(1,1),(1,1),(3,1)] := grow (k := 1) [16908288,131328,16842752,257,65794] g2 g14 g14
private theorem g209 : Wins 2 [(2,1),(2,1),(1,1),(4,1)] := grow (k := 1) [16842753,258,257,16908290] g14 g2 g2
private theorem g210 : Wins 3 [(2,1),(4,1),(2,2),(3,2),(2,2),(7,1)] := grow (k := 2) [258,16908290,33619969,515,16843009,17039363] g207 g208 g209
private theorem g211 : Wins 2 [(2,1),(2,1),(1,1),(2,1),(2,1)] := grow (k := 1) [16842753,16842753,16842752,65793,258] g2 g3 g3
private theorem g212 : Wins 3 [(4,2),(3,2),(4,1),(3,3)] := grow (k := 2) [16908546,515,16973825,33685761] g207 g211 g187
private theorem g213 : Wins 4 [(5,3),(5,4),(7,2),(5,2),(11,1),(3,3),(2,1)] := grow (k := 3) [33816833,33751554,131589,517,17039367,50528256,258] g206 g210 g212
private theorem g214 : Wins 2 [(2,1),(1,1),(3,2)] := grow (k := 1) [258,16842752,16908545] g14 g2 g2
private theorem g215 : Wins 3 [(2,1),(2,1),(4,3),(5,2)] := grow (k := 2) [16908288,258,33751297,131587] g214 g187 g103
private theorem g216 : Wins 3 [(4,2),(1,1),(5,3)] := grow (k := 2) [66051,257,33751298] g192 g57 g5
private theorem g217 : Wins 4 [(5,3),(5,2),(3,1),(9,5)] := grow (k := 3) [773,33816577,16842754,50659844] g195 g215 g216
private theorem g218 : Wins 5 [(10,7),(12,4),(14,4),(9,5),(2,2)] := grow (k := 4) [50660357,33882631,16974603,84475904,16777474] g204 g213 g217
private theorem g219 : Wins 3 [(5,3),(2,1)] := grow (k := 2) [33751298,258] g77 g4 g5
private theorem g220 : Wins 2 [(2,1),(2,1),(2,1),(2,1)] := grow (k := 1) [16842753,16842753,65793,258] g2 g3 g11
private theorem g221 : Wins 3 [(5,1),(3,2),(4,2),(4,1)] := grow (k := 2) [16973826,515,16908546,16908290] g31 g220 g29
private theorem g222 : Wins 3 [(2,1),(4,4)] := grow (k := 2) [258,50462978] g77 g31 g5
private theorem g223 : Wins 4 [(7,4),(6,5)] := grow (k := 3) [16909061,67371266] g219 g221 g222
private theorem g224 : Wins 2 [(1,1),(2,1)] := grow (k := 1) [257,16908288] one blank g0
private theorem g225 : Wins 3 [(1,1),(5,3)] := grow (k := 2) [257,33751298] g224 g4 g5
private theorem g226 : Wins 3 [(3,1),(4,1),(5,1)] := grow (k := 2) [16973824,260,17039361] g26 one g25
private theorem g227 : Wins 4 [(5,4),(5,4)] := grow (k := 3) [50594049,16777989] g225 g226 g63
private theorem g228 : Wins 5 [(12,10),(5,4)] := grow (k := 4) [67438087,67436544] g33 g223 g227
private theorem g229 : Wins 6 [(19,14),(19,13),(19,2),(8,1)] := grow (k := 5) [168559623,67438862,131601,264] g197 g218 g228
private theorem g230 : Wins 4 [(7,2),(6,1)] := grow (k := 3) [33947649,262] g71 g90 g70
private theorem g231 : Wins 5 [(8,8)] := grow (k := 4) [33621511] g33 g230 g96
private theorem g232 : Wins 3 [(3,2),(3,2)] := grow (k := 2) [33685505,515] g5 g1 g12
private theorem g233 : Wins 4 [(3,2),(7,6)] := grow (k := 3) [515,67371523] g232 g30 g32
private theorem g234 : Wins 2 [(1,1),(2,1),(4,1),(2,1)] := grow (k := 1) [257,16842753,16908290,258] g2 g2 g2
private theorem g235 : Wins 3 [(4,1),(6,2),(4,2)] := grow (k := 2) [16973825,17039618,66051] g103 g234 g25
private theorem g236 : Wins 2 [(4,1),(2,1),(2,1),(1,1)] := grow (k := 1) [16908290,16842753,258,257] g14 g14 g14
private theorem g237 : Wins 2 [(2,1),(1,1),(2,1),(2,1),(1,1),(1,1)] := grow (k := 1) [16908288,16842752,131328,258,16777217,257] g14 g14 g14
private theorem g238 : Wins 3 [(4,2),(5,1),(2,1),(4,2),(2,2)] := grow (k := 2) [33751041,65796,258,16908546,16843009] g236 g237 g56
private theorem g239 : Wins 3 [(5,2),(5,2),(2,2)] := grow (k := 2) [33751042,16908547,514] g83 g19 g31
private theorem g240 : Wins 4 [(5,2),(9,3),(7,2),(6,4)] := grow (k := 3) [33882112,33882372,66054,33686020] g235 g238 g239
private theorem g241 : Wins 3 [(4,2),(4,2)] := grow (k := 2) [33751041,66051] g5 g77 g5
private theorem g242 : Wins 4 [(9,5),(4,2)] := grow (k := 3) [50659844,516] g241 g17 g6
private theorem g243 : Wins 5 [(11,8),(11,8)] := grow (k := 4) [84476674,33818119] g233 g240 g242
private theorem g244 : Wins 4 [(5,4),(2,1)] := grow (k := 3) [67371009,258] g90 g154 g32
private theorem g245 : Wins 5 [(11,11),(2,1)] := grow (k := 4) [84149767,16908288] g33 g108 g244
private theorem g246 : Wins 6 [(19,19),(2,1)] := grow (k := 5) [185272328,16908288] g231 g243 g245
private theorem g247 : Wins 7 [(33,32),(20,10)] := grow (k := 6) [320015630,33622035] g179 g229 g246
private theorem g248 : Wins 2 [(2,2),(3,1),(1,1)] := grow (k := 1) [16843009,65794,16842752] g2 g3 g11
private theorem g249 : Wins 3 [(5,3),(5,1)] := grow (k := 2) [33751298,65796] g114 g248 g5
private theorem g250 : Wins 3 [(2,1),(5,1),(5,2),(7,1)] := grow (k := 2) [16908288,131331,33751042,196868] g25 g57 g103
private theorem g251 : Wins 3 [(3,1),(7,2)] := grow (k := 2) [16973824,17039619] g35 g25 g25
private theorem g252 : Wins 4 [(5,1),(5,4),(12,3)] := grow (k := 3) [16973826,16777989,34013445] g249 g250 g251
private theorem g253 : Wins 3 [(2,1),(4,2),(5,3)] := grow (k := 2) [16908288,66051,33751298] g31 g57 g103
private theorem g254 : Wins 2 [(1,1),(2,1),(3,2)] := grow (k := 1) [16842752,258,16908545] g14 g2 g2
private theorem g255 : Wins 2 [(2,1),(3,1),(2,1),(2,1)] := grow (k := 1) [16842753,16908289,65793,258] g2 g3 g2
private theorem g256 : Wins 3 [(1,1),(4,2),(4,1),(4,2),(3,2)] := grow (k := 2) [16842752,33751041,196865,16908546,515] g254 g255 g205
private theorem g257 : Wins 3 [(2,1),(4,4),(3,2)] := grow (k := 2) [16908288,50462978,515] g103 g31 g103
private theorem g258 : Wins 4 [(3,1),(6,5),(7,4),(5,3)] := grow (k := 3) [16908289,67371266,33751556,773] g253 g256 g257
private theorem g259 : Wins 5 [(3,1),(5,1),(12,10),(17,3)] := grow (k := 4) [16777219,261,101123077,328460] g252 g258 g33
private theorem g260 : Wins 2 [(3,1),(4,1),(1,1),(1,1)] := grow (k := 1) [65794,16908290,16842752,257] g14 g2 g14
private theorem g261 : Wins 3 [(7,2),(4,1),(5,1)] := grow (k := 2) [17039619,16973825,65796] g25 g260 g116
private theorem g262 : Wins 2 [(1,1),(1,1),(1,1),(1,1),(1,1),(4,1)] := grow (k := 1) [16842752,16777217,257,257,257,16908290] g3 g2 g2
private theorem g263 : Wins 3 [(2,2),(4,1),(4,1),(1,1),(5,1),(8,1)] := grow (k := 2) [16843009,16973825,65795,257,17039361,262404] g189 g262 g182
private theorem g264 : Wins 3 [(4,1),(7,1),(8,1)] := grow (k := 2) [16973825,196868,17039364] g26 g182 g25
private theorem g265 : Wins 4 [(9,2),(8,2),(8,1),(13,2)] := grow (k := 3) [131591,17039620,17235969,17301765] g261 g263 g264
private theorem g266 : Wins 2 [(1,1),(4,1),(3,1)] := grow (k := 1) [16842752,16908290,65794] g0 g14 g2
private theorem g267 : Wins 3 [(1,1),(3,1),(7,1),(8,1),(4,1)] := grow (k := 2) [16842752,259,196868,17039364,16973825] g25 g183 g266
private theorem g268 : Wins 2 [(1,1),(4,1),(3,1),(1,1)] := grow (k := 1) [16842752,16908290,65794,257] g14 g14 g2
private theorem g269 : Wins 2 [(2,1),(2,1),(2,1),(1,1),(1,1),(1,1)] := grow (k := 1) [16908288,131328,258,16842752,16777217,257] g14 g14 g14
private theorem g270 : Wins 3 [(3,3),(5,1),(2,1),(5,1),(4,1),(2,1)] := grow (k := 2) [33685761,16973826,16908288,65796,65795,65793] g268 g269 g19
private theorem g271 : Wins 2 [(1,1),(1,1),(2,2),(3,1)] := grow (k := 1) [16842752,16842752,16843009,65794] g2 g3 g3
private theorem g272 : Wins 3 [(3,2),(2,2),(5,3),(2,1)] := grow (k := 2) [515,16843009,33751298,16908288] g192 g271 g205
private theorem g273 : Wins 4 [(1,1),(3,2),(2,2),(8,4),(9,1),(13,1),(6,2)] := grow (k := 3) [257,33751040,33685504,50659587,131335,327944,16908548] g267 g270 g272
private theorem g274 : Wins 2 [(4,1),(3,1),(1,1)] := grow (k := 1) [16908290,65794,16842752] g0 g14 g14
private theorem g275 : Wins 2 [(1,1),(3,1),(1,1),(2,2)] := grow (k := 1) [16842752,65794,16842752,16843009] g14 g3 g3
private theorem g276 : Wins 3 [(3,1),(4,1),(4,2),(5,2),(1,1)] := grow (k := 2) [16908289,260,16843011,33751042,257] g274 g275 g214
private theorem g277 : Wins 2 [(3,1),(2,2),(2,1)] := grow (k := 1) [65794,16843009,16908288] g14 g3 g2
private theorem g278 : Wins 3 [(7,1),(5,2),(5,1)] := grow (k := 2) [196868,33751042,131331] g116 g277 g5
private theorem g279 : Wins 4 [(6,3),(11,1),(9,4),(6,1)] := grow (k := 3) [66309,17235972,33882628,17104897] g195 g276 g278
private theorem g280 : Wins 5 [(6,3),(12,1),(12,2),(10,2),(17,5),(19,3)] := grow (k := 4) [50724864,17498113,197129,131592,67698952,17170957] g265 g273 g279
private theorem g281 : Wins 3 [(4,2),(8,1)] := grow (k := 2) [66051,17039364] g5 g114 g26
private theorem g282 : Wins 3 [(4,3),(5,2),(1,1)] := grow (k := 2) [16843267,33751042,257] g20 g15 g16
private theorem g283 : Wins 4 [(9,5),(9,1)] := grow (k := 3) [50659844,65800] g281 g282 g6
private theorem g284 : Wins 3 [(5,3),(1,1),(4,2)] := grow (k := 2) [33751298,257,66051] g214 g19 g5
private theorem g285 : Wins 2 [(4,1),(1,1),(1,1),(3,1)] := grow (k := 1) [16908290,16842752,257,65794] g2 g14 g14
private theorem g286 : Wins 2 [(3,1),(1,1),(2,2),(1,1)] := grow (k := 1) [65794,16842752,16843009,16842752] g14 g3 g3
private theorem g287 : Wins 3 [(4,1),(1,1),(1,1),(4,2),(5,2),(3,1)] := grow (k := 2) [260,257,257,16843011,33751042,16908289] g285 g286 g205
private theorem g288 : Wins 3 [(5,1),(1,1),(5,2),(7,1)] := grow (k := 2) [131331,257,33751042,196868] g141 g57 g5
private theorem g289 : Wins 4 [(9,1),(5,3),(2,2),(9,4),(10,1)] := grow (k := 3) [17104900,773,16843009,33882628,17235971] g284 g287 g288
private theorem g290 : Wins 3 [(3,1),(5,2)] := grow (k := 2) [16973824,16908547] g35 g24 g24
private theorem g291 : Wins 4 [(3,1),(10,4)] := grow (k := 3) [16973824,33882629] g47 g53 g290
private theorem g292 : Wins 5 [(12,6),(2,2),(19,5)] := grow (k := 4) [16975113,33554434,67764489] g283 g289 g291
private theorem g293 : Wins 6 [(15,7),(5,1),(14,12),(36,8)] := grow (k := 5) [101449987,261,33688076,85132049] g259 g280 g292
private theorem g294 : Wins 3 [(4,2),(5,3),(1,1),(1,1)] := grow (k := 2) [66051,33751298,16842752,257] g56 g57 g20
private theorem g295 : Wins 2 [(2,1),(2,1),(4,1),(1,1)] := grow (k := 1) [16842753,258,16908290,257] g14 g2 g2
private theorem g296 : Wins 3 [(4,2),(4,2),(3,1),(5,1),(1,1),(2,1)] := grow (k := 2) [33751041,16908546,65794,65796,16842752,65793] g295 g269 g56
private theorem g297 : Wins 4 [(8,4),(5,3),(6,4),(3,2)] := grow (k := 3) [33817092,773,50659585,16908545] g294 g296 g136
private theorem g298 : Wins 2 [(2,1),(2,1),(2,1),(3,1)] := grow (k := 1) [16842753,65793,258,16908289] g2 g3 g2
private theorem g299 : Wins 3 [(2,1),(3,3),(5,2),(3,2)] := grow (k := 2) [16908288,33685761,16974082,515] g254 g298 g57
private theorem g300 : Wins 2 [(1,1),(4,1),(2,1),(2,1)] := grow (k := 1) [257,16908290,16842753,258] g2 g14 g14
private theorem g301 : Wins 2 [(1,1),(2,1),(1,1),(2,1),(1,1),(2,1)] := grow (k := 1) [16842752,16908288,16777217,131328,257,258] g2 g2 g2
private theorem g302 : Wins 3 [(3,2),(3,2),(5,1),(3,2),(4,1)] := grow (k := 2) [33751040,16908545,65796,16843010,131330] g300 g301 g56
private theorem g303 : Wins 2 [(1,1),(1,1),(1,1),(1,1),(3,1),(1,1),(1,1)] := grow (k := 1) [16842752,16842752,16777217,257,16842754,257,257] g3 g2 g3
private theorem g304 : Wins 2 [(1,1),(3,1),(4,1),(1,1)] := grow (k := 1) [16842752,65794,16908290,257] g14 g2 g2
private theorem g305 : Wins 3 [(4,1),(5,1),(2,2),(3,1),(7,1),(2,2)] := grow (k := 2) [65795,65796,16843009,16973824,17039363,16843009] g260 g303 g304
private theorem g306 : Wins 4 [(4,1),(2,1),(5,1),(5,5),(8,3),(11,1),(3,2),(2,2)] := grow (k := 3) [17039360,258,17104896,33686275,16974341,17235972,515,33685504] g299 g302 g305
private theorem g307 : Wins 3 [(6,1),(3,2),(8,1),(2,2)] := grow (k := 2) [196867,33751040,262404,16843009] g183 g260 g20
private theorem g308 : Wins 2 [(2,1),(2,1),(2,2),(1,1)] := grow (k := 1) [16908288,258,16843009,16777217] g14 g3 g14
private theorem g309 : Wins 3 [(2,1),(2,1),(3,3),(5,2),(4,1)] := grow (k := 2) [16908288,258,16843266,33751042,65795] g57 g308 g214
private theorem g310 : Wins 3 [(4,2),(5,3)] := grow (k := 2) [66051,33751298] g31 g57 g5
private theorem g311 : Wins 4 [(5,2),(8,1),(8,5),(12,1),(2,2)] := grow (k := 3) [33816577,131334,50659843,262408,514] g307 g309 g310
private theorem g312 : Wins 5 [(9,4),(6,2),(13,1),(13,8),(6,4),(23,1),(5,4)] := grow (k := 4) [66568,33882113,17301509,84411141,1030,17563659,33686019] g297 g306 g311
private theorem g313 : Wins 3 [(5,1),(2,1),(2,2),(5,3),(1,1)] := grow (k := 2) [131331,16908288,514,33751298,16842752] g277 g57 g207
private theorem g314 : Wins 2 [(1,1),(3,1),(2,1),(3,1)] := grow (k := 1) [257,16908289,258,16842754] g2 g2 g14
private theorem g315 : Wins 2 [(2,2),(2,1),(3,1)] := grow (k := 1) [16843009,16908288,65794] g2 g3 g2
private theorem g316 : Wins 3 [(2,2),(1,1),(3,2),(4,2),(5,1),(3,1)] := grow (k := 2) [33685504,257,16777475,16908546,131331,16973824] g314 g139 g315
private theorem g317 : Wins 3 [(4,2),(4,3),(1,1),(3,2)] := grow (k := 2) [16908546,33751297,16842752,515] g214 g298 g207
private theorem g318 : Wins 4 [(6,2),(5,1),(3,1),(6,5),(6,4),(1,1),(3,2)] := grow (k := 3) [33816578,261,65794,50594306,16843525,257,33751040] g313 g316 g317
private theorem g319 : Wins 3 [(3,3),(2,1),(4,1),(3,1),(8,1),(1,1)] := grow (k := 2) [33685761,16908288,16973825,259,262404,257] g304 g209 g315
private theorem g320 : Wins 2 [(1,1),(1,1),(1,1),(1,1),(4,1),(1,1)] := grow (k := 1) [16842752,16777217,257,257,16908290,257] g3 g2 g2
private theorem g321 : Wins 2 [(4,1),(1,1),(3,1),(1,1)] := grow (k := 1) [16908290,16842752,65794,257] g14 g14 g14
private theorem g322 : Wins 3 [(3,1),(3,1),(5,1),(2,1),(8,1),(4,1),(1,1),(1,1)] := grow (k := 2) [65794,65794,17039361,16842753,262404,16973825,16842752,257] g295 g320 g321
private theorem g323 : Wins 3 [(5,3),(1,1),(4,1),(3,2),(1,1)] := grow (k := 2) [33751298,16842752,16908290,515,257] g207 g19 g192
private theorem g324 : Wins 4 [(5,3),(4,4),(2,1),(9,1),(5,1),(12,1),(12,1),(3,2),(2,2)] := grow (k := 3) [50659328,16843523,258,327940,131331,17039368,262408,33751040,16843009] g319 g322 g323
private theorem g325 : Wins 3 [(2,2),(2,1),(4,1),(1,1),(4,4)] := grow (k := 2) [514,16908288,65795,16842752,50462978] g19 g205 g214
private theorem g326 : Wins 2 [(1,1),(2,1),(4,1),(1,1),(1,1)] := grow (k := 1) [16842752,258,16908290,16777217,257] g14 g14 g2
private theorem g327 : Wins 3 [(2,2),(3,2),(2,2),(4,1),(7,1),(1,1),(1,1)] := grow (k := 2) [16843009,515,16777474,16908290,17039363,16842752,16842752] g205 g200 g326
private theorem g328 : Wins 3 [(4,3),(3,2),(4,2),(1,1)] := grow (k := 2) [33751297,515,16908546,16842752] g205 g255 g56
private theorem g329 : Wins 4 [(4,3),(5,4),(6,3),(11,1),(2,2),(4,4)] := grow (k := 3) [50593792,33751554,33816834,459012,16843009,1028] g325 g327 g328
private theorem g330 : Wins 5 [(9,3),(9,4),(6,3),(7,2),(14,1),(8,1),(6,5),(6,4),(23,1),(13,1),(5,4),(4,4)] := grow (k := 4) [50593797,67436548,50724864,66054,590085,327939,1286,1030,17498124,786689,33686019,67371008] g318 g324 g329
private theorem g331 : Wins 3 [(4,1),(2,2),(4,4)] := grow (k := 2) [65795,514,50462978] g277 g205 g5
private theorem g332 : Wins 2 [(2,1),(1,1),(2,1),(2,1),(2,1)] := grow (k := 1) [16842753,16842752,16842753,65793,258] g2 g3 g3
private theorem g333 : Wins 3 [(4,2),(3,1),(2,1),(3,2),(4,2)] := grow (k := 2) [33751041,259,16842753,66050,16908546] g277 g332 g192
private theorem g334 : Wins 3 [(3,2),(4,2),(4,3)] := grow (k := 2) [515,16908546,33751297] g56 g298 g103
private theorem g335 : Wins 4 [(7,3),(5,2),(6,5),(4,4)] := grow (k := 3) [33751300,33816577,50594306,1028] g331 g333 g334
private theorem g336 : Wins 3 [(2,2),(5,3),(5,1),(2,1)] := grow (k := 2) [514,33751298,131331,16908288] g315 g19 g31
private theorem g337 : Wins 2 [(3,1),(2,2),(1,1),(1,1)] := grow (k := 1) [65794,16843009,16842752,16842752] g14 g3 g3
private theorem g338 : Wins 3 [(3,2),(5,2),(3,3),(1,1),(1,1)] := grow (k := 2) [515,16974082,33685761,16842752,16842752] g56 g255 g337
private theorem g339 : Wins 3 [(5,3),(4,2),(2,1)] := grow (k := 2) [33751298,66051,16908288] g103 g19 g31
private theorem g340 : Wins 4 [(7,5),(8,3),(5,1),(4,2),(3,1),(3,1)] := grow (k := 3) [50659842,197381,261,33816576,16908289,65794] g336 g338 g339
private theorem g341 : Wins 2 [(3,1),(2,1),(1,1),(3,1)] := grow (k := 1) [16908289,258,257,16842754] g14 g2 g14
private theorem g342 : Wins 3 [(4,3),(4,1),(7,1)] := grow (k := 2) [16843267,16973825,17039363] g5 g341 g182
private theorem g343 : Wins 3 [(4,2),(4,3),(3,1),(3,1)] := grow (k := 2) [33751041,16908802,65794,259] g315 g308 g31
private theorem g344 : Wins 4 [(8,5),(4,1),(6,3),(10,1)] := grow (k := 3) [33817348,260,50659329,196871] g342 g343 g310
private theorem g345 : Wins 5 [(15,8),(9,3),(7,3),(6,5),(13,1),(4,4)] := grow (k := 4) [84411143,17039877,50724865,1286,17432579,1028] g335 g340 g344
private theorem g346 : Wins 6 [(15,8),(18,7),(13,5),(27,1),(14,8),(12,9),(36,2),(9,8)] := grow (k := 5) [135200768,50922505,50790918,917773,67597,84280326,17629463,67372037] g312 g330 g345
private theorem g347 : Wins 2 [(4,1),(1,1)] := grow (k := 1) [16908290,257] one g0 g0
private theorem g348 : Wins 3 [(6,2),(4,2),(1,1)] := grow (k := 2) [16908548,33751041,257] g347 g161 g103
private theorem g349 : Wins 3 [(2,1),(4,3),(5,2)] := grow (k := 2) [258,16843267,33751042] g103 g15 g16
private theorem g350 : Wins 4 [(7,2),(9,5),(1,1)] := grow (k := 3) [66054,50659844,257] g348 g349 g6
private theorem g351 : Wins 2 [(1,1),(3,1),(2,2)] := grow (k := 1) [16842752,65794,16843009] g14 g3 g11
private theorem g352 : Wins 2 [(1,1),(1,1),(3,1),(4,1)] := grow (k := 1) [16842752,257,65794,16908290] g2 g2 g2
private theorem g353 : Wins 2 [(1,1),(4,1),(2,1)] := grow (k := 1) [16842752,16908290,258] g0 g0 g2
private theorem g354 : Wins 3 [(2,2),(7,2),(2,1),(2,2)] := grow (k := 2) [16843009,17039619,16908288,514] g351 g352 g353
private theorem g355 : Wins 3 [(3,2),(5,2),(2,2),(2,2),(3,1)] := grow (k := 2) [515,16974082,33685504,33619969,131329] g56 g255 g277
private theorem g356 : Wins 3 [(5,3),(3,2)] := grow (k := 2) [33751298,515] g103 g4 g5
private theorem g357 : Wins 4 [(7,5),(9,2),(5,3),(2,2)] := grow (k := 3) [50659842,131591,33751298,514] g354 g355 g356
private theorem g358 : Wins 2 [(2,1),(4,1),(2,1)] := grow (k := 1) [16842753,16908290,258] g0 g2 g2
private theorem g359 : Wins 3 [(4,2),(6,2)] := grow (k := 2) [33751041,16908548] g26 g358 g31
private theorem g360 : Wins 3 [(4,3),(5,2),(2,1)] := grow (k := 2) [16843267,33751042,258] g31 g15 g16
private theorem g361 : Wins 4 [(9,5),(7,2)] := grow (k := 3) [50659844,66054] g359 g360 g6
private theorem g362 : Wins 5 [(16,7),(12,5),(1,1),(9,2)] := grow (k := 4) [84476423,197897,257,34013186] g350 g357 g361
private theorem g363 : Wins 3 [(4,1),(5,2),(5,2),(1,1)] := grow (k := 2) [260,33751042,16908547,257] g274 g19 g31
private theorem g364 : Wins 3 [(3,3),(5,2)] := grow (k := 2) [16777731,33751042] g5 g83 g5
private theorem g365 : Wins 4 [(11,1),(3,3),(10,4),(6,1)] := grow (k := 3) [262407,50528256,33882629,65797] g278 g363 g364
private theorem g366 : Wins 3 [(5,3),(4,1),(3,2),(1,1),(1,1)] := grow (k := 2) [33751298,16908290,515,16842752,257] g207 g19 g56
private theorem g367 : Wins 2 [(1,1),(2,1),(3,1),(3,1)] := grow (k := 1) [257,258,16908289,16842754] g2 g2 g14
private theorem g368 : Wins 3 [(1,1),(4,2),(5,1),(3,1),(3,2),(2,2)] := grow (k := 2) [257,16908546,131331,16973824,16777475,33685504] g367 g298 g187
private theorem g369 : Wins 3 [(4,1),(5,2),(7,1),(2,2)] := grow (k := 2) [65795,16974082,17039363,514] g15 g367 g25
private theorem g370 : Wins 4 [(5,1),(5,3),(9,3),(10,1),(5,4),(1,1),(1,1)] := grow (k := 3) [17039361,773,33882372,17235971,33686019,257,257] g366 g368 g369
private theorem g371 : Wins 2 [(2,1),(4,1),(2,1),(1,1)] := grow (k := 1) [16842753,16908290,258,257] g14 g2 g2
private theorem g372 : Wins 3 [(6,2),(4,2),(4,1)] := grow (k := 2) [17039618,66051,16973825] g103 g371 g116
private theorem g373 : Wins 3 [(2,1),(4,3),(5,2),(1,1),(2,1)] := grow (k := 2) [16908288,33751297,131587,16842752,258] g205 g187 g207
private theorem g374 : Wins 4 [(7,2),(9,5),(5,1),(7,1)] := grow (k := 3) [66054,50659844,65796,17104898] g372 g373 g249
private theorem g375 : Wins 5 [(16,1),(7,2),(12,8),(15,5),(7,1),(8,1)] := grow (k := 4) [327947,34013184,84476675,17105930,65798,17235969] g365 g370 g374
private theorem g376 : Wins 2 [(1,1),(3,1),(2,1),(2,1)] := grow (k := 1) [257,65794,16908288,131328] g2 g2 g0
private theorem g377 : Wins 3 [(3,1),(4,3),(4,2)] := grow (k := 2) [65794,16843267,33751041] g103 g376 g16
private theorem g378 : Wins 4 [(6,3),(7,6)] := grow (k := 3) [66309,67371523] g356 g377 g32
private theorem g379 : Wins 3 [(2,1),(2,2),(7,2)] := grow (k := 2) [258,514,17039619] g57 g25 g26
private theorem g380 : Wins 2 [(2,1),(4,1),(1,1),(2,1)] := grow (k := 1) [16842753,16908290,257,258] g2 g2 g2
private theorem g381 : Wins 3 [(3,2),(4,2),(7,1),(2,2),(2,1)] := grow (k := 2) [515,16908546,17039363,16843009,16908288] g56 g75 g380
private theorem g382 : Wins 2 [(2,1),(3,1),(3,1),(1,1)] := grow (k := 1) [258,16908289,16842754,257] g14 g2 g14
private theorem g383 : Wins 3 [(4,3),(2,1),(7,1),(4,1)] := grow (k := 2) [33751297,16908288,196868,65795] g266 g382 g31
private theorem g384 : Wins 4 [(2,1),(6,5),(9,3),(7,1),(6,1)] := grow (k := 3) [258,50594306,16908807,17235968,17039362] g379 g381 g383
private theorem g385 : Wins 3 [(4,2),(1,1)] := grow (k := 2) [16843011,257] g36 g36 one
private theorem g386 : Wins 4 [(9,5),(1,1)] := grow (k := 3) [50659844,257] g385 g17 g6
private theorem g387 : Wins 5 [(2,1),(15,8),(8,7)] := grow (k := 4) [16777218,84476678,16844295] g378 g384 g386
private theorem g388 : Wins 6 [(18,8),(27,13),(9,8),(9,2)] := grow (k := 5) [16910096,135202060,117965057,521] g362 g375 g387
private theorem g389 : Wins 7 [(33,15),(32,14),(23,20),(45,10)] := grow (k := 6) [135399183,219873541,134810638,34146340] g293 g346 g388
private theorem g390 : Wins 4 [(3,2),(5,4)] := grow (k := 3) [515,67371009] g8 g154 g32
private theorem g391 : Wins 5 [(3,2),(14,9)] := grow (k := 4) [33751040,67437833] g38 g46 g390
private theorem g392 : Wins 3 [(3,2),(3,1)] := grow (k := 2) [515,16908289] g5 one g1
private theorem g393 : Wins 4 [(10,2),(5,3)] := grow (k := 3) [34013187,66308] g63 g392 g82
private theorem g394 : Wins 3 [(7,1),(3,2)] := grow (k := 2) [17039363,515] g5 g35 g26
private theorem g395 : Wins 2 [(2,1),(3,1),(1,1),(1,1)] := grow (k := 1) [258,16908289,16842752,257] g14 one g14
private theorem g396 : Wins 3 [(2,2),(7,1),(2,2)] := grow (k := 2) [33619969,196868,16843009] g347 g395 g39
private theorem g397 : Wins 4 [(2,2),(14,1),(5,2),(4,3)] := grow (k := 3) [131584,459015,131587,50593792] g394 g396 g63
private theorem g398 : Wins 3 [(7,1),(2,2)] := grow (k := 2) [17039363,514] g12 g35 g26
private theorem g399 : Wins 4 [(9,3),(4,2)] := grow (k := 3) [16908807,33816576] g82 g398 g110
private theorem g400 : Wins 5 [(9,3),(12,2),(14,1),(9,5)] := grow (k := 4) [50921472,131594,917760,33817349] g393 g397 g399
private theorem g401 : Wins 2 [(4,1),(2,1),(1,1)] := grow (k := 1) [16908290,258,16842752] g0 g0 g14
private theorem g402 : Wins 3 [(7,1),(4,2),(4,1)] := grow (k := 2) [16973828,66051,16973825] g5 g401 g69
private theorem g403 : Wins 4 [(7,3),(6,5)] := grow (k := 3) [16777735,67371266] g27 g402 g32
private theorem g404 : Wins 4 [(5,3),(5,1)] := grow (k := 3) [50659328,261] g85 blank g6
private theorem g405 : Wins 5 [(12,9),(5,1)] := grow (k := 4) [50660871,17104896] g33 g403 g404
private theorem g406 : Wins 6 [(15,11),(19,10)] := grow (k := 5) [151781891,17107214] g391 g400 g405
private theorem g407 : Wins 3 [(3,2),(5,3)] := grow (k := 2) [515,33751298] g31 g4 g5
private theorem g408 : Wins 3 [(4,3),(4,2),(3,2)] := grow (k := 2) [33751297,16908546,515] g254 g255 g31
private theorem g409 : Wins 4 [(7,6),(7,3)] := grow (k := 3) [67371523,131845] g407 g408 g32
private theorem g410 : Wins 2 [(1,1),(2,2),(3,1)] := grow (k := 1) [16842752,16843009,65794] g2 g3 g11
private theorem g411 : Wins 3 [(3,1),(5,3),(3,2)] := grow (k := 2) [16908289,33751298,515] g103 g410 g103
private theorem g412 : Wins 3 [(3,2),(4,3),(4,2)] := grow (k := 2) [515,33751297,16908546] g192 g255 g31
private theorem g413 : Wins 3 [(4,4),(3,2)] := grow (k := 2) [50462978,515] g103 g31 g5
private theorem g414 : Wins 4 [(3,1),(7,3),(7,6),(3,2)] := grow (k := 3) [259,131845,67371523,33751040] g411 g412 g413
private theorem g415 : Wins 3 [(5,1),(5,3)] := grow (k := 2) [65796,33751298] g44 g410 g5
private theorem g416 : Wins 3 [(5,2),(7,1),(3,2)] := grow (k := 2) [16974082,17039363,515] g103 g198 g25
private theorem g417 : Wins 4 [(12,3),(7,3)] := grow (k := 3) [34013445,131845] g415 g416 g82
private theorem g418 : Wins 5 [(13,3),(14,9),(9,3)] := grow (k := 4) [51118081,50791943,131847] g409 g414 g417
private theorem g419 : Wins 2 [(2,1),(2,1),(3,1),(2,1)] := grow (k := 1) [16842753,65793,16908289,258] g2 g3 g2
private theorem g420 : Wins 3 [(4,1),(4,2),(4,3)] := grow (k := 2) [16908290,33751041,16843267] g5 g419 g207
private theorem g421 : Wins 3 [(2,1),(1,1),(4,3),(5,2),(2,1)] := grow (k := 2) [16908288,16842752,33751297,131587,258] g205 g187 g214
private theorem g422 : Wins 3 [(2,2),(5,3),(5,1)] := grow (k := 2) [514,33751298,131331] g315 g19 g5
private theorem g423 : Wins 4 [(3,2),(5,1),(9,5),(4,3),(7,1)] := grow (k := 3) [33685505,65796,50659844,772,17104898] g420 g421 g422
private theorem g424 : Wins 2 [(1,1),(2,2),(3,1),(1,1)] := grow (k := 1) [16842752,16843009,65794,16842752] g2 g3 g3
private theorem g425 : Wins 3 [(3,1),(2,2),(5,3),(4,1)] := grow (k := 2) [16908289,514,33751298,65795] g315 g424 g103
private theorem g426 : Wins 2 [(1,1),(1,1),(4,1),(3,1)] := grow (k := 1) [16842752,257,16908290,65794] g2 g14 g2
private theorem g427 : Wins 2 [(2,1),(1,1),(1,1),(1,1),(1,1),(3,1)] := grow (k := 1) [258,16842752,16842752,16777217,257,16842754] g14 g2 g3
private theorem g428 : Wins 3 [(6,1),(2,2),(2,2),(4,1),(3,1),(6,1)] := grow (k := 2) [17039362,16843009,16843009,260,16973824,196867] g426 g427 g285
private theorem g429 : Wins 2 [(2,2),(3,1),(1,1),(1,1)] := grow (k := 1) [16843009,65794,16842752,16842752] g2 g3 g3
private theorem g430 : Wins 3 [(5,3),(2,2),(3,1),(4,1)] := grow (k := 2) [33751298,514,16908289,65795] g57 g429 g31
private theorem g431 : Wins 4 [(5,3),(9,1),(4,4),(5,3),(7,2),(10,1)] := grow (k := 3) [50659328,393475,33686018,773,16974084,17039366] g425 g428 g430
private theorem g432 : Wins 3 [(4,1),(1,1),(7,2)] := grow (k := 2) [260,257,17039619] g41 g25 g26
private theorem g433 : Wins 2 [(2,1),(2,1),(2,1),(1,1),(2,1)] := grow (k := 1) [16842753,16842753,65793,16842752,258] g2 g3 g3
private theorem g434 : Wins 3 [(4,2),(5,1),(3,1),(4,1),(3,2)] := grow (k := 2) [16908546,16973826,16908289,16908290,515] g103 g433 g255
private theorem g435 : Wins 4 [(9,3),(5,4),(10,2)] := grow (k := 3) [33882372,50594049,197127] g432 g434 g21
private theorem g436 : Wins 5 [(3,2),(14,4),(9,5),(9,7),(17,3)] := grow (k := 4) [515,50921733,1289,67437316,34210055] g423 g431 g435
private theorem g437 : Wins 4 [(5,2),(8,2)] := grow (k := 3) [517,33947650] g47 g98 g70
private theorem g438 : Wins 3 [(4,2),(4,3),(3,2)] := grow (k := 2) [16908546,33751297,515] g214 g298 g103
private theorem g439 : Wins 4 [(5,2),(8,5),(9,2)] := grow (k := 3) [517,33817348,33947651] g21 g438 g359
private theorem g440 : Wins 5 [(5,4),(17,7)] := grow (k := 4) [33554949,84476424] g437 g439 g38
private theorem g441 : Wins 6 [(15,3),(19,13),(26,10)] := grow (k := 5) [131853,67438862,118555401] g418 g436 g440
private theorem g442 : Wins 4 [(10,4),(3,2)] := grow (k := 3) [33882629,515] g125 g53 g47
private theorem g443 : Wins 3 [(2,1),(5,2),(5,2)] := grow (k := 2) [258,33751042,16908547] g22 g19 g31
private theorem g444 : Wins 2 [(1,1),(1,1),(2,1),(2,1),(2,1)] := grow (k := 1) [16777217,257,16908288,131328,258] g2 g2 g0
private theorem g445 : Wins 3 [(3,1),(3,2),(3,1),(5,1),(4,2)] := grow (k := 2) [16908289,515,16908289,16973826,16908546] g31 g444 g419
private theorem g446 : Wins 2 [(3,1),(3,1),(1,1)] := grow (k := 1) [16908289,65794,16842752] g0 g11 g14
private theorem g447 : Wins 3 [(7,1),(3,3),(4,1)] := grow (k := 2) [196868,50462721,65795] g116 g446 g5
private theorem g448 : Wins 4 [(10,1),(5,4),(5,2),(9,3)] := grow (k := 3) [17235971,50528514,517,17039877] g443 g445 g447
private theorem g449 : Wins 4 [(5,1),(9,5)] := grow (k := 3) [17104896,50659844] g37 g17 g415
private theorem g450 : Wins 5 [(15,5),(11,8)] := grow (k := 4) [17105930,84476674] g442 g448 g449
private theorem g451 : Wins 4 [(5,2)] := grow (k := 3) [33554437] blank g47 blank
private theorem g452 : Wins 5 [(11,5)] := grow (k := 4) [132361] g38 g451 blank
private theorem g453 : Wins 6 [(26,13)] := grow (k := 5) [84609039] g80 g450 g452
private theorem g454 : Wins 7 [(15,14),(45,23)] := grow (k := 6) [50334479,219810323] g406 g441 g453
private theorem g455 : Wins 8 [(47,47),(65,33)] := grow (k := 7) [252583969,388827668] g247 g389 g454
private theorem g456 : Wins 5 [(15,4)] := grow (k := 4) [328714] g54 g48 blank
private theorem g457 : Wins 6 [(24,4),(15,4)] := grow (k := 5) [1048,68091904] g150 blank g456
private theorem g458 : Wins 4 [(4,4)] := grow (k := 3) [33554948] g37 g37 blank
private theorem g459 : Wins 5 [(4,4)] := grow (k := 4) [1028] g458 blank blank
private theorem g460 : Wins 6 [(4,4)] := grow (k := 5) [67371008] blank blank g459
private theorem g461 : Wins 7 [(28,19)] := grow (k := 6) [67374872] g147 g457 g460
private theorem g462 : Wins 3 [(2,2),(5,2)] := grow (k := 2) [33619969,16908547] g35 g65 g77
private theorem g463 : Wins 4 [(2,2),(10,4)] := grow (k := 3) [514,33882629] g462 g53 g47
private theorem g464 : Wins 3 [(2,1),(3,1)] := grow (k := 2) [258,16973824] g1 blank g35
private theorem g465 : Wins 4 [(6,2),(6,2),(4,3)] := grow (k := 3) [33882113,518,50528257] g70 g464 g7
private theorem g466 : Wins 3 [(4,3),(3,2)] := grow (k := 2) [16843267,33685505] g5 g29 g112
private theorem g467 : Wins 4 [(6,6)] := grow (k := 3) [67305987] g8 g466 g63
private theorem g468 : Wins 5 [(8,8),(13,4)] := grow (k := 4) [101057026,197642] g463 g465 g467
private theorem g469 : Wins 6 [(19,19),(13,4)] := grow (k := 5) [185272328,1037] g468 g243 g109
private theorem g470 : Wins 3 [(3,1),(4,4)] := grow (k := 2) [259,50462978] g24 g31 g5
private theorem g471 : Wins 4 [(3,1),(6,3),(7,6)] := grow (k := 3) [16973824,66309,67371523] g356 g377 g470
private theorem g472 : Wins 3 [(3,3),(4,3)] := grow (k := 2) [50462721,16843267] g5 g137 g20
private theorem g473 : Wins 3 [(4,2),(3,2),(4,3)] := grow (k := 2) [16908546,515,33751297] g207 g298 g103
private theorem g474 : Wins 3 [(5,1),(2,2),(5,3)] := grow (k := 2) [131331,514,33751298] g277 g57 g5
private theorem g475 : Wins 4 [(3,3),(5,1),(6,5),(9,3)] := grow (k := 3) [771,17104896,33686276,50659332] g472 g473 g474
private theorem g476 : Wins 5 [(8,4),(15,8),(7,6)] := grow (k := 4) [50659587,84476678,1543] g471 g475 g196
private theorem g477 : Wins 3 [(3,2),(2,1),(6,1),(4,3),(1,1)] := grow (k := 2) [33751040,258,196867,16908802,16842752] g187 g15 g56
private theorem g478 : Wins 3 [(3,3),(5,2),(2,1),(4,1),(2,1)] := grow (k := 2) [16843266,33751042,16908288,65795,258] g19 g308 g205
private theorem g479 : Wins 3 [(5,3),(4,1),(3,2)] := grow (k := 2) [33751298,16908290,515] g103 g19 g31
private theorem g480 : Wins 4 [(8,5),(6,2),(8,1),(3,2),(4,3),(1,1)] := grow (k := 3) [50659843,17039618,131334,33751040,772,257] g477 g478 g479
private theorem g481 : Wins 3 [(6,2),(3,2),(2,1),(3,2),(1,1)] := grow (k := 2) [16908548,33751040,258,16843010,257] g236 g236 g207
private theorem g482 : Wins 2 [(2,1),(1,1),(2,1),(4,1)] := grow (k := 1) [16842753,257,258,16908290] g2 g2 g2
private theorem g483 : Wins 2 [(2,1),(2,1),(2,1),(2,1),(1,1)] := grow (k := 1) [16842753,16842753,65793,258,16842752] g2 g3 g3
private theorem g484 : Wins 2 [(2,2),(2,1),(2,1),(1,1)] := grow (k := 1) [16843009,16908288,258,16777217] g2 g3 g2
private theorem g485 : Wins 3 [(2,2),(4,1),(2,2),(3,1),(2,1),(4,1),(4,1),(1,1),(1,1)] := grow (k := 2) [33685504,16908290,16777474,131329,258,16908290,260,16842752,16777217] g482 g483 g484
private theorem g486 : Wins 3 [(3,1),(3,2),(4,2),(4,2),(2,1)] := grow (k := 2) [259,66050,33751041,16908546,16842753] g277 g483 g56
private theorem g487 : Wins 4 [(6,2),(5,2),(7,1),(5,3),(4,2),(4,3),(4,3),(2,1),(3,1)] := grow (k := 3) [518,131587,16973828,33751298,66051,33816832,33816832,65793,16908289] g481 g485 g486
private theorem g488 : Wins 3 [(4,2),(1,1),(4,3),(3,2)] := grow (k := 2) [16908546,16842752,33751297,515] g214 g298 g214
private theorem g489 : Wins 2 [(1,1),(1,1),(2,1),(2,1),(2,1),(1,1)] := grow (k := 1) [16842752,16777217,16908288,131328,258,257] g14 g2 g2
private theorem g490 : Wins 3 [(2,2),(4,2),(4,2),(3,1),(4,1)] := grow (k := 2) [16843009,33751041,16908546,65794,260] g201 g489 g205
private theorem g491 : Wins 4 [(5,2),(8,4),(5,4),(4,3),(3,2)] := grow (k := 3) [33751042,33817092,50594049,772,515] g488 g490 g334
private theorem g492 : Wins 5 [(8,5),(11,4),(15,1),(8,4),(7,7),(8,6),(4,3)] := grow (k := 4) [1288,33882630,459016,67633152,84148739,50594564,33751297] g480 g487 g491
private theorem g493 : Wins 3 [(4,1),(7,1),(5,2)] := grow (k := 2) [260,17039363,16974082] g44 g105 g116
private theorem g494 : Wins 4 [(5,4),(12,3)] := grow (k := 3) [67371009,17105415] g82 g493 g134
private theorem g495 : Wins 3 [(4,2),(1,1),(6,1),(5,2)] := grow (k := 2) [66051,257,17039362,16974082] g192 g298 g116
private theorem g496 : Wins 2 [(1,1),(1,1),(2,1),(1,1),(2,1),(2,1)] := grow (k := 1) [16842752,16777217,16908288,257,131328,258] g2 g2 g2
private theorem g497 : Wins 2 [(2,1),(1,1),(4,1),(2,1)] := grow (k := 1) [16842753,257,16908290,258] g2 g2 g2
private theorem g498 : Wins 3 [(2,1),(2,1),(3,1),(6,1),(5,1),(4,2)] := grow (k := 2) [16908288,16842753,65794,17039362,65796,16908546] g358 g496 g497
private theorem g499 : Wins 3 [(5,3),(3,2),(4,1)] := grow (k := 2) [33751298,515,16908290] g103 g19 g31
private theorem g500 : Wins 4 [(5,2),(5,3),(4,3),(12,1),(9,3)] := grow (k := 3) [66052,50659328,33751297,393478,17039877] g495 g498 g499
private theorem g501 : Wins 3 [(5,2),(4,3),(2,1),(2,1),(1,1)] := grow (k := 2) [131587,33751297,16908288,258,16842752] g192 g315 g56
private theorem g502 : Wins 3 [(4,2),(4,1),(2,2),(8,1)] := grow (k := 2) [33751041,65795,33619969,262404] g25 g482 g31
private theorem g503 : Wins 4 [(9,5),(4,1),(3,3),(9,1)] := grow (k := 3) [33817349,17039360,33685761,17301505] g40 g501 g502
private theorem g504 : Wins 5 [(11,5),(4,1),(8,7),(21,4)] := grow (k := 4) [84475906,17039360,50529285,17367820] g494 g500 g503
private theorem g505 : Wins 6 [(19,9),(19,9),(15,13),(24,4)] := grow (k := 5) [84608008,17041423,117966343,68485123] g476 g492 g504
private theorem g506 : Wins 4 [(7,6),(2,1)] := grow (k := 3) [67371523,16908288] g8 g30 g78
private theorem g507 : Wins 2 [(1,1),(3,1),(2,1)] := grow (k := 1) [16842752,16908289,258] g0 one g2
private theorem g508 : Wins 2 [(3,1),(1,1),(2,1)] := grow (k := 1) [16908289,16842752,258] g0 one g14
private theorem g509 : Wins 3 [(3,2),(4,1),(4,1),(2,2)] := grow (k := 2) [33751040,196865,65795,16777474] g507 g508 g5
private theorem g510 : Wins 4 [(7,3),(6,2),(4,1),(9,2)] := grow (k := 3) [33816835,33947648,262400,131591] g251 g509 g359
private theorem g511 : Wins 3 [(5,2),(4,2)] := grow (k := 2) [33751042,16843011] g35 g248 g20
private theorem g512 : Wins 4 [(3,2),(9,4)] := grow (k := 3) [515,33817093] g66 g511 g37
private theorem g513 : Wins 5 [(9,9),(10,6)] := grow (k := 4) [50464263,67699201] g506 g510 g512
private theorem g514 : Wins 6 [(9,9),(24,15)] := grow (k := 5) [2313,151913994] g513 g146 g49
private theorem g515 : Wins 7 [(28,28),(37,19)] := grow (k := 6) [151589651,253232141] g469 g505 g514
private theorem g516 : Wins 5 [(2,2)] := grow (k := 4) [33554434] blank g99 blank
private theorem g517 : Wins 5 [(9,2),(14,2)] := grow (k := 4) [34144256,526] g95 blank g100
private theorem g518 : Wins 6 [(16,11)] := grow (k := 5) [151912962] g516 g517 g49
private theorem g519 : Wins 3 [(3,2),(6,2)] := grow (k := 2) [33685505,16974083] g35 g198 g4
private theorem g520 : Wins 3 [(4,3),(4,2),(2,1)] := grow (k := 2) [16843267,33751041,258] g31 g29 g16
private theorem g521 : Wins 4 [(7,6),(7,2)] := grow (k := 3) [67371523,66054] g519 g520 g32
private theorem g522 : Wins 5 [(11,11),(7,2)] := grow (k := 4) [84149767,519] g521 g108 g48
private theorem g523 : Wins 2 [(1,1),(2,1),(2,2),(2,1)] := grow (k := 1) [16777217,16908288,16843009,258] g2 g3 g14
private theorem g524 : Wins 3 [(3,1),(4,3),(4,2),(3,1)] := grow (k := 2) [65794,16908802,33751041,259] g57 g523 g103
private theorem g525 : Wins 4 [(6,3),(7,6),(8,1)] := grow (k := 3) [66309,67371523,17104899] g356 g524 g134
private theorem g526 : Wins 2 [(3,1),(2,1),(1,1)] := grow (k := 1) [16908289,258,16842752] g0 one g14
private theorem g527 : Wins 3 [(3,1),(5,3),(4,1),(1,1)] := grow (k := 2) [259,33751298,16908290,257] g526 g19 g31
private theorem g528 : Wins 2 [(1,1),(2,1),(3,1),(1,1),(2,1)] := grow (k := 1) [16842752,16908288,65794,257,131328] g14 g2 g2
private theorem g529 : Wins 2 [(1,1),(1,1),(2,1),(1,1),(2,1),(1,1),(1,1)] := grow (k := 1) [16842752,16842752,16777218,16842752,258,16777217,257] g14 g14 g3
private theorem g530 : Wins 3 [(2,2),(3,2),(3,1),(1,1),(2,2),(4,1),(5,1)] := grow (k := 2) [16843009,16843010,259,257,16777474,16973825,17039361] g528 g529 g352
private theorem g531 : Wins 2 [(1,1),(2,1),(2,1),(2,1),(2,1)] := grow (k := 1) [16842752,16842753,16842753,65793,258] g2 g3 g3
private theorem g532 : Wins 3 [(3,2),(3,2),(6,1),(4,2)] := grow (k := 2) [16908545,515,17039362,16908546] g205 g531 g358
private theorem g533 : Wins 4 [(5,2),(6,3),(5,3),(7,1),(6,2),(8,1),(6,1)] := grow (k := 3) [33751042,33751299,773,17170433,33816578,262404,327937] g527 g530 g532
private theorem g534 : Wins 2 [(2,1),(2,1),(4,1)] := grow (k := 1) [16842753,258,16908290] g0 g2 g2
private theorem g535 : Wins 3 [(5,3),(2,1),(6,1)] := grow (k := 2) [33751298,258,131332] g534 g19 g5
private theorem g536 : Wins 4 [(9,5),(5,3),(2,1),(6,1)] := grow (k := 3) [33817349,50659328,258,262] g535 g21 g310
private theorem g537 : Wins 5 [(11,5),(11,6),(9,7),(14,2)] := grow (k := 4) [84475906,50660102,16909831,17170696] g525 g533 g536
private theorem g538 : Wins 2 [(2,1),(2,1),(1,1)] := grow (k := 1) [16908288,258,16842752] g0 blank g14
private theorem g539 : Wins 3 [(4,2),(4,1),(4,1)] := grow (k := 2) [33751041,16908290,65795] g35 g538 g31
private theorem g540 : Wins 4 [(6,5),(5,4)] := grow (k := 3) [67371266,66564] g222 g539 g32
private theorem g541 : Wins 5 [(6,5),(14,9)] := grow (k := 4) [84279296,67437833] g38 g46 g540
private theorem g542 : Wins 6 [(17,16),(21,11)] := grow (k := 5) [84282123,151912967] g522 g537 g541
private theorem g543 : Wins 4 [(7,1),(6,2)] := grow (k := 3) [263,33947648] g93 blank g70
private theorem g544 : Wins 5 [(9,7)] := grow (k := 4) [16909831] g33 g543 g96
private theorem g545 : Wins 4 [(7,6),(3,2)] := grow (k := 3) [67371523,515] g232 g30 g32
private theorem g546 : Wins 3 [(3,1),(5,1),(7,2)] := grow (k := 2) [16908289,65796,17039619] g116 g352 g114
private theorem g547 : Wins 2 [(2,1),(1,1),(2,2),(1,1),(1,1)] := grow (k := 1) [258,16842752,16843009,16842752,16777217] g14 g3 g3
private theorem g548 : Wins 3 [(3,2),(4,1),(3,1),(5,2),(2,2)] := grow (k := 2) [515,16908290,65794,33751042,16843009] g56 g547 g207
private theorem g549 : Wins 4 [(7,3),(6,3),(5,3),(9,2)] := grow (k := 3) [33816835,50659329,33554693,131591] g546 g548 g310
private theorem g550 : Wins 5 [(10,9),(12,7)] := grow (k := 4) [50529799,84476419] g545 g549 g145
private theorem g551 : Wins 5 [(12,10)] := grow (k := 4) [67438087] g33 g223 g48
private theorem g552 : Wins 6 [(21,17)] := grow (k := 5) [168560393] g544 g550 g551
private theorem g553 : Wins 7 [(37,28)] := grow (k := 6) [286591760] g518 g542 g552
private theorem g554 : Wins 8 [(65,47)] := grow (k := 7) [472191772] g461 g515 g553
private theorem g555 : Wins 9 [(112,80)] := grow (k := 8) [792797487] g159 g455 g554
private theorem g556 : Wins 4 [(4,3)] := grow (k := 3) [16777732] g37 g154 blank
private theorem g557 : Wins 4 [(9,1)] := grow (k := 3) [17301505] blank one g131
private theorem g558 : Wins 5 [(9,1),(13,4)] := grow (k := 4) [17367040,197642] g54 g556 g557
private theorem g559 : Wins 5 [(13,9)] := grow (k := 4) [67372297] g38 g176 g458
private theorem g560 : Wins 6 [(14,13)] := grow (k := 5) [151847937] g156 g558 g559
private theorem g561 : Wins 3 [(4,1),(4,1),(5,1)] := grow (k := 2) [260,16973825,17039361] g26 g115 g25
private theorem g562 : Wins 4 [(5,5),(5,4)] := grow (k := 3) [67371265,16777989] g225 g561 g32
private theorem g563 : Wins 5 [(5,5),(14,9)] := grow (k := 4) [84213760,67437833] g38 g46 g562
private theorem g564 : Wins 2 [(3,1),(2,1),(2,1),(1,1),(1,1)] := grow (k := 1) [65794,16908288,131328,16842752,257] g14 g2 g14
private theorem g565 : Wins 3 [(3,2),(7,1),(4,2),(2,1),(3,1)] := grow (k := 2) [515,17039363,16908546,65793,16908289] g56 g564 g161
private theorem g566 : Wins 4 [(7,3),(11,3),(4,3)] := grow (k := 3) [50659330,17039879,33751297] g170 g565 g479
private theorem g567 : Wins 3 [(3,1),(2,2),(2,2),(5,3)] := grow (k := 2) [259,33619969,514,33751298] g277 g57 g103
private theorem g568 : Wins 2 [(2,1),(2,1),(1,1),(1,1),(1,1),(1,1),(1,1)] := grow (k := 1) [16777218,258,16842752,16842752,16842752,16777217,257] g14 g14 g3
private theorem g569 : Wins 2 [(2,1),(1,1),(4,1),(1,1),(1,1)] := grow (k := 1) [258,16842752,16908290,16777217,257] g14 g14 g2
private theorem g570 : Wins 3 [(2,2),(3,2),(4,1),(5,1),(2,1),(2,1),(2,2)] := grow (k := 2) [33619969,16843010,260,17039361,16842753,258,16843009] g371 g568 g569
private theorem g571 : Wins 3 [(5,2),(4,2),(6,1),(1,1)] := grow (k := 2) [16974082,66051,17039362,257] g207 g255 g25
private theorem g572 : Wins 4 [(7,2),(7,3),(11,1),(3,3),(4,2),(5,3)] := grow (k := 3) [33882114,33816835,17170437,16843266,131586,773] g567 g570 g571
private theorem g573 : Wins 3 [(5,2),(4,3),(2,1),(2,1)] := grow (k := 2) [131587,33751297,16908288,258] g192 g315 g31
private theorem g574 : Wins 3 [(4,2),(6,2),(3,1)] := grow (k := 2) [33751041,16908548,259] g116 g358 g31
private theorem g575 : Wins 4 [(9,5),(7,2),(3,1),(5,2)] := grow (k := 3) [33817349,33947649,16973824,66052] g195 g573 g574
private theorem g576 : Wins 5 [(9,5),(14,5),(14,4),(9,5)] := grow (k := 4) [84475904,34013959,16974603,33882884] g566 g572 g575
private theorem g577 : Wins 5 [(14,9),(5,4)] := grow (k := 4) [67437833,67436544] g38 g46 g227
private theorem g578 : Wins 6 [(19,14),(19,13)] := grow (k := 5) [151913733,67438862] g563 g576 g577
private theorem g579 : Wins 6 [(19,19)] := grow (k := 5) [185272328] g231 g243 g109
private theorem g580 : Wins 7 [(33,32)] := grow (k := 6) [320015630] g560 g578 g579
private theorem g581 : Wins 3 [(4,2),(2,1)] := grow (k := 2) [16843011,258] g24 g36 one
private theorem g582 : Wins 4 [(9,5),(2,1)] := grow (k := 3) [50659844,258] g581 g17 g6
private theorem g583 : Wins 3 [(5,1),(2,1)] := grow (k := 2) [17039361,258] g1 one g26
private theorem g584 : Wins 3 [(4,1),(2,1),(3,1),(4,1)] := grow (k := 2) [17039360,258,16973824,260] g114 blank g116
private theorem g585 : Wins 3 [(5,1),(3,1),(5,1)] := grow (k := 2) [17039361,16973824,65796] g26 g115 g116
private theorem g586 : Wins 4 [(9,1),(5,1),(5,2),(9,1)] := grow (k := 3) [17104900,261,16974082,17104900] g583 g584 g585
private theorem g587 : Wins 3 [(1,1),(4,2)] := grow (k := 2) [257,16843011] g118 g36 one
private theorem g588 : Wins 4 [(1,1),(9,5)] := grow (k := 3) [257,50659844] g587 g17 g6
private theorem g589 : Wins 5 [(10,6),(11,6)] := grow (k := 4) [16844041,84476162] g582 g586 g588
private theorem g590 : Wins 6 [(24,15),(11,6)] := grow (k := 5) [151913994,1547] g589 g146 g49
private theorem g591 : Wins 4 [(7,3),(7,6)] := grow (k := 3) [131845,67371523] g356 g412 g32
private theorem g592 : Wins 3 [(4,2),(4,3),(3,2),(1,1)] := grow (k := 2) [16908546,33751297,515,16842752] g214 g298 g207
private theorem g593 : Wins 3 [(3,1),(3,2),(5,3)] := grow (k := 2) [16908289,515,33751298] g31 g410 g103
private theorem g594 : Wins 4 [(3,1),(7,6),(7,3),(6,1)] := grow (k := 3) [16973824,33752068,50659330,65797] g134 g592 g593
private theorem g595 : Wins 3 [(3,2),(4,3),(4,2),(1,1)] := grow (k := 2) [515,33751297,16908546,16842752] g192 g255 g56
private theorem g596 : Wins 4 [(7,3),(7,6),(6,1)] := grow (k := 3) [131845,67371523,17104897] g356 g595 g134
private theorem g597 : Wins 5 [(8,3),(14,9),(8,6),(6,1)] := grow (k := 4) [50790401,101122823,67079,17170432] g591 g594 g596
private theorem g598 : Wins 3 [(4,2),(3,3),(3,2),(4,1)] := grow (k := 2) [16908546,33685761,515,16973825] g214 g483 g57
private theorem g599 : Wins 3 [(5,2),(3,3),(5,1)] := grow (k := 2) [16974082,16777731,17039361] g103 g382 g25
private theorem g600 : Wins 4 [(9,2),(4,2),(4,3),(6,5),(9,1)] := grow (k := 3) [33882116,516,772,50528771,17104900] g438 g598 g599
private theorem g601 : Wins 3 [(7,2),(4,1),(1,1),(2,1),(1,1),(2,1),(3,1)] := grow (k := 2) [17039619,260,16842752,65793,16842752,65793,16973824] g260 g260 g285
private theorem g602 : Wins 2 [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(3,1)] := grow (k := 1) [16842752,16842752,16777217,257,257,257,16842754] g3 g2 g3
private theorem g603 : Wins 2 [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] := grow (k := 1) [16842752,16842752,16842752,16777217,16777217,16777217,257,257,257] g3 g3 g3
private theorem g604 : Wins 3 [(2,1),(1,1),(2,1),(3,1),(2,1),(2,1),(2,1),(3,1),(2,2),(3,1),(3,1)] := grow (k := 2) [16908288,257,65793,16908289,65793,65793,65793,16908289,16843009,16908289,259] g602 g603 g433
private theorem g605 : Wins 2 [(3,1),(1,1),(2,1),(2,1),(1,1)] := grow (k := 1) [65794,16842752,16908288,131328,257] g14 g2 g2
private theorem g606 : Wins 3 [(7,1),(3,2),(2,1),(3,2),(3,2)] := grow (k := 2) [17039363,16908545,16908288,16843010,515] g254 g605 g236
private theorem g607 : Wins 4 [(9,1),(7,2),(5,1),(4,3),(4,2),(4,3),(5,3),(6,1)] := grow (k := 3) [17235970,519,65796,33751297,16908546,33751297,33751298,196867] g601 g604 g606
private theorem g608 : Wins 3 [(3,3),(5,2),(3,1),(2,1),(3,1)] := grow (k := 2) [33685761,16974082,259,16908288,259] g367 g298 g19
private theorem g609 : Wins 4 [(8,5),(7,1),(4,1),(4,3),(5,3)] := grow (k := 3) [50659843,17039363,260,33751297,773] g193 g608 g479
private theorem g610 : Wins 5 [(8,5),(16,3),(9,1),(8,5),(9,6),(6,5),(15,1)] := grow (k := 4) [84410368,17236489,17039365,50594308,50660100,1286,393481] g600 g607 g609
private theorem g611 : Wins 3 [(6,2),(4,2)] := grow (k := 2) [16908548,33751041] g26 g161 g103
private theorem g612 : Wins 3 [(2,1),(4,3),(5,2),(2,1)] := grow (k := 2) [16908288,33751297,131587,258] g205 g187 g103
private theorem g613 : Wins 4 [(7,2),(9,5),(5,2)] := grow (k := 3) [66054,50659844,33816577] g611 g612 g195
private theorem g614 : Wins 3 [(4,1),(5,1),(7,2)] := grow (k := 2) [16973825,65796,17039619] g116 g352 g25
private theorem g615 : Wins 3 [(4,2),(3,1),(5,1),(4,1),(3,2)] := grow (k := 2) [16908546,16908289,16973826,16908290,515] g103 g211 g419
private theorem g616 : Wins 3 [(3,2),(4,1),(5,3)] := grow (k := 2) [515,16908290,33751298] g31 g57 g103
private theorem g617 : Wins 4 [(7,3),(9,2),(5,3),(10,2)] := grow (k := 3) [33751300,17039621,50659328,197127] g614 g615 g616
private theorem g618 : Wins 3 [(2,2),(7,1),(7,1),(3,2)] := grow (k := 2) [16843009,17039363,16973828,515] g16 g352 g266
private theorem g619 : Wins 3 [(7,2),(3,1)] := grow (k := 2) [17039619,16973824] g35 g25 g116
private theorem g620 : Wins 4 [(9,3),(10,3)] := grow (k := 3) [34013442,16974343] g73 g618 g619
private theorem g621 : Wins 5 [(16,5),(9,5),(15,5)] := grow (k := 4) [50921991,1289,50987525] g613 g617 g620
private theorem g622 : Wins 6 [(24,8),(15,9),(17,11),(21,6)] := grow (k := 5) [84935432,67854,84477448,84869382] g597 g610 g621
private theorem g623 : Wins 2 [(2,1),(1,1),(1,1)] := grow (k := 1) [16908288,257,16842752] one blank g14
private theorem g624 : Wins 2 [(2,2),(1,1)] := grow (k := 1) [16843009,257] g11 g11 one
private theorem g625 : Wins 3 [(2,1),(3,2),(2,2)] := grow (k := 2) [258,33685505,16843009] g39 g623 g624
private theorem g626 : Wins 4 [(6,2),(7,2),(9,2)] := grow (k := 3) [66053,197124,34013186] g511 g625 g82
private theorem g627 : Wins 5 [(9,8),(9,7)] := grow (k := 4) [101122562,33555721] g18 g626 g33
private theorem g628 : Wins 6 [(9,8),(21,17)] := grow (k := 5) [2057,168560393] g627 g550 g551
private theorem g629 : Wins 7 [(33,23),(32,23)] := grow (k := 6) [134811416,286590475] g590 g622 g628
private theorem g630 : Wins 3 [(3,2),(4,3)] := grow (k := 2) [33685505,16843267] g5 g65 g624
private theorem g631 : Wins 3 [(3,3),(4,2),(4,1),(3,2)] := grow (k := 2) [33685761,16908546,16973825,515] g254 g483 g315
private theorem g632 : Wins 3 [(4,2),(4,3),(2,1)] := grow (k := 2) [33751041,16843267,258] g31 g65 g20
private theorem g633 : Wins 4 [(4,2),(7,5),(6,4)] := grow (k := 3) [33816576,50594307,16909060] g630 g631 g632
private theorem g634 : Wins 5 [(11,4),(11,11)] := grow (k := 4) [67698690,84149767] g33 g633 g176
private theorem g635 : Wins 6 [(11,4),(19,19)] := grow (k := 5) [67829760,185272328] g231 g243 g634
private theorem g636 : Wins 2 [(3,1),(1,1),(1,1)] := grow (k := 1) [16908289,257,16842752] one one g14
private theorem g637 : Wins 3 [(4,1),(7,1),(2,2)] := grow (k := 2) [260,17039363,16843009] g347 g636 g347
private theorem g638 : Wins 4 [(5,4),(9,3)] := grow (k := 3) [67371009,16908807] g82 g637 g78
private theorem g639 : Wins 5 [(11,11),(9,3)] := grow (k := 4) [84149767,50921472] g33 g108 g638
private theorem g640 : Wins 3 [(2,2),(7,2)] := grow (k := 2) [514,17039619] g4 g25 g26
private theorem g641 : Wins 3 [(2,2),(2,2),(3,2),(7,1),(3,2)] := grow (k := 2) [33685504,16777474,16908545,16973828,515] g214 g482 g315
private theorem g642 : Wins 3 [(2,2),(7,2),(3,1)] := grow (k := 2) [514,17039619,16973824] g4 g25 g116
private theorem g643 : Wins 4 [(4,4),(10,2),(10,3)] := grow (k := 3) [33686018,34013187,16974343] g640 g641 g642
private theorem g644 : Wins 3 [(6,1),(5,1),(8,1)] := grow (k := 2) [131332,16973826,17039364] g26 g534 g25
private theorem g645 : Wins 3 [(5,1),(5,1),(5,1),(2,2),(1,1)] := grow (k := 2) [16973826,16908291,65796,16777474,257] g401 g104 g24
private theorem g646 : Wins 4 [(11,1),(4,1),(10,2),(9,2),(9,1)] := grow (k := 3) [327942,17039360,17105157,34013186,65800] g644 g645 g614
private theorem g647 : Wins 5 [(11,1),(5,4),(19,4),(9,1),(10,3)] := grow (k := 4) [16777227,66564,34144778,16777225,778] g643 g646 g100
private theorem g648 : Wins 3 [(8,1),(1,1)] := grow (k := 2) [17039364,257] one g26 g26
private theorem g649 : Wins 3 [(4,1),(2,1),(7,1)] := grow (k := 2) [260,16908288,17039363] g26 g35 g114
private theorem g650 : Wins 4 [(12,1),(8,3)] := grow (k := 3) [262408,34013441] g648 g649 g82
private theorem g651 : Wins 4 [(8,1),(10,1)] := grow (k := 3) [264,17301506] g131 g90 g131
private theorem g652 : Wins 5 [(20,4),(10,1)] := grow (k := 4) [17302284,17432576] g86 g650 g651
private theorem g653 : Wins 6 [(12,11),(25,4),(19,4),(19,4)] := grow (k := 5) [68363,68419589,1246208,17433353] g639 g647 g652
private theorem g654 : Wins 5 [(10,4),(4,4)] := grow (k := 4) [67764224,1028] g458 blank g54
private theorem g655 : Wins 6 [(25,12),(4,4)] := grow (k := 5) [135201802,1028] g654 g68 g80
private theorem g656 : Wins 7 [(36,16),(23,23)] := grow (k := 6) [202966027,67375891] g635 g653 g655
private theorem g657 : Wins 8 [(36,16),(56,55)] := grow (k := 7) [270794752,387391521] g580 g629 g656
private theorem g658 : Wins 3 [(1,1),(8,1),(1,1)] := grow (k := 2) [257,17039364,16842752] one g26 g347
private theorem g659 : Wins 3 [(7,1),(2,1),(5,1)] := grow (k := 2) [17039363,16908288,65796] g26 g36 g44
private theorem g660 : Wins 4 [(1,1),(15,1),(6,3)] := grow (k := 3) [257,459016,33882369] g658 g659 g47
private theorem g661 : Wins 5 [(1,1),(15,1),(15,8),(4,2)] := grow (k := 4) [257,271,84476678,33816576] g660 g79 g242
private theorem g662 : Wins 3 [(4,1),(5,2),(3,2),(5,1)] := grow (k := 2) [16908290,16974082,515,16973826] g103 g419 g198
private theorem g663 : Wins 4 [(9,3),(5,3),(7,4)] := grow (k := 3) [17105412,773,50659586] g136 g662 g415
private theorem g664 : Wins 3 [(3,3),(4,2),(4,2)] := grow (k := 2) [50462721,16908546,66051] g103 g139 g31
private theorem g665 : Wins 3 [(4,1),(3,1),(3,2),(3,2),(4,1),(2,2)] := grow (k := 2) [131330,259,33751040,16843010,131330,33619969] g255 g211 g192
private theorem g666 : Wins 3 [(5,1),(5,3),(2,2),(2,1)] := grow (k := 2) [131331,33751298,514,16908288] g15 g57 g31
private theorem g667 : Wins 4 [(9,1),(6,3),(5,5),(6,3),(4,2)] := grow (k := 3) [17104900,50659329,33686275,16908804,516] g664 g665 g666
private theorem g668 : Wins 3 [(1,1),(4,2),(4,1),(6,2)] := grow (k := 2) [257,66051,16973825,17039618] g205 g482 g25
private theorem g669 : Wins 3 [(5,1),(4,4)] := grow (k := 2) [65796,50462978] g44 g205 g5
private theorem g670 : Wins 4 [(6,1),(6,5),(13,2)] := grow (k := 3) [17104897,67371266,393735] g73 g668 g669
private theorem g671 : Wins 5 [(15,4),(11,8),(7,4),(17,2)] := grow (k := 4) [17171209,84280069,1031,34406404] g663 g667 g670
private theorem g672 : Wins 3 [(4,2),(4,3)] := grow (k := 2) [33751041,16843267] g5 g65 g20
private theorem g673 : Wins 4 [(4,2),(9,2),(8,5)] := grow (k := 3) [516,33947651,33817348] g672 g334 g611
private theorem g674 : Wins 2 [(4,1),(1,1),(1,1)] := grow (k := 1) [16908290,257,16842752] one g0 g14
private theorem g675 : Wins 3 [(5,1),(4,3),(2,1)] := grow (k := 2) [17039361,16843267,16842753] g5 g174 g674
private theorem g676 : Wins 3 [(4,1),(7,2)] := grow (k := 2) [260,17039619] g116 g25 g26
private theorem g677 : Wins 4 [(9,4),(8,2)] := grow (k := 3) [17040133,34013185] g6 g675 g676
private theorem g678 : Wins 5 [(11,4),(17,7)] := grow (k := 4) [67698690,34080009] g38 g673 g677
private theorem g679 : Wins 6 [(1,1),(15,1),(26,12),(21,9)] := grow (k := 5) [257,271,67831823,118555140] g661 g671 g678
private theorem g680 : Wins 2 [(1,1),(3,2),(1,1)] := grow (k := 1) [257,16908545,257] g3 g2 g0
private theorem g681 : Wins 3 [(2,1),(5,2),(4,2),(4,1)] := grow (k := 2) [16842753,33751042,16843011,260] g25 g424 g680
private theorem g682 : Wins 3 [(3,2),(4,4)] := grow (k := 2) [515,50462978] g31 g31 g5
private theorem g683 : Wins 4 [(4,2),(12,2),(6,5)] := grow (k := 3) [33751041,328199,67371266] g27 g681 g682
private theorem g684 : Wins 3 [(2,1),(3,1),(4,1),(6,1),(5,2)] := grow (k := 2) [16842753,65794,260,17039362,16974082] g358 g200 g266
private theorem g685 : Wins 2 [(2,1),(1,1),(3,1),(3,1)] := grow (k := 1) [258,257,16908289,16842754] g14 g2 g14
private theorem g686 : Wins 2 [(2,1),(1,1),(2,1),(1,1),(1,1),(2,1)] := grow (k := 1) [16908288,16842752,131328,16777217,257,258] g2 g14 g14
private theorem g687 : Wins 2 [(1,1),(3,1),(3,1),(2,1)] := grow (k := 1) [257,16908289,16842754,258] g2 g2 g14
private theorem g688 : Wins 3 [(3,2),(3,1),(3,1),(4,1),(4,1),(4,1),(3,1)] := grow (k := 2) [16843010,131329,259,16973825,16973825,16908290,259] g685 g686 g687
private theorem g689 : Wins 3 [(2,1),(3,3),(4,1),(8,1),(3,1)] := grow (k := 2) [16908288,33685761,16973825,262404,259] g266 g209 g57
private theorem g690 : Wins 4 [(2,1),(5,4),(7,2),(12,1),(7,2),(6,1),(5,2)] := grow (k := 3) [16908288,50528514,17039619,17301508,16974084,262,517] g684 g688 g689
private theorem g691 : Wins 3 [(7,2),(2,2),(2,1)] := grow (k := 2) [17039619,514,258] g277 g25 g26
private theorem g692 : Wins 2 [(2,1),(2,1),(3,1)] := grow (k := 1) [16908288,131328,65794] g0 g14 g0
private theorem g693 : Wins 3 [(2,1),(3,2),(5,2),(1,1)] := grow (k := 2) [258,33685505,16974082,257] g538 g692 g4
private theorem g694 : Wins 3 [(5,3),(6,1)] := grow (k := 2) [33751298,131332] g114 g19 g5
private theorem g695 : Wins 4 [(8,2),(7,5),(7,1),(2,1)] := grow (k := 3) [66055,50659842,17170433,258] g691 g693 g694
private theorem g696 : Wins 5 [(9,2),(11,7),(19,3),(8,6)] := grow (k := 4) [34078721,84345348,17236492,16909574] g683 g690 g695
private theorem g697 : Wins 3 [(1,1),(2,1),(6,1),(5,3),(2,1)] := grow (k := 2) [257,16908288,131332,33751298,258] g300 g57 g103
private theorem g698 : Wins 3 [(2,1),(5,2),(4,3),(2,1),(1,1)] := grow (k := 2) [16908288,131587,33751297,258,16842752] g192 g315 g207
private theorem g699 : Wins 4 [(1,1),(2,1),(8,1),(9,5),(5,3),(3,2)] := grow (k := 3) [257,258,131334,33817349,50659328,16843010] g697 g698 g58
private theorem g700 : Wins 2 [(3,1),(3,1),(1,1),(2,1)] := grow (k := 1) [16908289,16842754,257,258] g2 g2 g14
private theorem g701 : Wins 3 [(6,2),(3,1),(4,1),(1,1),(3,2),(1,1)] := grow (k := 2) [16974083,16908289,260,257,33685505,257] g260 g700 g15
private theorem g702 : Wins 2 [(1,1),(2,1),(1,1),(2,1),(1,1),(1,1),(1,1)] := grow (k := 1) [16842752,16777218,16842752,258,16842752,16777217,257] g14 g14 g3
private theorem g703 : Wins 2 [(4,1),(3,1),(1,1),(1,1)] := grow (k := 1) [16908290,65794,16842752,257] g14 g14 g14
private theorem g704 : Wins 3 [(2,1),(5,1),(5,1),(1,1),(4,1),(3,2),(2,2)] := grow (k := 2) [258,17039361,16973826,16777217,260,16843010,16843009] g371 g702 g703
private theorem g705 : Wins 2 [(1,1),(1,1),(1,1),(1,1),(2,1),(3,1)] := grow (k := 1) [16842752,16842752,16777217,257,258,16842754] g2 g2 g3
private theorem g706 : Wins 3 [(2,1),(5,1),(4,1),(2,2),(4,3)] := grow (k := 2) [16908288,65796,65795,16843009,33751297] g703 g705 g214
private theorem g707 : Wins 4 [(2,1),(6,2),(7,1),(8,1),(9,1),(5,2),(5,4),(4,3),(1,1)] := grow (k := 3) [16908288,518,17104898,327939,327940,17039617,33686019,50593792,257] g701 g704 g706
private theorem g708 : Wins 3 [(3,2),(4,4),(3,1)] := grow (k := 2) [515,50462978,16908289] g31 g56 g31
private theorem g709 : Wins 3 [(1,1),(3,2),(5,3),(3,1),(2,1)] := grow (k := 2) [16842752,515,33751298,16908289,65793] g56 g429 g205
private theorem g710 : Wins 2 [(1,1),(2,1),(4,1)] := grow (k := 1) [16842752,258,16908290] g0 g0 g2
private theorem g711 : Wins 3 [(1,1),(5,3),(6,1)] := grow (k := 2) [257,33751298,131332] g710 g19 g5
private theorem g712 : Wins 4 [(2,1),(7,6),(9,1),(4,4),(5,1)] := grow (k := 3) [16842753,50660098,17170435,1028,131331] g708 g709 g711
private theorem g713 : Wins 5 [(4,1),(1,1),(9,7),(17,2),(11,5),(9,7),(3,2),(6,1)] := grow (k := 4) [16908290,257,101122306,17367304,132361,67371781,515,17104897] g699 g707 g712
private theorem g714 : Wins 3 [(8,1),(4,2)] := grow (k := 2) [17039364,66051] g5 g44 g26
private theorem g715 : Wins 3 [(4,1),(4,2),(6,2)] := grow (k := 2) [16973825,66051,17039618] g31 g201 g25
private theorem g716 : Wins 4 [(12,1),(10,4)] := grow (k := 3) [262408,33948164] g714 g715 g70
private theorem g717 : Wins 3 [(4,1),(5,3),(4,1)] := grow (k := 2) [16908290,33751298,260] g114 g57 g103
private theorem g718 : Wins 3 [(1,1),(4,2),(6,1),(5,1),(3,2),(1,1)] := grow (k := 2) [16842752,16908546,17039362,16908291,515,257] g207 g298 g234
private theorem g719 : Wins 3 [(4,1),(6,1),(6,2),(2,1)] := grow (k := 2) [260,17039362,16974083,16842753] g116 g382 g274
private theorem g720 : Wins 4 [(5,1),(6,1),(10,3),(7,4),(5,1)] := grow (k := 3) [17039361,17170432,33947908,16909061,65796] g717 g718 g719
private theorem g721 : Wins 3 [(2,1),(3,2),(5,2),(3,3)] := grow (k := 2) [16908288,515,16974082,33685761] g56 g255 g187
private theorem g722 : Wins 4 [(8,1),(7,3),(8,5)] := grow (k := 3) [131334,50659330,33751813] g87 g721 g356
private theorem g723 : Wins 5 [(13,1),(18,1),(17,7),(9,5)] := grow (k := 4) [17301509,393484,50791434,84410369] g716 g720 g722
private theorem g724 : Wins 6 [(17,1),(19,1),(26,9),(20,12),(21,3),(9,6)] := grow (k := 5) [17629188,17956865,118555145,84477707,131859,67080] g696 g713 g723
private theorem g725 : Wins 2 [(3,1),(2,1),(2,1),(1,1)] := grow (k := 1) [65794,16908288,131328,257] g14 g2 g0
private theorem g726 : Wins 3 [(4,3),(4,2),(3,1)] := grow (k := 2) [16843267,33751041,65794] g31 g725 g16
private theorem g727 : Wins 4 [(7,6),(6,3)] := grow (k := 3) [67371523,66309] g407 g726 g32
private theorem g728 : Wins 2 [(2,1),(2,1),(2,1)] := grow (k := 1) [16908288,131328,258] g0 g0 g0
private theorem g729 : Wins 3 [(2,1),(4,4),(3,1)] := grow (k := 2) [258,50462978,65794] g728 g56 g5
private theorem g730 : Wins 4 [(7,4),(6,5),(3,1)] := grow (k := 3) [16909061,67371266,16973824] g219 g221 g729
private theorem g731 : Wins 5 [(12,10),(5,1),(6,3)] := grow (k := 4) [67438087,16908291,774] g727 g730 g244
private theorem g732 : Wins 3 [(4,3),(7,1)] := grow (k := 2) [16843267,17039363] g5 g105 g180
private theorem g733 : Wins 3 [(2,1),(4,2),(3,3),(6,1)] := grow (k := 2) [258,66051,33685761,16973827] g207 g298 g4
private theorem g734 : Wins 4 [(5,2),(4,3),(7,5),(13,1)] := grow (k := 3) [33816577,50593792,33751812,393479] g732 g733 g438
private theorem g735 : Wins 3 [(3,3),(5,2),(3,2),(2,1)] := grow (k := 2) [33685761,16974082,515,16908288] g254 g298 g19
private theorem g736 : Wins 2 [(1,1),(2,2),(2,1),(2,1)] := grow (k := 1) [16777217,16843009,16908288,258] g2 g3 g2
private theorem g737 : Wins 2 [(2,2),(2,1),(1,1),(2,1)] := grow (k := 1) [16843009,16908288,16777217,258] g2 g3 g2
private theorem g738 : Wins 3 [(3,2),(3,2),(2,2),(3,2),(2,1),(3,1)] := grow (k := 2) [33685505,16908545,514,16843010,16908288,65794] g736 g237 g737
private theorem g739 : Wins 3 [(2,2),(2,1),(5,3),(5,1)] := grow (k := 2) [514,16908288,33751298,131331] g315 g19 g103
private theorem g740 : Wins 4 [(5,5),(7,2),(4,4),(6,3),(5,1),(2,1)] := grow (k := 3) [33686275,131589,33620483,50659329,17104896,258] g735 g738 g739
private theorem g741 : Wins 5 [(12,7),(10,7),(8,5),(15,1)] := grow (k := 4) [84345349,67502852,66823,131341] g734 g740 g108
private theorem g742 : Wins 3 [(6,1),(2,1),(6,2)] := grow (k := 2) [17039362,258,16974083] g22 g198 g116
private theorem g743 : Wins 3 [(1,1),(4,2),(4,1),(6,1),(3,2)] := grow (k := 2) [257,16908546,16908290,17039362,515] g254 g220 g534
private theorem g744 : Wins 3 [(4,4),(3,1)] := grow (k := 2) [50462978,259] g22 g31 g5
private theorem g745 : Wins 4 [(7,1),(6,5),(9,3)] := grow (k := 3) [65798,67371266,16974342] g742 g743 g744
private theorem g746 : Wins 5 [(7,7),(15,8)] := grow (k := 4) [16778759,84476678] g727 g745 g38
private theorem g747 : Wins 6 [(19,17),(20,9),(6,3)] := grow (k := 5) [117901836,135201029,774] g731 g741 g746
private theorem g748 : Wins 7 [(20,18),(15,1),(46,21),(27,12)] := grow (k := 6) [286458113,271,152308762,50727189] g679 g724 g747
private theorem g749 : Wins 3 [(3,2),(8,1),(4,2)] := grow (k := 2) [16908545,17039364,66051] g16 g234 g114
private theorem g750 : Wins 2 [(2,1),(2,2),(2,1),(1,1)] := grow (k := 1) [16908288,16843009,258,16777217] g2 g3 g14
private theorem g751 : Wins 3 [(4,3),(4,2),(4,1),(2,1)] := grow (k := 2) [16908802,33751041,65795,258] g19 g750 g103
private theorem g752 : Wins 4 [(7,6),(12,1),(5,2)] := grow (k := 3) [67371523,262408,66052] g749 g751 g32
private theorem g753 : Wins 3 [(4,3),(2,1),(2,1),(5,2)] := grow (k := 2) [33751297,16908288,258,131587] g254 g187 g31
private theorem g754 : Wins 4 [(7,5),(6,4),(2,1),(5,2),(4,2)] := grow (k := 3) [33751812,50594050,258,517,33816576] g753 g598 g412
private theorem g755 : Wins 3 [(4,1),(4,3),(4,2),(2,1)] := grow (k := 2) [65795,16908802,33751041,258] g277 g523 g103
private theorem g756 : Wins 4 [(5,4),(7,6),(4,2)] := grow (k := 3) [66564,67371523,33751041] g413 g755 g413
private theorem g757 : Wins 5 [(11,11),(7,6),(14,1),(9,4)] := grow (k := 4) [84149767,101122048,131340,33817093] g752 g754 g756
private theorem g758 : Wins 3 [(3,2),(5,3),(4,1)] := grow (k := 2) [515,33751298,16908290] g31 g19 g31
private theorem g759 : Wins 2 [(3,2),(1,1),(1,1),(1,1)] := grow (k := 1) [16908545,16842752,257,257] g3 g2 g14
private theorem g760 : Wins 3 [(5,3),(3,2),(1,1),(1,1),(2,2)] := grow (k := 2) [33751298,515,16842752,16842752,16843009] g207 g429 g759
private theorem g761 : Wins 3 [(3,2),(5,1),(2,1),(6,2)] := grow (k := 2) [33685505,65796,16908288,16974083] g116 g685 g315
private theorem g762 : Wins 4 [(3,2),(7,6),(6,1),(5,1),(2,1),(8,2)] := grow (k := 3) [515,50463493,17104897,65796,16908288,33947650] g758 g760 g761
private theorem g763 : Wins 3 [(4,1),(5,3),(3,2),(1,1),(1,1)] := grow (k := 2) [16908290,33751298,515,16842752,257] g207 g57 g207
private theorem g764 : Wins 2 [(1,1),(4,1),(1,1),(2,1),(1,1)] := grow (k := 1) [16842752,16908290,16777217,258,257] g14 g14 g2
private theorem g765 : Wins 3 [(4,1),(4,1),(3,2),(3,2),(3,2),(1,1)] := grow (k := 2) [196865,260,33751040,16908545,16843010,257] g764 g605 g56
private theorem g766 : Wins 4 [(5,3),(8,2),(7,3),(6,4),(1,1),(1,1),(1,1),(2,1)] := grow (k := 3) [50659328,17039620,131845,33751555,16842752,257,257,16842753] g763 g765 g366
private theorem g767 : Wins 3 [(3,2),(4,3),(3,1),(3,2)] := grow (k := 2) [33751040,16908802,259,16843010] g19 g750 g56
private theorem g768 : Wins 4 [(8,5),(4,3),(4,2),(3,1),(4,4)] := grow (k := 3) [50659843,772,33816576,259,33620483] g767 g735 g339
private theorem g769 : Wins 5 [(11,7),(11,9),(7,1),(6,1),(2,1),(4,2),(4,1),(9,2),(4,4)] := grow (k := 4) [84410883,50595335,65798,65797,258,33816576,16973825,66056,67371008] g762 g766 g768
private theorem g770 : Wins 3 [(3,2),(4,4),(1,1)] := grow (k := 2) [515,50462978,257] g56 g31 g5
private theorem g771 : Wins 3 [(3,2),(2,2),(4,1),(6,2)] := grow (k := 2) [16908545,33685504,260,16974083] g266 g367 g57
private theorem g772 : Wins 4 [(5,4),(5,4),(1,1),(13,2)] := grow (k := 3) [33686019,66564,257,34013190] g770 g771 g640
private theorem g773 : Wins 3 [(3,3),(2,2),(4,2),(2,1),(4,1)] := grow (k := 2) [33685761,16777474,66051,16908288,16973825] g254 g483 g315
private theorem g774 : Wins 3 [(3,2),(2,1),(5,3),(2,2)] := grow (k := 2) [515,16908288,33751298,16843009] g56 g429 g207
private theorem g775 : Wins 4 [(5,5),(5,4),(5,3),(4,4),(2,2)] := grow (k := 3) [50463235,33620484,50659328,16777988,33685504] g334 g773 g774
private theorem g776 : Wins 3 [(4,4),(3,2),(3,1)] := grow (k := 2) [50462978,515,16908289] g103 g56 g31
private theorem g777 : Wins 3 [(4,1),(4,1),(3,1),(2,1),(3,3),(5,1)] := grow (k := 2) [16908290,131330,16973824,258,33685761,65796] g209 g483 g187
private theorem g778 : Wins 3 [(1,1),(1,1),(5,3),(4,2)] := grow (k := 2) [16842752,257,33751298,66051] g254 g19 g16
private theorem g779 : Wins 4 [(5,5),(4,3),(8,4),(4,2)] := grow (k := 3) [16843780,16843267,50659587,33816576] g776 g777 g778
private theorem g780 : Wins 5 [(10,9),(9,7),(1,1),(15,2),(8,4),(4,2)] := grow (k := 4) [84214789,50594821,257,131597,67633152,33816576] g772 g775 g779
private theorem g781 : Wins 6 [(10,9),(20,18),(8,7),(16,1),(19,2),(9,4),(13,6)] := grow (k := 5) [151650304,118033163,16844295,131342,34537476,67633153,33817609] g757 g769 g780
private theorem g782 : Wins 3 [(1,1),(4,3),(3,2),(4,2)] := grow (k := 2) [16842752,33751297,515,16908546] g205 g255 g205
private theorem g783 : Wins 3 [(3,1),(4,1),(3,2),(3,2),(4,1),(2,2)] := grow (k := 2) [259,131330,33751040,16843010,131330,33619969] g139 g211 g192
private theorem g784 : Wins 3 [(4,3),(6,1),(3,2),(2,1)] := grow (k := 2) [16908802,196867,33751040,258] g19 g57 g103
private theorem g785 : Wins 4 [(5,4),(4,3),(6,1),(6,4),(6,3)] := grow (k := 3) [50594049,772,17170432,33751555,16908804] g782 g783 g784
private theorem g786 : Wins 3 [(3,3),(2,1),(5,2),(3,2)] := grow (k := 2) [33685761,16908288,16974082,515] g254 g298 g315
private theorem g787 : Wins 2 [(2,1),(2,1),(1,1),(1,1),(2,1),(1,1)] := grow (k := 1) [16908288,131328,16842752,16777217,258,257] g14 g14 g14
private theorem g788 : Wins 2 [(2,1),(1,1),(2,1),(1,1),(1,1),(1,1),(1,1)] := grow (k := 1) [16777218,16842752,258,16842752,16842752,16777217,257] g14 g14 g3
private theorem g789 : Wins 3 [(3,2),(3,2),(4,1),(2,1),(2,1),(2,1),(3,1),(2,1)] := grow (k := 2) [33751040,16843010,131330,16908288,65793,65793,65794,65793] g787 g788 g192
private theorem g790 : Wins 3 [(2,2),(4,4),(2,1),(4,1),(1,1)] := grow (k := 2) [514,50462978,16908288,65795,16842752] g315 g56 g56
private theorem g791 : Wins 4 [(5,5),(5,4),(4,2),(4,1),(6,2),(4,3)] := grow (k := 3) [33686275,67371009,16908546,17039360,66053,16843267] g786 g789 g790
private theorem g792 : Wins 2 [(1,1),(1,1),(2,1),(1,1),(1,1),(3,1)] := grow (k := 1) [16842752,16842752,258,16777217,257,16842754] g14 g2 g3
private theorem g793 : Wins 3 [(3,2),(2,2),(4,1),(4,1),(3,1),(6,1)] := grow (k := 2) [33751040,16843009,131330,65795,16908289,196867] g367 g792 g192
private theorem g794 : Wins 3 [(2,2),(1,1),(6,1),(3,2),(5,2)] := grow (k := 2) [16843009,16842752,17039362,515,16974082] g205 g200 g426
private theorem g795 : Wins 4 [(5,4),(5,5),(9,2),(3,2),(5,2)] := grow (k := 3) [33686019,16843780,17170691,33751040,33882112] g708 g793 g794
private theorem g796 : Wins 5 [(5,4),(10,9),(4,3),(13,2),(10,1),(9,6),(5,2),(6,3)] := grow (k := 4) [67436544,84214789,772,34144260,262406,33752070,33882112,774] g785 g791 g795
private theorem g797 : Wins 3 [(1,1),(2,1),(2,1),(5,3),(1,1),(6,1)] := grow (k := 2) [16842752,16908288,258,33751298,257,131332] g209 g19 g254
private theorem g798 : Wins 2 [(1,1),(2,1),(1,1),(2,1),(3,1)] := grow (k := 1) [16842752,16908288,257,131328,65794] g2 g14 g2
private theorem g799 : Wins 2 [(2,1),(1,1),(1,1),(1,1),(3,1),(1,1)] := grow (k := 1) [258,16842752,16842752,16777217,16842754,257] g14 g2 g3
private theorem g800 : Wins 3 [(1,1),(1,1),(2,1),(3,1),(2,1),(3,1),(1,1),(3,1),(6,1),(5,1)] := grow (k := 2) [16842752,257,131328,16908289,258,16908289,257,65794,196867,17039361] g798 g799 g201
private theorem g801 : Wins 2 [(2,1),(2,1),(1,1),(1,1),(1,1),(2,1)] := grow (k := 1) [16908288,131328,16842752,16777217,257,258] g2 g14 g14
private theorem g802 : Wins 3 [(3,3),(1,1),(3,2),(3,1),(3,1),(5,1)] := grow (k := 2) [33685761,16777217,515,16908289,65794,16973826] g205 g801 g315
private theorem g803 : Wins 4 [(3,3),(2,2),(2,2),(3,3),(5,1),(2,1),(6,3),(4,2),(11,2)] := grow (k := 3) [50528256,16843009,16777474,50462721,16973826,258,66309,16974081,17105158] g797 g800 g802
private theorem g804 : Wins 2 [(1,1),(3,1),(1,1),(2,1),(1,1),(1,1)] := grow (k := 1) [16842752,16842754,16842752,258,16777217,257] g14 g14 g3
private theorem g805 : Wins 3 [(1,1),(1,1),(1,1),(3,1),(6,1),(5,1),(1,1),(2,1),(5,1),(1,1),(1,1)] := grow (k := 2) [16842752,16842752,16777217,131329,196867,17039361,257,258,16973826,257,257] g804 g528 g426
private theorem g806 : Wins 2 [(1,1),(2,1),(1,1),(1,1),(2,1),(1,1),(1,1)] := grow (k := 1) [16842752,16777218,16842752,16842752,258,16777217,257] g14 g14 g3
private theorem g807 : Wins 2 [(2,1),(1,1),(1,1),(1,1),(1,1),(2,1),(1,1)] := grow (k := 1) [16777218,16842752,16842752,16842752,16777217,258,257] g14 g14 g3
private theorem g808 : Wins 2 [(2,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1)] := grow (k := 1) [16777218,16842752,16842752,16842752,16777217,257,258] g2 g14 g3
private theorem g809 : Wins 3 [(2,1),(1,1),(2,1),(1,1),(2,1),(2,1),(1,1),(2,1),(1,1),(2,1),(4,1),(1,1),(1,1),(1,1),(2,1),(1,1),(1,1)] := grow (k := 2) [16908288,16842752,131328,16842752,16842753,16842753,16842752,65793,16777217,258,16908290,16777217,257,257,258,257,257] g806 g807 g808
private theorem g810 : Wins 2 [(2,2),(1,1),(1,1),(2,1),(1,1)] := grow (k := 1) [16843009,16842752,16842752,258,16777217] g2 g3 g3
private theorem g811 : Wins 3 [(2,2),(2,1),(2,2),(2,1),(2,1),(2,1),(1,1),(2,1),(4,1),(1,1),(2,1),(1,1)] := grow (k := 2) [33619969,16908288,514,16842753,16842753,16842753,16777217,65793,16908290,257,258,257] g810 g808 g801
private theorem g812 : Wins 4 [(3,2),(3,2),(2,2),(3,2),(2,2),(3,2),(3,1),(2,1),(6,1),(2,2),(5,1),(8,1),(2,2),(2,1),(5,1),(3,2),(2,2)] := grow (k := 3) [33685505,16908545,33685504,16908545,33619969,16908545,259,16842753,262,33619969,261,17039364,16843009,258,261,16908545,16843009] g805 g809 g811
private theorem g813 : Wins 2 [(1,1),(1,1),(1,1),(3,2)] := grow (k := 1) [16842752,257,257,16908545] g3 g2 g2
private theorem g814 : Wins 3 [(1,1),(1,1),(1,1),(2,2),(5,1),(5,3)] := grow (k := 2) [16842752,16842752,16842752,514,131331,33751298] g19 g57 g813
private theorem g815 : Wins 2 [(4,1),(1,1),(2,1),(2,1)] := grow (k := 1) [16908290,257,16842753,258] g2 g14 g14
private theorem g816 : Wins 2 [(1,1),(1,1),(1,1),(1,1),(4,1)] := grow (k := 1) [16777217,257,257,257,16908290] g3 g2 g0
private theorem g817 : Wins 3 [(1,1),(1,1),(1,1),(2,1),(1,1),(2,1),(8,1),(2,1),(2,1),(4,1),(2,1)] := grow (k := 2) [16842752,16842752,16777217,16842753,16777217,16842753,262404,65793,258,17039360,258] g815 g320 g816
private theorem g818 : Wins 2 [(1,1),(4,1),(1,1),(3,1)] := grow (k := 1) [16842752,16908290,257,65794] g2 g14 g2
private theorem g819 : Wins 3 [(1,1),(2,1),(2,1),(8,1),(3,2),(3,1),(5,1)] := grow (k := 2) [257,16908288,16842753,262404,33751040,65794,196866] g300 g818 g214
private theorem g820 : Wins 4 [(2,2),(3,2),(3,2),(16,1),(4,2),(5,1),(9,1),(3,2),(5,1),(5,3)] := grow (k := 3) [16843009,16908545,16908545,17301512,33751041,16973826,17104900,66050,261,773] g814 g817 g819
private theorem g821 : Wins 5 [(5,5),(5,4),(5,4),(4,3),(7,1),(22,1),(6,2),(10,1),(17,1),(5,2),(7,2),(6,3),(7,3),(6,2),(11,2)] := grow (k := 4) [33686275,33751554,33751554,66307,131333,17825798,33816578,17104901,17367048,33751042,17105154,774,50659330,131588,523] g803 g812 g820
private theorem g822 : Wins 3 [(5,3),(3,2),(2,1),(3,1)] := grow (k := 2) [33751298,515,65793,16908289] g207 g429 g31
private theorem g823 : Wins 3 [(2,2),(3,2),(2,1),(5,3)] := grow (k := 2) [16843009,515,16908288,33751298] g205 g271 g254
private theorem g824 : Wins 4 [(2,2),(7,6),(5,2),(2,1),(6,3),(2,1)] := grow (k := 3) [33685504,50463493,66052,16908288,50659329,258] g339 g822 g823
private theorem g825 : Wins 3 [(1,1),(2,1),(2,1),(4,1),(3,1),(5,3)] := grow (k := 2) [257,16908288,16842753,260,65794,33751298] g300 g271 g214
private theorem g826 : Wins 2 [(1,1),(1,1),(1,1),(2,1),(2,1),(2,1)] := grow (k := 1) [16842752,16777217,257,16908288,131328,258] g2 g2 g2
private theorem g827 : Wins 2 [(1,1),(1,1),(1,1),(1,1),(2,1),(1,1),(1,1),(1,1)] := grow (k := 1) [16842752,16842752,16842752,16777217,16777218,257,257,257] g3 g2 g3
private theorem g828 : Wins 2 [(2,1),(1,1),(1,1),(2,1),(2,1),(1,1)] := grow (k := 1) [16908288,16842752,16777217,131328,258,257] g14 g2 g14
private theorem g829 : Wins 3 [(2,1),(1,1),(1,1),(3,1),(3,1),(2,1),(2,1),(1,1),(3,2),(3,1),(3,1)] := grow (k := 2) [16908288,16842752,16842752,16908289,16908289,65793,65793,257,16843010,65794,65794] g826 g827 g828
private theorem g830 : Wins 3 [(3,1),(1,1),(3,2),(8,1),(3,1),(3,2)] := grow (k := 2) [16973824,257,33685505,262404,259,16908545] g268 g380 g277
private theorem g831 : Wins 4 [(5,1),(2,2),(3,2),(11,1),(6,1),(2,2),(2,2),(5,1),(6,3),(6,3)] := grow (k := 3) [16973826,16843009,33751040,17301507,16973827,16777474,16777474,65796,33751299,66309] g825 g829 g830
private theorem g832 : Wins 3 [(3,2),(3,1),(5,3)] := grow (k := 2) [515,16908289,33751298] g31 g410 g103
private theorem g833 : Wins 3 [(3,2),(2,2),(4,1),(5,1),(3,1),(2,1),(3,1)] := grow (k := 2) [16843010,33619969,260,17039361,16908289,65793,65794] g380 g788 g234
private theorem g834 : Wins 3 [(2,2),(3,2),(8,1),(6,1),(2,1)] := grow (k := 2) [16843009,33751040,262404,196867,16908288] g266 g426 g205
private theorem g835 : Wins 4 [(5,4),(3,2),(12,1),(11,1),(5,2),(6,3)] := grow (k := 3) [33686019,33751040,17301508,17170437,16908547,66309] g832 g833 g834
private theorem g836 : Wins 5 [(5,5),(5,4),(7,6),(23,1),(17,1),(7,2),(7,3),(12,6),(2,1)] := grow (k := 4) [84148225,33751554,1543,17563659,17498118,131589,33882370,50725638,258] g824 g831 g835
private theorem g837 : Wins 6 [(10,9),(10,9),(8,8),(7,7),(45,1),(19,2),(27,2),(9,6),(12,4),(13,6),(14,6),(12,2)] := grow (k := 5) [84214789,2314,84148996,117833729,18284566,393741,17891594,1545,34013701,50791174,101449730,33619979] g796 g821 g836
private theorem g838 : Wins 3 [(1,1),(5,3),(4,2)] := grow (k := 2) [257,33751298,66051] g254 g19 g5
private theorem g839 : Wins 3 [(3,1),(4,1),(4,2),(5,2)] := grow (k := 2) [16908289,260,16843011,33751042] g116 g275 g214
private theorem g840 : Wins 4 [(5,4),(5,3),(9,4)] := grow (k := 3) [50594049,773,33882628] g838 g839 g17
private theorem g841 : Wins 2 [(1,1),(2,1),(2,2),(1,1),(1,1)] := grow (k := 1) [16842752,258,16843009,16842752,16777217] g14 g3 g3
private theorem g842 : Wins 3 [(3,1),(4,1),(5,2),(3,2),(2,2)] := grow (k := 2) [65794,16908290,33751042,515,16843009] g207 g841 g207
private theorem g843 : Wins 3 [(5,3),(2,1),(5,1),(2,2)] := grow (k := 2) [33751298,16908288,131331,514] g187 g19 g31
private theorem g844 : Wins 4 [(5,3),(4,3),(5,1),(9,3),(5,4)] := grow (k := 3) [50659328,772,16908291,17105412,33686019] g408 g842 g843
private theorem g845 : Wins 3 [(1,1),(4,2),(5,3)] := grow (k := 2) [257,66051,33751298] g205 g57 g5
private theorem g846 : Wins 4 [(3,3),(9,5),(5,3)] := grow (k := 3) [33685761,50659844,773] g845 g215 g107
private theorem g847 : Wins 5 [(8,7),(5,3),(10,5),(14,7)] := grow (k := 4) [50529285,773,84475905,50660361] g840 g844 g846
private theorem g848 : Wins 3 [(1,1),(4,2),(5,2),(2,2),(4,1)] := grow (k := 2) [16842752,16908546,33751042,514,65795] g57 g308 g254
private theorem g849 : Wins 3 [(6,1),(5,2),(4,2)] := grow (k := 2) [17039362,16974082,66051] g103 g419 g116
private theorem g850 : Wins 4 [(5,3),(7,1),(9,4),(6,3)] := grow (k := 3) [773,17170433,33882628,33816834] g339 g848 g849
private theorem g851 : Wins 3 [(2,1),(3,1),(7,1),(3,3),(3,2)] := grow (k := 2) [16908288,65794,16973828,33685761,515] g214 g300 g187
private theorem g852 : Wins 2 [(1,1),(2,1),(1,1),(2,1),(2,1),(1,1)] := grow (k := 1) [16842752,16908288,16777217,131328,258,257] g14 g2 g2
private theorem g853 : Wins 3 [(1,1),(2,1),(3,1),(3,2),(3,2),(3,2),(3,1)] := grow (k := 2) [257,258,16908289,33685505,16908545,16843010,259] g798 g852 g750
private theorem g854 : Wins 3 [(2,2),(2,1),(3,2),(5,3)] := grow (k := 2) [16843009,16908288,515,33751298] g205 g271 g254
private theorem g855 : Wins 4 [(2,2),(3,1),(3,1),(9,1),(5,4),(6,4),(6,3)] := grow (k := 3) [33685504,65794,259,131335,16909059,33751555,50659329] g851 g853 g854
private theorem g856 : Wins 3 [(5,3),(1,1),(4,1),(3,2)] := grow (k := 2) [33751298,257,16908290,515] g214 g19 g31
private theorem g857 : Wins 2 [(2,1),(1,1),(2,1),(1,1),(2,1),(1,1)] := grow (k := 1) [16908288,16842752,131328,16777217,258,257] g14 g14 g14
private theorem g858 : Wins 3 [(2,2),(3,1),(3,1),(4,1),(1,1),(3,2),(3,2)] := grow (k := 2) [33619969,65794,259,131330,16777217,33751040,16843010] g255 g857 g207
private theorem g859 : Wins 4 [(6,2),(6,3),(5,4),(5,1),(6,4)] := grow (k := 3) [33816578,66309,50594049,65796,33751555] g856 g858 g438
private theorem g860 : Wins 5 [(8,2),(5,3),(7,3),(10,1),(5,4),(14,5),(12,7)] := grow (k := 4) [33947650,773,50724865,196871,67436544,17105929,67502854] g850 g855 g859
private theorem g861 : Wins 3 [(2,1),(7,2),(4,1)] := grow (k := 2) [16908288,17039619,260] g25 g25 g114
private theorem g862 : Wins 4 [(6,5),(13,2),(4,1),(3,1)] := grow (k := 3) [16909316,34013190,17039360,259] g744 g715 g861
private theorem g863 : Wins 3 [(3,2),(1,1),(4,2),(4,3)] := grow (k := 2) [515,16842752,16908546,33751297] g56 g298 g254
private theorem g864 : Wins 3 [(3,2),(3,2),(3,1),(4,1),(2,2),(1,1),(3,1)] := grow (k := 2) [33751040,16843010,65794,131330,33619969,16777217,259] g298 g828 g192
private theorem g865 : Wins 3 [(3,2),(4,3),(2,1),(6,1)] := grow (k := 2) [33751040,16908802,258,196867] g315 g57 g31
private theorem g866 : Wins 4 [(6,4),(5,4),(6,2),(3,1),(4,3),(9,1)] := grow (k := 3) [33751555,50594049,131588,16908289,772,17170435] g863 g864 g865
private theorem g867 : Wins 2 [(1,1),(2,1),(2,1),(2,2)] := grow (k := 1) [16777217,16908288,258,16843009] g14 g3 g14
private theorem g868 : Wins 3 [(4,1),(2,2),(5,1),(4,3)] := grow (k := 2) [65795,33685504,16973826,16908802] g83 g867 g19
private theorem g869 : Wins 3 [(4,4),(2,1),(4,1)] := grow (k := 2) [50462978,258,260] g534 g31 g5
private theorem g870 : Wins 4 [(4,4),(6,3),(9,4)] := grow (k := 3) [67371008,16908804,17040133] g310 g868 g869
private theorem g871 : Wins 5 [(10,9),(19,2),(7,3),(4,1),(12,5)] := grow (k := 4) [67372294,393741,50724865,260,67698947] g862 g866 g870
private theorem g872 : Wins 6 [(10,9),(8,7),(27,2),(12,6),(14,6),(26,12)] := grow (k := 5) [151650304,1800,34799624,50791173,17040650,84674318] g847 g860 g871
private theorem g873 : Wins 7 [(20,18),(20,18),(15,15),(61,1),(46,4),(21,10),(27,12),(28,12)] := grow (k := 6) [151652618,4628,134678280,2949392,35324435,101450761,101582349,203030530] g781 g837 g872
private theorem g874 : Wins 3 [(1,1),(5,2),(5,1)] := grow (k := 2) [257,33751042,65796] g180 g624 g5
private theorem g875 : Wins 4 [(1,1),(10,4),(5,1)] := grow (k := 3) [257,33882629,261] g874 g53 g47
private theorem g876 : Wins 3 [(3,2),(5,1),(4,3)] := grow (k := 2) [33751040,196866,16843267] g103 g137 g20
private theorem g877 : Wins 3 [(7,2),(4,1)] := grow (k := 2) [17039619,260] g25 g25 g26
private theorem g878 : Wins 4 [(10,2),(9,4),(4,2)] := grow (k := 3) [34013187,17040133,516] g195 g876 g877
private theorem g879 : Wins 3 [(2,2),(3,3),(5,1)] := grow (k := 2) [514,50462721,196866] g62 g69 g5
private theorem g880 : Wins 4 [(9,2),(8,4)] := grow (k := 3) [131591,50659587] g619 g879 g6
private theorem g881 : Wins 5 [(1,1),(19,6),(10,4),(5,1)] := grow (k := 4) [257,34145290,67633154,261] g875 g878 g880
private theorem g882 : Wins 3 [(5,2),(7,1)] := grow (k := 2) [33751042,196868] g26 g4 g5
private theorem g883 : Wins 3 [(4,2),(5,1),(3,2),(6,1)] := grow (k := 2) [16908546,16908291,515,17039362] g103 g419 g534
private theorem g884 : Wins 4 [(11,2),(8,3),(13,1)] := grow (k := 3) [34013188,16974341,393479] g882 g883 g619
private theorem g885 : Wins 3 [(5,1),(7,2),(4,1)] := grow (k := 2) [65796,17039619,16973825] g116 g304 g116
private theorem g886 : Wins 3 [(6,1),(2,1),(4,2),(4,1),(3,2)] := grow (k := 2) [17039362,65793,16908546,16908290,515] g254 g332 g161
private theorem g887 : Wins 4 [(11,1),(8,2),(8,3),(7,3),(2,1)] := grow (k := 3) [393477,66055,33816836,50659330,16908288] g885 g886 g136
private theorem g888 : Wins 5 [(19,3),(15,6),(8,5),(15,1)] := grow (k := 4) [17302027,50791176,84410368,131341] g884 g887 g722
private theorem g889 : Wins 3 [(7,1),(5,2),(3,1)] := grow (k := 2) [17039363,16974082,259] g22 g105 g116
private theorem g890 : Wins 4 [(12,3),(6,3)] := grow (k := 3) [17105415,50659329] g82 g889 g415
private theorem g891 : Wins 2 [(1,1),(2,1),(2,1),(1,1),(3,1)] := grow (k := 1) [16842752,16908288,131328,257,65794] g2 g14 g2
private theorem g892 : Wins 3 [(3,1),(4,2),(4,1),(7,1),(2,2)] := grow (k := 2) [16908289,16908546,65795,17039363,514] g187 g891 g534
private theorem g893 : Wins 3 [(3,2),(4,4),(2,1)] := grow (k := 2) [515,50462978,16908288] g31 g31 g31
private theorem g894 : Wins 4 [(3,3),(6,5),(9,3)] := grow (k := 3) [50462721,67371266,16908807] g73 g892 g893
private theorem g895 : Wins 5 [(15,3),(15,8)] := grow (k := 4) [197388,84476678] g890 g894 g38
private theorem g896 : Wins 6 [(1,1),(34,9),(10,4),(20,9)] := grow (k := 5) [257,51316243,1034,135201029] g881 g888 g895
private theorem g897 : Wins 3 [(8,1),(4,2),(2,1)] := grow (k := 2) [17039364,66051,16842753] g5 g401 g347
private theorem g898 : Wins 4 [(12,1),(10,4),(2,1)] := grow (k := 3) [17301508,33817094,16908288] g70 g235 g897
private theorem g899 : Wins 3 [(2,1),(1,1),(4,2),(4,2),(4,2)] := grow (k := 2) [65793,16842752,33751041,16908546,66051] g254 g531 g205
private theorem g900 : Wins 4 [(6,1),(3,1),(10,2),(8,4),(5,3)] := grow (k := 3) [17039362,65794,33947652,33817092,773] g253 g899 g235
private theorem g901 : Wins 3 [(5,1),(7,2)] := grow (k := 2) [65796,17039619] g116 g182 g26
private theorem g902 : Wins 3 [(5,1),(2,1),(7,1),(5,2)] := grow (k := 2) [131331,16908288,196868,33751042] g25 g187 g103
private theorem g903 : Wins 3 [(7,2),(5,1)] := grow (k := 2) [17039619,65796] g25 g183 g26
private theorem g904 : Wins 4 [(10,1),(8,2),(12,3)] := grow (k := 3) [327941,34013185,17105415] g901 g902 g903
private theorem g905 : Wins 5 [(18,1),(13,1),(18,6),(17,3),(2,1)] := grow (k := 4) [393484,17432579,34079754,51118085,258] g898 g900 g904
private theorem g906 : Wins 3 [(1,1),(5,3),(5,1),(2,2)] := grow (k := 2) [16842752,33751298,131331,514] g187 g19 g16
private theorem g907 : Wins 3 [(5,2),(4,3),(1,1),(2,1),(2,1)] := grow (k := 2) [131587,33751297,16842752,16908288,258] g192 g315 g192
private theorem g908 : Wins 4 [(1,1),(9,5),(6,1),(5,3),(3,3)] := grow (k := 3) [257,33817349,65797,50659328,16843266] g906 g907 g58
private theorem g909 : Wins 3 [(3,2),(4,1),(5,3),(1,1),(1,1)] := grow (k := 2) [515,16908290,33751298,16842752,257] g56 g57 g207
private theorem g910 : Wins 2 [(2,1),(2,1),(1,1),(3,1),(1,1)] := grow (k := 1) [16908288,131328,16842752,65794,257] g14 g14 g14
private theorem g911 : Wins 3 [(3,2),(2,2),(4,1),(2,1),(6,1),(2,1),(3,1)] := grow (k := 2) [33751040,16777474,131330,16842753,196867,258,16908289] g419 g910 g192
private theorem g912 : Wins 2 [(1,1),(1,1),(2,1),(3,1),(2,1)] := grow (k := 1) [16842752,257,16908288,65794,131328] g2 g2 g2
private theorem g913 : Wins 3 [(1,1),(2,2),(5,2),(6,1),(3,2)] := grow (k := 2) [16842752,16843009,16974082,17039362,515] g254 g912 g352
private theorem g914 : Wins 4 [(1,1),(5,4),(8,1),(6,2),(12,1),(5,3),(4,3),(1,1)] := grow (k := 3) [16842752,33686019,262404,33882113,17170438,773,33751297,257] g909 g911 g913
private theorem g915 : Wins 2 [(4,1),(2,1),(1,1),(2,1)] := grow (k := 1) [16908290,16842753,257,258] g2 g14 g14
private theorem g916 : Wins 3 [(3,1),(8,1),(6,1),(3,2)] := grow (k := 2) [259,262404,17039362,16908545] g183 g915 g44
private theorem g917 : Wins 2 [(1,1),(2,1),(3,1),(1,1),(1,1),(1,1)] := grow (k := 1) [16842752,258,16842754,16842752,16777217,257] g14 g14 g3
private theorem g918 : Wins 2 [(1,1),(4,1),(2,1),(1,1)] := grow (k := 1) [16842752,16908290,258,257] g14 g0 g2
private theorem g919 : Wins 3 [(1,1),(5,1),(6,1),(6,1),(3,1),(2,1),(2,1),(1,1)] := grow (k := 2) [16842752,65796,17039362,196867,16908289,16842753,65793,257] g703 g917 g918
private theorem g920 : Wins 3 [(6,1),(1,1),(6,2),(5,1)] := grow (k := 2) [17039362,257,16974083,65796] g182 g382 g116
private theorem g921 : Wins 4 [(4,1),(13,1),(12,2),(4,3),(7,2),(6,1)] := grow (k := 3) [65795,327944,17170694,16843267,33947649,17104897] g916 g919 g920
private theorem g922 : Wins 5 [(5,1),(1,1),(13,5),(21,1),(18,3),(9,6),(3,3),(7,2),(7,1)] := grow (k := 4) [17039361,257,263433,17629192,34341126,50594565,771,34013184,17170433] g908 g914 g921
private theorem g923 : Wins 3 [(4,2),(4,2),(4,2)] := grow (k := 2) [33751041,16908546,66051] g103 g220 g31
private theorem g924 : Wins 3 [(5,2),(2,2)] := grow (k := 2) [16908547,33619969] g35 g29 g77
private theorem g925 : Wins 4 [(9,2),(3,1),(6,6)] := grow (k := 3) [33882116,259,33686532] g470 g923 g924
private theorem g926 : Wins 3 [(1,1),(3,1),(7,2),(2,2),(4,1)] := grow (k := 2) [257,16973824,17039619,16843009,260] g189 g260 g183
private theorem g927 : Wins 3 [(3,2),(6,1),(5,2),(2,1),(1,1),(2,1)] := grow (k := 2) [515,17039362,16974082,16842753,16842752,65793] g56 g75 g703
private theorem g928 : Wins 2 [(3,1),(3,1),(2,1),(1,1)] := grow (k := 1) [16908289,16842754,258,257] g14 g2 g14
private theorem g929 : Wins 3 [(6,2),(6,1),(5,1)] := grow (k := 2) [16974083,17039362,65796] g25 g928 g25
private theorem g930 : Wins 4 [(1,1),(9,3),(12,2),(3,2),(6,1),(6,1),(6,1)] := grow (k := 3) [257,33947907,328199,66050,17170432,17104897,131332] g926 g927 g929
private theorem g931 : Wins 3 [(5,1),(7,1),(5,2)] := grow (k := 2) [131331,196868,33751042] g25 g187 g5
private theorem g932 : Wins 3 [(6,1),(5,1),(6,2)] := grow (k := 2) [17039362,65796,16974083] g116 g685 g116
private theorem g933 : Wins 4 [(11,1),(12,3),(6,2),(1,1)] := grow (k := 3) [17170437,17105415,33947648,257] g170 g931 g932
private theorem g934 : Wins 5 [(12,1),(21,5),(9,3),(7,7)] := grow (k := 4) [17498113,51118601,33947907,16844294] g925 g930 g933
private theorem g935 : Wins 6 [(17,1),(19,1),(34,6),(27,9),(20,3),(9,8)] := grow (k := 5) [17563653,65810,85262605,50923026,197393,117899522] g905 g922 g934
private theorem g936 : Wins 4 [(7,4),(6,5),(6,1)] := grow (k := 3) [16909061,67371266,262] g535 g221 g222
private theorem g937 : Wins 3 [(4,1),(7,1),(2,1)] := grow (k := 2) [260,17039363,16908288] g26 g35 g44
private theorem g938 : Wins 3 [(4,4),(1,1)] := grow (k := 2) [50462978,257] g39 g31 g5
private theorem g939 : Wins 4 [(5,4),(8,3)] := grow (k := 3) [67371009,16843271] g82 g937 g938
private theorem g940 : Wins 5 [(12,10),(6,1),(8,3)] := grow (k := 4) [67438087,16777222,50855936] g33 g936 g939
private theorem g941 : Wins 3 [(3,1),(2,1),(3,3),(3,2),(7,1)] := grow (k := 2) [65794,16908288,33685761,515,16973828] g214 g201 g57
private theorem g942 : Wins 3 [(2,2),(3,3),(8,1)] := grow (k := 2) [16843009,50462721,262404] g180 g352 g16
private theorem g943 : Wins 4 [(6,3),(3,2),(6,5),(15,1)] := grow (k := 3) [66309,33685505,50528771,17301511] g356 g941 g942
private theorem g944 : Wins 2 [(2,1),(1,1),(1,1),(2,1),(3,1)] := grow (k := 1) [16908288,16842752,257,131328,65794] g2 g14 g14
private theorem g945 : Wins 3 [(3,2),(3,2),(3,1),(4,1),(3,1),(5,1)] := grow (k := 2) [33751040,16843010,16908289,260,131329,196866] g380 g944 g192
private theorem g946 : Wins 3 [(3,2),(5,3),(3,1),(1,1)] := grow (k := 2) [515,33751298,16908289,257] g56 g248 g31
private theorem g947 : Wins 4 [(6,4),(6,3),(5,3),(7,2),(6,1)] := grow (k := 3) [33751555,50659329,773,16974084,16842757] g758 g945 g946
private theorem g948 : Wins 2 [(1,1),(2,1),(2,1),(3,1)] := grow (k := 1) [257,16908288,131328,65794] g2 g14 g0
private theorem g949 : Wins 3 [(3,1),(5,1),(5,2),(3,2)] := grow (k := 2) [16908289,16973826,16974082,515] g103 g948 g198
private theorem g950 : Wins 3 [(5,3),(2,2)] := grow (k := 2) [33751298,514] g124 g4 g5
private theorem g951 : Wins 4 [(6,4),(7,5)] := grow (k := 3) [50659585,33686277] g225 g949 g950
private theorem g952 : Wins 5 [(12,7),(10,7),(6,5),(21,1)] := grow (k := 4) [67502854,84345347,1286,393487] g943 g947 g951
private theorem g953 : Wins 3 [(1,1),(7,2)] := grow (k := 2) [257,17039619] g118 g25 g26
private theorem g954 : Wins 4 [(1,1),(12,3)] := grow (k := 3) [257,17105415] g953 g84 g85
private theorem g955 : Wins 3 [(6,1),(5,2)] := grow (k := 2) [131332,33751042] g26 g124 g5
private theorem g956 : Wins 3 [(1,1),(5,2),(5,1),(4,2)] := grow (k := 2) [257,33751042,196866,66051] g254 g19 g5
private theorem g957 : Wins 4 [(6,1),(6,1),(12,2),(9,3)] := grow (k := 3) [17104897,262,34013189,17039877] g955 g956 g885
private theorem g958 : Wins 4 [(6,6),(9,2)] := grow (k := 3) [33686532,33882116] g32 g923 g462
private theorem g959 : Wins 5 [(7,7),(21,5)] := grow (k := 4) [101056769,34145036] g954 g957 g958
private theorem g960 : Wins 6 [(19,17),(27,6),(8,3)] := grow (k := 5) [117901836,85262598,776] g940 g952 g959
private theorem g961 : Wins 7 [(20,18),(61,15),(10,4),(28,12)] := grow (k := 6) [286458113,102435106,1034,50858260] g896 g935 g960
private theorem g962 : Wins 8 [(40,36),(76,16),(56,25),(55,24)] := grow (k := 7) [303305236,255656207,67769646,203164699] g748 g873 g961
private theorem g963 : Wins 5 [(14,9),(1,1)] := grow (k := 4) [67437833,257] g386 g46 g48
private theorem g964 : Wins 4 [(9,4)] := grow (k := 3) [33817093] g47 g511 g37
private theorem g965 : Wins 4 [(14,1)] := grow (k := 3) [17301510] blank g71 g131
private theorem g966 : Wins 5 [(14,1),(9,4)] := grow (k := 4) [17694720,1033] g964 blank g965
private theorem g967 : Wins 6 [(18,10),(1,1)] := grow (k := 5) [17041678,257] g963 g966 g156
private theorem g968 : Wins 3 [(4,1),(4,4),(3,1)] := grow (k := 2) [260,50462978,65794] g161 g56 g5
private theorem g969 : Wins 4 [(9,4),(5,5),(3,1)] := grow (k := 3) [17040133,67371265,16973824] g40 g43 g968
private theorem g970 : Wins 5 [(14,9),(10,3)] := grow (k := 4) [67437833,50921473] g38 g969 g638
private theorem g971 : Wins 3 [(7,1),(4,2),(2,2),(2,1),(3,2)] := grow (k := 2) [17039363,16908546,16843009,16908288,515] g214 g564 g915
private theorem g972 : Wins 3 [(4,1),(2,2),(7,2)] := grow (k := 2) [260,16843009,17039619] g41 g352 g180
private theorem g973 : Wins 4 [(11,3),(4,3),(10,2)] := grow (k := 3) [17039879,33685762,34013187] g27 g971 g972
private theorem g974 : Wins 2 [(4,1),(1,1),(1,1),(2,1),(1,1)] := grow (k := 1) [16908290,16842752,16777217,258,257] g14 g14 g14
private theorem g975 : Wins 3 [(8,1),(2,2),(3,1),(6,1),(4,1)] := grow (k := 2) [262404,16843009,259,17039362,16973825] g41 g974 g266
private theorem g976 : Wins 2 [(1,1),(1,1),(1,1),(2,1),(1,1),(1,1),(1,1),(1,1)] := grow (k := 1) [16842752,16842752,16842752,16777218,16777217,257,257,257] g3 g14 g3
private theorem g977 : Wins 3 [(3,1),(2,1),(2,1),(3,2),(3,1),(4,1),(4,1),(3,1)] := grow (k := 2) [65794,16842753,65793,16843010,65794,17039360,16973825,65794] g332 g976 g426
private theorem g978 : Wins 3 [(1,1),(4,4),(3,2),(3,1)] := grow (k := 2) [257,50462978,515,16908289] g254 g56 g31
private theorem g979 : Wins 4 [(11,1),(3,3),(4,4),(6,3),(10,1),(7,2)] := grow (k := 3) [196872,16843266,67371008,33751299,262406,16974084] g975 g977 g978
private theorem g980 : Wins 2 [(2,1),(1,1),(4,1)] := grow (k := 1) [258,16842752,16908290] g0 g0 g2
private theorem g981 : Wins 3 [(5,3),(1,1),(6,1)] := grow (k := 2) [33751298,257,131332] g980 g19 g5
private theorem g982 : Wins 2 [(3,1),(1,1),(4,1),(1,1)] := grow (k := 1) [65794,16842752,16908290,257] g14 g2 g2
private theorem g983 : Wins 3 [(5,1),(4,3),(3,1),(5,1),(1,1)] := grow (k := 2) [131331,33751297,16908289,65796,257] g982 g75 g31
private theorem g984 : Wins 3 [(3,1),(4,1),(5,3)] := grow (k := 2) [259,16908290,33751298] g24 g57 g103
private theorem g985 : Wins 4 [(3,1),(9,4),(6,4),(7,1)] := grow (k := 3) [16973824,17040133,50659585,65798] g981 g983 g984
private theorem g986 : Wins 5 [(14,4),(9,4),(10,7),(17,3)] := grow (k := 4) [16974603,67698688,67502852,17236490] g973 g979 g985
private theorem g987 : Wins 4 [(4,2),(8,2)] := grow (k := 3) [516,34013185] g37 g90 g82
private theorem g988 : Wins 4 [(4,2),(8,5),(9,2)] := grow (k := 3) [516,33817348,33947651] g672 g438 g359
private theorem g989 : Wins 5 [(4,4),(17,7)] := grow (k := 4) [33554948,84476424] g987 g988 g38
private theorem g990 : Wins 6 [(18,13),(27,10)] := grow (k := 5) [67373326,118555402] g970 g986 g989
private theorem g991 : Wins 3 [(7,1),(5,2),(3,2)] := grow (k := 2) [17039363,16974082,515] g103 g105 g116
private theorem g992 : Wins 2 [(1,1),(1,1),(2,1),(2,1),(1,1),(1,1),(1,1)] := grow (k := 1) [16842752,16842752,16777218,258,16842752,16777217,257] g14 g14 g3
private theorem g993 : Wins 3 [(4,1),(3,1),(5,1),(4,2),(3,1),(2,2)] := grow (k := 2) [260,16908289,17039361,16908546,65794,16843009] g236 g992 g371
private theorem g994 : Wins 3 [(4,4),(4,1),(2,1)] := grow (k := 2) [50462978,260,258] g358 g31 g5
private theorem g995 : Wins 4 [(5,4),(10,1),(9,3),(5,3)] := grow (k := 3) [67371009,196871,17039877,16908803] g991 g993 g994
private theorem g996 : Wins 4 [(10,4),(3,3)] := grow (k := 3) [33882629,771] g7 g53 g47
private theorem g997 : Wins 5 [(15,5),(12,8)] := grow (k := 4) [67764485,50529545] g449 g995 g996
private theorem g998 : Wins 4 [(5,3)] := grow (k := 3) [16777733] g47 g85 blank
private theorem g999 : Wins 5 [(12,5)] := grow (k := 4) [197897] g38 g998 blank
private theorem g1000 : Wins 6 [(27,13)] := grow (k := 5) [84674575] g80 g997 g999
private theorem g1001 : Wins 7 [(45,23),(1,1)] := grow (k := 6) [219875858,257] g967 g990 g1000
private theorem g1002 : Wins 3 [(5,2),(2,1)] := grow (k := 2) [16908547,258] g24 g24 g1
private theorem g1003 : Wins 4 [(10,4),(2,1)] := grow (k := 3) [33882629,258] g1002 g53 g47
private theorem g1004 : Wins 3 [(7,2),(2,1),(5,1)] := grow (k := 2) [17039619,16908288,65796] g25 g183 g44
private theorem g1005 : Wins 2 [(2,1),(1,1),(2,1),(1,1),(1,1)] := grow (k := 1) [16777218,16842752,258,16777217,257] g14 g14 one
private theorem g1006 : Wins 2 [(1,1),(3,1),(1,1),(2,1)] := grow (k := 1) [16842752,16908289,257,258] g2 one g2
private theorem g1007 : Wins 3 [(3,2),(3,2),(5,1),(2,1),(3,1)] := grow (k := 2) [16843010,515,16973826,16842753,16908289] g103 g1005 g1006
private theorem g1008 : Wins 4 [(10,2),(7,4),(5,2),(8,1)] := grow (k := 3) [197127,50659586,33816577,196869] g1004 g1007 g195
private theorem g1009 : Wins 2 [(2,2),(2,1),(1,1)] := grow (k := 1) [16843009,258,16777217] g2 g3 one
private theorem g1010 : Wins 3 [(2,2),(5,2),(3,3)] := grow (k := 2) [514,16974082,33685761] g1009 g255 g83
private theorem g1011 : Wins 4 [(7,2),(8,5)] := grow (k := 3) [33882114,33751813] g6 g1010 g125
private theorem g1012 : Wins 5 [(17,6),(10,6)] := grow (k := 4) [34014218,84410626] g1003 g1008 g1011
private theorem g1013 : Wins 3 [(5,2),(3,1)] := grow (k := 2) [16908547,16973824] g35 g24 g22
private theorem g1014 : Wins 4 [(10,4),(3,1)] := grow (k := 3) [33882629,16973824] g47 g53 g1013
private theorem g1015 : Wins 3 [(6,1),(4,2),(7,1)] := grow (k := 2) [196867,33751041,196868] g25 g105 g5
private theorem g1016 : Wins 3 [(6,1),(4,1),(4,2),(3,2),(2,1)] := grow (k := 2) [17039362,16908290,16908546,515,65793] g207 g483 g161
private theorem g1017 : Wins 3 [(4,1),(3,2),(5,3)] := grow (k := 2) [16908290,515,33751298] g31 g57 g103
private theorem g1018 : Wins 4 [(10,2),(7,4),(5,3),(9,1)] := grow (k := 3) [17039622,33751556,50659328,131335] g1015 g1016 g1017
private theorem g1019 : Wins 4 [(7,2),(9,5)] := grow (k := 3) [66054,50659844] g611 g349 g6
private theorem g1020 : Wins 5 [(17,6),(12,6)] := grow (k := 4) [34014218,84476163] g1014 g1018 g1019
private theorem g1021 : Wins 3 [(8,1),(7,1)] := grow (k := 2) [17039364,196868] g26 g116 g26
private theorem g1022 : Wins 3 [(5,1),(8,1)] := grow (k := 2) [65796,17039364] g26 g180 g26
private theorem g1023 : Wins 4 [(5,1),(16,1),(15,1)] := grow (k := 3) [17104896,17301512,459016] g131 g1021 g1022
private theorem g1024 : Wins 3 [(3,3),(7,1)] := grow (k := 2) [50462721,196868] g26 g69 g5
private theorem g1025 : Wins 3 [(3,2),(3,2),(7,1),(3,1)] := grow (k := 2) [16908545,515,17039363,16777219] g16 g367 g114
private theorem g1026 : Wins 3 [(2,2),(6,1)] := grow (k := 2) [514,16973827] g12 g35 g35
private theorem g1027 : Wins 4 [(5,5),(7,1),(7,1),(9,1)] := grow (k := 3) [33686275,16777223,263,17170435] g1024 g1025 g1026
private theorem g1028 : Wins 5 [(12,6),(23,1),(24,1)] := grow (k := 4) [84345093,459024,590095] g1023 g1027 g126
private theorem g1029 : Wins 6 [(29,12),(10,6),(23,1),(24,1)] := grow (k := 5) [101451281,1546,18284544,18350080] g1012 g1020 g1028
private theorem g1030 : Wins 3 [(7,2),(1,1),(5,1)] := grow (k := 2) [17039619,257,65796] g141 g183 g26
private theorem g1031 : Wins 4 [(9,2),(1,1),(4,2),(10,4)] := grow (k := 3) [131591,257,33816576,50659589] g1030 g422 g310
private theorem g1032 : Wins 3 [(2,1),(2,1),(3,2),(5,1),(4,3)] := grow (k := 2) [16842753,258,33751040,131331,16908802] g187 g867 g205
private theorem g1033 : Wins 4 [(3,2),(6,1),(7,1),(10,2),(9,4)] := grow (k := 3) [515,131332,17104898,34013187,17040133] g616 g1032 g885
private theorem g1034 : Wins 4 [(7,6),(9,2)] := grow (k := 3) [67371523,197126] g519 g408 g32
private theorem g1035 : Wins 5 [(12,2),(8,7),(4,2),(19,6)] := grow (k := 4) [197129,101122305,516,34145290] g1031 g1033 g1034
private theorem g1036 : Wins 3 [(3,2),(1,1),(5,3),(4,1)] := grow (k := 2) [515,257,33751298,16908290] g192 g19 g31
private theorem g1037 : Wins 2 [(1,1),(2,1),(2,1),(3,1),(1,1)] := grow (k := 1) [16842752,16908288,131328,65794,257] g14 g14 g2
private theorem g1038 : Wins 3 [(2,1),(3,3),(5,2),(2,1),(3,1),(1,1)] := grow (k := 2) [16908288,33685761,16974082,258,259,257] g1037 g298 g57
private theorem g1039 : Wins 3 [(4,1),(5,3),(3,2)] := grow (k := 2) [16908290,33751298,515] g103 g57 g103
private theorem g1040 : Wins 4 [(6,1),(8,5),(4,3),(5,3),(5,1)] := grow (k := 3) [17039362,50659843,33751297,773,65796] g1036 g1038 g1039
private theorem g1041 : Wins 3 [(2,1),(3,1),(5,1),(2,2),(3,3),(4,1)] := grow (k := 2) [16908288,65794,65796,16777474,33685761,16973825] g371 g489 g57
private theorem g1042 : Wins 2 [(2,1),(3,1),(1,1),(1,1),(2,1)] := grow (k := 1) [16908288,65794,16842752,257,131328] g14 g2 g14
private theorem g1043 : Wins 2 [(1,1),(1,1),(3,1),(2,1),(1,1),(1,1)] := grow (k := 1) [16842752,16842752,16842754,258,16777217,257] g14 g14 g3
private theorem g1044 : Wins 3 [(2,2),(1,1),(3,1),(6,1),(2,2),(2,2),(2,1),(1,1),(2,1)] := grow (k := 2) [33685504,16777217,65794,196867,33619969,16843009,16908288,257,258] g1042 g1043 g737
private theorem g1045 : Wins 3 [(2,1),(2,2),(4,3),(3,1),(6,1)] := grow (k := 2) [258,33685504,16908802,259,16973827] g57 g57 g315
private theorem g1046 : Wins 4 [(3,3),(6,1),(11,1),(4,4),(4,3),(5,1),(3,3),(5,1),(8,1)] := grow (k := 3) [33620226,196867,393477,33686018,50593792,16973826,771,65796,17170434] g1041 g1044 g1045
private theorem g1047 : Wins 3 [(6,2),(6,1),(2,2),(3,1)] := grow (k := 2) [16974083,17039362,514,65794] g277 g928 g25
private theorem g1048 : Wins 3 [(6,1),(3,2),(5,1),(2,2),(2,2),(2,1)] := grow (k := 2) [196867,33751040,196866,33619969,514,16842753] g15 g928 g56
private theorem g1049 : Wins 3 [(3,1),(2,2),(6,1),(6,2)] := grow (k := 2) [65794,514,17039362,16974083] g57 g367 g116
private theorem g1050 : Wins 4 [(9,3),(11,1),(4,4),(3,1),(8,1),(6,2)] := grow (k := 3) [16974342,327942,33686018,259,17170434,33947648] g1047 g1048 g1049
private theorem g1051 : Wins 5 [(12,3),(17,2),(8,5),(8,7),(8,4),(13,2),(6,2)] := grow (k := 4) [50921475,17498374,1288,67371780,16974597,17301765,33947648] g1040 g1046 g1050
private theorem g1052 : Wins 4 [(8,2),(8,5),(4,3)] := grow (k := 3) [197125,33817348,50593792] g21 g334 g672
private theorem g1053 : Wins 2 [(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1)] := grow (k := 1) [16842752,16842752,16842752,16777217,257,16777218,258] g2 g2 g3
private theorem g1054 : Wins 3 [(3,1),(2,2),(4,1),(3,1),(5,1),(4,2)] := grow (k := 2) [16908289,16843009,260,65794,17039361,16908546] g300 g1053 g497
private theorem g1055 : Wins 3 [(5,1),(7,2),(1,1),(4,1)] := grow (k := 2) [65796,17039619,257,16973825] g274 g304 g116
private theorem g1056 : Wins 4 [(8,1),(9,2),(5,4),(9,3)] := grow (k := 3) [17104899,34013186,16843524,17039877] g17 g1054 g1055
private theorem g1057 : Wins 3 [(1,1),(4,3),(5,2)] := grow (k := 2) [257,16843267,33751042] g16 g15 g16
private theorem g1058 : Wins 4 [(9,1),(9,5)] := grow (k := 3) [65800,50659844] g714 g1057 g6
private theorem g1059 : Wins 5 [(17,3),(8,5),(13,8)] := grow (k := 4) [17367560,1288,84476676] g1052 g1056 g1058
private theorem g1060 : Wins 6 [(29,5),(16,12),(17,10),(21,6)] := grow (k := 5) [51446284,84412168,135070212,132627] g1035 g1051 g1059
private theorem g1061 : Wins 3 [(1,1),(4,1),(7,2)] := grow (k := 2) [257,260,17039619] g266 g25 g26
private theorem g1062 : Wins 2 [(2,1),(2,1),(1,1),(2,1)] := grow (k := 1) [16908288,131328,257,258] g2 g0 g0
private theorem g1063 : Wins 3 [(2,1),(6,1),(4,1),(5,1),(2,2)] := grow (k := 2) [258,131332,16908290,17039361,16777474] g358 g1062 g114
private theorem g1064 : Wins 3 [(6,2),(5,1)] := grow (k := 2) [16974083,17039361] g35 g446 g25
private theorem g1065 : Wins 4 [(7,3),(9,2),(9,2)] := grow (k := 3) [33947905,17105156,131591] g1061 g1063 g1064
private theorem g1066 : Wins 4 [(9,3)] := grow (k := 3) [16908807] g82 g398 g90
private theorem g1067 : Wins 5 [(16,5),(9,7)] := grow (k := 4) [50921991,33555721] g1019 g1065 g1066
private theorem g1068 : Wins 6 [(16,5),(21,17)] := grow (k := 5) [1296,168560393] g1067 g550 g551
private theorem g1069 : Wins 7 [(45,17),(31,23),(23,1),(24,1)] := grow (k := 6) [84937757,286590474,279,280] g1029 g1060 g1068
private theorem g1070 : Wins 3 [(4,1),(4,1),(3,1)] := grow (k := 2) [17039360,260,16973824] g26 blank g116
private theorem g1071 : Wins 4 [(5,5),(6,3)] := grow (k := 3) [67371265,66309] g225 g1070 g32
private theorem g1072 : Wins 5 [(14,5),(10,6)] := grow (k := 4) [84475909,198151] g33 g1071 g38
private theorem g1073 : Wins 6 [(14,5),(24,15)] := grow (k := 5) [1294,151913994] g1072 g146 g49
private theorem g1074 : Wins 4 [(2,2),(12,3)] := grow (k := 3) [514,17105415] g640 g84 g85
private theorem g1075 : Wins 3 [(5,2),(6,1),(4,2)] := grow (k := 2) [16974082,17039362,66051] g103 g255 g25
private theorem g1076 : Wins 4 [(4,2),(12,2),(10,3)] := grow (k := 3) [516,34013189,17039878] g359 g1075 g877
private theorem g1077 : Wins 3 [(5,1),(4,3),(3,2)] := grow (k := 2) [196866,16843267,33751040] g103 g137 g16
private theorem g1078 : Wins 4 [(9,4),(10,2)] := grow (k := 3) [17040133,34013187] g6 g1077 g676
private theorem g1079 : Wins 5 [(2,2),(11,4),(22,5)] := grow (k := 4) [514,67698690,34210572] g1074 g1076 g1078
private theorem g1080 : Wins 3 [(3,2),(7,1),(5,2)] := grow (k := 2) [515,17039363,16974082] g31 g105 g116
private theorem g1081 : Wins 2 [(1,1),(1,1),(1,1),(3,1),(2,1)] := grow (k := 1) [16842752,16777217,257,16842754,258] g2 g2 g11
private theorem g1082 : Wins 3 [(3,2),(3,1),(2,2),(7,1),(5,1)] := grow (k := 2) [515,65794,16843009,17039363,16973826] g56 g1081 g266
private theorem g1083 : Wins 4 [(10,2),(5,3),(12,2),(5,2)] := grow (k := 3) [34013187,16908803,17105159,517] g1080 g1082 g1004
private theorem g1084 : Wins 3 [(4,1),(3,1),(8,1),(7,1)] := grow (k := 2) [16973825,259,17039364,196868] g25 g266 g25
private theorem g1085 : Wins 2 [(2,1),(3,1),(1,1)] := grow (k := 1) [258,16908289,16842752] g0 one g14
private theorem g1086 : Wins 3 [(3,2),(1,1),(4,1),(7,1),(3,1)] := grow (k := 2) [33751040,257,131330,196868,65794] g234 g1085 g5
private theorem g1087 : Wins 3 [(7,2),(2,1),(3,1)] := grow (k := 2) [17039619,258,16973824] g24 g25 g116
private theorem g1088 : Wins 4 [(10,2),(2,1),(5,1),(3,1),(12,1),(10,2)] := grow (k := 3) [34013187,16908288,65796,259,262408,16974087] g1084 g1086 g1087
private theorem g1089 : Wins 3 [(2,2),(1,1),(8,1)] := grow (k := 2) [514,257,17039364] g624 g26 g26
private theorem g1090 : Wins 3 [(8,1),(2,1)] := grow (k := 2) [17039364,258] g1 g26 g26
private theorem g1091 : Wins 4 [(2,2),(9,1),(1,1),(10,1)] := grow (k := 3) [514,16842760,257,131336] g1089 g1090 one
private theorem g1092 : Wins 5 [(10,2),(12,2),(11,1),(6,4),(22,3),(5,2)] := grow (k := 4) [522,33685514,17367042,16843525,17433100,517] g1083 g1088 g1091
private theorem g1093 : Wins 4 [(5,4),(6,1)] := grow (k := 3) [67371009,262] g71 g154 g32
private theorem g1094 : Wins 5 [(12,10),(6,1),(3,2)] := grow (k := 4) [67438087,17170432,515] g545 g223 g1093
private theorem g1095 : Wins 6 [(14,12),(17,5),(24,8)] := grow (k := 5) [168559106,17171467,50464022] g1079 g1092 g1094
private theorem g1096 : Wins 4 [(3,2)] := grow (k := 3) [33554435] blank g8 blank
private theorem g1097 : Wins 5 [(14,3),(9,3)] := grow (k := 4) [51118082,777] g1066 g1096 g86
private theorem g1098 : Wins 3 [(3,1)] := grow (k := 2) [16973824] blank blank g35
private theorem g1099 : Wins 4 [(3,1)] := grow (k := 3) [16973824] blank blank g1098
private theorem g1100 : Wins 5 [(3,3)] := grow (k := 4) [50397186] blank g1096 g1099
private theorem g1101 : Wins 6 [(17,12)] := grow (k := 5) [50530574] g49 g1097 g1100
private theorem g1102 : Wins 7 [(31,17),(24,23)] := grow (k := 6) [202441998,134221592] g1073 g1095 g1101
private theorem g1103 : Wins 8 [(76,40),(25,24)] := grow (k := 7) [287250221,387449089] g1001 g1069 g1102
private theorem g1104 : Wins 9 [(112,56),(80,80)] := grow (k := 8) [676073508,421017400] g657 g962 g1103
private theorem g1105 : Wins 4 [(5,1),(7,6)] := grow (k := 3) [17104896,67371523] g8 g30 g669
private theorem g1106 : Wins 3 [(2,1),(7,1),(5,2)] := grow (k := 2) [258,17039363,16974082] g77 g105 g116
private theorem g1107 : Wins 3 [(4,2),(3,1),(2,1),(5,1),(2,2),(2,1)] := grow (k := 2) [16908546,259,16908288,17039361,16777474,131328] g65 g211 g534
private theorem g1108 : Wins 3 [(4,3),(2,1),(5,2)] := grow (k := 2) [16843267,258,33751042] g31 g15 g16
private theorem g1109 : Wins 4 [(5,5),(9,1),(7,3),(6,2)] := grow (k := 3) [67305730,131335,16908805,33882113] g1106 g1107 g1108
private theorem g1110 : Wins 3 [(4,2),(3,2)] := grow (k := 2) [33751041,515] g5 g1 g5
private theorem g1111 : Wins 4 [(9,5),(3,2)] := grow (k := 3) [50659844,515] g1110 g17 g6
private theorem g1112 : Wins 5 [(14,6),(9,9)] := grow (k := 4) [84476165,50464263] g1105 g1109 g1111
private theorem g1113 : Wins 5 [(9,6)] := grow (k := 4) [16778505] g38 g557 blank
private theorem g1114 : Wins 6 [(23,15)] := grow (k := 5) [101255438] g49 g1112 g1113
private theorem g1115 : Wins 4 [(7,3)] := grow (k := 3) [16777735] g82 g93 blank
private theorem g1116 : Wins 5 [(17,7)] := grow (k := 4) [50791434] g54 g164 g1115
private theorem g1117 : Wins 4 [(16,1)] := grow (k := 3) [17301512] blank g131 g131
private theorem g1118 : Wins 5 [(17,1),(7,6)] := grow (k := 4) [17825793,1543] g33 one g1117
private theorem g1119 : Wins 4 [(6,1)] := grow (k := 3) [17170432] blank blank g71
private theorem g1120 : Wins 5 [(6,1)] := grow (k := 4) [17170432] blank blank g1119
private theorem g1121 : Wins 6 [(23,8)] := grow (k := 5) [17172241] g1116 g1118 g1120
private theorem g1122 : Wins 7 [(23,23)] := grow (k := 6) [134221591] g1114 g1121 blank
private theorem g1123 : Wins 8 [(56,55)] := grow (k := 7) [387391521] g580 g629 g1122
private theorem g1124 : Wins 6 [(18,10)] := grow (k := 5) [17041678] g49 g966 g156
private theorem g1125 : Wins 3 [(4,1),(7,1),(4,2)] := grow (k := 2) [16973825,16973828,66051] g5 g353 g69
private theorem g1126 : Wins 3 [(4,4),(4,1)] := grow (k := 2) [50462978,260] g114 g31 g5
private theorem g1127 : Wins 4 [(5,4),(11,3)] := grow (k := 3) [67371009,17039879] g82 g1125 g1126
private theorem g1128 : Wins 5 [(14,9),(12,3)] := grow (k := 4) [67437833,51052545] g38 g969 g1127
private theorem g1129 : Wins 3 [(3,3),(5,1),(5,1),(3,2),(2,1)] := grow (k := 2) [33685761,16973826,196866,515,16908288] g254 g298 g19
private theorem g1130 : Wins 4 [(8,4),(7,4),(8,1)] := grow (k := 3) [50659587,16909061,17170434] g163 g1129 g535
private theorem g1131 : Wins 3 [(3,1),(2,2),(6,2),(6,1)] := grow (k := 2) [65794,514,16974083,17039362] g57 g687 g25
private theorem g1132 : Wins 3 [(3,2),(4,1),(2,2),(3,2),(2,2),(3,1)] := grow (k := 2) [33751040,131330,33619969,16843010,16777474,259] g298 g433 g56
private theorem g1133 : Wins 3 [(3,3),(4,1),(4,2),(3,2)] := grow (k := 2) [33685761,16973825,16908546,515] g254 g211 g19
private theorem g1134 : Wins 4 [(3,3),(4,1),(7,3),(5,4),(8,2),(9,1)] := grow (k := 3) [50528256,17039360,33816835,33751554,131590,196870] g1131 g1132 g1133
private theorem g1135 : Wins 3 [(7,1),(4,2),(3,2),(2,1),(2,2)] := grow (k := 2) [17039363,16908546,515,16908288,16843009] g207 g564 g236
private theorem g1136 : Wins 4 [(11,3),(5,3),(9,2)] := grow (k := 3) [17039879,33685763,34013186] g619 g1135 g972
private theorem g1137 : Wins 5 [(14,3),(9,4),(12,7),(17,3)] := grow (k := 4) [51052547,66568,50660359,34144520] g1130 g1134 g1136
private theorem g1138 : Wins 4 [(4,3),(7,3)] := grow (k := 3) [50593792,16777735] g82 g93 g63
private theorem g1139 : Wins 5 [(4,3),(17,7)] := grow (k := 4) [50593792,50791434] g54 g164 g1138
private theorem g1140 : Wins 6 [(18,12),(29,10)] := grow (k := 5) [50596110,118555404] g1128 g1137 g1139
private theorem g1141 : Wins 3 [(4,2),(7,1)] := grow (k := 2) [33751041,196868] g26 g22 g5
private theorem g1142 : Wins 4 [(9,5),(7,1)] := grow (k := 3) [50659844,263] g1141 g17 g6
private theorem g1143 : Wins 3 [(3,2),(4,2),(3,2),(5,1)] := grow (k := 2) [33685505,16908546,515,16973826] g103 g220 g315
private theorem g1144 : Wins 3 [(6,2),(3,2),(5,1)] := grow (k := 2) [16974083,33685505,65796] g25 g928 g83
private theorem g1145 : Wins 4 [(9,2),(5,3),(7,4),(10,1)] := grow (k := 3) [33947651,773,33751556,17104901] g195 g1143 g1144
private theorem g1146 : Wins 5 [(12,7),(17,5)] := grow (k := 4) [33752329,67764487] g1142 g1145 g67
private theorem g1147 : Wins 4 [(7,1),(10,4)] := grow (k := 3) [263,33882629] g84 g53 g47
private theorem g1148 : Wins 5 [(7,1),(17,7)] := grow (k := 4) [263,50791434] g1147 g164 g1115
private theorem g1149 : Wins 6 [(7,1),(29,12)] := grow (k := 5) [17235968,118555916] g999 g1146 g1148
private theorem g1150 : Wins 7 [(7,1),(47,22)] := grow (k := 6) [17235968,203229714] g1124 g1140 g1149
private theorem g1151 : Wins 4 [(13,2)] := grow (k := 3) [34013190] blank g70 g82
private theorem g1152 : Wins 5 [(27,2),(3,2)] := grow (k := 4) [34471949,515] g1096 g1151 g95
private theorem g1153 : Wins 4 [(7,2)] := grow (k := 3) [33619974] blank g70 g90
private theorem g1154 : Wins 5 [(17,1),(7,2)] := grow (k := 4) [17825793,519] g1153 one g1117
private theorem g1155 : Wins 5 [(19,1)] := grow (k := 4) [17825795] blank g1099 g1117
private theorem g1156 : Wins 6 [(36,1),(34,2),(3,2)] := grow (k := 5) [18022417,459291,515] g1152 g1154 g1155
private theorem g1157 : Wins 4 [(4,1),(5,3)] := grow (k := 3) [260,50659328] g154 blank g6
private theorem g1158 : Wins 5 [(4,1),(5,3),(13,2)] := grow (k := 4) [17039360,50659328,525] g1151 blank g1157
private theorem g1159 : Wins 4 [(3,1),(6,2)] := grow (k := 3) [259,33947648] g1098 blank g70
private theorem g1160 : Wins 5 [(9,1),(3,1),(6,2)] := grow (k := 4) [17367040,259,518] g1159 blank g557
private theorem g1161 : Wins 4 [(11,2)] := grow (k := 3) [33882118] blank g70 g47
private theorem g1162 : Wins 5 [(13,2)] := grow (k := 4) [34275330] blank g99 g1161
private theorem g1163 : Wins 6 [(13,1),(13,2),(6,3),(19,2)] := grow (k := 5) [590084,34406400,66309,393741] g1158 g1160 g1162
private theorem g1164 : Wins 3 [(3,2),(3,3),(5,1)] := grow (k := 2) [515,50462721,196866] g31 g69 g5
private theorem g1165 : Wins 4 [(10,2),(8,4)] := grow (k := 3) [197127,50659587] g619 g1164 g6
private theorem g1166 : Wins 4 [(8,2)] := grow (k := 3) [33685510] blank g70 g98
private theorem g1167 : Wins 5 [(18,6)] := grow (k := 4) [34079754] g54 g1165 g1166
private theorem g1168 : Wins 6 [(19,6)] := grow (k := 5) [101842945] blank g1120 g1167
private theorem g1169 : Wins 7 [(49,1),(47,2),(22,8)] := grow (k := 6) [852260,852514,101908995] g1156 g1163 g1168
private theorem g1170 : Wins 4 [(6,2)] := grow (k := 3) [33554438] blank g70 blank
private theorem g1171 : Wins 5 [(8,2)] := grow (k := 4) [33947650] blank g99 g1170
private theorem g1172 : Wins 6 [(8,2)] := grow (k := 5) [520] g1171 blank blank
private theorem g1173 : Wins 7 [(8,2)] := grow (k := 6) [520] g1172 blank blank
private theorem g1174 : Wins 8 [(56,1),(55,24)] := grow (k := 7) [3211527,34084399] g1150 g1169 g1173
private theorem g1175 : Wins 4 [(8,1)] := grow (k := 3) [17301504] blank blank g131
private theorem g1176 : Wins 5 [(24,1)] := grow (k := 4) [17825800] blank g1175 g1117
private theorem g1177 : Wins 6 [(24,1)] := grow (k := 5) [18350080] blank blank g1176
private theorem g1178 : Wins 7 [(24,1)] := grow (k := 6) [18350080] blank blank g1177
private theorem g1179 : Wins 8 [(24,1)] := grow (k := 7) [18350080] blank blank g1178
private theorem g1180 : Wins 9 [(80,56)] := grow (k := 8) [18364216] g1123 g1174 g1179
private theorem g1181 : Wins 10 [(192,136)] := grow (k := 9) [944787568] g555 g1104 g1180
private theorem g1182 : Wins 4 [(7,1),(6,1)] := grow (k := 3) [17235968,262] g71 blank g93
private theorem g1183 : Wins 5 [(8,7)] := grow (k := 4) [16844295] g33 g1182 one
private theorem g1184 : Wins 3 [(5,1),(7,2),(2,1)] := grow (k := 2) [65796,17039619,16908288] g116 g182 g44
private theorem g1185 : Wins 2 [(4,1),(1,1),(2,1)] := grow (k := 1) [16908290,16842752,258] g0 g0 g14
private theorem g1186 : Wins 3 [(5,1),(1,1),(2,2),(2,2),(4,2),(3,1)] := grow (k := 2) [17039361,16842752,16777474,16777474,16908546,259] g298 g531 g1185
private theorem g1187 : Wins 3 [(1,1),(5,2),(4,3)] := grow (k := 2) [257,33751042,16843267] g16 g19 g20
private theorem g1188 : Wins 4 [(6,2),(7,2),(9,2),(5,5)] := grow (k := 3) [16843013,33882114,131591,67305730] g1184 g1186 g1187
private theorem g1189 : Wins 4 [(7,6),(5,2)] := grow (k := 3) [67371523,517] g66 g30 g32
private theorem g1190 : Wins 5 [(9,8),(14,7)] := grow (k := 4) [101122562,33883401] g18 g1188 g1189
private theorem g1191 : Wins 6 [(22,16)] := grow (k := 5) [151914248] g1183 g1190 g49
private theorem g1192 : Wins 3 [(5,1),(4,1),(4,1)] := grow (k := 2) [17039361,260,16973825] g26 g115 g116
private theorem g1193 : Wins 4 [(5,4),(5,5)] := grow (k := 3) [16777989,67371265] g40 g1192 g32
private theorem g1194 : Wins 5 [(14,9),(5,5)] := grow (k := 4) [67437833,84213760] g38 g46 g1193
private theorem g1195 : Wins 3 [(1,1),(4,1),(5,2),(3,3)] := grow (k := 2) [257,16908290,33751042,16777731] g16 g57 g103
private theorem g1196 : Wins 4 [(7,1),(5,4),(8,5)] := grow (k := 3) [65798,67371009,33751813] g87 g1195 g413
private theorem g1197 : Wins 3 [(3,1),(3,1),(2,2),(4,4),(1,1)] := grow (k := 2) [16908289,259,514,50462978,16842752] g277 g205 g207
private theorem g1198 : Wins 2 [(1,1),(1,1),(2,1),(1,1),(1,1),(1,1),(2,1)] := grow (k := 1) [16842752,16842752,16777218,16842752,16777217,257,258] g2 g14 g3
private theorem g1199 : Wins 3 [(4,1),(4,1),(2,2),(3,2),(3,1),(2,1),(4,1)] := grow (k := 2) [16973825,16973825,514,16843010,65794,65793,16908290] g484 g1198 g700
private theorem g1200 : Wins 4 [(7,1),(7,1),(5,4),(4,4),(5,3),(5,3)] := grow (k := 3) [262403,262403,33751554,1028,50593793,33816833] g1197 g1199 g412
private theorem g1201 : Wins 3 [(1,1),(5,2),(3,3)] := grow (k := 2) [257,33751042,16777731] g16 g4 g5
private theorem g1202 : Wins 4 [(7,1),(4,4),(8,5)] := grow (k := 3) [65798,67371008,33751813] g87 g1201 g413
private theorem g1203 : Wins 5 [(14,2),(9,8),(11,5),(11,5)] := grow (k := 4) [17236231,67372037,84410371,197896] g1196 g1200 g1202
private theorem g1204 : Wins 3 [(6,2),(3,2)] := grow (k := 2) [16974083,33685505] g35 g137 g83
private theorem g1205 : Wins 2 [(2,2),(1,1),(2,1)] := grow (k := 1) [16843009,16777217,258] g2 g3 one
private theorem g1206 : Wins 3 [(2,2),(4,3),(4,2)] := grow (k := 2) [33685504,16843267,16908546] g31 g139 g1205
private theorem g1207 : Wins 4 [(8,2),(7,6)] := grow (k := 3) [131590,67371523] g1204 g1206 g32
private theorem g1208 : Wins 5 [(8,2),(11,11)] := grow (k := 4) [520,84149767] g1207 g108 g48
private theorem g1209 : Wins 6 [(22,11),(16,16)] := grow (k := 5) [34081038,185271557] g1194 g1203 g1208
private theorem g1210 : Wins 7 [(38,27)] := grow (k := 6) [185602070] g1191 g1209 g518

private def Clique (k m : ℕ) : Prop :=
  ∀ (V : Finset (Fin 328)) (E : Finset (Finset (Fin 328))), V.card ≤ m →
    (∀ p ∈ E, p ⊆ V ∧ p.card = 2) → searchable 328 k E

private theorem base : Clique 0 2 := by
  intro V E v h
  have eq (p) (hp : p ∈ E) : p = V :=
    eq_of_subset_of_card_le (h p hp).1 ((h p hp).2.symm ▸ v)
  exact tiny _ _ (card_le_one.mpr fun p hp q hq => (eq p hp).trans (eq q hq).symm)

private theorem enlarge {I J : Finset (Fin 328)} (d : Disjoint I J) (m : ℕ)
    (l : I.card ≤ m) (u : m + J.card ≤ 328) :
    ∃ B, I ⊆ B ∧ Disjoint B J ∧ B.card = m := by
  have h : (I ∪ J)ᶜ.card = 328 - (I.card+J.card) := by
    rw [card_compl,card_union_of_disjoint d,Fintype.card_fin]
  obtain ⟨K,k,c⟩ := pick (I ∪ J)ᶜ (show m-I.card ≤ (I ∪ J)ᶜ.card by omega)
  have f : Disjoint I K := disjoint_left.mpr fun _ a b => mem_compl.mp (k b) (mem_union_left _ a)
  have g : Disjoint K J := disjoint_left.mpr fun _ a b => mem_compl.mp (k a) (mem_union_right _ b)
  exact ⟨I ∪ K,subset_union_left,disjoint_union_left.mpr ⟨d,g⟩,by rw [card_union_of_disjoint f]; omega⟩

private theorem extend {a m b k : ℕ} (prev : Clique k a) (mix : Wins k [(m,b)])
    (le : a ≤ m) (small : b ≤ a) (bound : m+b ≤ 328) : Clique (k+1) (a+b) := by
  intro V E v h
  obtain ⟨I,i,d⟩ := pick V (min_le_right a V.card)
  let J := V \ I
  have j : J.card ≤ b := by unfold J; rw [card_sdiff_of_subset i]; omega
  have separate : Disjoint I J := disjoint_left.mpr fun _ f g => (mem_sdiff.mp g).2 f
  obtain ⟨A,u,dis,ca⟩ := enlarge separate m (by omega) (by omega)
  obtain ⟨B,w,dis',cb⟩ := enlarge dis.symm b j (by omega)
  rw [searchable]
  refine ⟨I,?_⟩
  intro z
  fin_cases z
  · apply prev J _ (j.trans small)
    intro p hp
    obtain ⟨e,q⟩ := mem_filter.mp hp
    change (p ∩ I).card = 0 at q
    refine ⟨fun x hx => mem_sdiff.mpr ⟨(h p e).1 hx,?_⟩,(h p e).2⟩
    intro l
    have y := mem_inter.mpr ⟨hx,l⟩
    simp [card_eq_zero.mp q] at y
  · apply mix univ
    refine ⟨A,B,subset_univ _,subset_univ _,dis'.symm,ca,cb,?_⟩
    intro p hp
    obtain ⟨hp,notCross⟩ := hp
    obtain ⟨e,q⟩ := mem_filter.mp hp
    change (p ∩ I).card = 1 at q
    obtain ⟨sub,sz⟩ := h p e
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp sz
    rw [pairhit ne] at q
    apply notCross
    have xV := sub (show x ∈ ({x,y} : Finset (Fin 328)) by simp)
    have yV := sub (show y ∈ ({x,y} : Finset (Fin 328)) by simp)
    by_cases px : x ∈ I
    · have py : y ∉ I := by intro f; simp [px,f] at q
      exact ⟨x,u px,y,w (mem_sdiff.mpr ⟨yV,py⟩),rfl⟩
    · have py : y ∈ I := by by_contra f; simp [px,f] at q
      exact ⟨y,u py,x,w (mem_sdiff.mpr ⟨xV,px⟩),pair_comm _ _⟩
  · apply prev I _ (by omega)
    intro p hp
    obtain ⟨e,q⟩ := mem_filter.mp hp
    change (p ∩ I).card = 2 at q
    have eq := eq_of_subset_of_card_le (inter_subset_left : p ∩ I ⊆ p)
      (le_of_eq ((h p e).2.trans q.symm))
    exact ⟨inter_eq_left.mp eq,(h p e).2⟩

private theorem limit : Clique 11 328 := by
  have a : Clique 1 2 := by
    intro V E v h
    rw [searchable]
    exact ⟨∅,fun _ => base V _ v (fun p hp => h p (mem_filter.mp hp).1)⟩
  have b : Clique 2 3 := extend a g0 (by decide) (by decide) (by decide)
  have c : Clique 3 5 := extend b g5 (by decide) (by decide) (by decide)
  have d : Clique 4 8 := extend c g6 (by decide) (by decide) (by decide)
  have e : Clique 5 13 := extend d g38 (by decide) (by decide) (by decide)
  have f : Clique 6 22 := extend e g49 (by decide) (by decide) (by decide)
  have g : Clique 7 38 := extend f g1191 (by decide) (by decide) (by decide)
  have j : Clique 8 65 := extend g g1210 (by decide) (by decide) (by decide)
  have l : Clique 9 112 := extend j g554 (by decide) (by decide) (by decide)
  have o : Clique 10 192 := extend l g555 (by decide) (by decide) (by decide)
  exact extend o g1181 (by decide) (by decide) (by decide)

end GroupSearch

theorem OMA.solution : OMA.R_arxiv_2609_38489_R1.H2 :=
  GroupSearch.limit univ _ (by simp) (fun _ hp => mem_powersetCard.mp hp)
