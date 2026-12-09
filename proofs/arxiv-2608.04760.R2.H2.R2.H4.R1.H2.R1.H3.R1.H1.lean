import OMAReductions.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H2_R1_H3_R1
import Mathlib



-- Local copy of the restricted sumset in the A ×ˢ A form these proofs were written for. It is definitionally equal to
-- OMA.S_arxiv_2608_04760.restrictedSumset (A ×ˢ A unfolds to A.product A); OMA.solution below meets the
-- hypothesis of this problem through that definitional equality.
namespace OMA.S_arxiv_2402_01471
def restrictedSumset (A : Finset ℕ) : Finset ℕ :=
  ((A ×ˢ A).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 + p.2)
end OMA.S_arxiv_2402_01471

namespace FreimanLevFastRup

abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev Step := Clause × List Nat

def scl (xs : List Int) : Clause :=
  xs.map fun z => (z.natAbs, decide (0 < z))

def Lit.flip (l : Lit) : Lit := (l.1, !l.2)

def Lit.key (l : Lit) : Nat := 2*l.1 + (if l.2 then 1 else 0)

theorem key_inj : Function.Injective Lit.key := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  cases b <;> cases c <;> simp [Lit.key] at h ⊢ <;> omega

def TrueLit (v : Nat → Bool) (l : Lit) : Prop := v l.1 = l.2

def SatClause (v : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, TrueLit v l

def Dead (v : Nat → Bool) (b : Nat) : Prop :=
  ∀ l, b.testBit l.key = true → ¬ TrueLit v l

def block (b : Nat) (l : Lit) : Nat := b ||| (1 <<< l.key)

theorem block_sound {v : Nat → Bool} {b : Nat} {l : Lit}
    (hb : Dead v b) (hl : ¬ TrueLit v l) : Dead v (block b l) := by
  intro m hm ht
  rw [block, Nat.testBit_lor, Bool.or_eq_true] at hm
  rcases hm with hm | hm
  · exact hb m hm ht
  · have he : m.key = l.key := by
      rw [Nat.testBit_shiftLeft] at hm
      have hge : decide (l.key ≤ m.key) = true := by grind
      have hh : Nat.testBit 1 (m.key-l.key) = true := by grind
      have hz := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hh
      simp only [decide_eq_true_eq] at hge
      omega
    exact hl (key_inj he ▸ ht)

def rupGo (blocked : Nat) : List Clause → Bool
  | [] => false
  | c :: rest =>
    match c.filter (fun l => !blocked.testBit l.key) with
    | [] => true
    | [l] => rupGo (block blocked l.flip) rest
    | _ => false

theorem dead_flip {v : Nat → Bool} {l : Lit} (h : TrueLit v l) : ¬ TrueLit v l.flip := by
  rcases l with ⟨i,b⟩
  cases b <;> simp_all [TrueLit, Lit.flip]

theorem rupGo_sound (v : Nat → Bool) (db : List Clause) (blocked : Nat)
    (hb : Dead v blocked) (hd : ∀ c ∈ db, SatClause v c) (h : rupGo blocked db = true) :
    False := by
  induction db generalizing blocked with
  | nil => simp [rupGo] at h
  | cons c db ih =>
    obtain ⟨l,hl,ht⟩ := hd c (by simp)
    have hmem : l ∈ c.filter (fun x => !blocked.testBit x.key) :=
      List.mem_filter.mpr ⟨hl, by
        have hn : blocked.testBit l.key ≠ true := fun k => hb l k ht
        simp [Bool.eq_false_iff.mpr hn]⟩
    cases he : c.filter (fun x => !blocked.testBit x.key) with
    | nil => rw [he] at hmem; simp at hmem
    | cons x xs =>
      cases xs with
      | nil =>
        have hlx : l = x := by rw [he] at hmem; simpa using hmem
        have ht' : TrueLit v x := hlx ▸ ht
        exact ih (block blocked x.flip) (block_sound hb (dead_flip ht'))
          (fun y hy => hd y (List.mem_cons_of_mem _ hy)) (by simpa only [rupGo, he] using h)
      | cons y ys => simp only [rupGo, he, Bool.false_eq_true] at h

def blockedOf (c : Clause) : Nat := c.foldl block 0

theorem foldl_block_sound (v : Nat → Bool) (c : Clause) (b : Nat) (hb : Dead v b)
    (hc : ∀ l ∈ c, ¬ TrueLit v l) : Dead v (c.foldl block b) := by
  induction c generalizing b with
  | nil => exact hb
  | cons l c ih =>
    exact ih _ (block_sound hb (hc l (by simp))) (fun x hx => hc x (by simp [hx]))

def fallback : Clause := [(0,true),(0,false)]

theorem fallback_sat (v : Nat → Bool) : SatClause v fallback := by
  cases h : v 0 with
  | false => exact ⟨(0,false),by decide,h⟩
  | true => exact ⟨(0,true),by decide,h⟩

inductive Trie where
  | empty
  | node (c : Clause) (left right : Trie)

def Trie.get : Trie → Nat → Clause
  | .empty, _ => fallback
  | .node c left right, i =>
    if i = 0 then c
    else if i % 2 = 1 then left.get (i/2) else right.get ((i-1)/2)

def Trie.put : Nat → Trie → Nat → Clause → Trie
  | 0, db, _, _ => db
  | fuel+1, db, i, c =>
    let (old,l,r) := match db with
      | .empty => (fallback,.empty,.empty)
      | .node old l r => (old,l,r)
    if i = 0 then .node c l r
    else if i % 2 = 1 then .node old (l.put fuel (i/2) c) r
    else .node old l (r.put fuel ((i-1)/2) c)

def Trie.Sound (v : Nat → Bool) : Trie → Prop
  | .empty => True
  | .node c l r => SatClause v c ∧ l.Sound v ∧ r.Sound v

theorem Trie.get_sound (v : Nat → Bool) (db : Trie) (h : db.Sound v) (i : Nat) :
    SatClause v (db.get i) := by
  induction db generalizing i with
  | empty => exact fallback_sat v
  | node c l r ihl ihr =>
    obtain ⟨hc,hl,hr⟩ := h
    simp only [Trie.get]
    split_ifs
    · exact hc
    · exact ihl hl _
    · exact ihr hr _

theorem Trie.put_sound (v : Nat → Bool) (fuel : Nat) (db : Trie)
    (h : db.Sound v) (i : Nat) (c : Clause) (hc : SatClause v c) :
    (db.put fuel i c).Sound v := by
  induction fuel generalizing db i with
  | zero => exact h
  | succ fuel ih =>
    cases db <;> simp only [Trie.put] <;> split_ifs
    · exact ⟨hc,trivial,trivial⟩
    · exact ⟨fallback_sat v,ih Trie.empty trivial _,trivial⟩
    · exact ⟨fallback_sat v,trivial,ih Trie.empty trivial _⟩
    · exact ⟨hc,h.2.1,h.2.2⟩
    · exact ⟨h.1,ih _ h.2.1 _,h.2.2⟩
    · exact ⟨h.1,h.2.1,ih _ h.2.2 _⟩

def initial (db : Trie) (i : Nat) : List Clause → Trie
  | [] => db
  | c::cs => initial (db.put 20 i c) (i+1) cs

theorem initial_sound (v : Nat → Bool) (db : Trie) (i : Nat) (cs : List Clause)
    (hd : db.Sound v) (hc : ∀ c ∈ cs, SatClause v c) :
    (initial db i cs).Sound v := by
  induction cs generalizing db i with
  | nil => exact hd
  | cons c cs ih =>
    exact ih _ _ (Trie.put_sound v _ db hd i c (hc c (by simp)))
      (fun d hd => hc d (by simp [hd]))

def replay (db : Trie) (i : Nat) : List Step → Bool
  | [] => false
  | (c,hints) :: rest =>
    if rupGo (blockedOf c) (hints.map db.get) then
      if c.isEmpty then true else replay (db.put 20 i c) (i+1) rest
    else false

theorem replay_sound (v : Nat → Bool) (db : Trie) (i : Nat) (steps : List Step)
    (hd : db.Sound v) (h : replay db i steps = true) : False := by
  classical
  induction steps generalizing db i with
  | nil => simp [replay] at h
  | cons next rest ih =>
    obtain ⟨c,hints⟩ := next
    simp only [replay] at h
    split at h
    next hr =>
      have hc : SatClause v c := by
        by_contra hn
        apply rupGo_sound v (hints.map db.get) (blockedOf c)
        · apply foldl_block_sound
          · intro l hl; simp at hl
          · intro l hl ht; exact hn ⟨l,hl,ht⟩
        · intro e he
          obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
          exact db.get_sound v hd j
        · exact hr
      cases c with
      | nil => simp [SatClause] at hc
      | cons x xs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, if_false] at h
        exact ih _ _ (db.put_sound v _ hd _ _ hc) h
    next => contradiction

end FreimanLevFastRup

namespace FreimanLevLinear

open scoped BigOperators

abbrev Row (n : ℕ) := Fin n → ℤ

def dot {n : ℕ} (r x : Row n) : ℤ := ∑ i, r i * x i

def linComb {n : ℕ} (rows : ℕ → Row n) : List (ℕ × ℤ) → Row n
  | [] => fun _ => 0
  | (i,c) :: rest => fun j => c * rows i j + linComb rows rest j

theorem linComb_zero {n : ℕ} (rows : ℕ → Row n) (terms : List (ℕ × ℤ)) (x : Row n)
    (ht : ∀ t ∈ terms, dot (rows t.1) x = 0) : dot (linComb rows terms) x = 0 := by
  induction terms with
  | nil => simp [dot, linComb]
  | cons t terms ih =>
    obtain ⟨i,c⟩ := t
    have hhead : dot (rows i) x = 0 := ht (i,c) (by simp)
    have htail : dot (linComb rows terms) x = 0 := ih (fun t h => ht t (by simp [h]))
    simp only [dot,linComb,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum] at *
    simp [hhead,htail]

structure Conflict where
  target : ℕ
  scale : ℤ
  terms : List (ℕ × ℤ)

def valid {n : ℕ} (rows : ℕ → Row n) (core : List (ℕ × Bool)) (w : Conflict) : Prop :=
  (∀ t ∈ w.terms, (t.1,true) ∈ core) ∧
  if w.target = 0 then
    (∀ j : Fin n, 0 ≤ linComb rows w.terms j) ∧ ∃ j : Fin n, 0 < linComb rows w.terms j
  else
    (w.target,false) ∈ core ∧ w.scale ≠ 0 ∧
      ∀ j : Fin n, linComb rows w.terms j = w.scale * rows w.target j

instance {n : ℕ} (rows : ℕ → Row n) (core : List (ℕ × Bool)) (w : Conflict) :
    Decidable (valid rows core w) := by unfold valid; infer_instance

theorem valid_conflict {n : ℕ} (rows : ℕ → Row n) (core : List (ℕ × Bool)) (w : Conflict)
    (x : Row n) (hx : ∀ j, 0 < x j) (h : valid rows core w)
    (hc : ∀ l ∈ core, decide (dot (rows l.1) x = 0) = l.2) : False := by
  obtain ⟨hterms,hcert⟩ := h
  have hz := linComb_zero rows w.terms x (fun t ht => by
    simpa using hc (t.1,true) (hterms t ht))
  split at hcert
  · obtain ⟨hn,j,hj⟩ := hcert
    have hp : 0 < dot (linComb rows w.terms) x := by
      unfold dot
      apply Finset.sum_pos'
      · intro i _
        exact mul_nonneg (hn i) (hx i).le
      · exact ⟨j, Finset.mem_univ _, mul_pos hj (hx j)⟩
    omega
  · obtain ⟨hmem,hs,he⟩ := hcert
    have hrow : linComb rows w.terms = fun j => w.scale * rows w.target j := funext he
    rw [hrow] at hz
    simp only [dot,mul_assoc,← Finset.mul_sum] at hz
    have hzero := (mul_eq_zero.mp hz).resolve_left hs
    have hn : dot (rows w.target) x ≠ 0 := by simpa using hc (w.target,false) hmem
    exact hn hzero

end FreimanLevLinear

namespace FreimanLevCertified

open FreimanLevFastRup FreimanLevLinear

def certifyRow {n : ℕ} (rows : ℕ → Row n) (limit : ℕ)
    (row : Clause × Conflict) : Prop :=
  valid rows row.1 row.2 ∧ ∀ l ∈ row.1, l.1 ≤ limit

instance {n : ℕ} (rows : ℕ → Row n) (limit : ℕ) (row : Clause × Conflict) :
    Decidable (certifyRow rows limit row) := by unfold certifyRow; infer_instance

def assignment {n : ℕ} (rows : ℕ → Row n) (limit : ℕ) (x : Row n)
    (external : ℕ → Bool) (i : ℕ) : Bool :=
  if i ≤ limit then decide (dot (rows i) x = 0) else external i

theorem certifiedClause {n : ℕ} (rows : ℕ → Row n) (limit : ℕ) (x : Row n)
    (hx : ∀ j, 0 < x j) (external : ℕ → Bool) (row : Clause × Conflict)
    (hrow : certifyRow rows limit row) :
    SatClause (assignment rows limit x external) (row.1.map Lit.flip) := by
  classical
  by_contra hn
  refine valid_conflict rows row.1 row.2 x hx hrow.1 ?_
  intro l hl
  have nh : ¬ TrueLit (assignment rows limit x external) (Lit.flip l) := fun h =>
    hn ⟨Lit.flip l,List.mem_map.mpr ⟨l,hl,rfl⟩,h⟩
  have he : assignment rows limit x external l.1 = l.2 := by
    rcases l with ⟨i,b⟩
    cases b <;> simpa [TrueLit,Lit.flip] using nh
  simpa [assignment, hrow.2 l hl] using he

def clauses (base : List Clause) (data : List (Clause × Conflict)) : List Clause :=
  base ++ data.map fun row => row.1.map Lit.flip

theorem no_model {n : ℕ} (rows : ℕ → Row n) (limit : ℕ) (x : Row n)
    (hx : ∀ j, 0 < x j) (external : ℕ → Bool) (base : List Clause)
    (data : List (Clause × Conflict)) (trace : List Step)
    (hbase : ∀ c ∈ base, SatClause (assignment rows limit x external) c)
    (hdata : ∀ row ∈ data, certifyRow rows limit row)
    (hcheck : replay (initial .empty 1 (clauses base data)) ((clauses base data).length+1) trace = true) :
    False := by
  refine replay_sound (assignment rows limit x external) _ _
    trace (initial_sound _ .empty 1 _ trivial ?_) hcheck
  intro c hc
  rcases List.mem_append.mp hc with hh | hh
  · exact hbase c hh
  · obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hh
    exact certifiedClause rows limit x hx external row (hdata row hr)


def checkRow {n : ℕ} (rows : ℕ → Row n) (limit : ℕ) (row : Clause × Conflict) : Bool :=
  let (core,w) := row
  let comb := linComb rows w.terms
  w.terms.all (fun t => core.contains (t.1,true)) &&
    core.all (fun l => decide (l.1 ≤ limit)) &&
    (if w.target = 0 then
      (List.finRange n).all (fun j => decide (0 ≤ comb j)) &&
        (List.finRange n).any (fun j => decide (0 < comb j))
    else
      core.contains (w.target,false) && decide (w.scale ≠ 0) &&
        (List.finRange n).all fun j => decide (comb j = w.scale * rows w.target j))

theorem checkRow_sound {n : ℕ} (rows : ℕ → Row n) (limit : ℕ) (row : Clause × Conflict)
    (h : checkRow rows limit row = true) : certifyRow rows limit row := by
  obtain ⟨core,w⟩ := row
  unfold checkRow at h
  dsimp only at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.contains_iff_mem,
    ] at h
  refine ⟨⟨h.1.1,?_⟩,h.1.2⟩
  have hb := h.2
  by_cases ht : w.target = 0
  · rw [if_pos ht] at hb ⊢
    simpa [List.all_eq_true, List.any_eq_true] using hb
  · rw [if_neg ht] at hb ⊢
    simpa [List.all_eq_true, and_assoc] using hb

end FreimanLevCertified

namespace FreimanLevFastRup

def afterBatch (db : Trie) (i : ℕ) : List Step → Trie
  | [] => db
  | (c,_) :: rest => afterBatch (db.put 20 i c) (i+1) rest

def replayBatch (db : Trie) (i : ℕ) : List Step → Bool
  | [] => true
  | (c,hints) :: rest =>
    rupGo (blockedOf c) (hints.map db.get) && replayBatch (db.put 20 i c) (i+1) rest

theorem rup_sound (v : ℕ → Bool) (db : Trie) (c : Clause) (hints : List ℕ)
    (hd : db.Sound v) (h : rupGo (blockedOf c) (hints.map db.get) = true) :
    SatClause v c := by
  classical
  by_contra hn
  apply rupGo_sound v (hints.map db.get) (blockedOf c)
  · apply foldl_block_sound
    · intro l hl
      simp at hl
    · intro l hl ht
      exact hn ⟨l,hl,ht⟩
  · intro e he
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
    exact db.get_sound v hd j
  · exact h

theorem replayBatch_sound (v : ℕ → Bool) (db : Trie) (i : ℕ) (steps : List Step)
    (hd : db.Sound v) (h : replayBatch db i steps = true) :
    (afterBatch db i steps).Sound v ∧ ∀ s ∈ steps, SatClause v s.1 := by
  induction steps generalizing db i with
  | nil => exact ⟨hd,by simp⟩
  | cons step steps ih =>
    obtain ⟨c,hints⟩ := step
    simp only [replayBatch, Bool.and_eq_true] at h
    have hc := rup_sound v db c hints hd h.1
    obtain ⟨hd',hrest⟩ := ih (db.put 20 i c) (i+1) (db.put_sound v _ hd _ _ hc) h.2
    refine ⟨hd',?_⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hh
    · exact hc
    · exact hrest s hh

end FreimanLevFastRup

namespace FreimanLevCertified

open FreimanLevFastRup FreimanLevLinear

theorem model_initial_sound {n : ℕ} (rows : ℕ → Row n) (limit : ℕ) (x : Row n)
    (hx : ∀ j, 0 < x j) (b : ℕ → Bool) (base : List Clause)
    (data : List (Clause × Conflict))
    (hbase : ∀ c ∈ base, SatClause (assignment rows limit x b) c)
    (hdata : ∀ row ∈ data, certifyRow rows limit row) :
    (initial .empty 1 (clauses base data)).Sound (assignment rows limit x b) := by
  apply initial_sound _ .empty 1 _ trivial
  intro c hc
  rcases List.mem_append.mp hc with hh | hh
  · exact hbase c hh
  · obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hh
    exact certifiedClause rows limit x hx b row (hdata row hr)

end FreimanLevCertified

/-!
Bridge from a normalized finset to explicit index pairs (for the Freiman–Lev base certificate).
Self-contained; the restricted sumset is the site's definition, copied verbatim.
Indices are natural numbers; `a` is strictly increasing on `[0, k)`.
-/

namespace OMA.FLBridge

open Finset

/-- The site's restricted sumset (same as `OMA.S_arxiv_2402_01471.restrictedSumset`). -/
def restrictedSumset (A : Finset ℕ) : Finset ℕ :=
  ((A.product A).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 + p.2)

/-- Index pairs `i < j < k`. -/
def idxPairs (k : ℕ) : Finset (ℕ × ℕ) :=
  ((range k) ×ˢ (range k)).filter (fun p => p.1 < p.2)

/-- Sums over index pairs. -/
def pairSums (a : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (idxPairs k).image (fun p => a p.1 + a p.2)

section
variable {a : ℕ → ℕ} {k : ℕ} (ha : StrictMonoOn a (Set.Iio k))
include ha

lemma inj_lt {i j : ℕ} (hi : i < k) (hj : j < k) (h : a i = a j) : i = j :=
  ha.injOn (Set.mem_Iio.mpr hi) (Set.mem_Iio.mpr hj) h

/-- (2) All pairs `i < j` cover the restricted sumset of the image. -/
theorem pairs_cover : restrictedSumset ((range k).image a) = pairSums a k := by
  ext s
  simp only [restrictedSumset, pairSums, idxPairs, Finset.product_eq_sprod, mem_image, mem_filter,
    Finset.mem_product, mem_range, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩⟩, hne⟩, rfl⟩
    rcases lt_trichotomy i j with h | h | h
    · exact ⟨i, j, ⟨⟨hi, hj⟩, h⟩, rfl⟩
    · exact absurd (by rw [h]) hne
    · exact ⟨j, i, ⟨⟨hj, hi⟩, h⟩, add_comm _ _⟩
  · rintro ⟨i, j, ⟨⟨hi, hj⟩, hij⟩, rfl⟩
    refine ⟨a i, a j, ⟨⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩⟩, ?_⟩, rfl⟩
    intro h
    exact absurd (inj_lt ha hi hj h) (ne_of_lt hij)

/-- (3) Equal sums of two different pairs force strict nesting. -/
theorem nesting {i j x y : ℕ} (hij : i < j) (hxy : x < y) (hj : j < k) (hy : y < k)
    (hne : (i, j) ≠ (x, y)) (hsum : a i + a j = a x + a y) :
    (i < x ∧ y < j) ∨ (x < i ∧ j < y) := by
  have hi : i < k := lt_trans hij hj
  have hx : x < k := lt_trans hxy hy
  have mono : ∀ {p q : ℕ}, p < k → q < k → p < q → a p < a q := fun hp hq hpq =>
    ha (Set.mem_Iio.mpr hp) (Set.mem_Iio.mpr hq) hpq
  rcases lt_trichotomy i x with h | h | h
  · left; refine ⟨h, ?_⟩
    have : a y < a j := by have := mono hi hx h; omega
    by_contra hc
    push Not at hc
    rcases hc.lt_or_eq with hc | hc
    · have := mono hj hy hc; omega
    · subst hc; omega
  · subst h
    have : a j = a y := by omega
    exact absurd (by rw [inj_lt ha hj hy this]) hne
  · right; refine ⟨h, ?_⟩
    have : a j < a y := by have := mono hx hi h; omega
    by_contra hc
    push Not at hc
    rcases hc.lt_or_eq with hc | hc
    · have := mono hy hj hc; omega
    · subst hc; omega

end

/-- The endpoint pairs `(0,j)` for `j = 1..k-1`, then `(i,k-1)` for `i = 1..k-2`. -/
def endpointPairs (k : ℕ) : List (ℕ × ℕ) :=
  (List.range' 1 (k - 1)).map (fun j => (0, j)) ++
    (List.range' 1 (k - 2)).map (fun i => (i, k - 1))

/-- Their sums, in list order. -/
def endpointSums (a : ℕ → ℕ) (k : ℕ) : List ℕ :=
  (endpointPairs k).map (fun p => a p.1 + a p.2)

lemma endpointPairs_length (k : ℕ) (hk : 2 ≤ k) : (endpointPairs k).length = 2 * k - 3 := by
  simp [endpointPairs]; omega

lemma endpointSums_length (a : ℕ → ℕ) (k : ℕ) (hk : 2 ≤ k) :
    (endpointSums a k).length = 2 * k - 3 := by
  simp [endpointSums, endpointPairs_length k hk]

section
variable {a : ℕ → ℕ} {k : ℕ} (ha : StrictMonoOn a (Set.Iio k))
include ha

/-- (1) The endpoint sums are strictly increasing along the list. -/
theorem endpointSums_sorted : (endpointSums a k).Pairwise (· < ·) := by
  have mono : ∀ {p q : ℕ}, p < k → q < k → p < q → a p < a q := fun hp hq hpq =>
    ha (Set.mem_Iio.mpr hp) (Set.mem_Iio.mpr hq) hpq
  simp only [endpointSums, endpointPairs, List.map_append, List.map_map]
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range' (s := 1) (n := k - 1) 1 (by norm_num))
    intro j j' hj hj' hlt
    simp only [List.mem_range'] at hj hj'
    simp only [Function.comp]
    have := mono (by omega) (by omega) hlt
    omega
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range' (s := 1) (n := k - 2) 1 (by norm_num))
    intro i i' hi hi' hlt
    simp only [List.mem_range'] at hi hi'
    simp only [Function.comp]
    have := mono (by omega) (by omega) hlt
    omega
  · intro s hs t ht
    simp only [List.mem_map, List.mem_range', Function.comp] at hs ht
    obtain ⟨j, ⟨hj1, hj2⟩, rfl⟩ := hs
    obtain ⟨i, ⟨hi1, hi2⟩, rfl⟩ := ht
    -- a 0 + a j ≤ a 0 + a (k-1) < a i + a (k-1)
    have h1 : a j ≤ a (k - 1) := by
      rcases Nat.lt_or_ge j (k - 1) with h | h
      · exact le_of_lt (mono (by omega) (by omega) h)
      · have : j = k - 1 := by omega
        rw [this]
    have h2 : a 0 < a i := mono (by omega) (by omega) (by omega)
    omega

/-- (1') Hence the `2k-3` endpoint sums are distinct. -/
theorem endpointSums_nodup : (endpointSums a k).Nodup :=
  (endpointSums_sorted ha).imp ne_of_lt

/-- Every endpoint pair is an index pair `i < j < k`. -/
lemma endpointPairs_sub (hk : 2 ≤ k) : ∀ p ∈ endpointPairs k, p ∈ idxPairs k := by
  intro p hp
  simp only [endpointPairs, List.mem_append, List.mem_map, List.mem_range'] at hp
  simp only [idxPairs, mem_filter, Finset.mem_product, mem_range]
  rcases hp with ⟨j, ⟨h1, h2⟩, rfl⟩ | ⟨i, ⟨h1, h2⟩, rfl⟩ <;> simp <;> omega

/-- Consequence: the restricted sumset has at least `2k-3` elements. -/
theorem card_ge_two_mul_sub_three (hk : 2 ≤ k) :
    2 * k - 3 ≤ (restrictedSumset ((range k).image a)).card := by
  rw [pairs_cover ha]
  have hsub : (endpointSums a k).toFinset ⊆ pairSums a k := by
    intro s hs
    rw [List.mem_toFinset] at hs
    simp only [endpointSums, List.mem_map] at hs
    obtain ⟨p, hp, rfl⟩ := hs
    exact mem_image_of_mem _ (endpointPairs_sub ha hk p hp)
  calc 2 * k - 3 = (endpointSums a k).toFinset.card := by
        rw [List.toFinset_card_of_nodup (endpointSums_nodup ha), endpointSums_length a k hk]
    _ ≤ _ := card_le_card hsub

end

/-! ## Transport from the site's finset -/

/-- The sorted enumeration of a finset, as a function `ℕ → ℕ` (junk value 0 off range). -/
noncomputable def sortedFn (A : Finset ℕ) : ℕ → ℕ := fun i =>
  if h : i < A.card then A.orderEmbOfFin rfl ⟨i, h⟩ else 0

lemma sortedFn_strictMonoOn (A : Finset ℕ) : StrictMonoOn (sortedFn A) (Set.Iio A.card) := by
  intro i hi j hj hij
  simp only [Set.mem_Iio] at hi hj
  simp only [sortedFn, hi, hj, dif_pos]
  exact (A.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hij)

lemma image_sortedFn (A : Finset ℕ) : (range A.card).image (sortedFn A) = A := by
  ext x
  simp only [mem_image, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [sortedFn, hi, dif_pos]
    exact A.orderEmbOfFin_mem rfl _
  · intro hx
    have : x ∈ Set.range (A.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨⟨i, hi⟩, rfl⟩ := this
    exact ⟨i, hi, by simp [sortedFn, hi]⟩

/-- Normalization: `0 ∈ A` makes the first entry `0`. -/
lemma sortedFn_zero (A : Finset ℕ) (h0 : 0 ∈ A) (hk : 0 < A.card) : sortedFn A 0 = 0 := by
  simp only [sortedFn, hk, dif_pos]
  have := A.orderEmbOfFin_zero rfl hk
  rw [show (⟨0, hk⟩ : Fin A.card) = ⟨0, hk⟩ from rfl] at *
  rw [this]
  exact Nat.eq_zero_of_le_zero (Finset.min'_le A 0 h0)

/-- Normalization: `l ∈ A` with `A ⊆ [0,l]` makes the last entry `l`. -/
lemma sortedFn_last (A : Finset ℕ) (l : ℕ) (hl : l ∈ A) (hle : ∀ x ∈ A, x ≤ l)
    (hk : 0 < A.card) : sortedFn A (A.card - 1) = l := by
  have hlt : A.card - 1 < A.card := by omega
  simp only [sortedFn, hlt, dif_pos]
  have := A.orderEmbOfFin_last rfl hk
  rw [this]
  exact le_antisymm (hle _ (Finset.max'_mem _ _)) (Finset.le_max' A l hl)

/-- The bridge: the site's restricted sumset of `A` is the pair-sum set of its sorted
enumeration, and its size is at least `2|A| - 3`. -/
theorem site_bridge (A : Finset ℕ) :
    restrictedSumset A = pairSums (sortedFn A) A.card := by
  conv_lhs => rw [← image_sortedFn A]
  exact pairs_cover (sortedFn_strictMonoOn A)

theorem site_card_ge (A : Finset ℕ) (hk : 2 ≤ A.card) :
    2 * A.card - 3 ≤ (restrictedSumset A).card := by
  have := card_ge_two_mul_sub_three (sortedFn_strictMonoOn A) hk
  rwa [image_sortedFn] at this

/-- gcd transport: the gcd of the sorted entries is the gcd of `A`. -/
lemma sortedFn_gcd (A : Finset ℕ) : ((range A.card).image (sortedFn A)).gcd id = A.gcd id := by
  rw [image_sortedFn]

/-- Every sorted entry lies in `A`, hence in `[0, l]` when `A ⊆ [0, l]`. -/
lemma sortedFn_mem (A : Finset ℕ) {i : ℕ} (hi : i < A.card) : sortedFn A i ∈ A := by
  simp only [sortedFn, hi, dif_pos]
  exact A.orderEmbOfFin_mem rfl _

lemma sortedFn_le (A : Finset ℕ) (l : ℕ) (hle : ∀ x ∈ A, x ≤ l) {i : ℕ} (hi : i < A.card) :
    sortedFn A i ≤ l :=
  hle _ (sortedFn_mem A hi)

/-! ## Ordered slots, fresh flags, novelty budget, nested witnesses -/

/-- Interior pairs `(i,j)` with `1 ≤ i < j ≤ k-2`, in lexicographic order. -/
def interiorPairsOrdered (k : ℕ) : List (ℕ × ℕ) :=
  (List.range' 1 (k - 3)).flatMap (fun i => (List.range' (i + 1) (k - 2 - i)).map (fun j => (i, j)))

/-- All slots: the endpoint pairs, then the interior pairs. -/
def orderedSlots (k : ℕ) : List (ℕ × ℕ) := endpointPairs k ++ interiorPairsOrdered k

lemma mem_endpointPairs {k : ℕ} {p : ℕ × ℕ} :
    p ∈ endpointPairs k ↔ (p.1 = 0 ∧ 1 ≤ p.2 ∧ p.2 ≤ k - 1) ∨
      (1 ≤ p.1 ∧ p.1 ≤ k - 2 ∧ p.2 = k - 1 ∧ 2 ≤ k) := by
  obtain ⟨x, y⟩ := p
  simp only [endpointPairs, List.mem_append, List.mem_map, List.mem_range'_1, Prod.mk.injEq]
  constructor
  · rintro (⟨j, hj, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩) <;> omega
  · rintro (⟨rfl, h1, h2⟩ | ⟨h1, h2, rfl, h3⟩)
    · left; exact ⟨y, by omega, rfl, rfl⟩
    · right; exact ⟨x, by omega, rfl, rfl⟩

lemma mem_interiorPairsOrdered {k : ℕ} {p : ℕ × ℕ} :
    p ∈ interiorPairsOrdered k ↔ 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ k - 2 ∧ 3 ≤ k := by
  obtain ⟨x, y⟩ := p
  simp only [interiorPairsOrdered, List.mem_flatMap, List.mem_map, List.mem_range'_1,
    Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, j, hj, rfl, rfl⟩; omega
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨x, by omega, y, by omega, rfl, rfl⟩

/-- The slots cover exactly the index pairs `i < j < k` (for `k ≥ 2`). -/
theorem mem_orderedSlots {k : ℕ} (hk : 2 ≤ k) {p : ℕ × ℕ} :
    p ∈ orderedSlots k ↔ p ∈ idxPairs k := by
  obtain ⟨x, y⟩ := p
  simp only [orderedSlots, List.mem_append, mem_endpointPairs, mem_interiorPairsOrdered, idxPairs,
    mem_filter, Finset.mem_product, mem_range]
  omega

lemma endpointPairs_nodup (k : ℕ) : (endpointPairs k).Nodup := by
  rw [endpointPairs, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · exact (List.nodup_range' (step := 1)).map (fun a b h => by simpa using h)
  · exact (List.nodup_range' (step := 1)).map (fun a b h => by simpa using h)
  · intro p hp q hq
    simp only [List.mem_map, List.mem_range'_1] at hp hq
    obtain ⟨j, hj, rfl⟩ := hp
    obtain ⟨i, hi, rfl⟩ := hq
    intro h; simp only [Prod.mk.injEq] at h; omega

lemma interiorPairsOrdered_nodup (k : ℕ) : (interiorPairsOrdered k).Nodup := by
  rw [interiorPairsOrdered, List.nodup_flatMap]
  refine ⟨fun i _ => (List.nodup_range' (step := 1)).map (fun a b h => by simpa using h), ?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range' (s := 1) (n := k - 3) 1 (by norm_num))
  intro i i' _ _ hlt
  simp only [Function.onFun]
  rw [List.disjoint_left]
  intro p hp hp'
  simp only [List.mem_map] at hp hp'
  obtain ⟨_, _, rfl⟩ := hp
  obtain ⟨_, _, h⟩ := hp'
  simp only [Prod.mk.injEq] at h
  omega

/-- The slots are pairwise distinct (so they are an exact enumeration of `idxPairs k`). -/
theorem orderedSlots_nodup (k : ℕ) : (orderedSlots k).Nodup := by
  rw [orderedSlots, List.nodup_append]
  refine ⟨endpointPairs_nodup k, interiorPairsOrdered_nodup k, ?_⟩
  intro p hp q hq hpq
  subst hpq
  rw [mem_endpointPairs] at hp
  rw [mem_interiorPairsOrdered] at hq
  omega

/-- Fresh flags: one per element of `rest`, true iff it is not among the earlier values. -/
def fresh (prior : List ℕ) : List ℕ → List Bool
  | [] => []
  | x :: rest => (!prior.contains x) :: fresh (x :: prior) rest

theorem novel_card (prior rest : List ℕ) :
    (prior ++ rest).toFinset.card = prior.toFinset.card + (fresh prior rest).count true := by
  classical
  induction rest generalizing prior with
  | nil => simp [fresh]
  | cons x rest ih =>
    have he : (prior ++ (x :: rest)).toFinset = ((x :: prior) ++ rest).toFinset := by
      ext y
      simp only [List.mem_toFinset, List.mem_append, List.mem_cons]
      tauto
    rw [he, ih]
    by_cases h : x ∈ prior
    · have hi : insert x prior.toFinset = prior.toFinset :=
        Finset.insert_eq_of_mem (List.mem_toFinset.mpr h)
      simp [fresh, h, hi]
    · have hi : x ∉ prior.toFinset := by simpa using h
      simp [fresh, h, Finset.card_insert_of_notMem hi]
      omega

lemma fresh_length (prior rest : List ℕ) : (fresh prior rest).length = rest.length := by
  induction rest generalizing prior with
  | nil => rfl
  | cons x rest ih => simp [fresh, ih]

/-- A false flag at position `t` means the value already occurred earlier. -/
theorem fresh_false_mem (prior rest : List ℕ) (t : ℕ) (ht : t < rest.length)
    (hf : (fresh prior rest)[t]'(by rw [fresh_length]; exact ht) = false) :
    rest[t] ∈ prior ++ rest.take t := by
  induction rest generalizing prior t with
  | nil => simp at ht
  | cons x rest ih =>
    cases t with
    | zero =>
      simp only [fresh, List.getElem_cons_zero, Bool.not_eq_false', List.contains_iff_mem] at hf
      simpa using hf
    | succ t =>
      have ht' : t < rest.length := by simpa using ht
      have := ih (x :: prior) t ht' (by simpa [fresh] using hf)
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.mem_append,
        List.mem_cons] at this ⊢
      tauto

/-- Sums of the interior slots, and their fresh flags relative to all earlier slots. -/
def interiorSums (a : ℕ → ℕ) (k : ℕ) : List ℕ :=
  (interiorPairsOrdered k).map (fun p => a p.1 + a p.2)

def freshFlags (a : ℕ → ℕ) (k : ℕ) : List Bool := fresh (endpointSums a k) (interiorSums a k)

lemma freshFlags_length (a : ℕ → ℕ) (k : ℕ) :
    (freshFlags a k).length = (interiorPairsOrdered k).length := by
  simp [freshFlags, fresh_length, interiorSums]

section
variable {a : ℕ → ℕ} {k : ℕ} (ha : StrictMonoOn a (Set.Iio k))
include ha

/-- Novelty budget: if `|R| < 3k-7` then at most `k-5` interior slots are fresh. -/
theorem fresh_budget (hk : 5 ≤ k)
    (hsmall : (restrictedSumset ((range k).image a)).card < 3 * k - 7) :
    (freshFlags a k).count true ≤ k - 5 := by
  have hsub : (endpointSums a k ++ interiorSums a k).toFinset ⊆
      restrictedSumset ((range k).image a) := by
    rw [pairs_cover ha]
    intro s hs
    rw [List.mem_toFinset, List.mem_append] at hs
    have key : ∀ p ∈ orderedSlots k, a p.1 + a p.2 ∈ pairSums a k := fun p hp =>
      mem_image_of_mem _ ((mem_orderedSlots (by omega)).mp hp)
    rcases hs with hs | hs
    · simp only [endpointSums, List.mem_map] at hs
      obtain ⟨p, hp, rfl⟩ := hs
      exact key p (List.mem_append_left _ hp)
    · simp only [interiorSums, List.mem_map] at hs
      obtain ⟨p, hp, rfl⟩ := hs
      exact key p (List.mem_append_right _ hp)
  have hc := card_le_card hsub
  rw [novel_card, List.toFinset_card_of_nodup (endpointSums_nodup ha),
    endpointSums_length a k (by omega)] at hc
  unfold freshFlags
  omega

/-- A false flag exposes an earlier slot with the same sum, strictly nested with the current one. -/
theorem false_flag_witness (t : ℕ) (ht : t < (interiorPairsOrdered k).length)
    (hf : (freshFlags a k)[t]'(by rw [freshFlags_length]; exact ht) = false) :
    ∃ q ∈ endpointPairs k ++ (interiorPairsOrdered k).take t,
      a q.1 + a q.2 = a (interiorPairsOrdered k)[t].1 + a (interiorPairsOrdered k)[t].2 ∧
      (((interiorPairsOrdered k)[t].1 < q.1 ∧ q.2 < (interiorPairsOrdered k)[t].2) ∨
       (q.1 < (interiorPairsOrdered k)[t].1 ∧ (interiorPairsOrdered k)[t].2 < q.2)) := by
  set P := interiorPairsOrdered k with hP
  set p := P[t] with hp
  have htl : t < (interiorSums a k).length := by simpa [interiorSums] using ht
  have hmem := fresh_false_mem (endpointSums a k) (interiorSums a k) t htl hf
  have hval : (interiorSums a k)[t] = a p.1 + a p.2 := by simp [interiorSums, hp, hP]
  rw [hval] at hmem
  -- locate an earlier slot q with the same sum
  obtain ⟨q, hq, hqs⟩ : ∃ q ∈ endpointPairs k ++ P.take t, a q.1 + a q.2 = a p.1 + a p.2 := by
    rw [List.mem_append] at hmem
    rcases hmem with h | h
    · simp only [endpointSums, List.mem_map] at h
      obtain ⟨q, hq, hqs⟩ := h
      exact ⟨q, List.mem_append_left _ hq, hqs⟩
    · rw [interiorSums, ← List.map_take, List.mem_map] at h
      obtain ⟨q, hq, hqs⟩ := h
      exact ⟨q, List.mem_append_right _ hq, hqs⟩
  refine ⟨q, hq, hqs, ?_⟩
  have hpP : p ∈ P := List.getElem_mem ht
  have hpi := mem_interiorPairsOrdered.mp hpP
  -- q is a genuine index pair distinct from p
  have hqslot : q ∈ orderedSlots k := by
    rw [List.mem_append] at hq
    rcases hq with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_of_mem_take h)
  have hqi := (mem_orderedSlots (k := k) (by omega)).mp hqslot
  simp only [idxPairs, mem_filter, Finset.mem_product, mem_range] at hqi
  have hne : q ≠ p := by
    rintro rfl
    rw [List.mem_append] at hq
    rcases hq with h | h
    · have := mem_endpointPairs.mp h; omega
    · -- p = P[t] cannot occur in P.take t, by nodup
      obtain ⟨i, hi, hiq⟩ := List.getElem_of_mem h
      have hit : i < t := by
        have := hi
        simp only [List.length_take] at this
        omega
      have hi' : i < P.length := by omega
      rw [List.getElem_take] at hiq
      have := (interiorPairsOrdered_nodup k).getElem_inj_iff.mp hiq
      omega
  rcases nesting ha hqi.2 hpi.2.1 hqi.1.2 (by omega) (by
      intro h; apply hne; exact Prod.ext (by simpa using congrArg Prod.fst h)
        (by simpa using congrArg Prod.snd h)) hqs with h | h
  · right; exact h
  · left; exact h

end

/-- Base case `k ≤ 4`: the elementary bound already gives `3k-7`. -/
theorem base_le_four (A : Finset ℕ) (hk : A.card ≤ 4) :
    3 * A.card - 7 ≤ (restrictedSumset A).card := by
  rcases Nat.lt_or_ge A.card 2 with h | h
  · omega
  · have := site_card_ge A h; omega

/-! ## Pigeonhole on flags, and gap coordinates -/

/-- The number of `true` entries equals the number of in-range positions holding `true`. -/
lemma count_true_eq_card (l : List Bool) :
    l.count true = ((range l.length).filter (fun t => l.getD t false = true)).card := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [card_filter, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [← card_filter, ← ih]
    cases x <;> simp [List.count_cons]

/-- (1) Pigeonhole: with at most `b` true flags, any `b+1` in-range positions contain a false one. -/
theorem exists_false_of_count_le (flags : List Bool) (b : ℕ) (hb : flags.count true ≤ b)
    (S : Finset ℕ) (hS : ∀ t ∈ S, t < flags.length) (hcard : S.card = b + 1) :
    ∃ t ∈ S, ∃ h : t < flags.length, flags[t] = false := by
  by_contra hcon
  push Not at hcon
  have hsub : S ⊆ (range flags.length).filter (fun t => flags.getD t false = true) := by
    intro t ht
    have hlt := hS t ht
    rw [mem_filter, mem_range]
    refine ⟨hlt, ?_⟩
    rw [List.getD_eq_getElem _ _ hlt]
    have := hcon t ht hlt
    cases h : flags[t] <;> simp_all
  have := card_le_card hsub
  rw [← count_true_eq_card] at this
  omega

/-- (2) Gaps `G j = a (j+1) - a j`, taken in `ℤ`. -/
def gap (a : ℕ → ℕ) (j : ℕ) : ℤ := (a (j + 1) : ℤ) - a j

/-- With `a 0 = 0`, each entry is the sum of the gaps below it. -/
theorem entry_eq_sum_gaps (a : ℕ → ℕ) (h0 : a 0 = 0) (i : ℕ) :
    (a i : ℤ) = ∑ j ∈ range i, gap a j := by
  induction i with
  | zero => simp [h0]
  | succ i ih => rw [sum_range_succ, ← ih, gap]; ring

/-- Any linear form in the entries is the corresponding form in the gaps, with tail-sum
coefficients: `Σ_{i<k} c i * a i = Σ_{j<k} (Σ_{j<i<k} c i) * G j`. -/
theorem linear_form_gaps (a : ℕ → ℕ) (h0 : a 0 = 0) (c : ℕ → ℤ) (k : ℕ) :
    ∑ i ∈ range k, c i * (a i : ℤ) = ∑ j ∈ range k, (∑ i ∈ Ico (j + 1) k, c i) * gap a j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, sum_range_succ, Ico_self, sum_empty, zero_mul, add_zero,
      entry_eq_sum_gaps a h0 k, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [sum_Ico_succ_top (by omega)]
    ring

/-- Gaps are positive below the top index. -/
lemma gap_pos {a : ℕ → ℕ} {k : ℕ} (ha : StrictMonoOn a (Set.Iio k)) {j : ℕ} (hj : j + 1 < k) :
    0 < gap a j := by
  have := ha (Set.mem_Iio.mpr (by omega : j < k)) (Set.mem_Iio.mpr hj) (Nat.lt_succ_self j)
  unfold gap; omega

/-- A collision `a i + a j = a x + a y` (all indices below `k`) is a vanishing gap row:
the tail sums of the coefficient vector `e_i + e_j - e_x - e_y` pair to zero with the gaps. -/
theorem collision_gap_row (a : ℕ → ℕ) (h0 : a 0 = 0) {k i j x y : ℕ}
    (hi : i < k) (hj : j < k) (hx : x < k) (hy : y < k) (hsum : a i + a j = a x + a y) :
    ∑ m ∈ range k, (∑ n ∈ Ico (m + 1) k,
      ((if n = i then 1 else 0) + (if n = j then 1 else 0) -
        (if n = x then 1 else 0) - (if n = y then 1 else 0) : ℤ)) * gap a m = 0 := by
  rw [← linear_form_gaps a h0]
  simp only [sub_mul, add_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_add_distrib,
    sum_ite_eq', mem_range, hi, hj, hx, hy, if_true]
  have : ((a i + a j : ℕ) : ℤ) = ((a x + a y : ℕ) : ℤ) := by rw [hsum]
  push_cast at this
  linarith

end OMA.FLBridge

namespace FreimanLevBaseClause

open FreimanLevFastRup FreimanLevLinear FreimanLevCertified
open OMA.FLBridge
open scoped BigOperators
open Finset (range Ico)

abbrev Raw := List (ℕ × ℤ)

def coeff : Raw → ℕ → ℤ
  | [], _ => 0
  | (i,c)::rest, j => (if i = j then c else 0) + coeff rest j

def evalRaw (a : ℕ → ℕ) : Raw → ℤ
  | [] => 0
  | (i,c)::rest => c * a i + evalRaw a rest

def gapRow (k : ℕ) (raw : Raw) : Row (k-1) :=
  fun j => ∑ i ∈ Ico (j.val+1) k, coeff raw i

theorem evalRaw_eq (a : ℕ → ℕ) (k : ℕ) (raw : Raw)
    (h : ∀ t ∈ raw, t.1 < k) :
    (∑ i ∈ range k, coeff raw i * (a i : ℤ)) = evalRaw a raw := by
  induction raw with
  | nil => simp [coeff,evalRaw]
  | cons t rest ih =>
    obtain ⟨p,c⟩ := t
    have hpk : p < k := h (p,c) (by simp)
    simp only [coeff, evalRaw, add_mul, Finset.sum_add_distrib]
    rw [ih (fun t ht => h t (by simp [ht]))]
    congr 1
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hpk)]

theorem dot_gapRow (k : ℕ) (hk : 0 < k) (raw : Raw) (a : ℕ → ℕ) (h0 : a 0 = 0)
    (h : ∀ t ∈ raw, t.1 < k) :
    dot (gapRow k raw) (fun i => gap a i) = evalRaw a raw := by
  rw [← evalRaw_eq a k raw h, linear_form_gaps a h0 (coeff raw) k]
  unfold dot gapRow
  rw [Fin.sum_univ_eq_sum_range (fun j => (∑ i ∈ Ico (j+1) k, coeff raw i) * gap a j)]
  have he := Finset.sum_range_succ (fun j => (∑ i ∈ Ico (j+1) k, coeff raw i) * gap a j) (k-1)
  rw [show k-1+1 = k by omega] at he
  simpa [show k-1+1 = k by omega] using he.symm

structure AtomMatch where
  index : ℕ
  scale : ℤ
deriving DecidableEq

def MatchOK {k : ℕ} (rows : ℕ → Row (k-1)) (limit : ℕ) (raw : Raw) (m : AtomMatch) : Prop :=
  m.index ≤ limit ∧ m.scale ≠ 0 ∧ ∀ j, gapRow k raw j = m.scale * rows m.index j

instance {k : ℕ} (rows : ℕ → Row (k-1)) (limit : ℕ) (raw : Raw) (m : AtomMatch) :
    Decidable (MatchOK rows limit raw m) := by unfold MatchOK; infer_instance

theorem atom_iff {k : ℕ} (hk : 0 < k) (rows : ℕ → Row (k-1)) (limit : ℕ)
    (a : ℕ → ℕ) (h0 : a 0 = 0) (flags : ℕ → Bool) (raw : Raw)
    (hraw : ∀ t ∈ raw, t.1 < k) (m : AtomMatch) (hm : MatchOK rows limit raw m) :
    assignment rows limit (fun j => gap a j) flags m.index = true ↔ evalRaw a raw = 0 := by
  obtain ⟨hi,hn,he⟩ := hm
  rw [← dot_gapRow k hk raw a h0 hraw, show gapRow k raw = _ by exact funext he]
  simp only [assignment, if_pos hi, decide_eq_true_eq, dot, mul_assoc, ← Finset.mul_sum]
  exact ⟨fun h => by rw [h,mul_zero], fun h => (mul_eq_zero.mp h).resolve_left hn⟩

def rawCollision (p q : ℕ × ℕ) : Raw := [(p.1,1),(p.2,1),(q.1,-1),(q.2,-1)]

def flagAssign (a : ℕ → ℕ) (k limit : ℕ) (i : ℕ) : Bool :=
  (freshFlags a k)[i-(limit+1)]?.getD false

theorem assignedFlag {k : ℕ} (a : ℕ → ℕ) (rows : ℕ → Row (k-1)) (limit t : ℕ)
    (ht : t < (freshFlags a k).length) :
    assignment rows limit (fun j => gap a j) (flagAssign a k limit) (limit+1+t) =
      (freshFlags a k)[t] := by
  simp [assignment, flagAssign, show ¬ limit+1+t ≤ limit by omega, List.getElem?_eq_getElem ht]

def nested (p q : ℕ × ℕ) : Prop :=
  (p.1 < q.1 ∧ q.2 < p.2) ∨ (q.1 < p.1 ∧ p.2 < q.2)

instance (p q : ℕ × ℕ) : Decidable (nested p q) := by unfold nested; infer_instance

def Slot (k t : ℕ) : ℕ × ℕ := (interiorPairsOrdered k)[t]?.getD (0,0)

def FreshOK {k : ℕ} (rows : ℕ → Row (k-1)) (limit t : ℕ) (matchesList : List AtomMatch) : Prop :=
  t < (interiorPairsOrdered k).length ∧
    ∀ q ∈ endpointPairs k ++ (interiorPairsOrdered k).take t, nested (Slot k t) q →
      ∃ m ∈ matchesList, MatchOK rows limit (rawCollision (Slot k t) q) m

instance {k : ℕ} (rows : ℕ → Row (k-1)) (limit t : ℕ) (matchesList : List AtomMatch) :
    Decidable (FreshOK rows limit t matchesList) := by unfold FreshOK; infer_instance

def freshClause (limit t : ℕ) (matchesList : List AtomMatch) : Clause :=
  (limit+1+t,true) :: matchesList.map fun m => (m.index,true)

theorem freshClause_sat {k : ℕ} (hk : 5 ≤ k) (a : ℕ → ℕ) (ha : StrictMonoOn a (Set.Iio k))
    (h0 : a 0 = 0) (rows : ℕ → Row (k-1)) (limit t : ℕ) (ms : List AtomMatch)
    (h : FreshOK rows limit t ms) :
    SatClause (assignment rows limit (fun j => gap a j) (flagAssign a k limit))
      (freshClause limit t ms) := by
  have ht : t < (freshFlags a k).length := by simpa only [freshFlags_length] using h.1
  cases hf : (freshFlags a k)[t] with
  | true =>
    exact ⟨(limit+1+t,true),by simp [freshClause], (assignedFlag a rows limit t ht).trans hf⟩
  | false =>
    obtain ⟨q,hq,hEq,hn⟩ := false_flag_witness ha t h.1 hf
    have hp : Slot k t = (interiorPairsOrdered k)[t]'h.1 := by
      exact congrArg (fun o : Option (ℕ × ℕ) => o.getD (0,0)) (List.getElem?_eq_getElem h.1)
    obtain ⟨m,hm,hm'⟩ := h.2 q hq (by simpa only [nested,hp] using hn)
    have hpb : (Slot k t).2 < k := by
      rw [hp]
      have hh := mem_interiorPairsOrdered.mp (List.getElem_mem h.1)
      omega
    have hpa : (Slot k t).1 < k := by
      rw [hp]
      have hh := mem_interiorPairsOrdered.mp (List.getElem_mem h.1)
      omega
    have hq' : q ∈ orderedSlots k := by
      unfold orderedSlots; rw [List.mem_append] at hq ⊢
      rcases hq with hqa | hqa
      · exact Or.inl hqa
      · exact Or.inr (List.mem_of_mem_take hqa)
    have hqBounds := (mem_orderedSlots (by omega)).mp hq'
    simp only [idxPairs,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hqBounds
    have hr : ∀ z ∈ rawCollision (Slot k t) q, z.1 < k := by
      intro z hz
      simp [rawCollision] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hpa
      · exact hpb
      · exact hqBounds.1.1
      · exact hqBounds.1.2
    refine ⟨(m.index,true), List.mem_cons_of_mem _ (List.mem_map.mpr ⟨m,hm,rfl⟩), ?_⟩
    apply (atom_iff (by omega) rows limit a h0 _ _ hr m hm').mpr
    simp [evalRaw,rawCollision,hp]
    omega

def capacityClause (limit : ℕ) (ts : List ℕ) : Clause :=
  ts.map fun t => (limit+1+t,false)

theorem capacityClause_sat {k : ℕ} (hk : 5 ≤ k) (a : ℕ → ℕ)
    (hb : (freshFlags a k).count true ≤ k-5) (rows : ℕ → Row (k-1)) (limit : ℕ)
    (ts : List ℕ) (hn : ts.Nodup) (ht : ∀ t ∈ ts, t < (freshFlags a k).length)
    (hc : ts.length = k-4) :
    SatClause (assignment rows limit (fun j => gap a j) (flagAssign a k limit))
      (capacityClause limit ts) := by
  have hcard : ts.toFinset.card = (k-5)+1 := by
    rw [List.toFinset_card_of_nodup hn,hc]
    omega
  obtain ⟨t,hm,hlt,hff⟩ := exists_false_of_count_le (freshFlags a k) (k-5) hb ts.toFinset
    (by simpa using ht) hcard
  exact ⟨(limit+1+t,false), List.mem_map.mpr ⟨t,List.mem_toFinset.mp hm,rfl⟩,
    (assignedFlag a rows limit t hlt).trans hff⟩


def PatternOK {k : ℕ} (rows : ℕ → Row (k-1)) (limit : ℕ) (pattern : List Raw)
    (ms : List AtomMatch) : Prop :=
  ∀ raw ∈ pattern, (∀ z ∈ raw, z.1 < k) ∧ ∃ m ∈ ms, MatchOK rows limit raw m

instance {k : ℕ} (rows : ℕ → Row (k-1)) (limit : ℕ) (pattern : List Raw)
    (ms : List AtomMatch) : Decidable (PatternOK rows limit pattern ms) := by
  unfold PatternOK
  infer_instance

def excludeClause (ms : List AtomMatch) : Clause := ms.map fun m => (m.index,false)

theorem excludeClause_sat {k : ℕ} (hk : 0 < k) (a : ℕ → ℕ) (h0 : a 0 = 0)
    (rows : ℕ → Row (k-1)) (limit : ℕ) (flags : ℕ → Bool)
    (pattern : List Raw) (ms : List AtomMatch) (hs : PatternOK rows limit pattern ms)
    (hNot : ¬ ∀ raw ∈ pattern, evalRaw a raw = 0) :
    SatClause (assignment rows limit (fun j => gap a j) flags) (excludeClause ms) := by
  classical
  by_contra h
  apply hNot
  intro raw hr
  obtain ⟨hi,m,hm,hm'⟩ := hs raw hr
  have hmB : assignment rows limit (fun j => gap a j) flags m.index = true := by
    cases he : assignment rows limit (fun j => gap a j) flags m.index
    · exact False.elim (h ⟨(m.index,false),List.mem_map.mpr ⟨m,hm,rfl⟩,he⟩)
    · rfl
  exact (atom_iff hk rows limit a h0 flags raw hi m hm').mp hmB

def rayCoord (v : List ℕ) (i : ℕ) : ℕ := v[i]?.getD 0

def rayPattern (k : ℕ) (v : List ℕ) : List Raw :=
  (List.range' 2 (k-2)).map fun i => [(i,rayCoord v 1),(1,-(rayCoord v i : ℤ))]

theorem scaled_gcd {ι : Type*} (s : Finset ι) (x y : ι → ℕ) (c d : ℕ)
    (hx : s.gcd x = 1) (hy : s.gcd y = 1) (h : ∀ i ∈ s, c*x i = d*y i) : c = d := by
  calc
    c = (s.gcd fun i => c*x i) := by rw [Finset.gcd_mul_left,hx,mul_one]; simp
    _ = (s.gcd fun i => d*y i) := Finset.gcd_congr rfl h
    _ = d := by rw [Finset.gcd_mul_left,hy,mul_one]; simp

def SmallRay (k : ℕ) (v : List ℕ) : Prop :=
  rayCoord v 0 = 0 ∧ 0 < rayCoord v 1 ∧ (range k).gcd (rayCoord v) = 1 ∧
    rayCoord v (k-1) ≤ 2*k-3

instance (k : ℕ) (v : List ℕ) : Decidable (SmallRay k v) := by unfold SmallRay; infer_instance

theorem no_smallRay {k : ℕ} (hk : 5 ≤ k) (a : ℕ → ℕ) (h0 : a 0 = 0)
    (ha : (range k).gcd a = 1) (hlarge : 2*k-2 ≤ a (k-1))
    (v : List ℕ) (hv : SmallRay k v) :
    ¬ ∀ raw ∈ rayPattern k v, evalRaw a raw = 0 := by
  intro H
  have hb : ∀ i ∈ range k, rayCoord v 1 * a i = a 1 * rayCoord v i := by
    intro i hi
    rw [Finset.mem_range] at hi
    rcases show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega with rfl | rfl | ht
    · simp [h0,hv.1]
    · exact Nat.mul_comm ..
    · have hr : i ∈ List.range' 2 (k-2) := by
        rw [List.mem_range'_1]
        omega
      have HH := H _ (List.mem_map.mpr ⟨i,hr,rfl⟩)
      simp only [evalRaw,neg_mul,add_zero] at HH
      have hh : (rayCoord v 1 : ℤ) * a i = (a 1 : ℤ) * rayCoord v i := by
        linear_combination HH
      exact_mod_cast hh
  have hscalar := scaled_gcd (range k) a (rayCoord v) (rayCoord v 1) (a 1) ha hv.2.2.1 hb
  have hmax := hb (k-1) (Finset.mem_range.mpr (by omega))
  rw [← hscalar] at hmax
  have he := Nat.mul_left_cancel hv.2.1 hmax
  have hl := hv.2.2.2
  omega

def sevenPattern : List Raw :=
  [[(3,1),(1,-1),(2,-1)],[(4,1),(1,-2),(2,-1)],
   [(5,1),(1,-1),(2,-2)],[(6,1),(1,-2),(2,-2)]]

def SevenShape (a : ℕ → ℕ) : Prop :=
  a 3 = a 1 + a 2 ∧ a 4 = 2*a 1 + a 2 ∧ a 5 = a 1 + 2*a 2 ∧ a 6 = 2*a 1 + 2*a 2

theorem no_seven_pattern (a : ℕ → ℕ) (h : ¬ SevenShape a) :
    ¬ ∀ raw ∈ sevenPattern, evalRaw a raw = 0 := by
  intro H
  have h1 := H [(3,1),(1,-1),(2,-1)] (by decide)
  have h2 := H [(4,1),(1,-2),(2,-1)] (by decide)
  have h3 := H [(5,1),(1,-1),(2,-2)] (by decide)
  have h4 := H [(6,1),(1,-2),(2,-2)] (by decide)
  norm_num [evalRaw] at h1 h2 h3 h4
  apply h
  unfold SevenShape
  omega


inductive Source where
  | fresh (t : ℕ) (ms : List AtomMatch)
  | capacity (ts : List ℕ)
  | ray (v : List ℕ) (ms : List AtomMatch)
  | seven (ms : List AtomMatch)
deriving DecidableEq

def Source.clause (limit : ℕ) : Source → Clause
  | .fresh t ms => freshClause limit t ms
  | .capacity ts => capacityClause limit ts
  | .ray _ ms => excludeClause ms
  | .seven ms => excludeClause ms

def Source.good {k : ℕ} (rows : ℕ → Row (k-1)) (limit : ℕ) : Source → Prop
  | .fresh t ms => FreshOK rows limit t ms
  | .capacity ts =>
      ts.Nodup ∧ (∀ t ∈ ts, t < (interiorPairsOrdered k).length) ∧ ts.length = k-4
  | .ray v ms => SmallRay k v ∧ PatternOK rows limit (rayPattern k v) ms
  | .seven ms => k = 7 ∧ PatternOK rows limit sevenPattern ms

instance {k : ℕ} (rows : ℕ → Row (k-1)) (limit : ℕ) (s : Source) :
    Decidable (s.good rows limit) := by cases s <;> unfold Source.good <;> infer_instance

theorem Source.sat {k : ℕ} (hk : 5 ≤ k) (a : ℕ → ℕ) (ha : StrictMonoOn a (Set.Iio k))
    (h0 : a 0 = 0) (hg : (range k).gcd a = 1) (hlarge : 2*k-2 ≤ a (k-1))
    (hsmall : (restrictedSumset ((range k).image a)).card < 3*k-7)
    (hseven : k = 7 → ¬ SevenShape a) (rows : ℕ → Row (k-1)) (limit : ℕ)
    (s : Source) (hs : s.good rows limit) :
    SatClause (assignment rows limit (fun j => gap a j) (flagAssign a k limit)) (s.clause limit) := by
  cases s with
  | fresh t ms => exact freshClause_sat hk a ha h0 rows limit t ms hs
  | capacity ts =>
    obtain ⟨hn,ht,hc⟩ := hs
    exact capacityClause_sat hk a (fresh_budget ha hk hsmall) rows limit ts hn
      (by simpa only [freshFlags_length] using ht) hc
  | ray v ms =>
    exact excludeClause_sat (by omega) a h0 rows limit _ _ _ hs.2
      (no_smallRay hk a h0 hg hlarge v hs.1)
  | seven ms =>
    exact excludeClause_sat (by omega) a h0 rows limit _ _ _ hs.2
      (no_seven_pattern a (hseven hs.1))

end FreimanLevBaseClause
namespace FLTrial.K8L000
open FreimanLevCertified
open FreimanLevFastRup FreimanLevLinear
noncomputable def rowTableC0 : List (List Int) := [
  [1,0,-1,0,0,0,0],
  [1,0,-1,-1,0,0,0],
  [1,0,-1,-1,-1,0,0],
  [1,0,-1,-1,-1,-1,0],
  [1,0,-1,-1,-1,-1,-1],
  [1,0,0,-1,0,0,0],
  [1,0,0,-1,-1,0,0],
  [1,0,0,-1,-1,-1,0],
  [1,0,0,-1,-1,-1,-1],
  [1,0,0,0,-1,0,0],
  [1,0,0,0,-1,-1,0],
  [1,0,0,0,-1,-1,-1],
  [1,0,0,0,0,-1,0],
  [1,0,0,0,0,-1,-1],
  [1,0,0,0,0,0,-1],
  [1,1,0,-1,0,0,0],
  [1,1,0,-1,-1,0,0],
  [1,1,0,-1,-1,-1,0],
  [1,1,0,-1,-1,-1,-1],
  [0,-1,0,1,1,1,1]
]
noncomputable def rowTableC1 : List (List Int) := [
  [0,-1,0,1,0,0,0],
  [0,-1,0,1,1,0,0],
  [0,-1,0,1,1,1,0],
  [1,1,0,0,-1,0,0],
  [1,1,0,0,-1,-1,0],
  [1,1,0,0,-1,-1,-1],
  [0,-1,0,0,1,1,1],
  [0,-1,0,0,1,0,0],
  [0,-1,0,0,1,1,0],
  [1,1,0,0,0,-1,0],
  [1,1,0,0,0,-1,-1],
  [0,-1,0,0,0,1,1],
  [0,-1,0,0,0,1,0],
  [1,1,0,0,0,0,-1],
  [0,-1,0,0,0,0,1],
  [1,1,1,0,-1,0,0],
  [1,1,1,0,-1,-1,0],
  [1,1,1,0,-1,-1,-1],
  [0,-1,-1,0,1,1,1],
  [0,0,-1,0,1,1,1]
]
noncomputable def rowTableC2 : List (List Int) := [
  [0,-1,-1,0,1,0,0],
  [0,-1,-1,0,1,1,0],
  [0,0,-1,0,1,0,0],
  [0,0,-1,0,1,1,0],
  [1,1,1,0,0,-1,0],
  [1,1,1,0,0,-1,-1],
  [0,-1,-1,0,0,1,1],
  [0,0,-1,0,0,1,1],
  [0,-1,-1,0,0,1,0],
  [0,0,-1,0,0,1,0],
  [1,1,1,0,0,0,-1],
  [0,-1,-1,0,0,0,1],
  [0,0,-1,0,0,0,1],
  [1,1,1,1,0,-1,0],
  [1,1,1,1,0,-1,-1],
  [0,-1,-1,-1,0,1,1],
  [0,0,-1,-1,0,1,1],
  [0,0,0,-1,0,1,1],
  [0,-1,-1,-1,0,1,0],
  [0,0,-1,-1,0,1,0]
]
noncomputable def rowTableC3 : List (List Int) := [
  [0,0,0,-1,0,1,0],
  [1,1,1,1,0,0,-1],
  [0,-1,-1,-1,0,0,1],
  [0,0,-1,-1,0,0,1],
  [0,0,0,-1,0,0,1],
  [1,1,1,1,1,0,-1],
  [0,-1,-1,-1,-1,0,1],
  [0,0,-1,-1,-1,0,1],
  [0,0,0,-1,-1,0,1],
  [0,0,0,0,-1,0,1],
  [1,-1,0,0,0,0,0],
  [2,-1,-1,0,0,0,0],
  [3,-1,-1,-1,0,0,0],
  [4,-1,-1,-1,-1,0,0],
  [5,-1,-1,-1,-1,-1,0],
  [6,-1,-1,-1,-1,-1,-1],
  [7,-1,-1,-1,-1,-1,-1],
  [6,-1,-1,-1,-1,-1,0],
  [5,-1,-1,-1,-1,0,0],
  [4,-1,-1,-1,0,0,0]
]
noncomputable def rowTableC4 : List (List Int) := [
  [3,-1,-1,0,0,0,0],
  [2,-1,0,0,0,0,0],
  [1,-2,0,0,0,0,0],
  [1,-1,-1,0,0,0,0],
  [3,-2,-2,-2,0,0,0],
  [2,-1,-1,-1,-1,0,0],
  [5,-2,-2,-2,-2,-2,0],
  [3,-1,-1,-1,-1,-1,-1],
  [8,-1,-1,-1,-1,-1,-1],
  [7,-1,-1,-1,-1,-1,0],
  [6,-1,-1,-1,-1,0,0],
  [4,-1,-1,0,0,0,0],
  [5,-1,-1,-1,0,0,0],
  [3,-1,0,0,0,0,0],
  [7,-2,-2,-2,-2,-2,-2],
  [3,-1,-1,-1,-1,-1,0],
  [5,-2,-2,-2,-2,0,0],
  [2,-1,-1,-1,0,0,0],
  [3,-2,-2,0,0,0,0],
  [1,-3,0,0,0,0,0]
]
noncomputable def rowTableC5 : List (List Int) := [
  [2,-3,-3,0,0,0,0],
  [1,-1,-1,-1,0,0,0],
  [4,-3,-3,-3,-3,0,0],
  [5,-3,-3,-3,-3,-3,0],
  [2,-1,-1,-1,-1,-1,-1],
  [9,-1,-1,-1,-1,-1,-1],
  [8,-1,-1,-1,-1,-1,0],
  [4,-1,0,0,0,0,0],
  [5,-1,-1,0,0,0,0],
  [6,-1,-1,-1,0,0,0],
  [7,-1,-1,-1,-1,0,0],
  [4,-1,-1,-1,-1,-1,-1],
  [7,-2,-2,-2,-2,-2,0],
  [5,-2,-2,-2,0,0,0],
  [3,-1,-1,-1,-1,0,0],
  [3,-2,0,0,0,0,0],
  [7,-3,-3,-3,-3,-3,-3],
  [2,-1,-1,-1,-1,-1,0],
  [4,-3,-3,-3,0,0,0],
  [5,-3,-3,-3,-3,0,0]
]
noncomputable def rowTableC6 : List (List Int) := [
  [2,-3,0,0,0,0,0],
  [1,-4,0,0,0,0,0],
  [1,-2,-2,0,0,0,0],
  [3,-4,-4,-4,0,0,0],
  [1,-1,-1,-1,-1,0,0],
  [5,-4,-4,-4,-4,-4,0],
  [3,-2,-2,-2,-2,-2,-2]
]
noncomputable def rowTable : List (List Int) := [rowTableC0,rowTableC1,rowTableC2,rowTableC3,rowTableC4,rowTableC5,rowTableC6].flatten
noncomputable def rows (i : ℕ) : Row 7 := fun j => (rowTable[i-1]?.getD [])[j.val]?.getD 0
noncomputable def baseTableC0 : List Clause := [
  scl [-71,-81,-80,-79,-78,-77],
  scl [-83,-84,-85,-86,-87,-88],
  scl [-71,-81,-80,-79,-78,-89],
  scl [-71,-81,-80,-79,-90,-89],
  scl [-71,-92,-93,-91,-90,-89],
  scl [-82,-92,-93,-91,-90,-89],
  scl [-83,-84,-85,-97,-96,-95],
  scl [-83,-84,-98,-97,-96,-95],
  scl [-100,-101,-102,-103,-104,-105],
  scl [-83,-84,-85,-97,-96,-112],
  scl [-100,-101,-102,-103,-104,-117],
  scl [-100,-101,-102,-103,-118,-117],
  scl [-122,-123,-124,-125,-126,-127],
  scl [128,1,2,3,4,5],
  scl [129,6,7,8,9],
  scl [130,10,11,12],
  scl [131,13,14],
  scl [132,15],
  scl [133,16,17,18,19,20,21,22,23],
  scl [134,24,25,26,27,28,29]
]
noncomputable def baseTableC1 : List Clause := [
  scl [135,30,31,32,33],
  scl [136,34,35],
  scl [137,36,37,38,39,40,41,42,43,44],
  scl [138,45,46,47,48,49,50],
  scl [139,51,52,53],
  scl [140,54,55,56,57,58,59,60,61],
  scl [141,62,63,64,65],
  scl [142,66,67,68,69,70],
  scl [-128,-129,-130,-132],
  scl [-128,-129,-130,-139],
  scl [-128,-129,-131,-132],
  scl [-128,-129,-131,-136],
  scl [-128,-129,-131,-139],
  scl [-128,-129,-132,-133],
  scl [-128,-129,-132,-134],
  scl [-128,-129,-132,-135],
  scl [-128,-129,-132,-136],
  scl [-128,-129,-132,-137],
  scl [-128,-129,-132,-138],
  scl [-128,-129,-132,-139]
]
noncomputable def baseTableC2 : List Clause := [
  scl [-128,-129,-132,-140],
  scl [-128,-129,-132,-141],
  scl [-128,-129,-132,-142],
  scl [-128,-129,-133,-139],
  scl [-128,-129,-135,-136],
  scl [-128,-129,-136,-139],
  scl [-128,-129,-138,-139],
  scl [-128,-129,-139,-141],
  scl [-128,-129,-139,-142],
  scl [-128,-130,-131,-132],
  scl [-128,-130,-131,-136],
  scl [-128,-130,-131,-139],
  scl [-128,-130,-132,-133],
  scl [-128,-130,-132,-134],
  scl [-128,-130,-132,-135],
  scl [-128,-130,-132,-136],
  scl [-128,-130,-132,-139],
  scl [-128,-130,-132,-141],
  scl [-128,-130,-134,-139],
  scl [-128,-130,-135,-136]
]
noncomputable def baseTableC3 : List Clause := [
  scl [-128,-130,-136,-139],
  scl [-128,-130,-139,-142],
  scl [-128,-131,-132,-133],
  scl [-128,-131,-132,-134],
  scl [-128,-131,-132,-135],
  scl [-128,-131,-132,-136],
  scl [-128,-131,-132,-137],
  scl [-128,-131,-132,-138],
  scl [-128,-131,-132,-139],
  scl [-128,-131,-132,-140],
  scl [-128,-131,-132,-141],
  scl [-128,-131,-132,-142],
  scl [-128,-131,-133,-136],
  scl [-128,-131,-134,-136],
  scl [-128,-131,-135,-136],
  scl [-128,-131,-135,-139],
  scl [-128,-131,-135,-141],
  scl [-128,-131,-136,-137],
  scl [-128,-131,-136,-138],
  scl [-128,-131,-136,-139]
]
noncomputable def baseTableC4 : List Clause := [
  scl [-128,-131,-136,-142],
  scl [-128,-131,-137,-139],
  scl [-128,-131,-138,-139],
  scl [-128,-131,-139,-140],
  scl [-128,-131,-139,-142],
  scl [-128,-132,-133,-136],
  scl [-128,-132,-133,-141],
  scl [-128,-132,-134,-135],
  scl [-128,-132,-134,-136],
  scl [-128,-132,-134,-139],
  scl [-128,-132,-134,-141],
  scl [-128,-132,-135,-136],
  scl [-128,-132,-135,-139],
  scl [-128,-132,-135,-141],
  scl [-128,-132,-135,-142],
  scl [-128,-132,-136,-137],
  scl [-128,-132,-136,-138],
  scl [-128,-132,-136,-139],
  scl [-128,-132,-136,-141],
  scl [-128,-132,-136,-142]
]
noncomputable def baseTableC5 : List Clause := [
  scl [-128,-132,-137,-139],
  scl [-128,-132,-138,-139],
  scl [-128,-132,-138,-141],
  scl [-128,-132,-139,-141],
  scl [-128,-132,-139,-142],
  scl [-128,-132,-141,-142],
  scl [-128,-134,-135,-136],
  scl [-128,-134,-136,-139],
  scl [-128,-135,-136,-137],
  scl [-128,-135,-136,-139],
  scl [-128,-135,-136,-142],
  scl [-128,-136,-138,-139],
  scl [-128,-136,-139,-142],
  scl [-128,-137,-138,-139],
  scl [-128,-138,-139,-142],
  scl [-128,-139,-141,-142],
  scl [-129,-130,-131,-132],
  scl [-129,-130,-131,-136],
  scl [-129,-130,-131,-139],
  scl [-129,-130,-132,-133]
]
noncomputable def baseTableC6 : List Clause := [
  scl [-129,-130,-132,-134],
  scl [-129,-130,-132,-135],
  scl [-129,-130,-132,-136],
  scl [-129,-130,-132,-137],
  scl [-129,-130,-132,-138],
  scl [-129,-130,-132,-139],
  scl [-129,-130,-132,-142],
  scl [-129,-130,-133,-139],
  scl [-129,-130,-134,-139],
  scl [-129,-130,-135,-136],
  scl [-129,-130,-136,-139],
  scl [-129,-130,-138,-139],
  scl [-129,-130,-139,-142],
  scl [-129,-131,-132,-133],
  scl [-129,-131,-132,-134],
  scl [-129,-131,-132,-135],
  scl [-129,-131,-132,-136],
  scl [-129,-131,-132,-137],
  scl [-129,-131,-132,-138],
  scl [-129,-131,-132,-139]
]
noncomputable def baseTableC7 : List Clause := [
  scl [-129,-131,-132,-141],
  scl [-129,-131,-132,-142],
  scl [-129,-131,-133,-136],
  scl [-129,-131,-133,-139],
  scl [-129,-131,-134,-136],
  scl [-129,-131,-135,-136],
  scl [-129,-131,-135,-139],
  scl [-129,-131,-136,-137],
  scl [-129,-131,-136,-138],
  scl [-129,-131,-136,-139],
  scl [-129,-131,-136,-142],
  scl [-129,-131,-139,-142],
  scl [-129,-132,-133,-134],
  scl [-129,-132,-133,-135],
  scl [-129,-132,-133,-136],
  scl [-129,-132,-133,-139],
  scl [-129,-132,-133,-142],
  scl [-129,-132,-134,-135],
  scl [-129,-132,-134,-136],
  scl [-129,-132,-134,-138]
]
noncomputable def baseTableC8 : List Clause := [
  scl [-129,-132,-134,-139],
  scl [-129,-132,-134,-141],
  scl [-129,-132,-134,-142],
  scl [-129,-132,-135,-136],
  scl [-129,-132,-135,-137],
  scl [-129,-132,-135,-139],
  scl [-129,-132,-135,-141],
  scl [-129,-132,-135,-142],
  scl [-129,-132,-136,-138],
  scl [-129,-132,-136,-139],
  scl [-129,-132,-136,-141],
  scl [-129,-132,-136,-142],
  scl [-129,-132,-139,-142],
  scl [-129,-132,-141,-142],
  scl [-129,-133,-135,-136],
  scl [-129,-133,-136,-139],
  scl [-129,-133,-138,-139],
  scl [-129,-134,-135,-136],
  scl [-129,-134,-136,-139],
  scl [-129,-135,-136,-139]
]
noncomputable def baseTableC9 : List Clause := [
  scl [-129,-135,-136,-142],
  scl [-129,-136,-139,-142],
  scl [-129,-138,-139,-142],
  scl [-129,-139,-141,-142],
  scl [-130,-131,-132,-133],
  scl [-130,-131,-132,-134],
  scl [-130,-131,-132,-135],
  scl [-130,-131,-132,-136],
  scl [-130,-131,-132,-138],
  scl [-130,-131,-132,-139],
  scl [-130,-131,-132,-140],
  scl [-130,-131,-132,-141],
  scl [-130,-131,-132,-142],
  scl [-130,-131,-133,-136],
  scl [-130,-131,-134,-136],
  scl [-130,-131,-135,-136],
  scl [-130,-131,-135,-139],
  scl [-130,-131,-136,-138],
  scl [-130,-131,-136,-139],
  scl [-130,-131,-136,-142]
]
noncomputable def baseTableC10 : List Clause := [
  scl [-130,-131,-139,-142],
  scl [-130,-132,-133,-136],
  scl [-130,-132,-133,-139],
  scl [-130,-132,-134,-135],
  scl [-130,-132,-134,-136],
  scl [-130,-132,-134,-137],
  scl [-130,-132,-134,-139],
  scl [-130,-132,-134,-142],
  scl [-130,-132,-135,-136],
  scl [-130,-132,-135,-139],
  scl [-130,-132,-135,-141],
  scl [-130,-132,-135,-142],
  scl [-130,-132,-136,-137],
  scl [-130,-132,-136,-139],
  scl [-130,-132,-136,-141],
  scl [-130,-132,-136,-142],
  scl [-130,-132,-139,-142],
  scl [-130,-132,-141,-142],
  scl [-130,-134,-136,-139],
  scl [-130,-139,-141,-142]
]
noncomputable def baseTableC11 : List Clause := [
  scl [-131,-132,-141,-142],
  scl [-131,-136,-141,-142],
  scl [-131,-139,-141,-142],
  scl [-132,-135,-141,-142],
  scl [-132,-136,-141,-142],
  scl [-132,-139,-141,-142],
  scl [-135,-136,-141,-142],
  scl [-1],
  scl [-7],
  scl [-12]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4,baseTableC5,baseTableC6,baseTableC7,baseTableC8,baseTableC9,baseTableC10,baseTableC11].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [15,9], ⟨0, 0, [(9,-1),(15,1)]⟩),
  (scl [15,14], ⟨0, 0, [(14,-1),(15,1)]⟩),
  (scl [13,11], ⟨0, 0, [(11,-1),(13,1)]⟩),
  (scl [16,6], ⟨0, 0, [(6,-1),(16,1)]⟩),
  (scl [17,6,-28], ⟨28, 1, [(6,1),(17,-1)]⟩),
  (scl [13,17,10,6,-33], ⟨33, 1, [(6,1),(10,1),(13,-1),(17,-1)]⟩),
  (scl [17,10,6,-71], ⟨71, 1, [(6,1),(10,1),(17,-1)]⟩),
  (scl [13,6,25,-17], ⟨17, 1, [(6,1),(13,-1),(25,1)]⟩),
  (scl [10,15,6,35,-17], ⟨17, 1, [(6,1),(10,1),(15,-1),(35,-1)]⟩),
  (scl [15,34], ⟨0, 0, [(15,-1),(34,1)]⟩),
  (scl [13,6,21,29], ⟨0, 0, [(6,-1),(13,1),(21,-1),(29,1)]⟩),
  (scl [6,21,-71], ⟨71, 1, [(6,1),(21,1)]⟩),
  (scl [71,6,-21], ⟨21, 1, [(6,-1),(71,1)]⟩),
  (scl [13,6,33,-21], ⟨21, 1, [(6,-1),(13,1),(33,1)]⟩),
  (scl [13,15,6,31,-21], ⟨21, 1, [(6,-1),(13,1),(15,1),(31,-1)]⟩),
  (scl [13,30], ⟨0, 0, [(13,-1),(30,1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [10,15,6,32,-18], ⟨18, 1, [(6,1),(10,1),(15,-1),(32,-1)]⟩),
  (scl [13,18,10,6,-82], ⟨82, 1, [(6,1),(10,1),(13,1),(18,-1)]⟩),
  (scl [11,17,15,6,32], ⟨0, 0, [(6,-1),(11,-1),(15,1),(17,1),(32,1)]⟩),
  (scl [35,32], ⟨0, 0, [(32,1),(35,-1)]⟩),
  (scl [15,31,-33], ⟨33, 1, [(15,1),(31,-1)]⟩),
  (scl [35,31,-13], ⟨13, 1, [(31,1),(35,1)]⟩),
  (scl [33,29], ⟨0, 0, [(29,1),(33,-1)]⟩),
  (scl [15,33,26], ⟨0, 0, [(15,1),(26,-1),(33,-1)]⟩),
  (scl [10,15,22,35], ⟨0, 0, [(10,1),(15,-1),(22,1),(35,-1)]⟩),
  (scl [16,65,35], ⟨0, 0, [(16,1),(35,1),(65,-1)]⟩),
  (scl [10,15,20,33], ⟨0, 0, [(20,1),(33,-1)]⟩),
  (scl [18,10,33], ⟨0, 0, [(10,1),(18,-1),(33,-1)]⟩),
  (scl [10,15,35,-28], ⟨28, 1, [(10,-1),(15,1),(35,1)]⟩),
  (scl [10,79,-80], ⟨80, 1, [(10,-1),(79,1)]⟩),
  (scl [15,35,33,79,-77], ⟨77, 1, [(15,2),(33,-1),(35,1),(79,1)]⟩),
  (scl [15,35,-71], ⟨71, 1, [(15,1),(35,1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  (scl [10,8], ⟨0, 0, [(8,-1),(10,1)]⟩),
  (scl [10,9], ⟨0, 0, [(9,-1),(10,1)]⟩),
  (scl [18,10,14,6,32], ⟨0, 0, [(6,1),(10,1),(14,-1),(18,-1),(32,-1)]⟩),
  (scl [6,23,24], ⟨0, 0, [(23,1),(24,1)]⟩),
  (scl [20,6,29], ⟨0, 0, [(20,1),(29,-1)]⟩),
  (scl [14,31], ⟨0, 0, [(14,-1),(31,1)]⟩),
  (scl [10,14,6,22,33], ⟨0, 0, [(6,1),(10,1),(14,-2),(22,1),(33,-1)]⟩),
  (scl [11,6,22,33], ⟨0, 0, [(6,1),(11,-1),(22,1),(33,-1)]⟩),
  (scl [14,9], ⟨0, 0, [(9,-1),(14,1)]⟩),
  (scl [11,8], ⟨0, 0, [(8,-1),(11,1)]⟩),
  (scl [11,24,33], ⟨0, 0, [(11,-1),(24,1)]⟩),
  (scl [20,27], ⟨0, 0, [(20,1),(27,-1)]⟩),
  (scl [19,14,28], ⟨0, 0, [(14,1),(19,-1),(28,-1)]⟩),
  (scl [22,28], ⟨0, 0, [(22,1),(28,-1)]⟩),
  (scl [14,6,22,32], ⟨0, 0, [(6,1),(14,-1),(22,1),(32,-1)]⟩),
  (scl [19,6,32], ⟨0, 0, [(6,1),(19,-1),(32,-1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  (scl [22,24], ⟨0, 0, [(22,1),(24,1)]⟩),
  (scl [14,22,26], ⟨0, 0, [(14,-1),(22,1),(26,1)]⟩),
  (scl [19,14,24], ⟨0, 0, [(19,-1),(24,1)]⟩),
  (scl [19,26], ⟨0, 0, [(19,-1),(26,1)]⟩),
  (scl [14,20,24], ⟨0, 0, [(14,-1),(20,1),(24,1)]⟩),
  (scl [20,26], ⟨0, 0, [(20,1),(26,1)]⟩),
  (scl [11,25], ⟨0, 0, [(11,-1),(25,1)]⟩),
  (scl [23,29], ⟨0, 0, [(23,1),(29,-1)]⟩),
  (scl [14,34], ⟨0, 0, [(14,-1),(34,1)]⟩),
  (scl [11,30], ⟨0, 0, [(11,-1),(30,1)]⟩),
  (scl [14,30], ⟨0, 0, [(14,-1),(30,1)]⟩),
  (scl [10,14,33,28], ⟨0, 0, [(10,1),(14,-1),(28,1),(33,-1)]⟩),
  (scl [10,24], ⟨0, 0, [(10,-1),(24,1)]⟩),
  (scl [10,33,26], ⟨0, 0, [(10,1),(26,-1),(33,-1)]⟩),
  (scl [11,35,-26], ⟨26, 1, [(11,1),(35,-1)]⟩),
  (scl [14,35,33,-83], ⟨83, 1, [(14,1),(33,1),(35,1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  (scl [19,6,33], ⟨0, 0, [(6,1),(19,-1),(33,-1)]⟩),
  (scl [32,27], ⟨0, 0, [(27,1),(32,-1)]⟩),
  (scl [31,27], ⟨0, 0, [(27,1),(31,1)]⟩),
  (scl [18,6,33], ⟨0, 0, [(6,1),(18,-1),(33,-1)]⟩),
  (scl [9,26], ⟨0, 0, [(9,-1),(26,1)]⟩),
  (scl [11,9], ⟨0, 0, [(9,-1),(11,1)]⟩),
  (scl [34,31], ⟨0, 0, [(31,-1),(34,1)]⟩),
  (scl [34,32], ⟨0, 0, [(32,1),(34,1)]⟩),
  (scl [11,20,6,34], ⟨0, 0, [(6,1),(11,-2),(20,1),(34,1)]⟩),
  (scl [19,6,35], ⟨0, 0, [(6,1),(19,-1),(35,-1)]⟩),
  (scl [20,35], ⟨0, 0, [(20,1),(35,-1)]⟩),
  (scl [16,8], ⟨0, 0, [(8,-1),(16,1)]⟩),
  (scl [17,8], ⟨0, 0, [(8,-1),(17,1)]⟩),
  (scl [23,25], ⟨0, 0, [(23,1),(25,1)]⟩),
  (scl [23,28], ⟨0, 0, [(23,1),(28,-1)]⟩),
  (scl [23,30], ⟨0, 0, [(23,1),(30,1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  (scl [30,29], ⟨0, 0, [(29,1),(30,1)]⟩),
  (scl [23,33], ⟨0, 0, [(23,1),(33,-1)]⟩),
  (scl [18,8], ⟨0, 0, [(8,-1),(18,1)]⟩),
  (scl [8,25], ⟨0, 0, [(8,-1),(25,1)]⟩),
  (scl [8,21,24], ⟨0, 0, [(8,-1),(24,1)]⟩),
  (scl [33,27], ⟨0, 0, [(27,1),(33,-1)]⟩),
  (scl [30,25], ⟨0, 0, [(25,-1),(30,1)]⟩),
  (scl [71,35,30,79,-89], ⟨89, 1, [(30,1),(35,-1),(71,2),(79,1)]⟩),
  (scl [15,6,23,32], ⟨0, 0, [(6,1),(15,-1),(23,1),(32,-1)]⟩),
  (scl [11,6,22,29], ⟨0, 0, [(6,1),(11,-1),(22,1),(29,-1)]⟩),
  (scl [13,8], ⟨0, 0, [(8,-1),(13,1)]⟩),
  (scl [13,10,19,15,6,-94], ⟨94, 1, [(6,1),(10,1),(13,1),(15,1),(19,-1)]⟩),
  (scl [13,6,-61], ⟨61, 1, [(6,1),(13,-1)]⟩),
  (scl [6,27,-19], ⟨19, 1, [(6,1),(27,-1)]⟩),
  (scl [13,18,24], ⟨0, 0, [(18,-1),(24,1)]⟩),
  (scl [13,22,25], ⟨0, 0, [(13,-1),(22,1),(25,1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  (scl [16,2], ⟨0, 0, [(2,-1),(16,1)]⟩),
  (scl [10,3], ⟨0, 0, [(3,-1),(10,1)]⟩),
  (scl [62,71,16,15], ⟨0, 0, [(15,-1),(16,1),(62,1)]⟩),
  (scl [63,71,16,15], ⟨0, 0, [(15,-1),(16,1),(63,-1)]⟩),
  (scl [15,23,26], ⟨0, 0, [(15,-1),(23,1),(26,1)]⟩),
  (scl [15,20,29], ⟨0, 0, [(20,1),(29,-1)]⟩),
  (scl [13,22,29,2], ⟨0, 0, [(2,-1),(13,1),(22,-1),(29,1)]⟩),
  (scl [13,10,29,-82], ⟨82, 1, [(10,1),(13,1),(29,1)]⟩),
  (scl [13,10,-29,82], ⟨29, 1, [(10,-1),(13,-1),(82,1)]⟩),
  (scl [10,15,32,-29], ⟨29, 1, [(10,-1),(15,1),(32,1)]⟩),
  (scl [50,13,2], ⟨0, 0, [(2,-1),(13,1),(50,1)]⟩),
  (scl [48,13,15,2], ⟨0, 0, [(2,-2),(13,1),(15,1),(48,1)]⟩),
  (scl [13,71,46,15], ⟨0, 0, [(13,-1),(15,-1),(46,1),(71,1)]⟩),
  (scl [49,13,71], ⟨0, 0, [(13,-1),(49,-1),(71,1)]⟩),
  (scl [13,18,28], ⟨0, 0, [(13,1),(18,-1),(28,-1)]⟩),
  (scl [71,21,2], ⟨0, 0, [(2,-1),(21,-1),(71,1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  (scl [6,2], ⟨0, 0, [(2,-1),(6,1)]⟩),
  (scl [6,3], ⟨0, 0, [(3,-1),(6,1)]⟩),
  (scl [17,28,2], ⟨0, 0, [(2,-1),(17,1),(28,1)]⟩),
  (scl [10,21,28,2], ⟨0, 0, [(2,-1),(10,1),(21,-1),(28,1)]⟩),
  (scl [13,61,10,-22,82], ⟨22, 1, [(10,-1),(13,-1),(61,-1),(82,1)]⟩),
  (scl [18,25], ⟨0, 0, [(18,-1),(25,1)]⟩),
  (scl [61,16,33], ⟨0, 0, [(16,1),(33,1),(61,-1)]⟩),
  (scl [13,10,25,-71], ⟨71, 1, [(10,1),(13,1),(25,-1)]⟩),
  (scl [17,24], ⟨0, 0, [(17,-1),(24,1)]⟩),
  (scl [18,32,69], ⟨0, 0, [(18,1),(32,1),(69,-1)]⟩),
  (scl [15,6,69], ⟨0, 0, [(6,1),(15,-1),(69,-1)]⟩),
  (scl [19,15,29], ⟨0, 0, [(15,1),(19,-1),(29,-1)]⟩),
  (scl [70,15,-10], ⟨10, 1, [(15,1),(70,1)]⟩),
  (scl [13,41,-37], ⟨37, 1, [(13,1),(41,-1)]⟩),
  (scl [21,2,-84], ⟨84, 1, [(2,1),(21,1)]⟩),
  (scl [13,21,-49,2], ⟨49, 1, [(2,1),(13,-1),(21,1)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  (scl [13,33,84], ⟨0, 0, [(13,1),(33,1),(84,-1)]⟩),
  (scl [45,13], ⟨0, 0, [(13,-1),(45,1)]⟩),
  (scl [19,15,24], ⟨0, 0, [(19,-1),(24,1)]⟩),
  (scl [19,15,28], ⟨0, 0, [(15,1),(19,-1),(28,-1)]⟩),
  (scl [8,4], ⟨0, 0, [(4,-1),(8,1)]⟩),
  (scl [15,5], ⟨0, 0, [(5,-1),(15,1)]⟩),
  (scl [51,48,13,71], ⟨0, 0, [(48,1),(51,1)]⟩),
  (scl [36,28], ⟨0, 0, [(28,1),(36,1)]⟩),
  (scl [13,37,28], ⟨0, 0, [(13,-1),(28,1),(37,1)]⟩),
  (scl [67,71,15,6,28], ⟨0, 0, [(15,-1),(67,-1),(71,1)]⟩),
  (scl [36,24], ⟨0, 0, [(24,-1),(36,1)]⟩),
  (scl [13,28,-25], ⟨25, 1, [(13,1),(28,-1)]⟩),
  (scl [13,71,15,-31], ⟨31, 1, [(13,1),(15,1),(71,-1)]⟩),
  (scl [41,28], ⟨0, 0, [(28,1),(41,-1)]⟩),
  (scl [52,71,15], ⟨0, 0, [(15,-1),(52,-1),(71,1)]⟩),
  (scl [41,24,2], ⟨0, 0, [(2,-1),(24,1),(41,1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  (scl [45,30], ⟨0, 0, [(30,-1),(45,1)]⟩),
  (scl [53,56,33], ⟨0, 0, [(33,1),(53,1),(56,-1)]⟩),
  (scl [53,71,66,33,25], ⟨0, 0, [(53,1),(66,1)]⟩),
  (scl [53,67,71,28], ⟨0, 0, [(53,1),(67,-1)]⟩),
  (scl [71,65,15,-21], ⟨21, 1, [(15,-1),(65,-1),(71,1)]⟩),
  (scl [53,63,71], ⟨0, 0, [(53,1),(63,-1)]⟩),
  (scl [64,53], ⟨0, 0, [(53,1),(64,-1)]⟩),
  (scl [53,46,33], ⟨0, 0, [(33,1),(46,1),(53,1)]⟩),
  (scl [15,33,-31], ⟨31, 1, [(15,1),(33,-1)]⟩),
  (scl [53,15,-1], ⟨1, 1, [(15,1),(53,1)]⟩),
  (scl [11,5], ⟨0, 0, [(5,-1),(11,1)]⟩),
  (scl [11,4], ⟨0, 0, [(4,-1),(11,1)]⟩),
  (scl [11,71,33], ⟨0, 0, [(11,-1),(33,-1),(71,1)]⟩),
  (scl [9,5], ⟨0, 0, [(5,-1),(9,1)]⟩),
  (scl [19,9], ⟨0, 0, [(9,-1),(19,1)]⟩),
  (scl [8,5], ⟨0, 0, [(5,-1),(8,1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  (scl [13,19,35], ⟨0, 0, [(13,1),(19,-1),(35,-1)]⟩),
  (scl [31,26], ⟨0, 0, [(26,-1),(31,1)]⟩),
  (scl [13,35,26], ⟨0, 0, [(13,1),(26,-1),(35,-1)]⟩),
  (scl [13,9], ⟨0, 0, [(9,-1),(13,1)]⟩),
  (scl [6,4], ⟨0, 0, [(4,-1),(6,1)]⟩),
  (scl [13,4], ⟨0, 0, [(4,-1),(13,1)]⟩),
  (scl [44,71,56,17,15], ⟨0, 0, [(15,-1),(44,1),(56,-1),(71,1)]⟩),
  (scl [44,71,60,17], ⟨0, 0, [(44,1),(60,-1)]⟩),
  (scl [64,13,17,39], ⟨0, 0, [(17,1),(39,1),(64,-1)]⟩),
  (scl [71,68,17,15], ⟨0, 0, [(15,-2),(17,1),(68,-2),(71,1)]⟩),
  (scl [44,13,71,17,15,6,-77], ⟨77, 1, [(6,-1),(13,2),(15,1),(17,2),(44,1),(71,3)]⟩),
  (scl [44,13,71,17,6,-78], ⟨78, 1, [(6,-1),(13,2),(17,2),(44,1),(71,3)]⟩),
  (scl [13,71,17,6,-44,81], ⟨44, 1, [(6,1),(13,-1),(17,-1),(71,-2),(81,1)]⟩),
  (scl [44,13,71,17,6,-79], ⟨79, 1, [(6,-1),(13,1),(17,2),(44,1),(71,3)]⟩),
  (scl [50,17,6,-42], ⟨42, 1, [(6,1),(17,-1),(50,1)]⟩),
  (scl [50,13,71,17,6,-43], ⟨43, 1, [(6,1),(13,1),(17,-1),(50,1),(71,-1)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  (scl [50,13,15,-53], ⟨53, 1, [(13,1),(15,-1),(50,1)]⟩),
  (scl [17,15,6,38,-50], ⟨50, 1, [(6,-1),(15,1),(17,1),(38,-1)]⟩),
  (scl [17,42,6,-50], ⟨50, 1, [(6,-1),(17,1),(42,1)]⟩),
  (scl [57,15,6,-50], ⟨50, 1, [(6,-1),(15,1),(57,1)]⟩),
  (scl [13,71,17,15,6,39,-81], ⟨81, 1, [(6,-1),(13,1),(15,1),(17,1),(39,1),(71,1)]⟩),
  (scl [13,71,17,15,40,-93], ⟨93, 1, [(13,1),(15,1),(17,1),(40,1),(71,2)]⟩),
  (scl [13,71,17,15,6,40,-92], ⟨92, 1, [(6,-1),(13,1),(15,1),(17,1),(40,1),(71,2)]⟩),
  (scl [13,71,17,15,6,40,-90], ⟨90, 1, [(6,-1),(13,2),(15,1),(17,2),(40,1),(71,3)]⟩),
  (scl [13,71,17,15,6,40,-91], ⟨91, 1, [(6,-1),(13,1),(15,1),(17,2),(40,1),(71,3)]⟩),
  (scl [13,71,17,15,6,40,-89], ⟨89, 1, [(6,-1),(13,2),(15,2),(17,2),(40,1),(71,3)]⟩),
  (scl [13,78,-79], ⟨79, 1, [(13,-1),(78,1)]⟩),
  (scl [13,65,10,15,81,-78], ⟨78, 1, [(10,1),(13,1),(15,1),(65,1),(81,1)]⟩),
  (scl [64,44,13,10,15], ⟨0, 0, [(10,1),(13,1),(15,-2),(44,1),(64,-2)]⟩),
  (scl [44,13,71,10,21,-80], ⟨80, 1, [(10,1),(13,1),(21,-1),(44,1),(71,2)]⟩),
  (scl [44,13,71,10,-81], ⟨81, 1, [(10,1),(13,1),(44,1),(71,1)]⟩),
  (scl [48,10,15,-44], ⟨44, 1, [(10,-1),(15,1),(48,1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  (scl [10,21,38,-57], ⟨57, 1, [(10,1),(21,-1),(38,-1)]⟩),
  (scl [57,10,21,-38], ⟨38, 1, [(10,1),(21,-1),(57,-1)]⟩),
  (scl [47,10,-38], ⟨38, 1, [(10,1),(47,-1)]⟩),
  (scl [63,71,15,21,81], ⟨0, 0, [(15,-1),(63,-1),(81,1)]⟩),
  (scl [62,71,15,21,81], ⟨0, 0, [(15,-1),(62,1),(81,1)]⟩),
  (scl [71,68,15,21,24], ⟨0, 0, [(15,-1),(24,1),(68,-1)]⟩),
  (scl [67,71,15,21,24], ⟨0, 0, [(15,-1),(24,1),(67,-1)]⟩),
  (scl [71,66,15], ⟨0, 0, [(15,-1),(66,1)]⟩),
  (scl [71,2,-98], ⟨98, 1, [(2,1),(71,1)]⟩),
  (scl [47,71,15,-50], ⟨50, 1, [(15,1),(47,1),(71,-1)]⟩),
  (scl [10,4], ⟨0, 0, [(4,-1),(10,1)]⟩),
  (scl [71,10,6,37,30,-73], ⟨73, 1, [(6,1),(10,1),(30,1),(37,-1),(71,1)]⟩),
  (scl [49,10,15,39], ⟨0, 0, [(39,1),(49,-1)]⟩),
  (scl [71,46,10,40], ⟨0, 0, [(40,1),(46,1)]⟩),
  (scl [46,10,15,42], ⟨0, 0, [(15,-1),(42,1),(46,1)]⟩),
  (scl [71,10,42,6,30,-90], ⟨90, 1, [(6,1),(10,2),(30,2),(42,1),(71,2)]⟩)
]
noncomputable def conflictTableC13 : List (Clause × Conflict) := [
  (scl [71,10,42,6,30,-79], ⟨79, 1, [(6,1),(10,2),(30,1),(42,1),(71,1)]⟩),
  (scl [10,15,42,-47], ⟨47, 1, [(10,1),(15,-1),(42,1)]⟩),
  (scl [71,10,42,30,-81], ⟨81, 1, [(10,1),(30,1),(42,1),(71,1)]⟩),
  (scl [49,44,71,10], ⟨0, 0, [(44,1),(49,-1)]⟩),
  (scl [54,44,71,10,6], ⟨0, 0, [(44,1),(54,1)]⟩),
  (scl [44,71,55,10,15,6], ⟨0, 0, [(15,-1),(44,1),(55,1)]⟩),
  (scl [44,71,59,10,6], ⟨0, 0, [(44,1),(59,-1)]⟩),
  (scl [58,15,6], ⟨0, 0, [(6,-1),(15,1),(58,1)]⟩),
  (scl [65,6,-15], ⟨15, 1, [(6,1),(65,-1)]⟩),
  (scl [18,10,14,6,35], ⟨0, 0, [(6,1),(10,1),(14,-1),(18,-1),(35,-1)]⟩),
  (scl [37,25], ⟨0, 0, [(25,-1),(37,1)]⟩),
  (scl [50,44,10], ⟨0, 0, [(44,1),(50,-1)]⟩),
  (scl [71,10,14,38], ⟨0, 0, [(10,-1),(14,-1),(38,1),(71,1)]⟩),
  (scl [71,10,29], ⟨0, 0, [(10,1),(29,1),(71,-1)]⟩),
  (scl [71,14,35], ⟨0, 0, [(14,-1),(35,-1),(71,1)]⟩),
  (scl [45,33], ⟨0, 0, [(33,1),(45,1)]⟩)
]
noncomputable def conflictTableC14 : List (Clause × Conflict) := [
  (scl [51,35], ⟨0, 0, [(35,1),(51,1)]⟩),
  (scl [17,9], ⟨0, 0, [(9,-1),(17,1)]⟩),
  (scl [16,9], ⟨0, 0, [(9,-1),(16,1)]⟩),
  (scl [49,33], ⟨0, 0, [(33,1),(49,-1)]⟩),
  (scl [30,26], ⟨0, 0, [(26,-1),(30,1)]⟩),
  (scl [63,35,2], ⟨0, 0, [(35,1),(63,-1)]⟩),
  (scl [62,35,2], ⟨0, 0, [(2,-1),(35,1),(62,1)]⟩),
  (scl [35,27], ⟨0, 0, [(27,1),(35,-1)]⟩),
  (scl [9,21,35,24], ⟨0, 0, [(9,-1),(24,1)]⟩),
  (scl [9,21,35,25], ⟨0, 0, [(9,-1),(25,1)]⟩),
  (scl [9,21,35,30,28], ⟨0, 0, [(9,-1),(30,1)]⟩),
  (scl [24,3], ⟨0, 0, [(3,-1),(24,1)]⟩),
  (scl [8,35,26], ⟨0, 0, [(8,-1),(26,1),(35,1)]⟩),
  (scl [52,35], ⟨0, 0, [(35,1),(52,-1)]⟩),
  (scl [54,8,33,28,3], ⟨0, 0, [(3,-1),(33,1),(54,1)]⟩),
  (scl [55,8,35,3], ⟨0, 0, [(8,-1),(35,1),(55,1)]⟩)
]
noncomputable def conflictTableC15 : List (Clause × Conflict) := [
  (scl [59,8,33,28,3], ⟨0, 0, [(33,1),(59,-1)]⟩),
  (scl [60,8,3], ⟨0, 0, [(3,1),(8,-1),(60,-1)]⟩),
  (scl [63,58,8,35,33,28,3], ⟨0, 0, [(58,1),(63,-1)]⟩),
  (scl [62,8,35,33,28,3], ⟨0, 0, [(3,-1),(35,1),(62,1)]⟩),
  (scl [61,8,33,28,3,-103], ⟨103, 1, [(3,3),(8,1),(28,1),(33,2),(61,-1)]⟩),
  (scl [8,33,28,3,-43], ⟨43, 1, [(3,1),(8,-1),(28,1),(33,-1)]⟩),
  (scl [61,8,33,28,3,-101], ⟨101, 1, [(3,3),(8,-1),(28,2),(33,1),(61,-2)]⟩),
  (scl [61,19,33,28,3,-105], ⟨105, 1, [(3,1),(19,1),(28,1),(33,1),(61,-1)]⟩),
  (scl [28,3,-102], ⟨102, 1, [(3,1),(28,1)]⟩),
  (scl [53,33,3,-19], ⟨19, 1, [(3,1),(33,-1),(53,-1)]⟩),
  (scl [61,8,33,28,3,-104], ⟨104, 1, [(3,3),(8,2),(28,2),(33,1),(61,-2)]⟩),
  (scl [61,8,33,28,-100], ⟨100, 1, [(8,1),(28,1),(33,2),(61,-1)]⟩),
  (scl [8,33,28,3,-61,103], ⟨61, 1, [(3,3),(8,1),(28,1),(33,2),(103,-1)]⟩),
  (scl [57,19,33,3,-61], ⟨61, 1, [(3,-1),(19,1),(33,1),(57,1)]⟩),
  (scl [19,8,34], ⟨0, 0, [(19,-1),(34,1)]⟩),
  (scl [65,58,19,8,33,28], ⟨0, 0, [(58,1),(65,-1)]⟩)
]
noncomputable def conflictTableC16 : List (Clause × Conflict) := [
  (scl [8,20,34], ⟨0, 0, [(8,-1),(20,1),(34,1)]⟩),
  (scl [52,8,21,34,33,28,3], ⟨0, 0, [(3,-1),(34,1),(52,1)]⟩),
  (scl [34,26], ⟨0, 0, [(26,-1),(34,1)]⟩),
  (scl [34,27], ⟨0, 0, [(27,1),(34,1)]⟩),
  (scl [9,34], ⟨0, 0, [(9,-1),(34,1)]⟩),
  (scl [18,9,35], ⟨0, 0, [(9,-1),(18,1)]⟩),
  (scl [9,21,35,33,28,4,-124], ⟨124, 1, [(4,4),(9,-1),(21,-1),(28,3),(33,3),(35,-1)]⟩),
  (scl [9,21,35,33,28,4,-123], ⟨123, 1, [(4,2),(9,-1),(21,1),(28,1),(33,1),(35,-1)]⟩),
  (scl [9,21,35,33,28,4,-127], ⟨127, 1, [(4,2),(9,1),(21,1),(28,1),(33,1),(35,-1)]⟩),
  (scl [9,21,35,33,28,4,-126], ⟨126, 1, [(4,4),(9,1),(21,1),(28,1),(33,1),(35,1)]⟩),
  (scl [33,4,-125], ⟨125, 1, [(4,1),(33,1)]⟩),
  (scl [9,21,35,33,28,-122], ⟨122, 1, [(9,1),(21,1),(28,1),(33,1),(35,1)]⟩),
  (scl [9,22,35,33,25], ⟨0, 0, [(9,-1),(22,2),(25,1),(35,-1)]⟩),
  (scl [47,35,33,84,122], ⟨0, 0, [(33,1),(35,1),(47,-1),(84,1),(122,-1)]⟩),
  (scl [50,33,84,122], ⟨0, 0, [(33,1),(50,-1),(84,1),(122,-1)]⟩),
  (scl [51,34], ⟨0, 0, [(34,-1),(51,1)]⟩)
]
noncomputable def conflictTableC17 : List (Clause × Conflict) := [
  (scl [52,34,2], ⟨0, 0, [(2,-1),(34,1),(52,1)]⟩),
  (scl [50,8,33,28,2,84], ⟨0, 0, [(8,-1),(28,-1),(50,-1),(84,1)]⟩),
  (scl [47,8,34,33,28,2,84], ⟨0, 0, [(34,1),(47,1),(84,-1)]⟩),
  (scl [53,18,35,26,2,-87], ⟨87, 1, [(2,3),(18,-1),(26,3),(35,4),(53,-1)]⟩),
  (scl [18,35,26,2,-84], ⟨84, 1, [(2,1),(18,-1),(26,1),(35,1)]⟩),
  (scl [53,35,26,-18,2,85], ⟨18, 1, [(2,3),(26,1),(35,2),(53,-1),(85,-1)]⟩),
  (scl [6,5], ⟨0, 0, [(5,-1),(6,1)]⟩),
  (scl [8,21,33,28,-100], ⟨100, 1, [(8,1),(21,1),(28,1),(33,1)]⟩),
  (scl [50,8,-3], ⟨3, 1, [(8,1),(50,1)]⟩),
  (scl [53,19,8,33,-50], ⟨50, 1, [(8,-1),(19,1),(33,1),(53,1)]⟩),
  (scl [62,6,35], ⟨0, 0, [(35,1),(62,1)]⟩),
  (scl [53,55,6,33], ⟨0, 0, [(33,1),(53,1),(55,1)]⟩),
  (scl [53,11,63,17,6,33], ⟨0, 0, [(6,1),(11,-1),(53,1),(63,-1)]⟩),
  (scl [53,17,42,6,34,33], ⟨0, 0, [(17,-1),(33,1),(34,1),(42,-1),(53,1)]⟩),
  (scl [53,11,17,6,39,33], ⟨0, 0, [(33,-1),(39,1),(53,-1)]⟩),
  (scl [53,44,11,17,6,34,33], ⟨0, 0, [(11,-1),(34,1),(44,-1),(53,1)]⟩)
]
noncomputable def conflictTableC18 : List (Clause × Conflict) := [
  (scl [53,43,17,6,34], ⟨0, 0, [(17,-1),(34,1),(43,-1),(53,1)]⟩),
  (scl [53,11,40], ⟨0, 0, [(40,1),(53,-1)]⟩),
  (scl [53,11,17,6,38,33], ⟨0, 0, [(11,-1),(38,1),(53,1)]⟩),
  (scl [53,57,10,22,33], ⟨0, 0, [(22,1),(33,-1),(53,-1),(57,1)]⟩),
  (scl [53,54,10,6,22,34,33], ⟨0, 0, [(33,1),(34,1),(53,1),(54,1)]⟩),
  (scl [53,59,10,6,22,34,33], ⟨0, 0, [(33,1),(34,1),(53,1),(59,-1)]⟩),
  (scl [58,10,6,22,34,33], ⟨0, 0, [(22,2),(33,-1),(34,1),(58,1)]⟩),
  (scl [53,60,6,34,33], ⟨0, 0, [(33,1),(34,1),(53,1),(60,-1)]⟩),
  (scl [71,10,41], ⟨0, 0, [(10,-1),(41,-1),(71,1)]⟩),
  (scl [73,71,6,-1], ⟨1, 1, [(6,-1),(71,-1),(73,1)]⟩),
  (scl [50,71,6,33,-73], ⟨73, 1, [(6,1),(33,-1),(50,1),(71,2)]⟩),
  (scl [71,46,6,34,33,-73], ⟨73, 1, [(6,1),(33,-1),(34,1),(46,-1),(71,2)]⟩),
  (scl [48,71,10,42,34], ⟨0, 0, [(10,-1),(42,-1),(48,1),(71,1)]⟩),
  (scl [48,44,71,10,34], ⟨0, 0, [(10,-1),(34,1),(44,-1),(48,1)]⟩),
  (scl [10,37,33], ⟨0, 0, [(10,-1),(33,1),(37,1)]⟩),
  (scl [52,71,10,38,33], ⟨0, 0, [(33,-1),(38,-1),(52,-1),(71,1)]⟩)
]
noncomputable def conflictTableC19 : List (Clause × Conflict) := [
  (scl [48,44,6,22,34], ⟨0, 0, [(22,1),(34,1),(44,-1),(48,1)]⟩),
  (scl [48,10,42,6,22,34], ⟨0, 0, [(10,-1),(34,1),(42,-1),(48,1)]⟩),
  (scl [44,46,10,34], ⟨0, 0, [(34,-1),(44,1),(46,1)]⟩),
  (scl [46,10,6,40,22], ⟨0, 0, [(22,1),(40,1),(46,1)]⟩),
  (scl [46,42,6,22,34], ⟨0, 0, [(22,1),(34,1),(42,-1),(46,-1)]⟩),
  (scl [52,10,6,38,22,33], ⟨0, 0, [(10,1),(22,1),(33,-1),(38,-1),(52,-1)]⟩),
  (scl [50,10,6,40,22,34], ⟨0, 0, [(22,1),(34,1),(40,1),(50,-1)]⟩),
  (scl [50,42,6,22], ⟨0, 0, [(22,1),(42,-1),(50,1)]⟩),
  (scl [52,11,17,42,6,34,33], ⟨0, 0, [(11,-1),(34,1),(42,-1),(52,1)]⟩),
  (scl [52,43,11,17,6,34,33], ⟨0, 0, [(11,-1),(34,1),(43,-1),(52,1)]⟩),
  (scl [44,11,46,17,6,34,33], ⟨0, 0, [(34,-1),(44,1),(46,1)]⟩),
  (scl [48,44,17,6,34], ⟨0, 0, [(17,-1),(34,1),(44,-1),(48,1)]⟩),
  (scl [44,47,11,17,6,34,33], ⟨0, 0, [(11,-1),(34,1),(44,-1),(47,1)]⟩),
  (scl [47,11,40,33], ⟨0, 0, [(40,1),(47,-1)]⟩),
  (scl [11,46,40,33], ⟨0, 0, [(11,-1),(40,1),(46,1)]⟩),
  (scl [52,11,39], ⟨0, 0, [(39,1),(52,-1)]⟩)
]
noncomputable def conflictTableC20 : List (Clause × Conflict) := [
  (scl [48,17,6,38], ⟨0, 0, [(17,-1),(38,1),(48,1)]⟩),
  (scl [47,11,17,6,38,33], ⟨0, 0, [(11,-1),(38,1),(47,1)]⟩),
  (scl [71,10,34,69,-6], ⟨6, 1, [(10,-1),(34,1),(69,1),(71,1)]⟩),
  (scl [71,10,22], ⟨0, 0, [(10,1),(22,1),(71,-1)]⟩),
  (scl [10,36], ⟨0, 0, [(10,-1),(36,1)]⟩),
  (scl [53,50,10,34,25], ⟨0, 0, [(25,-1),(34,1),(50,-1),(53,1)]⟩),
  (scl [10,38,22,34,25,2], ⟨0, 0, [(2,-2),(10,1),(22,1),(25,1),(34,1),(38,-1)]⟩),
  (scl [38,34,25,2,84], ⟨0, 0, [(2,-1),(25,1),(34,1),(38,-1)]⟩),
  (scl [19,25], ⟨0, 0, [(19,-1),(25,1)]⟩),
  (scl [71,38,34,25,2], ⟨0, 0, [(2,-2),(25,1),(34,1),(38,-1),(71,1)]⟩),
  (scl [16,57,10,38], ⟨0, 0, [(16,1),(38,-1),(57,-1)]⟩),
  (scl [62,71,21,34], ⟨0, 0, [(34,-1),(62,1)]⟩),
  (scl [71,66,10,21,34], ⟨0, 0, [(34,-1),(66,1)]⟩),
  (scl [71,16,66,10,42,34,25], ⟨0, 0, [(16,1),(34,-1),(66,1)]⟩),
  (scl [68,16,10,34], ⟨0, 0, [(16,1),(34,-1),(68,-1)]⟩),
  (scl [68,10,21,34], ⟨0, 0, [(10,1),(21,-1),(34,-1),(68,-1)]⟩)
]
noncomputable def conflictTableC21 : List (Clause × Conflict) := [
  (scl [67,71,10,21,34], ⟨0, 0, [(10,1),(34,-1),(67,-1)]⟩),
  (scl [67,71,16,10,34], ⟨0, 0, [(16,1),(34,-1),(67,-1)]⟩),
  (scl [71,34,25,80,-89], ⟨89, 1, [(25,1),(34,1),(71,2),(80,1)]⟩),
  (scl [17,10,38,34,28,25,-80], ⟨80, 1, [(10,2),(17,1),(25,1),(28,3),(34,1),(38,-1)]⟩),
  (scl [10,38,34,28,25,-81], ⟨81, 1, [(10,2),(25,1),(28,2),(34,1),(38,-1)]⟩),
  (scl [13,17,10,33,2], ⟨0, 0, [(2,-1),(10,-1),(13,1),(17,1),(33,1)]⟩),
  (scl [13,10,22,33], ⟨0, 0, [(10,1),(13,-1),(22,1),(33,-1)]⟩),
  (scl [53,13,10,40], ⟨0, 0, [(40,1),(53,-1)]⟩),
  (scl [52,13,10,38], ⟨0, 0, [(13,1),(38,-1),(52,-1)]⟩),
  (scl [52,68,6,28], ⟨0, 0, [(28,-1),(52,1),(68,-1)]⟩),
  (scl [52,10,6,34,28,-74], ⟨74, 1, [(6,1),(10,2),(28,1),(34,1),(52,1)]⟩),
  (scl [70,34,28], ⟨0, 0, [(28,1),(34,1),(70,1)]⟩),
  (scl [18,10,30], ⟨0, 0, [(18,-1),(30,1)]⟩),
  (scl [10,19,34,30,28], ⟨0, 0, [(19,-1),(30,1),(34,1)]⟩),
  (scl [10,28,-71], ⟨71, 1, [(10,1),(28,1)]⟩),
  (scl [53,62,71,6], ⟨0, 0, [(53,1),(62,1)]⟩)
]
noncomputable def conflictTableC22 : List (Clause × Conflict) := [
  (scl [52,63,6], ⟨0, 0, [(52,1),(63,-1)]⟩),
  (scl [52,66,10,6], ⟨0, 0, [(52,1),(66,1)]⟩),
  (scl [52,67,10,6], ⟨0, 0, [(52,1),(67,-1)]⟩),
  (scl [71,10,6,-1,74], ⟨1, 1, [(6,-1),(10,-1),(71,-1),(74,1)]⟩),
  (scl [71,6,35,-65], ⟨65, 1, [(6,1),(35,1),(71,-1)]⟩),
  (scl [13,71,10,26], ⟨0, 0, [(10,1),(13,1),(26,-1),(71,-1)]⟩),
  (scl [48,44,10,14], ⟨0, 0, [(10,1),(14,-1),(44,1),(48,-1)]⟩),
  (scl [45,71,14], ⟨0, 0, [(14,-2),(45,1),(71,1)]⟩),
  (scl [50,10,40], ⟨0, 0, [(40,1),(50,-1)]⟩),
  (scl [49,71,10,40], ⟨0, 0, [(40,1),(49,-1)]⟩),
  (scl [71,10,14,37], ⟨0, 0, [(10,-1),(14,-1),(37,1),(71,1)]⟩),
  (scl [71,46,14], ⟨0, 0, [(14,-2),(46,1),(71,1)]⟩),
  (scl [52,10,14,42], ⟨0, 0, [(10,1),(14,-1),(42,1),(52,-1)]⟩),
  (scl [52,10,39], ⟨0, 0, [(39,1),(52,-1)]⟩),
  (scl [13,71,32], ⟨0, 0, [(13,1),(32,1),(71,-1)]⟩),
  (scl [13,70,46,10,81], ⟨0, 0, [(10,-1),(13,-1),(46,1),(70,1),(81,1)]⟩)
]
noncomputable def conflictTableC23 : List (Clause × Conflict) := [
  (scl [13,46,10,6,69,81], ⟨0, 0, [(6,-1),(10,-1),(13,-1),(46,1),(69,1),(81,1)]⟩),
  (scl [61,6,-13], ⟨13, 1, [(6,1),(61,-1)]⟩),
  (scl [13,63,10,6,39], ⟨0, 0, [(39,1),(63,-1)]⟩),
  (scl [53,63,6,82], ⟨0, 0, [(53,1),(63,-1),(82,1)]⟩),
  (scl [63,66,10], ⟨0, 0, [(63,1),(66,1)]⟩),
  (scl [67,63,10], ⟨0, 0, [(63,1),(67,-1)]⟩),
  (scl [64,51,6,82], ⟨0, 0, [(6,-1),(51,1),(64,1),(82,1)]⟩),
  (scl [64,52,6,82], ⟨0, 0, [(6,-1),(52,-1),(64,1),(82,1)]⟩),
  (scl [51,62,6], ⟨0, 0, [(51,-1),(62,1)]⟩),
  (scl [52,62,6], ⟨0, 0, [(52,1),(62,1)]⟩),
  (scl [53,62,6,82], ⟨0, 0, [(53,1),(62,1),(82,1)]⟩),
  (scl [6,93,-92], ⟨92, 1, [(6,-1),(93,1)]⟩),
  (scl [13,10,93,-90], ⟨90, 1, [(10,1),(13,1),(93,1)]⟩),
  (scl [13,42,6,22], ⟨0, 0, [(6,1),(13,-1),(22,1),(42,-1)]⟩),
  (scl [38,26], ⟨0, 0, [(26,-1),(38,1)]⟩),
  (scl [13,6,37,22], ⟨0, 0, [(13,-1),(22,1),(37,1)]⟩)
]
noncomputable def conflictTableC24 : List (Clause × Conflict) := [
  (scl [49,44,10,6,22], ⟨0, 0, [(44,1),(49,-1)]⟩),
  (scl [13,62,10,6,26], ⟨0, 0, [(26,-1),(62,1)]⟩),
  (scl [6,37,23], ⟨0, 0, [(23,1),(37,1)]⟩),
  (scl [42,6,23], ⟨0, 0, [(23,1),(42,-1)]⟩),
  (scl [49,44,13,10,6,23], ⟨0, 0, [(44,1),(49,-1)]⟩),
  (scl [53,50,13,31,82], ⟨0, 0, [(13,-2),(31,1),(50,-1),(53,1),(82,1)]⟩),
  (scl [51,50,13,32], ⟨0, 0, [(32,1),(51,1)]⟩),
  (scl [51,13,10,39], ⟨0, 0, [(39,1),(51,1)]⟩),
  (scl [49,13,82], ⟨0, 0, [(13,-2),(49,-2),(82,1)]⟩),
  (scl [13,10,37,94], ⟨0, 0, [(10,-1),(13,-1),(37,1),(94,1)]⟩),
  (scl [49,13,10,6,40,23,26], ⟨0, 0, [(6,1),(10,1),(13,-2),(23,1),(49,-3)]⟩),
  (scl [51,13,10,6,40,22], ⟨0, 0, [(22,1),(40,1),(51,1)]⟩),
  (scl [51,44,13,10,32], ⟨0, 0, [(32,1),(44,1),(51,1)]⟩),
  (scl [44,13,10,15,6,22,-89], ⟨89, 1, [(6,2),(10,3),(13,2),(15,1),(22,1),(44,1)]⟩),
  (scl [44,13,10,6,22,-91], ⟨91, 1, [(6,2),(10,3),(13,1),(22,1),(44,1)]⟩),
  (scl [44,13,10,6,22,-93], ⟨93, 1, [(6,2),(10,2),(13,1),(22,1),(44,1)]⟩)
]
noncomputable def conflictTableC25 : List (Clause × Conflict) := [
  (scl [46,10,40,94], ⟨0, 0, [(40,1),(46,1),(94,1)]⟩),
  (scl [44,46,10,15,94], ⟨0, 0, [(15,-1),(44,1),(46,1),(94,1)]⟩),
  (scl [13,46,15,82], ⟨0, 0, [(13,-1),(15,-1),(46,1),(82,1)]⟩),
  (scl [43,10,-1], ⟨1, 1, [(10,1),(43,1)]⟩),
  (scl [64,13,10,6,31,-43,82], ⟨43, 1, [(6,-1),(10,-1),(13,-1),(31,1),(64,1),(82,1)]⟩),
  (scl [13,63,6,31], ⟨0, 0, [(13,1),(31,-1),(63,-1)]⟩),
  (scl [10,38,32], ⟨0, 0, [(10,-1),(32,1),(38,1)]⟩),
  (scl [52,44,10,15,6,22,25], ⟨0, 0, [(15,-1),(22,2),(25,1),(44,1),(52,-1)]⟩),
  (scl [37,29], ⟨0, 0, [(29,1),(37,1)]⟩),
  (scl [51,39,29], ⟨0, 0, [(39,1),(51,1)]⟩),
  (scl [51,15], ⟨0, 0, [(15,-1),(51,1)]⟩),
  (scl [52,18,10,15,6], ⟨0, 0, [(6,1),(10,1),(15,-1),(18,-1),(52,-1)]⟩),
  (scl [44,10,2], ⟨0, 0, [(2,-1),(10,1),(44,1)]⟩),
  (scl [17,29,2], ⟨0, 0, [(2,-1),(17,1),(29,1)]⟩),
  (scl [15,22,27,2], ⟨0, 0, [(2,-1),(15,1),(22,-1),(27,1)]⟩),
  (scl [10,15,27,84], ⟨0, 0, [(10,1),(15,1),(27,1),(84,-2)]⟩)
]
noncomputable def conflictTableC26 : List (Clause × Conflict) := [
  (scl [15,23,27,2], ⟨0, 0, [(2,-1),(15,1),(23,-1),(27,1)]⟩),
  (scl [18,29,2], ⟨0, 0, [(2,-1),(18,1),(29,1)]⟩),
  (scl [50,17,10,2,-96], ⟨96, 1, [(2,2),(10,2),(17,-1),(50,-1)]⟩),
  (scl [50,17,10,25,2,-97], ⟨97, 1, [(2,3),(10,4),(17,-1),(25,-1),(50,-1)]⟩),
  (scl [50,17,10,15,2,-112], ⟨112, 1, [(2,2),(10,2),(15,1),(17,-1),(50,-1)]⟩),
  (scl [50,17,10,25,2,-85], ⟨85, 1, [(2,3),(10,2),(17,-1),(25,-1),(50,-1)]⟩),
  (scl [17,10,2,-84], ⟨84, 1, [(2,1),(10,1),(17,-1)]⟩),
  (scl [50,17,10,25,2,-83], ⟨83, 1, [(2,1),(10,2),(17,-1),(25,-1),(50,-1)]⟩),
  (scl [41,-17,2], ⟨17, 1, [(2,1),(41,-1)]⟩),
  (scl [15,38,25,2], ⟨0, 0, [(2,-1),(15,1),(25,1),(38,-1)]⟩),
  (scl [20,25], ⟨0, 0, [(20,1),(25,1)]⟩),
  (scl [14,22,25], ⟨0, 0, [(14,-1),(22,1),(25,1)]⟩),
  (scl [52,14,84], ⟨0, 0, [(14,-1),(52,-1),(84,1)]⟩),
  (scl [52,18,10,14,2], ⟨0, 0, [(2,1),(10,1),(14,-1),(18,-1),(52,-1)]⟩),
  (scl [52,10,20,2], ⟨0, 0, [(2,-1),(10,1),(20,1),(52,-1)]⟩),
  (scl [52,13,10,26], ⟨0, 0, [(10,1),(26,-1),(52,-1)]⟩)
]
noncomputable def conflictTableC27 : List (Clause × Conflict) := [
  (scl [10,5], ⟨0, 0, [(5,-1),(10,1)]⟩),
  (scl [14,23,26], ⟨0, 0, [(14,-1),(23,1),(26,1)]⟩),
  (scl [10,14,26,84], ⟨0, 0, [(10,1),(14,1),(26,-1),(84,-1)]⟩),
  (scl [53,70,18,10,26,2], ⟨0, 0, [(2,-1),(10,1),(53,1),(70,-1)]⟩),
  (scl [53,68,18,10,26,2], ⟨0, 0, [(2,-1),(10,1),(53,1),(68,-1)]⟩),
  (scl [53,18,66,10,14,26,2], ⟨0, 0, [(2,-2),(10,2),(18,-1),(53,1),(66,1)]⟩),
  (scl [53,67,18,10,14,26,2], ⟨0, 0, [(2,-1),(10,2),(18,-1),(53,1),(67,-1)]⟩),
  (scl [51,18,10,14,26,2], ⟨0, 0, [(10,1),(14,-1),(26,-1),(51,1)]⟩),
  (scl [53,71,68,18,10,14,2], ⟨0, 0, [(10,1),(14,-1),(68,-1)]⟩),
  (scl [53,71,18,66,10,14,2], ⟨0, 0, [(2,-3),(10,1),(53,1),(66,1),(71,1)]⟩),
  (scl [53,71,70,18,10,14,2], ⟨0, 0, [(2,-1),(10,1),(53,1),(70,-1)]⟩),
  (scl [14,32,84], ⟨0, 0, [(14,1),(32,1),(84,-1)]⟩),
  (scl [10,14,22,32], ⟨0, 0, [(10,1),(14,-1),(22,1),(32,-1)]⟩),
  (scl [10,19,32], ⟨0, 0, [(10,1),(19,-1),(32,-1)]⟩),
  (scl [13,32,84], ⟨0, 0, [(13,1),(32,1),(84,-1)]⟩),
  (scl [10,19,31], ⟨0, 0, [(19,-1),(31,1)]⟩)
]
noncomputable def conflictTableC28 : List (Clause × Conflict) := [
  (scl [53,13,57,-6], ⟨6, 1, [(13,1),(53,-1),(57,1)]⟩),
  (scl [53,13,70,10,31,84], ⟨0, 0, [(10,1),(53,1),(70,-1),(84,-1)]⟩),
  (scl [53,62,71,16], ⟨0, 0, [(16,1),(53,1),(62,1)]⟩),
  (scl [53,13,71,10,-38], ⟨38, 1, [(10,1),(13,1),(53,-1),(71,-1)]⟩),
  (scl [53,13,71,10,31,-43], ⟨43, 1, [(10,-1),(13,-1),(31,1),(53,1),(71,1)]⟩),
  (scl [53,71,35,98], ⟨0, 0, [(35,-1),(53,1),(71,2),(98,-1)]⟩),
  (scl [2,83,-85], ⟨85, 1, [(2,2),(83,1)]⟩),
  (scl [14,-57,2], ⟨57, 1, [(2,1),(14,-1)]⟩),
  (scl [-21,2,84], ⟨21, 1, [(2,-1),(84,1)]⟩),
  (scl [17,-41,2], ⟨41, 1, [(2,1),(17,-1)]⟩),
  (scl [14,38,-17,2], ⟨17, 1, [(2,1),(14,-1),(38,1)]⟩),
  (scl [17,14,83,84,-95], ⟨95, 1, [(14,2),(17,2),(83,1),(84,2)]⟩),
  (scl [53,17,14,83,-96], ⟨96, 1, [(14,1),(17,1),(53,1),(83,1)]⟩),
  (scl [53,14,-50,83,84], ⟨50, 1, [(14,-1),(53,-1),(83,-1),(84,2)]⟩),
  (scl [53,66,10,2,84], ⟨0, 0, [(2,-2),(10,1),(53,1),(66,1)]⟩),
  (scl [67,10,35,2], ⟨0, 0, [(2,-1),(10,1),(35,1),(67,-1)]⟩)
]
noncomputable def conflictTableC29 : List (Clause × Conflict) := [
  (scl [70,10,35,2,85], ⟨0, 0, [(2,1),(10,2),(35,2),(70,-2),(85,-1)]⟩),
  (scl [10,35,69,2,84], ⟨0, 0, [(10,1),(35,1),(69,-1),(84,-1)]⟩),
  (scl [68,10,35,2,85], ⟨0, 0, [(2,1),(10,2),(35,2),(68,-2),(85,-1)]⟩),
  (scl [68,10,35,2,84], ⟨0, 0, [(10,1),(35,1),(68,-1),(84,-1)]⟩),
  (scl [70,10,38,35,25,84], ⟨0, 0, [(10,1),(35,1),(70,-1),(84,-1)]⟩),
  (scl [42,25,2], ⟨0, 0, [(2,-1),(25,1),(42,1)]⟩),
  (scl [66,10,35,2], ⟨0, 0, [(2,-2),(10,1),(35,1),(66,1)]⟩),
  (scl [10,19,35], ⟨0, 0, [(10,1),(19,-1),(35,-1)]⟩),
  (scl [51,14,84], ⟨0, 0, [(14,-1),(51,1)]⟩),
  (scl [67,14,25,2,85], ⟨0, 0, [(14,-1),(25,1),(67,-1)]⟩),
  (scl [68,14,25,2], ⟨0, 0, [(14,-1),(25,1),(68,-1)]⟩),
  (scl [67,65,10,84], ⟨0, 0, [(10,1),(65,1),(67,-1),(84,-1)]⟩),
  (scl [63,14,2], ⟨0, 0, [(2,1),(14,-1),(63,-1)]⟩),
  (scl [70,65,10,14,25,2,84], ⟨0, 0, [(2,-1),(10,1),(65,1),(70,-1)]⟩),
  (scl [65,10,69], ⟨0, 0, [(65,1),(69,-1)]⟩),
  (scl [16,58,14,83], ⟨0, 0, [(14,-1),(16,1),(58,-1)]⟩)
]
noncomputable def conflictTableC30 : List (Clause × Conflict) := [
  (scl [70,14,25,83], ⟨0, 0, [(14,-1),(25,1),(70,-1)]⟩),
  (scl [66,14,96], ⟨0, 0, [(14,-1),(66,1)]⟩),
  (scl [16,60,10,25], ⟨0, 0, [(16,1),(25,-1),(60,-1)]⟩),
  (scl [16,55,14,83], ⟨0, 0, [(14,-1),(16,1),(55,1),(83,-1)]⟩),
  (scl [68,10,21,38,25,83], ⟨0, 0, [(10,2),(38,-1),(68,-1),(83,-1)]⟩),
  (scl [66,10,21,38,25,83], ⟨0, 0, [(10,2),(38,-1),(66,1),(83,-2)]⟩),
  (scl [71,17,10,-6], ⟨6, 1, [(10,-1),(17,1),(71,1)]⟩),
  (scl [10,14,22,35], ⟨0, 0, [(10,1),(14,-1),(22,1),(35,-1)]⟩),
  (scl [17,10,-21], ⟨21, 1, [(10,1),(17,-1)]⟩),
  (scl [47,31,2], ⟨0, 0, [(2,-1),(31,1),(47,1)]⟩),
  (scl [49,13,-21,2], ⟨21, 1, [(2,-1),(13,1),(49,1)]⟩),
  (scl [13,20,34], ⟨0, 0, [(20,1),(34,1)]⟩),
  (scl [13,19,34], ⟨0, 0, [(19,-1),(34,1)]⟩),
  (scl [52,13,-46], ⟨46, 1, [(13,1),(52,-1)]⟩),
  (scl [51,47,13], ⟨0, 0, [(47,1),(51,1)]⟩),
  (scl [48,13,2], ⟨0, 0, [(2,-1),(13,1),(48,1)]⟩)
]
noncomputable def conflictTableC31 : List (Clause × Conflict) := [
  (scl [46,32], ⟨0, 0, [(32,1),(46,1)]⟩),
  (scl [13,15,21,31,3], ⟨0, 0, [(3,-1),(13,1),(15,1),(21,-1),(31,-1)]⟩),
  (scl [16,3], ⟨0, 0, [(3,-1),(16,1)]⟩),
  (scl [31,5], ⟨0, 0, [(5,-1),(31,1)]⟩),
  (scl [17,3], ⟨0, 0, [(3,-1),(17,1)]⟩),
  (scl [18,29,3], ⟨0, 0, [(3,-1),(18,1),(29,1)]⟩),
  (scl [13,22,29,3], ⟨0, 0, [(3,-1),(13,1),(22,-1),(29,1)]⟩),
  (scl [13,21,29,3], ⟨0, 0, [(3,-1),(13,1),(21,-1),(29,1)]⟩),
  (scl [13,29,84], ⟨0, 0, [(13,1),(29,1),(84,-1)]⟩),
  (scl [49,43,13,21,3,25], ⟨0, 0, [(3,-1),(13,1),(21,-1),(49,1)]⟩),
  (scl [46,31], ⟨0, 0, [(31,-1),(46,1)]⟩),
  (scl [50,43,13,21,3,25], ⟨0, 0, [(3,-1),(13,1),(50,1)]⟩),
  (scl [43,47,13,21,31,3,25], ⟨0, 0, [(3,-1),(13,1),(21,-1),(47,1)]⟩),
  (scl [13,25,-28], ⟨28, 1, [(13,1),(25,-1)]⟩),
  (scl [43,21,-7,84], ⟨7, 1, [(21,-1),(43,-1),(84,1)]⟩),
  (scl [53,31,25,-43], ⟨43, 1, [(25,-1),(31,1),(53,1)]⟩)
]
noncomputable def conflictTableC32 : List (Clause × Conflict) := [
  (scl [38,24,31,84], ⟨0, 0, [(24,1),(31,1),(38,-1),(84,-1)]⟩),
  (scl [44,13,24,84], ⟨0, 0, [(13,1),(24,1),(44,1),(84,-2)]⟩),
  (scl [40,24,31,84], ⟨0, 0, [(24,1),(31,1),(40,1),(84,-2)]⟩),
  (scl [13,37,24,84], ⟨0, 0, [(13,1),(24,1),(37,-1),(84,-1)]⟩),
  (scl [13,42,24,84], ⟨0, 0, [(13,1),(24,1),(42,1),(84,-2)]⟩),
  (scl [13,28,5], ⟨0, 0, [(5,-1),(13,1)]⟩),
  (scl [13,24,5], ⟨0, 0, [(5,-1),(24,1)]⟩),
  (scl [13,21,33,102], ⟨0, 0, [(13,1),(33,1),(102,-1)]⟩),
  (scl [46,38], ⟨0, 0, [(38,-1),(46,1)]⟩),
  (scl [13,46,40,33], ⟨0, 0, [(40,1),(46,1)]⟩),
  (scl [46,39], ⟨0, 0, [(39,1),(46,1)]⟩),
  (scl [11,65,17,14,26,83], ⟨0, 0, [(17,1),(26,-1),(65,-1)]⟩),
  (scl [63,26,83,96], ⟨0, 0, [(26,-5),(63,-5),(83,-1),(96,2)]⟩),
  (scl [83,100], ⟨0, 0, [(83,1),(100,-1)]⟩),
  (scl [48,38,28], ⟨0, 0, [(28,1),(38,1),(48,1)]⟩),
  (scl [20,28], ⟨0, 0, [(20,1),(28,-1)]⟩)
]
noncomputable def conflictTableC33 : List (Clause × Conflict) := [
  (scl [51,46,33], ⟨0, 0, [(46,-1),(51,1)]⟩),
  (scl [51,48,11,28], ⟨0, 0, [(11,-1),(48,1),(51,1)]⟩),
  (scl [20,31], ⟨0, 0, [(20,1),(31,1)]⟩),
  (scl [8,30], ⟨0, 0, [(8,-1),(30,1)]⟩),
  (scl [15,30,27], ⟨0, 0, [(27,1),(30,1)]⟩),
  (scl [49,8,2], ⟨0, 0, [(2,1),(8,-1),(49,-1)]⟩),
  (scl [84,102], ⟨0, 0, [(84,1),(102,-1)]⟩),
  (scl [53,8,35,28,-33,102], ⟨33, 1, [(8,-1),(28,-1),(35,1),(53,-1),(102,1)]⟩),
  (scl [53,8,35,29,3], ⟨0, 0, [(3,-1),(8,1),(29,1),(35,-1),(53,1)]⟩),
  (scl [53,48], ⟨0, 0, [(48,1),(53,-1)]⟩),
  (scl [53,47,29], ⟨0, 0, [(29,1),(47,-1),(53,1)]⟩),
  (scl [53,14,35,-47,83], ⟨47, 1, [(14,-1),(35,-1),(53,1),(83,1)]⟩),
  (scl [53,14,21,35,-11,83,86], ⟨11, 1, [(14,1),(21,1),(35,2),(53,-1),(83,-2),(86,1)]⟩),
  (scl [53,54,14,35,83], ⟨0, 0, [(14,-1),(54,1)]⟩),
  (scl [28,2,83,-86], ⟨86, 1, [(2,1),(28,-1),(83,1)]⟩),
  (scl [70,35,24], ⟨0, 0, [(24,1),(35,1),(70,-1)]⟩)
]
noncomputable def conflictTableC34 : List (Clause × Conflict) := [
  (scl [67,35,24,85], ⟨0, 0, [(24,3),(35,3),(67,-3),(85,-1)]⟩),
  (scl [66,35,24,85], ⟨0, 0, [(24,3),(35,3),(66,3),(85,-2)]⟩),
  (scl [53,35,24,69,83,85], ⟨0, 0, [(24,1),(35,1),(69,-1),(83,-1)]⟩),
  (scl [68,35,24,83,85], ⟨0, 0, [(24,1),(35,1),(68,-1),(83,-1)]⟩),
  (scl [53,14,-7,83,87], ⟨7, 2, [(14,-2),(53,-2),(83,-1),(87,1)]⟩),
  (scl [53,35,83,125], ⟨0, 0, [(35,-1),(53,1),(83,1),(125,-1)]⟩),
  (scl [53,14,35,5,83], ⟨0, 0, [(5,-1),(35,-2),(53,1),(83,1)]⟩),
  (scl [53,44,14,35,83], ⟨0, 0, [(14,1),(35,2),(44,1),(53,-1),(83,-1)]⟩),
  (scl [53,14,40,35,83], ⟨0, 0, [(40,1),(53,-1)]⟩),
  (scl [53,14,36,25], ⟨0, 0, [(25,-1),(36,1)]⟩),
  (scl [53,14,35,25,69,83,85], ⟨0, 0, [(14,-1),(25,1),(69,-1)]⟩),
  (scl [53,14,37,35,3,83], ⟨0, 0, [(3,-3),(14,-1),(35,-5),(37,1),(53,4),(83,3)]⟩),
  (scl [53,41,35,3,83], ⟨0, 0, [(3,-1),(35,-1),(41,-1),(53,1),(83,1)]⟩),
  (scl [53,14,38,35,3,83], ⟨0, 0, [(3,-2),(14,-1),(35,-3),(38,1),(53,3),(83,2)]⟩),
  (scl [53,14,42,35,3,83], ⟨0, 0, [(3,-1),(14,-1),(35,-3),(42,-1),(53,2),(83,2)]⟩),
  (scl [53,14,39,35,83], ⟨0, 0, [(14,1),(35,1),(39,1),(53,-1),(83,-1)]⟩)
]
noncomputable def conflictTableC35 : List (Clause × Conflict) := [
  (scl [53,43,35,3,83], ⟨0, 0, [(3,-1),(35,-2),(43,-1),(53,2),(83,1)]⟩),
  (scl [8,35,-39,2], ⟨39, 1, [(2,1),(8,-1),(35,1)]⟩),
  (scl [8,42,3,-28], ⟨28, 1, [(3,-1),(8,1),(42,1)]⟩),
  (scl [44,8,3], ⟨0, 0, [(3,-1),(8,1),(44,1)]⟩),
  (scl [36,3], ⟨0, 0, [(3,-1),(36,1)]⟩),
  (scl [43,8,33,3,-28], ⟨28, 1, [(3,-1),(8,1),(33,1),(43,1)]⟩),
  (scl [19,32,3], ⟨0, 0, [(3,-1),(19,1),(32,1)]⟩),
  (scl [20,32], ⟨0, 0, [(20,1),(32,-1)]⟩),
  (scl [22,3,-84], ⟨84, 1, [(3,1),(22,1)]⟩),
  (scl [52,22,32,29,2], ⟨0, 0, [(32,1),(52,-1)]⟩),
  (scl [51,22,32,29,2], ⟨0, 0, [(2,-1),(32,1),(51,1)]⟩),
  (scl [19,8,32], ⟨0, 0, [(8,-1),(19,1),(32,1)]⟩),
  (scl [50,19,28,2], ⟨0, 0, [(2,1),(19,-1),(28,-1),(50,-1)]⟩),
  (scl [18,-11,83,84,85], ⟨11, 2, [(18,2),(83,1),(84,2),(85,-1)]⟩),
  (scl [2,85,-83], ⟨83, 1, [(2,-2),(85,1)]⟩),
  (scl [47,14,-84], ⟨84, 1, [(14,1),(47,1)]⟩)
]
noncomputable def conflictTableC36 : List (Clause × Conflict) := [
  (scl [18,15,-38,2], ⟨38, 1, [(2,-1),(15,1),(18,1)]⟩),
  (scl [19,-39,2], ⟨39, 1, [(2,1),(19,-1)]⟩),
  (scl [39,-19,2], ⟨19, 1, [(2,1),(39,-1)]⟩),
  (scl [53,29,-19,2], ⟨19, 1, [(2,1),(29,-1),(53,-1)]⟩),
  (scl [48,15,8,28,2,100], ⟨0, 0, [(2,-1),(15,1),(48,1)]⟩),
  (scl [14,3,100,-117], ⟨117, 1, [(3,3),(14,3),(100,1)]⟩),
  (scl [15,32,102], ⟨0, 0, [(15,1),(32,1),(102,-1)]⟩),
  (scl [52,15,101], ⟨0, 0, [(15,2),(52,2),(101,-1)]⟩),
  (scl [15,21,32,3], ⟨0, 0, [(3,-1),(15,1),(21,-1),(32,1)]⟩),
  (scl [15,32,84], ⟨0, 0, [(15,1),(32,1),(84,-1)]⟩),
  (scl [14,21,32,3], ⟨0, 0, [(3,-1),(14,1),(21,-1),(32,1)]⟩),
  (scl [14,8,41,21,33,3,26], ⟨0, 0, [(14,1),(26,-1),(41,-1)]⟩),
  (scl [8,40,33,3,26], ⟨0, 0, [(3,-1),(8,1),(40,1)]⟩),
  (scl [14,8,37,3,26], ⟨0, 0, [(8,-1),(37,1)]⟩),
  (scl [14,8,21,39,33,3,26], ⟨0, 0, [(3,-1),(14,1),(21,-1),(39,1)]⟩),
  (scl [15,8,22,32,26], ⟨0, 0, [(8,-1),(26,1),(32,1)]⟩)
]
noncomputable def conflictTableC37 : List (Clause × Conflict) := [
  (scl [15,8,23,32], ⟨0, 0, [(8,-1),(15,1),(23,-1),(32,1)]⟩),
  (scl [14,8,24,32], ⟨0, 0, [(8,-1),(24,1)]⟩),
  (scl [53,11,34,33,28,84], ⟨0, 0, [(34,1),(53,1),(84,-1)]⟩),
  (scl [11,19,34], ⟨0, 0, [(19,-1),(34,1)]⟩),
  (scl [11,33,28,2,-87], ⟨87, 1, [(2,2),(11,3),(28,1),(33,1)]⟩),
  (scl [11,35,33,28,2,-88], ⟨88, 1, [(2,1),(11,2),(28,1),(33,1),(35,-1)]⟩),
  (scl [33,-61,2,84], ⟨61, 1, [(2,1),(33,1),(84,-1)]⟩),
  (scl [11,-18,2,84], ⟨18, 1, [(2,1),(11,1),(84,-1)]⟩),
  (scl [11,33,-28,2,87], ⟨28, 1, [(2,-2),(11,-3),(33,-1),(87,1)]⟩),
  (scl [11,65,17,35,33], ⟨0, 0, [(11,-1),(17,1),(35,1),(65,-1)]⟩),
  (scl [65,22,35], ⟨0, 0, [(22,1),(35,-1),(65,1)]⟩),
  (scl [6,84,-98], ⟨98, 1, [(6,1),(84,1)]⟩),
  (scl [14,35,83,96,-97], ⟨97, 1, [(14,-2),(35,-2),(83,1),(96,2)]⟩),
  (scl [63,6,35], ⟨0, 0, [(35,1),(63,-1)]⟩),
  (scl [64,6,35,83], ⟨0, 0, [(6,1),(35,1),(64,-1),(83,-1)]⟩),
  (scl [16,59,14,35,83,84], ⟨0, 0, [(14,-1),(16,1),(59,-1)]⟩)
]
noncomputable def conflictTableC38 : List (Clause × Conflict) := [
  (scl [16,60,14,35,83,84], ⟨0, 0, [(14,-1),(16,1),(60,-1)]⟩),
  (scl [16,57,14,84], ⟨0, 0, [(14,-1),(16,1),(57,-1)]⟩),
  (scl [63,21,35,84], ⟨0, 0, [(35,1),(63,-1)]⟩),
  (scl [11,21,83,84,-87], ⟨87, 1, [(11,2),(21,-2),(83,1),(84,2)]⟩),
  (scl [11,14,35,-28], ⟨28, 1, [(11,-1),(14,1),(35,1)]⟩),
  (scl [11,18,-21], ⟨21, 1, [(11,1),(18,-1)]⟩),
  (scl [11,42,21,102], ⟨0, 0, [(11,1),(42,1),(102,-1)]⟩),
  (scl [44,11,21,102], ⟨0, 0, [(11,1),(44,1),(102,-1)]⟩),
  (scl [11,37], ⟨0, 0, [(11,-1),(37,1)]⟩),
  (scl [11,-42,84], ⟨42, 1, [(11,-1),(84,1)]⟩),
  (scl [11,35,83,85,-88], ⟨88, 2, [(11,2),(35,-2),(83,1),(85,1)]⟩),
  (scl [11,87,-85], ⟨85, 1, [(11,-2),(87,1)]⟩),
  (scl [47,39], ⟨0, 0, [(39,1),(47,-1)]⟩),
  (scl [43,21,3,102,-103], ⟨103, 1, [(3,2),(21,1),(43,-1),(102,2)]⟩),
  (scl [43,14,21,3,102,-117], ⟨117, 1, [(3,2),(14,3),(21,1),(43,-1),(102,2)]⟩),
  (scl [43,21,3,102,-100], ⟨100, 1, [(3,-1),(21,1),(43,-1),(102,2)]⟩)
]
noncomputable def conflictTableC39 : List (Clause × Conflict) := [
  (scl [43,21,3,102,-101], ⟨101, 1, [(3,1),(21,2),(43,1),(102,1)]⟩),
  (scl [11,102,-118], ⟨118, 1, [(11,1),(102,1)]⟩),
  (scl [14,21,39,3,102], ⟨0, 0, [(3,-1),(14,1),(21,-1),(39,1)]⟩),
  (scl [11,21,33,3], ⟨0, 0, [(3,-1),(11,1),(21,-1),(33,1)]⟩),
  (scl [17,14,26,2], ⟨0, 0, [(2,-1),(14,1),(17,1),(26,-1)]⟩),
  (scl [53,11,14,-7,2], ⟨7, 1, [(2,1),(11,1),(14,-1),(53,-1)]⟩),
  (scl [11,23,2,-72], ⟨72, 1, [(2,1),(11,1),(23,1)]⟩),
  (scl [72,11,24,2], ⟨0, 0, [(2,-2),(11,-1),(24,1),(72,1)]⟩),
  (scl [62,14,84], ⟨0, 0, [(14,-1),(62,1)]⟩),
  (scl [65,14,-50,2], ⟨50, 1, [(2,1),(14,-1),(65,-1)]⟩),
  (scl [11,71,42], ⟨0, 0, [(11,-1),(42,-1),(71,1)]⟩),
  (scl [50,11,14,40], ⟨0, 0, [(40,1),(50,-1)]⟩),
  (scl [51,71,14], ⟨0, 0, [(14,-2),(51,1),(71,1)]⟩),
  (scl [41,22], ⟨0, 0, [(22,1),(41,-1)]⟩),
  (scl [48,40], ⟨0, 0, [(40,1),(48,-1)]⟩),
  (scl [11,17,14,6,32], ⟨0, 0, [(6,-1),(11,-1),(14,1),(17,1),(32,1)]⟩)
]
noncomputable def conflictTableC40 : List (Clause × Conflict) := [
  (scl [52,44,11,17,14,6], ⟨0, 0, [(11,1),(14,-1),(44,1),(52,-1)]⟩),
  (scl [48,43,11,17,14,6,33], ⟨0, 0, [(11,-1),(14,1),(43,-1),(48,1)]⟩),
  (scl [11,46,17,14,6,33], ⟨0, 0, [(14,-1),(46,1)]⟩),
  (scl [52,11,17,14,42,6,33], ⟨0, 0, [(6,1),(11,1),(14,-1),(17,-1),(52,-1)]⟩),
  (scl [51,11,17,14,42,6,33], ⟨0, 0, [(14,-1),(51,1)]⟩),
  (scl [62,11,17,14,42,6,33], ⟨0, 0, [(6,1),(14,-2),(62,1)]⟩),
  (scl [52,43,11,71,14], ⟨0, 0, [(14,-1),(52,-1),(71,1)]⟩),
  (scl [11,71,36], ⟨0, 0, [(11,-2),(36,1),(71,1)]⟩),
  (scl [11,71,41], ⟨0, 0, [(11,-1),(41,-1),(71,1)]⟩),
  (scl [52,44,11,71,14], ⟨0, 0, [(14,-1),(44,1),(52,-1),(71,1)]⟩),
  (scl [11,71,14,38], ⟨0, 0, [(11,-1),(14,-1),(38,1),(71,1)]⟩),
  (scl [49,11,71,14,40], ⟨0, 0, [(14,-1),(49,-1),(71,1)]⟩),
  (scl [52,72,15], ⟨0, 0, [(15,-2),(52,-2),(72,1)]⟩),
  (scl [11,15,22,32,26], ⟨0, 0, [(11,-1),(26,1),(32,1)]⟩),
  (scl [48,43,17,15,6,33], ⟨0, 0, [(15,1),(17,-1),(33,-1),(43,-1),(48,1)]⟩),
  (scl [52,44,11,17,15,6,33], ⟨0, 0, [(11,1),(15,-1),(44,1),(52,-1)]⟩)
]
noncomputable def conflictTableC41 : List (Clause × Conflict) := [
  (scl [43,47,11,17,15,6,33], ⟨0, 0, [(11,-1),(15,1),(33,-1),(43,-1),(47,1)]⟩),
  (scl [67,11,17,15,42,6,33], ⟨0, 0, [(6,1),(15,-1),(67,-1)]⟩),
  (scl [11,66,17,15,42,6,33], ⟨0, 0, [(6,1),(11,-1),(15,-1),(66,1)]⟩),
  (scl [17,15,26,2], ⟨0, 0, [(2,-1),(15,1),(17,1),(26,-1)]⟩),
  (scl [-43,2,84,86], ⟨43, 1, [(2,1),(84,1),(86,-1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14,conflictTableC15,conflictTableC16,conflictTableC17,conflictTableC18,conflictTableC19,conflictTableC20,conflictTableC21,conflictTableC22,conflictTableC23,conflictTableC24,conflictTableC25,conflictTableC26,conflictTableC27,conflictTableC28,conflictTableC29,conflictTableC30,conflictTableC31,conflictTableC32,conflictTableC33,conflictTableC34,conflictTableC35,conflictTableC36,conflictTableC37,conflictTableC38,conflictTableC39,conflictTableC40,conflictTableC41].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [-53,-15],[228,384]),
  (scl [-73,-71,-6],[228,528]),
  (scl [-71,-10,-6,-74],[228,586]),
  (scl [-43,-10],[228,634]),
  (scl [-43,-21,-84],[229,741]),
  (scl [-53,-14,-83,-87],[229,779]),
  (scl [-53,-11,-14,-2],[229,860]),
  (scl [-139,-141,-142],[228,229,230,116,184,220,223,226,18,231,232,364,17,233,321,396,16,15,328,343,14]),
  (scl [-15,-141,-142],[899,232,240,892,641,25,468,22,222,227,17,246,724,727,737,21,383]),
  (scl [-13,130,129,128],[230,229,228,233,321,394,396,16,15,328,663,343,14]),
  (scl [-10,4,5,-47,-33,-14,129,128],[229,228,271,263,290,328,425,15,235,14,689]),
  (scl [-141,-142],[228,230,899,900,18,106,174,218,221,224,225,901,17,268,287,289,22,250,455,468,21,25,294,770,780,781,806,497,765,902,16,843,898,479,14]),
  (scl [-11,128,129,9],[229,228,272,385,386,15,343,344,14]),
  (scl [128,129,130,9],[230,229,228,904,16,263,328,433,663,15,14,343]),
  (scl [-6,62,64,-35,15,141],[447,836,27]),
  (scl [-8,130],[230,263,272,16]),
  (scl [129,130,-14,-132,-142],[229,907,287,271,232,903,905,15,100,105,22,455,468,513,25,906,381]),
  (scl [-10,-50,4,5,-47,-83,-33,71,27,134,128,-14],[228,806,253,291,328,581,292,425,14,20,685,689,649,650,690,7]),
  (scl [130,-14,-132,-142],[230,228,289,287,268,908,43,163,168,172,173,22,250,455,462,468,453,21,25,294,770,780,781,806,497,765,692,909,16,843,898,479,14]),
  (scl [-14,-132,-142],[229,903,232,268,271,287,289,910,127,208,212,216,217,22,250,455,462,468,21,25,253,294,381,770,806,765,863,692,906,15,314,467,511,466,479,20]),
  (scl [-35,-53,-6,141],[892,381,513,906]),
  (scl [-53,136,135,-6,-13,141],[246,381,892,447,912,22,301,302,21,244,242,562,380,27]),
  (scl [-34,53,139,135,-6,-13],[246,301,302,502,21,25,244,724,242,893,530]),
  (scl [-6,-13,-132,-142],[228,396,903,343,344,509,14,95,100,105,913,914,22,455,468,25]),
  (scl [-35,53,139],[455,468,25]),
  (scl [53,-2,139,136],[916,22,502,503,25]),
  (scl [-34,-2,-10,135,133,-13],[327,246,301,302,722,723,21,312,359,258,573,572,357,19]),
  (scl [-33,22,19,20,-2,-10,133,-13],[327,312,359,258,572,357,19])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [-13,-132,-142],[229,230,228,903,233,246,321,394,396,915,15,127,43,157,163,168,172,173,16,291,328,895,663,14,917,381,918,22,250,305,462,391,393,460,461,810,27,833,919,21,742,370,20]),
  (scl [130,128,129],[230,905,264,300,16]),
  (scl [-131,-132,-142],[72,142,193,921]),
  (scl [-132,-142],[911,920,17,922]),
  (scl [-130,-131,-142],[923,18,892,240,200,201,22,916]),
  (scl [-128,-131,-142],[923,18,892,240,81,85,22,916]),
  (scl [-131,-142],[923,18,892,240,924,925,921,151,152,22,916]),
  (scl [-35,48,-129,-142],[923,18,892,232,926,17,407,360,916,262,183,339,432,340,24]),
  (scl [-136,-129,-142],[923,18,232,926,17,246,641,892,182,181,25,724,727,737,383,21]),
  (scl [-129,-142],[230,228,923,18,232,926,17,396,233,892,364,240,928,22,916,927,133,338,16,328,49,14]),
  (scl [-35,-142],[228,229,230,923,18,232,926,17,321,231,929,15,343,396,364,344,14,892,407,360,233,916,262,62,115,339,432,340,243,16,24,422,239,420,421,401,402,404,1]),
  (scl [-142],[229,228,923,18,231,232,240,364,892,641,926,17,246,321,396,929,15,343,344,14,930,22,113,111,25,373,724,242,727,737,244,21]),
  (scl [-3,-135,-136,-13],[230,229,394,321,233,328,344,16,15,130]),
  (scl [-2,-52,-136,-15,-13],[229,230,246,724,737,727,383,21,753,751,633,373,394,321,233,327,343,807,808,15,130,175,178,16,291,662,350,581,334,661,20,645,647,646,357,653,19]),
  (scl [-15,-13,139,53,35],[228,229,230,396,394,321,246,233,240,364,641,22,25,373,724,633,727,737,751,753,383,21,932,933,14,45,109,60,107,15,16,291,555,895,662,350,581,437,334,20,324,322,624,631,632,356,23]),
  (scl [-46,33,135,30],[727,737,21]),
  (scl [-31,-51,28,25,141,134,65,-6,-10,-13],[607,291,297,392,636,20,27,334,605]),
  (scl [-29,44,38,-51,137,-6,-10,-13],[622,323,895,555,639,334,356,347,612,626,23]),
  (scl [-37,18,19,20,17,21,133,-6,-13],[234,617,614,19]),
  (scl [-40,18,-26,50,19,20,-51,46,17,21,138,133,-6,-10,-13],[725,234,360,869,626,24,19,625]),
  (scl [71,138,137,141,135,134,133,65,-6,-10,-13,139,53],[234,895,555,291,246,350,581,242,237,244,935,724,25,622,936,21,296,798,637,676,621,627,937,335,20,248,938,356,939,23,612,618,19]),
  (scl [25,27,29,26,134,24,-13],[370,20]),
  (scl [-17,-42,-71,-6,43,-13],[409,406]),
  (scl [-27,32,135,30],[297,316,21]),
  (scl [-40,47,50,-33,49,138,-13],[360,869,752,24]),
  (scl [46,47,50,-71,138,-13,139,53],[340,360,724,24,25,365]),
  (scl [-81,68,67,66,-46,-6,-10,-13],[931,599,598,28]),
  (scl [38,42,50,-33,-28,37,-71,138,137,-6,-10,-13,139,53],[527,340,895,555,425,944,945,759,25,584,585,576,946,753,421,23])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  (scl [-136,65,-6,-10,-128,-132,-13,139,53],[895,291,360,246,86,89,92,99,96,97,940,588,597,340,452,943,941,449,740,238,236,406,942,947,551,751,575,24,25,725]),
  (scl [-6,-10,-128,-13,139,53,35],[291,934,18,447,948,22,489,490,502,914,25,88,94,583,608,27,606,334,941,740,350,577,894]),
  (scl [-66,-42,-34,133,18,20,-25,23,17,-10,-71],[559,554,563,564,19]),
  (scl [-67,-34,133,19,18,20,23,17,-10,-71],[554,567,568,19]),
  (scl [-128,37,18,-25,-28,39,38,-46,-132,35,-10,-129,6,-71],[931,559,758,309,436,717,554,527,895,555,37,34,38,22,553,537,578,23,950,951,28,565,566,19]),
  (scl [-28,-52,139,53,-10,6,-71,-13],[229,228,596,575,724,916,934,18,717,554,663,328,321,394,15,396,309,370,758,341,367,559,952,14,327,917,342,155,19]),
  (scl [-132,-136,25,29,26,24,-129,32,-13],[246,159,164,941,943]),
  (scl [-15,136,28,-10],[240,259,22]),
  (scl [-34,-129,-132,25,29,26,-10,-13],[228,663,328,291,396,490,941,158,35,153,918,14]),
  (scl [-129,-132,136,25,-10,-71,-13],[228,452,588,663,328,291,396,956,22,462,941,161,35,916,14,684,431]),
  (scl [136,28,-10,-71,-13],[229,228,740,452,588,663,328,291,396,394,321,955,18,957,15,343,447,14,587,22,490,941,88,90,91,914,913]),
  (scl [-132,-136,25,29,26,5,3,24,32,-13],[229,228,396,394,321,246,954,15,343,14,89,92,941,943]),
  (scl [28,-10,-71,-13],[452,588,663,328,291,597,740,958,959,18,892,371,259,934,297,941,179,108,219,901]),
  (scl [-6,-15,-136,-10,-71,-13],[228,892,641,373,25,407,432,339,960,370,663,328,340,396,360,343,243,238,14,112,24,422,420,421,401,402,404,1]),
  (scl [-15,-136,-10,-71,-13],[229,228,960,370,559,758,554,663,328,396,394,321,892,641,371,373,251,25,961,15,46,176,14,919]),
  (scl [-129,-132,-136,19,18,20,23,22,41,5,3,-71,4],[228,37,155,14,327,342,688,19]),
  (scl [-136,-10,-71,-13],[229,228,960,370,559,341,758,309,554,527,663,328,396,394,321,962,18,963,15,343,447,14,587,98,99,949,381,380,582,27]),
  (scl [-38,-34,-6,-10,-71,-13],[960,370,238,571,570,403,569,402,404,3]),
  (scl [65,-6,-132,-10,-71,-13],[228,895,960,370,238,942,406,236,328,396,663,343,14,894,893,243,964,367,527,555,340,360,587,22,502,562,577,530,965,682,425,25,104,101,102,24,944,532,23,601,399,27]),
  (scl [-6,-132,-10,-71,-13],[228,960,370,663,895,328,340,396,360,343,243,238,14,406,966,447,892,641,339,373,432,25,102,24,422,420,421,401,402,404,1]),
  (scl [139,53,6,-10,-71,-13],[964,960,916,953,22,25,502]),
  (scl [-65,-15,-44,-10,-71,-13],[371,251,964,240,22,421,379,418,420,417,261,1]),
  (scl [-21,65,64,-15,141,-81,-71],[426,427,27]),
  (scl [-44,-139,17,-129,-10,-71,-13],[228,960,370,559,341,758,309,554,663,328,396,421,643,14,40,48,44,18,419,969,970,19,329,330,27]),
  (scl [-129,-138,-139,-33,19,20,22,-10,-13],[228,663,328,396,47,177,14,919]),
  (scl [44,-15,-10,-71,-13],[229,228,892,407,432,440,641,373,25,371,251,339,960,370,559,367,758,554,527,663,895,555,328,340,396,394,360,321,422,24,972,15,343,238,14,408,403,114,411,23,412,413,414,415,416,5]),
  (scl [-15,-10,-71,-13],[229,964,394,321,240,892,641,373,22,25,973,969,587,15,717,971]),
  (scl [-139,17,-129,-132,19,18,20,23,22,5,3,-71,4],[228,40,156,14,327,342,19])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  (scl [-2,-38,-53,136,-25,-71],[431,560,684,22]),
  (scl [-10,-71,-13],[229,228,931,597,396,394,321,246,328,895,663,554,960,309,370,758,341,559,964,974,18,967,15,717,975,968,381,682,683,378,380,679,423,976,14,42,36,34,21,19,377,681,27,256,709,22,578,565,28]),
  (scl [-15,53,-13,139],[934,916]),
  (scl [-15,139,-13],[892,978]),
  (scl [-5,29,26,27,134,-13],[748,749,740,20]),
  (scl [53,134,136,135,133,128,139,32,-13],[228,246,943,396,916,917,22,301,489,722,723,21,253,312,359,980,14,466,729,731,799,941,348,740,19,479,750]),
  (scl [32,33,25,134,136,135,133,-3,-13],[731,729,466,246,943,21,301,392,761,22,941,391,286,732,733,734,19]),
  (scl [-32,136],[250,302,22]),
  (scl [25,-53,134,136,135,133,-3,-13],[246,983,943,466,982,253,480,941,282]),
  (scl [-3,128,-132,-13],[230,229,394,360,321,246,233,328,344,729,731,16,15,126,120,122,125,123,121,983,981,768,984,308,348,559,657,326,19,480,935,21,742,736,738,739,24]),
  (scl [-130,-31,-129,17,-2,22,-25,-132],[327,657,559,348,308,126,120,123,917,19,742,357,896]),
  (scl [-10,-25,-13],[977,350]),
  (scl [-25,128,-132,-13],[228,229,230,985,396,394,321,246,233,308,348,449,559,657,740,326,356,748,14,327,343,688,15,987,16,120,122,123,986,19,983,358,21,458]),
  (scl [-26,136,-13],[489,393,22]),
  (scl [-20,136,-13],[305,722,22]),
  (scl [-33,20,26,27,-53,134,138,133,25,3,128,-13],[228,768,396,360,253,312,359,458,382,941,980,325,14,327,337,357,24,279,351,851,19,808]),
  (scl [-129,-130,128,-132,-13],[228,988,985,396,360,246,126,120,122,124,125,123,121,983,981,943,768,989,990,991,21,935,301,730,22,14,391,337,810,720,809,941,24,369,374,721,357,896,744,746,747,743,745,23]),
  (scl [-6,3,128,4],[228,343,509,14]),
  (scl [-21,136,128,-132,-13],[229,230,228,931,989,983,396,985,233,321,394,993,15,992,16,663,14,291,988,246,358,357,458,735,956,22,462,701,694,696,698,941,28,158,161,21,917,680]),
  (scl [-134,19,133,136,128,-132,-13],[229,230,228,396,985,233,321,394,993,15,992,16,663,14,994,721,990,983,726,337,360,246,158,160,161,162,918,917,22,381,460,461,27,833,919,21,935,720,24]),
  (scl [-29,19,133,17,21,20,-2,-13],[327,286,648,333,19]),
  (scl [19,133,136,128,-132,-13],[228,229,230,233,321,394,396,985,993,15,992,16,994,719,990,989,663,14,291,988,995,996,956,941,22,462]),
  (scl [-19,136,-13],[391,723,22]),
  (scl [136,128,-132,-13],[229,230,228,396,985,233,321,394,993,15,992,16,663,14,291,988,246,983,989,998,997,153,154,156,943,917,941,810]),
  (scl [-29,19,139,138,135,-2,-10,-13],[726,337,360,246,253,334,810,935,623,724,24,25,725]),
  (scl [-33,29,134,-10,25,-13],[291,316,292,941]),
  (scl [26,29,128,-132,-13],[230,229,321,394,396,985,993,15,999,159,233,992,16,663,291,988,959,941,296]),
  (scl [29,128,-132,-13],[230,228,229,321,394,396,985,993,15,999,169,164,159,233,992,16,663,14,726,337,988,360,246,1001,935,1002,392,613,21,425,677,24,357,721])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  (scl [128,-132,-13],[229,230,228,396,394,321,246,233,985,993,15,992,16,663,14,999,164,169,170,1003,253,1000,676,678,21]),
  (scl [-19,-132,-13],[230,229,1004,394,321,246,233,998,56,37,92,16,15,676,678,295,21]),
  (scl [-136,33,32,-10,135,-132,-13],[229,246,21,392,251,987,977,663,895,328,291,1004,394,321,37,86,89,99,96,97,98,959,15,334,636,447,635,940,27,609]),
  (scl [-29,-6,-35,15,-31,46,-10,-132,-13],[513,895,1004,360,334,623,635,906,103,104,916,768,769,620,24]),
  (scl [-6,136,15,-31,46,27,-10,135,-132,-13],[301,22,392,987,291,1004,1007,941,90,91,916,913]),
  (scl [33,32,-10,135,-132,-13],[229,246,943,987,291,1004,394,360,321,935,21,251,301,392,1006,22,1008,15,40,35,39,916,941,768,769,334,623,620,24]),
  (scl [-33,-10,-132,-13],[229,987,977,1004,394,321,253,1001,35,15,242,244]),
  (scl [-50,39,41,37,18,40,21,17,-6,137,133,38,20,-10,19],[234,895,555,450,23,542,618,19]),
  (scl [-23,-49,39,37,40,-6,137,38,-10,-13],[356,895,555,618,619,23]),
  (scl [29,40,48,64,65,-6,138,137,141,134,133,38,20,27,46,-10,19,-13],[977,242,581,235,234,425,987,895,555,291,360,335,941,248,616,938,27,356,601,1011,24,1012,19,612,615,23]),
  (scl [-10,135,-132,-13],[229,1005,1004,394,321,246,1010,935,1009,250,296,798,637,983,37,86,89,99,96,97,98,15,979,447,949,381,768,574,1013,334,602,609,27]),
  (scl [135,-132,-13],[230,229,1004,394,321,233,1014,16,29,58,57,56,15,913,914,916,22]),
  (scl [53,-132,-13],[230,229,321,394,1004,1015,36,15,233,55,16,93,916,949]),
  (scl [-132,-13],[230,229,394,321,233,1004,1005,1015,93,92,55,88,94,36,979,989,16,15,291,987,324,447,941,334,1016,381,602,609,27]),
  (scl [-10,-128,-13],[229,1017,18,979,892,407,394,360,321,246,977,581,955,46,110,112,15,323,242,244,245,935,21,637,247,425,248,623,347,24,422,628,629,630,610,611,6]),
  (scl [-24,-21,-71,69,70,-15],[931,430,428,429,28]),
  (scl [-128,-13],[230,229,931,1017,18,979,240,394,321,233,1018,16,355,30,61,59,15,989,998,22,353,324,262,243,430,241,1019,941,740,238,368,400,28]),
  (scl [-6,-13],[1020,396,344,993]),
  (scl [-130,-13],[229,228,321,394,1021,15,1020,1017,18,979,892,407,364,240,396,360,132,131,128,129,989,990,998,22,462,262,340,339,371,432,24,251,338,253,312,359,14,799,466,729,731,728,941,19,348]),
  (scl [29,-13],[230,229,1017,18,979,321,394,1021,15,233,1022,16,977,581,955,179,180,987,246,336,1001,251,21]),
  (scl [21,-13],[228,230,229,1017,18,1023,354,332,979,321,394,1021,15,233,1022,16,977,581,955,176,364,396,1020,328,14,719,996]),
  (scl [-13],[230,228,233,396,1017,18,364,1020,1022,16,328,14,1023,334,1024,623,358]),
  (scl [-15,-84,-129,-29,-10],[1025,452,581,311,253,232,251,955,816,17,21,146]),
  (scl [-135,-132,53,-2,-129],[166,164,917]),
  (scl [-32,-132,-84,-129],[1025,983,674,137,17]),
  (scl [-2,19,-21,-29,-10],[229,1025,263,264,452,242,15,311,253,810,357,1026,18,1027,1028,21,252,268,301,22,17,137]),
  (scl [-132,-128,-129,-29],[1025,311,253,31,36,37,17,983,268,21]),
  (scl [-128,-129,-29,-10],[1025,452,581,1030,18,232,955,17,32])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  (scl [-21,-29,-10],[229,228,1025,452,311,253,663,433,328,264,263,242,15,1031,14,357,1029,1026,702,676,678,18,21,164,136,22,17,287]),
  (scl [-14,136,-132,-2,-29,-10],[229,983,263,264,343,15,648,327,1032,719,311,286,253,268,287,21,22,154,305,702,718,19]),
  (scl [136,-132,-2,-29,-10],[229,1025,263,264,343,15,311,253,983,1033,17,136,140,21,917,678,810]),
  (scl [-132,-2,-29,-10],[229,1025,263,264,343,15,648,327,1032,719,311,286,253,1034,155,164,137,17,268,21,798,676,675,19]),
  (scl [-2,-29,-10],[229,1025,1032,719,452,581,311,286,253,264,263,327,343,648,15,1035,18,232,892,641,332,354,251,955,17,143,146,150,19,21,25,800]),
  (scl [-15,-29,-10],[228,229,1025,263,264,663,433,328,1036,14,1031,15,452,581,311,253,232,892,641,251,955,17,80,75,25,21,642,247]),
  (scl [-136,-29,-10],[228,229,1025,1037,18,263,264,663,433,328,1036,14,1031,15,267,234,1032,719,311,286,253,66,86,92,17,268,21,676,277,265,19]),
  (scl [-14,136,-132,-6,-128,30,33],[983,268,287,21,22,93,94,916,912]),
  (scl [-29,-10],[228,229,1025,663,433,328,264,263,253,311,1036,14,1031,15,1037,18,1038,983,1039,17,65,21,252,301,22]),
  (scl [-31,136],[1025,252,301,22]),
  (scl [-6,-34,-30,-131,-10],[240,18,502,490,459,317,1040,433,328,291,993,447,64,71,69,20,581,243,894,562,577,25,381,380,27]),
  (scl [-34,-30,-131,-10],[229,228,579,459,317,310,1040,663,433,328,291,264,263,240,490,18,1042,15,31,134,135,14,20,327,345,346,276,758,580,19]),
  (scl [-132,-2,-129,-35,26,25,-131,-10],[462,1040,291,140,135,916,20,581,431,684]),
  (scl [-2,6,-35,18,26,25,23,-131,-10],[229,263,264,15,702,305,327,1044,18,892,262,255,916,717,342,144,19]),
  (scl [6,-35,18,26,25,23,-131,-10],[229,228,663,433,328,264,263,15,1045,14,31,33,18,916,892]),
  (scl [50,49,48,46,138,-71,-15,45],[24,432]),
  (scl [-42,-71,-6,-35,-30,-10],[438,439,441,260,318,4]),
  (scl [-49,38,42,37,137,-71,-15,-10],[527,895,555,435,442,592,23]),
  (scl [-44,57,140,-17,-71,-15,-6,-10],[1025,446,600,444,443,445,397,398,26]),
  (scl [-15,-35,-30,-131,-10],[433,328,310,317,459,579,1046,993,375,895,555,892,262,239,916,893,527,84,82,83,434,1048,405,410,408,1049,1050,422,1047,753,436,23]),
  (scl [-30,-131,136,-10],[433,328,310,317,459,579,1043,22,1046,993,1051,18,71,69,912,916]),
  (scl [-6,-35,-132,-131,-10],[433,328,993,71,69,912,916]),
  (scl [-84,-38,69,-2,-25,-35,-10],[931,694,701,698,699,28]),
  (scl [84,22,-2,133,19,20,-33,-10],[327,258,312,653,357,19]),
  (scl [-35,-132,-33,-131,-10],[229,228,931,533,258,292,458,454,312,663,895,555,433,328,264,263,305,702,1053,15,1046,31,140,141,134,138,139,14,916,643,701,460,461,694,809,700,381,768,382,27,709,833,1055,698,1054,28,425,695,24,591,652,23,655]),
  (scl [-25,-53,138,133,-2,-34,-33,-10],[382,768,458,454,559,657,556,24,425,557,558,1055]),
  (scl [128,-34,-132,-33,27,-131,-10],[228,229,502,258,292,458,454,312,1040,663,433,328,291,264,263,993,14,15,327,503,140,134,135,139,25,768,382,1057,20,276,758,345,346,19,808,803,851,24]),
  (scl [-28,65,-6,139,141,-34,-10],[502,581,243,894,562,577,25,381,380,27])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  (scl [-21,-53,65,-6,141,-34],[381,242,562,380,27]),
  (scl [-53,20,17,65,-6,140,141,133,-34,-33,-10],[1025,295,600,234,258,312,514,376,526,1060,19,522,525,524,523,26]),
  (scl [-46,38,-22,39,-6,137,-34,37,-10],[868,895,555,537,538,539,23]),
  (scl [-48,38,-22,39,-6,137,-34,37,-10],[868,895,555,869,536,535,23]),
  (scl [21,-52,20,17,-6,138,137,133,-34,-33,-10],[596,295,234,533,258,458,454,312,19,868,540,425,1062,1063,24,541,1011]),
  (scl [135,-131,136,-10],[229,1052,1041,983,1040,895,555,291,264,263,943,21,454,458,292,533,383,18,1056,22,502,1058,31,63,64,71,69,67,68,70,15,447,1059,20,235,657,1061,25,596,1064,242,893,527,534,529,530,425,24,869,531,532,23]),
  (scl [-132,-131,-135],[65,187,136,921]),
  (scl [-131,136,-10],[229,433,328,264,263,1065,1066,18,240,892,22,916,76,147,993,15]),
  (scl [-21,69,134,-2,136,-10],[1025,1067,17,686,287,22,453,581,462,1040,291,357,424,665,1054,20]),
  (scl [-26,17,21,133,-2,22,19,-35,-14],[687,327,305,664,507,19]),
  (scl [-135,128,136,-10],[229,228,1025,1067,17,287,22,663,433,328,14,461,460,327,263,264,993,15,453,581,718,702,462,305,232,18,1040,291,154,158,167,1027,381,27,709,1068,719,1069,20,308,348,19]),
  (scl [128,136,-10],[1025,228,229,931,1067,17,287,22,718,702,305,232,18,289,1041,983,663,433,328,264,263,993,14,15,701,694,1070,21,294,685,695,697,28,696,806,1055,770,156,916]),
  (scl [-66,-129,136,-10],[1025,1067,17,287,22,1071,232,18,40,916,1041,289,983,36,21,294,770,806,863,425,1040,462,35,453,581,291,292,20,258,312,381,34,42,718,702,305,603,712,716,27,691,256,19]),
  (scl [-67,62,-84,64,141,-10],[604,706,27]),
  (scl [-16,-129,136,-10],[1025,1067,17,287,22,1071,232,18,40,916,1041,289,983,36,21,294,770,425,806,772,1040,462,35,453,581,291,292,20,376,41,349,561,710,713,714,838,26]),
  (scl [21,-129,136,-10],[1025,1074,1041,1067,17,289,983,232,18,1071,36,21,258,312,34,287,22,718,702,305,719,19]),
  (scl [-129,136,-10],[1025,931,1071,1067,17,287,22,453,581,462,232,18,289,1041,983,1040,291,40,42,36,35,916,21,381,292,294,20,770,711,806,425,863,1072,1073,1075,841,715,27,28,709]),
  (scl [136,-10],[1025,229,264,263,1067,17,232,287,289,18,22,305,453,702,718,1071,1076,15,234,513,1039,448,242,237,312,294,19,837,87,906]),
  (scl [-35,139,141,-6],[912,916]),
  (scl [-33,-14,21,-6,-10],[433,328,993,1077,232,18,89,86,243,581,719,234,1040,291,312,316,292,258,269,295,20,19,657]),
  (scl [-14,21,-6,-10],[243,581,719,433,328,993,234,1077,1040,291,232,268,289,18,86,89,92,1079,21,296,798,676,277,265,19,308,664,20]),
  (scl [-30,-15,134,28,-10],[1040,291,317,459,763,20]),
  (scl [33,30,32,-15,135],[251,21]),
  (scl [21,-6,-10],[1025,433,328,993,234,1077,1040,291,243,719,581,1080,17,73,74,80,66,78,79,75,18,892,641,336,25,596,642,1081,943,1082,312,454,458,292,533,383,257,295,19,20,737,868,638,540,422,425,24,591,1011]),
  (scl [-15,-71,-128,-136],[1025,232,892,641,373,17,25,80]),
  (scl [-48,-52,-6,-10],[1025,433,328,993,1077,1083,242,1084,18,66,17,595,596,593,451,96,527,895,555,869,589,23]),
  (scl [-49,-52,-6,-10],[1025,433,328,993,1077,1083,242,1084,18,66,17,595,596,593,451,96,527,895,555,442,592,23]),
  (scl [-52,-6,-10],[1025,1083,242,433,328,993,1077,1084,18,66,17,451,425,594,593,590,97,96,527,895,555,596,595,1085,1086,24,450,591,23])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC7 : List Step := [
  (scl [-6,-10],[1025,1077,433,328,993,1083,242,1084,18,447,66,99,98,17,867,1087,25,381,582,380,27]),
  (scl [-28,20,19,69,-71,-53,-10],[1025,229,228,931,663,433,328,1077,263,264,1088,15,892,18,37,14,342,717,554,327,137,17,155,309,378,19,673,672,671,28]),
  (scl [-32,25,19,69,-71,-53,-10],[1025,229,228,931,663,433,328,1077,263,264,1088,15,892,18,37,14,342,717,554,327,137,17,159,155,1040,291,296,798,1089,20,664,19,673,669,672,671,28]),
  (scl [25,19,69,-71,-53,-10],[229,1025,263,264,1088,15,1077,892,18,137,17,289,268,164,159,1040,291,1090,21,943,292,290,20]),
  (scl [19,69,-71,-53,-10],[229,228,663,433,328,1077,263,264,1088,15,892,18,37,14,342,717,554,327,155,1091,308,348,657,19]),
  (scl [-19,-132,-10],[229,1025,263,264,1088,15,1077,137,17,289,164,159,1040,291,282,559,676,275,943,20]),
  (scl [32,28,25,-132,-10],[229,1025,263,264,1088,15,1077,137,17,289,268,164,159,1040,291,21,943,292,20]),
  (scl [28,25,-69,-71,-132,-10],[229,1025,554,527,1093,263,264,1088,15,1077,137,17,159,1040,663,433,328,291,1094,296,798,352,20,963,664]),
  (scl [-28,-69,21,17,22,-132,-10],[228,229,1025,1093,263,264,1088,15,1077,137,17,289,268,663,433,328,37,14,327,164,155,309,758,290,19,21,352]),
  (scl [-71,-53,-10],[229,228,892,18,1093,663,433,328,1077,263,264,1088,15,37,14,327,155,554,717,342,1092,1096,1095,308,348,657,19]),
  (scl [84,-25,-132,-10],[228,229,1025,263,264,1088,15,1077,137,17,658,657,348,308,1093,663,433,328,37,14,327,155,653,357,19]),
  (scl [-25,-53,-10],[228,229,1025,931,263,264,1088,15,1077,892,18,137,17,663,433,328,37,14,707,171,381,705,1098,863,1073,693,27,709,708,28]),
  (scl [-53,-10],[229,228,1025,931,263,264,1088,15,1077,1040,663,433,328,291,892,18,37,137,155,159,14,17,327,686,1093,1097,581,1099,1094,296,798,637,674,675,20,424,653,664,19,352,669,666,667,668,28]),
  (scl [-18,27,-132,25,-10],[228,229,1025,263,264,1088,15,1077,137,17,663,433,328,37,14,170,159,1100,1040,291,660,25,867,670,581,20]),
  (scl [22,20,84,-132,25,-10],[1025,229,228,663,433,328,1077,263,264,1088,15,37,14,357,653,137,17,289,268,327,1093,164,159,155,1040,291,1055,21,296,1101,19,309,664,20]),
  (scl [-22,-132,25,-10],[229,1025,263,264,1088,15,1077,137,17,276,675,1094]),
  (scl [-20,134,25,-10],[1040,291,274,284,758,20]),
  (scl [-132,25,-10],[229,1025,1100,263,264,1088,15,1077,137,159,170,17,1103,1104,1102,659,703,25]),
  (scl [25,-10],[229,1025,1100,263,264,1088,15,1077,1040,291,1105,18,232,641,336,17,150,145,146,25,373,581,1081,1082,943,292,20]),
  (scl [-15,-10],[229,1025,228,1106,559,449,317,263,264,1088,15,1077,1040,663,895,555,433,328,232,336,17,32,146,148,149,14,1082,643,656,700,809,454,458,383,422,425,737,24,591,23,655,649,650,651,653,654,652,10]),
  (scl [-10],[229,1025,263,264,1077,1088,15,1100,1106,1107,18,137,170,1098,17,659,703,25]),
  (scl [-129,-132,-25],[1108,230,1025,228,931,285,16,559,449,317,29,123,117,122,126,124,983,1041,17,21,287,22,916,294,784,480,781,711,790,782,780,770,783,497,806,14,687,705,700,685,896,785,704,28,712,691,655,689,23]),
  (scl [-14,136,-132,-25],[1108,230,229,1109,285,16,314,271,287,15,22,344,395,993,58,57,1078]),
  (scl [-9,-33,133,136,-25],[657,559,348,308,456,457,491,22,464,499,19]),
  (scl [4,-6,128],[993,344]),
  (scl [136,-132,-25],[1108,230,1025,229,1109,285,16,317,314,983,1041,1110,17,1066,50,185,21,1111,15,395,1112]),
  (scl [-132,-25],[1108,230,1025,229,285,16,314,1109,1113,56,188,17,271,15,395,1112]),
  (scl [-128,-25],[1108,230,1025,1114,18,232,17,892,240,285,16,52,51,916,22])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC8 : List Step := [
  (scl [-6,128],[395,1112]),
  (scl [-25],[230,1108,1025,229,285,314,16,1114,18,231,232,240,892,17,1115,1116,15,118,119,22,916]),
  (scl [3,-33,-8,-53,-35,128,4],[228,390,511,14,512,792,809]),
  (scl [-61,-28,-19,-3,-33,-8],[479,475,477,481,482,478,9]),
  (scl [-8,134,141,140,135,-53,-35,136,128,4],[1117,381,462,1041,983,467,762,21,253,376,1118,466,470,472,480,20,471,469,474,1119,484,26,473,486,27]),
  (scl [-33,-9,138,133,134,141,-53,-35,128,4],[228,1117,492,457,456,389,388,299,768,381,462,305,253,312,454,458,382,480,14,460,461,27,833,19,463,357,20,498,500,501,24]),
  (scl [-21,-30,-9,134,-35],[1117,311,299,462,463,465,20]),
  (scl [-53,-35,-131,-130,136,128,4,6],[229,1117,462,305,1041,983,892,18,1066,117,191,192,186,185,189,1120,15,299,389,456,457,492,1121,21,310,311,1122,19,276,279,20]),
  (scl [-139,-131,-130,136,6],[229,1041,983,190,119,197,18,231,383,15,21,762]),
  (scl [-35,-131,-130,136,128,4,6],[1124,1123,916]),
  (scl [53,-33,-8,133,134,-34,139,136,128,4],[228,1117,312,253,487,485,390,313,307,306,502,490,489,25,917,14,466,20,276,488,19]),
  (scl [-28,-47,-2,-33,-8,133,-34],[312,487,485,313,307,306,276,505,19,357]),
  (scl [-131,-130,136,128,4,6],[229,228,1117,1041,983,1124,1125,22,240,489,490,491,18,1066,117,186,185,189,15,306,307,313,390,485,487,762,21,253,312,454,458,1126,768,382,480,511,14,24,1127,20,279,315,19]),
  (scl [-53,19,-33,-8,-35,128,4],[1118,480]),
  (scl [-2,19,-8,-35],[792,809]),
  (scl [19,100,-33,-8,-35,-132,-130,128,4],[228,1117,312,253,467,390,313,307,306,462,305,1129,916,207,203,1130,14,466,20,276,510,19]),
  (scl [-33,-8,-35,-14,-130,128,4],[1117,467,462,232,18,253,294,756,1131,275,281,20,207,206,916,1118,790,782,783,795,786,787,788,789,791,23]),
  (scl [3,64,141,-8,-35,-14,128,4],[228,390,511,14,864,707,461,27]),
  (scl [-8,-14,-130,136,128,4],[1117,287,22,462,232,18,289,1041,983,467,1132,21,211,204,210,916,381,1133,466,767,20,479,766]),
  (scl [-3,-83,-53,137,-35,-14],[783,782,790,795,786,787,788,789,791,23]),
  (scl [-130,136,128,4,6],[1025,229,228,1117,931,1041,983,1128,17,232,271,287,289,18,22,462,1134,15,122,121,126,124,21,916,253,294,781,770,806,1135,14,898,685,687,804,508,771,773,20,774,775,776,777,778,28]),
  (scl [-83,-33,-53,-2,-35,-11],[293,685,849,508,507,506,831,2,773]),
  (scl [-53,-2,-35,-129,-11,31,32],[1025,461,460,327,293,282,305,288,381,892,898,18,17,1066,141,134,21,27,312,832,833,1137,805,850,506,830,19,357]),
  (scl [-33,-139,-2,-35,-129,-11,31],[1025,293,282,383,18,140,156,17,843,859,280,294,827,828,773,1069,685,2,357]),
  (scl [-135,-139,-129],[1025,166,147,18,17,232]),
  (scl [-2,-35,-129,-11,31,32],[288,1138,916,1139,21,1140]),
  (scl [-139,-3,-26,20,-129,-11,31,32],[1025,731,729,282,288,1140,21,312,383,858,18,844,140,156,19,17,280]),
  (scl [21,23,22,133,17,16,19,20,-11],[844,19])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC9 : List Step := [
  (scl [-35,-129,-11,31,32,128,4],[228,1025,847,385,288,305,293,282,613,1141,14,729,731,795,1142,916,892,520,480,18,21,136,165,154,17,843,280,664,372,479,856,1143,857,845,846,23,853,854,852,855,12]),
  (scl [-3,20,22,-33,133,19,-11],[312,729,731,858,1143]),
  (scl [136,128,4,6],[230,1108,1025,1117,228,983,1041,1136,16,921,288,385,1144,22,240,287,489,490,826,18,17,140,1066,134,135,21,253,312,273,20,276,758,1145,14,327,917,345,825,1143,357]),
  (scl [-84,53,-14,139],[659,703,25]),
  (scl [-23,-14,134,-2,135,-11],[1117,268,288,286,309,312,664,861,21,862,296,20]),
  (scl [-20,-14,134,135,30],[1117,268,274,283,284,758,798,20,21,253]),
  (scl [-33,26,24,28,134],[1117,253,316,20]),
  (scl [-22,-51,-14,134,-2,135,30],[1117,268,276,279,280,1150,21,296,801,20]),
  (scl [-27,135,30],[296,943]),
  (scl [-24,22,20,23,21,-14,133,16,-11],[351,281,1143]),
  (scl [-29,22,-51,20,23,21,133,-2,-11],[327,644,640,1143,808]),
  (scl [-26,22,20,23,18,21,-14,133,-2],[327,282,859,19]),
  (scl [-51,21,-14,134,133,-2,135,-11],[1117,288,1149,1148,844,327,1152,1151,1153,1154,1155,20,275,345,19]),
  (scl [-28,19,20,23,18,21,133,-2],[327,276,345,19]),
  (scl [22,19,20,23,21,-14,134,133,-2,27,-11],[1117,844,1157,327,1153,1155,19,20,644]),
  (scl [-132,-2,135,-129,-11,-136],[1025,1117,288,1152,137,155,159,170,17,268,898,1147,357,844,1148,1149,1156,25,550,808,1157,1158,279,280,20,1150,800,21]),
  (scl [26,-22,28,-52,134,-15,-2,135,30],[1117,279,1152,20,1150,800,251,21]),
  (scl [-22,28,-52,134,-15,-2,135,-11],[288,1160,392,254,884,21]),
  (scl [-26,22,19,23,133,-15,-2,-11],[327,284,613,890,807,1143,830,357]),
  (scl [-33,26,28,134,-11],[273,1150]),
  (scl [28,-52,134,133,-15,-2,135,-11],[1117,550,808,883,861,327,288,1152,1161,1162,1163,1082,798,816,357,844,19,351,644,20]),
  (scl [-2,135,-129,-11,-136],[1025,288,327,1159,18,232,892,641,17,150,143,145,25,883,550,861,808,1164,276,758,345,1143,357,896,816,891,1082,773,827,805,850]),
  (scl [-131,-28,-3,135,-129,-11,-136],[479,758,276,288,137,143,18,362,813,1145,1082]),
  (scl [-28,-3,135,-129,-11,-136],[1025,731,729,288,276,309,758,1166,17,232,268,275,18,155,1143,1145,817,21]),
  (scl [-23,134,-14,28,24,27],[1117,286,664,20]),
  (scl [19,23,20,133,-14,22,-3,135,-11],[268,731,729,288,1145,1143,21,817]),
  (scl [-14,22,-3,135,-129,-11,-136],[1167,466,288,1152,232,268,18,155,159,1149,1168,1169,282,797,1163,21]),
  (scl [-19,-15,134,28,24,27],[1117,282,354,20])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC10 : List Step := [
  (scl [26,-15,134,133,22,28,-3,135,-11],[1117,288,1152,466,1171,731,729,1163,20,1082,286,332,815,1143]),
  (scl [22,-3,135,-129,-11,-136],[1025,1167,731,729,466,288,1152,1170,17,137,143,145,18,1171,1172,284,254,331,1082,1143,815]),
  (scl [-131,-84,28,24,135,30,-129,-136],[137,145,18,816,1082,254,1150]),
  (scl [135,130,-136,128,4],[1108,230,228,1025,16,385,288,921,1165,14,466,1167,1173,799,1174,17,232,268,280,674,18,21,159,1150]),
  (scl [-135,-129,-136],[1025,164,146,18,17,232]),
  (scl [130,-136,128,4],[921,1175,1176]),
  (scl [-135,-136,-130],[1025,196,209,17,18,232]),
  (scl [-32,23,-3,18,17,16,20,133,-14],[797,674,817,799,19]),
  (scl [-3,28,-8,133,134,137,-14,135],[313,307,306,289,1149,1152,268,466,795,794,793,1168,1179,21,1150,796,819,282,613,280,820,19,821,818,23]),
  (scl [-84,63,65,141,139,-14],[1147,863,381,27]),
  (scl [22,24,21,-2,28,-8,133,134,-14,135],[289,1152,1168,313,307,306,1149,268,1155,19,1150,802,21]),
  (scl [24,21,-2,28,-8,133,134,139,-14,135],[1117,289,1152,268,1182,280,1151,20,1150,21,802,800,810,25]),
  (scl [28,-8,133,134,141,137,139,-14,135,128,4],[228,390,313,307,306,289,1149,268,1180,511,14,864,707,1181,357,1183,279,281,824,19,21,312]),
  (scl [-3,-28,20,-8,133,-14,135],[306,276,307,313,309,275,19,289,268,479,1179,21,510,476,812,852,855,483,11,481]),
  (scl [-14,128,4,6],[229,228,1146,1177,1178,232,271,289,18,123,214,213,215,205,202,15,1149,306,307,313,390,1184,276,309,275,19,1185,511,14,864,707,357,1181]),
  (scl [-2,-21,-8,-15,134,138,135],[1117,315,762,1152,764,357,816,1082,253,454,383,254,829,737,720,20,482,811,504,24]),
  (scl [-21,101,-8,-15,134,138,135,128,4],[228,1117,762,1152,364,315,1187,14,815,1082,253,254,20,479,476,855]),
  (scl [2,3,4,128,5],[228,14]),
  (scl [8,9,6,129],[229,15]),
  (scl [130,11],[1108,230,16]),
  (scl [131,14],[1025,17]),
  (scl [26,28,27,29,134,24],[1117,20]),
  (scl [68,67,66,70,69],[931,28]),
  (scl [-70,-15],[1108,355]),
  (scl [-28,21,18,17,16,-15,133],[276,309,758,362,19]),
  (scl [-33,24,28,-15,134],[254,1150]),
  (scl [-3,21,-8,-15,133,134,135],[306,307,313,1196,762,1152,466,1171,1197,1082,816,823,799,19,798]),
  (scl [-32,-2,21,-52,-8,-15,133,134,135],[306,307,313,1196,762,798,802,823,19,822,1160])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC11 : List Step := [
  (scl [128,4,6],[1146,1177,1178,1186,1192,188,118,198,195,194,199,18,231,364,892,641,1190,25,306,307,313,762,814,1188,1196,1198,1189,1199,1082,312,383,254,1197,761,1160,361,19]),
  (scl [-130,-136,-128],[56,51,18,1192,232]),
  (scl [-129,-136,-128],[37,32,18,1192,232]),
  (scl [-136,-128,6],[1201,907,1191,300,1190,1202]),
  (scl [-16,-84,54,56,-33,140,-35,-14],[294,349,710,714,838,839,840,26]),
  (scl [-14,-11,-129,136,-128],[288,1041,983,232,287,18,22,40,42,36,34,41,305,293,916,21,282,280,664,376,294,772,897,770,806,842,844,1204,19,754,691,1181,755]),
  (scl [-131,-129,136,-128],[31,33,18,240,892,22,916]),
  (scl [-129,-128,136],[1206,1192,232,1205,18,1191,29]),
  (scl [-14,-128,6],[1203,1207,1041,983,232,271,287,289,18,1190,22,907,305,455,468,467,55,53,54,57,25,21,294,770,806,692,511,466,1185,1150]),
  (scl [130,129,6],[907,1191,1190,300]),
  (scl [-128,6],[1203,1207,1208,1192,1209,50,1124,18,240,892,22,916]),
  (scl [-24,23,133,-35,-9],[492,305,457,456,389,279,463,19]),
  (scl [-33,-35,-9,-4],[492,305,386,1191,271,1192,231,18,185,186,457,456,389,299,312,497,1211,1150,276,19,493,494,495,496,498,13]),
  (scl [-9,136,-4],[1041,983,386,1191,231,271,299,389,456,457,491,18,1192,22,1066,186,185,305,462,492,1212,21,310,311,1122,1211,19,1193,276]),
  (scl [-131,-35,-129,-130],[119,117,916,18,892]),
  (scl [-35,-129,31,32,-4],[386,1191,1214,1192,232,289,18,126,122,916,21,294,497,780]),
  (scl [136,6],[1210,1200,386,1191,363,983,1041,1213,1190,1215,22,240,287,18,1192,117]),
  (scl [-129,-136,-130],[118,123,1192,18,232]),
  (scl [128,6],[1200,363,386,1191,1216,1217,1190,231,271,18,1192,188]),
  (scl [6],[1210,1218]),
  (scl [-16],[1219,234]),
  (scl [128],[1219,1116]),
  (scl [-47,50,44,41,36,-17,-33,39,-15,137,-11],[1219,408,409,847,548,887,23]),
  (scl [50,44,41,36,-17,-33,39,-15,138,137,-11],[1219,383,737,458,454,847,409,408,1222,24,869,885,23]),
  (scl [-33,21,-52,-15,134,133,138,137,-11],[1220,1219,550,353,1195,312,295,383,254,270,761,1163,1143,366,372,576,886,1223,405,888,889,1194]),
  (scl [-131,-136],[1221,1220,1219,1201,1191,288,80,75,66,78,79,73,74,1152,18,892,641,1084,25,242,844,1224,1082,798,278,319,249,1196,1143,279,320,884,1193]),
  (scl [-23,-136],[1221,1219,1201,1191,288,1225,1192,232,18,92,1152,89,309,266,1168]),
  (scl [-40,-32,-136],[1220,1221,1219,1225,1192,1201,1191,278,870,232,18,89,288,92,1149,86,277,1226,1143,242,590,674,806,727,97,869,866,882,24])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC12 : List Step := [
  (scl [-53,-71,-136],[1221,1219,1225,1192,232,18,99,447,381,582,380,27]),
  (scl [-32,-136],[1221,1220,1219,1226,1225,1192,232,18,89,1201,1191,288,92,1149,98,96,86,847,278,870,277,1143,242,865,878,879,881,867,1227,1228,25,550,877,880,23]),
  (scl [-52,-136],[1221,1220,1219,1225,1192,268,232,18,92,1201,1191,288,1229,21,295,1226,270,89,1149,298,86,387,242,19,235,372,366,873,458,454,97,96,847,550,659,874,871,806,405,24,869,872,757,23]),
  (scl [-48,-136],[1221,1220,1219,1230,1225,1192,268,232,18,92,1201,1191,288,1229,21,295,1226,270,89,1149,298,86,387,242,19,235,98,768,760,25]),
  (scl [50,-136],[1220,1221,1219,1231,1225,1192,268,232,18,92,1201,1191,288,1229,21,295,1226,270,89,1149,298,86,387,242,19,873,458,454,97,409,24,848,806]),
  (scl [-136],[1221,1220,1219,1201,1191,288,1225,1192,232,268,18,447,92,86,89,99,98,1149,1226,1229,21,387,298,295,270,242,19,1230,1232,405,875,876,25,381,515,27]),
  (scl [-32],[1233,983]),
  (scl [-31],[1233,1041]),
  (scl [-14,-47,-50,-11],[1233,1219,1221,1220,288,232,287,806,18,447,22,834,848,863,1039,305,304,836,453,542,618,298,294,242,837,27,87,104,19,1147,690,691,835,8]),
  (scl [-53,-17,-42,-131,30],[1221,1235,1234,1233,1219,892,18,71,1066,912,21,22,516]),
  (scl [-33,-17,-42,-131,-11],[1235,1221,1233,1219,288,1237,383,18,71,69,1078,22,502,543,25]),
  (scl [-135,-131],[1233,1219,1221,76,77,1066,1078,18,22,240]),
  (scl [-131,-50,-11],[1234,1235,1221,1233,1220,1219,288,1239,21,312,387,298,295,383,270,242,18,63,71,69,1078,22,303,19,405,1238]),
  (scl [-50,-11],[1233,1219,1221,288,1240,1192,232,287,1236,18,22,1039,455,468,513,294,837,770,906,25,104]),
  (scl [-14,-11],[1233,1219,1221,1241,288,232,287,18,22,1039,513,294,837,906,104,916,692,770,806]),
  (scl [-53,-11],[1233,1221,1220,1234,1235,1219,1242,1192,288,1239,21,295,312,270,383,18,63,298,387,242,71,69,1078,22,303,19,1238,64,489,1163,372,366,67,847,520,517,518,521,519,23]),
  (scl [-40,138,-11],[1234,1235,288,1242,1192,1239,21,458,454,1241,869,548,549,24]),
  (scl [-38,138,-11],[1233,1221,1234,1235,1220,1219,288,1242,1192,1239,21,295,312,270,383,18,63,298,387,242,71,69,1078,22,303,19,64,489,1163,458,454,1241,751,757,552,24]),
  (scl [138,-11],[1233,1221,1220,1234,1235,1219,288,1242,1192,1239,21,295,312,270,383,18,63,298,387,242,71,69,1078,22,303,19,502,1243,25,544,550,1238,64,489,1163,372,366,67,458,454,1241,847,1244,1245,23,545,547,546,24]),
  (scl [-11],[1234,1235,1221,288,1242,1192,1239,21,383,18,1246,68]),
  (scl [130],[1247,1191]),
  (scl [-132],[1221,1248,1219,1233,50,58,57,1192,1078,287,22]),
  (scl [15],[1249,18]),
  (scl [-14],[1250,232]),
  (scl [-34],[1250,240]),
  (scl [-53],[1250,892]),
  (scl [131],[1251,1192]),
  (scl [35],[1252,1233,22])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC13 : List Step := [
  (scl [139],[1253,1255,916]),
  ([],[1256,1254,1221,1248,52])
]
noncomputable def traceTable : List Step := [traceTableC0,traceTableC1,traceTableC2,traceTableC3,traceTableC4,traceTableC5,traceTableC6,traceTableC7,traceTableC8,traceTableC9,traceTableC10,traceTableC11,traceTableC12,traceTableC13].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC0 : conflictTableC0.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC1 : conflictTableC1.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC2 : conflictTableC2.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC3 : conflictTableC3.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC4 : conflictTableC4.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC5 : conflictTableC5.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC6 : conflictTableC6.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC7 : conflictTableC7.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC8 : conflictTableC8.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC9 : conflictTableC9.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC10 : conflictTableC10.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC11 : conflictTableC11.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC12 : conflictTableC12.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC13 : conflictTableC13.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC14 : conflictTableC14.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC15 : conflictTableC15.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC16 : conflictTableC16.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC17 : conflictTableC17.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC18 : conflictTableC18.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC19 : conflictTableC19.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC20 : conflictTableC20.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC21 : conflictTableC21.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC22 : conflictTableC22.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC23 : conflictTableC23.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC24 : conflictTableC24.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC25 : conflictTableC25.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC26 : conflictTableC26.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC27 : conflictTableC27.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC28 : conflictTableC28.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC29 : conflictTableC29.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC30 : conflictTableC30.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC31 : conflictTableC31.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC32 : conflictTableC32.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC33 : conflictTableC33.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC34 : conflictTableC34.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC35 : conflictTableC35.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC36 : conflictTableC36.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC37 : conflictTableC37.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC38 : conflictTableC38.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC39 : conflictTableC39.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC40 : conflictTableC40.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC41 : conflictTableC41.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem allConflicts : ∀ row ∈ conflictTable, certifyRow rows 127 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC0 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC1 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC2 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC3 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC4 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC5 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC6 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC7 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC8 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC9 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC10 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC11 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC12 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC13 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC14 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC15 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC16 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC17 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC18 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC19 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC20 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC21 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC22 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC23 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC24 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC25 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC26 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC27 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC28 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC29 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC30 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC31 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC32 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC33 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC34 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC35 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC36 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC37 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC38 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC39 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC40 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC41 row hrow)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem replayOK : replay (initial .empty 1 (clauses baseTable conflictTable)) ((clauses baseTable conflictTable).length+1) traceTable = true := by decide +kernel
theorem noModel (x : Row 7) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 127 x b) c) : False :=
  no_model rows 127 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K8L000
namespace FLTrial.K8L000
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 8) rows 127 s)
noncomputable def source0 : List Source := [
  .ray [0,1,2,4,5,6,7,8] [⟨71,-1⟩,⟨81,-1⟩,⟨80,-1⟩,⟨79,-1⟩,⟨78,-1⟩,⟨77,-1⟩],
  .ray [0,2,3,4,5,6,7,8] [⟨83,-1⟩,⟨84,-2⟩,⟨85,-1⟩,⟨86,-2⟩,⟨87,-1⟩,⟨88,-2⟩],
  .ray [0,1,2,4,5,6,7,9] [⟨71,-1⟩,⟨81,-1⟩,⟨80,-1⟩,⟨79,-1⟩,⟨78,-1⟩,⟨89,-1⟩],
  .ray [0,1,2,4,5,6,8,9] [⟨71,-1⟩,⟨81,-1⟩,⟨80,-1⟩,⟨79,-1⟩,⟨90,-1⟩,⟨89,-1⟩],
  .ray [0,1,2,5,6,7,8,9] [⟨71,-1⟩,⟨92,-1⟩,⟨93,-1⟩,⟨91,-1⟩,⟨90,-1⟩,⟨89,-1⟩],
  .ray [0,1,3,5,6,7,8,9] [⟨82,-1⟩,⟨92,-1⟩,⟨93,-1⟩,⟨91,-1⟩,⟨90,-1⟩,⟨89,-1⟩],
  .ray [0,2,3,4,5,7,8,9] [⟨83,-1⟩,⟨84,-2⟩,⟨85,-1⟩,⟨97,-1⟩,⟨96,-2⟩,⟨95,-1⟩],
  .ray [0,2,3,4,6,7,8,9] [⟨83,-1⟩,⟨84,-2⟩,⟨98,-2⟩,⟨97,-1⟩,⟨96,-2⟩,⟨95,-1⟩],
  .ray [0,3,4,5,6,7,8,9] [⟨100,-1⟩,⟨101,-1⟩,⟨102,-3⟩,⟨103,-1⟩,⟨104,-1⟩,⟨105,-3⟩],
  .ray [0,2,3,4,5,7,8,10] [⟨83,-1⟩,⟨84,-2⟩,⟨85,-1⟩,⟨97,-1⟩,⟨96,-2⟩,⟨112,-2⟩],
  .ray [0,3,4,5,6,7,8,10] [⟨100,-1⟩,⟨101,-1⟩,⟨102,-3⟩,⟨103,-1⟩,⟨104,-1⟩,⟨117,-1⟩],
  .ray [0,3,4,5,6,7,9,10] [⟨100,-1⟩,⟨101,-1⟩,⟨102,-3⟩,⟨103,-1⟩,⟨118,-3⟩,⟨117,-1⟩],
  .ray [0,4,5,6,7,8,9,10] [⟨122,-1⟩,⟨123,-2⟩,⟨124,-1⟩,⟨125,-4⟩,⟨126,-1⟩,⟨127,-2⟩],
  .fresh 0 [⟨1,1⟩,⟨2,1⟩,⟨3,1⟩,⟨4,1⟩,⟨5,1⟩],
  .fresh 1 [⟨6,1⟩,⟨7,1⟩,⟨8,1⟩,⟨9,1⟩],
  .fresh 2 [⟨10,1⟩,⟨11,1⟩,⟨12,1⟩]
]
set_option maxHeartbeats 0 in
theorem oksource0 : source0.all checkSource = true := by decide +kernel
noncomputable def source1 : List Source := [
  .fresh 3 [⟨13,1⟩,⟨14,1⟩],
  .fresh 4 [⟨15,1⟩],
  .fresh 5 [⟨16,1⟩,⟨17,1⟩,⟨18,1⟩,⟨19,1⟩,⟨20,-1⟩,⟨21,-1⟩,⟨22,-1⟩,⟨23,-1⟩],
  .fresh 6 [⟨24,1⟩,⟨25,1⟩,⟨26,1⟩,⟨27,-1⟩,⟨28,-1⟩,⟨29,-1⟩],
  .fresh 7 [⟨30,1⟩,⟨31,1⟩,⟨32,-1⟩,⟨33,-1⟩],
  .fresh 8 [⟨34,1⟩,⟨35,-1⟩],
  .fresh 9 [⟨36,1⟩,⟨37,1⟩,⟨38,1⟩,⟨39,-1⟩,⟨40,-1⟩,⟨41,-1⟩,⟨42,-1⟩,⟨43,-1⟩,⟨44,-1⟩],
  .fresh 10 [⟨45,1⟩,⟨46,1⟩,⟨47,-1⟩,⟨48,-1⟩,⟨49,-1⟩,⟨50,-1⟩],
  .fresh 11 [⟨51,1⟩,⟨52,-1⟩,⟨53,-1⟩],
  .fresh 12 [⟨54,1⟩,⟨55,1⟩,⟨56,-1⟩,⟨57,-1⟩,⟨58,-1⟩,⟨59,-1⟩,⟨60,-1⟩,⟨61,-1⟩],
  .fresh 13 [⟨62,1⟩,⟨63,-1⟩,⟨64,-1⟩,⟨65,-1⟩],
  .fresh 14 [⟨66,1⟩,⟨67,-1⟩,⟨68,-1⟩,⟨69,-1⟩,⟨70,-1⟩],
  .capacity [0,1,2,4],
  .capacity [0,1,2,11],
  .capacity [0,1,3,4],
  .capacity [0,1,3,8]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .capacity [0,1,3,11],
  .capacity [0,1,4,5],
  .capacity [0,1,4,6],
  .capacity [0,1,4,7],
  .capacity [0,1,4,8],
  .capacity [0,1,4,9],
  .capacity [0,1,4,10],
  .capacity [0,1,4,11],
  .capacity [0,1,4,12],
  .capacity [0,1,4,13],
  .capacity [0,1,4,14],
  .capacity [0,1,5,11],
  .capacity [0,1,7,8],
  .capacity [0,1,8,11],
  .capacity [0,1,10,11],
  .capacity [0,1,11,13]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .capacity [0,1,11,14],
  .capacity [0,2,3,4],
  .capacity [0,2,3,8],
  .capacity [0,2,3,11],
  .capacity [0,2,4,5],
  .capacity [0,2,4,6],
  .capacity [0,2,4,7],
  .capacity [0,2,4,8],
  .capacity [0,2,4,11],
  .capacity [0,2,4,13],
  .capacity [0,2,6,11],
  .capacity [0,2,7,8],
  .capacity [0,2,8,11],
  .capacity [0,2,11,14],
  .capacity [0,3,4,5],
  .capacity [0,3,4,6]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [0,3,4,7],
  .capacity [0,3,4,8],
  .capacity [0,3,4,9],
  .capacity [0,3,4,10],
  .capacity [0,3,4,11],
  .capacity [0,3,4,12],
  .capacity [0,3,4,13],
  .capacity [0,3,4,14],
  .capacity [0,3,5,8],
  .capacity [0,3,6,8],
  .capacity [0,3,7,8],
  .capacity [0,3,7,11],
  .capacity [0,3,7,13],
  .capacity [0,3,8,9],
  .capacity [0,3,8,10],
  .capacity [0,3,8,11]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List Source := [
  .capacity [0,3,8,14],
  .capacity [0,3,9,11],
  .capacity [0,3,10,11],
  .capacity [0,3,11,12],
  .capacity [0,3,11,14],
  .capacity [0,4,5,8],
  .capacity [0,4,5,13],
  .capacity [0,4,6,7],
  .capacity [0,4,6,8],
  .capacity [0,4,6,11],
  .capacity [0,4,6,13],
  .capacity [0,4,7,8],
  .capacity [0,4,7,11],
  .capacity [0,4,7,13],
  .capacity [0,4,7,14],
  .capacity [0,4,8,9]
]
set_option maxHeartbeats 0 in
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def source6 : List Source := [
  .capacity [0,4,8,10],
  .capacity [0,4,8,11],
  .capacity [0,4,8,13],
  .capacity [0,4,8,14],
  .capacity [0,4,9,11],
  .capacity [0,4,10,11],
  .capacity [0,4,10,13],
  .capacity [0,4,11,13],
  .capacity [0,4,11,14],
  .capacity [0,4,13,14],
  .capacity [0,6,7,8],
  .capacity [0,6,8,11],
  .capacity [0,7,8,9],
  .capacity [0,7,8,11],
  .capacity [0,7,8,14],
  .capacity [0,8,10,11]
]
set_option maxHeartbeats 0 in
theorem oksource6 : source6.all checkSource = true := by decide +kernel
noncomputable def source7 : List Source := [
  .capacity [0,8,11,14],
  .capacity [0,9,10,11],
  .capacity [0,10,11,14],
  .capacity [0,11,13,14],
  .capacity [1,2,3,4],
  .capacity [1,2,3,8],
  .capacity [1,2,3,11],
  .capacity [1,2,4,5],
  .capacity [1,2,4,6],
  .capacity [1,2,4,7],
  .capacity [1,2,4,8],
  .capacity [1,2,4,9],
  .capacity [1,2,4,10],
  .capacity [1,2,4,11],
  .capacity [1,2,4,14],
  .capacity [1,2,5,11]
]
set_option maxHeartbeats 0 in
theorem oksource7 : source7.all checkSource = true := by decide +kernel
noncomputable def source8 : List Source := [
  .capacity [1,2,6,11],
  .capacity [1,2,7,8],
  .capacity [1,2,8,11],
  .capacity [1,2,10,11],
  .capacity [1,2,11,14],
  .capacity [1,3,4,5],
  .capacity [1,3,4,6],
  .capacity [1,3,4,7],
  .capacity [1,3,4,8],
  .capacity [1,3,4,9],
  .capacity [1,3,4,10],
  .capacity [1,3,4,11],
  .capacity [1,3,4,13],
  .capacity [1,3,4,14],
  .capacity [1,3,5,8],
  .capacity [1,3,5,11]
]
set_option maxHeartbeats 0 in
theorem oksource8 : source8.all checkSource = true := by decide +kernel
noncomputable def source9 : List Source := [
  .capacity [1,3,6,8],
  .capacity [1,3,7,8],
  .capacity [1,3,7,11],
  .capacity [1,3,8,9],
  .capacity [1,3,8,10],
  .capacity [1,3,8,11],
  .capacity [1,3,8,14],
  .capacity [1,3,11,14],
  .capacity [1,4,5,6],
  .capacity [1,4,5,7],
  .capacity [1,4,5,8],
  .capacity [1,4,5,11],
  .capacity [1,4,5,14],
  .capacity [1,4,6,7],
  .capacity [1,4,6,8],
  .capacity [1,4,6,10]
]
set_option maxHeartbeats 0 in
theorem oksource9 : source9.all checkSource = true := by decide +kernel
noncomputable def source10 : List Source := [
  .capacity [1,4,6,11],
  .capacity [1,4,6,13],
  .capacity [1,4,6,14],
  .capacity [1,4,7,8],
  .capacity [1,4,7,9],
  .capacity [1,4,7,11],
  .capacity [1,4,7,13],
  .capacity [1,4,7,14],
  .capacity [1,4,8,10],
  .capacity [1,4,8,11],
  .capacity [1,4,8,13],
  .capacity [1,4,8,14],
  .capacity [1,4,11,14],
  .capacity [1,4,13,14],
  .capacity [1,5,7,8],
  .capacity [1,5,8,11]
]
set_option maxHeartbeats 0 in
theorem oksource10 : source10.all checkSource = true := by decide +kernel
noncomputable def source11 : List Source := [
  .capacity [1,5,10,11],
  .capacity [1,6,7,8],
  .capacity [1,6,8,11],
  .capacity [1,7,8,11],
  .capacity [1,7,8,14],
  .capacity [1,8,11,14],
  .capacity [1,10,11,14],
  .capacity [1,11,13,14],
  .capacity [2,3,4,5],
  .capacity [2,3,4,6],
  .capacity [2,3,4,7],
  .capacity [2,3,4,8],
  .capacity [2,3,4,10],
  .capacity [2,3,4,11],
  .capacity [2,3,4,12],
  .capacity [2,3,4,13]
]
set_option maxHeartbeats 0 in
theorem oksource11 : source11.all checkSource = true := by decide +kernel
noncomputable def source12 : List Source := [
  .capacity [2,3,4,14],
  .capacity [2,3,5,8],
  .capacity [2,3,6,8],
  .capacity [2,3,7,8],
  .capacity [2,3,7,11],
  .capacity [2,3,8,10],
  .capacity [2,3,8,11],
  .capacity [2,3,8,14],
  .capacity [2,3,11,14],
  .capacity [2,4,5,8],
  .capacity [2,4,5,11],
  .capacity [2,4,6,7],
  .capacity [2,4,6,8],
  .capacity [2,4,6,9],
  .capacity [2,4,6,11],
  .capacity [2,4,6,14]
]
set_option maxHeartbeats 0 in
theorem oksource12 : source12.all checkSource = true := by decide +kernel
noncomputable def source13 : List Source := [
  .capacity [2,4,7,8],
  .capacity [2,4,7,11],
  .capacity [2,4,7,13],
  .capacity [2,4,7,14],
  .capacity [2,4,8,9],
  .capacity [2,4,8,11],
  .capacity [2,4,8,13],
  .capacity [2,4,8,14],
  .capacity [2,4,11,14],
  .capacity [2,4,13,14],
  .capacity [2,6,8,11],
  .capacity [2,11,13,14],
  .capacity [3,4,13,14],
  .capacity [3,8,13,14],
  .capacity [3,11,13,14],
  .capacity [4,7,13,14]
]
set_option maxHeartbeats 0 in
theorem oksource13 : source13.all checkSource = true := by decide +kernel
noncomputable def source14 : List Source := [
  .capacity [4,8,13,14],
  .capacity [4,11,13,14],
  .capacity [7,8,13,14]
]
set_option maxHeartbeats 0 in
theorem oksource14 : source14.all checkSource = true := by decide +kernel
noncomputable def sources : List Source := [source0,source1,source2,source3,source4,source5,source6,source7,source8,source9,source10,source11,source12,source13,source14].flatten
theorem allSources : ∀ s ∈ sources, Source.good (k := 8) rows 127 s := by
  intro s hs
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_decide_eq_true (List.all_eq_true.mp oksource0 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource1 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource2 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource3 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource4 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource5 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource6 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource7 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource8 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource9 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource10 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource11 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource12 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource13 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource14 s hm)
noncomputable def units : List Lit := scl [-1,-7,-12]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem base_eq : baseTable = sources.map (Source.clause 127) ++ units.map (fun l => [l]) := by decide +kernel

theorem orderedBase (a : ℕ → ℕ) (ha : StrictMonoOn a (Set.Iio 8))
    (h0 : a 0 = 0) (hg : (range 8).gcd a = 1) (hl : 14 ≤ a 7)
    (hseven : 8 = 7 → ¬ SevenShape a)
    (hu : ∀ l ∈ units, TrueLit (assignment rows 127 (fun j => gap a j) (flagAssign a 8 127)) l) :
    17 ≤ (restrictedSumset ((range 8).image a)).card := by
  by_contra! hs
  refine noModel (fun j => gap a j) (fun j => gap_pos ha (by have := j.isLt; omega))
    (flagAssign a 8 127) ?_
  intro c hc
  rw [base_eq,List.mem_append,List.mem_map,List.mem_map] at hc
  rcases hc with ⟨s,hs',rfl⟩ | ⟨l,hl',rfl⟩
  · exact Source.sat (by decide) a ha h0 hg hl hs hseven rows 127 s (allSources s hs')
  · exact ⟨l,List.mem_singleton_self l,hu l hl'⟩

end FLTrial.K8L000

namespace FLTrial.K8L010
open FreimanLevCertified
open FreimanLevFastRup FreimanLevLinear
noncomputable def rowTableC0 : List (List Int) := [
  [1,0,-1,0,0,0,0],
  [1,0,-1,-1,0,0,0],
  [1,0,-1,-1,-1,0,0],
  [1,0,-1,-1,-1,-1,0],
  [1,0,-1,-1,-1,-1,-1],
  [1,0,0,-1,0,0,0],
  [1,0,0,-1,-1,0,0],
  [1,0,0,-1,-1,-1,0],
  [1,0,0,-1,-1,-1,-1],
  [1,0,0,0,-1,0,0],
  [1,0,0,0,-1,-1,0],
  [1,0,0,0,-1,-1,-1],
  [1,0,0,0,0,-1,0],
  [1,0,0,0,0,-1,-1],
  [1,0,0,0,0,0,-1],
  [1,1,0,-1,0,0,0],
  [1,1,0,-1,-1,0,0],
  [1,1,0,-1,-1,-1,0],
  [1,1,0,-1,-1,-1,-1],
  [0,-1,0,1,1,1,1]
]
noncomputable def rowTableC1 : List (List Int) := [
  [0,-1,0,1,0,0,0],
  [0,-1,0,1,1,0,0],
  [0,-1,0,1,1,1,0],
  [1,1,0,0,-1,0,0],
  [1,1,0,0,-1,-1,0],
  [1,1,0,0,-1,-1,-1],
  [0,-1,0,0,1,1,1],
  [0,-1,0,0,1,0,0],
  [0,-1,0,0,1,1,0],
  [1,1,0,0,0,-1,0],
  [1,1,0,0,0,-1,-1],
  [0,-1,0,0,0,1,1],
  [0,-1,0,0,0,1,0],
  [1,1,0,0,0,0,-1],
  [0,-1,0,0,0,0,1],
  [1,1,1,0,-1,0,0],
  [1,1,1,0,-1,-1,0],
  [1,1,1,0,-1,-1,-1],
  [0,-1,-1,0,1,1,1],
  [0,0,-1,0,1,1,1]
]
noncomputable def rowTableC2 : List (List Int) := [
  [0,-1,-1,0,1,0,0],
  [0,-1,-1,0,1,1,0],
  [0,0,-1,0,1,0,0],
  [0,0,-1,0,1,1,0],
  [1,1,1,0,0,-1,0],
  [1,1,1,0,0,-1,-1],
  [0,-1,-1,0,0,1,1],
  [0,0,-1,0,0,1,1],
  [0,-1,-1,0,0,1,0],
  [0,0,-1,0,0,1,0],
  [1,1,1,0,0,0,-1],
  [0,-1,-1,0,0,0,1],
  [0,0,-1,0,0,0,1],
  [1,1,1,1,0,-1,0],
  [1,1,1,1,0,-1,-1],
  [0,-1,-1,-1,0,1,1],
  [0,0,-1,-1,0,1,1],
  [0,0,0,-1,0,1,1],
  [0,-1,-1,-1,0,1,0],
  [0,0,-1,-1,0,1,0]
]
noncomputable def rowTableC3 : List (List Int) := [
  [0,0,0,-1,0,1,0],
  [1,1,1,1,0,0,-1],
  [0,-1,-1,-1,0,0,1],
  [0,0,-1,-1,0,0,1],
  [0,0,0,-1,0,0,1],
  [1,1,1,1,1,0,-1],
  [0,-1,-1,-1,-1,0,1],
  [0,0,-1,-1,-1,0,1],
  [0,0,0,-1,-1,0,1],
  [0,0,0,0,-1,0,1],
  [1,-1,0,0,0,0,0],
  [2,-1,-1,0,0,0,0],
  [3,-1,-1,-1,0,0,0],
  [4,-1,-1,-1,-1,0,0],
  [5,-1,-1,-1,-1,-1,0],
  [6,-1,-1,-1,-1,-1,-1],
  [7,-1,-1,-1,-1,-1,-1],
  [6,-1,-1,-1,-1,-1,0],
  [5,-1,-1,-1,-1,0,0],
  [4,-1,-1,-1,0,0,0]
]
noncomputable def rowTableC4 : List (List Int) := [
  [3,-1,-1,0,0,0,0],
  [2,-1,0,0,0,0,0],
  [1,-2,0,0,0,0,0],
  [1,-1,-1,0,0,0,0],
  [3,-2,-2,-2,0,0,0],
  [2,-1,-1,-1,-1,0,0],
  [5,-2,-2,-2,-2,-2,0],
  [3,-1,-1,-1,-1,-1,-1],
  [8,-1,-1,-1,-1,-1,-1],
  [7,-1,-1,-1,-1,-1,0],
  [6,-1,-1,-1,-1,0,0],
  [4,-1,-1,0,0,0,0],
  [5,-1,-1,-1,0,0,0],
  [3,-1,0,0,0,0,0],
  [7,-2,-2,-2,-2,-2,-2],
  [3,-1,-1,-1,-1,-1,0],
  [5,-2,-2,-2,-2,0,0],
  [2,-1,-1,-1,0,0,0],
  [3,-2,-2,0,0,0,0],
  [1,-3,0,0,0,0,0]
]
noncomputable def rowTableC5 : List (List Int) := [
  [2,-3,-3,0,0,0,0],
  [1,-1,-1,-1,0,0,0],
  [4,-3,-3,-3,-3,0,0],
  [5,-3,-3,-3,-3,-3,0],
  [2,-1,-1,-1,-1,-1,-1],
  [9,-1,-1,-1,-1,-1,-1],
  [8,-1,-1,-1,-1,-1,0],
  [4,-1,0,0,0,0,0],
  [5,-1,-1,0,0,0,0],
  [6,-1,-1,-1,0,0,0],
  [7,-1,-1,-1,-1,0,0],
  [4,-1,-1,-1,-1,-1,-1],
  [7,-2,-2,-2,-2,-2,0],
  [5,-2,-2,-2,0,0,0],
  [3,-1,-1,-1,-1,0,0],
  [3,-2,0,0,0,0,0],
  [7,-3,-3,-3,-3,-3,-3],
  [2,-1,-1,-1,-1,-1,0],
  [4,-3,-3,-3,0,0,0],
  [5,-3,-3,-3,-3,0,0]
]
noncomputable def rowTableC6 : List (List Int) := [
  [2,-3,0,0,0,0,0],
  [1,-4,0,0,0,0,0],
  [1,-2,-2,0,0,0,0],
  [3,-4,-4,-4,0,0,0],
  [1,-1,-1,-1,-1,0,0],
  [5,-4,-4,-4,-4,-4,0],
  [3,-2,-2,-2,-2,-2,-2]
]
noncomputable def rowTable : List (List Int) := [rowTableC0,rowTableC1,rowTableC2,rowTableC3,rowTableC4,rowTableC5,rowTableC6].flatten
noncomputable def rows (i : ℕ) : Row 7 := fun j => (rowTable[i-1]?.getD [])[j.val]?.getD 0
noncomputable def baseTableC0 : List Clause := [
  scl [-83,-84,-85,-86,-87,-88],
  scl [-83,-84,-85,-86,-87,-95],
  scl [-83,-84,-85,-86,-96,-95],
  scl [-83,-99,-98,-97,-96,-95],
  scl [-71,-99,-98,-97,-96,-95],
  scl [-83,-84,-85,-86,-87,-112],
  scl [-83,-84,-85,-86,-96,-112],
  scl [-83,-84,-85,-86,-113,-112],
  scl [-71,-99,-98,-97,-96,-112],
  scl [-71,-99,-98,-97,-113,-112],
  scl [-116,-72,-114,-115,-113,-112],
  scl [128,1,2,3,4,5],
  scl [130,10,11,12],
  scl [131,13,14],
  scl [132,15],
  scl [133,16,17,18,19,20,21,22,23],
  scl [134,24,25,26,27,28,29],
  scl [135,30,31,32,33],
  scl [136,34,35],
  scl [137,36,37,38,39,40,41,42,43,44]
]
noncomputable def baseTableC1 : List Clause := [
  scl [138,45,46,47,48,49,50],
  scl [139,51,52,53],
  scl [140,54,55,56,57,58,59,60,61],
  scl [141,62,63,64,65],
  scl [142,66,67,68,69,70],
  scl [-128,-130,-131,-132],
  scl [-128,-130,-131,-135],
  scl [-128,-130,-131,-136],
  scl [-128,-130,-131,-139],
  scl [-128,-130,-132,-133],
  scl [-128,-130,-132,-134],
  scl [-128,-130,-132,-135],
  scl [-128,-130,-132,-136],
  scl [-128,-130,-132,-139],
  scl [-128,-130,-132,-141],
  scl [-128,-130,-132,-142],
  scl [-128,-130,-134,-139],
  scl [-128,-130,-135,-136],
  scl [-128,-131,-132,-134],
  scl [-128,-131,-132,-135]
]
noncomputable def baseTableC2 : List Clause := [
  scl [-128,-131,-132,-136],
  scl [-128,-131,-132,-137],
  scl [-128,-131,-132,-138],
  scl [-128,-131,-132,-139],
  scl [-128,-131,-132,-142],
  scl [-128,-131,-134,-136],
  scl [-128,-131,-135,-136],
  scl [-128,-131,-135,-139],
  scl [-128,-131,-136,-137],
  scl [-128,-131,-136,-138],
  scl [-128,-131,-136,-139],
  scl [-128,-131,-136,-142],
  scl [-128,-132,-133,-135],
  scl [-128,-132,-133,-136],
  scl [-128,-132,-134,-136],
  scl [-128,-132,-135,-136],
  scl [-128,-132,-135,-137],
  scl [-128,-132,-135,-139],
  scl [-128,-132,-135,-142],
  scl [-128,-132,-136,-137]
]
noncomputable def baseTableC3 : List Clause := [
  scl [-128,-132,-136,-138],
  scl [-128,-132,-136,-139],
  scl [-128,-132,-136,-141],
  scl [-128,-132,-136,-142],
  scl [-128,-132,-137,-139],
  scl [-128,-132,-138,-139],
  scl [-128,-132,-139,-142],
  scl [-128,-132,-141,-142],
  scl [-130,-131,-132,-133],
  scl [-130,-131,-132,-134],
  scl [-130,-131,-132,-135],
  scl [-130,-131,-132,-136],
  scl [-130,-131,-132,-139],
  scl [-130,-131,-132,-140],
  scl [-130,-131,-132,-141],
  scl [-130,-131,-132,-142],
  scl [-130,-131,-134,-136],
  scl [-130,-131,-134,-139],
  scl [-130,-131,-135,-136],
  scl [-130,-131,-135,-139]
]
noncomputable def baseTableC4 : List Clause := [
  scl [-130,-131,-136,-138],
  scl [-130,-131,-136,-139],
  scl [-130,-131,-136,-142],
  scl [-130,-131,-139,-142],
  scl [-130,-132,-133,-135],
  scl [-130,-132,-133,-136],
  scl [-130,-132,-133,-138],
  scl [-130,-132,-133,-139],
  scl [-130,-132,-133,-142],
  scl [-130,-132,-134,-135],
  scl [-130,-132,-134,-136],
  scl [-130,-132,-134,-138],
  scl [-130,-132,-134,-139],
  scl [-130,-132,-134,-142],
  scl [-130,-132,-135,-136],
  scl [-130,-132,-135,-139],
  scl [-130,-132,-135,-142],
  scl [-130,-132,-136,-138],
  scl [-130,-132,-136,-139],
  scl [-130,-132,-136,-141]
]
noncomputable def baseTableC5 : List Clause := [
  scl [-130,-132,-136,-142],
  scl [-130,-132,-138,-139],
  scl [-130,-132,-139,-142],
  scl [-130,-132,-141,-142],
  scl [-130,-133,-135,-136],
  scl [-130,-134,-135,-136],
  scl [-130,-134,-136,-139],
  scl [-130,-134,-138,-139],
  scl [-130,-134,-139,-142],
  scl [-130,-135,-136,-139],
  scl [-130,-135,-136,-142],
  scl [-130,-136,-139,-142],
  scl [-130,-136,-141,-142],
  scl [-130,-139,-141,-142],
  scl [-131,-132,-133,-135],
  scl [-131,-132,-133,-136],
  scl [-131,-132,-134,-135],
  scl [-131,-132,-134,-136],
  scl [-131,-132,-134,-138],
  scl [-131,-132,-134,-139]
]
noncomputable def baseTableC6 : List Clause := [
  scl [-131,-132,-134,-142],
  scl [-131,-132,-135,-136],
  scl [-131,-132,-135,-139],
  scl [-131,-132,-135,-142],
  scl [-131,-132,-136,-138],
  scl [-131,-132,-136,-139],
  scl [-131,-132,-136,-141],
  scl [-131,-132,-136,-142],
  scl [-131,-132,-138,-139],
  scl [-131,-132,-139,-142],
  scl [-131,-132,-141,-142],
  scl [-131,-133,-134,-136],
  scl [-131,-133,-135,-136],
  scl [-131,-134,-135,-136],
  scl [-131,-134,-136,-138],
  scl [-131,-134,-136,-139],
  scl [-131,-134,-136,-142],
  scl [-131,-135,-136,-138],
  scl [-131,-135,-136,-139],
  scl [-131,-135,-136,-142]
]
noncomputable def baseTableC7 : List Clause := [
  scl [-131,-135,-138,-139],
  scl [-131,-135,-139,-142],
  scl [-131,-136,-139,-142],
  scl [-131,-136,-141,-142],
  scl [-131,-139,-141,-142],
  scl [-132,-133,-134,-136],
  scl [-132,-133,-135,-136],
  scl [-132,-133,-135,-139],
  scl [-132,-133,-135,-141],
  scl [-132,-133,-136,-139],
  scl [-132,-134,-135,-136],
  scl [-132,-134,-136,-138],
  scl [-132,-134,-136,-139],
  scl [-132,-134,-136,-141],
  scl [-132,-134,-136,-142],
  scl [-132,-135,-136,-138],
  scl [-132,-135,-136,-139],
  scl [-132,-135,-136,-142],
  scl [-132,-135,-139,-142],
  scl [-132,-135,-141,-142]
]
noncomputable def baseTableC8 : List Clause := [
  scl [-132,-136,-138,-139],
  scl [-132,-136,-138,-141],
  scl [-132,-136,-138,-142],
  scl [-132,-136,-139,-142],
  scl [-132,-136,-141,-142],
  scl [-132,-139,-141,-142],
  scl [-1],
  scl [7],
  scl [-12]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4,baseTableC5,baseTableC6,baseTableC7,baseTableC8].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [15,14], ⟨0, 0, [(14,-1),(15,1)]⟩),
  (scl [13,11], ⟨0, 0, [(11,-1),(13,1)]⟩),
  (scl [7,10], ⟨0, 0, [(7,-1),(10,1)]⟩),
  (scl [15,34], ⟨0, 0, [(15,-1),(34,1)]⟩),
  (scl [13,30], ⟨0, 0, [(13,-1),(30,1)]⟩),
  (scl [11,35,31], ⟨0, 0, [(11,-1),(31,1),(35,1)]⟩),
  (scl [35,32], ⟨0, 0, [(32,1),(35,-1)]⟩),
  (scl [15,31,-33], ⟨33, 1, [(15,1),(31,-1)]⟩),
  (scl [35,31,-13], ⟨13, 1, [(31,1),(35,1)]⟩),
  (scl [7,15,35,28], ⟨0, 0, [(7,-1),(15,1),(28,-1),(35,1)]⟩),
  (scl [7,33,25], ⟨0, 0, [(7,-1),(25,1),(33,1)]⟩),
  (scl [33,29], ⟨0, 0, [(29,1),(33,-1)]⟩),
  (scl [15,33,26], ⟨0, 0, [(15,1),(26,-1),(33,-1)]⟩),
  (scl [15,35,-71], ⟨71, 1, [(15,1),(35,1)]⟩),
  (scl [14,31], ⟨0, 0, [(14,-1),(31,1)]⟩),
  (scl [7,17], ⟨0, 0, [(7,-1),(17,1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [11,7,18,14,27], ⟨0, 0, [(7,-1),(18,1),(27,1)]⟩),
  (scl [20,27], ⟨0, 0, [(20,1),(27,-1)]⟩),
  (scl [7,16], ⟨0, 0, [(7,-1),(16,1)]⟩),
  (scl [19,14,28], ⟨0, 0, [(14,1),(19,-1),(28,-1)]⟩),
  (scl [22,28], ⟨0, 0, [(22,1),(28,-1)]⟩),
  (scl [7,18,30], ⟨0, 0, [(18,-1),(30,1)]⟩),
  (scl [11,7,14,23,26], ⟨0, 0, [(14,-1),(23,1),(26,1)]⟩),
  (scl [19,26], ⟨0, 0, [(19,-1),(26,1)]⟩),
  (scl [20,26], ⟨0, 0, [(20,1),(26,1)]⟩),
  (scl [7,14,21,27], ⟨0, 0, [(7,-1),(14,1),(21,-1),(27,1)]⟩),
  (scl [11,25], ⟨0, 0, [(11,-1),(25,1)]⟩),
  (scl [23,29], ⟨0, 0, [(23,1),(29,-1)]⟩),
  (scl [7,18,29], ⟨0, 0, [(7,-1),(18,1),(29,1)]⟩),
  (scl [7,19,34], ⟨0, 0, [(19,-1),(34,1)]⟩),
  (scl [14,34], ⟨0, 0, [(14,-1),(34,1)]⟩),
  (scl [11,30], ⟨0, 0, [(11,-1),(30,1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  (scl [14,30], ⟨0, 0, [(14,-1),(30,1)]⟩),
  (scl [11,7,33,-21], ⟨21, 1, [(7,-1),(11,1),(33,1)]⟩),
  (scl [11,35,-26], ⟨26, 1, [(11,1),(35,-1)]⟩),
  (scl [14,35,33,-83], ⟨83, 1, [(14,1),(33,1),(35,1)]⟩),
  (scl [11,7,21,29], ⟨0, 0, [(7,-1),(11,1),(21,-1),(29,1)]⟩),
  (scl [32,27], ⟨0, 0, [(27,1),(32,-1)]⟩),
  (scl [31,27], ⟨0, 0, [(27,1),(31,1)]⟩),
  (scl [7,18,32], ⟨0, 0, [(7,-1),(18,1),(32,1)]⟩),
  (scl [34,31], ⟨0, 0, [(31,-1),(34,1)]⟩),
  (scl [34,32], ⟨0, 0, [(32,1),(34,1)]⟩),
  (scl [20,35], ⟨0, 0, [(20,1),(35,-1)]⟩),
  (scl [23,25], ⟨0, 0, [(23,1),(25,1)]⟩),
  (scl [23,28], ⟨0, 0, [(23,1),(28,-1)]⟩),
  (scl [30,29], ⟨0, 0, [(29,1),(30,1)]⟩),
  (scl [23,33], ⟨0, 0, [(23,1),(33,-1)]⟩),
  (scl [33,27], ⟨0, 0, [(27,1),(33,-1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  (scl [30,25], ⟨0, 0, [(25,-1),(30,1)]⟩),
  (scl [7,15,22,32], ⟨0, 0, [(7,-1),(15,1),(22,-1),(32,1)]⟩),
  (scl [7,32,26], ⟨0, 0, [(7,-1),(26,1),(32,1)]⟩),
  (scl [7,15,32,29], ⟨0, 0, [(7,-1),(15,1),(29,-1),(32,1)]⟩),
  (scl [7,15,32,28], ⟨0, 0, [(7,-1),(15,1),(28,-1),(32,1)]⟩),
  (scl [15,23,26], ⟨0, 0, [(15,-1),(23,1),(26,1)]⟩),
  (scl [15,20,29], ⟨0, 0, [(20,1),(29,-1)]⟩),
  (scl [50,13,2], ⟨0, 0, [(2,-1),(13,1),(50,1)]⟩),
  (scl [13,71,46,15], ⟨0, 0, [(13,-1),(15,-1),(46,1),(71,1)]⟩),
  (scl [49,13,71], ⟨0, 0, [(13,-1),(49,-1),(71,1)]⟩),
  (scl [7,3], ⟨0, 0, [(3,-1),(7,1)]⟩),
  (scl [13,18,28], ⟨0, 0, [(13,1),(18,-1),(28,-1)]⟩),
  (scl [13,7,21,29], ⟨0, 0, [(7,-1),(13,1),(21,-1),(29,1)]⟩),
  (scl [19,15,29], ⟨0, 0, [(15,1),(19,-1),(29,-1)]⟩),
  (scl [13,7,15,21,27], ⟨0, 0, [(7,-2),(13,1),(15,1),(21,-1),(27,1)]⟩),
  (scl [21,2,-84], ⟨84, 1, [(2,1),(21,1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  (scl [7,21,28,2,-85], ⟨85, 1, [(2,2),(7,1),(21,1),(28,1)]⟩),
  (scl [7,21,2,-86], ⟨86, 1, [(2,1),(7,1),(21,1)]⟩),
  (scl [13,7,21,2,-96], ⟨96, 1, [(2,1),(7,1),(13,1),(21,1)]⟩),
  (scl [13,7,15,21,2,-112], ⟨112, 1, [(2,1),(7,1),(13,1),(15,1),(21,1)]⟩),
  (scl [7,21,28,-83], ⟨83, 1, [(7,1),(21,1),(28,1)]⟩),
  (scl [13,7,33,28], ⟨0, 0, [(7,-1),(13,1),(28,-1),(33,1)]⟩),
  (scl [49,7,23], ⟨0, 0, [(23,1),(49,-1)]⟩),
  (scl [45,7,23], ⟨0, 0, [(7,-1),(23,1),(45,1)]⟩),
  (scl [45,13], ⟨0, 0, [(13,-1),(45,1)]⟩),
  (scl [19,15,28], ⟨0, 0, [(15,1),(19,-1),(28,-1)]⟩),
  (scl [36,28], ⟨0, 0, [(28,1),(36,1)]⟩),
  (scl [13,28,-25], ⟨25, 1, [(13,1),(28,-1)]⟩),
  (scl [13,71,15,-31], ⟨31, 1, [(13,1),(15,1),(71,-1)]⟩),
  (scl [41,28], ⟨0, 0, [(28,1),(41,-1)]⟩),
  (scl [52,71,15], ⟨0, 0, [(15,-1),(52,-1),(71,1)]⟩),
  (scl [45,30], ⟨0, 0, [(30,-1),(45,1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  (scl [53,56,33], ⟨0, 0, [(33,1),(53,1),(56,-1)]⟩),
  (scl [53,63,71], ⟨0, 0, [(53,1),(63,-1)]⟩),
  (scl [64,53], ⟨0, 0, [(53,1),(64,-1)]⟩),
  (scl [53,46,33], ⟨0, 0, [(33,1),(46,1),(53,1)]⟩),
  (scl [15,33,-31], ⟨31, 1, [(15,1),(33,-1)]⟩),
  (scl [53,15,-1], ⟨1, 1, [(15,1),(53,1)]⟩),
  (scl [11,71,33], ⟨0, 0, [(11,-1),(33,-1),(71,1)]⟩),
  (scl [31,26], ⟨0, 0, [(26,-1),(31,1)]⟩),
  (scl [13,35,26], ⟨0, 0, [(13,1),(26,-1),(35,-1)]⟩),
  (scl [13,7,22,29], ⟨0, 0, [(7,-1),(13,1),(22,-1),(29,1)]⟩),
  (scl [49,11,7,71,2], ⟨0, 0, [(11,-1),(49,-1),(71,1)]⟩),
  (scl [45,11,7,71,2], ⟨0, 0, [(7,-1),(11,-1),(45,1),(71,1)]⟩),
  (scl [48,11,7,15,2], ⟨0, 0, [(2,-1),(15,1),(48,1)]⟩),
  (scl [11,71,15,2,-112], ⟨112, 1, [(2,1),(11,1),(15,1),(71,1)]⟩),
  (scl [71,2,-98], ⟨98, 1, [(2,1),(71,1)]⟩),
  (scl [11,71,2,-96], ⟨96, 1, [(2,1),(11,1),(71,1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  (scl [50,11,7,71,2,-97], ⟨97, 1, [(2,1),(7,1),(11,1),(50,1),(71,2)]⟩),
  (scl [50,11,7,71,2,-99], ⟨99, 1, [(2,1),(7,-1),(11,1),(50,1),(71,2)]⟩),
  (scl [11,71,-29], ⟨29, 1, [(11,-1),(71,1)]⟩),
  (scl [47,71,15,-50], ⟨50, 1, [(15,1),(47,1),(71,-1)]⟩),
  (scl [45,33], ⟨0, 0, [(33,1),(45,1)]⟩),
  (scl [51,35], ⟨0, 0, [(35,1),(51,1)]⟩),
  (scl [49,33], ⟨0, 0, [(33,1),(49,-1)]⟩),
  (scl [54,33,2], ⟨0, 0, [(2,-1),(33,1),(54,1)]⟩),
  (scl [59,33,2], ⟨0, 0, [(33,1),(59,-1)]⟩),
  (scl [50,30,84], ⟨0, 0, [(30,1),(50,1),(84,-1)]⟩),
  (scl [30,26], ⟨0, 0, [(26,-1),(30,1)]⟩),
  (scl [49,30,83,84], ⟨0, 0, [(30,1),(49,1),(84,-1)]⟩),
  (scl [63,35,2], ⟨0, 0, [(35,1),(63,-1)]⟩),
  (scl [62,35,2], ⟨0, 0, [(2,-1),(35,1),(62,1)]⟩),
  (scl [7,4], ⟨0, 0, [(4,-1),(7,1)]⟩),
  (scl [35,27], ⟨0, 0, [(27,1),(35,-1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  (scl [52,35], ⟨0, 0, [(35,1),(52,-1)]⟩),
  (scl [34,26], ⟨0, 0, [(26,-1),(34,1)]⟩),
  (scl [34,27], ⟨0, 0, [(27,1),(34,1)]⟩),
  (scl [7,-43,2], ⟨43, 1, [(2,1),(7,-1)]⟩),
  (scl [7,30,83,84,-113], ⟨113, 1, [(7,2),(30,2),(83,1),(84,2)]⟩),
  (scl [7,35,30,83,84,-112], ⟨112, 1, [(7,1),(30,1),(35,-1),(83,1),(84,1)]⟩),
  (scl [51,34], ⟨0, 0, [(34,-1),(51,1)]⟩),
  (scl [53,7,34,28,2], ⟨0, 0, [(2,-1),(34,1),(53,1)]⟩),
  (scl [52,34,2], ⟨0, 0, [(2,-1),(34,1),(52,1)]⟩),
  (scl [7,24], ⟨0, 0, [(7,-1),(24,1)]⟩),
  (scl [53,7,35,-28,2], ⟨28, 1, [(2,1),(7,-1),(35,1),(53,-1)]⟩),
  (scl [53,7,35,26,-14,2], ⟨14, 1, [(2,1),(7,-1),(26,1),(35,1),(53,-1)]⟩),
  (scl [18,35,26,2,-84], ⟨84, 1, [(2,1),(18,-1),(26,1),(35,1)]⟩),
  (scl [53,35,26,-18,2,85], ⟨18, 1, [(2,3),(26,1),(35,2),(53,-1),(85,-1)]⟩),
  (scl [53,7,14,35,-26,2], ⟨26, 1, [(2,-1),(7,1),(14,1),(35,-1),(53,1)]⟩),
  (scl [7,33,-18], ⟨18, 1, [(7,1),(33,-1)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  (scl [7,18,35,-26,2,86], ⟨26, 1, [(2,-1),(7,-1),(18,1),(35,-1),(86,1)]⟩),
  (scl [53,7,57,35,-26], ⟨26, 1, [(7,1),(35,-1),(53,1),(57,-1)]⟩),
  (scl [53,7,18,55], ⟨0, 0, [(18,-1),(53,1),(55,1)]⟩),
  (scl [18,60,28,2], ⟨0, 0, [(2,1),(18,-1),(28,-1),(60,-1)]⟩),
  (scl [7,18,65,58,35,28], ⟨0, 0, [(58,1),(65,-1)]⟩),
  (scl [61,7,35,-26], ⟨26, 1, [(7,1),(35,-1),(61,-1)]⟩),
  (scl [35,83,96,-95], ⟨95, 1, [(35,-2),(83,1),(96,2)]⟩),
  (scl [7,5], ⟨0, 0, [(5,-1),(7,1)]⟩),
  (scl [53,11,40], ⟨0, 0, [(40,1),(53,-1)]⟩),
  (scl [47,11,40,33], ⟨0, 0, [(40,1),(47,-1)]⟩),
  (scl [11,46,40,33], ⟨0, 0, [(11,-1),(40,1),(46,1)]⟩),
  (scl [52,11,39], ⟨0, 0, [(39,1),(52,-1)]⟩),
  (scl [19,25], ⟨0, 0, [(19,-1),(25,1)]⟩),
  (scl [45,71,14], ⟨0, 0, [(14,-2),(45,1),(71,1)]⟩),
  (scl [38,26], ⟨0, 0, [(26,-1),(38,1)]⟩),
  (scl [51,39,29], ⟨0, 0, [(39,1),(51,1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  (scl [51,15], ⟨0, 0, [(15,-1),(51,1)]⟩),
  (scl [15,22,27,2], ⟨0, 0, [(2,-1),(15,1),(22,-1),(27,1)]⟩),
  (scl [15,23,27,2], ⟨0, 0, [(2,-1),(15,1),(23,-1),(27,1)]⟩),
  (scl [14,22,25], ⟨0, 0, [(14,-1),(22,1),(25,1)]⟩),
  (scl [52,14,84], ⟨0, 0, [(14,-1),(52,-1),(84,1)]⟩),
  (scl [14,23,26], ⟨0, 0, [(14,-1),(23,1),(26,1)]⟩),
  (scl [48,14,2], ⟨0, 0, [(2,-1),(14,1),(48,1)]⟩),
  (scl [14,32,84], ⟨0, 0, [(14,1),(32,1),(84,-1)]⟩),
  (scl [13,32,84], ⟨0, 0, [(13,1),(32,1),(84,-1)]⟩),
  (scl [2,83,-85], ⟨85, 1, [(2,2),(83,1)]⟩),
  (scl [-21,2,84], ⟨21, 1, [(2,-1),(84,1)]⟩),
  (scl [53,14,-50,83,84], ⟨50, 1, [(14,-1),(53,-1),(83,-1),(84,2)]⟩),
  (scl [51,14,84], ⟨0, 0, [(14,-1),(51,1)]⟩),
  (scl [63,14,2], ⟨0, 0, [(2,1),(14,-1),(63,-1)]⟩),
  (scl [7,15,32,25], ⟨0, 0, [(7,-2),(15,1),(25,1),(32,1)]⟩),
  (scl [47,31,2], ⟨0, 0, [(2,-1),(31,1),(47,1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  (scl [49,13,-21,2], ⟨21, 1, [(2,-1),(13,1),(49,1)]⟩),
  (scl [52,13,-46], ⟨46, 1, [(13,1),(52,-1)]⟩),
  (scl [7,31,83,84,-95], ⟨95, 1, [(7,2),(31,2),(83,1),(84,2)]⟩),
  (scl [7,38,31,83,-85], ⟨85, 1, [(7,2),(31,2),(38,-2),(83,1)]⟩),
  (scl [7,21,-28,83], ⟨28, 1, [(7,-1),(21,-1),(83,1)]⟩),
  (scl [7,21,31,85,-95], ⟨95, 1, [(7,2),(21,2),(31,2),(85,1)]⟩),
  (scl [7,-43,83,85], ⟨43, 2, [(7,-2),(83,-1),(85,1)]⟩),
  (scl [7,21,83,85,-86], ⟨86, 2, [(7,2),(21,2),(83,-1),(85,1)]⟩),
  (scl [21,83,85,-84], ⟨84, 2, [(21,2),(83,-1),(85,1)]⟩),
  (scl [51,47,13], ⟨0, 0, [(47,1),(51,1)]⟩),
  (scl [47,68,18], ⟨0, 0, [(18,1),(47,1),(68,-1)]⟩),
  (scl [18,-42,2], ⟨42, 1, [(2,1),(18,-1)]⟩),
  (scl [13,7,18,2,-98], ⟨98, 1, [(2,1),(7,1),(13,1),(18,-1)]⟩),
  (scl [13,7,18,-71], ⟨71, 1, [(7,1),(13,1),(18,-1)]⟩),
  (scl [47,7,112,-99], ⟨99, 1, [(7,-1),(47,1),(112,1)]⟩),
  (scl [47,7,112,-97], ⟨97, 1, [(7,1),(47,1),(112,1)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  (scl [47,13,7,112,-113], ⟨113, 1, [(7,1),(13,2),(47,1),(112,1)]⟩),
  (scl [13,7,18,65,2,-112], ⟨112, 1, [(2,1),(7,2),(13,2),(18,-1),(65,-1)]⟩),
  (scl [13,62,7,26], ⟨0, 0, [(7,-1),(13,1),(26,-1),(62,1)]⟩),
  (scl [7,46,26,2], ⟨0, 0, [(26,-1),(46,1)]⟩),
  (scl [7,46,19], ⟨0, 0, [(19,-1),(46,1)]⟩),
  (scl [47,7,19], ⟨0, 0, [(7,1),(19,-1),(47,-1)]⟩),
  (scl [48,13,2], ⟨0, 0, [(2,-1),(13,1),(48,1)]⟩),
  (scl [46,32], ⟨0, 0, [(32,1),(46,1)]⟩),
  (scl [46,31], ⟨0, 0, [(31,-1),(46,1)]⟩),
  (scl [43,13,21,31,25,84,-95], ⟨95, 1, [(13,1),(21,-2),(25,-1),(31,2),(43,-3),(84,5)]⟩),
  (scl [13,25,-28], ⟨28, 1, [(13,1),(25,-1)]⟩),
  (scl [53,31,25,-43], ⟨43, 1, [(25,-1),(31,1),(53,1)]⟩),
  (scl [47,13,34,33,98], ⟨0, 0, [(13,3),(33,2),(34,1),(47,1),(98,-2)]⟩),
  (scl [46,38], ⟨0, 0, [(38,-1),(46,1)]⟩),
  (scl [46,39], ⟨0, 0, [(39,1),(46,1)]⟩),
  (scl [72,7,-115], ⟨115, 1, [(7,1),(72,1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  (scl [11,7,65,14,21,-83], ⟨83, 1, [(7,1),(11,-1),(14,1),(21,2),(65,1)]⟩),
  (scl [11,7,18,14,26,-83], ⟨83, 1, [(7,1),(11,1),(14,1),(18,-1),(26,-1)]⟩),
  (scl [28,83,97,-98], ⟨98, 2, [(28,2),(83,-1),(97,1)]⟩),
  (scl [68,34,83,97], ⟨0, 0, [(34,-2),(68,-2),(83,-3),(97,1)]⟩),
  (scl [7,34,69,83], ⟨0, 0, [(7,-1),(34,1),(69,1)]⟩),
  (scl [20,28], ⟨0, 0, [(20,1),(28,-1)]⟩),
  (scl [51,46,33,83], ⟨0, 0, [(46,-1),(51,1)]⟩),
  (scl [51,46,33], ⟨0, 0, [(46,-1),(51,1)]⟩),
  (scl [51,48,11,28], ⟨0, 0, [(11,-1),(48,1),(51,1)]⟩),
  (scl [20,31], ⟨0, 0, [(20,1),(31,1)]⟩),
  (scl [15,30,27], ⟨0, 0, [(27,1),(30,1)]⟩),
  (scl [7,19,35], ⟨0, 0, [(7,1),(19,-1),(35,-1)]⟩),
  (scl [53,48], ⟨0, 0, [(48,1),(53,-1)]⟩),
  (scl [53,14,35,-47,83], ⟨47, 1, [(14,-1),(35,-1),(53,1),(83,1)]⟩),
  (scl [53,14,21,35,-11,83,86], ⟨11, 1, [(14,1),(21,1),(35,2),(53,-1),(83,-2),(86,1)]⟩),
  (scl [53,7,35,83,-86], ⟨86, 1, [(7,1),(35,-1),(53,1),(83,1)]⟩)
]
noncomputable def conflictTableC13 : List (Clause × Conflict) := [
  (scl [53,14,35,26,-21,83,86], ⟨21, 1, [(14,-1),(26,1),(35,-1),(53,1),(83,2),(86,-1)]⟩),
  (scl [28,2,83,-86], ⟨86, 1, [(2,1),(28,-1),(83,1)]⟩),
  (scl [7,35,-53,83,86], ⟨53, 1, [(7,-1),(35,1),(83,-1),(86,1)]⟩),
  (scl [53,14,39,35,83], ⟨0, 0, [(14,1),(35,1),(39,1),(53,-1),(83,-1)]⟩),
  (scl [53,43,68,2], ⟨0, 0, [(53,1),(68,-1)]⟩),
  (scl [53,43,18,-47,2], ⟨47, 1, [(2,1),(18,-1),(43,-1),(53,1)]⟩),
  (scl [20,32], ⟨0, 0, [(20,1),(32,-1)]⟩),
  (scl [52,22,32,29,2], ⟨0, 0, [(32,1),(52,-1)]⟩),
  (scl [51,22,32,29,2], ⟨0, 0, [(2,-1),(32,1),(51,1)]⟩),
  (scl [52,7,19], ⟨0, 0, [(7,1),(19,-1),(52,-1)]⟩),
  (scl [45,7,29,2], ⟨0, 0, [(7,-1),(29,1),(45,1)]⟩),
  (scl [49,7,29,2], ⟨0, 0, [(29,1),(49,-1)]⟩),
  (scl [49,7,19], ⟨0, 0, [(7,1),(19,-1),(49,-1)]⟩),
  (scl [50,19,28,2], ⟨0, 0, [(2,1),(19,-1),(28,-1),(50,-1)]⟩),
  (scl [52,48,7,18], ⟨0, 0, [(48,1),(52,-1)]⟩),
  (scl [47,62,18,28], ⟨0, 0, [(47,1),(62,1)]⟩)
]
noncomputable def conflictTableC14 : List (Clause × Conflict) := [
  (scl [47,63,18,28], ⟨0, 0, [(47,1),(63,-1)]⟩),
  (scl [18,-11,83,84,85], ⟨11, 2, [(18,2),(83,1),(84,2),(85,-1)]⟩),
  (scl [7,86,-84], ⟨84, 1, [(7,-1),(86,1)]⟩),
  (scl [2,85,-83], ⟨83, 1, [(2,-2),(85,1)]⟩),
  (scl [47,14,-84], ⟨84, 1, [(14,1),(47,1)]⟩),
  (scl [52,7,70,18,14,28,2], ⟨0, 0, [(28,1),(52,-1),(70,1)]⟩),
  (scl [52,67,7], ⟨0, 0, [(52,1),(67,-1)]⟩),
  (scl [52,7,18,14,28,69,2], ⟨0, 0, [(7,1),(14,-1),(69,-1)]⟩),
  (scl [52,7,68,18,14,28,2], ⟨0, 0, [(14,-1),(18,1),(68,-1)]⟩),
  (scl [52,7,66], ⟨0, 0, [(7,-1),(52,1),(66,1)]⟩),
  (scl [51,7,18,14,28,2], ⟨0, 0, [(14,-1),(51,1)]⟩),
  (scl [52,7,18,15,28,2,-95], ⟨95, 1, [(2,-1),(7,1),(15,5),(18,2),(28,1),(52,3)]⟩),
  (scl [52,7,18,15,28,2,-87], ⟨87, 1, [(2,-1),(7,1),(15,3),(18,2),(28,1),(52,3)]⟩),
  (scl [18,15,-38,2], ⟨38, 1, [(2,-1),(15,1),(18,1)]⟩),
  (scl [52,7,15,28,2,-83], ⟨83, 1, [(2,-1),(7,1),(15,1),(28,1),(52,1)]⟩),
  (scl [52,7,18,14,83], ⟨0, 0, [(7,-1),(14,-1),(18,1),(52,-1),(83,1)]⟩)
]
noncomputable def conflictTableC15 : List (Clause × Conflict) := [
  (scl [52,7,18,14,26,69,2], ⟨0, 0, [(7,1),(14,-1),(69,-1)]⟩),
  (scl [52,7,68,18,14,26,2], ⟨0, 0, [(2,1),(14,-1),(68,-1)]⟩),
  (scl [52,7,70,18,14,26,2], ⟨0, 0, [(2,1),(7,-1),(52,-1),(70,1)]⟩),
  (scl [51,7,18,14,26,2], ⟨0, 0, [(26,-1),(51,1)]⟩),
  (scl [47,7,15,84,113], ⟨0, 0, [(15,1),(47,1),(84,-1)]⟩),
  (scl [48,7,15,83,84,113], ⟨0, 0, [(15,1),(48,1),(84,-1)]⟩),
  (scl [7,46,15,84,113], ⟨0, 0, [(7,-3),(15,2),(46,-2),(84,-4),(113,1)]⟩),
  (scl [50,7,19,14,29,2,-95], ⟨95, 1, [(2,1),(7,4),(14,5),(19,-3),(29,-1),(50,1)]⟩),
  (scl [19,-39,2], ⟨39, 1, [(2,1),(19,-1)]⟩),
  (scl [7,19,14,29,2,-96], ⟨96, 1, [(2,1),(7,2),(14,2),(19,-2),(29,-1)]⟩),
  (scl [50,7,19,14,29,2,-99], ⟨99, 1, [(2,1),(7,2),(14,3),(19,-3),(29,-1),(50,1)]⟩),
  (scl [50,7,19,14,29,2,-97], ⟨97, 1, [(2,1),(7,4),(14,3),(19,-3),(29,-1),(50,1)]⟩),
  (scl [7,19,14,2,-98], ⟨98, 1, [(2,1),(7,1),(14,1),(19,-1)]⟩),
  (scl [7,19,14,-71], ⟨71, 1, [(7,1),(14,1),(19,-1)]⟩),
  (scl [7,14,-19,2,98], ⟨19, 1, [(2,1),(7,1),(14,1),(98,-1)]⟩),
  (scl [53,29,-19,2], ⟨19, 1, [(2,1),(29,-1),(53,-1)]⟩)
]
noncomputable def conflictTableC16 : List (Clause × Conflict) := [
  (scl [15,32,84], ⟨0, 0, [(15,1),(32,1),(84,-1)]⟩),
  (scl [11,33,28,2,-87], ⟨87, 1, [(2,2),(11,3),(28,1),(33,1)]⟩),
  (scl [11,35,33,28,2,-88], ⟨88, 1, [(2,1),(11,2),(28,1),(33,1),(35,-1)]⟩),
  (scl [11,-18,2,84], ⟨18, 1, [(2,1),(11,1),(84,-1)]⟩),
  (scl [11,21,83,84,-87], ⟨87, 1, [(11,2),(21,-2),(83,1),(84,2)]⟩),
  (scl [11,14,35,-28], ⟨28, 1, [(11,-1),(14,1),(35,1)]⟩),
  (scl [11,14,35,-43,83,84], ⟨43, 1, [(11,-1),(14,1),(35,1),(83,-1),(84,1)]⟩),
  (scl [11,18,-21], ⟨21, 1, [(11,1),(18,-1)]⟩),
  (scl [11,37], ⟨0, 0, [(11,-1),(37,1)]⟩),
  (scl [11,-42,84], ⟨42, 1, [(11,-1),(84,1)]⟩),
  (scl [11,35,83,85,-88], ⟨88, 2, [(11,2),(35,-2),(83,1),(85,1)]⟩),
  (scl [11,87,-85], ⟨85, 1, [(11,-2),(87,1)]⟩),
  (scl [11,70,-14], ⟨14, 1, [(11,1),(70,-1)]⟩),
  (scl [67,35,84,86], ⟨0, 0, [(35,1),(67,-1)]⟩),
  (scl [11,26,69,84,86], ⟨0, 0, [(11,1),(26,-1),(69,-1),(84,-2),(86,1)]⟩),
  (scl [50,11,68,21,26], ⟨0, 0, [(11,1),(21,-1),(26,-1),(68,-1)]⟩)
]
noncomputable def conflictTableC17 : List (Clause × Conflict) := [
  (scl [50,11,66,21,26], ⟨0, 0, [(26,-1),(66,1)]⟩),
  (scl [47,11,7,66,42,21,26], ⟨0, 0, [(26,-1),(66,1)]⟩),
  (scl [47,11,7,66,41,21,26], ⟨0, 0, [(26,-1),(41,-2),(66,1)]⟩),
  (scl [44,47,11,26], ⟨0, 0, [(11,1),(26,-1),(44,1),(47,-1)]⟩),
  (scl [47,39], ⟨0, 0, [(39,1),(47,-1)]⟩),
  (scl [47,11,7,41,21,26,69], ⟨0, 0, [(11,1),(21,-1),(26,-1),(69,-1)]⟩),
  (scl [47,67,11,21], ⟨0, 0, [(47,1),(67,-1)]⟩),
  (scl [43,11,21,26,69], ⟨0, 0, [(11,1),(21,-1),(26,-1),(69,-1)]⟩),
  (scl [50,67,11,7,41,21,26], ⟨0, 0, [(7,1),(26,-1),(41,-1),(67,-1)]⟩),
  (scl [50,44], ⟨0, 0, [(44,1),(50,-1)]⟩),
  (scl [7,21,36], ⟨0, 0, [(7,-1),(36,1)]⟩),
  (scl [50,11,39,26], ⟨0, 0, [(11,-1),(26,1),(39,1),(50,-1)]⟩),
  (scl [50,11,7,41,21,26,69], ⟨0, 0, [(11,1),(21,-1),(26,-1),(69,-1)]⟩),
  (scl [50,7,21,38,34,83], ⟨0, 0, [(34,1),(38,-1),(50,-1)]⟩),
  (scl [50,7,21,39,34,83], ⟨0, 0, [(34,1),(39,1),(50,-1),(83,-1)]⟩),
  (scl [50,7,21,40,34], ⟨0, 0, [(40,1),(50,-1)]⟩)
]
noncomputable def conflictTableC18 : List (Clause × Conflict) := [
  (scl [47,11,7,21,34,84], ⟨0, 0, [(34,1),(47,1),(84,-1)]⟩),
  (scl [45,11,7,28,2], ⟨0, 0, [(11,-1),(45,1)]⟩),
  (scl [50,11,7,28,2,-87], ⟨87, 1, [(2,1),(7,1),(11,3),(28,2),(50,1)]⟩),
  (scl [14,86,-88], ⟨88, 1, [(14,1),(86,1)]⟩),
  (scl [7,22,2,-98], ⟨98, 1, [(2,1),(7,1),(22,1)]⟩),
  (scl [50,11,7,14,23,32,2], ⟨0, 0, [(2,1),(14,-1),(23,1),(32,-1),(50,-1)]⟩),
  (scl [50,11,7,23,2,-113], ⟨113, 1, [(2,3),(7,1),(11,3),(23,2),(50,-1)]⟩),
  (scl [11,7,14,23,2,-112], ⟨112, 1, [(2,1),(7,1),(11,1),(14,1),(23,1)]⟩),
  (scl [50,11,7,23,2,-114], ⟨114, 1, [(2,3),(7,1),(11,1),(23,2),(50,-1)]⟩),
  (scl [11,23,2,-72], ⟨72, 1, [(2,1),(11,1),(23,1)]⟩),
  (scl [50,11,7,23,2,-116], ⟨116, 1, [(2,1),(7,1),(11,1),(23,2),(50,-1)]⟩),
  (scl [11,46,14,23,2], ⟨0, 0, [(14,-1),(23,1),(46,1)]⟩),
  (scl [62,14,84], ⟨0, 0, [(14,-1),(62,1)]⟩),
  (scl [62,7,14,96], ⟨0, 0, [(7,-3),(14,-1),(62,1),(96,1)]⟩),
  (scl [65,14,-50,2], ⟨50, 1, [(2,1),(14,-1),(65,-1)]⟩),
  (scl [51,11,7,14,29,2], ⟨0, 0, [(14,-1),(29,1),(51,1)]⟩)
]
noncomputable def conflictTableC19 : List (Clause × Conflict) := [
  (scl [52,11,7,14,29,2], ⟨0, 0, [(11,1),(14,-1),(29,1),(52,-1)]⟩),
  (scl [7,14,32,28], ⟨0, 0, [(7,-1),(14,1),(28,-1),(32,1)]⟩),
  (scl [43,7,-2], ⟨2, 1, [(7,1),(43,1)]⟩),
  (scl [50,7,65,14,-43], ⟨43, 1, [(7,-1),(14,1),(50,1),(65,1)]⟩),
  (scl [50,62,11,7,71,14], ⟨0, 0, [(14,-2),(62,1),(71,1)]⟩),
  (scl [50,11,14,40], ⟨0, 0, [(40,1),(50,-1)]⟩),
  (scl [51,71,14], ⟨0, 0, [(14,-2),(51,1),(71,1)]⟩),
  (scl [14,38,22], ⟨0, 0, [(14,-1),(22,1),(38,1)]⟩),
  (scl [7,14,21,38,83], ⟨0, 0, [(7,-1),(14,-1),(21,-1),(38,1),(83,1)]⟩),
  (scl [41,22], ⟨0, 0, [(22,1),(41,-1)]⟩),
  (scl [51,44,11,14,22], ⟨0, 0, [(14,-1),(22,1),(44,1),(51,1)]⟩),
  (scl [52,44,11,14,22], ⟨0, 0, [(11,1),(14,-1),(22,1),(44,1),(52,-1)]⟩),
  (scl [22,36], ⟨0, 0, [(22,1),(36,1)]⟩),
  (scl [50,11,7,14,21,39,83], ⟨0, 0, [(7,1),(21,1),(39,1),(50,-1),(83,-1)]⟩),
  (scl [48,40], ⟨0, 0, [(40,1),(48,-1)]⟩),
  (scl [49,11,7,14,40,22], ⟨0, 0, [(7,1),(11,-1),(22,1),(49,-1)]⟩)
]
noncomputable def conflictTableC20 : List (Clause × Conflict) := [
  (scl [45,11,7,14,40,22], ⟨0, 0, [(11,-1),(22,1),(45,1)]⟩),
  (scl [50,11,7,63,14,39,22], ⟨0, 0, [(39,1),(63,-1)]⟩),
  (scl [50,62,11,7,14,39,22], ⟨0, 0, [(7,-1),(39,1),(62,1)]⟩),
  (scl [49,11,7,14,39,22], ⟨0, 0, [(39,1),(49,-1)]⟩),
  (scl [45,11,14,39], ⟨0, 0, [(11,-1),(45,1)]⟩),
  (scl [49,44,7,22], ⟨0, 0, [(44,1),(49,-1)]⟩),
  (scl [44,45,7,22], ⟨0, 0, [(7,-1),(22,1),(44,1),(45,1)]⟩),
  (scl [11,71,28], ⟨0, 0, [(11,-1),(28,-1),(71,1)]⟩),
  (scl [44,11,7,83,-97], ⟨97, 1, [(7,2),(11,2),(44,2),(83,1)]⟩),
  (scl [44,11,7,14,83,-95], ⟨95, 1, [(7,2),(11,2),(14,2),(44,2),(83,1)]⟩),
  (scl [44,11,7,14,21,-39,83], ⟨39, 1, [(7,-1),(11,1),(14,-1),(21,-1),(44,1),(83,1)]⟩),
  (scl [44,11,21,83,-96], ⟨96, 1, [(11,2),(21,-1),(44,1),(83,1)]⟩),
  (scl [44,11,83,-99], ⟨99, 1, [(11,2),(44,2),(83,1)]⟩),
  (scl [11,7,14,21,39,-44,83], ⟨44, 1, [(7,1),(11,-1),(14,1),(21,1),(39,1),(83,-1)]⟩),
  (scl [51,63,21,83], ⟨0, 0, [(21,1),(51,1),(63,1),(83,-1)]⟩),
  (scl [51,62,21,83], ⟨0, 0, [(51,-1),(62,1)]⟩)
]
noncomputable def conflictTableC21 : List (Clause × Conflict) := [
  (scl [64,51,21], ⟨0, 0, [(21,1),(51,1),(64,1)]⟩),
  (scl [51,11,65,42,21,83], ⟨0, 0, [(11,-1),(21,1),(51,1),(65,1)]⟩),
  (scl [47,42,21,69,83], ⟨0, 0, [(42,-1),(47,1),(69,-1)]⟩),
  (scl [47,11,66,21,83], ⟨0, 0, [(47,1),(66,1),(83,-1)]⟩),
  (scl [52,11,7,42,21,-31], ⟨31, 1, [(7,-1),(11,2),(21,-1),(42,1),(52,-1)]⟩),
  (scl [50,7,42,21,-83], ⟨83, 1, [(7,1),(21,1),(42,1),(50,-1)]⟩),
  (scl [11,7,42,-86], ⟨86, 1, [(7,1),(11,1),(42,1)]⟩),
  (scl [11,42,21,34,83,-112], ⟨112, 1, [(11,2),(21,-1),(34,1),(42,1),(83,1)]⟩),
  (scl [50,7,15,21,40,83], ⟨0, 0, [(15,1),(40,1),(50,-1),(83,-1)]⟩),
  (scl [52,15,99], ⟨0, 0, [(15,-3),(52,-3),(99,1)]⟩),
  (scl [51,48,11,7,21,26,84], ⟨0, 0, [(48,2),(51,1),(84,-1)]⟩),
  (scl [48,11,7,68,21,26,84], ⟨0, 0, [(11,1),(48,2),(68,-1),(84,-1)]⟩),
  (scl [48,11,7,66,21,26,84], ⟨0, 0, [(11,1),(48,3),(66,1),(84,-2)]⟩),
  (scl [52,72,15], ⟨0, 0, [(15,-2),(52,-2),(72,1)]⟩),
  (scl [52,50,11,7,15,2,98], ⟨0, 0, [(2,-1),(15,-1),(52,-1),(98,1)]⟩),
  (scl [11,7,46,15,2,98], ⟨0, 0, [(2,-1),(11,-1),(15,-1),(46,1),(98,1)]⟩)
]
noncomputable def conflictTableC22 : List (Clause × Conflict) := [
  (scl [49,11,7,98], ⟨0, 0, [(7,-1),(11,-1),(49,-1),(98,1)]⟩),
  (scl [45,11,7,98], ⟨0, 0, [(11,-1),(45,1)]⟩),
  (scl [52,47,11,7,15,98], ⟨0, 0, [(7,-1),(15,-1),(52,-1),(98,1)]⟩),
  (scl [50,11,7,19,29,69,2], ⟨0, 0, [(7,1),(19,-1),(29,-1),(69,-1)]⟩),
  (scl [67,11,7,19,2], ⟨0, 0, [(7,1),(19,-1),(67,-1)]⟩),
  (scl [11,7,66,19,2], ⟨0, 0, [(19,-1),(66,1)]⟩),
  (scl [48,11,31,29,2], ⟨0, 0, [(2,-1),(31,1),(48,1)]⟩),
  (scl [50,11,65,31,29,98], ⟨0, 0, [(11,1),(29,2),(31,1),(65,1),(98,-1)]⟩),
  (scl [50,11,7,63,31,29,98], ⟨0, 0, [(11,-1),(29,-1),(31,-1),(63,-1),(98,1)]⟩),
  (scl [50,62,11,7,31,29,98], ⟨0, 0, [(31,-1),(62,1)]⟩),
  (scl [64,50,11,7,31,29,98], ⟨0, 0, [(11,1),(29,2),(31,1),(64,1),(98,-1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14,conflictTableC15,conflictTableC16,conflictTableC17,conflictTableC18,conflictTableC19,conflictTableC20,conflictTableC21,conflictTableC22].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [-10],[168,172]),
  (scl [-15,-35,-28],[168,179]),
  (scl [-33,-25],[168,180]),
  (scl [-17],[168,185]),
  (scl [-11,-18,-14,-27],[168,186]),
  (scl [-16],[168,188]),
  (scl [-18,-30],[168,191]),
  (scl [-11,-14,-23,-26],[168,192]),
  (scl [-14,-21,-27],[168,195]),
  (scl [-18,-29],[168,198]),
  (scl [-19,-34],[168,199]),
  (scl [-11,-33,21],[168,203]),
  (scl [-11,-21,-29],[168,206]),
  (scl [-18,-32],[168,209]),
  (scl [-15,-22,-32],[168,219]),
  (scl [-32,-26],[168,220]),
  (scl [-15,-32,-29],[168,221]),
  (scl [-15,-32,-28],[168,222]),
  (scl [-3],[168,228]),
  (scl [-13,-21,-29],[168,230]),
  (scl [-13,-15,-21,-27],[168,232]),
  (scl [-21,-28,-2,85],[168,234]),
  (scl [-21,-2,86],[168,235]),
  (scl [-13,-21,-2,96],[168,236]),
  (scl [-13,-15,-21,-2,112],[168,237]),
  (scl [-21,-28,83],[168,238]),
  (scl [-13,-33,-28],[168,239]),
  (scl [-49,-23],[168,240])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [-45,-23],[168,241]),
  (scl [-53,-15],[167,255]),
  (scl [-13,-22,-29],[168,259]),
  (scl [-49,-11,-71,-2],[168,260]),
  (scl [-45,-11,-71,-2],[168,261]),
  (scl [-48,-11,-15,-2],[168,262]),
  (scl [-50,-11,-71,-2,97],[168,266]),
  (scl [-50,-11,-71,-2,99],[168,267]),
  (scl [-4],[168,280]),
  (scl [43,-2],[168,285]),
  (scl [-30,-83,-84,113],[168,286]),
  (scl [-35,-30,-83,-84,112],[168,287]),
  (scl [-53,-34,-28,-2],[168,289]),
  (scl [-24],[168,291]),
  (scl [-53,-35,28,-2],[168,292]),
  (scl [-53,-35,-26,14,-2],[168,293]),
  (scl [-53,-14,-35,26,-2],[168,296]),
  (scl [-33,18],[168,297]),
  (scl [-18,-35,26,-2,-86],[168,298]),
  (scl [-53,-57,-35,26],[168,299]),
  (scl [-53,-18,-55],[168,300]),
  (scl [-18,-65,-58,-35,-28],[168,302]),
  (scl [-61,-35,26],[168,303]),
  (scl [-5],[168,305]),
  (scl [-15,-32,-25],[168,328]),
  (scl [-31,-83,-84,95],[168,332]),
  (scl [-38,-31,-83,85],[168,333]),
  (scl [-21,28,-83],[168,334])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  (scl [-21,-31,-85,95],[168,335]),
  (scl [43,-83,-85],[168,336]),
  (scl [-21,-83,-85,86],[168,337]),
  (scl [-13,-18,-2,98],[168,342]),
  (scl [-13,-18,71],[168,343]),
  (scl [-47,-112,99],[168,344]),
  (scl [-47,-112,97],[168,345]),
  (scl [-47,-13,-112,113],[168,346]),
  (scl [-13,-18,-65,-2,112],[168,347]),
  (scl [-13,-62,-26],[168,348]),
  (scl [-46,-26,-2],[168,349]),
  (scl [-46,-19],[168,350]),
  (scl [-47,-19],[168,351]),
  (scl [-72,115],[168,361]),
  (scl [-11,-65,-14,-21,83],[168,362]),
  (scl [-11,-18,-14,-26,83],[168,363]),
  (scl [-34,-69,-83],[168,366]),
  (scl [-19,-35],[168,373]),
  (scl [-53,-35,-83,86],[168,377]),
  (scl [-35,53,-83,-86],[168,380]),
  (scl [-52,-19],[168,387]),
  (scl [-45,-29,-2],[168,388]),
  (scl [-49,-29,-2],[168,389]),
  (scl [-49,-19],[168,390]),
  (scl [-52,-48,-18],[168,392]),
  (scl [-86,84],[168,396]),
  (scl [-52,-70,-18,-14,-28,-2],[168,399]),
  (scl [-52,-67],[168,400])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  (scl [-52,-18,-14,-28,-69,-2],[168,401]),
  (scl [-52,-68,-18,-14,-28,-2],[168,402]),
  (scl [-52,-66],[168,403]),
  (scl [-51,-18,-14,-28,-2],[168,404]),
  (scl [-52,-18,-15,-28,-2,95],[168,405]),
  (scl [-52,-18,-15,-28,-2,87],[168,406]),
  (scl [-52,-15,-28,-2,83],[168,408]),
  (scl [-52,-18,-14,-83],[168,409]),
  (scl [-52,-18,-14,-26,-69,-2],[168,410]),
  (scl [-52,-68,-18,-14,-26,-2],[168,411]),
  (scl [-52,-70,-18,-14,-26,-2],[168,412]),
  (scl [-51,-18,-14,-26,-2],[168,413]),
  (scl [-47,-15,-84,-113],[168,414]),
  (scl [-48,-15,-83,-84,-113],[168,415]),
  (scl [-46,-15,-84,-113],[168,416]),
  (scl [-50,-19,-14,-29,-2,95],[168,417]),
  (scl [-19,-14,-29,-2,96],[168,419]),
  (scl [-50,-19,-14,-29,-2,99],[168,420]),
  (scl [-50,-19,-14,-29,-2,97],[168,421]),
  (scl [-19,-14,-2,98],[168,422]),
  (scl [-19,-14,71],[168,423]),
  (scl [-14,19,-2,-98],[168,424]),
  (scl [-47,-11,-66,-42,-21,-26],[168,443]),
  (scl [-47,-11,-66,-41,-21,-26],[168,444]),
  (scl [-47,-11,-41,-21,-26,-69],[168,447]),
  (scl [-50,-67,-11,-41,-21,-26],[168,450]),
  (scl [-21,-36],[168,452]),
  (scl [-50,-11,-41,-21,-26,-69],[168,454])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  (scl [-50,-21,-38,-34,-83],[168,455]),
  (scl [-50,-21,-39,-34,-83],[168,456]),
  (scl [-50,-21,-40,-34],[168,457]),
  (scl [-47,-11,-21,-34,-84],[168,458]),
  (scl [-45,-11,-28,-2],[168,459]),
  (scl [-50,-11,-28,-2,87],[168,460]),
  (scl [-22,-2,98],[168,462]),
  (scl [-50,-11,-14,-23,-32,-2],[168,463]),
  (scl [-50,-11,-23,-2,113],[168,464]),
  (scl [-11,-14,-23,-2,112],[168,465]),
  (scl [-50,-11,-23,-2,114],[168,466]),
  (scl [-50,-11,-23,-2,116],[168,468]),
  (scl [-62,-14,-96],[168,471]),
  (scl [-51,-11,-14,-29,-2],[168,473]),
  (scl [-52,-11,-14,-29,-2],[168,474]),
  (scl [-14,-32,-28],[168,475]),
  (scl [-43,2],[168,476]),
  (scl [-50,-65,-14,43],[168,477]),
  (scl [-50,-62,-11,-71,-14],[168,478]),
  (scl [-14,-21,-38,-83],[168,482]),
  (scl [-50,-11,-14,-21,-39,-83],[168,487]),
  (scl [-49,-11,-14,-40,-22],[168,489]),
  (scl [-45,-11,-14,-40,-22],[168,490]),
  (scl [-50,-11,-63,-14,-39,-22],[168,491]),
  (scl [-50,-62,-11,-14,-39,-22],[168,492]),
  (scl [-49,-11,-14,-39,-22],[168,493]),
  (scl [-49,-44,-22],[168,495]),
  (scl [-44,-45,-22],[168,496])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  (scl [-44,-11,-83,97],[168,498]),
  (scl [-44,-11,-14,-83,95],[168,499]),
  (scl [-44,-11,-14,-21,39,-83],[168,500]),
  (scl [-11,-14,-21,-39,44,-83],[168,503]),
  (scl [-52,-11,-42,-21,31],[168,510]),
  (scl [-50,-42,-21,83],[168,511]),
  (scl [-11,-42,86],[168,512]),
  (scl [-50,-15,-21,-40,-83],[168,514]),
  (scl [-51,-48,-11,-21,-26,-84],[168,516]),
  (scl [-48,-11,-68,-21,-26,-84],[168,517]),
  (scl [-48,-11,-66,-21,-26,-84],[168,518]),
  (scl [-52,-50,-11,-15,-2,-98],[168,520]),
  (scl [-11,-46,-15,-2,-98],[168,521]),
  (scl [-49,-11,-98],[168,522]),
  (scl [-45,-11,-98],[168,523]),
  (scl [-52,-47,-11,-15,-98],[168,524]),
  (scl [-50,-11,-19,-29,-69,-2],[168,525]),
  (scl [-67,-11,-19,-2],[168,526]),
  (scl [-11,-66,-19,-2],[168,527]),
  (scl [-50,-11,-63,-31,-29,-98],[168,530]),
  (scl [-50,-62,-11,-31,-29,-98],[168,531]),
  (scl [-64,-50,-11,-31,-29,-98],[168,532]),
  (scl [-139,-141,-142],[533,169,114,145,166,13,15,171,170,14]),
  (scl [-132,-141,-142],[533,169,167,551,569,584,68,131,104,160,165,12,13,171,201,14,184,200,19,176,431,18,544,427,428,205,233,554,555,1]),
  (scl [-141,-142],[533,169,695,696,15,170,173,562,314,22,282,19,113,144,13,14,171]),
  (scl [-136,-13,-15,-142],[533,169,171,13,174,314,562,112,111,22,248,331,593,353,354,578,18]),
  (scl [-13,-15,-142],[169,533,574,314,562,173,171,13,698,19,534,183,281,282,258,356,246,22,177,109,181,17]),
  (scl [-130,-15,-142],[170,699,14,314,562,173,83,84,19,22,282])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  (scl [-35,-15,-142],[533,169,700,13,201,170,699,14,314,562,176,183,282,175,256,22,18,142]),
  (scl [-32,134,25,-15],[574,207,548,549,550,17]),
  (scl [33,32,135,30,-15],[177,18]),
  (scl [-15,-142],[169,533,584,569,551,167,574,170,173,562,314,699,14,700,13,196,201,701,19,143,52,137,140,22,12,702,703,181,182,544,217,578,233,555,17,623,621,622,554,2]),
  (scl [-28,-33,-11,-2,136],[578,341,544,555,233,427,554,558,1,6,436,513,19]),
  (scl [-33,-11,-2,139,136,134],[574,196,181,544,217,578,341,705,17,588,257,283,604,677,19,576,271,22]),
  (scl [-35,33,-11,135],[201,176,175,18]),
  (scl [-131,-132,-142],[533,169,167,551,569,584,45,76,121,124,128,130,12,13,201,706,707,19,210,211,18]),
  (scl [-11,33,136,-142],[584,569,551,167,704,15,708,697,171,14,200,19,271,282,204,431,707,159,59,22,12,252,327,279,24,472,650,437,397,295,379,436,294,1]),
  (scl [-83,-53,-35,-2,11,131],[575,323,379,614,324,376,14,556,304,3]),
  (scl [-35,-2,139,135,133,11,33,131],[538,536,176,212,271,282,606,22,575,190,214,710,558,16,539,229,18,178]),
  (scl [33,136,-142],[169,533,584,569,551,167,704,15,708,709,13,36,89,97,103,12,711,19,200,210,211,14,18,174]),
  (scl [-34,134,-33,131],[574,217,181,535,200,283,14,17,245]),
  (scl [11,136,-142],[169,533,584,569,551,167,712,704,15,708,13,36,94,103,12,713,19,271,282,22,575,710,559,205,14]),
  (scl [136,-142],[584,569,551,167,704,15,708,712,714,171,14,200,19,271,282,205,431,705,12,661,67,432,22,614,607]),
  (scl [-33,-142],[533,169,167,551,569,584,704,15,715,64,12,708,101,13,171,14,327,184,164,697,578,544,341,233,555,677,326,470,461,22,252,24,603,323,430,1]),
  (scl [-19,-50,-14,-29,-2],[632,633,634,635,636,637,5]),
  (scl [-132,-142],[574,167,551,569,584,533,169,708,715,163,164,101,64,155,158,13,12,171,196,201,14,184,320,716,18,207,548,321,353,660,398,17,658,659,610,611,22,21,425,717]),
  (scl [-142],[704,15,718]),
  (scl [-19,-29,-2,-14],[611,610,327,320,170,15,200,600,601,606,609,717,418,633,19,472,21,313,657,161,162,22,24,252]),
  (scl [-35,-139,22,19,-29,-14],[169,533,538,536,542,197,181,170,15,202,184,176,212,18,96,148,13,16,545]),
  (scl [-139,22,19,-29,-14],[169,533,538,536,542,197,181,170,15,202,200,184,721,19,150,157,99,18,13,384,545,16]),
  (scl [-11,-29,-2,-14],[720,638,651,722,425,658,659,22]),
  (scl [-136,-29,-2,-14],[533,169,538,536,723,13,720,638,651,542,197,181,170,15,202,184,86,95,18,321,384,233,16]),
  (scl [-29,-2,-14],[200,720,638,425,651,722,724,19,271,282,22]),
  (scl [21,133,23,-26,22,-35,-2],[538,536,606,212,324,16,294]),
  (scl [-21,-53,-35,-2,-14],[575,233,555,554,558,461,376,430,1]),
  (scl [-53,-35,-2,-14],[169,533,606,638,651,279,176,327,170,15,202,184,252,575,577,214,727,324,726,294,578,295,18,85,149,13,24,437,472,650])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC7 : List Step := [
  (scl [-133,21,-139,32,-14],[169,533,170,15,202,184,148,88,18,13,544]),
  (scl [-11,21,-35,-2,-14],[176,271,282,728,22,729,606,638,651,204,540,726]),
  (scl [21,-35,-2,-14],[169,533,574,271,282,728,22,606,638,651,281,176,725,170,15,202,184,324,614,729,730,13,93,96,18,535,216,205,726,379,17]),
  (scl [-35,-2,-14],[169,533,170,15,202,184,176,271,282,728,22,731,555,608,558,205,431,18,13,96]),
  (scl [11,-21,-2,-14],[169,533,233,470,326,318,321,200,732,19,327,170,15,202,184,13,100,99,95,22,18,252,578,24,341,472,678,323,395]),
  (scl [-83,-11,-88,-21,-2],[555,233,323,430,1]),
  (scl [-21,-2,-14],[574,200,732,19,725,327,170,15,541,233,555,318,326,470,461,733,196,429,734,558,604,603,17,154,153,24,22,252]),
  (scl [-134,23,-11,-2,-14],[538,536,725,268,637,638,651,735,544,433,200,732,19,170,15,202,184,151,146,18,16,384]),
  (scl [-27,23,-11,-2,-14],[538,536,725,268,637,638,651,735,544,433,200,732,19,170,15,202,184,187,207,16,18,147]),
  (scl [-26,23,-11,-2,-14],[538,536,725,268,637,638,651,735,544,433,200,732,19,170,15,202,184,194,548,16,18,147]),
  (scl [23,-11,-2,-14],[574,538,536,725,268,637,638,651,735,544,433,196,200,732,19,170,15,202,184,736,737,738,17,367,660,16,18,147]),
  (scl [-32,-11,-2,-14],[574,739,469,319,561,560,214,196,735,324,398,200,732,19,725,320,170,15,207,652,17,21,152]),
  (scl [-11,-2,-14],[735,324,398,200,732,19,320,170,15,202,184,544,739,560,561,467,654,469,602,740,18,156,21,653,655,656,11]),
  (scl [-32,-2,-14],[533,169,574,538,536,170,15,200,732,19,741,13,91,86,735,725,207,546,548,384,660,17,213,310,317,16]),
  (scl [-26,-2,-14],[533,169,719,735,324,398,570,170,15,200,732,19,741,13,95,202,184,742,18,578,383,99,628,22,616,619,627,625,626,25]),
  (scl [-2,-14],[169,533,574,719,170,15,202,200,184,570,725,732,19,735,324,398,741,13,99,91,95,742,18,535,217,578,383,743,17,620,22,616,619,615,617,618,25]),
  (scl [-52,-18,-28,-14],[167,551,569,584,169,533,744,12,170,15,200,282,624,19,558,33,433,13]),
  (scl [-51,-18,-28,-14],[167,551,569,584,169,533,660,744,661,12,170,15,202,200,184,271,326,19,398,33,56,61,63,13,18,433,370,270,272,369,558,504,505,506,21,24,662]),
  (scl [-11,-21,-53,26,-28,-14],[167,551,569,584,744,661,558,590,664,374,660,247,244,12,170,15,202,200,184,434,204,306,437,19,430,56,60,61,614,398,18,679,270,272,253,21,451,665,20]),
  (scl [-35,11,-14,-53,-21,-83],[376,607]),
  (scl [-21,-53,26,-28,-14],[167,551,569,584,169,533,744,12,170,15,200,558,747,13,33,19,748]),
  (scl [-53,-18,26,-28,-14],[167,551,569,584,169,533,660,744,661,12,170,15,202,200,184,252,749,433,13,33,35,32,19,18,205,607,375,614,393,394,325,24,662]),
  (scl [-139,26,-14],[167,551,569,584,169,533,744,12,170,15,200,62,34,19,13,204]),
  (scl [-18,52,26,-28,-14],[751,746,750,22]),
  (scl [-135,26,-14],[167,551,569,584,169,533,744,12,170,15,200,56,32,19,13,204]),
  (scl [26,-28,-14],[660,202,184,753,18,578,745,752]),
  (scl [-50,137,42,-11,-28,-14],[434,754,312,247,244,744,661,451,453,479,20]),
  (scl [-40,50,138,47,-11,-33],[272,270,488,308,21])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC8 : List Step := [
  (scl [39,40,137,-83,-21,-11,-28,-14],[744,661,590,437,430,614,679,434,754,312,247,244,675,20]),
  (scl [-44,-83,-21,-11,-28,-14],[673,674,501,502,364,4]),
  (scl [-136,-11,-33,-28,-14],[167,551,569,584,578,754,604,544,758,676,744,661,590,437,430,614,679,398,434,312,247,244,12,170,15,60,61,755,20,756]),
  (scl [-11,-33,-28,-14],[167,551,569,584,578,746,745,754,312,247,244,744,661,12,170,15,200,434,544,604,590,437,430,614,398,679,758,676,759,19,607,22,65,66,755,20,756]),
  (scl [-33,-28,-14],[167,551,569,584,169,533,754,744,12,170,15,200,578,745,746,760,13,34,33,22,19,205,607,748,378]),
  (scl [-18,-28,-14],[167,551,569,584,533,169,170,15,744,12,660,202,184,761,18,32,13,200,56,19,282,58,271,22,306,57,754,433,604,381,757]),
  (scl [-28,-14],[167,551,569,584,169,533,538,536,744,12,170,15,202,200,184,190,214,367,660,189,761,18,56,58,32,53,57,19,13,271,282,22,306,762,16,558,381,757]),
  (scl [-44,48,-22,47,46,138],[451,671,672,21]),
  (scl [-53,-22,-32,-11,-14],[167,551,569,584,481,486,483,321,614,679,398,353,744,12,170,15,200,763,431,19,63,61,60,434,661,252,374,306,764,20,670,494,21,662,668,669,24]),
  (scl [-39,53,-29,139,-11],[313,309,22]),
  (scl [-40,-22,-32,-11,-14],[167,551,569,584,321,398,353,744,12,170,15,200,763,431,19,61,488,479,666,667,21]),
  (scl [-22,-29,-32,-11,-14],[167,551,569,584,321,614,679,744,12,170,15,200,763,431,19,62,60,434,661,483,486,481,765,766,767,20,484,485,22]),
  (scl [18,-11,134,-14],[167,551,569,584,574,538,536,744,12,170,15,200,763,431,19,63,62,61,56,54,196,661,202,184,578,18,207,548,321,353,384,17,398,197,545,768,16,609,612,637,311,480,22,252,374,251,21,662,663,24]),
  (scl [-11,134,-14],[574,763,196,769,537,542,433,17,588,604]),
  (scl [134,-14],[167,551,569,584,169,533,574,763,744,12,170,15,202,200,184,770,13,34,33,32,19,176,271,281,282,18,22,535,181,205,17,588,607,378]),
  (scl [-14],[584,569,551,167,169,533,170,200,15,744,12,763,771,55,31,19,13,431]),
  (scl [-50,-112,-2,-71,-11],[265,264,567,568,9]),
  (scl [-35,46,-2,-135,28,-11],[772,171,14,271,282,575,22,123,141,15,566,183,564,565,263,773,269,21]),
  (scl [-2,-26,28,21,-11],[772,538,536,544,201,257,548,18,283,194,193,433,171,14,599,774,19,139,122,133,138,15,562,314,223,566,22,16,651,686,687,684,688,21]),
  (scl [-26,28,21,-11],[772,584,569,551,167,544,171,14,201,548,257,283,18,775,12,40,47,48,15,19,562,314,282,22]),
  (scl [-15,-128,35,33,-11],[772,171,14,201,196,173,177,19,46,47,702,18]),
  (scl [-128,35,33,-11],[772,171,14,201,777,15,40,41,19,210,211,18]),
  (scl [-34,135,33,30],[210,211,18]),
  (scl [-98,-50,-29,-31,141,-11],[693,694,529,692,24]),
  (scl [-31,133,138,141,134,139,28,21,-11],[772,167,551,569,584,574,538,536,719,544,776,204,778,12,570,433,438,196,208,329,354,371,17,197,610,611,528,21,780,651,16,418,690,691,689,766,25,382]),
  (scl [-19,-50,-29,139,-2,-11],[772,719,570,438,418,690,691,689,766,25,382]),
  (scl [19,-29,-32,133,139,-2,18,21],[538,536,197,384,425,16,385,386,22]),
  (scl [135,-132,28,21,-11],[772,167,551,569,584,574,544,776,204,778,12,433,171,14,201,196,779,19,126,118,127,125,116,781,18,207,353,17,610,611,783,601,418,782,766,21,374])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC9 : List Step := [
  (scl [-132,28,21,-11],[772,167,551,569,584,574,544,776,204,778,12,171,14,196,784,122,123,117,19,543,284,288,290,17,22,425]),
  (scl [-29,-135,28,21,-11],[772,167,551,569,584,538,536,544,776,204,778,12,785,15,562,314,173,19,171,14,139,22,519,467,609,138,133,566,433,224,610,611,16,651,685,684,688,21]),
  (scl [134,28,21,-11],[772,167,551,569,584,574,538,536,776,204,785,15,173,19,544,177,314,562,778,12,433,171,14,201,196,702,18,139,133,22,609,519,467,786,17,187,315,16]),
  (scl [28,21,-11],[772,584,569,551,167,538,536,544,433,171,14,201,776,204,778,12,785,15,173,562,314,19,787,134,136,132,703,22,384,547,609,519,16,467]),
  (scl [135,-133,33,-11],[772,171,14,201,196,707,779,19,116,132,15,702,703]),
  (scl [-133,21,-11],[772,788,497,544,171,14,789,115,133,15,173,183,19]),
  (scl [-48,21,-11],[536,538,772,171,14,433,788,214,190,367,790,16,543,606,19,243,15,126,609,370,374,22]),
  (scl [21,-11],[772,538,536,584,569,551,167,171,14,433,544,788,190,214,367,790,16,543,243,600,601,606,612,15,778,19,125,791,12,649,391,21]),
  (scl [18,-132,-46,-11],[772,584,569,551,167,354,353,792,171,14,201,578,18,40,12,429,233]),
  (scl [-135,-132,-46,47,-11],[772,584,569,551,167,793,354,792,171,14,122,40,123,12,570,555,599,341,383,579,677,22,19,288]),
  (scl [-2,51,53,-33,-18,-132,31,-28,-11],[772,792,171,14,705,341,126,677,22]),
  (scl [-132,-46,138,47,50,-28,-11],[772,584,569,551,167,719,360,359,354,353,792,558,247,643,171,14,438,434,201,793,794,18,756,253,368,795,12,661,44,41,42,22,282,616,619,677,19,20,605,673,25,365]),
  (scl [-46,138,47,50,-28,-11],[584,569,551,167,792,545,268,354,359,796,15,183,254,778,12,233,407,429]),
  (scl [-45,-28,-11],[772,584,569,551,167,171,14,270,649,12,778,534,707,15,40]),
  (scl [-128,33,-132,-11],[772,171,14,778,40,707]),
  (scl [33,-132,-48,-28,-11],[772,584,569,551,167,374,370,792,558,171,14,201,799,12,233,555,554,430,435,429,608,2,6,546,613,589,513,22,18,19,139]),
  (scl [-132,-48,-28,-11],[772,584,569,551,167,374,370,171,14,800,578,613,22,126,44,705,12]),
  (scl [-48,-28,-11],[772,584,569,551,167,792,545,268,171,14,370,374,801,15,173,566,183,12,19,778,51,578,22,613]),
  (scl [-15,33,-28,-11],[772,584,569,551,167,792,545,268,171,14,201,173,562,314,183,550,177,703,19,778,139,12,22,233,677,435]),
  (scl [33,-28,-11],[772,584,569,551,167,792,558,171,14,201,803,15,799,12,233,555,554,734,430,435,429,436,2,6,546,589,513,18,19,122]),
  (scl [138,47,50,-28,-11],[804,272,802,798,797,21]),
  (scl [-132,-138,-33,-11],[772,584,569,551,167,171,14,43,119,125,129,12,706]),
  (scl [-138,-28,-11],[772,584,569,551,167,804,792,558,545,268,171,14,806,15,173,183,254,19,50,12,427,233,555,554,2,586]),
  (scl [-136,-47,-28,-11],[167,551,569,584,719,772,792,558,438,448,509,804,578,340,25,508,435,338,341,661,12,446,307,247,643,171,14,434,41,51,49,15,562,314,254,22,587,515,20,502]),
  (scl [-47,-28,-11],[772,719,584,569,551,167,804,578,792,558,171,14,438,340,448,509,25,605,508,341,435,12,614,808,19,534,271,282,607,15,22,44]),
  (scl [-51,136],[271,288,19]),
  (scl [-53,137,136,-28,-11],[792,558,804,705,661,590,437,430,614,679,807,809,805,451,247,643,434,306,607,19,645,646,20]),
  (scl [-132,136,-28,-11],[772,167,551,569,584,810,792,558,804,705,661,590,437,430,614,679,12,807,809,805,451,247,643,171,14,434,44,42,811,22,282,309,19,647,645,20])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC10 : List Step := [
  (scl [136,-28,-11],[792,545,268,812,15,173,183,19]),
  (scl [-86,-31,-83,-11],[792,614,430,586,437,2]),
  (scl [-15,-28,-11],[772,584,569,551,167,813,807,809,805,451,804,792,558,247,643,171,14,434,562,314,254,680,814,555,679,591,12,661,587,49,51,20,22,309]),
  (scl [-28,-11],[772,584,569,551,167,792,171,14,558,804,578,809,813,815,15,41,127,12,570,555,341,383,814,795,504,505,506,507,24]),
  (scl [-47,69,-26,-18,-42,-11],[772,719,792,438,340,448,639,25]),
  (scl [-136,-33,52,-42,-132,-11],[772,584,569,551,167,574,806,578,272,270,217,679,614,792,816,588,678,545,171,14,196,41,126,118,12,17,570,599,449,817,21,383,681,22]),
  (scl [47,-43,-33,52,-42,-132,-11],[772,574,719,661,818,810,806,578,272,270,217,679,614,792,816,588,678,545,171,14,438,196,383,22,120,17,283,599,449,19,21,439,682,683,25]),
  (scl [-43,-33,52,-42,-132,-11],[818,578,679,614,792,819,648,19,204,449,817]),
  (scl [-33,52,-42,-132,-11],[772,584,569,551,167,574,679,614,792,816,588,678,545,171,14,196,217,270,272,578,806,818,810,820,570,12,44,39,22,17,374,253,440,21,817]),
  (scl [31,-42,-132,-11],[772,584,569,551,167,679,614,816,792,171,14,201,677,821,799,12,570,429,546,18,122,123,810,22,575,383,19,648]),
  (scl [-31,-132,-11],[772,574,816,792,545,171,14,196,178,208,210,257,19,17,118]),
  (scl [-47,-132,-11],[574,167,551,569,584,772,719,171,14,792,823,822,435,233,12,44,41,810,816,799,217,545,196,39,17,283,19,282,22,306,312,578,42,661,643,438,434,340,446,448,445,20,641,640,25]),
  (scl [-132,-11],[772,584,569,551,167,574,719,816,792,643,545,171,14,438,434,196,823,822,435,233,12,661,799,43,41,44,39,42,217,270,272,810,17,283,312,19,282,22,374,306,253,824,21,451,453,442,441,20,644,642,25]),
  (scl [-128,-11],[772,574,825,15,173,792,545,268,183,19,816,171,14,196,46,778,217,182,17]),
  (scl [-27,-11],[772,167,551,569,584,792,826,12,233,435,825,15,426,173,545,268,183,19,314,562,171,14,201,208,217,677,18,22,139]),
  (scl [-11],[772,584,569,551,167,574,171,196,201,14,792,545,268,816,588,825,15,173,183,19,826,12,233,566,429,426,435,407,678,312,359,827,17,134,135,703,270,272,254,21,329]),
  (scl [130],[828,533,169,13]),
  (scl [-27,32,-15,135],[208,217,372,18]),
  (scl [25,-15,135,134,28,26],[574,702,830,17,181,215,18,177]),
  (scl [-15,135,26,134,28],[831,535,218,585,18,177]),
  (scl [-131,28,-136,26],[829,72,77,79,15,832]),
  (scl [-31,48,50,-2,138,134,25,45,28,26],[574,208,354,329,17,21,611]),
  (scl [-32,-2,139,133,138,134,-13,28,26],[574,352,225,356,242,207,546,322,353,17,233,611,783,21,601]),
  (scl [-33,134,25,28,26],[574,181,217,17]),
  (scl [-27,31,33,-13,-136],[829,584,569,551,167,538,536,174,187,207,18,95,105,38,110,15,12,562,314,246,315,316,553,22,593,16,609]),
  (scl [-135,22,21,-29,-136],[829,538,536,542,197,95,105,15,224,231,16]),
  (scl [31,134,28,-136,26],[772,574,829,584,569,551,167,833,14,356,836,174,837,17,552,563,838,832,18,15,98,33,86,99,12,835]),
  (scl [134,28,-136,26],[772,829,584,569,551,167,833,14,356,242,836,839,177,15,98,33,12,225,352,834])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC11 : List Step := [
  (scl [28,-136,26],[829,772,833,14,174,840,106,91,107,15,562,314,22,248,331,593,353,354,578,18]),
  (scl [-15,-13,-28,-136],[829,538,536,584,569,551,167,245,310,559,229,174,367,214,190,550,703,105,38,16,12,233,555,556,557,558,554,7]),
  (scl [-13,-28,-136],[829,584,569,551,167,538,536,367,214,190,174,245,229,559,310,842,15,33,95,86,12,16,554,233,555,556,558,322,3,18,589]),
  (scl [-28,-136],[828,167,551,569,584,829,772,843,14,72,28,82,79,81,15,12,562,314,550,22,623,323,379,614,395,578,703,249,275,277,571,631,630,629,21]),
  (scl [-136,26],[841,844]),
  (scl [-15,-28,136],[173,534,19]),
  (scl [-34,-2,139,-28,51],[290,573,22]),
  (scl [-30,-35,-2,133,-28],[538,536,606,367,214,190,539,16,233,555,558,554,571,572,8]),
  (scl [13,-28,26],[772,829,584,569,551,167,845,846,15,810,14,75,74,73,69,26,71,12,847,19,176,282,178,278,279,583,22,252,580,24,848,18,578,273,274,250,301,581,582,23]),
  (scl [-131,-2,32,-13,-132,-28],[829,538,536,570,245,310,559,229,174,367,214,190,69,71,16,18,233,555,556,558,554,355,3]),
  (scl [-21,-31,-2,-13,-28],[570,245,233,555,556,558,554,355,3]),
  (scl [-31,-2,-13,-132,-28],[538,536,829,352,225,245,310,229,242,367,214,190,354,329,851,16,330,87,21]),
  (scl [-2,-35,-13,-132,-28,51],[829,538,536,828,282,176,245,310,559,229,174,367,214,190,850,852,18,85,96,16,22,558,710]),
  (scl [-35,-13,-132,-28,51],[584,569,551,167,829,559,245,174,176,282,853,12,661,32,34,18,22,357]),
  (scl [-28,26],[829,584,569,551,167,845,810,846,15,849,174,559,854,19,779,96,32,847,12]),
  (scl [-135,33,-128,136],[829,772,32,27,15,14,173,177,19,246,183]),
  (scl [-13,33,-128,26],[829,574,538,536,845,856,855,174,356,779,19,176,212,281,606,703,15,30,31,17,197,542,552,563,16]),
  (scl [-131,-128,136],[829,810,26,29,15,173,562,19,22,282]),
  (scl [-128,26],[772,829,855,845,810,858,14,356,857,578,836,593,31,37,15,562,248,22]),
  (scl [-15,-13,26],[167,551,569,584,829,859,12,352,225,855,356,242,845,810,173,562,19,282,183,22,227,269,226,246,21,177,108,836]),
  (scl [-139,-13,26],[167,551,569,584,829,860,15,859,12,352,225,855,356,242,174,845,96,102,93,836,834,779,18,19,176]),
  (scl [-35,139,26],[167,551,569,584,859,12,855,845,810,282,575,22]),
  (scl [-13,26],[167,551,569,584,574,829,859,12,855,845,810,174,242,356,225,352,860,15,861,862,19,543,284,290,22,425,17,90,92,779,272,578,253,21,592,358]),
  (scl [139,26],[167,551,569,584,772,829,574,863,14,859,12,855,845,810,862,19,173,543,284,290,15,22,71,70,425,17,535,218,779]),
  (scl [26],[772,829,855,863,14,864,73,80,78,15,832]),
  (scl [-32],[865,548]),
  (scl [-31],[865,257]),
  (scl [-30],[865,276])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC12 : List Step := [
  (scl [-34],[865,283]),
  (scl [-136,-139],[865,866,868,867,829,110,99,18,15,182]),
  (scl [-131,-139],[865,866,868,867,829,73,80,15,18,182]),
  (scl [-139],[869,865,772,870,19,258,14,871]),
  (scl [-15],[872,868,866,869,829,772,584,569,551,167,865,562,314,182,22,703,282,19,79,38,14,12,331,599]),
  (scl [132],[873,15]),
  (scl [-135],[829,874,869,772,865,95,71,19,14,258]),
  (scl [33],[875,866,868,867,18]),
  (scl [-45],[876,270]),
  (scl [-49],[876,272]),
  (scl [18],[876,578]),
  (scl [-13],[869,829,874,584,569,551,167,865,877,878,872,879,258,598,593,19,98,33,100,12,599,592,225,352,331,21,339,22,252,251,24,597,596,594,595,10]),
  (scl [131],[880,772,14]),
  (scl [-136],[881,874,829,72]),
  (scl [-128],[881,882,858]),
  (scl [-51],[882,810]),
  (scl [35],[882,869,19]),
  (scl [2],[883,167,551,569,584,12]),
  (scl [-52],[885,282]),
  (scl [-53],[886,885,772,865,576]),
  ([],[888,887,872,884,22])
]
noncomputable def traceTable : List Step := [traceTableC0,traceTableC1,traceTableC2,traceTableC3,traceTableC4,traceTableC5,traceTableC6,traceTableC7,traceTableC8,traceTableC9,traceTableC10,traceTableC11,traceTableC12].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC0 : conflictTableC0.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC1 : conflictTableC1.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC2 : conflictTableC2.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC3 : conflictTableC3.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC4 : conflictTableC4.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC5 : conflictTableC5.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC6 : conflictTableC6.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC7 : conflictTableC7.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC8 : conflictTableC8.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC9 : conflictTableC9.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC10 : conflictTableC10.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC11 : conflictTableC11.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC12 : conflictTableC12.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC13 : conflictTableC13.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC14 : conflictTableC14.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC15 : conflictTableC15.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC16 : conflictTableC16.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC17 : conflictTableC17.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC18 : conflictTableC18.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC19 : conflictTableC19.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC20 : conflictTableC20.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC21 : conflictTableC21.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC22 : conflictTableC22.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem allConflicts : ∀ row ∈ conflictTable, certifyRow rows 127 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC0 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC1 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC2 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC3 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC4 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC5 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC6 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC7 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC8 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC9 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC10 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC11 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC12 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC13 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC14 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC15 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC16 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC17 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC18 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC19 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC20 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC21 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC22 row hrow)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem replayOK : replay (initial .empty 1 (clauses baseTable conflictTable)) ((clauses baseTable conflictTable).length+1) traceTable = true := by decide +kernel
theorem noModel (x : Row 7) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 127 x b) c) : False :=
  no_model rows 127 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K8L010
namespace FLTrial.K8L010
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 8) rows 127 s)
noncomputable def source0 : List Source := [
  .ray [0,2,3,4,5,6,7,8] [⟨83,-1⟩,⟨84,-2⟩,⟨85,-1⟩,⟨86,-2⟩,⟨87,-1⟩,⟨88,-2⟩],
  .ray [0,2,3,4,5,6,7,9] [⟨83,-1⟩,⟨84,-2⟩,⟨85,-1⟩,⟨86,-2⟩,⟨87,-1⟩,⟨95,-1⟩],
  .ray [0,2,3,4,5,6,8,9] [⟨83,-1⟩,⟨84,-2⟩,⟨85,-1⟩,⟨86,-2⟩,⟨96,-2⟩,⟨95,-1⟩],
  .ray [0,2,3,5,6,7,8,9] [⟨83,-1⟩,⟨99,-1⟩,⟨98,-2⟩,⟨97,-1⟩,⟨96,-2⟩,⟨95,-1⟩],
  .ray [0,2,4,5,6,7,8,9] [⟨71,-2⟩,⟨99,-1⟩,⟨98,-2⟩,⟨97,-1⟩,⟨96,-2⟩,⟨95,-1⟩],
  .ray [0,2,3,4,5,6,7,10] [⟨83,-1⟩,⟨84,-2⟩,⟨85,-1⟩,⟨86,-2⟩,⟨87,-1⟩,⟨112,-2⟩],
  .ray [0,2,3,4,5,6,8,10] [⟨83,-1⟩,⟨84,-2⟩,⟨85,-1⟩,⟨86,-2⟩,⟨96,-2⟩,⟨112,-2⟩],
  .ray [0,2,3,4,5,6,9,10] [⟨83,-1⟩,⟨84,-2⟩,⟨85,-1⟩,⟨86,-2⟩,⟨113,-1⟩,⟨112,-2⟩],
  .ray [0,2,4,5,6,7,8,10] [⟨71,-2⟩,⟨99,-1⟩,⟨98,-2⟩,⟨97,-1⟩,⟨96,-2⟩,⟨112,-2⟩],
  .ray [0,2,4,5,6,7,9,10] [⟨71,-2⟩,⟨99,-1⟩,⟨98,-2⟩,⟨97,-1⟩,⟨113,-1⟩,⟨112,-2⟩],
  .ray [0,2,5,6,7,8,9,10] [⟨116,-1⟩,⟨72,-2⟩,⟨114,-1⟩,⟨115,-2⟩,⟨113,-1⟩,⟨112,-2⟩],
  .fresh 0 [⟨1,1⟩,⟨2,1⟩,⟨3,1⟩,⟨4,1⟩,⟨5,1⟩],
  .fresh 2 [⟨10,1⟩,⟨11,1⟩,⟨12,1⟩],
  .fresh 3 [⟨13,1⟩,⟨14,1⟩],
  .fresh 4 [⟨15,1⟩],
  .fresh 5 [⟨16,1⟩,⟨17,1⟩,⟨18,1⟩,⟨19,1⟩,⟨20,-1⟩,⟨21,-1⟩,⟨22,-1⟩,⟨23,-1⟩]
]
set_option maxHeartbeats 0 in
theorem oksource0 : source0.all checkSource = true := by decide +kernel
noncomputable def source1 : List Source := [
  .fresh 6 [⟨24,1⟩,⟨25,1⟩,⟨26,1⟩,⟨27,-1⟩,⟨28,-1⟩,⟨29,-1⟩],
  .fresh 7 [⟨30,1⟩,⟨31,1⟩,⟨32,-1⟩,⟨33,-1⟩],
  .fresh 8 [⟨34,1⟩,⟨35,-1⟩],
  .fresh 9 [⟨36,1⟩,⟨37,1⟩,⟨38,1⟩,⟨39,-1⟩,⟨40,-1⟩,⟨41,-1⟩,⟨42,-1⟩,⟨43,-1⟩,⟨44,-1⟩],
  .fresh 10 [⟨45,1⟩,⟨46,1⟩,⟨47,-1⟩,⟨48,-1⟩,⟨49,-1⟩,⟨50,-1⟩],
  .fresh 11 [⟨51,1⟩,⟨52,-1⟩,⟨53,-1⟩],
  .fresh 12 [⟨54,1⟩,⟨55,1⟩,⟨56,-1⟩,⟨57,-1⟩,⟨58,-1⟩,⟨59,-1⟩,⟨60,-1⟩,⟨61,-1⟩],
  .fresh 13 [⟨62,1⟩,⟨63,-1⟩,⟨64,-1⟩,⟨65,-1⟩],
  .fresh 14 [⟨66,1⟩,⟨67,-1⟩,⟨68,-1⟩,⟨69,-1⟩,⟨70,-1⟩],
  .capacity [0,2,3,4],
  .capacity [0,2,3,7],
  .capacity [0,2,3,8],
  .capacity [0,2,3,11],
  .capacity [0,2,4,5],
  .capacity [0,2,4,6],
  .capacity [0,2,4,7]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .capacity [0,2,4,8],
  .capacity [0,2,4,11],
  .capacity [0,2,4,13],
  .capacity [0,2,4,14],
  .capacity [0,2,6,11],
  .capacity [0,2,7,8],
  .capacity [0,3,4,6],
  .capacity [0,3,4,7],
  .capacity [0,3,4,8],
  .capacity [0,3,4,9],
  .capacity [0,3,4,10],
  .capacity [0,3,4,11],
  .capacity [0,3,4,14],
  .capacity [0,3,6,8],
  .capacity [0,3,7,8],
  .capacity [0,3,7,11]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .capacity [0,3,8,9],
  .capacity [0,3,8,10],
  .capacity [0,3,8,11],
  .capacity [0,3,8,14],
  .capacity [0,4,5,7],
  .capacity [0,4,5,8],
  .capacity [0,4,6,8],
  .capacity [0,4,7,8],
  .capacity [0,4,7,9],
  .capacity [0,4,7,11],
  .capacity [0,4,7,14],
  .capacity [0,4,8,9],
  .capacity [0,4,8,10],
  .capacity [0,4,8,11],
  .capacity [0,4,8,13],
  .capacity [0,4,8,14]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [0,4,9,11],
  .capacity [0,4,10,11],
  .capacity [0,4,11,14],
  .capacity [0,4,13,14],
  .capacity [2,3,4,5],
  .capacity [2,3,4,6],
  .capacity [2,3,4,7],
  .capacity [2,3,4,8],
  .capacity [2,3,4,11],
  .capacity [2,3,4,12],
  .capacity [2,3,4,13],
  .capacity [2,3,4,14],
  .capacity [2,3,6,8],
  .capacity [2,3,6,11],
  .capacity [2,3,7,8],
  .capacity [2,3,7,11]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List Source := [
  .capacity [2,3,8,10],
  .capacity [2,3,8,11],
  .capacity [2,3,8,14],
  .capacity [2,3,11,14],
  .capacity [2,4,5,7],
  .capacity [2,4,5,8],
  .capacity [2,4,5,10],
  .capacity [2,4,5,11],
  .capacity [2,4,5,14],
  .capacity [2,4,6,7],
  .capacity [2,4,6,8],
  .capacity [2,4,6,10],
  .capacity [2,4,6,11],
  .capacity [2,4,6,14],
  .capacity [2,4,7,8],
  .capacity [2,4,7,11]
]
set_option maxHeartbeats 0 in
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def source6 : List Source := [
  .capacity [2,4,7,14],
  .capacity [2,4,8,10],
  .capacity [2,4,8,11],
  .capacity [2,4,8,13],
  .capacity [2,4,8,14],
  .capacity [2,4,10,11],
  .capacity [2,4,11,14],
  .capacity [2,4,13,14],
  .capacity [2,5,7,8],
  .capacity [2,6,7,8],
  .capacity [2,6,8,11],
  .capacity [2,6,10,11],
  .capacity [2,6,11,14],
  .capacity [2,7,8,11],
  .capacity [2,7,8,14],
  .capacity [2,8,11,14]
]
set_option maxHeartbeats 0 in
theorem oksource6 : source6.all checkSource = true := by decide +kernel
noncomputable def source7 : List Source := [
  .capacity [2,8,13,14],
  .capacity [2,11,13,14],
  .capacity [3,4,5,7],
  .capacity [3,4,5,8],
  .capacity [3,4,6,7],
  .capacity [3,4,6,8],
  .capacity [3,4,6,10],
  .capacity [3,4,6,11],
  .capacity [3,4,6,14],
  .capacity [3,4,7,8],
  .capacity [3,4,7,11],
  .capacity [3,4,7,14],
  .capacity [3,4,8,10],
  .capacity [3,4,8,11],
  .capacity [3,4,8,13],
  .capacity [3,4,8,14]
]
set_option maxHeartbeats 0 in
theorem oksource7 : source7.all checkSource = true := by decide +kernel
noncomputable def source8 : List Source := [
  .capacity [3,4,10,11],
  .capacity [3,4,11,14],
  .capacity [3,4,13,14],
  .capacity [3,5,6,8],
  .capacity [3,5,7,8],
  .capacity [3,6,7,8],
  .capacity [3,6,8,10],
  .capacity [3,6,8,11],
  .capacity [3,6,8,14],
  .capacity [3,7,8,10],
  .capacity [3,7,8,11],
  .capacity [3,7,8,14],
  .capacity [3,7,10,11],
  .capacity [3,7,11,14],
  .capacity [3,8,11,14],
  .capacity [3,8,13,14]
]
set_option maxHeartbeats 0 in
theorem oksource8 : source8.all checkSource = true := by decide +kernel
noncomputable def source9 : List Source := [
  .capacity [3,11,13,14],
  .capacity [4,5,6,8],
  .capacity [4,5,7,8],
  .capacity [4,5,7,11],
  .capacity [4,5,7,13],
  .capacity [4,5,8,11],
  .capacity [4,6,7,8],
  .capacity [4,6,8,10],
  .capacity [4,6,8,11],
  .capacity [4,6,8,13],
  .capacity [4,6,8,14],
  .capacity [4,7,8,10],
  .capacity [4,7,8,11],
  .capacity [4,7,8,14],
  .capacity [4,7,11,14],
  .capacity [4,7,13,14]
]
set_option maxHeartbeats 0 in
theorem oksource9 : source9.all checkSource = true := by decide +kernel
noncomputable def source10 : List Source := [
  .capacity [4,8,10,11],
  .capacity [4,8,10,13],
  .capacity [4,8,10,14],
  .capacity [4,8,11,14],
  .capacity [4,8,13,14],
  .capacity [4,11,13,14]
]
set_option maxHeartbeats 0 in
theorem oksource10 : source10.all checkSource = true := by decide +kernel
noncomputable def sources : List Source := [source0,source1,source2,source3,source4,source5,source6,source7,source8,source9,source10].flatten
theorem allSources : ∀ s ∈ sources, Source.good (k := 8) rows 127 s := by
  intro s hs
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_decide_eq_true (List.all_eq_true.mp oksource0 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource1 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource2 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource3 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource4 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource5 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource6 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource7 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource8 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource9 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource10 s hm)
noncomputable def units : List Lit := scl [-1,7,-12]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem base_eq : baseTable = sources.map (Source.clause 127) ++ units.map (fun l => [l]) := by decide +kernel

theorem orderedBase (a : ℕ → ℕ) (ha : StrictMonoOn a (Set.Iio 8))
    (h0 : a 0 = 0) (hg : (range 8).gcd a = 1) (hl : 14 ≤ a 7)
    (hseven : 8 = 7 → ¬ SevenShape a)
    (hu : ∀ l ∈ units, TrueLit (assignment rows 127 (fun j => gap a j) (flagAssign a 8 127)) l) :
    17 ≤ (restrictedSumset ((range 8).image a)).card := by
  by_contra! hs
  refine noModel (fun j => gap a j) (fun j => gap_pos ha (by have := j.isLt; omega))
    (flagAssign a 8 127) ?_
  intro c hc
  rw [base_eq,List.mem_append,List.mem_map,List.mem_map] at hc
  rcases hc with ⟨s,hs',rfl⟩ | ⟨l,hl',rfl⟩
  · exact Source.sat (by decide) a ha h0 hg hl hs hseven rows 127 s (allSources s hs')
  · exact ⟨l,List.mem_singleton_self l,hu l hl'⟩

end FLTrial.K8L010

namespace FLTrial.K8L001
open FreimanLevCertified
open FreimanLevFastRup FreimanLevLinear
noncomputable def rowTableC0 : List (List Int) := [
  [1,0,-1,0,0,0,0],
  [1,0,-1,-1,0,0,0],
  [1,0,-1,-1,-1,0,0],
  [1,0,-1,-1,-1,-1,0],
  [1,0,-1,-1,-1,-1,-1],
  [1,0,0,-1,0,0,0],
  [1,0,0,-1,-1,0,0],
  [1,0,0,-1,-1,-1,0],
  [1,0,0,-1,-1,-1,-1],
  [1,0,0,0,-1,0,0],
  [1,0,0,0,-1,-1,0],
  [1,0,0,0,-1,-1,-1],
  [1,0,0,0,0,-1,0],
  [1,0,0,0,0,-1,-1],
  [1,0,0,0,0,0,-1],
  [1,1,0,-1,0,0,0],
  [1,1,0,-1,-1,0,0],
  [1,1,0,-1,-1,-1,0],
  [1,1,0,-1,-1,-1,-1],
  [0,-1,0,1,1,1,1]
]
noncomputable def rowTableC1 : List (List Int) := [
  [0,-1,0,1,0,0,0],
  [0,-1,0,1,1,0,0],
  [0,-1,0,1,1,1,0],
  [1,1,0,0,-1,0,0],
  [1,1,0,0,-1,-1,0],
  [1,1,0,0,-1,-1,-1],
  [0,-1,0,0,1,1,1],
  [0,-1,0,0,1,0,0],
  [0,-1,0,0,1,1,0],
  [1,1,0,0,0,-1,0],
  [1,1,0,0,0,-1,-1],
  [0,-1,0,0,0,1,1],
  [0,-1,0,0,0,1,0],
  [1,1,0,0,0,0,-1],
  [0,-1,0,0,0,0,1],
  [1,1,1,0,-1,0,0],
  [1,1,1,0,-1,-1,0],
  [1,1,1,0,-1,-1,-1],
  [0,-1,-1,0,1,1,1],
  [0,0,-1,0,1,1,1]
]
noncomputable def rowTableC2 : List (List Int) := [
  [0,-1,-1,0,1,0,0],
  [0,-1,-1,0,1,1,0],
  [0,0,-1,0,1,0,0],
  [0,0,-1,0,1,1,0],
  [1,1,1,0,0,-1,0],
  [1,1,1,0,0,-1,-1],
  [0,-1,-1,0,0,1,1],
  [0,0,-1,0,0,1,1],
  [0,-1,-1,0,0,1,0],
  [0,0,-1,0,0,1,0],
  [1,1,1,0,0,0,-1],
  [0,-1,-1,0,0,0,1],
  [0,0,-1,0,0,0,1],
  [1,1,1,1,0,-1,0],
  [1,1,1,1,0,-1,-1],
  [0,-1,-1,-1,0,1,1],
  [0,0,-1,-1,0,1,1],
  [0,0,0,-1,0,1,1],
  [0,-1,-1,-1,0,1,0],
  [0,0,-1,-1,0,1,0]
]
noncomputable def rowTableC3 : List (List Int) := [
  [0,0,0,-1,0,1,0],
  [1,1,1,1,0,0,-1],
  [0,-1,-1,-1,0,0,1],
  [0,0,-1,-1,0,0,1],
  [0,0,0,-1,0,0,1],
  [1,1,1,1,1,0,-1],
  [0,-1,-1,-1,-1,0,1],
  [0,0,-1,-1,-1,0,1],
  [0,0,0,-1,-1,0,1],
  [0,0,0,0,-1,0,1],
  [1,-1,0,0,0,0,0],
  [2,-1,-1,0,0,0,0],
  [3,-1,-1,-1,0,0,0],
  [4,-1,-1,-1,-1,0,0],
  [5,-1,-1,-1,-1,-1,0],
  [6,-1,-1,-1,-1,-1,-1],
  [7,-1,-1,-1,-1,-1,-1],
  [6,-1,-1,-1,-1,-1,0],
  [5,-1,-1,-1,-1,0,0],
  [4,-1,-1,-1,0,0,0]
]
noncomputable def rowTableC4 : List (List Int) := [
  [3,-1,-1,0,0,0,0],
  [2,-1,0,0,0,0,0],
  [1,-2,0,0,0,0,0],
  [1,-1,-1,0,0,0,0],
  [3,-2,-2,-2,0,0,0],
  [2,-1,-1,-1,-1,0,0],
  [5,-2,-2,-2,-2,-2,0],
  [3,-1,-1,-1,-1,-1,-1],
  [8,-1,-1,-1,-1,-1,-1],
  [7,-1,-1,-1,-1,-1,0],
  [6,-1,-1,-1,-1,0,0],
  [4,-1,-1,0,0,0,0],
  [5,-1,-1,-1,0,0,0],
  [3,-1,0,0,0,0,0],
  [7,-2,-2,-2,-2,-2,-2],
  [3,-1,-1,-1,-1,-1,0],
  [5,-2,-2,-2,-2,0,0],
  [2,-1,-1,-1,0,0,0],
  [3,-2,-2,0,0,0,0],
  [1,-3,0,0,0,0,0]
]
noncomputable def rowTableC5 : List (List Int) := [
  [2,-3,-3,0,0,0,0],
  [1,-1,-1,-1,0,0,0],
  [4,-3,-3,-3,-3,0,0],
  [5,-3,-3,-3,-3,-3,0],
  [2,-1,-1,-1,-1,-1,-1],
  [9,-1,-1,-1,-1,-1,-1],
  [8,-1,-1,-1,-1,-1,0],
  [4,-1,0,0,0,0,0],
  [5,-1,-1,0,0,0,0],
  [6,-1,-1,-1,0,0,0],
  [7,-1,-1,-1,-1,0,0],
  [4,-1,-1,-1,-1,-1,-1],
  [7,-2,-2,-2,-2,-2,0],
  [5,-2,-2,-2,0,0,0],
  [3,-1,-1,-1,-1,0,0],
  [3,-2,0,0,0,0,0],
  [7,-3,-3,-3,-3,-3,-3],
  [2,-1,-1,-1,-1,-1,0],
  [4,-3,-3,-3,0,0,0],
  [5,-3,-3,-3,-3,0,0]
]
noncomputable def rowTableC6 : List (List Int) := [
  [2,-3,0,0,0,0,0],
  [1,-4,0,0,0,0,0],
  [1,-2,-2,0,0,0,0],
  [3,-4,-4,-4,0,0,0],
  [1,-1,-1,-1,-1,0,0],
  [5,-4,-4,-4,-4,-4,0],
  [3,-2,-2,-2,-2,-2,-2]
]
noncomputable def rowTable : List (List Int) := [rowTableC0,rowTableC1,rowTableC2,rowTableC3,rowTableC4,rowTableC5,rowTableC6].flatten
noncomputable def rows (i : ℕ) : Row 7 := fun j => (rowTable[i-1]?.getD [])[j.val]?.getD 0
noncomputable def baseTableC0 : List Clause := [
  scl [-100,-101,-102,-103,-104,-105],
  scl [-100,-84,-119,-120,-118,-117],
  scl [-121,-84,-119,-120,-118,-117],
  scl [128,1,2,3,4,5],
  scl [129,6,7,8,9],
  scl [131,13,14],
  scl [132,15],
  scl [133,16,17,18,19,20,21,22,23],
  scl [134,24,25,26,27,28,29],
  scl [135,30,31,32,33],
  scl [136,34,35],
  scl [137,36,37,38,39,40,41,42,43,44],
  scl [138,45,46,47,48,49,50],
  scl [139,51,52,53],
  scl [141,62,63,64,65],
  scl [142,66,67,68,69,70],
  scl [-128,-129,-131,-132],
  scl [-128,-131,-132,-133],
  scl [-128,-131,-132,-134],
  scl [-128,-131,-132,-135]
]
noncomputable def baseTableC1 : List Clause := [
  scl [-128,-131,-132,-136],
  scl [-128,-131,-132,-138],
  scl [-128,-131,-132,-139],
  scl [-128,-131,-132,-141],
  scl [-128,-131,-132,-142],
  scl [-129,-131,-132,-133],
  scl [-129,-131,-132,-134],
  scl [-129,-131,-132,-135],
  scl [-129,-131,-132,-136],
  scl [-129,-131,-132,-138],
  scl [-129,-131,-132,-139],
  scl [-129,-131,-132,-141],
  scl [-129,-131,-132,-142],
  scl [-131,-132,-133,-136],
  scl [-131,-132,-133,-139],
  scl [-131,-132,-134,-135],
  scl [-131,-132,-134,-136],
  scl [-131,-132,-134,-137],
  scl [-131,-132,-134,-139],
  scl [-131,-132,-134,-142]
]
noncomputable def baseTableC2 : List Clause := [
  scl [-131,-132,-135,-136],
  scl [-131,-132,-135,-138],
  scl [-131,-132,-135,-139],
  scl [-131,-132,-135,-142],
  scl [-131,-132,-136,-138],
  scl [-131,-132,-136,-139],
  scl [-131,-132,-136,-142],
  scl [-131,-132,-139,-142],
  scl [-1],
  scl [-7],
  scl [12]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [15,12], ⟨0, 0, [(12,-1),(15,1)]⟩),
  (scl [35,32], ⟨0, 0, [(32,1),(35,-1)]⟩),
  (scl [33,29], ⟨0, 0, [(29,1),(33,-1)]⟩),
  (scl [13,12], ⟨0, 0, [(12,-1),(13,1)]⟩),
  (scl [14,12], ⟨0, 0, [(12,-1),(14,1)]⟩),
  (scl [22,28], ⟨0, 0, [(22,1),(28,-1)]⟩),
  (scl [22,24], ⟨0, 0, [(22,1),(24,1)]⟩),
  (scl [19,6,33], ⟨0, 0, [(6,1),(19,-1),(33,-1)]⟩),
  (scl [32,27], ⟨0, 0, [(27,1),(32,-1)]⟩),
  (scl [12,34], ⟨0, 0, [(12,-1),(34,1)]⟩),
  (scl [12,9], ⟨0, 0, [(9,-1),(12,1)]⟩),
  (scl [20,35], ⟨0, 0, [(20,1),(35,-1)]⟩),
  (scl [16,8], ⟨0, 0, [(8,-1),(16,1)]⟩),
  (scl [17,8], ⟨0, 0, [(8,-1),(17,1)]⟩),
  (scl [23,28], ⟨0, 0, [(23,1),(28,-1)]⟩),
  (scl [12,26], ⟨0, 0, [(12,-1),(26,1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [23,33], ⟨0, 0, [(23,1),(33,-1)]⟩),
  (scl [18,8], ⟨0, 0, [(8,-1),(18,1)]⟩),
  (scl [12,25], ⟨0, 0, [(12,-1),(25,1)]⟩),
  (scl [33,27], ⟨0, 0, [(27,1),(33,-1)]⟩),
  (scl [12,24,33], ⟨0, 0, [(12,-1),(24,1)]⟩),
  (scl [12,30], ⟨0, 0, [(12,-1),(30,1)]⟩),
  (scl [16,2], ⟨0, 0, [(2,-1),(16,1)]⟩),
  (scl [6,2], ⟨0, 0, [(2,-1),(6,1)]⟩),
  (scl [6,3], ⟨0, 0, [(3,-1),(6,1)]⟩),
  (scl [17,28,2], ⟨0, 0, [(2,-1),(17,1),(28,1)]⟩),
  (scl [21,2,-84], ⟨84, 1, [(2,1),(21,1)]⟩),
  (scl [8,4], ⟨0, 0, [(4,-1),(8,1)]⟩),
  (scl [64,53], ⟨0, 0, [(53,1),(64,-1)]⟩),
  (scl [53,46,33], ⟨0, 0, [(33,1),(46,1),(53,1)]⟩),
  (scl [6,4], ⟨0, 0, [(4,-1),(6,1)]⟩),
  (scl [65,6,-15], ⟨15, 1, [(6,1),(65,-1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  (scl [45,33], ⟨0, 0, [(33,1),(45,1)]⟩),
  (scl [51,35], ⟨0, 0, [(35,1),(51,1)]⟩),
  (scl [49,33], ⟨0, 0, [(33,1),(49,-1)]⟩),
  (scl [63,35,2], ⟨0, 0, [(35,1),(63,-1)]⟩),
  (scl [62,35,2], ⟨0, 0, [(2,-1),(35,1),(62,1)]⟩),
  (scl [35,27], ⟨0, 0, [(27,1),(35,-1)]⟩),
  (scl [24,3], ⟨0, 0, [(3,-1),(24,1)]⟩),
  (scl [52,35], ⟨0, 0, [(35,1),(52,-1)]⟩),
  (scl [66,19,8,3], ⟨0, 0, [(19,-1),(66,1)]⟩),
  (scl [67,19,8,3], ⟨0, 0, [(3,1),(19,-1),(67,-1)]⟩),
  (scl [8,33,28,3,-43], ⟨43, 1, [(3,1),(8,-1),(28,1),(33,-1)]⟩),
  (scl [61,19,33,28,3,-105], ⟨105, 1, [(3,1),(19,1),(28,1),(33,1),(61,-1)]⟩),
  (scl [28,3,-102], ⟨102, 1, [(3,1),(28,1)]⟩),
  (scl [53,33,3,-19], ⟨19, 1, [(3,1),(33,-1),(53,-1)]⟩),
  (scl [61,8,33,28,3,-104], ⟨104, 1, [(3,3),(8,2),(28,2),(33,1),(61,-2)]⟩),
  (scl [61,8,33,28,-100], ⟨100, 1, [(8,1),(28,1),(33,2),(61,-1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  (scl [8,33,28,3,-61,103], ⟨61, 1, [(3,3),(8,1),(28,1),(33,2),(103,-1)]⟩),
  (scl [33,4,-125], ⟨125, 1, [(4,1),(33,1)]⟩),
  (scl [53,8,35,24,2], ⟨0, 0, [(8,-1),(24,1)]⟩),
  (scl [50,12,8,28,-105], ⟨105, 1, [(8,1),(12,1),(28,1),(50,1)]⟩),
  (scl [8,21,33,28,-100], ⟨100, 1, [(8,1),(21,1),(28,1),(33,1)]⟩),
  (scl [50,8,-3], ⟨3, 1, [(8,1),(50,1)]⟩),
  (scl [8,21,33,28,-50,103], ⟨50, 3, [(8,-4),(21,-1),(28,-1),(33,-1),(103,1)]⟩),
  (scl [47,12,8,21,-50], ⟨50, 1, [(8,-1),(12,1),(21,-1),(47,1)]⟩),
  (scl [53,48,33], ⟨0, 0, [(48,1),(53,-1)]⟩),
  (scl [53,19,8,33,-50], ⟨50, 1, [(8,-1),(19,1),(33,1),(53,1)]⟩),
  (scl [62,6,35], ⟨0, 0, [(35,1),(62,1)]⟩),
  (scl [20,28], ⟨0, 0, [(20,1),(28,-1)]⟩),
  (scl [12,31], ⟨0, 0, [(12,-1),(31,1)]⟩),
  (scl [49,8,2], ⟨0, 0, [(2,1),(8,-1),(49,-1)]⟩),
  (scl [46,8,35,2], ⟨0, 0, [(2,1),(8,-2),(35,1),(46,1)]⟩),
  (scl [53,8,35,28,2], ⟨0, 0, [(2,1),(8,-1),(28,-1),(35,1),(53,-1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  (scl [53,12,8,35,102,-104], ⟨104, 1, [(8,1),(12,2),(35,1),(53,1),(102,2)]⟩),
  (scl [53,8,35,28,-33,102], ⟨33, 1, [(8,-1),(28,-1),(35,1),(53,-1),(102,1)]⟩),
  (scl [53,8,35,29,3], ⟨0, 0, [(3,-1),(8,1),(29,1),(35,-1),(53,1)]⟩),
  (scl [53,45,12,35,29], ⟨0, 0, [(12,-1),(29,3),(35,-2),(45,1),(53,1)]⟩),
  (scl [53,48], ⟨0, 0, [(48,1),(53,-1)]⟩),
  (scl [12,8,22,35], ⟨0, 0, [(8,1),(12,-1),(22,1),(35,-1)]⟩),
  (scl [53,18,65,12,35,2], ⟨0, 0, [(2,1),(12,-2),(18,1),(35,1),(53,-1),(65,-2)]⟩),
  (scl [12,35,2,-118], ⟨118, 1, [(2,1),(12,1),(35,1)]⟩),
  (scl [35,33,28,2,118,-117], ⟨117, 1, [(2,-1),(28,1),(33,1),(35,-3),(118,4)]⟩),
  (scl [33,28,2,118,-119], ⟨119, 1, [(2,2),(28,1),(33,1),(118,1)]⟩),
  (scl [8,35,-39,2], ⟨39, 1, [(2,1),(8,-1),(35,1)]⟩),
  (scl [33,28,2,118,-120], ⟨120, 1, [(2,1),(28,-1),(33,2),(118,2)]⟩),
  (scl [8,-21,2,118], ⟨21, 1, [(2,-1),(8,-1),(118,1)]⟩),
  (scl [12,21,35,-8], ⟨8, 1, [(12,1),(21,-1),(35,1)]⟩),
  (scl [53,12,33,28,-21,102], ⟨21, 1, [(12,1),(28,1),(33,1),(53,1),(102,-1)]⟩),
  (scl [19,35,33,125], ⟨0, 0, [(19,1),(33,1),(35,1),(125,-1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  (scl [17,12,35,33,28,125], ⟨0, 0, [(17,1),(125,-1)]⟩),
  (scl [18,12,35,33,28,125], ⟨0, 0, [(18,1),(33,1),(125,-1)]⟩),
  (scl [16,12,35,33,125], ⟨0, 0, [(16,1),(125,-1)]⟩),
  (scl [12,5], ⟨0, 0, [(5,-1),(12,1)]⟩),
  (scl [19,39,3], ⟨0, 0, [(3,-1),(19,1),(39,1)]⟩),
  (scl [8,42,3,-28], ⟨28, 1, [(3,-1),(8,1),(42,1)]⟩),
  (scl [70,19,12,8,41,33,3], ⟨0, 0, [(3,1),(19,-1),(41,-1),(70,-1)]⟩),
  (scl [19,12,8,41,3,69], ⟨0, 0, [(8,1),(12,-1),(69,-1)]⟩),
  (scl [68,19,12,8,41,33,3], ⟨0, 0, [(3,1),(19,-1),(41,-1),(68,-1)]⟩),
  (scl [12,8,38,33,3], ⟨0, 0, [(12,-1),(38,1)]⟩),
  (scl [19,12,8,40,33,3], ⟨0, 0, [(3,-1),(8,1),(40,1)]⟩),
  (scl [19,12,8,37,33,3], ⟨0, 0, [(8,-1),(37,1)]⟩),
  (scl [36,3], ⟨0, 0, [(3,-1),(36,1)]⟩),
  (scl [43,19,12,8,33,3,-104], ⟨104, 1, [(3,1),(8,4),(12,2),(19,-2),(33,1),(43,2)]⟩),
  (scl [43,19,12,8,33,3,-103], ⟨103, 1, [(3,2),(8,2),(12,1),(19,-1),(33,2),(43,1)]⟩),
  (scl [43,19,12,8,33,3,-101], ⟨101, 1, [(3,1),(8,1),(12,2),(19,-2),(33,1),(43,2)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  (scl [43,8,33,3,-28], ⟨28, 1, [(3,-1),(8,1),(33,1),(43,1)]⟩),
  (scl [12,21,32,3], ⟨0, 0, [(3,-1),(12,1),(21,-1),(32,1)]⟩),
  (scl [20,32], ⟨0, 0, [(20,1),(32,-1)]⟩),
  (scl [12,8,22,32,29,3,-120], ⟨120, 1, [(3,3),(8,1),(12,1),(22,1),(29,1),(32,1)]⟩),
  (scl [12,8,22,32,29,3,-117], ⟨117, 1, [(3,3),(8,2),(12,2),(22,2),(29,2),(32,-1)]⟩),
  (scl [8,22,3,-118], ⟨118, 1, [(3,1),(8,1),(22,1)]⟩),
  (scl [22,3,-84], ⟨84, 1, [(3,1),(22,1)]⟩),
  (scl [12,8,22,32,29,3,-119], ⟨119, 1, [(3,3),(8,2),(12,-1),(22,2),(29,2),(32,-1)]⟩),
  (scl [12,8,22,32,29,-121], ⟨121, 1, [(8,1),(12,1),(22,1),(29,1),(32,1)]⟩),
  (scl [52,22,32,29,2], ⟨0, 0, [(32,1),(52,-1)]⟩),
  (scl [51,22,32,29,2], ⟨0, 0, [(2,-1),(32,1),(51,1)]⟩),
  (scl [19,8,32], ⟨0, 0, [(8,-1),(19,1),(32,1)]⟩),
  (scl [12,8,32,2,84], ⟨0, 0, [(2,1),(8,-1),(12,1),(32,1),(84,-1)]⟩),
  (scl [12,8,23,32], ⟨0, 0, [(8,1),(12,-1),(23,1),(32,-1)]⟩),
  (scl [50,19,28,2], ⟨0, 0, [(2,1),(19,-1),(28,-1),(50,-1)]⟩),
  (scl [52,12,8,2,84,100], ⟨0, 0, [(12,-1),(52,-1),(84,1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  (scl [52,19,12,8,28,2], ⟨0, 0, [(2,1),(19,-1),(52,-1)]⟩),
  (scl [51,12,8,28,2], ⟨0, 0, [(12,-1),(51,1)]⟩),
  (scl [51,12,3,100,102], ⟨0, 0, [(12,-1),(51,1)]⟩),
  (scl [52,12,8,21,100,102], ⟨0, 0, [(8,1),(12,-2),(21,3),(52,-2),(100,-1),(102,2)]⟩),
  (scl [19,-39,2], ⟨39, 1, [(2,1),(19,-1)]⟩),
  (scl [39,-19,2], ⟨19, 1, [(2,1),(39,-1)]⟩),
  (scl [53,29,-19,2], ⟨19, 1, [(2,1),(29,-1),(53,-1)]⟩),
  (scl [63,6,35], ⟨0, 0, [(35,1),(63,-1)]⟩),
  (scl [47,39], ⟨0, 0, [(39,1),(47,-1)]⟩),
  (scl [50,44], ⟨0, 0, [(44,1),(50,-1)]⟩),
  (scl [43,21,3,102,-103], ⟨103, 1, [(3,2),(21,1),(43,-1),(102,2)]⟩),
  (scl [43,21,3,102,-101], ⟨101, 1, [(3,1),(21,2),(43,1),(102,1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [-15],[51,52]),
  (scl [132],[176,7]),
  (scl [-13],[51,55]),
  (scl [-14],[51,56]),
  (scl [131],[179,178,6]),
  (scl [-34],[51,61]),
  (scl [-9],[51,62]),
  (scl [-26],[51,67]),
  (scl [-25],[51,70]),
  (scl [-24,-33],[51,72]),
  (scl [-30],[51,73]),
  (scl [-65,-6],[176,83]),
  (scl [-50,-8,-28,105],[51,103]),
  (scl [-47,-8,-21,50],[51,107]),
  (scl [-31],[51,112]),
  (scl [-53,-8,-35,-102,104],[51,116]),
  (scl [-53,-45,-35,-29],[51,119]),
  (scl [-8,-22,-35],[51,121]),
  (scl [-53,-18,-65,-35,-2],[51,122]),
  (scl [-35,-2,118],[51,123]),
  (scl [-21,-35,8],[51,129]),
  (scl [-53,-33,-28,21,-102],[51,130]),
  (scl [-17,-35,-33,-28,-125],[51,132]),
  (scl [-18,-35,-33,-28,-125],[51,133]),
  (scl [-16,-35,-33,-125],[51,134]),
  (scl [-5],[51,135]),
  (scl [-70,-19,-8,-41,-33,-3],[51,138]),
  (scl [-19,-8,-41,-3,-69],[51,139])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [-68,-19,-8,-41,-33,-3],[51,140]),
  (scl [-8,-38,-33,-3],[51,141]),
  (scl [-19,-8,-40,-33,-3],[51,142]),
  (scl [-19,-8,-37,-33,-3],[51,143]),
  (scl [-43,-19,-8,-33,-3,104],[51,145]),
  (scl [-43,-19,-8,-33,-3,103],[51,146]),
  (scl [-43,-19,-8,-33,-3,101],[51,147]),
  (scl [-21,-32,-3],[51,149]),
  (scl [-8,-22,-32,-29,-3,120],[51,151]),
  (scl [-8,-22,-32,-29,-3,117],[51,152]),
  (scl [-8,-22,-32,-29,-3,119],[51,155]),
  (scl [-8,-22,-32,-29,121],[51,156]),
  (scl [-8,-32,-2,-84],[51,160]),
  (scl [-8,-23,-32],[51,161]),
  (scl [-52,-8,-2,-84,-100],[51,163]),
  (scl [-52,-19,-8,-28,-2],[51,164]),
  (scl [-51,-8,-28,-2],[51,165]),
  (scl [-51,-3,-100,-102],[51,166]),
  (scl [-52,-8,-21,-100,-102],[51,167]),
  (scl [-8,3,-142],[184,183,186,190,177,180,181,201,49,47,11,89,40,44,53,10,185,54,9,85,48,91,14,25,79,115,4]),
  (scl [3,-142],[177,180,182,50,201,49,33,25,223,5,75,82,4]),
  (scl [-142],[180,177,181,190,186,183,184,182,50,33,40,44,47,48,11,53,85,89,91,10,14,54,185,9,224,76,97,96,5,191,197,94,109,104,209,210,188,1]),
  (scl [-41,-3,-8,-19,-33],[225,93,92,202,203,204,16]),
  (scl [43,41,40,37,39,44,-3,-8,-33],[183,184,180,177,205,144,185,71,54,94,9,137,38,12]),
  (scl [-8,-19,-53,-33],[109,105,173,136,207,206,226,227,208,209,210,148,100,188,96,99,1]),
  (scl [-19,-33,-53,128],[182,50,180,177,183,184,181,201,49,81,86,84,185,71,54,120,59,228,5,27,29,30,9,11,131,196,101,197,96,4,162,168,13,172]),
  (scl [-4,8,19,-33],[182,50,180,177,183,184,181,185,71,68,54,82,101,5,26,27,29,9,11,57,111,199,198,196,200,8]),
  (scl [8,-33,-53,128],[201,49,182,50,180,177,183,184,181,229,97,185,71,68,54,80,230,4,74,75,5,26,27,29,32,9,11,57,111,77,196,87,88,8,15,194])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  (scl [-33,-53,128],[201,49,181,180,177,183,184,120,54,68,71,185,84,86,81,229,97,231,64,65,69,79,105,4,169,126,11,45,34,37,13,9,189,57,111,8]),
  (scl [-136,-28,-8,19,33,128],[180,177,190,186,201,49,111,66,57,79,69,65,64,34,41,8,10,211,4,78,216]),
  (scl [-28,-8,19,-53,128],[181,201,49,79,232,233,11,115,117,4,96]),
  (scl [-3,134,-35,28,-8,-53],[183,184,89,90,118,9]),
  (scl [-35,-8,19,-53,128],[190,186,180,177,201,49,234,79,232,53,10,36,235,4,169,126]),
  (scl [-2,-32,134,133,28,-8,19,-53],[183,184,217,150,60,69,65,64,170,216,9,78,58,8]),
  (scl [-22,-29,-8,-32,-3],[212,213,153,154,214,215,3]),
  (scl [-8,19,-53,128],[181,180,177,190,186,201,49,183,184,232,64,65,69,79,234,236,11,34,37,41,10,60,150,217,237,4,90,211,9,8,238]),
  (scl [-129,33],[180,177,190,186,181,28,29,10,11,53]),
  (scl [-6,128],[201,49,75,76,82,4]),
  (scl [3,-53,128],[50,182,186,190,177,180,181,201,49,183,184,232,240,241,5,239,159,10,41,11,89,36,42,79,120,105,4,168,102,113,115,114,172,9,13,192]),
  (scl [-53,128],[182,50,190,186,180,177,181,241,232,240,5,239,159,10,41,36,11,242,235,96,117]),
  (scl [-19,-28,-33,-3,-8],[94,96,208,209,210,100,95,99,1]),
  (scl [-35,-3,-8,53],[180,177,190,186,183,184,90,69,65,64,53,63,85,89,91,193,14,35,39,43,10,54,68,9,96,94,244,8,104,174,175,106,100,188,98,1]),
  (scl [-28,19,-3,-8,128],[181,177,180,243,245,11,34,46,69,65,64,57,66,111,233,96,8,104,221,222,14]),
  (scl [-33,28,134,24],[183,184,54,71,9]),
  (scl [19,-3,-8,128],[181,177,180,190,186,183,184,243,245,11,41,37,34,90,69,65,64,246,247,10,60,150,217,211,9,8,238]),
  (scl [-3,-8,128],[181,180,177,190,186,243,90,245,11,37,41,248,159,10,247,244]),
  (scl [-28,-19,-2,-8,53],[180,177,190,186,181,159,219,220,14,43,46,10,11,195,127,125,124,128,104,78,2]),
  (scl [-134,53],[180,177,181,37,39,11,85,91,14]),
  (scl [-33,28,134],[185,247]),
  (scl [-135,53],[180,177,181,41,43,11,85,91,14]),
  (scl [33,-8,128],[49,201,190,186,181,180,177,183,184,79,249,4,69,65,64,243,253,251,10,53,60,150,159,217,216,11,233,78,46,34,8,58,9,157,158,14]),
  (scl [-8,128],[201,49,181,180,177,243,251,64,65,69,79,249,4,254,68,252,57,111,220,250,169,126,11,46,34,14,8,104,78,218]),
  (scl [128],[182,50,180,177,181,241,243,255,5,29,31,11,85,91,14]),
  (scl [-129],[256,180,177,17]),
  (scl [-133],[256,177,180,18]),
  (scl [-134],[256,177,180,19])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  (scl [-135],[256,177,180,20]),
  (scl [-136],[256,177,180,21]),
  (scl [-138],[256,177,180,22]),
  (scl [-139],[256,177,180,23]),
  (scl [-141],[256,177,180,24]),
  (scl [35],[261,181,11]),
  (scl [-32],[265,53]),
  (scl [-20],[265,63]),
  (scl [-51],[265,85]),
  (scl [-52],[265,91]),
  (scl [33],[266,186,190,260,10]),
  (scl [53],[269,263,268,14]),
  (scl [-23],[270,68]),
  (scl [-45],[270,84]),
  (scl [-49],[270,86]),
  (scl [-46],[270,271,81]),
  (scl [-48],[270,271,108]),
  (scl [28],[270,259,252]),
  (scl [-64],[271,80]),
  (scl [-22],[277,57]),
  (scl [-6],[265,278,264,187,110,171,15]),
  (scl [8],[280,50,257,182,5]),
  (scl [-16],[281,64]),
  (scl [-17],[281,65]),
  (scl [-18],[281,69]),
  (scl [-19],[281,271,270,228]),
  (scl [21],[283,279,282,285,267,284,272,258,8]),
  (scl [-3],[285,271,270,97])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  (scl [-50],[287,281,105]),
  (scl [47],[288,273,276,262,274,275,13]),
  ([],[289,288,281,286,189])
]
noncomputable def traceTable : List Step := [traceTableC0,traceTableC1,traceTableC2,traceTableC3,traceTableC4].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC0 : conflictTableC0.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC1 : conflictTableC1.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC2 : conflictTableC2.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC3 : conflictTableC3.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC4 : conflictTableC4.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC5 : conflictTableC5.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC6 : conflictTableC6.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC7 : conflictTableC7.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem allConflicts : ∀ row ∈ conflictTable, certifyRow rows 127 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC0 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC1 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC2 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC3 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC4 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC5 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC6 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC7 row hrow)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem replayOK : replay (initial .empty 1 (clauses baseTable conflictTable)) ((clauses baseTable conflictTable).length+1) traceTable = true := by decide +kernel
theorem noModel (x : Row 7) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 127 x b) c) : False :=
  no_model rows 127 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K8L001
namespace FLTrial.K8L001
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 8) rows 127 s)
noncomputable def source0 : List Source := [
  .ray [0,3,4,5,6,7,8,9] [⟨100,-1⟩,⟨101,-1⟩,⟨102,-3⟩,⟨103,-1⟩,⟨104,-1⟩,⟨105,-3⟩],
  .ray [0,3,4,6,7,8,9,10] [⟨100,-1⟩,⟨84,-3⟩,⟨119,-1⟩,⟨120,-1⟩,⟨118,-3⟩,⟨117,-1⟩],
  .ray [0,3,5,6,7,8,9,10] [⟨121,-1⟩,⟨84,-3⟩,⟨119,-1⟩,⟨120,-1⟩,⟨118,-3⟩,⟨117,-1⟩],
  .fresh 0 [⟨1,1⟩,⟨2,1⟩,⟨3,1⟩,⟨4,1⟩,⟨5,1⟩],
  .fresh 1 [⟨6,1⟩,⟨7,1⟩,⟨8,1⟩,⟨9,1⟩],
  .fresh 3 [⟨13,1⟩,⟨14,1⟩],
  .fresh 4 [⟨15,1⟩],
  .fresh 5 [⟨16,1⟩,⟨17,1⟩,⟨18,1⟩,⟨19,1⟩,⟨20,-1⟩,⟨21,-1⟩,⟨22,-1⟩,⟨23,-1⟩],
  .fresh 6 [⟨24,1⟩,⟨25,1⟩,⟨26,1⟩,⟨27,-1⟩,⟨28,-1⟩,⟨29,-1⟩],
  .fresh 7 [⟨30,1⟩,⟨31,1⟩,⟨32,-1⟩,⟨33,-1⟩],
  .fresh 8 [⟨34,1⟩,⟨35,-1⟩],
  .fresh 9 [⟨36,1⟩,⟨37,1⟩,⟨38,1⟩,⟨39,-1⟩,⟨40,-1⟩,⟨41,-1⟩,⟨42,-1⟩,⟨43,-1⟩,⟨44,-1⟩],
  .fresh 10 [⟨45,1⟩,⟨46,1⟩,⟨47,-1⟩,⟨48,-1⟩,⟨49,-1⟩,⟨50,-1⟩],
  .fresh 11 [⟨51,1⟩,⟨52,-1⟩,⟨53,-1⟩],
  .fresh 13 [⟨62,1⟩,⟨63,-1⟩,⟨64,-1⟩,⟨65,-1⟩],
  .fresh 14 [⟨66,1⟩,⟨67,-1⟩,⟨68,-1⟩,⟨69,-1⟩,⟨70,-1⟩]
]
set_option maxHeartbeats 0 in
theorem oksource0 : source0.all checkSource = true := by decide +kernel
noncomputable def source1 : List Source := [
  .capacity [0,1,3,4],
  .capacity [0,3,4,5],
  .capacity [0,3,4,6],
  .capacity [0,3,4,7],
  .capacity [0,3,4,8],
  .capacity [0,3,4,10],
  .capacity [0,3,4,11],
  .capacity [0,3,4,13],
  .capacity [0,3,4,14],
  .capacity [1,3,4,5],
  .capacity [1,3,4,6],
  .capacity [1,3,4,7],
  .capacity [1,3,4,8],
  .capacity [1,3,4,10],
  .capacity [1,3,4,11],
  .capacity [1,3,4,13]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .capacity [1,3,4,14],
  .capacity [3,4,5,8],
  .capacity [3,4,5,11],
  .capacity [3,4,6,7],
  .capacity [3,4,6,8],
  .capacity [3,4,6,9],
  .capacity [3,4,6,11],
  .capacity [3,4,6,14],
  .capacity [3,4,7,8],
  .capacity [3,4,7,10],
  .capacity [3,4,7,11],
  .capacity [3,4,7,14],
  .capacity [3,4,8,10],
  .capacity [3,4,8,11],
  .capacity [3,4,8,14],
  .capacity [3,4,11,14]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def sources : List Source := [source0,source1,source2].flatten
theorem allSources : ∀ s ∈ sources, Source.good (k := 8) rows 127 s := by
  intro s hs
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact of_decide_eq_true (List.all_eq_true.mp oksource0 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource1 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource2 s hm)
noncomputable def units : List Lit := scl [-1,-7,12]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem base_eq : baseTable = sources.map (Source.clause 127) ++ units.map (fun l => [l]) := by decide +kernel

theorem orderedBase (a : ℕ → ℕ) (ha : StrictMonoOn a (Set.Iio 8))
    (h0 : a 0 = 0) (hg : (range 8).gcd a = 1) (hl : 14 ≤ a 7)
    (hseven : 8 = 7 → ¬ SevenShape a)
    (hu : ∀ l ∈ units, TrueLit (assignment rows 127 (fun j => gap a j) (flagAssign a 8 127)) l) :
    17 ≤ (restrictedSumset ((range 8).image a)).card := by
  by_contra! hs
  refine noModel (fun j => gap a j) (fun j => gap_pos ha (by have := j.isLt; omega))
    (flagAssign a 8 127) ?_
  intro c hc
  rw [base_eq,List.mem_append,List.mem_map,List.mem_map] at hc
  rcases hc with ⟨s,hs',rfl⟩ | ⟨l,hl',rfl⟩
  · exact Source.sat (by decide) a ha h0 hg hl hs hseven rows 127 s (allSources s hs')
  · exact ⟨l,List.mem_singleton_self l,hu l hl'⟩

end FLTrial.K8L001

namespace FLTrial.K8L101
open FreimanLevCertified
open FreimanLevFastRup FreimanLevLinear
noncomputable def rowTableC0 : List (List Int) := [
  [1,0,-1,0,0,0,0],
  [1,0,-1,-1,0,0,0],
  [1,0,-1,-1,-1,0,0],
  [1,0,-1,-1,-1,-1,0],
  [1,0,-1,-1,-1,-1,-1],
  [1,0,0,-1,0,0,0],
  [1,0,0,-1,-1,0,0],
  [1,0,0,-1,-1,-1,0],
  [1,0,0,-1,-1,-1,-1],
  [1,0,0,0,-1,0,0],
  [1,0,0,0,-1,-1,0],
  [1,0,0,0,-1,-1,-1],
  [1,0,0,0,0,-1,0],
  [1,0,0,0,0,-1,-1],
  [1,0,0,0,0,0,-1],
  [1,1,0,-1,0,0,0],
  [1,1,0,-1,-1,0,0],
  [1,1,0,-1,-1,-1,0],
  [1,1,0,-1,-1,-1,-1],
  [0,-1,0,1,1,1,1]
]
noncomputable def rowTableC1 : List (List Int) := [
  [0,-1,0,1,0,0,0],
  [0,-1,0,1,1,0,0],
  [0,-1,0,1,1,1,0],
  [1,1,0,0,-1,0,0],
  [1,1,0,0,-1,-1,0],
  [1,1,0,0,-1,-1,-1],
  [0,-1,0,0,1,1,1],
  [0,-1,0,0,1,0,0],
  [0,-1,0,0,1,1,0],
  [1,1,0,0,0,-1,0],
  [1,1,0,0,0,-1,-1],
  [0,-1,0,0,0,1,1],
  [0,-1,0,0,0,1,0],
  [1,1,0,0,0,0,-1],
  [0,-1,0,0,0,0,1],
  [1,1,1,0,-1,0,0],
  [1,1,1,0,-1,-1,0],
  [1,1,1,0,-1,-1,-1],
  [0,-1,-1,0,1,1,1],
  [0,0,-1,0,1,1,1]
]
noncomputable def rowTableC2 : List (List Int) := [
  [0,-1,-1,0,1,0,0],
  [0,-1,-1,0,1,1,0],
  [0,0,-1,0,1,0,0],
  [0,0,-1,0,1,1,0],
  [1,1,1,0,0,-1,0],
  [1,1,1,0,0,-1,-1],
  [0,-1,-1,0,0,1,1],
  [0,0,-1,0,0,1,1],
  [0,-1,-1,0,0,1,0],
  [0,0,-1,0,0,1,0],
  [1,1,1,0,0,0,-1],
  [0,-1,-1,0,0,0,1],
  [0,0,-1,0,0,0,1],
  [1,1,1,1,0,-1,0],
  [1,1,1,1,0,-1,-1],
  [0,-1,-1,-1,0,1,1],
  [0,0,-1,-1,0,1,1],
  [0,0,0,-1,0,1,1],
  [0,-1,-1,-1,0,1,0],
  [0,0,-1,-1,0,1,0]
]
noncomputable def rowTableC3 : List (List Int) := [
  [0,0,0,-1,0,1,0],
  [1,1,1,1,0,0,-1],
  [0,-1,-1,-1,0,0,1],
  [0,0,-1,-1,0,0,1],
  [0,0,0,-1,0,0,1],
  [1,1,1,1,1,0,-1],
  [0,-1,-1,-1,-1,0,1],
  [0,0,-1,-1,-1,0,1],
  [0,0,0,-1,-1,0,1],
  [0,0,0,0,-1,0,1],
  [1,-1,0,0,0,0,0],
  [2,-1,-1,0,0,0,0],
  [3,-1,-1,-1,0,0,0],
  [4,-1,-1,-1,-1,0,0],
  [5,-1,-1,-1,-1,-1,0],
  [6,-1,-1,-1,-1,-1,-1],
  [7,-1,-1,-1,-1,-1,-1],
  [6,-1,-1,-1,-1,-1,0],
  [5,-1,-1,-1,-1,0,0],
  [4,-1,-1,-1,0,0,0]
]
noncomputable def rowTableC4 : List (List Int) := [
  [3,-1,-1,0,0,0,0],
  [2,-1,0,0,0,0,0],
  [1,-2,0,0,0,0,0],
  [1,-1,-1,0,0,0,0],
  [3,-2,-2,-2,0,0,0],
  [2,-1,-1,-1,-1,0,0],
  [5,-2,-2,-2,-2,-2,0],
  [3,-1,-1,-1,-1,-1,-1],
  [8,-1,-1,-1,-1,-1,-1],
  [7,-1,-1,-1,-1,-1,0],
  [6,-1,-1,-1,-1,0,0],
  [4,-1,-1,0,0,0,0],
  [5,-1,-1,-1,0,0,0],
  [3,-1,0,0,0,0,0],
  [7,-2,-2,-2,-2,-2,-2],
  [3,-1,-1,-1,-1,-1,0],
  [5,-2,-2,-2,-2,0,0],
  [2,-1,-1,-1,0,0,0],
  [3,-2,-2,0,0,0,0],
  [1,-3,0,0,0,0,0]
]
noncomputable def rowTableC5 : List (List Int) := [
  [2,-3,-3,0,0,0,0],
  [1,-1,-1,-1,0,0,0],
  [4,-3,-3,-3,-3,0,0],
  [5,-3,-3,-3,-3,-3,0],
  [2,-1,-1,-1,-1,-1,-1],
  [9,-1,-1,-1,-1,-1,-1],
  [8,-1,-1,-1,-1,-1,0],
  [4,-1,0,0,0,0,0],
  [5,-1,-1,0,0,0,0],
  [6,-1,-1,-1,0,0,0],
  [7,-1,-1,-1,-1,0,0],
  [4,-1,-1,-1,-1,-1,-1],
  [7,-2,-2,-2,-2,-2,0],
  [5,-2,-2,-2,0,0,0],
  [3,-1,-1,-1,-1,0,0],
  [3,-2,0,0,0,0,0],
  [7,-3,-3,-3,-3,-3,-3],
  [2,-1,-1,-1,-1,-1,0],
  [4,-3,-3,-3,0,0,0],
  [5,-3,-3,-3,-3,0,0]
]
noncomputable def rowTableC6 : List (List Int) := [
  [2,-3,0,0,0,0,0],
  [1,-4,0,0,0,0,0],
  [1,-2,-2,0,0,0,0],
  [3,-4,-4,-4,0,0,0],
  [1,-1,-1,-1,-1,0,0],
  [5,-4,-4,-4,-4,-4,0],
  [3,-2,-2,-2,-2,-2,-2]
]
noncomputable def rowTable : List (List Int) := [rowTableC0,rowTableC1,rowTableC2,rowTableC3,rowTableC4,rowTableC5,rowTableC6].flatten
noncomputable def rows (i : ℕ) : Row 7 := fun j => (rowTable[i-1]?.getD [])[j.val]?.getD 0
noncomputable def baseTableC0 : List Clause := [
  scl [131,13,14],
  scl [132,15],
  scl [134,24,25,26,27,28,29],
  scl [135,30,31,32,33],
  scl [136,34,35],
  scl [138,45,46,47,48,49,50],
  scl [139,51,52,53],
  scl [-131,-132,-134,-136],
  scl [-131,-132,-134,-139],
  scl [-131,-132,-135,-136],
  scl [-131,-132,-135,-139],
  scl [-131,-132,-136,-139],
  scl [-131,-132,-138,-139],
  scl [1],
  scl [12]
]
noncomputable def baseTable : List Clause := [baseTableC0].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [15,12], ⟨0, 0, [(12,-1),(15,1)]⟩),
  (scl [35,32], ⟨0, 0, [(32,1),(35,-1)]⟩),
  (scl [47,1,-31], ⟨31, 1, [(1,1),(47,-1)]⟩),
  (scl [33,29], ⟨0, 0, [(29,1),(33,-1)]⟩),
  (scl [13,12], ⟨0, 0, [(12,-1),(13,1)]⟩),
  (scl [14,12], ⟨0, 0, [(12,-1),(14,1)]⟩),
  (scl [12,34], ⟨0, 0, [(12,-1),(34,1)]⟩),
  (scl [12,26], ⟨0, 0, [(12,-1),(26,1)]⟩),
  (scl [12,25], ⟨0, 0, [(12,-1),(25,1)]⟩),
  (scl [33,27], ⟨0, 0, [(27,1),(33,-1)]⟩),
  (scl [12,24,33], ⟨0, 0, [(12,-1),(24,1)]⟩),
  (scl [12,30], ⟨0, 0, [(12,-1),(30,1)]⟩),
  (scl [48,1,12,35,33,28], ⟨0, 0, [(1,1),(12,-1),(48,-1)]⟩),
  (scl [50,1,-13], ⟨13, 1, [(1,1),(50,-1)]⟩),
  (scl [45,33], ⟨0, 0, [(33,1),(45,1)]⟩),
  (scl [51,35], ⟨0, 0, [(35,1),(51,1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [49,33], ⟨0, 0, [(33,1),(49,-1)]⟩),
  (scl [35,27], ⟨0, 0, [(27,1),(35,-1)]⟩),
  (scl [51,1,32], ⟨0, 0, [(32,1),(51,1)]⟩),
  (scl [52,1,-34], ⟨34, 1, [(1,1),(52,-1)]⟩),
  (scl [12,31], ⟨0, 0, [(12,-1),(31,1)]⟩),
  (scl [1,46,12,28], ⟨0, 0, [(1,1),(12,-2),(46,1)]⟩),
  (scl [51,1,12,33,28], ⟨0, 0, [(12,-1),(51,1)]⟩),
  (scl [53,1,12], ⟨0, 0, [(1,1),(12,-1),(53,-1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [-15],[15,16]),
  (scl [132],[40,2]),
  (scl [-47,31],[14,18]),
  (scl [-13],[15,20]),
  (scl [-14],[15,21]),
  (scl [131],[44,43,1]),
  (scl [-34],[15,22]),
  (scl [-26],[15,23]),
  (scl [-25],[15,24]),
  (scl [-24,-33],[15,26]),
  (scl [-30],[15,27]),
  (scl [-48,-35,-33,-28],[14,15,28]),
  (scl [-50],[14,43,29]),
  (scl [-51,-32],[14,34]),
  (scl [-52],[14,46,35]),
  (scl [-31],[15,36]),
  (scl [-47],[55,42]),
  (scl [-46,-28],[14,15,37]),
  (scl [-51,-33,-28],[14,15,38]),
  (scl [-53],[14,15,39]),
  (scl [-51],[46,45,41,55,50,47,48,31,53,5,8,10,4,19,25,49,58,3]),
  (scl [139],[60,54,59,7]),
  (scl [-134],[61,41,45,9]),
  (scl [-135],[61,41,45,11]),
  (scl [-136],[61,41,45,12]),
  (scl [-138],[61,41,45,13]),
  (scl [35],[64,46,5]),
  (scl [-32],[66,17])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [-27],[66,33]),
  (scl [33],[67,50,55,63,4]),
  (scl [-29],[69,19]),
  (scl [-24],[69,49]),
  (scl [-45],[69,30]),
  (scl [-49],[69,32]),
  (scl [28],[70,48,47,71,62,68,3]),
  (scl [-46],[74,57]),
  (scl [-48],[74,66,69,51]),
  ([],[75,76,65,56,72,73,52,6])
]
noncomputable def traceTable : List Step := [traceTableC0,traceTableC1].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC0 : conflictTableC0.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC1 : conflictTableC1.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem allConflicts : ∀ row ∈ conflictTable, certifyRow rows 127 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC0 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC1 row hrow)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem replayOK : replay (initial .empty 1 (clauses baseTable conflictTable)) ((clauses baseTable conflictTable).length+1) traceTable = true := by decide +kernel
theorem noModel (x : Row 7) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 127 x b) c) : False :=
  no_model rows 127 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K8L101
namespace FLTrial.K8L101
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 8) rows 127 s)
noncomputable def source0 : List Source := [
  .fresh 3 [⟨13,1⟩,⟨14,1⟩],
  .fresh 4 [⟨15,1⟩],
  .fresh 6 [⟨24,1⟩,⟨25,1⟩,⟨26,1⟩,⟨27,-1⟩,⟨28,-1⟩,⟨29,-1⟩],
  .fresh 7 [⟨30,1⟩,⟨31,1⟩,⟨32,-1⟩,⟨33,-1⟩],
  .fresh 8 [⟨34,1⟩,⟨35,-1⟩],
  .fresh 10 [⟨45,1⟩,⟨46,1⟩,⟨47,-1⟩,⟨48,-1⟩,⟨49,-1⟩,⟨50,-1⟩],
  .fresh 11 [⟨51,1⟩,⟨52,-1⟩,⟨53,-1⟩],
  .capacity [3,4,6,8],
  .capacity [3,4,6,11],
  .capacity [3,4,7,8],
  .capacity [3,4,7,11],
  .capacity [3,4,8,11],
  .capacity [3,4,10,11]
]
set_option maxHeartbeats 0 in
theorem oksource0 : source0.all checkSource = true := by decide +kernel
noncomputable def sources : List Source := [source0].flatten
theorem allSources : ∀ s ∈ sources, Source.good (k := 8) rows 127 s := by
  intro s hs
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl
  · exact of_decide_eq_true (List.all_eq_true.mp oksource0 s hm)
noncomputable def units : List Lit := scl [1,12]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem base_eq : baseTable = sources.map (Source.clause 127) ++ units.map (fun l => [l]) := by decide +kernel

theorem orderedBase (a : ℕ → ℕ) (ha : StrictMonoOn a (Set.Iio 8))
    (h0 : a 0 = 0) (hg : (range 8).gcd a = 1) (hl : 14 ≤ a 7)
    (hseven : 8 = 7 → ¬ SevenShape a)
    (hu : ∀ l ∈ units, TrueLit (assignment rows 127 (fun j => gap a j) (flagAssign a 8 127)) l) :
    17 ≤ (restrictedSumset ((range 8).image a)).card := by
  by_contra! hs
  refine noModel (fun j => gap a j) (fun j => gap_pos ha (by have := j.isLt; omega))
    (flagAssign a 8 127) ?_
  intro c hc
  rw [base_eq,List.mem_append,List.mem_map,List.mem_map] at hc
  rcases hc with ⟨s,hs',rfl⟩ | ⟨l,hl',rfl⟩
  · exact Source.sat (by decide) a ha h0 hg hl hs hseven rows 127 s (allSources s hs')
  · exact ⟨l,List.mem_singleton_self l,hu l hl'⟩

end FLTrial.K8L101

namespace FLTrial.Step
open FreimanLevBaseClause FreimanLevCertified FreimanLevFastRup OMA.FLBridge
open Finset (range)

theorem br_K8L000_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K8L000.rows 127 (fun j => gap a j) (flagAssign a 8 127) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 8) (by decide) FLTrial.K8L000.rows 127 a h0
    (flagAssign a 8 127) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K8L000_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K8L000.rows 127 (fun j => gap a j) (flagAssign a 8 127) 7 = true ↔ a 1 + a 3 = a 5 := by
  have hv := atom_iff (k := 8) (by decide) FLTrial.K8L000.rows 127 a h0
    (flagAssign a 8 127) [(1,1),(3,1),(5,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K8L000_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K8L000.rows 127 (fun j => gap a j) (flagAssign a 8 127) 12 = true ↔ a 1 + a 4 = a 7 := by
  have hv := atom_iff (k := 8) (by decide) FLTrial.K8L000.rows 127 a h0
    (flagAssign a 8 127) [(1,1),(4,1),(7,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K8L010_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K8L010.rows 127 (fun j => gap a j) (flagAssign a 8 127) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 8) (by decide) FLTrial.K8L010.rows 127 a h0
    (flagAssign a 8 127) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K8L010_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K8L010.rows 127 (fun j => gap a j) (flagAssign a 8 127) 7 = true ↔ a 1 + a 3 = a 5 := by
  have hv := atom_iff (k := 8) (by decide) FLTrial.K8L010.rows 127 a h0
    (flagAssign a 8 127) [(1,1),(3,1),(5,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K8L010_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K8L010.rows 127 (fun j => gap a j) (flagAssign a 8 127) 12 = true ↔ a 1 + a 4 = a 7 := by
  have hv := atom_iff (k := 8) (by decide) FLTrial.K8L010.rows 127 a h0
    (flagAssign a 8 127) [(1,1),(4,1),(7,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K8L001_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K8L001.rows 127 (fun j => gap a j) (flagAssign a 8 127) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 8) (by decide) FLTrial.K8L001.rows 127 a h0
    (flagAssign a 8 127) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K8L001_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K8L001.rows 127 (fun j => gap a j) (flagAssign a 8 127) 7 = true ↔ a 1 + a 3 = a 5 := by
  have hv := atom_iff (k := 8) (by decide) FLTrial.K8L001.rows 127 a h0
    (flagAssign a 8 127) [(1,1),(3,1),(5,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K8L001_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K8L001.rows 127 (fun j => gap a j) (flagAssign a 8 127) 12 = true ↔ a 1 + a 4 = a 7 := by
  have hv := atom_iff (k := 8) (by decide) FLTrial.K8L001.rows 127 a h0
    (flagAssign a 8 127) [(1,1),(4,1),(7,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K8L101_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K8L101.rows 127 (fun j => gap a j) (flagAssign a 8 127) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 8) (by decide) FLTrial.K8L101.rows 127 a h0
    (flagAssign a 8 127) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K8L101_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K8L101.rows 127 (fun j => gap a j) (flagAssign a 8 127) 12 = true ↔ a 1 + a 4 = a 7 := by
  have hv := atom_iff (k := 8) (by decide) FLTrial.K8L101.rows 127 a h0
    (flagAssign a 8 127) [(1,1),(4,1),(7,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem S8_a : ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 8) → a 0 = 0 → (Finset.range 8).gcd a = 1 → 14 ≤ a 7 →
    ((¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 5) ∧ ¬ (a 1 + a 4 = a 7)) ∨
      (¬ (a 1 + a 2 = a 3) ∧ a 1 + a 3 = a 5 ∧ ¬ (a 1 + a 4 = a 7)) ∨
      (¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 5) ∧ a 1 + a 4 = a 7) ∨
      (a 1 + a 2 = a 3 ∧ a 1 + a 4 = a 7)) →
    17 ≤ (restrictedSumset ((Finset.range 8).image a)).card := by
  intro a ha h0 hg hl hb
  rcases hb with h0 | h1 | h2 | h3
  · obtain ⟨c0, c1, c2⟩ := h0
    apply FLTrial.K8L000.orderedBase a ha h0 hg hl (by omega)
    intro lit hmem
    change lit ∈ [(1,false), (7,false), (12,false)] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact Bool.eq_false_iff.2 (fun h => c0 ((br_K8L000_1 a h0).1 h))
    · exact Bool.eq_false_iff.2 (fun h => c1 ((br_K8L000_7 a h0).1 h))
    · exact Bool.eq_false_iff.2 (fun h => c2 ((br_K8L000_12 a h0).1 h))
  · obtain ⟨c0, c1, c2⟩ := h1
    apply FLTrial.K8L010.orderedBase a ha h0 hg hl (by omega)
    intro lit hmem
    change lit ∈ [(1,false), (7,true), (12,false)] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact Bool.eq_false_iff.2 (fun h => c0 ((br_K8L010_1 a h0).1 h))
    · exact (br_K8L010_7 a h0).2 c1
    · exact Bool.eq_false_iff.2 (fun h => c2 ((br_K8L010_12 a h0).1 h))
  · obtain ⟨c0, c1, c2⟩ := h2
    apply FLTrial.K8L001.orderedBase a ha h0 hg hl (by omega)
    intro lit hmem
    change lit ∈ [(1,false), (7,false), (12,true)] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact Bool.eq_false_iff.2 (fun h => c0 ((br_K8L001_1 a h0).1 h))
    · exact Bool.eq_false_iff.2 (fun h => c1 ((br_K8L001_7 a h0).1 h))
    · exact (br_K8L001_12 a h0).2 c2
  · obtain ⟨c0, c1⟩ := h3
    apply FLTrial.K8L101.orderedBase a ha h0 hg hl (by omega)
    intro lit hmem
    change lit ∈ [(1,true), (12,true)] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact (br_K8L101_1 a h0).2 c0
    · exact (br_K8L101_12 a h0).2 c1

end FLTrial.Step

theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H2_R1_H3_R1.H1 := FLTrial.Step.S8_a
