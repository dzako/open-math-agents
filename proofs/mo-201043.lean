import OMAStatements.S_mo_201043
import Mathlib

namespace OMA.Aux201043

open OMA.S_mo_201043

def tbl : List (Bool × ℤ × ℤ) := [(false, 40, 33), (false, 41, 33), (false, 42, 33), (true, 40, 33), (true, 40, 34), (true, 40, 35), (false, 106, 52), (false, 107, 52), (false, 108, 52), (false, 109, 52), (false, 114, 98), (false, 115, 98), (false, 116, 98), (false, 117, 98), (false, 118, 98), (false, 119, 98), (true, 109, 52), (true, 109, 53), (true, 109, 54), (true, 109, 55), (true, 119, 94), (true, 119, 95), (true, 119, 96), (true, 119, 97), (true, 119, 98), (true, 119, 99), (false, 114, 97), (false, 115, 97), (false, 116, 97), (false, 117, 97), (false, 118, 97), (false, 119, 97), (true, 108, 52), (true, 108, 53), (true, 108, 54), (true, 108, 55), (true, 118, 94), (true, 118, 95), (true, 118, 96), (true, 118, 97), (true, 118, 98), (true, 118, 99), (false, 114, 96), (false, 115, 96), (false, 116, 96), (false, 117, 96), (false, 118, 96), (false, 119, 96), (true, 107, 52), (true, 107, 53), (true, 107, 54), (true, 107, 55), (true, 117, 94), (true, 117, 95), (true, 117, 96), (true, 117, 97), (true, 117, 98), (true, 117, 99), (false, 114, 95), (false, 115, 95), (false, 116, 95), (false, 117, 95), (false, 118, 95), (false, 119, 95), (true, 106, 52), (true, 106, 53), (true, 106, 54), (true, 106, 55), (true, 116, 94), (true, 116, 95), (true, 116, 96), (true, 116, 97), (true, 116, 98), (true, 116, 99), (false, 114, 94), (false, 115, 94), (false, 116, 94), (false, 117, 94), (false, 118, 94), (false, 119, 94), (false, 106, 55), (false, 107, 55), (false, 108, 55), (false, 109, 55), (true, 115, 94), (true, 115, 95), (true, 115, 96), (true, 115, 97), (true, 115, 98), (true, 115, 99), (false, 40, 35), (false, 41, 35), (false, 42, 35), (true, 42, 33), (true, 42, 34), (true, 42, 35), (false, 106, 54), (false, 107, 54), (false, 108, 54), (false, 109, 54), (true, 114, 94), (true, 114, 95), (true, 114, 96), (true, 114, 97), (true, 114, 98), (true, 114, 99), (false, 40, 34), (false, 41, 34), (false, 42, 34), (true, 41, 33), (true, 41, 34), (true, 41, 35), (false, 106, 53), (false, 107, 53), (false, 108, 53), (false, 109, 53), (false, 114, 99), (false, 115, 99), (false, 116, 99), (false, 117, 99), (false, 118, 99), (false, 119, 99)]

def dec (r : ℤ) : Bool × ℤ × ℤ := tbl.getD r.toNat (false, 0, 0)

def ori (o : Bool) (q : Cell) : Cell := if o then (q.2, q.1) else q

lemma orient_eq (o : Bool) (q : Cell) : orientCell o false false q = ori o q := by
  obtain ⟨x, y⟩ := q
  cases o <;> rfl

def res (q : Cell) : ℤ := (q.1 - 16 * q.2) % 122

def enc (o : Bool) (q : Cell) : ℤ := res (ori o q)

def inShape (q : Cell) : Bool :=
  (decide (40 ≤ q.1) && decide (q.1 < 43) && decide (33 ≤ q.2) && decide (q.2 < 36)) ||
  (decide (106 ≤ q.1) && decide (q.1 < 110) && decide (52 ≤ q.2) && decide (q.2 < 56)) ||
  (decide (114 ≤ q.1) && decide (q.1 < 120) && decide (94 ≤ q.2) && decide (q.2 < 100))

def shape : Set Cell :=
  squareCells 3 (40, 33) ∪ squareCells 4 (106, 52) ∪ squareCells 6 (114, 94)

lemma mem_shape (q : Cell) : q ∈ shape ↔ inShape q = true := by
  obtain ⟨x, y⟩ := q
  simp only [shape, squareCells, inShape, Set.mem_union, Set.mem_ofPred_eq, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]
  push_cast
  omega

def check1 : Bool :=
  (List.range 122).all (fun r => inShape (dec r).2 && decide (enc (dec r).1 (dec r).2 = r))

lemma check1_ok : check1 = true := by decide

lemma F1 (r : ℤ) (h0 : 0 ≤ r) (h1 : r < 122) :
    (dec r).2 ∈ shape ∧ enc (dec r).1 (dec r).2 = r := by
  have := check1_ok
  unfold check1 at this
  rw [List.all_eq_true] at this
  have hr := this r.toNat (List.mem_range.2 (by omega))
  have e : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg h0
  rw [e] at hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  exact ⟨(mem_shape _).2 hr.1, hr.2⟩

lemma F2 (o : Bool) (q : Cell) (hq : q ∈ shape) : dec (enc o q) = (o, q) := by
  rw [mem_shape] at hq
  obtain ⟨x, y⟩ := q
  simp only [inShape, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hq
  rcases hq with ((⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩)
  all_goals
    interval_cases x <;> interval_cases y <;> cases o <;> decide


lemma three : ThreeSquares 3 4 6 shape := by
  refine ⟨(40, 33), (106, 52), (114, 94), ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, rfl⟩
  all_goals
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [squareCells, Set.mem_ofPred_eq] at h1 h2
    push_cast at h1 h2
    omega

lemma res_shift (i j : ℤ) (q : Cell) :
    res (((122 * i + 16 * j, j) : Cell) + q) = res q := by
  obtain ⟨x, y⟩ := q
  simp only [res, Prod.mk_add_mk]
  omega

lemma sub_res (p w : Cell) (h : res p = res w) : ((p - w).1 - 16 * (p - w).2) % 122 = 0 := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨w1, w2⟩ := w
  simp only [res] at h
  simp only [Prod.mk_sub_mk]
  omega

lemma tiles_ok : TilesPlane shape := by
  refine ⟨{t | ∃ (o : Bool) (i j : ℤ),
      t = (fun p => ((122 * i + 16 * j, j) : Cell) + orientCell o false false p) '' shape},
    ?_, ?_⟩
  · rintro t ⟨o, i, j, rfl⟩
    exact ⟨(122 * i + 16 * j, j), o, false, false, rfl⟩
  · intro p
    obtain ⟨hmem, henc⟩ := F1 (res p) (Int.emod_nonneg _ (by norm_num))
      (Int.emod_lt_of_pos _ (by norm_num))
    set o := (dec (res p)).1 with ho
    set q := (dec (res p)).2 with hq
    set lam : Cell := p - ori o q with hlamdef
    have hl : (lam.1 - 16 * lam.2) % 122 = 0 := sub_res p (ori o q) henc.symm
    set i := (lam.1 - 16 * lam.2) / 122 with hi
    set j := lam.2 with hj
    have hlam : ((122 * i + 16 * j, j) : Cell) = lam := by
      have : 122 * i = lam.1 - 16 * lam.2 := by
        rw [hi]; exact Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hl)
      ext
      · simp only; rw [this, hj]; ring
      · rfl
    refine ⟨(fun p' => ((122 * i + 16 * j, j) : Cell) + orientCell o false false p') '' shape,
      ⟨⟨o, i, j, rfl⟩, ⟨q, hmem, ?_⟩⟩, ?_⟩
    · simp only
      rw [orient_eq, hlam, hlamdef, sub_add_cancel]
    · rintro t ⟨⟨o', i', j', rfl⟩, ⟨q', hq', hp⟩⟩
      simp only at hp
      rw [orient_eq] at hp
      have key : enc o' q' = res p := by
        rw [← hp, res_shift]; rfl
      have h2 := F2 o' q' hq'
      rw [key] at h2
      have eo : o' = o := by rw [ho, h2]
      have eq' : q' = q := by rw [hq, h2]
      subst eo
      subst eq'
      have hs : ((122 * i' + 16 * j', j') : Cell) = ((122 * i + 16 * j, j) : Cell) := by
        rw [hlam, hlamdef, ← hp, add_sub_cancel_right]
      rw [hs]

end OMA.Aux201043

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201043.main) := by
  intro h
  have hc := h 3 4 6 (by norm_num) (by norm_num) (by norm_num)
    ⟨OMA.Aux201043.shape, OMA.Aux201043.three, OMA.Aux201043.tiles_ok⟩
  unfold OMA.S_mo_201043.SideLengthCondition at hc
  rcases hc with h1 | ⟨l, m, hmem, heq⟩
  · norm_num at h1
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    push_cast at heq
    omega
