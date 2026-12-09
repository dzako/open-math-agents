import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H3_R2_H1_R1
import Mathlib

/-! Finite sixteen-point certificate, using W40 geometric rules, W93 RUP replay, and the W138 seven-pin adapter. -/
namespace W93Sem
def clauseEval {α : Type} (v : α → Bool) (c : List (α × Bool)) := c.any fun l => v l.1 == l.2
end W93Sem

namespace W40Coloring

abbrev Point := Fin 16
abbrev Coloring := Point → Point → Point → Bool

def Packet (h : Coloring) : Prop :=
  ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)

def Outcome (h : Coloring) : Prop :=
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)

def End3 (h : Coloring) (a b : Point) (s : Bool) : Prop :=
  ∃ x, a < x ∧ x < b ∧ h a x b = s

def End4 (h : Coloring) (a b : Point) (s : Bool) : Prop :=
  ∃ x y, a < x ∧ x < y ∧ y < b ∧ h a x y = s ∧ h x y b = s

def End5 (h : Coloring) (a b : Point) (s : Bool) : Prop :=
  ∃ x y z, a < x ∧ x < y ∧ y < z ∧ z < b ∧
    h a x y = s ∧ h x y z = s ∧ h y z b = s

def Prefix3 (h : Coloring) (b c : Point) (s : Bool) : Prop :=
  ∃ a, a < b ∧ b < c ∧ h a b c = s

def Prefix4 (h : Coloring) (b c : Point) (s : Bool) : Prop :=
  ∃ x a, x < a ∧ a < b ∧ b < c ∧ h x a b = s ∧ h a b c = s

def Prefix5 (h : Coloring) (b c : Point) (s : Bool) : Prop :=
  ∃ x y a, x < y ∧ y < a ∧ a < b ∧ b < c ∧
    h x y a = s ∧ h y a b = s ∧ h a b c = s

theorem end3_intro {h : Coloring} {a b x : Point} {s : Bool}
    (ha : a < x) (hb : x < b) (hc : h a x b = s) : End3 h a b s :=
  ⟨x, ha, hb, hc⟩

theorem end4_intro {h : Coloring} {a b x y : Point} {s : Bool}
    (ha : a < x) (hx : x < y) (hb : y < b)
    (hc : h a x y = s) (hd : h x y b = s) : End4 h a b s :=
  ⟨x, y, ha, hx, hb, hc, hd⟩

theorem end5_intro {h : Coloring} {a b x y z : Point} {s : Bool}
    (ha : a < x) (hx : x < y) (hy : y < z) (hb : z < b)
    (hc : h a x y = s) (hd : h x y z = s) (he : h y z b = s) : End5 h a b s :=
  ⟨x, y, z, ha, hx, hy, hb, hc, hd, he⟩

theorem joined44_forbidden {h : Coloring} (hn : ¬ Outcome h) {a b : Point}
    (hp : End4 h a b true) (hq : End4 h a b false) : False := by
  rcases hp with ⟨x, y, hax, hxy, hyb, haxy, hxyb⟩
  rcases hq with ⟨u, v, hau, huv, hvb, hauv, huvb⟩
  exact hn (Or.inr (Or.inr (Or.inl
    ⟨a, b, x, y, u, v, hax, hxy, hyb, hau, huv, hvb, haxy, hxyb, hauv, huvb⟩)))

theorem joined35_forbidden {h : Coloring} (hn : ¬ Outcome h) {a b : Point}
    (hp : End3 h a b true) (hq : End5 h a b false) : False := by
  rcases hp with ⟨x, hax, hxb, haxb⟩
  rcases hq with ⟨u, v, w, hau, huv, hvw, hwb, hauv, huvw, hvwb⟩
  exact hn (Or.inr (Or.inr (Or.inr
    ⟨a, b, x, u, v, w, hax, hxb, hau, huv, hvw, hwb, haxb, hauv, huvw, hvwb⟩)))

theorem prefix3_intro {h : Coloring} {a b c : Point} {s : Bool}
    (hab : a < b) (hbc : b < c) (hc : h a b c = s) : Prefix3 h b c s :=
  ⟨a, hab, hbc, hc⟩

theorem prefix4_extend {h : Coloring} {a b c : Point} {s : Bool}
    (hab : a < b) (hbc : b < c) (hp : Prefix3 h a b s)
    (hc : h a b c = s) : Prefix4 h b c s := by
  rcases hp with ⟨x, hxa, _, hxab⟩
  exact ⟨x, a, hxa, hab, hbc, hxab, hc⟩

theorem prefix5_extend {h : Coloring} {a b c : Point} {s : Bool}
    (hab : a < b) (hbc : b < c) (hp : Prefix4 h a b s)
    (hc : h a b c = s) : Prefix5 h b c s := by
  rcases hp with ⟨x, y, hxy, hya, _, hxya, hyab⟩
  exact ⟨x, y, a, hxy, hya, hab, hbc, hxya, hyab, hc⟩

theorem true5_forbidden {h : Coloring} (hn : ¬ Outcome h) {a b c : Point}
    (hab : a < b) (hbc : b < c) (hp : Prefix4 h a b true)
    (hc : h a b c = true) : False := by
  rcases hp with ⟨x, y, hxy, hya, _, hxya, hyab⟩
  exact hn (Or.inl ⟨x, y, a, b, c, hxy, hya, hab, hbc, hxya, hyab, hc⟩)

theorem false6_forbidden {h : Coloring} (hn : ¬ Outcome h) {a b c : Point}
    (hab : a < b) (hbc : b < c) (hp : Prefix5 h a b false)
    (hc : h a b c = false) : False := by
  rcases hp with ⟨x, y, z, hxy, hyz, hza, _, hxyz, hyza, hzab⟩
  exact hn (Or.inr (Or.inl
    ⟨x, y, z, a, b, c, hxy, hyz, hza, hab, hbc, hxyz, hyza, hzab, hc⟩))

theorem packet_no_alternation (x y z w : Bool)
    (hp : (x = y ∧ y = z) ∨ (x = y ∧ z = w) ∨ (y = z ∧ z = w)) :
    (x = z → x = y) ∧ (x = w → x = y) ∧
    (x = w → x = z) ∧ (y = w → y = z) := by
  cases x <;> cases y <;> cases z <;> cases w <;> simp_all

end W40Coloring



namespace W40Atoms

abbrev Point := Fin 16
abbrev Atom := (Point × Point × Point) ⊕ (Fin 12 × Point × Point)

end W40Atoms

/- Combine this source with ColoringSemantics.lean and AtomEncoding.lean.
The standalone smoke artifact contains one Mathlib import and all three bodies. -/

namespace W40Rules

open W40Coloring W40Atoms

abbrev Unit := (W40Coloring.Point × W40Coloring.Point × W40Coloring.Point) × Bool
abbrev AtomClause := List (Atom × Bool)

def color (a b c : W40Coloring.Point) : Atom := .inl (a, b, c)
def auxiliary (tag : Fin 12) (a b : W40Coloring.Point) : Atom := .inr (tag, a, b)

def auxiliaryMeaning (h : Coloring) (tag : Fin 12) (a b : W40Coloring.Point) : Prop :=
  match tag.val with
  | 0 => End3 h a b false
  | 1 => End3 h a b true
  | 2 => End4 h a b false
  | 3 => End4 h a b true
  | 4 => End5 h a b false
  | 5 => End5 h a b true
  | 6 => Prefix3 h a b false
  | 7 => Prefix3 h a b true
  | 8 => Prefix4 h a b false
  | 9 => Prefix4 h a b true
  | 10 => Prefix5 h a b false
  | _ => Prefix5 h a b true

noncomputable def atomValue (h : Coloring) : Atom → Bool
  | .inl (a, b, c) => h a b c
  | .inr (tag, a, b) => by
      classical
      exact decide (auxiliaryMeaning h tag a b)

def UnitHolds (h : Coloring) (u : Unit) : Prop :=
  h u.1.1 u.1.2.1 u.1.2.2 = u.2

def UnitsHold (h : Coloring) (units : List Unit) : Prop :=
  ∀ u ∈ units, UnitHolds h u

def fixedUnits : List Unit :=
  [((6, 7, 8), false), ((7, 8, 9), false),
   ((5, 6, 7), true), ((8, 9, 10), true)]

theorem fixedUnits_hold {h : Coloring}
    (h67 : h 6 7 8 = false) (h78 : h 7 8 9 = false)
    (hl : h 5 6 7 = true) (hr : h 8 9 10 = true) :
    UnitsHold h fixedUnits := by
  intro u hu
  simp only [fixedUnits, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · exact h67
  · exact h78
  · exact hl
  · exact hr

theorem unitsHold_append {h : Coloring} {first second : List Unit}
    (hf : UnitsHold h first) (hs : UnitsHold h second) :
    UnitsHold h (first ++ second) := by
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact hf u hu
  · exact hs u hu

inductive Rule where
  | packet (a b c d : W40Coloring.Point) (slot : Fin 4) (bit : Bool)
  | noTrue5 (a b c d e : W40Coloring.Point)
  | noFalse6 (a b c d e f : W40Coloring.Point)
  | end3True (a x b : W40Coloring.Point)
  | end4True (a x y b : W40Coloring.Point)
  | end4False (a x y b : W40Coloring.Point)
  | end5False (a u v w b : W40Coloring.Point)
  | joined44 (a b : W40Coloring.Point)
  | joined35 (a b : W40Coloring.Point)
  | unit (a b c : W40Coloring.Point) (bit : Bool)
  deriving DecidableEq

/- Slots enumerate the increasing triples 012, 013, 023, 123 of a packet. -/
def packetTriple (a b c d : W40Coloring.Point) (slot : Fin 4) : Atom × Atom × Atom :=
  match slot.val with
  | 0 => (color a b c, color a b d, color a c d)
  | 1 => (color a b c, color a b d, color b c d)
  | 2 => (color a b c, color a c d, color b c d)
  | _ => (color a b d, color a c d, color b c d)

def Rule.clause : Rule → AtomClause
  | .packet a b c d slot bit =>
      let t := packetTriple a b c d slot
      [(t.1, !bit), (t.2.1, bit), (t.2.2, !bit)]
  | .noTrue5 a b c d e =>
      [(color a b c, false), (color b c d, false), (color c d e, false)]
  | .noFalse6 a b c d e f =>
      [(color a b c, true), (color b c d, true),
       (color c d e, true), (color d e f, true)]
  | .end3True a x b =>
      [(color a x b, false), (auxiliary 1 a b, true)]
  | .end4True a x y b =>
      [(color a x y, false), (color x y b, false), (auxiliary 3 a b, true)]
  | .end4False a x y b =>
      [(color a x y, true), (color x y b, true), (auxiliary 2 a b, true)]
  | .end5False a u v w b =>
      [(color a u v, true), (color u v w, true),
       (color v w b, true), (auxiliary 4 a b, true)]
  | .joined44 a b => [(auxiliary 3 a b, false), (auxiliary 2 a b, false)]
  | .joined35 a b => [(auxiliary 1 a b, false), (auxiliary 4 a b, false)]
  | .unit a b c bit => [(color a b c, bit)]

def Rule.Valid (units : List Unit) : Rule → Prop
  | .packet a b c d _ _ => a < b ∧ b < c ∧ c < d
  | .noTrue5 a b c d e => a < b ∧ b < c ∧ c < d ∧ d < e
  | .noFalse6 a b c d e f => a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f
  | .end3True a x b => a < x ∧ x < b
  | .end4True a x y b => a < x ∧ x < y ∧ y < b
  | .end4False a x y b => a < x ∧ x < y ∧ y < b
  | .end5False a u v w b => a < u ∧ u < v ∧ v < w ∧ w < b
  | .joined44 a b => a < b
  | .joined35 a b => a < b
  | .unit a b c bit => ((a, b, c), bit) ∈ units

instance instDecidableValid (units : List Unit) (r : Rule) : Decidable (Rule.Valid units r) := by
  cases r <;> dsimp [Rule.Valid] <;> infer_instance

theorem clause_of_literal {values : Atom → Bool} {clause : AtomClause}
    {a : Atom} {bit : Bool} (hm : (a, bit) ∈ clause) (hv : values a = bit) :
    W93Sem.clauseEval values clause = true := by
  apply List.any_eq_true.mpr
  exact ⟨(a, bit), hm, by simpa using hv⟩

theorem forced_literal {values : Atom → Bool} {clause : AtomClause}
    {a : Atom} {bit : Bool} (hn : W93Sem.clauseEval values clause ≠ true)
    (hm : (a, bit) ∈ clause) : values a = !bit := by
  have hne : values a ≠ bit := fun he => hn (clause_of_literal hm he)
  cases bit <;> cases he : values a <;> simp_all

theorem orientation_forced {h : Coloring} {clause : AtomClause}
    {a b c : W40Coloring.Point} {bit : Bool}
    (hn : W93Sem.clauseEval (atomValue h) clause ≠ true)
    (hm : (color a b c, bit) ∈ clause) : h a b c = !bit := by
  simpa [atomValue, color] using forced_literal hn hm

theorem noABA_clause_sound (values : Atom → Bool) (x y z : Atom) (bit : Bool)
    (hp : values x = values z → values x = values y) :
    W93Sem.clauseEval values [(x, !bit), (y, bit), (z, !bit)] = true := by
  cases hx : values x <;> cases hy : values y <;> cases hz : values z <;>
    cases bit <;> simp_all [W93Sem.clauseEval]

theorem packet_selected_noABA {h : Coloring} (hp : Packet h)
    {a b c d : W40Coloring.Point} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (slot : Fin 4) :
    let t := packetTriple a b c d slot
    atomValue h t.1 = atomValue h t.2.2 → atomValue h t.1 = atomValue h t.2.1 := by
  have hn := packet_no_alternation (h a b c) (h a b d) (h a c d) (h b c d)
    (hp a b c d hab hbc hcd)
  have allSlots : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have hs := allSlots slot
  rcases hs with rfl | rfl | rfl | rfl
  · simpa [packetTriple, atomValue, color] using hn.1
  · simpa [packetTriple, atomValue, color] using hn.2.1
  · simpa [packetTriple, atomValue, color] using hn.2.2.1
  · simpa [packetTriple, atomValue, color] using hn.2.2.2

theorem clause_sound {h : Coloring} {units : List Unit} {r : Rule}
    (hp : Packet h) (hn : ¬ Outcome h) (hu : UnitsHold h units)
    (hv : Rule.Valid units r) :
    W93Sem.clauseEval (atomValue h) r.clause = true := by
  classical
  cases r with
  | packet a b c d slot bit =>
      rcases hv with ⟨hab, hbc, hcd⟩
      exact noABA_clause_sound (atomValue h) _ _ _ bit
        (packet_selected_noABA hp hab hbc hcd slot)
  | noTrue5 a b c d e =>
      rcases hv with ⟨hab, hbc, hcd, hde⟩
      apply Classical.byContradiction
      intro hbad
      have habc : h a b c = true := orientation_forced (bit := false) hbad
        (by simp [Rule.clause])
      have hbcd : h b c d = true := orientation_forced (bit := false) hbad
        (by simp [Rule.clause])
      have hcde : h c d e = true := orientation_forced (bit := false) hbad
        (by simp [Rule.clause])
      exact hn (Or.inl ⟨a, b, c, d, e, hab, hbc, hcd, hde, habc, hbcd, hcde⟩)
  | noFalse6 a b c d e f =>
      rcases hv with ⟨hab, hbc, hcd, hde, hef⟩
      apply Classical.byContradiction
      intro hbad
      have habc : h a b c = false := orientation_forced (bit := true) hbad
        (by simp [Rule.clause])
      have hbcd : h b c d = false := orientation_forced (bit := true) hbad
        (by simp [Rule.clause])
      have hcde : h c d e = false := orientation_forced (bit := true) hbad
        (by simp [Rule.clause])
      have hdef : h d e f = false := orientation_forced (bit := true) hbad
        (by simp [Rule.clause])
      exact hn (Or.inr (Or.inl
        ⟨a, b, c, d, e, f, hab, hbc, hcd, hde, hef, habc, hbcd, hcde, hdef⟩))
  | end3True a x b =>
      rcases hv with ⟨hax, hxb⟩
      apply Classical.byContradiction
      intro hbad
      have haxb : h a x b = true := orientation_forced (bit := false) hbad
        (by simp [Rule.clause])
      have hend : End3 h a b true := end3_intro hax hxb haxb
      apply hbad
      apply clause_of_literal (a := auxiliary 1 a b) (bit := true)
      · simp [Rule.clause]
      · exact decide_eq_true hend
  | end4True a x y b =>
      rcases hv with ⟨hax, hxy, hyb⟩
      apply Classical.byContradiction
      intro hbad
      have haxy : h a x y = true := orientation_forced (bit := false) hbad
        (by simp [Rule.clause])
      have hxyb : h x y b = true := orientation_forced (bit := false) hbad
        (by simp [Rule.clause])
      have hend : End4 h a b true := end4_intro hax hxy hyb haxy hxyb
      apply hbad
      apply clause_of_literal (a := auxiliary 3 a b) (bit := true)
      · simp [Rule.clause]
      · exact decide_eq_true hend
  | end4False a x y b =>
      rcases hv with ⟨hax, hxy, hyb⟩
      apply Classical.byContradiction
      intro hbad
      have haxy : h a x y = false := orientation_forced (bit := true) hbad
        (by simp [Rule.clause])
      have hxyb : h x y b = false := orientation_forced (bit := true) hbad
        (by simp [Rule.clause])
      have hend : End4 h a b false := end4_intro hax hxy hyb haxy hxyb
      apply hbad
      apply clause_of_literal (a := auxiliary 2 a b) (bit := true)
      · simp [Rule.clause]
      · exact decide_eq_true hend
  | end5False a u v w b =>
      rcases hv with ⟨hau, huv, hvw, hwb⟩
      apply Classical.byContradiction
      intro hbad
      have hauv : h a u v = false := orientation_forced (bit := true) hbad
        (by simp [Rule.clause])
      have huvw : h u v w = false := orientation_forced (bit := true) hbad
        (by simp [Rule.clause])
      have hvwb : h v w b = false := orientation_forced (bit := true) hbad
        (by simp [Rule.clause])
      have hend : End5 h a b false := end5_intro hau huv hvw hwb hauv huvw hvwb
      apply hbad
      apply clause_of_literal (a := auxiliary 4 a b) (bit := true)
      · simp [Rule.clause]
      · exact decide_eq_true hend
  | joined44 a b =>
      apply Classical.byContradiction
      intro hbad
      have hleft : atomValue h (auxiliary 3 a b) = true :=
        forced_literal (bit := false) hbad (by simp [Rule.clause])
      have hright : atomValue h (auxiliary 2 a b) = true :=
        forced_literal (bit := false) hbad (by simp [Rule.clause])
      have hl : End4 h a b true := by
        exact of_decide_eq_true hleft
      have hr : End4 h a b false := by
        exact of_decide_eq_true hright
      exact joined44_forbidden hn hl hr
  | joined35 a b =>
      apply Classical.byContradiction
      intro hbad
      have hleft : atomValue h (auxiliary 1 a b) = true :=
        forced_literal (bit := false) hbad (by simp [Rule.clause])
      have hright : atomValue h (auxiliary 4 a b) = true :=
        forced_literal (bit := false) hbad (by simp [Rule.clause])
      have hl : End3 h a b true := by
        exact of_decide_eq_true hleft
      have hr : End5 h a b false := by
        exact of_decide_eq_true hright
      exact joined35_forbidden hn hl hr
  | unit a b c bit =>
      apply clause_of_literal (a := color a b c) (bit := bit)
      · simp [Rule.clause]
      · simpa [atomValue, color, UnitHolds] using hu ((a, b, c), bit) hv

end W40Rules


namespace W93Rup

abbrev Clause := List Nat

def Satisfied (p : Nat → Prop) (clause : Clause) : Prop :=
  ∃ l ∈ clause, p l

def Compatible (p : Nat → Prop) (mask : Nat) : Prop :=
  ∀ l, mask.testBit l = true → ¬ p l

def mark (mask l : Nat) : Nat := mask ||| 2 ^ l

theorem compatible_mark {p : Nat → Prop} {mask l : Nat}
    (hm : Compatible p mask) (hl : ¬ p l) : Compatible p (mark mask l) := by
  intro j hj
  by_cases h : l = j
  · subst j
    exact hl
  · apply hm j
    simpa [mark, Nat.testBit_two_pow, h] using hj

theorem compatible_seed {p : Nat → Prop} (xs : Clause) (mask : Nat)
    (hm : Compatible p mask) (hn : ∀ l ∈ xs, ¬ p l) :
    Compatible p (xs.foldl mark mask) := by
  induction xs generalizing mask with
  | nil => exact hm
  | cons x xs ih =>
    exact ih (mark mask x) (compatible_mark hm (hn x (by simp)))
      (fun l hl => hn l (by simp [hl]))

def run (db : Nat → Clause) (opp : Nat → Nat) (bound : Nat) (mask : Nat) :
    List Nat → Bool
  | [] => false
  | j :: js =>
    if j < bound then
      match (db j).filter (fun l => !(mask.testBit l)) with
      | [] => true
      | [v] => run db opp bound (mark mask (opp v)) js
      | _ => false
    else false

theorem run_conflict {p : Nat → Prop} {db : Nat → Clause} {opp : Nat → Nat}
    (hop : ∀ l, p l → ¬ p (opp l)) {bound : Nat}
    (earlier : ∀ j, j < bound → Satisfied p (db j)) (hints : List Nat) (mask : Nat)
    (hm : Compatible p mask) (ok : run db opp bound mask hints = true) : False := by
  induction hints generalizing mask with
  | nil => simp [run] at ok
  | cons j js ih =>
    by_cases hj : j < bound
    · obtain ⟨l, hl, hp⟩ := earlier j hj
      have hfree : l ∈ (db j).filter (fun t => !(mask.testBit t)) := by
        apply List.mem_filter.mpr
        refine ⟨hl, ?_⟩
        cases hb : mask.testBit l with
        | false => rfl
        | true => exact False.elim (hm l hb hp)
      cases hs : (db j).filter (fun t => !(mask.testBit t)) with
      | nil => simp [hs] at hfree
      | cons x xs =>
        cases xs with
        | nil =>
          have he : l = x := by simpa [hs] using hfree
          subst l
          apply ih (mark mask (opp x)) (compatible_mark hm (hop x hp))
          simpa only [run, if_pos hj, hs] using ok
        | cons y ys => simp [run, hj, hs] at ok
    · simp [run, hj] at ok

theorem consequence {p : Nat → Prop} {db : Nat → Clause} {opp : Nat → Nat}
    (hop : ∀ l, p l → ¬ p (opp l)) {bound : Nat}
    (earlier : ∀ j, j < bound → Satisfied p (db j)) (claim hints : Clause)
    (ok : run db opp bound (claim.foldl mark 0) hints = true) : Satisfied p claim := by
  apply Classical.byContradiction
  intro hn
  have none : ∀ l ∈ claim, ¬ p l := fun l hl hp => hn ⟨l, hl, hp⟩
  have zero : Compatible p 0 := by intro l h; simp at h
  exact run_conflict hop earlier hints _ (compatible_seed claim 0 zero none) ok

/-- An increasing row number makes an externally supplied proof trace acyclic. -/
theorem replay {p : Nat → Prop} {db hints : Nat → Clause} {opp : Nat → Nat}
    (hop : ∀ l, p l → ¬ p (opp l)) {base last : Nat}
    (inputs : ∀ i, i < base → Satisfied p (db i))
    (checks : ∀ i, base ≤ i → i ≤ last →
      run db opp i ((db i).foldl mark 0) (hints i) = true) :
    ∀ i, i ≤ last → Satisfied p (db i) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases hb : i < base
    · exact inputs i hb
    · exact consequence hop (fun j hj => ih j hj (Nat.le_trans (Nat.le_of_lt hj) hi))
        (db i) (hints i) (checks i (Nat.le_of_not_lt hb) hi)

end W93Rup



namespace W93Proof
def lit0 : Array Nat := #[8845791233,8845815809,8661245953,8854183937,8849991680,8862576641,8862601217,8870969345,8698996738,8719974403,8971636739,8971685891,8740943876,9055526917,9139408905,9227524110,9235896334,9298821135,9319782416,9407864851,9491755029,9701490715,9718272027,9793769501,9827356703,9844101151,9911210017,8803926055,0x260c15027,0x27581882e,0x28541a033,0x286c1b033,0x2abc1d039,9227597884,9227634750,8938192957,9240182845,9235990588,9248575549,9256968253,8971763773,9273753661,9273790525,9298927677,9005301823,9001109566,9324068927,9319876670,9013694527,9328269374,9017894974,9345054782,9345124414,9357639743,9064026177,9407959105,9420552256,9089204289,9433137217,9437337664,9462605888,9479272514,9139535939,9491857475,9143736386,9496057922,9517031491,9525424195,9177282628,9537992772,9185679428,9554778180,9554917444,9575751749,9680656464,9701601361,9768706131,9831630932,9844215893,9848416340,0x254c2f05b,0x25c834862,0x263445065,9177352294,0x263c34067,0x264836866,0x264847866,0x26484786c,0x26ac3706b,0x272441071,9173196913,0x27483e870,0x27583a872,0x279c3b075,0x27a83d874,0x28203e87a,0x28544107f,0x286c4307f,9320061080,9680771224,9680812184,9328453784,9689163928,9336846488,9697556632,9345239192,9705949336,9705990296,9353631896,9714342040,9714383000,9362024600,9722775704,9731168408,9739561112,9408143515,9764661402,9764739226,9777324187,9777324191,9420736666,9781524634,9433321627,9794109595,9789917338,9794109603,9441714331,9437522074]
def lit1 : Array Nat := #[9802424475,9798310042,9806702746,9827578013,9827684509,9827684511,9479456924,9844363421,9844469917,9496242332,9848670364,9861255325,9869541533,9869648029,9877934237,9538177182,9898887326,9899022494,9550762143,9911472287,9915672734,9915807902,9924200606,9966160032,0x25447a0a3,9999722658,0x254c540a3,0x254c7b0a3,0x25547c0a3,0x258c550a9,0x25bc580af,0x25bc610af,0x25bc610b1,9412384942,0x25c4620af,0x25c0628ae,0x25c4620b3,0x25c85a8ae,0x25cc630af,0x25c8638ae,0x25d4640af,0x25d4640b7,9437563054,0x25dc650af,0x25e0668ae,9471105200,0x25fc690b1,0x25fc690b3,9479497904,0x26006a8b0,0x260c6b0b1,0x260c6b0b7,9496283312,0x26106c8b0,0x26186d8b0,0x26385a8b2,0x263c710b5,9550803123,0x26445b0b3,9555003570,0x26485c8b2,0x2648738b2,0x2650748b2,0x26585e8b2,0x2680788b4,0x26a07a8b6,0x26a85e8b6,0x26a87b8b6,0x26cc5e0b9,0x2714690c3,0x2714690c5,0x2710698c4,0x2718638c2,0x27186a8c2,0x27186a8c6,0x2724640c3,9496320194,0x2728658c2,0x27286c8c2,0x27286c8ca,0x27306d8c2,0x2748688c2,0x2758638c4,0x2758718c4,0x2758718c6,0x2764640c5,0x2764720c5,0x2764720c9,9555040452,0x2768658c4,0x2768738c4,0x2770748c4,0x279c640c7,0x279c760c7,0x279c760c9,0x27a0658c6,0x27a8788c6,0x27c0688c6,9617957065,0x2820688cc,0x2848718d2,0x2848718d4,0x28546b0d3,0x2854720d3,9555069138,0x28586c8d2,0x2858738d2,0x2858738d8,9567654099,0x28946c0d5,0x2898788d4,0x295c730e3,0x2978798e6,0x29807a8e8,0x298c750e5,9605445868,0x2a20778ec,0x2a287a8f0,0x2abc7b0f3,0x2adc7b0f5,0x2afc7c0f7,0x25bc83105,0x25bc8c105,0x25bc8c107,9777463557,9773271300,0x25c48d105,0x25c48d109]
def lit2 : Array Nat := #[0x25d48f105,9802641669,0x25ec92105,9827795207,0x25fc93107,9836187911,0x260485107,9844580615,9840388358,0x260c95107,0x260c9510d,0x261c97107,9869758727,0x262489107,0x262498107,0x262498113,0x262c99107,9911689481,9936867593,0x265c89109,0x265ca0109,0x265ca0113,0x268c8910b,0x26a4a810d,0x254c8910d,0x26ac8910d,0x26aca910d,0x26aca9113,0x26b4aa10d,0x26bc8b10d,0x26cc8910f,0x26ccae113,0x26dc89111,0x26ec8a113,0x26ecb1113,0x26f48b113,0x26f4b2113,0x26fcb3113,0x2704b4115,0x270cb6117,0x271493119,0x27109391a,9844617497,0x272495119,0x273497119,0x273c98119,0x274499119,0x27549b119,0x27588e91a,0x27589c91a,0x27648f11b,0x27649d11b,0x27649d11f,9915926810,0x27689091a,0x27789291a,0x277ca011b,0x279c8f11d,0x279ca211d,0x279ca211f,0x27cca711f,0x27c8a7920,0x27dca911f,0x284894926,0x28489c926,0x28489c928,0x285495127,0x28549d127,0x28549d12b,9936929063,0x286c98127,0x286ca0127,0x288ca212b,9962086697,0x25449712b,0x28c4a912b,0x28c0a992a,0x28c4a9131,0x28ccaa12b,0x28e4ad12d,0x295c9e139,0x29649f139,0x296ca0139,0x2978a793c,0x298ca013b,0x298ca913b,0x2994aa13b,0x299cab13b,0x29a4ac13b,0x29b4ae13d,0x29d4af13f,0x29d4af141,0x29f4a1141,0x29f4b1141,0x29fcb2141,0x2a04b3141,0x2a7caf149,0x258ca614b,0x2574a914f,0x2abca914f,0x2adcaf153,0x2ae4aa151,0x2aecab151,0x258caa153,0x2afcaa153,0x2afcb1153,0x2b04ab153,0x2b04b2153,0x2b0cb3153,0x2b14b4155,0x2b14b4157,0x2b1cb5155,0x2b24b6157,0x25fcb816f,0x2714b816f,0x2714bf16f,0x2604b916f,0x271cb916f,0x271cc016f,0x2724c116f,0x272cbb16f,0x272cc216f,0x273cc416f,0x2638b9970,0x2758b9970,0x2758c7970,0x2764ba171,0x2764c8171]
def lit3 : Array Nat := #[0x2764c8175,0x2648bb970,0x2768bb970,0x2650bc970,0x2770bc970,0x277ccb171,0x278ccd171,0x279cba173,0x279cce173,0x279cce175,0x2678bb972,0x27a4bb173,0x27a0cf972,0x27a0cf976,0x27a8d0972,0x27a8d0978,0x27c8d3976,0x27dcd5175,0x27ecd7175,0x27f0d8976,0x27f0d8978,0x2800da976,0x2848c797e,0x2848c7980,0x2854c117f,0x2854c817f,0x2648c297e,0x2858c297e,0x2858c997e,0x286ccb17f,0x288cce183,0x28b8d4986,0x26a8c4982,0x28c4d5183,0x28e4c3185,0x28f4da185,0x2924dd189,0x292cde189,0x295cc918f,0x2958cf98e,0x2958cf992,0x2974cc18f,0x2978d3992,0x2980d4994,0x298ccb191,0x298cd5191,0x2994d6191,0x299cd7191,0x29b4cb193,0x29b4d9197,0x29d4db197,0x26eccc197,0x29f4dd197,0x29f4dd199,0x29fcde197,0x29fcde19b,0x2a04df197,0x2a50d099e,0x2a50d899e,0x2a60d299e,0x2abcd51a7,0x2adcd51a9,0x2adcdb1ab,0x26ecd61ab,0x2afcd61ab,0x2afcdd1ab,0x2af8dd9aa,0x2afcdd1ad,0x2af8dd9ac,0x2b04d71ab,0x2b04de1ab,0x2b00de9aa,0x2b24e11af,0x2b2cdb1b3,0x2b30da9b0,0x2b48dd9b2,0x2b78dc9b6,0x2bacde1bb,0x2ba8de9ba,0x2bbce11bd,0x2848e39c4,0x2848eb9c4,0x2848eb9c6,0x2764e41c5,0x2768e59c4,0x2858e59c4,0x2858ed9c4,0x285ced1cb,0x2778e79c4,0x2868e79c4,0x2788e99c4,0x2878e99c4,0x27a4e51c7,0x2894f41c7,0x2890f49ca,0x2898e69c6,0x2898f59c6,0x28b0f99ca,0x28b8fa9cc,0x2939089d2,0x2954f31d9,0x295ced1d7,0x295cf41d7,0x295cf41db,0x2958f49da,0x27cced1d9,0x297ced1d9,0x297cf91d9,0x298cef1d9,0x298cfb1d9,0x2994fc1d9,0x299cf11d9,0x299cfd1d9,0x29a4f21d9,0x29d5021df,0x29d9039dc,0x29e0f19dc,0x29e1049dc,0x29ed051e5,0x29f5061df,0x29f1069de,0x29fd071df,0x29f9079de,0x27ccf41e7,0x2a24f91e7,0x2a50f59e8,0x2804f71e9,0x2a7d021ed]
def lit4 : Array Nat := #[0x2ab8fb9f2,0x2adcfb1f5,0x2ae1039f4,0x2834fc1f7,0x2afcfc1f7,0x2b2d021fd,0x2b2d021ff,0x2b31009fc,0x2b31039fc,0x2b4d06201,0x2b7903a04,0x28890aa12,0x29590ba12,0x295912a12,0x297115a12,0x28b50b215,0x297d0b215,0x28bd0c215,0x28c50d215,0x298d0d215,0x298d18215,0x28cd0e215,0x29950e215,0x299519215,0x299d1a215,0x29a51b215,0x29b51d21b,0x29b91ea16,0x29d90ea18,0x29d921a18,0x29d921a1c,0x29e122a18,0x29250e21b,0x29f10ea1a,0x29f52421b,0x29f124a1a,0x29fd2521b,0x2a052621b,0x2a0927a1c,0x2a152821d,0x2a1d2921f,0x2a2516223,0x2a511ca24,0x2a511ca26,0x2a5d1d225,0x28f515225,0x2a7d20229,0x2a8115a26,0x2a8121a26,0x2a9915a28,0x2a9924a28,0x2a9924a2a,0x2ab51722d,0x2abd1822d,0x2ab918a2c,0x2ac51922d,0x2ae51922f,0x292519231,0x2afd19231,0x2afd24231,0x2b051a231,0x2b0525231,0x2b0d26231,0x2b1527233,0x2b1527235,0x2b1d28233,0x2b2d20239,0x2b2d2023b,0x2b311ea38,0x2b3121a38,0x2b3922a38,0x2b4123a38,0x2b6127a3c,0x292121a40,0x2b7921a40,0x2bbd2924b,0x2a2d30255,0x2a3531255,0x2a3d32255,0x2a4533255,0x2a4d34255,0x2a5135a58,0x29b52d257,0x29bd2e257,0x2a853b259,0x29ad3025f,0x2ab135a5e,0x2ab135a60,0x29b53125f,0x2ab936a5e,0x2ab936a62,0x2ac137a5e,0x2ac938a5e,0x2ad139a5e,0x2ad93aa62,0x2ae13ba60,0x2af932a62,0x2af93ea62,0x2af93ea64,0x2b013fa62,0x2b0934a62,0x2b1141a64,0x2b2d3626b,0x2b2d3a26b,0x29dd3726b,0x2b353726b,0x2b353b26b,0x2b3d3c26b,0x2b4d3e26d,0x2b553f26d,0x2b654126f,0x2b6541271,0x2b853f275,0x2ba53d279,0x2ba54327b,0x2bc543283,0x2a5545289,0x2abd46289,0x2a6147a88,0x2a8147a8a,0x2ae150a8a,0x2ae951a8a,0x2af953a8c,0x2b0154a8c,0x2b2d4f295,0x2b314ca94,0x2b3150a94,0x2b3951a94]
def lit5 : Array Nat := #[0x2b4152a94,0x2b494ca96,0x2aa94da98,0x2b7950a9e,0x2b2d5b2ad,0x2b2d5b2af,0x2ae158aac,0x2b35582ad,0x2b355c2ad,0x2b3d5d2ad,0x2b65622b1,0x2af95cab6,0x2b7d5f2b7,0x2b15602bf,0x2bad602bf,0x2ba960abe,0x2bad622bf,0x2ba962abe,0x2bad622c1,0x2bb5612bf,0x2bb5632bf,0x2bbd612c1,0x2bbd642c1,0x2bc5642c5,0x2b7d662cb,0x2b95672cd,0x2b996dacc,0x2ba16eace,0x2ba16ead0,0x2bad6c2d3,0x2ba972ade,0x2ba972ae0,0x2bb173ade,0x2bb974ae0,0x2bc5742e5,0x2bc174ae4,0x2bc5762eb,0x2bc5772eb,0x2bc177aea,9227591680,9319870464,9336647680,9345036288,9361813504,9370202112,9378590720,9403760640,9412149248,9420537856,9437315072,9445703680,9479262208,9496039424,9504428032,9537986560,9554763776,9596710912,9605103616,9680617474,9689006082,9705783298,9764507650,9781284866,9898733570,9915510786,0x25c831004,0x25e031004,0x260032004,0x268034004,0x275839006,0x27a83a006,0x28483f008,9680764942,9705930766,9722707982,9731096590,9781432334,9898881038,0x25c857010,0x25e057010,0x261058010,0x263859010,0x26805a010,0x26d85d010,0x271861012,0x272861012,0x273061012,0x275862012,0x27a863012,0x284869014,0x28986a014,0x28a86a014,0x27588d01c,0x27f09001c,0x28489301e,0x2758b8024,0x2768b8024,0x27a8b9024,0x2898e302c,0x28e0e502c,0x2a50f4030,9680764988,9689153596,9697542204,9705930812,9714319420,9722708028,9731096636,9773043772,9781432380,9789820988,9798209596,9806598204,9831768124,9848545340,9898881084,9915658300,9991163964,0x25c05703e,0x25c85703e,0x25d85703e,0x25e05703e,0x26005803e,0x26105803e,0x26205803e,0x26385903e,0x26485903e,0x26785a03e]
def lit6 : Array Nat := #[0x26805a03e,0x26985b03e,0x26c05c03e,0x271861040,0x272861040,0x273061040,0x274061040,0x274861040,0x275862040,0x276862040,0x27a063040,0x27a863040,0x27b863040,0x27c063040,0x27c864040,0x27f065040,0x280065040,0x280865040,0x281866040,0x284869042,0x28906a042,0x28986a042,0x28b06b042,0x28e06c042,0x28f06c042,0x295871044,0x2a5077046,0x2a6077046,0x2a6877046,0x2a7077046,0x2a8878046,0x2b307e04a,0x27588d052,0x27688d052,0x27a88e052,0x284893054,0x2a50a3058,0x2af8a905a,0x2b30ad05c,0x2758b8062,0x2768b8062,0x27a8b9062,0x27b8b9062,0x27f0bb062,0x2848bf064,0x28b0c1064,0x2a50cf068,0x2a60cf068,0x2a88d0068,0x2aa8d2068,0x2b30d806c,0x2848e2070,0x2898e3070,0x2a50f4074,0x2a88f5074,0x29590907e,0x25c082098,0x25c882098,0x25d882098,0x25e082098,0x25e882098,0x260083098,0x261083098,0x261883098,0x262883098,0x263884098,0x264884098,0x265084098,0x267885098,0x268085098,0x269886098,0x26a086098,0x26a886098,0x26c087098,0x26d087098,0x26e088098,0x26e889098,0x27188c09a,0x27288c09a,0x27308c09a,0x27588d09a,0x27688d09a,0x27a08e09a,0x27a88e09a,0x27c88f09a,0x27f09009a,0x27f89009a,0x28009009a,0x28489309c,0x28909409c,0x28989409c,0x28b09509c,0x28c09509c,0x28f09609c,0x29209809c,0x29589c09e,0x29b89e09e,0x29f0a009e,0x2a50a30a0,0x2a68a30a0,0x2a80a40a0,0x2a88a40a0,0x2af8a90a2,0x2b30ad0a4,0x2b38ad0a4,0x2758b80ae,0x2768b80ae,0x27a0b90ae,0x27a8b90ae,0x27b8b90ae,0x27c8ba0ae,0x27d0ba0ae,0x27f0bb0ae,0x2800bb0ae,0x2818bc0ae,0x2820bc0ae,0x2830bd0ae,0x2838bd0ae,0x2840be0ae,0x2848bf0b0,0x2890c00b0,0x2898c00b0,0x28a8c00b0,0x28b0c10b0,0x28e0c20b0,0x28e8c20b0,0x28f0c20b0,0x2908c30b0]
def lit7 : Array Nat := #[0x2910c30b0,0x2918c30b0,0x2920c40b0,0x2938c50b0,0x2958c70b2,0x2978c80b2,0x29b8c90b2,0x29c0c90b2,0x29d8ca0b2,0x29e0ca0b2,0x29f0cb0b2,0x29f8cb0b2,0x2a08cc0b2,0x2a20ce0b4,0x2a50cf0b4,0x2a60cf0b4,0x2a80d00b4,0x2a88d00b4,0x2a90d00b4,0x2aa8d20b4,0x2af8d50b6,0x2b30d80b8,0x2b40d80b8,0x2b48d90b8,0x2b50d90b8,0x2b60da0b8,0x2ba8dd0bc,0x2848e20c2,0x2890e30c2,0x2898e30c2,0x28a8e30c2,0x28b0e40c2,0x28e0e50c2,0x28e8e50c2,0x28f0e50c2,0x2908e60c2,0x2910e60c2,0x2938e80c2,0x2958eb0c4,0x29b8ed0c4,0x29c0ed0c4,0x29d8ee0c4,0x29e0ee0c4,0x29f0ef0c4,0x29f8ef0c4,0x2a08f00c4,0x2a50f40c6,0x2a60f40c6,0x2a68f40c6,0x2a70f40c6,0x2a80f50c6,0x2a88f50c6,0x2a90f50c6,0x2a98f60c6,0x2aa8f70c6,0x2ab0f90c8,0x2b30fe0ca,0x2b38fe0ca,0x2b40fe0ca,0x2b48ff0ca,0x2b61000ca,0x2b81020cc,0x2959090d2,0x29d90c0d2,0x29e10c0d2,0x29f10d0d2,0x29f90d0d2,0x2a51120d4,0x2a81130d4,0x2a99140d4,0x2af9180d6,0x2b311c0d8,0x2b491d0d8,0x2b611e0d8,0x2b79200da,0x2af9310e4,0x2b394a0ee,0x2b494b0ee,0x2b614c0ee,0x2848e2118,0x29b8ed11a,0x29d8ee11a,0x29e0ee11a,0x2a50f411c,0x2ac0f911e,0x2ae0fa11e,0x2af8fb11e,0x2b30fe120,0x2ba906124,0x295909126,0x296109126,0x296909126,0x297109126,0x29b90b126,0x29d90c126,0x29f10d126,0x2a5112128,0x2ae11712a,0x2af91812a,0x2b314a146,0x2ba95f152,0x29b8ed170,0x29c0ed170,0x29c8ed170,0x29d8ee170,0x29e0ee170,0x29e8ee170,0x29f0ef170,0x29f8ef170,0x2a08f0170,0x2a50f4172,0x2a60f4172,0x2a68f4172,0x2a70f4172,0x2a80f5172,0x2a88f5172,0x2a90f5172,0x2a98f6172,0x2aa8f7172,0x2ab0f9174,0x2ae0fa174,0x2af8fb174,0x2b00fb174,0x2b30fe176,0x2b38fe176,0x2b40fe176,0x2b48ff176,0x2b50ff176]
def lit8 : Array Nat := #[0x2b6100176,0x29590917e,0x29710917e,0x29b90b17e,0x29c10b17e,0x29d90c17e,0x2ae117182,0x2af918182,0x2ae130190,0x2ae930190,0x2af931190,0x2b1132190,0x2ba93e196,0x2ae94519c,0x2b314a19e,0x2b394a19e,0x2b414a19e,0x2b494b19e,0x2b514b19e,0x2b594b19e,0x2b614c19e,0x2b694c19e,0x2b714d19e,0x2b794f1a0,0x2b91501a0,0x2b99501a0,0x2ba1511a0,0x2ba9531a2,0x2bc1551a4,0x2b91661b0,0x2b99661b0,0x2ba1671b0,0x2ba9691b2,0x2bc16c1b4,0x2ba96f1b6,0x2bb16f1b6,0x2bb9701b6,0x2bc1721b8,0x2bc1751ba,0x2959091c4,0x2961091c4,0x2971091c4,0x29b90b1c4,0x29c10b1c4,0x29c90b1c4,0x29d90c1c4,0x29e10c1c4,0x29f10d1c4,0x29f90d1c4,0x2a090e1c4,0x2a51121c6,0x2a61121c6,0x2a69121c6,0x2a71121c6,0x2a81131c6,0x2a89131c6,0x2a99141c6,0x2aa9151c6,0x2ae1171c8,0x2af9181c8,0x2b01181c8,0x2b09181c8,0x2b11191c8,0x2b311c1ca,0x2b391c1ca,0x2b411c1ca,0x2b491d1ca,0x2b511d1ca,0x2b611e1ca,0x2b711f1ca,0x2b91211cc,0x2ba1221cc,0x2ba9241ce,0x2bb9251ce,0x2bc1271d0,0x2b913b1dc,0x2ba93e1de,0x2bc1411e0,0x2b314a1e8,0x2b394a1e8,0x2b414a1e8,0x2b494b1e8,0x2b514b1e8,0x2b614c1e8,0x2b694c1e8,0x2b714d1e8,0x2b794f1ea,0x2b814f1ea,0x2b91501ea,0x2ba1511ea,0x2bc1551ee,0x2b31561f2,0x2b41561f2,0x2b91661fc,0x2b99661fc,0x2ba1671fc,0x2bc16c200,0x2ba96f204,0x2bb16f204,0x2bb970204,0x2bc172206,0x2a512b212,0x2a612b212,0x2a692b212,0x2a812c212,0x2a892c212,0x2a992d212,0x2aa12d212,0x2aa92e212,0x2b6137216,0x2ba93e21a,0x2bb93f21a,0x2bc14121c,0x2b314a224,0x2b394a224,0x2b494b224,0x2b614c224,0x2b794f226,0x2b9150226,0x2ba953228,0x2bb153228,0x2bc15522a,0x2ba95f230,0x2b9166238,0x2b9966238,0x2ba167238,0x2ba96923a,0x2bc16c23c]
def lit9 : Array Nat := #[0x2ba96f240,0x2bb970240,0x2bc172242,0x2b915c260,0x2ba95f262,0x2bb960262,0x2bc162264,0x2ba95f28c,0x2bb96028c,0x2bc16228e,0x2b9166294,0x2b9966294,0x2ba167294,0x2ba969296,0x2bb169296,0x2bb96a296,0x2bc16c298,0x2ba96f29e,0x2bb16f29e,0x2bb97029e,0x2bc1722a0,0x2bc16c2b0,0x2ba96f2b6,0x2bb9702b6,0x2bc1752be,0x2bc1722cc,0x2bc1752d2,0x2bc1752de,0x123226c1e801,0x12562741e801,0x12622741e801,0x12662741e801,0x126a2741e801,0x126e2741e801,0x127627c1e801,0x128a2841e801,0x12a628c1e801,0x12aa28c1e801,0x12ae28c1e801,0x12b228c1e801,0x12be29c1e801,0x12c62a41e801,0x12ca2a41e801,0x12ce2a41e801,0x12d22ac1e801,0x12d62ac1e801,0x12da2b41e801,0x12de2bc1f801,0x13062c41f801,0x13122c41f801,0x13162c41f801,0x13222cc1f801,0x133a2d41f801,0x13562dc1f801,0x135a2dc1f801,0x135e2dc1f801,0x13662e41f801,0x137a2f41f801,0x13863041f801,0x139230c20801,0x139e30c20801,0x13a230c20801,0x13a630c20801,0x13aa30c20801,0x13b231420801,0x13ce31c20801,0x13ee32420801,0x13f232420801,0x142a34c21801,0x146235c21801,0x146635c21801,0x146a35c21801,0x147636421801,0x148236c21801,0x149237421801,0x149637421801,0x149a37421801,0x149e37c21801,0x14a237c21801,0x14a638421801,0x14aa38c22801,0x14c639422801,0x14ca39422801,0x14ce39422801,0x14d239422801,0x14ea3a422801,0x156e3d424801,0x157e3dc24801,0x15823dc24801,0x15863dc24801,0x158a3e424801,0x158e3e424801,0x15923ec24801,0x15da3fc26801,0x15de40426801,0x15e240c27801,0x132242428803,0x135643428803,0x135a43428803,0x135e43428803,0x136e44428803,0x137644c28803,0x137a44c28803,0x137e44c28803,0x138645c28803,0x13b246c29803,0x142a49c2a803,0x14964c42a803,0x149e4cc2a803,0x14aa4e42b803,0x14c64ec2b803,0x156e5442d803,0x157e54c2d803,0x158254c2d803,0x158654c2d803,0x158e5542d803,0x159255c2d803,0x15d658c2f803,0x15de5942f803,0x15e25a430803,0x13925bc31805,0x13a25bc31805,0x13b25c431805,0x146260c32805,0x15966c436805,0x142a71438807,0x14c68543f809,0x14ca8543f809]
def lit10 : Array Nat := #[0x14ce8543f809,0x14d28543f809,0x14fa86c3f809,0x156e8bc41809,0x157e8c441809,0x15828c441809,0x15868c441809,0x158a8cc41809,0x15968e442809,0x15d692443809,0x15da92443809,0x15de92c43809,0x15e293c44809,0x1596ab44880b,0x15d6afc4980b,0x15deb044980b,0x15e2b144a80b,0x15e2bac4b80d,0x142a49c4e80f,0x14624ac4e80f,0x14924c44e80f,0x14964c44e80f,0x14a24cc4e80f,0x156e5445180f,0x157e54c5180f,0x158254c5180f,0x158654c5180f,0x158a5545180f,0x158e5545180f,0x15d658c5480f,0x15da58c5480f,0x15de5945480f,0x15e25a45580f,0x149662458811,0x149a62458811,0x149a73c61813,0x14c685469815,0x14ca85469815,0x15de92c6e815,0x15e293c6f815,0x15d6afc7b817,0x15deb047b817,0x15e2b147c817,0x15e2bac7f819,0x13b25c48281b,0x13ce5cc8281b,0x142a5fc8381b,0x14aa63c8481b,0x14c66448481b,0x14ca6448481b,0x14ce6448481b,0x14d26448481b,0x14ea6548481b,0x156e6a48681b,0x157e6ac8681b,0x15826ac8681b,0x15866ac8681b,0x158e6b48681b,0x15e27048a81b,0x14c67648d81d,0x14c68549381f,0x14ca8549381f,0x14ce8549381f,0x14d28549381f,0x14ea8649381f,0x15068749381f,0x156e8bc9581f,0x157e8c49581f,0x15828c49581f,0x15868c49581f,0x158a8cc9581f,0x158e8cc9581f,0x15e293c9981f,0x15de9fca0821,0x1596ab4a7823,0x15d6afca9823,0x15daafca9823,0x15deb04a9823,0x15e2b14aa823,0x142a714b7825,0x15969acc9829,0x1596ab4d382b,0x15d6afcd582b,0x159299cec82f,0x1596ab516835,0x15d6afd18835,0x15daafd18835,0x15deb0518835,0x15e2b1519835,0x15e2bad24837,0x15e2b6558839,0x15e2bad5f83b,0x13924644d83d,0x139e4644d83d,0x13a24644d83d,0x13a64644d83d,0x13aa4644d83d,0x13b246c4d83d,0x13ce4744d83d,0x13ee47c4d83d,0x13f247c4d83d,0x13f647c4d83d,0x140a48c4d83d,0x141e4944d83d,0x142a49c4e83d,0x14624ac4e83d,0x14664ac4e83d,0x146a4ac4e83d,0x146e4ac4e83d,0x14764b44e83d,0x14824bc4e83d,0x14924c44e83d,0x14964c44e83d,0x149a4c44e83d,0x149e4cc4e83d,0x14a24cc4e83d,0x14a64d44e83d,0x14c64ec4f83d,0x14ca4ec4f83d,0x14ce4ec4f83d,0x14d24ec4f83d,0x155a53c5183d,0x156e5445183d,0x157e54c5183d,0x158254c5183d,0x158654c5183d,0x158a5545183d,0x158e5545183d]
def lit11 : Array Nat := #[0x159255c5183d,0x159656c5283d,0x15d658c5483d,0x15da58c5483d,0x15de5945483d,0x15e25a45583d,0x13925bc5783f,0x139e5bc5783f,0x13a25bc5783f,0x13a65bc5783f,0x13aa5bc5783f,0x13b25c45783f,0x13ce5cc5783f,0x13ee5d45783f,0x13f25d45783f,0x13f65d45783f,0x140a5e45783f,0x142a5fc5883f,0x146260c5883f,0x146660c5883f,0x146a60c5883f,0x146e60c5883f,0x148261c5883f,0x14926245883f,0x14966245883f,0x149a6245883f,0x14a262c5883f,0x14aa63c5983f,0x14c66445983f,0x14ca6445983f,0x14ce6445983f,0x14d26445983f,0x14ea6545983f,0x14fe65c5983f,0x15066645983f,0x152e67c5a83f,0x153267c5a83f,0x15566945a83f,0x156e6a45b83f,0x157e6ac5b83f,0x15826ac5b83f,0x15866ac5b83f,0x158a6b45b83f,0x158e6b45b83f,0x15da6ec5e83f,0x15de6f45e83f,0x15e27045f83f,0x142a71461841,0x146272461841,0x146a72461841,0x146e72461841,0x149673c61841,0x14c676462841,0x14ca76462841,0x14ce76462841,0x14d276462841,0x14ea77462841,0x14fa77c62841,0x150678462841,0x153e7ac63841,0x15967f465841,0x14c685469843,0x14ca85469843,0x14d285469843,0x14ea86469843,0x150687469843,0x152e8946a843,0x15328946a843,0x156e8bc6b843,0x157e8c46b843,0x15868c46b843,0x15968e46c843,0x15de92c6e843,0x15e293c6f843,0x158698c72845,0x15969ac73845,0x1596ab479849,0x15caae47a849,0x15d6afc7b849,0x15deb047b849,0x15e2b147c849,0x15e2bac7f84d,0x13925bc82851,0x13b25c482851,0x142a5fc83851,0x14aa63c84851,0x14c664484851,0x14ce64484851,0x14d264484851,0x156e6a486851,0x157e6ac86851,0x15826ac86851,0x15866ac86851,0x15d66ec89851,0x14ca7648d853,0x14fe77c8d853,0x14c685493855,0x14ca85493855,0x14ce85493855,0x14d285493855,0x14ea86493855,0x14fa86c93855,0x14fe86c93855,0x150687493855,0x157e8c495855,0x15828c495855,0x15868c495855,0x158e8cc95855,0x153e9649c857,0x15969ac9e857,0x1596ab4a785b,0x15d6afca985b,0x15daafca985b,0x15deb04a985b,0x15e2b14aa85b,0x15e2bacb185f,0x142a714b7863,0x1462724b7863,0x14c6764b8863,0x15969acc9867,0x1596ab4d386b,0x15d6afcd586b,0x15deb04d586b,0x15e2b14d686b,0x158a9950a87f,0x15969ad0b87f,0x1596ab516883,0x15d6afd18883]
def lit12 : Array Nat := #[0x15daafd18883,0x15deb0518883,0x15e2b1519883,0x15e2bad24887,0x1596a552b88d,0x15e2bad5f893,0x146a7248c89b,0x14c67648d89b,0x14ca7648d89b,0x14ce7648d89b,0x14d27648d89b,0x15967f49089b,0x14c68549389d,0x14ca8549389d,0x14ce8549389d,0x14d28549389d,0x14ea8649389d,0x14fa86c9389d,0x14fe86c9389d,0x157e8c49589d,0x15828c49589d,0x158e8cc9589d,0x15928d49589d,0x15968e49689d,0x15d69249889d,0x15de92c9889d,0x15e293c9989d,0x159299c9d89f,0x15969ac9e89f,0x1596ab4a78a3,0x15d6afca98a3,0x15daafca98a3,0x15deb04a98a3,0x15e2b14aa8a3,0x15e2bacb18a9,0x142a714b78af,0x144671cb78af,0x1466724b78af,0x146e724b78af,0x14c6764b88af,0x14ca764b88af,0x14ce764b88af,0x14d2764b88af,0x153e7acb98af,0x14c6854bf8b1,0x14ce854bf8b1,0x14ea864bf8b1,0x14fa86cbf8b1,0x15de92cc48b1,0x15e293cc58b1,0x15969acc98b3,0x1596a54cf8b5,0x156e984ec8c5,0x157e98cec8c5,0x158298cec8c5,0x158698cec8c5,0x158a994ec8c5,0x158e994ec8c5,0x159299cec8c5,0x15969aced8c5,0x15ca9dcee8c5,0x15d69f4ef8c5,0x15da9f4ef8c5,0x15de9fcef8c5,0x1596a54f48c7,0x15bea7cf58c7,0x15d6b4cff8cb,0x159299d0a8d3,0x15969ad0b8d3,0x15ca9dd0c8d3,0x1596ab5168d7,0x15d6afd188d7,0x15deb05188d7,0x15e2b15198d7,0x15e2bad248dd,0x1596a552b8e3,0x15beb2d358e7,0x15e2b953b8e9,0x15e2b955c8f5,0x15e2bad5f8f7,0x142a714b7905,0x144671cb7905,0x1462724b7905,0x1466724b7905,0x146a724b7905,0x146e724b7905,0x147672cb7905,0x149273cb7905,0x149673cb7905,0x149a73cb7905,0x14a674cb7905,0x14aa75cb8905,0x14c6764b8905,0x14ca764b8905,0x14ce764b8905,0x14d2764b8905,0x14ea774b8905,0x14fa77cb8905,0x14fe77cb8905,0x153e7acb9905,0x15427acb9905,0x15967f4bb905,0x14c6854bf907,0x14ca854bf907,0x14ce854bf907,0x14d2854bf907,0x14ea864bf907,0x14fa86cbf907,0x14fe86cbf907,0x1506874bf907,0x153e89cc0907,0x157e8c4c1907,0x15828c4c1907,0x15968e4c2907,0x15de92cc4907,0x153e964c7909,0x1542964c7909,0x154e96cc7909,0x155296cc7909,0x15969acc9909,0x15ca9dcca909,0x15d69f4cb909,0x15de9fccb909,0x15e2a0ccc909,0x1596a54cf90b,0x15bea7cd090b,0x15d6a9cd190b,0x1596ab4d390d]
def lit13 : Array Nat := #[0x15d2aecd490d,0x15d6afcd590d,0x15daafcd590d,0x15deb04d590d,0x15e2b14d690d,0x15e2bacdd913,0x153e964eb91b,0x1542964eb91b,0x156e984ec91b,0x157e98cec91b,0x158298cec91b,0x158698cec91b,0x158a994ec91b,0x158e994ec91b,0x159299cec91b,0x15969aced91b,0x15ca9dcee91b,0x15d69f4ef91b,0x15de9fcef91b,0x1596a54f491d,0x1596ab4f991f,0x15d6afcfb91f,0x15e2b14fc91f,0x15d6b4cff921,0x156e9850a927,0x157e98d0a927,0x158298d0a927,0x158698d0a927,0x158a9950a927,0x158e9950a927,0x159299d0a927,0x15969ad0b927,0x15d69f50d927,0x15da9f50d927,0x15de9fd0d927,0x15e2a0d0e927,0x1596ab51692b,0x15caae51792b,0x15d6afd1892b,0x15daafd1892b,0x15deb051892b,0x15e2b151992b,0x15e2bad24931,0x1596a552b939,0x15d6b4d3693d,0x15e2b953b93f,0x15e2b655894f,0x15e2bad5f953,0x14c6854e296f,0x14ca854e296f,0x14ce854e296f,0x14d2854e296f,0x14ea864e296f,0x14fa86ce296f,0x14fe86ce296f,0x152e894e396f,0x1532894e396f,0x153e89ce396f,0x15828c4e496f,0x15968e4e596f,0x15aa8ece596f,0x153e964eb971,0x1542964eb971,0x154e96ceb971,0x155296ceb971,0x15969aced971,0x1596a54f4973,0x1596ab4f9975,0x15d6afcfb975,0x15e2bad0697b,0x1596a5512981,0x15deb0518983,0x15beb2d1c985,0x15c2b2d1c985,0x1596a552b98f,0x15beb2d35993,0x15c2b2d35993,0x15d6b4d36993,0x15e2b6537993,0x15e2b953b995,0x15e2bad5f9ab,0x15d6afd319d9,0x15e2b15329d9,0x15beb2d359db,0x15caae530a15,0x15d6afd31a15,0x15e2b1532a15,0x15beb2d35a17,0x15cab3535a17,0x15d6b4d36a17,0x15e2b6537a17,0x15e2bad3ea1b,0x15beb2d56a2d,0x15c2b2d56a2d,0x15cab3556a2d,0x15e2b6558a2d,0x15e2b955ca2f,0x15e2bad5fa31,0x15beb2d4aa57,0x15c2b2d4aa57,0x15e2b654ca57,0x15e2bad53a5b,0x15d6b7d65a6b,0x15e2b9566a6b,0x15e2bad69a6d,5919656,0x2d2c20801,0x2ea429002,0x2d2c31805,0x2ea44d00e,0x2ea457010,0x2d2c57811,0x2ea48201a,5923754,6304498,5740552,5740564,5740574,5740582,0x2eac21000,0x2d3421801,0x2eac2a002,0x2eac32004,0x2d3432805,0x2d3438807,0x2eac4e00e,0x2eac58010,0x2d3458811]
def lit14 : Array Nat := #[0x2d3461813,0x2eac8301a,0x2eac8c01c,0x2d348c81d,0x2d34b7825,0x180e2c41f801,0x180e30c20801,0x180e46429803,0x180e5bc31805,0x180e4644d80f,0x180e5bc57811,5927852,0x2d3c22801,0x2eb42b002,0x2eb433004,0x2d3c62813,0x2eb48401a,5931950,0x2d4423801,0x2ebc2c002,0x2d4434805,0x2ebc40008,0x2ebc5000e,0x2d445080f,0x2d445a811,0x2d4463813,0x2ebc8501a,0x2ebc9401e,0x2ebc9c020,0x2ebd09032,5936048,6308596,5744650,5744662,5744674,5744682,5744692,0x2ec424000,0x2d4cf3831,0x181228c1e801,0x18122dc1f801,0x181232420801,0x181235c21801,0x181239422801,0x18123b423801,0x18124ec2b803,0x181260c32805,0x181264433805,0x181267434805,0x181276439807,0x18124ac4e80f,0x18124ec4f80f,0x18125145080f,0x181264459811,0x18126745a811,0x181276462813,0x181279c63813,0x18126448481b,0x18127648d81d,0x1812724b7825,0x1812764b8825,0x1812854bf827,0x1812854e282d,0x181288ce382d,5940146,6312694,5748792,0x2d5425801,0x2ecc2e002,0x2d5436805,0x2ecc3c006,0x2ecc5200e,0x2d545280f,0x2d545c811,0x2d5465813,0x2ecc8701a,0x2ecc9001c,0x2eccc2026,0x2ecced02e,0x181632c20801,0x181636421801,6316792,5752844,5752856,5752886,5752890,0x181a2a41e801,0x181a33c20801,0x181a5042b803,0x181a65c33805,0x181a86c3f809,0x181a4944d80f,0x181a4c44e80f,0x181a5044f80f,0x181a54c5180f,0x181a65c59811,0x181a65c8481b,0x181a86c9381f,0x181a8c49581f,0x181a73cb7825,0x181a98cec82f,5944244,6320890,5757012,0x2ed44e03c,0x2d5c61841,0x2ed483050,0x2d5cb7863,0x181e5bc5783f,5948342,0x2d6462841,0x2d6469843,0x2edc84050,5952440,0x2d6c5083d,0x2d6c5a83f,0x2d6c63841,0x2ee46a042,0x2ee485050,0x2ee48e052,0x2ee494054,0x2ee49c056,0x2d6cb9863,0x2ee50907e,5956538,6324988,5761096,5761114]
def lit15 : Array Nat := #[5761130,5761154,0x2eec5103c,0x2eec5b03e,0x2d7476847,0x2eec86050,0x2d74ec873,0x2d74f3875,0x2d750a87f,0x182247c4d83d,0x18224ec4f83d,0x18225d45783f,0x182260c5883f,0x18226445983f,0x18226745a83f,0x182272461841,0x182276462841,0x182279c63841,0x182285469843,0x182295471845,0x182264484851,0x18227648d853,0x182285493855,0x1822724b7863,0x1822764b8863,0x182279cb9863,0x1822854bf865,0x1822854e2871,5960636,6329086,5765252,5765264,0x2d7c5283d,0x2ef45c03e,0x2d7c5c83f,0x2d7c65841,0x2ef46c042,0x2d7c6c843,0x2ef473044,0x2d7c77847,0x2ef479048,0x2ef487050,0x2ef490052,0x2ef496054,0x2ef49e056,0x2ef4a705a,0x2d7cbb863,0x2d7cc2865,0x2ef4c9066,0x2d7ccf869,0x2ef4e5070,0x2ef4ed072,0x2d7cf4875,0x2ef50b07e,0x2ef516082,0x18267a463841,0x18267a48e853,0x182689494855,5964734,0x2d846d843,0x2efc88050,5968832,6333184,5769292,5769310,5769350,5769362,0x2f04a0056,0x2f04a905a,0x2d8d0287b,0x182a4944d83d,0x182a4c44e83d,0x182a5044f83d,0x182a52c5083d,0x182a5745283d,0x182a5ec5783f,0x182a6245883f,0x182a65c5983f,0x182a68c5a83f,0x182a6cc5c83f,0x182a73c61841,0x182a77c62841,0x182a86c69843,0x182a8ec6c843,0x182a98c72845,0x182a65c84851,0x182a6cc87851,0x182a86c93855,0x182a8c495855,0x182a8ec96855,0x182a98c9d857,0x182aa5ca3859,0x182ab2cad85d,0x182a73cb7863,0x182a98cc8867,0x182a98cec873,0x182ab2cfe879,0x182aa5d12881,0x182ab2d1c885,6337282,5773390,5773408,5773448,5773460,5773462,0x182e6645983f,0x182e6945a83f,0x182e6d45c83f,0x182e78462841,0x182e80465841,0x182e87469843,0x182e8f46c843,0x182e99472845,0x182e8cc95855,0x182e8f496855,0x182e92498855,0x182e9749c857,0x182e9949d857,0x182ea64a3859,0x182e9f50d87f,6341380,5777532,0x18326bc86851,5972930,0x2f0c84098,0x2d94e28c3,5977028,0x2f1485098]
def lit16 : Array Nat := #[0x2f149409c,0x2f149c09e,0x2d9cb98af,0x2f14c70b2,0x2d9ce38c3,0x2f15090d2,5981126,6345478,5781666,5781686,5781718,0x2f1c86098,0x2f1c9509c,0x2da4e48c3,0x2da4ec8c5,0x2da4f38c7,0x2da50a8d3,0x2da5118d5,0x18367648d89b,0x1836724b78af,0x1836764b88af,0x183679cb98af,0x1836854bf8b1,0x1836954c78b3,0x1836854e28c3,0x183688ce38c3,0x1836954eb8c5,5985224,6349576,5785764,5785842,0x2f2487098,0x2f249009a,0x2f249609c,0x2f249e09e,0x2f24a70a2,0x2dacbb8af,0x2f24c20b0,0x2dacc28b1,0x2f24c90b2,0x2daccf8b5,0x2f24d30b6,0x2dace58c3,0x2f24ed0c4,0x2dacf48c7,0x2f250b0d2,0x2dad128d5,0x2f25160d6,0x2dad2b8e3,0x2f252f0e4,0x183a7a48e89b,0x183a7a4b98af,0x183a894e38c3,5989322,0x2f2c9f09e,0x2f2ca80a2,0x2f2cca0b2,0x2db4d08b5,0x2f2cd40b6,0x2db4d88b9,0x2f2cee0c4,0x2db4ee8c5,0x2db4f58c7,0x2f2cfe0ca,0x2db4fe8cb,0x2f2d0c0d2,0x2db5138d5,0x2f2d170d6,0x2db51c8d9,0x2f2d300e4,0x2db54a8ef,5993420,6353674,5789864,5789884,5789916,5789942,0x2f3489098,0x2f349809c,0x2f34a009e,0x2f34a50a0,0x2f34a90a2,0x2f34c40b0,0x2f34cb0b2,0x2f34d10b4,0x2dbcd18b5,0x2f34d50b6,0x2f34d90b8,0x2dbcd98b9,0x2dbcdb8bb,0x2f34ef0c4,0x2dbcef8c5,0x2f34fb0c8,0x2f34ff0ca,0x2dbcff8cb,0x2dbd028cd,0x2f350d0d2,0x2dbd0d8d3,0x2f35180d6,0x2f351d0d8,0x2dbd1d8d9,0x2dbd208db,0x2f352d0e2,0x2f35310e4,0x2dbd368e7,0x2dbd4b8ef,0x2dbd4f8f1,0x2dbd5b8f5,0x2dbd658fd,0x183e77c8d89b,0x183e7b48e89b,0x183e7fc9089b,0x183e86c9389d,0x183e8ec9689d,0x183e98c9d89f,0x183ea5ca38a1,0x183eb2cad8a5,0x183e73cb78af,0x183e9d4ca8b3,0x183ea34ce8b5,0x183ea5ccf8b5,0x183ea7cd08b5,0x183eb2cd88b9,0x183e98cec8c5,0x183e9d4ee8c5,0x183ea5cf48c7,0x183ea7cf58c7,0x183eb2cfe8cb]
def lit17 : Array Nat := #[0x183e9d50c8d3,0x183ea5d128d5,0x183eb2d1c8d9,0x183ea7d2c8e3,0x183eb2d358e7,5997518,6357772,5793962,5793982,5794014,5794040,5794046,0x2f3ca109e,0x2f3ca60a0,0x2f3caa0a2,0x2f3cb00a6,0x2f3cb10a8,0x2f3cc50b0,0x2f3ccc0b2,0x2f3cd20b4,0x2dc4d28b5,0x2f3cd60b6,0x2f3cda0b8,0x2dc4da8b9,0x2dc4dc8bb,0x2f3cf00c4,0x2dc4f08c5,0x2dc4f78c7,0x2f3cfc0c8,0x2dc5008cb,0x2dc5038cd,0x2f3d060ce,0x2f3d0e0d2,0x2dc50e8d3,0x2dc5158d5,0x2f3d1e0d8,0x2dc51e8d9,0x2f3d210da,0x2dc52e8e3,0x2f3d320e4,0x2dc54c8ef,0x2f3d5c0f4,0x2f3d5f0f6,0x18427848d89b,0x18428749389d,0x18428f49689d,0x18429949d89f,0x1842a64a38a1,0x1842874bf8b1,0x1842afcd58b7,0x1842994ec8c5,0x18429dcee8c5,0x18429f4ef8c5,0x1842a64f48c7,0x18429dd0c8d3,0x18429f50d8d3,0x1842a65128d5,0x1842b4d1d8d9,0x1842a9d2d8e3,0x1842b35358e7,6361870,5798060,5798080,5798112,5798138,5798144,5798146,0x184687c9389d,0x1846b3cad8a5,0x1846b04d58b7,0x184699cec8c5,0x18469e4ee8c5,0x18469fcef8c5,0x1846a0cf08c5,0x1846b65008cb,0x184699d0a8d3,0x18469e50c8d3,0x18469fd0d8d3,0x1846a0d0e8d3,0x1846b05188d7,0x1846b651e8d9,0x1846aa52d8e3,0x1846bad5f8f7,6001616,0x2dccb9905,0x2dcce3919,0x2f4509126,6365968,5802252,5802282,0x184a764b8905,0x184a854e2919,6005714,6370066,5806380,5806396,5806414,0x2dd4bb905,0x2dd4c2907,0x2dd4cf90b,0x2dd4e5919,0x2f4ced11a,0x2dd4f491d,0x2f4d0b126,0x2f4d1612a,0x2f4d2b138,0x2f4d2f13a,0x184e7a4b9905,0x184e894c0907,0x184e97cec91b,6009812,6374164,5810478,0x2ddcd090b,0x2ddcd890f,0x2f54ee11a,0x2ddcf591d,0x2f54fa11e,0x2ddcfe921,0x2f550c126,0x2f551712a,0x2f551c12c,0x2ddd4a947,0x1852984ec91b,6013910,6378262,5814546,5814564]
def lit18 : Array Nat := #[5814576,5814592,5814610,0x2de4d190b,0x2de4d990f,0x2de4db911,0x2f5cef11a,0x2de4ef91b,0x2de4f691d,0x2f5cfb11e,0x2f5cff120,0x2de4ff921,0x2f5d0d126,0x2f5d1812a,0x2f5d1d12c,0x2f5d3113a,0x2de54b947,0x2de54f949,0x2de56595b,0x185673cb7905,0x185677cb8905,0x18567b4b9905,0x18567fcbb905,0x1856814bc905,0x185686cbf907,0x18568a4c0907,0x18568ecc2907,0x1856904c3907,0x185696cc7909,0x185698cc8909,0x18569d4ca909,0x1856a34ce90b,0x1856a5ccf90b,0x1856a7cd090b,0x1856b2cd890f,0x185686ce2919,0x1856904e6919,0x185698cec91b,0x18569d4ee91b,0x1856a5cf491d,0x1856a7cf591d,0x1856b2cfe921,0x185698d0a927,0x18569d50c927,0x1856a5d12929,0x1856b2d1c92d,0x1856a5d2b939,0x1856a7d2c939,0x1856b2d3593d,0x1856b2d5694f,6018008,6382360,5818644,5818674,5818708,5818722,0x2decbe905,0x2decc5907,0x2deccc909,0x2decd290b,0x2decda90f,0x2decdc911,0x2dece8919,0x2f64f011a,0x2decf091b,0x2decf791d,0x2f64fc11e,0x2f6500120,0x2ded00921,0x2f6503122,0x2ded03923,0x2f6506124,0x2f650e126,0x2ded0e927,0x2ded15929,0x2f651912a,0x2f651e12c,0x2ded1e92d,0x2f652112e,0x2f6524130,0x2f653213a,0x2ded3793d,0x2ded3b93f,0x2f653e140,0x2ded4c947,0x2f655314a,0x2f655c150,0x2f655f152,0x2f656615a,0x2ded6695b,0x185a784b8905,0x185a804bb905,0x185a834bd905,0x185a874bf907,0x185a8acc0907,0x185a8f4c2907,0x185a924c4907,0x185a974c7909,0x185a994c8909,0x185a9dcca909,0x185a9f4cb909,0x185aa64cf90b,0x185aa84d090b,0x185aa9cd190b,0x185ab4cd990f,0x185a874e2919,0x185a994ec91b,0x185a9dcee91b,0x185a9f4ef91b,0x185aa64f491d,0x185aafcfb91f,0x185ab4cff921,0x185a9950a927,0x185a9dd0c927,0x185a9f50d927,0x185aa6512929,0x185aae51792b,0x185ab4d1d92d,0x185aa9d2d939,0x185ab353593d,0x185ab355694f,6386458,5822742,5822772,5822806,5822820,5822824,0x185e83cbd905]
def lit19 : Array Nat := #[0x185e92cc4907,0x185e93cc5907,0x185e9e4ca909,0x185e9fccb909,0x185ea0ccc909,0x185eaacd290b,0x185eaecd490d,0x185eb04d590d,0x185eb54d990f,0x185eb64da90f,0x185ebacdd913,0x185e99cec91b,0x185e9e4ee91b,0x185e9fcef91b,0x185ea0cf091b,0x185eaecfa91f,0x185eb04fb91f,0x185eb14fc91f,0x185eb54ff921,0x185e99d0a927,0x185e9e50c927,0x185e9fd0d927,0x185ea0d0e927,0x185eaed1792b,0x185eb051892b,0x185eb151992b,0x185eb651e92d,0x185ebad24931,0x185eaa52d939,0x185eaad2e939,0x185eb3d3593d,0x185eb653793d,0x185ebad3e941,0x185ebad5394b,0x185eb3d5694f,0x185eb955c951,0x185ebad5f953,6390556,5826870,5826904,5826918,5826922,5826924,0x1862884bf907,0x1862934c4907,0x1862ad4d390d,0x1862af4d490d,0x1862b0cd590d,0x18629a4ec91b,0x1862a1cf191b,0x1862af51792b,0x1862b0d1892b,0x1862b1d1992b,0x1862b251a92b,0x1862bb524931,0x1862bbd25931,0x1862ba53c93f,0x1862bb53e941,0x1862bbd3f941,0x1862bc541943,0x1862ba551949,0x1862bc55594d,0x1862b9d5c951,0x1862ba55d951,0x1862bb55f953,0x1862bbd60953,0x1862bc562955,0x1862bc572961,0x1862bc575963,6022106,6394654,5831058,5831078,0x2df4e596f,0x2df4f4973,0x2f6d0b17e,0x2f6d16182,0x2f6d2b18e,0x1866894e396f,0x186697cec971,6026204,6398752,5835176,0x2dfce696f,0x2dfcf5973,0x2dfcfe977,0x2f750c17e,0x2f7517182,0x2dfd1c985,0x2f752c18e,0x2f754a19e,0x2dfd4a99f,0x186a89ce396f,6030302,6402850,5839240,5839254,5839274,0x2f7cef170,0x2f7cfb174,0x2e0502979,0x2f7d0d17e,0x2f7d18182,0x2f7d1d184,0x2f7d2d18e,0x2f7d31190,0x2f7d4b19e,0x2e054b99f,0x2e054f9a1,0x2e05659b1,0x186e86ce296f,0x186e8a4e396f,0x186e8c4e496f,0x186e8ece596f,0x186e904e696f,0x186e96ceb971,0x186e98cec971,0x186ea34f3973,0x186ea5cf4973,0x186ea7cf5973,0x186eb2cfe977,0x186e9d50c97f,0x186ea5d12981,0x186ea7d13981,0x186eb2d1c985,0x186ea7d2c98f,0x186eb2d35993,0x186eb2d4a99f]
def lit20 : Array Nat := #[0x186eb2d569a7,6034400,6406948,5843338,5843352,5843364,5843372,5843386,0x2e0ce896f,0x2f84f0170,0x2e0cf7973,0x2f84fc174,0x2e0d00977,0x2e0d03979,0x2f850617a,0x2f850e17e,0x2e0d15981,0x2f8519182,0x2e0d1e985,0x2f8521186,0x2e0d21987,0x2f8524188,0x2f852e18e,0x2f8537192,0x2e0d37993,0x2f853b194,0x2f853e196,0x2f854c19e,0x2e0d4c99f,0x2f85501a0,0x2e0d509a1,0x2f85531a2,0x2f855c1a8,0x2f855f1aa,0x2f85661b0,0x2e0d669b1,0x2f85691b2,0x2f856f1b6,0x1872874e296f,0x18728ace396f,0x18728f4e596f,0x1872974eb971,0x1872994ec971,0x18729f4ef971,0x1872a64f4973,0x1872a84f5973,0x1872b34fe977,0x18729dd0c97f,0x18729f50d97f,0x1872a6512981,0x1872a8513981,0x1872b351c985,0x1872b4d1d985,0x1872a852c98f,0x1872b3535993,6038498,6411046,5847436,5847470,5847484,5847488,0x2e14e996f,0x2f8cf1170,0x2e14f8973,0x2e1504979,0x2e151f985,0x2e1522987,0x2f8d25188,0x2e152798b,0x2e1538993,0x2f8d3c194,0x2f8d3f196,0x2f8d41198,0x2e15519a1,0x2f8d551a4,0x2f8d5d1a8,0x2f8d601aa,0x2f8d6a1b2,0x2f8d6c1b4,0x2e156c9b5,0x2f8d751ba,0x187699cec971,0x18769fd0d97f,0x1876b651e985,0x1876b3d35993,0x1876b6537993,0x1876b654c99f,0x1876b3d569a7,6042596,6415144,5851582,5851586,0x2e1d05979,0x2f95761ba,0x187ab7501977,0x187ab9d3b995,0x187ab9d509a1,0x187ab45569a7,0x187abc5729b9,6046694,0x2f9d0c1c4,0x2f9d171c8,0x2e254a9e9,6050792,6419242,5855694,5855734,0x2fa50d1c4,0x2fa5181c8,0x2e2d209cd,0x2fa52d1d6,0x2e2d3a9dd,0x2e2d4b9e9,0x2e2d4f9eb,0x2e2d659fd,0x187ea7d139c7,0x187ea7d2c9d7,0x187eadd309d9,0x187eb2d359db,0x187eadd459e7,0x187eb2d4a9e9,6054890,6423340,5859792,0x2fad0e1c4,0x2fad191c8,0x2fad241ce,0x2e35329d9]
def lit21 : Array Nat := #[0x2e353b9dd,0x2fad3e1de,0x2e353e9df,0x2e354c9e9,0x2e35509eb,0x2e35669fd,0x1882afd319d9,0x1882b35359db,0x1882b4d4b9e9,0x1882b7d4f9eb,0x1882b7d659fd,6058988,6427438,5863890,0x2fb50f1c4,0x2fb51a1c8,0x2fb5251ce,0x2fb5271d0,0x2fb53f1de,0x2fb5411e0,0x2e3d419e1,0x2e3d519eb,0x2e3d559ef,0x2e3d5d9f5,0x2e3d609f7,0x2e3d679fd,0x2e3d6ca01,0x2e3d72a07,0x2e3d75a0d,0x1886b05319d9,0x1886b15329d9,0x1886bad3e9df,0x1886b955c9f5,0x1886bad5f9f7,0x1886b95669fd,6063086,6431536,5867988,0x2fbd101c4,0x2fbd261ce,0x2fbd281d0,0x2fbd291d2,0x2e455e9f5,0x2e45619f7,0x2e45689fd,0x2e4573a07,0x2e4574a09,0x2fbd7620c,0x2fbd7720e,0x188ab0d319d9,0x188ab1d329d9,0x188ab25339d9,0x188abb53e9df,0x188abbd3f9df,0x188aba55d9f5,0x188abb55f9f7,0x188abbd609f7,0x188abc5629f9,0x188abc572a07,0x188abc575a0d,6067184,6435634,5872176,0x2fc52d212,0x2e4d65a39,0x188eb2d35a17,6071282,6439732,5876274,5876296,0x2fcd2e212,0x2e5537a17,0x2fcd3e21a,0x2e5550a27,0x2fcd53228,0x2fcd5c22e,0x2e5566a39,0x2fcd6923a,0x1892b3535a17,0x1892b354aa25,0x1892b3556a2d,6075380,6443830,5880372,5880394,5880398,0x2e5d38a17,0x2fd53c218,0x2e5d3ca19,0x2fd53f21a,0x2fd54121c,0x2e5d4da25,0x2e5d51a27,0x2fd554228,0x2fd55522a,0x2e5d55a2b,0x2e5d5da2f,0x2fd560230,0x2fd562232,0x2e5d67a39,0x2fd56a23a,0x2fd56c23c,0x2e5d6ca3d,0x2fd575248,0x1896b3d35a17,0x1896b6537a17,0x1896b953ba19,0x1896bad3ea1b,0x1896b3d56a2d,0x1896b955ca2f,0x1896bad69a3b,6079478,6447928,5884470,5884492,5884496,5884498,0x2e6539a17,0x2fdd61230,0x2e6568a39,0x2fdd71240,0x2e6573a43,0x2e6574a45,0x2fdd76248,0x2fdd7724a,0x2fdd7824e,0x2e6578a4f,0x189ab0d31a15]
def lit22 : Array Nat := #[0x189ab4535a17,0x189ab9d3ba19,0x189aba53ca19,0x189abb53ea1b,0x189abbd3fa1b,0x189abc541a1d,0x189ab454aa25,0x189ab9d5ca2f,0x189aba55da2f,0x189abb55fa31,0x189abbd60a31,0x189abc562a33,0x189abc572a43,0x189abc575a49,6452026,5888610,0x189eb2d4aa57,6083576,6456124,5892708,5892732,0x2e6d4ca57,0x2e6d50a59,0x2fe55c260,0x2fe55f262,0x2e6d66a6b,0x18a2ae545a55,0x18a2b354aa57,0x18a2b4d4ba57,0x18a2b7d65a6b,6087674,6460222,5896806,5896830,5896834,0x2e754da57,0x2e7551a59,0x2e7555a5d,0x2fed5d260,0x2fed60262,0x2fed62264,0x2e7567a6b,0x2e756ca6f,0x2e7570a75,0x2fed72276,0x2e7572a77,0x2fed7527c,0x2e7575a7d,0x18a6b3d4aa57,0x18a6b654ca57,0x18a6b9550a59,0x18a6bad53a5b,0x18a6b8565a6b,0x18a6b9566a6b,0x18a6bad69a6d,6091772,6464320,5900904,5900928,5900932,0x2e7d4ea57,0x2e7d52a59,0x2ff55e260,0x2ff561262,0x2ff563264,0x2ff564266,0x2e7d68a6b,0x2e7d6da6f,0x2e7d6ea71,0x2ff573276,0x2e7d73a77,0x2ff574278,0x2e7d74a79,0x2ff57627c,0x2e7d76a7d,0x2ff57727e,0x2ff578282,0x2e7d78a83,0x18aab454aa57,0x18aab754da57,0x18aaba551a59,0x18aabb553a5b,0x18aabbd54a5b,0x18aabc555a5d,0x18aab8d65a6b,0x18aaba567a6b,0x18aabbd6aa6d,0x18aabc56ca6f,0x18aabc572a77,0x18aabc575a7d,6095870,6468418,5905040,0x2ffd6028c,0x2e8567a95,0x2e856ca99,0x2e8572aa1,0x2ffd752a6,0x18aeb9566a95,6099968,6472516,5909138,0x30056128c,0x30056328e,0x300564290,0x2e8d68a95,0x2e8d6ea9b,0x30057129e,0x2e8d73aa1,0x2e8d74aa3,0x3005762a6,0x3005772a8,0x3005782aa,0x2e8d78aab,0x18b2ba567a95,0x18b2bc56ca99,0x18b2bc572aa1,0x18b2bc575aa7,6104066,6476614,5913280,5913284,0x2e9567aad,0x300d752be,0x18b6b8565aad,0x18b6b9566aad,6108164,6480712]
def lit23 : Array Nat := #[5917378,5917382,5917384,0x2e9d68aad,0x2e9d6baaf,0x2e9d6dab1,0x2e9d6eab3,0x2e9d73ab9,0x2e9d74abb,0x3015762be,0x3015772c0,0x3015782c4,0x18bab9d66aad,0x18babb569aaf,0x18babbd6aaaf,0x18babc56cab1,0x18babc572ab9,0x18babc575abf,2579,2644,2580,2414,2666,2520,2201,2762,2594,2534,2668,2676,0x282967ae9,0x45786342c0046c177,0x1375054e54550869bc5d92d8a6b9217ad9,0xc1539410c5dacd5e0bad1e453,0x12562bc93be900298973841,0x18ab14dbaa965c89f4d92eb,0x2498bf4558a6b79baa9654c43d7221a,0x48cc4d8ab14d0b26f6ea5d81f97a260e3cfe29681a43d0daeb,0x2710934558a6b78f4b7521eb9088a1a,0x6119273b430c00a67,0xab721a4102d9a9,0x2b09600af24e00021a62,0x495ac25802bc93000,9491712535,0x158095ccf262,0xacc5b0ae62ea94,0x576af1434504b1c31,0x18ab0f4bb8403fb084511c64ae98e188d352aae5feadd,0x4579ca1387f215ace,4249614,4300851,4323388,4360254,4436085,4460671,4550811,4726939,4726959,4554909,4731037,4559007,4735135,4563105,4739233,4739253,4567203,4743331,4743351,4571301,4747449,4751547,4755645,4554927,4591791,4591793,4604101,4661445,4661449,4604103,4677831,4677833,4659410,4659412,4632787,4661459,4731141,4768005,4768007,4780315,4837659,4837663,4780317,4858141,4858143,4802854,4835622,4835624,4804903,4837671,4837675,4858155,4907325,4911423,4911425,4979056,5122416,5122430,4983154,5126514,5126528,5130626,5134710,5134724,5142920,4956529,5013873,5013877,4956531,5038451,5038453,5011838,5011840,4985215,5013887,5038467,5026195,5083543,5091735]
def lit24 : Array Nat := #[5091763,5126596,5159364,5159366,5128645,5216730,5437914,5437938,5446110,5446134,5450232,5454306,5454330,5251551,5216744,5523954,5251581,5251583,5419543,5419557,5431851,5335574,5437974,5339672,5343770,5446170,5446192,5347868,5450268,5450290,5454388,5458486,5362203,5524012,5374521,5374523,5528160,5532258,5536356,5540454,5544552,5546584,5427799,5440095,5595742,5595744,5444191,5599838,5599842,5616226,5487214,5663342,5663350,5675644,5679742,5704318,5567125,5616301,5616303,5700300,4317184,4452360,4726798,4739086,4747278,4751374,4624404,4796446,4726844,4730940,4735036,4739132,4743228,4747324,4751420,4624450,4796500,4976740,5120112,5419134,4948228,4952324,4960516,4964612,4968708,4980998,4989190,4993286,5001478,5009672,5017864,5021960,5042442,5046538,5058828,5062924,5067020,5079310,5087502,5095696,5099794,4796572,4976816,5120194,5419218,5120280,5419302,5423398,5427494,5431590,5419390,5431678,5419460,5423556,5431748,5546582,5554774,5558870,5571160,5575256,5583450,5587546,5591644,9324066817,8594532417,8594262215,8594561091,8594270435]
def lit25 : Array Nat := #[8594270441,9777092611,9827260501,8603158615,8611109321,8611858531,8611661923,8611793005,0x271403871,0x298c0487f,8627944037,8628942975,8628947071,0x28e404885,0x2ab405891,9827285149,0x298c0a8d3,8678447717,9685403675,9685407771,9693820955,9702242331,9702254619,9778173981,9828505631,9828509727,9828513823,9828517919,9828354079,0x2ab4a7823,5122085,5019689,0x2ab4d382b,8788527719,0x2ab41aa2d,8846366875,8846370971,8846391453,8846497957,9324067273,9324067279,9324067281,9324067283,9324067285,9324067185,9324067187,9332455807,8854993075,8854542741,8862964165,8863815877,8862968421,8862968423,8863828165,8862968285,8863606987,8872204499,8871385701,8872216787,8871385625,8872118489,4667461,0x2ab4248f3,9685583953,9685403729,9693821009,9702242385,9778178131,9828505685,9828509781,9828513877,9828517973,9828354133,4843607,0x2ab4a785b,5122147,9006320073,9006422385,5019751,0x2ab4d386b,9124063845,5290111,0x2ab516883,0x295d4a88d,0x298c8d89b,9778178203,9778182299,9778186395,0x27f49089b,9828505757,9828509853,9828513949,9828518045,9828354205,9249605933,4843679,0x2ab4a78a3,5122223,5126319,9324874291,9325099465,9324694115,9324694117,9325197681,9325201777,9333578111,9333586303,9333426559,5019827,9350457759,0x2adc62a61,9417652835,9417656931,9417661027,9417665125,9417669221,9417673319,5167301,0x2a54f48c7,9476393575,5290195,0x2ab5168d7,0x295d4a8e3,5699815,5122309,5126405,9685797321,9685584435]
def lit26 : Array Nat := #[9685584437,9685809609,0x28ec829cb,9685846479,9685596747,9685854671,9685866963,9685404119,9685404259,9685404261,9685404263,9685404265,9685404125,9685416445,9694288255,9693821541,9693821543,9693821545,9694136703,9694202245,5019913,9711167903,0x2ab4869a7,0x2adc8da61,9778362979,9778367075,9778371171,9778375269,9778379365,9778383463,5167387,0x2a54f491d,0x2ab4f991f,0x2add30927,9828694627,9828698723,9828702819,9828706917,9828711013,9828715111,5290279,0x2ab51692b,0x295d4a939,0x2bac9ead3,5446085,5450181,5454277,5458373,5294533,0x27153ea1b,0x27153fa1b,0x2a5d129c7,0x2894e3a99,0x271d4fa27,0x2b04e4a31,5360075,0x2b551d9cb,5167473,0x25cd4a9e9,0x25d5569f3,0x2a5512981,0x28e56f985,0x28e570985,0x295cc7a95,5699987,5704083,0x2bacc9ad3,0x2bad31abf,0x2bc562a65,5700059,0x2ae572a61,0x2bad31abf,0x2bc562a65,5700119,0x285d72acd,0x285d75ad3,0x2ab56fa2d,0x2ab570a2d,0x295d6fa95,0x295d70a95,5724895,0x2bc566ae5,0x2bc575ad3,5924901,8613017699,9326049297,6125618,5937201,8619531273,8670030857,8670034953,9776983049,8746060809,0x25c412c09,0x25fc13c09,0x27160482d,0x271e0482d,8747248079,0x298e0682f,5945443,9324067855,6146174,5957747,5957749,5957759,8864696517,8864696519,8871386129,0x3044228e3,9777093649,9829386325,9007303113,9005927441,9007303027,9014344721,0x271438c11,0x3054ad85d,9007311311,9074420323,0x27f60a879,0x30551c885,6166792,6170890,6170834,6174988,5982405,5982407,5982419]
def lit27 : Array Nat := #[5982421,9777241115,9326090697,9326090609,9326090611,9334479231,0x306c5998f,0x306ce28c3,0x306ce38c3,9417178139,6179086,6187282,5994727,5994749,0x307c5295b,9326098895,9342876053,9366768671,9417464863,9418373597,0x27f60f8cb,0x307c69a19,0x307d1c8d9,6355175,0x308462a65,0x3085668e7,0x308c62a67,0x308c69a67,6195494,9686821233,0x3094e2919,0x309d2f91b,9779104353,6015323,9686833615,9702255659,9727478827,9778175019,9779108317,0x27f615921,9829440099,9829440025,0x30ad1c92d,6379837,0x2ab61594f,9779112549,9829444197,0x2b361693d,9779116647,9829448295,0x2b3e1793d,9779120745,6023627,0x30cd129c7,0x25c619a5f,6027725,0x30d4e3a27,6031793,0x27161ba1b,0x30dd149c7,0x30dce4a31,0x30dce5a3b,0x30dd209cd,0x25c531c37,0x25ce1ba8d,0x25dcfec37,0x30dd0c97f,0x30dd1c985,6404499,0x2a561b99f,0x2ab61b9a7,6035921,0x30e4e2a1d,0x30e4e3a2b,0x30e51e9cb,0x30e4b8a65,0x30e4c9acd,6040019,0x30ecb8a67,0x30ecc9acf,6052317,6052349,0x2ade1fa61,6420955,0x2ade1fa8b,0x30fd4a9e9,6056549,0x31055fa63,0x3104edacd,0x3104feadf,0x310d60a63,0x310d62a65,0x311561a63,0x311563a65,0x311564a67,6261338,6068793,6437399,6265436,0x31250bacd,0x312d67a17,0x313561a63,0x31350bad1,0x295e27a95,6085325,0x31455ca8b,6458079,6089423,6089441,6462177,0x2b3629ae5,0x314d75ad3,6093521,6466275,0x315567ae9,0x31556aaef,0x2ab62dae1,0x24ac579ca4e286ce400f33cae54a9e9,0xa5724e86d5f295576b91671b0,0x20057883d57ef34b1aeb,0x1002b617883d2ec32d5faeb,0x1002b617883d1ec5d9758cb,0x12161097542b0d30851d99f,0x2710319275b08f54a225216274212ea856f5c34c21,0x495a605b07222e8a240210218c2f4c8a5178bfb,0x4879fd234b913bb8d,0x4208ae8a6b654a9c4,0x92b24e0f8e22623907a4bb36b03e5e16c1fc]
def lit28 : Array Nat := #[0x142c004318af8a707cfe2f025842e169a1,0x124e00578bfb4609f4693cd,0x3064869912e2229daa67,0x489a9407a104c8c5538abc1691fc82a31a15c370268ac21acc,0x121b0cd4a0415b2988611da2e6bc162ac0,0x187201420c555b0308b9ade5e26495fc3744e319f08cb,0x61cc3300a00020c555b0308b9a0c5bcbc5552cd57f0dd0d1e9,0x24acf49c84c807d6c2f0,0x30e53101b5e2baccbacd,0x4008ae0c471141aa153e8c083972,0x27122a9075e2afcbfaeb,0x92700241c1fa19,0x121a0041e90635654d0cac3,0x23d15b90d4c0004e22f1862419f0ab8,0x12270cd4a001080715f1ac0,0x12270cd4a0010807144f2c0,0x80107ab49788d95b0afd759ca,0x125649d4a1c407c720f49766d607cbc2f1,0x100a49c57a63,0x100a49c57c555e307d66aeb,0xc3900a49ced265,0x47a00524ea50008af8aabc4b92cc,0x4589c4436ba57617f,0x87c21a4ac02a6052a2b8c88415e076a289c4,0x10f843402a9515c644088415e2769321c4,0xab721aa7c20af1470988b8a568b263df0abe,0x48692752a2c9d4ac1,0x87c8724349580524e9814a8ae322105781c4,0x43e1ba21a4ac029274c0a5457191082311602f0,0x10f90e48680524ea5457191082045789c4,0x10f86e88692b00a49d3029515c64400841,0x10021081ec555a486978ad8394b355faeb,0x121aa7d789778b24e566152,0x486a9f0020f52b153356964842c3,0x11e8adc86a9f002101602f138a9589cacc,0x3134e242f5282b96f3756fb0ad782cc,0x24ac4ea943905d9baacc,0x120f0c54a177194bc521acc,0x155a2c483c31394a50ed1732ee1041f982012bc5552cc,0x15285ce2a840328dad78acc,0x556a942e60f4008e5304238a92cc,0x155e5ccc14375a4bc55f9e9,0x4eb42f5980f560c112400fcba11f,0xc2f2e0bad18a6258246dfe835,0x27c8eb42f2e010575acc5ce8c5310015830ac9009a,0x27c84e9d685e2bcb812a33eb94fead94c63100009a,0x124c98c0083d,0x4e412a1347b54fa30,0x27c92d9d685ea50579c82e45c02092a5e0bad66abf0000114189a,0x155f10e22af05bcb340007e194de4d92a0,0x275a179765d6de4fe09a,0x155e464eb42f88a720f4976254bac00a30,0x13e475a17af05d6b356283e6d65d14b09a,0x25c0952f12371555faeb,0xaaf3907a4bb12a13515570230,0x12ec4a97889a403135321fc,0x54a0af3905d8952f159a0004d2016d692226a64,0x12320004db8142cba85c90a,0xacd23c5d0da9f8,0x124c5d96683d39c98d62264,0xa9415e5c020801236afe16aea3ec8c53cbdf,0x9f224d0be18a9415e720b81e90824a978a6f7f2005b589a,0xaaf23275a17c453907a4bb12a5e20055faeb,0x52f44388a720f492a22267975230,0x311420af100244451bfb5d483519a64,0x56914e2a42d4778a2,0x926080004ee83d,0x618a942e0005c2abf5d40f48da7985a8c4231a1,0x9f224d0c54a1c82e07a42000107ce157012a5e2afd7503d,0xaad3b44a84dbd3,0x23d15ba574ba30c8c9c485ea54209705e0b94001e9,0xab713a964eb42f4c604cb92e52547a1fc89a,0xaad4af1154aaf157caed721b0,0x89a20a6c4bcc2b,0x2a5095ade0022693110520e2b81f8b84eeb0618acc,0x1256b79782eb00314d3117215c18941acd,0x89a2e46c4bfc2b,0x9ba1ca4ad758011345c84703f5986c576abf,0x49580107ef7d618b1,0x13743954a12b5bc4357800113514d311724de1685706211c2e13bad9,0x8e55d60041f88e7c2b30a99aa,0x9a60020fc593c9,0x2bac0083d13c5fc1f1c43950561bacc,0xa165d6004b90af5b21b4071772b6afd1ec23,0x210093af05d60041e172598b64f792c0da26ca9423,0x26e94a12b2e20054b9c458641e1583f,0x4201278aabc40083d2e4b355faeb,0x4dd29424e5c40090520eafd7503f,0x8f456e49c86c555e20041ea622feb94e31c4,0x23d15b84052849c86c55866bc40083d2e6988bfacc,0x61c80159a3600d106,0x11e8ade1c84052849c62c55866bc40083d2e6989759e9,0x15e20041eaeb52eafd4c8ef,0x152849d3e29781b0add79c4,0x23d15b9ba080a50938c58ab0cd7880107a5cd312eb,0x47a2b78729814a1914c8435788014c6728512d88ba8ae18906,0x8f452849e2aaf10020f0b92cc,0x124f1557883c2e4b355faeb,0x83c2e4a7e1589c,0x152885a2aaf120e710b9acc,0x124f1557883c44a5cd5faeb,0x124e7100083d134b9cfead94fc739e6952,0x2a50939c42ec0944eacc,0x10c6038211ff7b26816c8cb33f07d1ec23,0x249ce20630022755fbe9,0x1080a5217c315d65c0bb03d2360044f2624629de15acc,0x2adcb880152a3d474841,0xaf15140f400a951ea3a4a4913836100629bb,0xaf107a0054a8f708854c5341b080434dd262,0x2bc49397107a0054a8f5,0x15e2adc1e80153e3d02010d4ac4e575acc,0xaf156e0f400a9f1e8100869ba4c49589caeb,0x578ab70fa0f40089e140a547a04021a6e96f262,0x80152a10131a711445dcf40468630f62aab945c7f610a9a,0x578927002a553226314406a16c315c88adeebfb,0xaf124e1f4b883d002a54201ba,0x49d83d002314dda63,0x1002a7d2b41f54263c0d259,0x2bc41e80153e100629bb4c495863953,0x57889e37715484aeb,0xa95272a8cfe2ea4fb0c616a5b,0x15e249c3e97107a0054a840,0x124e00420a63,0x249c3e97107abc400a95,0xaf142ca5132263088288b9ad886315610907,0x15e29814a10d389174532d8862f8469acc,0xaf155b0e5321ca862614a8acd,0xaf124e64400a9421b0e53226314429a18906]
def lit29 : Array Nat := #[0xaf124e5c41e8015281021ca63,0x9270022b90c972,0x2bc49383d002a5086a623883d4572eb,0x5789270fa5c41e8010806e8e20f5,0x2bc49383d002a50200c5374988e20f415cbad72c55,0x15e249cb883d002a50201ba3883d0a9aeb,0xa165290e4e541b59a5cc63ace,0xaf124e5c41e8011a26e8e241b5d4afcaabfb,0x50b2941a30e4e541b70ab3567173,0x15e249cb883d002a50200d13747107a153,0x15e249cc883d002a50200c51ca6e9310f42a4bad1d973,0xaf124e5c41e801528100dd1ca1e85493baeb,0x5789270fa5c41e8010806e8e2173,0xaf124e1f4b883d002100dd1c4,0x2bc49383d002a50200c5374988e2aeb,0x15e249c3e97107a004201ba,0x5789273220044f0e521a6ece52eb,0x80183e5fc0d219,0x50b294080434e22bf2e706e1ca9f59a5fd3cace,0x9910e2648584093d431daf9e9,0x10028961c8b035902477a99,0x15e2858c8801528100728ed21a711752bf2e6288aa8e68729913b97f,0xaf124e5c41e801528100e22ea57e5cca9c39,0x1002100d31ad3d2a885c1ea,0x107a004869c45d4afcb99532feba4f5a64,0x20f400a94080314d3262388729751732a66b4bface,0xaf155a6441e80152810062a62388729751732a6454d697f,0x2bc49397107a0054a040376710b9953,0x801528894bfc3933f0b5b8a99,0x15e264400a6f5624246a17f872b3550ad9,0xaf142c64400a940803947690d388ba95f9731cc9dc6a17f8729914c8a2,0x578a162e20f40089e528100e22ea57e5ce1b8e64eedacbfc39,0x493991002729754372feb81b7a9e,0xaf124e5c41e801528100e22ea57e5cca917f,0x8ae2fc815b7842,0x1256004570b146481c21822,0xaf124e5c400a944de2b8bf1e84faa7d02c2d,0x5789272e20f400a940809bd7515215c5f8f4264,0x5789272e20f400a940806ece2173,0x12e20f400a9418a711752bf2e45fe1c953,0x113c100e21e920ea7cbfc2b,0x15e25c41e80113ca50201c45d4afcb917f,0x24ac00abf2e4a7c588ae,0xaf124e5c41e801528100dd9c4,0x57889e21a6ee2aaeb,0xaf152810086c334c8afd208c2,0x2bc49387d2e20f400840,0x15e249cc8801006a5020a6f1940fc311c4,0x578ab7528860bb81b8aab6100acc,0x2bc53101b8aaf8566aeb,0xaad1947a5320702e65dc0dad8302afd4f90d,0x5789270fa5c41e801,0xab7528894639a613c0fe2ead88728ae16981,0x5789272e20f4001c452810175a63,0xaf156e0f44e000394ac54a0c734c5fcb9acc,0x15e2644001c418ebacbf9733250560e9e9,0xaf14bc6441e89c000710e52b152831c86aeb4c45fe1c973,0x15e25c4e22945d6988bf972,0x578a5e2e20f44e00038872958a94080bad3117f,0x2bc4939c4528bacf44152500fcc4455,0xaf124e6444e000388a5175a6231c2c5be973,0x107aa51310a35b0f655cabe,0xaf124e5c41e800388a50202eb,0x5789272e20f4001c4528100bfa63,0x5789273220f4e52ea2feafcb9acd3d2f245ba3d872991e683f,0xaad2e25ccf48af,0x2bc49397107a000e20c719a6997517f57e5cd669e9,0x57880044b0e562a4984234cc4a99,0x2bc4c88004de894bf9e8872b1484a49842f346983f,0x57897107a270001c44de89466aea2fe5cd669e87f6ff424c39,0x5789272e20f4001c4528100bf973,0xaf124e5c41e800388a502017f,0x15e249d7517e59e0fcbca64,0x2bc493971000a50628cd5d45f8f40ae,0xaf124e5c44e0004dea51128c519aba8bf173,0x15e249cb883d0007114a040,0xaf124e644e2294082bacbfa63,0x156ea51662d80a2f84d590d,0x578927388a51da97357cb30dbc55,0x5789273227114a0412fe988b9abe,0x2bc4e23b55d65fd5fc55,0x15e249cb89c45281057597f,0xaf124e6444e000388a5020aeb31c2c5be973,0x15e249c001c4528104589724c47722aacc,0x15e249cb883d0007114a2eb,0x124e644e2294082ba8bfa63,0x2a51752cc,0x4938413d203c9e0c7,0x92732227061a25082afcb99e918aa7c84906,0x578927322270001c444a1056697f57e5cd6c1e91603154fc39,0x124e0f420abf3d2538078c7,0xaf124e6441e80038889420aea59a5fd5f9735b07a4580c5,0x556991138895dabab87242550906,0xaf13225fd5fbab58a19c01953,0xaf124e644bfabf47a2c1d5ac577a19c83803,0x15e249cb889c00071112bb55d4b34bfabf2e6b60f48c6194349d5c39,0x57892732200061a945d4b60f49ad3761440d803,0xaf124e644000c3528ed5752bf5b07a4bb8ca7566b4dd906,0x2bc49397107a000e22942fe5cd6c1e9,0x5789272e20f4001c45285fcb9ad8,0x5789914deed4bfad9,0x2ab4b88412e47a54f8c7,0x2bc4b889c00071021aea2feafd6c23d2e47a42dac5,0x25c4618412e48c14fc11,0x15e249cb883d0007114a17f,0x2bc493971138000e2294082ba8bf173,0x2bc493971138000e20415d45c8f4ac5,0x495971186104b92bf53eba53f411,0x124e7115fae943616dd5953,0x493971388ba858972544ba42d8ae,0x2bc49397107a000e2294,0x24aced03d0007192ba9507e2c95cae45d67f5ee840,0x2bc49397107a000e22eb,0x57892738c95c84a1b57c504078b25d432c54a24,0x5789273b40f4001c64aeacd4a83f2ee03c591e8312ae575040,0x5789272e20f4001c4,0xaf15180fd710b738c89dc1981,0x15e2988581505ca87083ac2,0x15e29890c03f01f1545829418e30c518b72a064a0eabe,0xaf15180fcb9c595c4b493e0c71862dcc941d86f054831e9,0xaf15180fcb9c558b2a51758c71862dcc941d86f05616906,0x2bc50c00f8aa2c13e42b81b0b483bc9,0x15e2ab41e80038aa5175840,0x2bc5568004c486082455528308832be,0x20008227c18460606c152784246c9c6,0x15e2978002624304122aa945d610461106,0x2bc55b8004c4860b9c55160a506110721a00e19abe,0x15e2000b9c55160b794a20c4f81046110732400d5fc3781a8689e19484f0e4899c6]
def lit30 : Array Nat := #[0x2bc49383d0007154a2eb,0xaf138a0fd4a2ea18ef34868a386e730831c6,0x57893b38a0fd4a2ea18e30de690d83a7309c106,0x107a9922aaea31228cf510748e91513a38,0x2bc5320b0528ba8639891470dc83a39,0x15e249ced03d0007154a040,0x124e0f407abf082309128c7,0x57880038aa515fa9f184604a99c6,0x15e2ab4001c5236a51750c230289479317,0xaf10007154a2bf53e308c09c6,0x2bc49383d0007148da943ac104c0a25,0x2bc49399107a000e291b52875820981,0x15e27154a2bf21243469323,0x2bc50b1da0007154a2bf53eb60208c621243421c11,0x5789272e20f400294,0x15e20f53103f01e959758a316e424c29ab,0x15e31654fa562127f11c2cc,0x2bc41ea6207e5dc07c5953e95975a7c1462dc84985,0x57883d38a0fc86aeb1462dc8495020e899cdb23,0x57883d38a0fc86aeb1462dc8495020e89920b9b,0xaf156e0f4e283f53e959758c3,0xaf107e9591339b272f75f098e,0x2bc4e295321216e1698f,0xaf107e9586122630ae6c9c98e,0x2bc4001c553e34d7584159854c8498f,0x15e20f4001c553e959758c230ae6ca9909,0xaf156e5c41e80038aa7d2b26f5d66155f1ab,0x15e2adcb883d0007154fa564debacc2abe,0x2bc55b97107a000e2a9f4ac9bd75985,0x15e2000e2a9f1a6bac20a2620e32884be10b65410e2be,0x5789272e20f4002eb,0x15e27141fa955d461c8585b79a7311c18e,0xaf107a000e2a955d4418848c3,0x5789710009908203f53e958f424157e424209ab,0xaf12e20f4001c552aba883109,0xaf12e2000e2a9f4ac9055f908,0x29588380379b0ac21985,0x5751fc48a8e576248,0x20f4001c54acba8838c3,0x15e29912b2d820e00c612450864f0c3185,0x9272e2bc41e800,0x9270fabc4b883d,0x5789272e20f175acc,0xaf124e5c41e2eb,0x15e2858c883c3ac9911e985,0xa162e20f0588a2,0xaf124e5c40090557e2c451953,0x90552909cf539d,0x2bc4939715285e162a992501a407411,0x5789272e20f162a99,0xaf124e5c41e2c5,0x15e249c3e971,0x2bc49397007aa5000ac53902896c263,0x2bc49397007aa5000ac557cb00a9a62,0x5789272e00f54a2ef002b155f1c8,0xaf124e5c01ea945de00562abe,0xaf124e5c01ea945d60055f9c8,0x15e249cb803d528bac00abf,0x5789273880f54a0015b0804510a63908ccf0a63,0x5789272e00f54a00157cb1160153,0x2bc49397007aa5175801,0x2bc4939703d200119263,0x124e2bd77800086988cfa31,0x15e249cb82945de001312be,0xaf11865d94a00046107d3bacc,0x15e2858b81e95d60015f9c9,0x5789c45d610e0a8d3,0x2bc4939703d2bac002bf,0x5789272e00f54a2eb,0x2bc49397007aa5000abe,0xaf124e5c01ea94002b16159c9,0x15e249cb803d52800562c2b,0x2bc49397007aa5000ac5,0x49397007aa5000abf5de3153ca31,0x49397007aa5000abf58854d778c5,0x15e249cb8294002720bc0c4,0x2bc49397007aa5000953,0x249cb803d528ba800ac44f2924631c9,0x5789272e00f54a001,0x2270f4aea83f0b51d8c7,0x124e7114a1e95d50b56a19e,0x2269750b583f0b4ff99f,0x2bc49397007aa51629c9,0x5789272e0270f4aea59a00162840,0x249c5780036e77820a69,0x4938af3d2000f51a023a3bccfb6b,0x5789272e00f54a2c5,0x142c7281e89c7f210d623c9,0x249c57a945d4001b5abe,0x57892b5c0115310bb58299401a31,0x5789272e02694a000588dad3103e,0xaf124e5c01ea94,0x15e249cb82950810c4f7b71,0xaf124e5c01e801,0x9274ae0f54a8b91a4b913baeb,0x15e249cb803d,0x15e249cb81c9,0x15e249cb80f7,0x15e249cb8069,0x2bc493970,0xaf124ea500083d5d6710e48ae,0xaf124ea500083d5d6af8e21c9,0x2bc493a940020f4e2263,0x15e249d4a00107abad5f1c4,0x15e249d4a00107abad5f040,0x2bc493a940020f575abe,0x15e249d4a00107abace2040,0x2bc493a940020f5759c4,0x2bc493a940020f575840,0x5789275280041eaeb,0xaf124ea500083d388100f4973,0x9272e2a5000aea57e6e857172,0x15e249d4a00107a710200ae,0x2bc493a940020f4e2040,0x5789275280041e9c4,0x5789275280041e840,0xaf124ea500083d,0x15e249d4a001,0x2bc493800,0x15e249c1e9c4,0x15e249c1eaeb,0xaf124e0f420153,0x15e249c1e840,0x2bc49383d,5736743,0x15e24a957c3728e5cd75abf,0x5788093050c4ed2ad328a522ab6b2e65dc312cc,0xaf10020f4b8840]
def lit31 : Array Nat := #[0x15e20041e971,0x2bc40083d,0x15e20054a171,0x2bc4009e95d68c56c12b,0x2bc400ab11ba4a962bd3,0x5788013d2ac4e40dd5b0920952c5,0xaf1002a5062a411bb12562264,0x57880152831575a63,0x5788015281017592b,0x15e20054a1da4824a900acc,0x242cf4aaf5a44a8e4230,0xaf1002a50202eb,0x124c00485a9418a9c575263,0xaf10785c062aea136fed0e9c9,0x57880152810095beb,0xaf1002a502012b,0x24980090b13e18c729da5d4afc9519f,0x57891118aba93e89b4668d5162c5,0x5788014c4b0518a2c4cab8029842,0x2bc4008c55d498960bfb7fa26d18a2c,0x2bc4888c55d4b3c4da2d,0x12227a462aea254720cf230,0x2bc4009e918aba9312c17f6ff518a16,0x15e20054a040,0x15e20054a2eb,0x1234ba93ea0c,0xaf113e7400aa625829948f3d7,0x15e20054a265,0x2bc400a94,0xaf1002bac629e9,0xaf1002bac6292b,0xaf100237519ac5,0x15e2005758c5,0x2bc400aeb,0x27100083c2e4a55318635d43155ca9a,0x2bc4008c5,5736449,0x15e24b86391d4c0ab54a263893135551e9,0xaf15d61014a263,0xaf15d61014a1e9,0x2bc575a943d103440236,0x15e2bac20294,0x2bc5302953d0281b3ace85b1362aa9a,0x2bc575840,0xaf130ca50f49fd3df0e626973,0x578aeb52898dce91b,0x578aeb52898dcec4d,0xaf15d6a5131b9d,0x578aeb52898e2691b,0x15e2a522e91e88ab615dacc,0xaf15d6a5131c4d,0x24c0c42d859a0fc3f248,0x2bc575a632607696699f,0x15e2bad4a263,0x578ad2528add660d240c16e2aa6f6f67495c12b,0x9073d25c51612a,0x2bc575a943d2b31ce8c5,0x2bc56929456eb30690c43de9bd5c12b,0x2bc575a943d2b94ef9dd3de7f51891b,0x15e2bad4a1e9598e7537c5d,0x15e27756192b,0x2bc575a943d2b31ceac3,5736923,0xaf1528bad6639d,0xaf1528bad660c5,0x15e2a51662c383e310bb12b,0x15e2a5175acc,0x8006eadf5b5ad82e2e34fe1e9,0x15e2a51758c5,0x2bc575acd57e310f492b,0x2bc54a2eb,0x83d14699226ae020a86c572093bc9e5762e9,0xaf152808c51a6489b0ad701052ec7710d8ae,0x2bc54a0c52564708289a,0xaf15287a46292b,0x578acd3d23148da63,0xaf15d47a46292a2764f21b904,0x1000a5062a311349895fc2b2e05d93cb9d,0xaf12763589e3c9,0x578a943d23151889a,0xaf15287a462a31,0x4002ea18ae2c8e09a,0x15e2a50f48c5,0x578a9418808c2d8a346099226ae0238414bb09a,0x15e2a50f492b,0x2bc5669e92547f41f904,0x48d91f4620fc57abf7be77dfec2d,0x578a943d226918b9d,0x2bc54a1e92764c01f904,0x578aea23efed19abf07e2bcd0a64,0x578aea23647c07a317f60fc579a1,0x578a943d22691899f,0xaf15d43108da7d466ff45da64,0xaf15d43104d2314fab05fe8bb,0xaf15287a44d231,0x15e2a50f489a,0xaf15287a532263,0x2bc54a1e946267dcea64,0x15e2ba84d83f012ba4efa63,0x578a943d28c4cfb9d,0x15e2ba84da3307e685fda64,0x578a941360fc04a63,0x2bc4e82652e898960bdf,0xaf15287a51899f,0x15e2ba84da337f6afc88a64,0xaf102a1144da625822ed329b7,0x2bc5751e902a1144da3333cfed5f8bb,0x15e2a50f4a31,0xaf15d47a5b592a8871151803e,0x15e2a50f4a64,0xaf15d426dc0a163651757010a,0x2bc54a1e9,0x15e2a5119a64,0x2bc54a231,0x2bc54a264,5737108,0x2bc5759e9,0x15e2bac5c91b,0x2bc5758b9,0x2bc57589a,0x2bc575b7b,5737195,0x2bc48d83e,5736731,2801,0x10020f537263,0x54a00107ae751891b,9237131546]
def lit32 : Array Nat := #[0xa941340041eb9d,0x83e3d200518a634de8591289e14516e1c8b785e6a21d973,0x15280f8f480107afed18a63,0x20f8f480107a8c5312c121a5c57392b,0x15d6a501f1e90020f518a62582434b892b,0x15d6a501f1e90020f518a6258227862971,0x575a940020f518a62582314b812b,0x2bad4a03e3d20041ea314c4b048d8c5,0xaeb52826800a314c4b04209762e10ae17acc,0x15d6a504d03e3d20041ea31,0x83e3d20041ea62582858b890d598b9c61953,0x20f80083d4c45c44f040598b64a91aa3de49ce22be,0x2bac1f00107a279664373947115f97f,0xaeb1340f8f480107a9890b171080b316c952354728939c4,0x575a941340f8f480107a5c462acc,0x15bc0041eacd57e54c69a9e,0x15d60f8f480107ab050b17113c3942043359aafe1b953,0x56f03e3d20041eaaf42c4ec202cd86f0d4a9173,0xaeb5282681f1e90020f4b88c5,0x15d6a504d03e3d20041e971,0x575a941340041ea302e02bc62acc,0x15bc0041e8c559aafca9a9e,0xaeb3d20041ea305822bcb906313c31566953,0x56f23015e5d8202cd2a47ac938a2,0x57580107a8c0e20af2ec4ec202cd2a4738f5927,0xaeb3d20041ea303ac464bb09d,0x2bad4a09a0020f51817015e49c95acc,0x2bacf480107a8c1609c420a2bcb91760c64ed668c5,0x2bad4a09a07c7a40083d,0x4f483c55a5c458973,0x575a5707c7a40083c394ab4b8a31,0x41e2e7162bb90d97f,0x2bac0083c2e249d738b12e428d60953,0x20048e9c42e2988939725825484eabe,0x57591d322b30b906d0ce0395f862,0x15d6a501f1e90020f08e921394ab4b8acc,0x57583e3d20f02017142ca855f953,0x575a9407c7a40083c08047490923394ab557971,0x54a001242711e997604a9bc4eacc,0x57591b7a627566a63,0x15d60049dbab57e49c2b8f7,0x2bac4d1e900242c201233884ece53d355e5d831bab13ab355fa16,0x575a941340f8f4801,0x83d38898851a395b2f4de4a16,8846400023,0xa9407a2d4e21ca4c428d0b2cc,0x2bad2c89a3d20005d9133945c5331728aa28e16a6f5c8afc4e0c7,0x2bacf49c45a477893a99,0x5759c4542778939eb,0xaeb4b2268f480016a2ece21132e2998b90c58aa28e16a6f5c8afcef09c,0x575a941347a4000af16a2ec89971,0x83d4deb6498a17,0xa941340f45a9c42ec9bc21acc,0x575a943d20005a91b75698de7b6b,0x575a943d20005a8bb236ead66a63,0x15d6268f480015e2d45d84357e8584e153,0x2b78f48af16a2ed57acd24e8c0a90a2,0x83d186710938a3464105febeb,0x2bacf48bb20a76893a3033c10490a67,0xaeb528268f480016a2ec828c3388b3493a3085628d1936b,0xaeb528268f480015e2d45d976756b350b09c,0x2bad4a09a0002bc020bb2e0b355f89d082ff5f492a,0x15d6a504d1e90002bc020b51765c0bb216,0xa94134bac1f1e9,0xaeb59a46c398c555a4ec5ba8380a0041e9272565e512a63,0x15d60f8ed2cd53eff40083d24e30d5fc37144350d0842,0x575a9407c7a00083d24e30d5fa30144dac6a0b4,0x2badfe80107a49cbcabf2fc34ca9a07,0x575bfd24e5e4bf2ec,0xaeb3b4b35fe80107a49cbc8c357e5f869953,0xaeb55e49d76ad3,0x15d6a50f400107a49cbc8c357e8c0bf153,0x575a9407c7a00083d24e5e461a2557e8c05136b,0x2bad4a03e3d00041e89e42c49cbc8c344aafd180a2,0x15d6a501f1e82364ec0083d42c270bc9c4,0xaeb5287a08680107a2784e1c5,0x2964b9a9f0020f44f0af,0xaeb5280f8f411b2760041e89c,0x15d6a501f1e82364ec0083d,0x2bad4a19d034afc93a972501a407005,0x2bad4a03e3d046c9d801,0x15d6a504d03e,0xaeb5280fcf4001256350d5022,0x2a501f80133e4ad12ac386f0adb7a97,0x2bacb8a9f55e645fe80124e3521bad3,0xaeb5280fcf400124e4ace2262,0x15d6a501f9e82364ec0089c,0x2bad4a03f3d046c9d801,0x20fd66a834610de0899f19a89469297,0xaeb5280fcf400024eafd18153,0x2bacce8ae57ea5ca3b6f54c81c010b5,0xaeb528b346399d15ca0c0012757f0ad4b92820e51db7c53,0x15280fcc8a3031ca5c83a67,0x15d60fcb992757ea5c6a12828e81d0e0b5,0x2bad4a03f2e6b35688c70002715fc1f31c5494ba25,0x575a5707eafd4b9c7470aadf08b5,0x575a9407e5cd66ad118e0004e2bf83e638a9297,0x2bad4a03f3d00004e2bf,0x107eb356791b2e23155699150701400263,0x57583f18e645fe80057e27502953,0x15d60fcceabf13a03cd18b5,0xaeb5280fc639917fa0015f89d31c03d4ba077c286c8512b,0x15d6a501facd18e674c8bfd000afc4e98e2f203d4bc53,0xaeb5280fd668c7236674629917fa0015f89d31c5e407a97,0x15d6a504d1e8,0xa94134a5ce490c,0xaeb5282689380157ea848da97,0x13d20054f8b22e608203c37,0x2bacf4927002afd4f91f3ac2c8b9822,0x40080353e644b997f20831914c37,0x575a9413449d3100157eb362991b,0xaeb52826893a62002afd66c53,0x2bac1f9e924e0055fa67,0x57583f3d2ab400abf5c0b3112ad92e65fc58437,0xaeb4ae2681f9e942c0055fae05988956c973,0x2bad4a09a24e98800abf,0x27a556801582af8592cc5c05cced437,0x41eaad4c400560a7c5ce894bf9d635706e0f840,0x14ae0fcf4a164c400560abe5ce89570173,0x56f2941340fcf49274c40055f453,0x575a9413449d31001,0x57583f3d249c002bf5a481cb9840,0x4f489c57eb494f9731601061b8c5856411de9c4,0xaeb07e7a44e00057eb49509730830dd418b3,0x2bad5f9912fe19dd5953,0x124e5fc583bd4770ac82107,0x57589c57eb49509732fe2c02090921a895638133daef4339c4,0xaeb07e7a44e00057e9bd692a65425cc20c37]
def lit33 : Array Nat := #[0x2ab51804134e419b48540263288b8c3,0x15282690b000460b494f8412186f4830540a404c65117,0x27a49da305a4da6048540264f0238c3,0xaeb5282684e00057e9bd692a654281d67973,0x107e000b9040,0x83d3d22715fa9f2e4104a70c7,0x2bac4d03f3d249d182a120a75a15a97,0x2bac1f9275425ca15971,0x15d62681f9e91380015fa6f5a4a84b90c5,0x107e4ad1829f2e47682085a,0x15d6a504d09c000afd66c53,0xaeb3d2afc590c7,0x2bad4a09a24e0015fb3f,0x61ba2944f0acc3a9f,0xaeb07e7a493abf5c0a99662a044ab0cb98c7,0x15d62695fa305405ccf5a9f,0x5182cc3b410461c11,0x5759e924eafd692cc2e62c0209c4,0x15d6268002bf598894bb9da082398e2c11,0x15d6a504d127000afd66173,0x83f24e8c1729053da7aceb05b856ff4d0a9f,0x249d662e5388bbcef207,0xaeb1340fc93abf598b94b90e62b70ad77971,0x575a94134270002bf,0x20fcf4aad1608e5608c7,0x55f2cc3b430d608412086aca9a30,0x20fc93abe598b9cb99833b47588d8c3582104f5a9f,0x41f9e924e988002be540b9d6cae02e67588d9c4,0x15982c09691345289d4f952,0x15280f5312e544a5cc5821814709cca153,0x2a504d03f3d22713100057cb80b9840,0x5502252e63094fc37,0x152826956a620009f162ae75b25cced1c50826aca99c6,0xaad5408954f9c7,0x2a504d2ad4c40015f1733b471420a9f,0x9e942cb31129c7,0x83f3d249d3100057ca8173ad93ac46cb99c4,0xa941340fcf489c4c40015f173,0x124eb9ce221b58254dd585b,0x107e49d3e2e73b45c820ac153e54c58971,0x83f256af9608af,0x20fc93a7c5ce768b90415825c54f953,0x20fc93abe4f8b95739d63b45c8f69eb082b04d0a9f,0xaeb5282684e262,0x2a504d03f3d249d31801,0x15d60f4f4a6313c00166840,0xaeb4b20f4f4aad4c627a2d913322418002cd,0x20fcf4aad4c6b01378b2000b9d6c840,0x15d6a504d09c,0xaeb52826931001,0xaeb07e7a48397e55a0015f840,0x57583d3d241cbf3733ac4ed5680059b0dc20973,0x2bac1e9e913aafc82a2c01efad0d971,0x2bad4a09a57e41550a16,0x2bad4a09a000b355faa1,0xaeb528269312cd,0x57589a07e7a48397e55a98800040,0x41e9e920e5f8eb1da598b6420973,0x56f29407e7a44e9c45984155fa2c6eadf407971,0x575a941349895fa16,0xaeb528269312bf,0xade5280fcf489d388b3082a2c6eadf560971,0x20fc4e9d623eb315f2c115e48161c11,0x2b794a09a07e7a44ea625984155f216,0x15d6a504d262,0x2bac4d03f3d227531acd,0x83f3d241cc92632544c56c971,0x2bad4a09a,0x15d6a501f1e8,0xaeb5287a5312bf2e2a85ec927,0x575a943d298966971,0x2bad5f863756004938d727867cd00f7,0x2bad4a1e959aafcb90637565d800927,0x2bac4d9e959aafcb800124c4adfe91b,0x5759e955e4444f8402766789038b,0x2bad4a1e955eb355f9700027682012b,0x15d626cf4aaf57e42c9511b,0x15d67a55783c18a4a8e4230,0xaeb57e004888c57fa469189b9,0x2bad4a1e94c4b3400840,0xaeb13a7a560801086720cf12b,0xaeb3d2abc8591139111495230,0x575a943d298966801,0x2bac4e9e907a720cf12b,0xaeb5280f9312cd,0x575acc57e49cb912c0ce5c452c11,0x15d626d662d958a0055f8a342c49cb91eb080b24b8b8b,0x2bac4dacc5b2b1400abf146858939723d610164971,0xaeb5287a556acc58a0055f92b,0x15d6a50f4aad598b1400abf,0x44da625ceb6400bd357c5c85192b,0x575a943d298966001,0x15d6a501f262,0x2a508ca6323414d668012164449e0c5,0xa94186464eb26323449966801,0xa941360f931acd,0x457a63234498cf801,0x2bad4a03e,0x15d6a515f99e,0x44e83d390b34f592b,0x272020acd58a7ac048c5,0xade15e0fd629f6342024c12a1,0x15d6a51312cd,0x15d6a51312bf,0x2bad4a262,0x54a09b07e98cdc99e,0x2bad4a2e4,0x44e83f39c9bcbb1fd5b21f9bb931,0x276937a635b202577bbd,0x44e83f39c9bcbb11e3fab643f131,5724820,0x15d62804f13959af850d1098570bce53cd,0x15d69881f2cd,0x14ac10000acc86f0ae009ca,0x2a7d4629938a4342000116eb305a9ab,0x2a7d2b040002b321b8c3,0x15d69881f0b5,0x2bad3103e,0x15d698966801,0x53303d07ef7c84bcf146a0ce525a,0x14cc0fcc0ac17c30dd0d42b394a9859ac8,0xaeb4acafca58a1,0x2bad2b2cd434425e6c2b3950bc5009e,0xaeb4c4b34201ca,0x15d698966840,0xaeb8a6b3514239,0x2bad312cd,0x27253317707b154581815988e520aa61470b50e437]
def lit34 : Array Nat := #[0x54fa624ac0fd66119472905530c3,0x2a554625607eb9420801,0x153ea30822e52a616c8498f,0xa624ac0fd72a264def74d598e,0x2bad311ca,0x138a72c590c3,0x15d698a1b840,0x2bad31437,0x54fae731ebb92d909,0x54fa5607eb9cd7aee37a96da7801,5724770,5724797,0x5758c5002ae5e583d,0x2bac2000107a7adc6a99,0x5759ca0810dc0083d,0x5758c500243c932a1,0x57580113af5498bcb572a0d0eaef,0x15d6100b90010782762989a,0x15d70dc0089d4c84c56c2b97aa875e5aef,0xaeb18b0dc0090f13a46898ad8,0x5758c586e00629ad9,0x57584086e0041e453,0xaeb3941021b801,0xae5580b08548dd15e00021bd5572a0d0eaef,0xa1b5800f50cc2d262ff55caee,0xaeb07c72820437,0x2bac1f0400020f629b6d,0x2bac1f04028254c0083d,0x2bad601310022755cbd543a9d9e5bfd,0x5758c52620048290f13a4695cad8,0x15d6314c480120a43ccf0b113b14c8d2b9,0x2bac201890020f058c53,0x15d60f91c840312504a9801,0x15d60f8e5040,0x15d6104b9001,0x298c1eac1,0x15d610457970172ae5779b5,0x15d61055c9e9,0x2bac208af2e02e55c9b5,0x14c60f53faef,0x57584115e5c05cab9,0x13880f55c2d8,0x15d6104579052e467917a98,0x2bac1f041,5724222,0x2bac20001,0xaeb080ae500aef,0x15d61015ca01,0x15d61015caef,0x2bac202b9,5724224,5724161,0x15d6ae577973,0xaeb5726c577a4a,0x15d6ae4d8aef,0x15d6a3525973,0x2bad5c9b1,5724857,5725267,2795,2750,2770,2782,2799,3153,2279,2451,2523,2583,2876,2312,2655,2605,2660,2732,2734,2610,2501,2519,2242,2328,2646,2507,2709,5638208,8862689281,8862691389,4327484,4596083,2113,2244,2753,2659,1]
def litRead (i : Nat) : Nat := ((if i < 2176 then (if i < 1024 then (if i < 512 then (if i < 256 then (if i < 128 then lit0 else lit1) else (if i < 384 then lit2 else lit3)) else (if i < 768 then (if i < 640 then lit4 else lit5) else (if i < 896 then lit6 else lit7))) else (if i < 1536 then (if i < 1280 then (if i < 1152 then lit8 else lit9) else (if i < 1408 then lit10 else lit11)) else (if i < 1792 then (if i < 1664 then lit12 else lit13) else (if i < 1920 then lit14 else (if i < 2048 then lit15 else lit16))))) else (if i < 3328 then (if i < 2688 then (if i < 2432 then (if i < 2304 then lit17 else lit18) else (if i < 2560 then lit19 else lit20)) else (if i < 2944 then (if i < 2816 then lit21 else lit22) else (if i < 3072 then lit23 else (if i < 3200 then lit24 else lit25)))) else (if i < 3840 then (if i < 3584 then (if i < 3456 then lit26 else lit27) else (if i < 3712 then lit28 else lit29)) else (if i < 4096 then (if i < 3968 then lit30 else lit31) else (if i < 4224 then lit32 else (if i < 4352 then lit33 else lit34))))))).getD (i % 128) 0
def reason0 : Array Nat := #[0x882d728b92,0x879172eb93,72143197,72151389,0x10f8ae5e2bcb550fb09c44d6b96,0x931172961f4121e90f387ae,0x28a33e9910a68f34621310956ae99a,0x51467d32214d1ea5f620,0xc94ca80b9d59f95154d943a31192ec13f251,0x2345a1da8911c64119a3ae60928b59,0x8d153d8903248906d746b98b10d0f12183df,0x13ad49506aa944b8a9000732b5749e50f561a49450f0d145928e3208cd1d731620500a8395383fb,0x9089747622482d0f12183df,0xc9486128c65cb9bd4a7cb94,0x115d17649de117,0x343e3b64594bc85c05ce90ba2c962434fae66c46427b8bae4a4ab716,0x1471d8922d2ac1b12dc5a2d006b155161887a2142b48a9d730b96213dc5c6b0b92,0xc9595824c518999122bab92,0x1b122e66c47716,0x12482e4091427d,0x91b93889b9,0x28b64eb199867a6c65ccae617284345a7ad1537c83792c0c454bd257,0xa08525ab9940da0908803fc,67234712,67357588,67382168,67390360,67873691,67898260,67914648,67922840,67931032,67939224,67947416,67955608,67963800,67971992,67980184,67988376,67996568,68004760,68012952,68021144,68029336,68037528,68045720,68406165,68414357,68422549,68856727,68864919,68873111,68914075,68922267,68930459,68979602,68987794,68995988,69004180,69151637,69159829,69168021,69618583,69626775,69634967,69675931,69684123,69692315,69725074,69733266,69741458,69749652,69757844,69766036,69798810,69938076,69946269,69954461,70134677,70142869,70151061,70159253,70167445,70175637,70183829,70192021,70200213,70208405,70241175,70249367,70257559,70314907,70323099,70331291,70437778,70445970,70454164,70462356,70503322,70650780,70658972,70667165,70855577,70912914,70921106,70929298,70937495,71117719,71125911,71134103,71142295,71150487,71158679,71166871,71175063,71191453,71265179,71273371,71347097,71355289,71404434,71412626,71420818,71429012,71437204,71445396,71453588,71461780]
def reason1 : Array Nat := #[71469972,71478164,71486356,71494548,71502740,71510932,71519132,71642010,71846809,71855001,71928723,71936915,71945107,71953299,71961491,71969686,71977884,72002454,72010646,72018838,72027036,72035228,72043420,72076189,72158102,72166294,72174486,72190876,72199068,72223645,72321945,72387481,72395673,72551321,72674200,72936338,72944536,72952728,72960920,72969112,73083794,73124754,73182104,73190296,73198488,73206680,73214872,73223064,73231256,73558930,73690002,73763730,73821074,73853842,73862040,73870232,73878424,73886616,73894808,73903000,73911192,73919384,73927576,73935768,73943960,73952152,73960344,73968536,73976728,73984920,73993112,74001304,74009496,74017688,74025880,74124178,74378130,74673042,74959762,75099026,75180946,75189138,75197330,75205522,75508626,75516818,75819922,75828114,75836306,76327826,76336018,76344210,76352402,76360594,76368786,76376978,76385170,76934037,77073303,77081499,77106068,77204371,77245341,77409175,77417364,77441939,77532053,77540245,77548439,77564825,77573012,77581204,77589396,77597588,77605780,77663129,77704089,77745044,77892500,77900692,77958039,77966235,77974420,77982611,78023581,78080919,78089108,78097300]
def reason2 : Array Nat := #[78105492,78113684,78121885,78203801,78246481,78254429,78261145,78277527,78285721,78392215,78400411,78449556,78654361,78695317,78703509,78711701,78719893,78728085,78736279,78744475,78785428,78867347,78908317,79031188,79072151,79080343,79088535,79096727,79104925,79137689,79145876,79154068,79162260,79170461,79227801,79262045,79268761,79317909,79326103,79334292,79342483,79416215,79432596,79440788,79448980,79457172,79465373,79540573,79547289,79598161,79604629,79612823,79622493,79629209,79661972,79671645,79678361,79727513,79752087,79760279,79768471,79776663,79784857,79793044,79801236,79809428,79817620,79825821,79883161,79925597,79932313,14103,0x9891734b95,79997845,80006037,80014231,80022423,80030615,80038807,80055188,80063380,80071581,80105821,80112537,80120727,80128919,80137111,80145303,80153495,80161687,80169879,80179549,80219033,80243604,80253277,80268185,80309145,80318813,80351825,0x9945734b95,80366485,80374677,80382869,80391061,80399253,80407445,80415637,80423829,80432021,80440211,80448407,80456599,80464791,80472983,80481181,80522137,80530324,80538516,80546708,80554900,80563101,80620441,80671069,80710553,80735129,80808855,80817047,80825239]
def reason3 : Array Nat := #[80833431,80841623,80849815,80858007,80867677,80898969,80907161,80939924,80948116,80956308,80964500,80972692,80980884,80989076,80998749,81038233,81095577,81103772,81138257,81146449,81154641,81162833,0x9ad173ab95,81177493,81185685,81193877,81202069,81210261,81218453,0x9aed732b95,81234837,81277277,81283993,81292185,81316761,81333145,81341337,81349529,81359197,81367389,81374108,81406871,81415063,81424733,81431444,81439636,81447828,81457501,81464214,81472412,81496985,81505177,81546137,81554329,81580381,81587094,81595292,81824661,81857429,81873813,82029458,82103195,82193303,82242455,82250651,82267031,82275221,82283415,82291604,82299796,82307994,82602901,82611095,82668437,82676629,82799506,82889623,82897819,82906004,82971543,82979739,82987924,82996115,83012503,83020692,83028885,83037079,83045275,83053460,83061652,83594137,83602325,83618711,83626905,83643289,83856280,83880856,83930002,83979160,84003735,84011931,84020116,84028314,84036503,84044693,84052887,84061083,84069268,84077459,84085652,84093850,84102035,84143000,84519832,84741020,84773785,84839321,84847509,84855709,84888473,84896663,84904861,84929433,84937629,84954009,84971869,85347223,85420950]
def reason4 : Array Nat := #[85511063,85552020,85642130,85674903,85683092,85830551,85945239,86133657,86141845,86231965,86264729,86289303,86297501,86322073,86330260,86338461,86354841,86380893,86387609,86854551,86903700,86961046,87124887,87190420,87280534,87427991,87632789,87673749,87681943,87714709,87788437,87927705,87935893,87944085,87952277,87960469,87968661,87985047,87993243,88017817,88026013,88050585,88068445,88075161,88083353,88148885,88394645,88402837,88411029,88427415,88525718,88583061,88746903,88771478,88992669,89017241,89041815,89051485,89058203,89066393,89123735,89181079,89189270,89213849,89369495,89377687,89533335,89541527,89549719,89648018,89656217,89665885,89705362,89770902,89983894,90172308,90180502,90311577,90385302,90393491,90419549,13859,90532765,90607965,13856,13127,90721174,90870109,90876822,90885020,91196313,0x482cb4459bad255b734a28f1476c4c222681c9697733494ba29964b21de,0x1350cd2d710b145892c6c83e41d,0x494e9a74d2a7110a26af,0x1b8cd89d08e85eb8c10007fc29d,0x145537e2c4e400,0x27a445c9235241440,0x27713bd0fb950677545c1051bf4a7953e243915a8ac,0x8c3d50abad8b6a2768826a959410e932eb26,0x1a212a151e6a80,0x8ebee3517092eacc58e116e,0x9d44ec334eb1412454e218f18020a092134d2a3cd31bd51742a1c97e2e4c9b8b8b2647fa3fb,0x2b9f1fdb7b9b2c4944b323e51dc8f1,0x4a9cb2860ed10ce544c6625d8a50c4860,0x2c4d02928e5470dce6881da8ff41af,0x13a21380f52da46ba0d9cf9411f512288aa63530b1537b62f32614fbc5dcfa60cc6589e70f467403a50ee076427e,0x4e1b62c68a33246c0bbc676288542f531592b052c5639e16a36d6e3876d3b70e9ee3628d,0x9d44eb362db1412453ee3b356e2b455cadca3d81e70f460cd,0x9e94792dca1d05c74f387b03acd8b687e48d1048ef1c0adcca228e7669e0c86da91d14589f6,0x2a7d9311518920486,0x362892f9d44ec1263,0x24b06332fb8cdaa7c9a8dc786522f7,0x28fd48c4d392046af,0x1382b199a2562e,0xb65589717e93214e095616c,0x1450b12c86362f4d749926a5446,0x2d87a23dc722c6d2c933c998236a4c,0xc60e6a83076e6b6ae6a630d51fa8ddc1d5328b1b4b18a3266,0xdc668908474325c60888442,0x4a874496ffc97ea6771f64e45c9936c98,0x1379355065126a672b384deac98,0x50491853aed129c14dab195b55230717c3b0d8c5630e128b9d8c1b1e870355051c28c42f670af55772b59,0x4de4d54194372cdeac99,0x14ab24c9276c475d6c620a344a4b1902624d83311938145aa9533a2534499bb62e5a9b1c980442d670af5577326b,0x19acb3ad69262f,0x26a59369241bfd18d701275ec6ad0eb1a34226b6cb260d1da8bad35a8c5b1c2c6605a6271fe0ff236a,0x5616a11a25b7fa31ae028c8948a4dcb289aeb4e98cd6356875c801b317060d1da8bad25d9ae58cc0b4c4e6011fe0ff236a,0xadfd720b805101770bb27703b69db874c6bd339d4d24e0a21]
def reason5 : Array Nat := #[0x363664ac64ca6f5356380e12e42d23,0x19af385dc2926a,0x163b2d80932de835edc8a6bec258c949c57d2e1b61c465051c426,0xb851c3126a,0x56cd44d63d28a4a711964f9dc898f227ba9b54d57d2e1d70e3868142c7c8ca4654024006,0x2acc18bb8426a0b59,0x1a272dd18ed80c,0x1441c5f863270c9b014e095616c,0x270c18ca2998f53609a9511ae4744f710a932a73362339c9d2a68d37183e0364cee209b0b09632f266,0x14bfaac16083740fc2c0e6c8aa35568dc922ec1054951412283711b849d62dc9ca24858dc89c27d,0x3449289b0fd1c7365,0x53591906e0d146c703b8,0x5c4b3679b3284e88a7b73ce9e7991a59661154e889c43f,0xa805432b585050c31059368,0xb63633b639393c9daa7444e,0x111a9b86c7553a,0x4f443956dc9e70f54d6d93ba6406a0789,0x363b2ab8fac4c2555,0x1b1e514ce98d5b423a172e48e2ba9e3699321452,0xa3d91dc8f8a2b8d5d53545628ac9e59503f84c7d154b1b2781f2b479a2f19e604b01e8a5454,0x63431a424e5c95201458,0x11a9c9e92111a5,0x272d375b5b64fa7b1a2c8e385a4773156226110a8996b4c9f176d19b8ce17fcaaae2f162287a34d3691faacce4f6dab6a82f69402a098c1a69131d452,0x8e5e6d6dde93f1e88554839249105d222364b934da9a94c3c41aa0fd544494,0x5bdf27b1ff242c6aa350,0x380ea2d31288231a824e38c9ba2d5094046951b936c,0x8c0105153e50f1251bdd27b500a82d323452,0x51f89071f5ad6521a6e1,0x2df31ffa42e8ba49393d46946a7727,0xac2e50494b49925107f8355,0x650928365446ad616a7e53ea9e550ae37,0x164551789229ec9b75c54554bc0,0x58c345f505a4f1264942,0x31b1542dca4adf1b048edca235640b,0x650f72a2ab1c90e3e729054278d2d89e2,0x19b958f910a89cb921a5aa82414a308c013d89dd71e5cbc922e354b75cbaa8172d93ddcb07d2da6b1eb1ed8b31a45fc5caea7e49fa2c4dc06a8025,96888545,0x3546a315515bb745e8db5510845543,0x1484d51c406ab903edc90ab128a,0x2411434c676374823,0xa3f5b4d28c8d1a4028b0024,0x6c808514e01c90aad37394325b2a9163f8dddcb063ca49,0x1b20496ce495419ba10528c23007218fa5c8572fb96b6b463403894758f47cacf562c8d42378bf8b95d4fc93f4589b8128aa92024,0x50148076c0b3e51d08e5,0xac2168f3775932c7964a415aa51071129446576a994b60c1a92e8f95a3cd179bab3b4554ca84c60fa15d51a22d98d40abb25a62830f22dd730,0x28f847723d07e4b3293dd15ca2b27958bb45c6a5463,0x907ea9928faa5aad181125d58a2c4963641d,0x2356080b691822917,0x266c5a5a70485e9b948124051fb54d556aa8d54c9abb20a79a6f2cfc4d9ca46c6e395,0x5c131a66f71a9a4bf731,0x16e88651c92a67535b3f1231292,0x2d8d9bd58e4e511c02a6461dc996414f34de4d4c1c1,0x25454f34a4ce0a4b0,0x4e3e7283910e50d0654db21519085e325130b9366f3291b1b8e55c9773194a10985ee26e,0x2d8d9bd58e6e64a21,0x53bcdc44f092d5052827,0x242f4d0519a6fa040aa7d19638554e9be4705b0ac5617db70daf043f,0x27403a3b638e8a2c15cfc70d1a48d0,0x11fe394da50cd84a1a3100fc31054d25612ae94c49924ec838a96545aa399f8c8f9bf519d1862f2,0x6aa1371b22590c36842f48c51928d137f25a2fdc967295,0xb7e50482f7382b199c15296187d8c1b455338be1d8670129235505146c36458c1cd58c9e55b,0x3359705c6c99f972a2a6461d22844c0da02fe70344339403087341c1,0xca622fb352450d11ae464319c1383232cdc2b194a5d8aad1221cad4d8e5469,0x281b713c6f5b471839aa35e6706e58a23c710914471,0x26f818ba8cd8ad17d,0x2c7e70f8319c1491872d3841c10a1a8bd0c31059733b23497e88e4748e33966532d52a35591545919a,0x37199ba211d0d3718,0x271b496471cec242f,0x271a704291ea729204ed2741b6e307182a0a9c3edbaaa9b974a9271c388d549cb92968c9a4ba3076310e0c97eaa2451227396daa4c731b0d9163282a5,0xa23a890e5a4e14a08a61263b23aeb5c1ad2c62b4a5d8aa444,0x1a358b05c2acdd216ce128cf26b,0xb58c582e13b2421c085f384a33ad6638664f,0x1194b58d2502ed039b19e709648,0x168951a6537368,0xa4b08a329c7053549a502f14384e0270ab598c1c70cd5e64f,0x536e1469b22d2e2bf29d54851406aeda78e4c60c94e851,0x1b2494a5696a6c9c3184a6c915f30a472965a42d66eb3657c346c,0x1aaa21bd28764a3ce1e911a08ca,0x935ec96a6c309af8670ca6b,0x363b4e0a144e4f19c7158fad3414669be80ec102da78afc72ae68024,0x346f63434fd8b2c9629a9bc1a180db05f51b81820a95f946540744d6,0x144392b6c989bc44322c4182680aaac6acd081bfb9b5cd5a6e304068361e8e027963bb1c01d8c684418c66e424846c94a65900c388bf1a14952122,0x510a8a6aab388511e9c38e75cdd106673a9a49c144264f52854e66c527469b8c1f01b3616380c665452a1,0x297121726e0538b4eb9cca988ab5594e126fa39d474255d1cc2cb4726382e3c85780f9524979cd8dcb8ca39ae3a71d2735362da72c80254058012e0f5612025ac9c851a3321ae3a2099aabca8d871738,0x460cdc7500a884d06e226c3c744d5e4a47104d86c9e2a5,0xc665c3edba8c9a7367166af0e0c97e4c6e6e6a959416e773a63f4e298d1194,0x48beb6d5b1adb96bcb5a5b0a5d93d01a963d2eb937b55c63bc9c89e11db6b983440b6dcd6e086d42c215db9ea1423b47c33de9f141c7651954dcf038355b737dced906c701afca8a2c555a,0x9315896baf6384e3671284341aa1188aa31c,0x9be2ca4c558beb4393ac971596228a882b28,0x24dda3db9c6ac165373910e6720a5952d47392e9474092d1e40572a529846328f0b90a3901119a6c7258db1c1802b8f12e10af01f477b901346abee70736ce3eabd55d6324a56e71194,0x34730910462532155,0x270c18ca20e6c0674,0x8c6517470c9b019d56dd6550b7ad9eca8c7773ad55635739129b06fee6ca6e533a9b490045814f37aa4e8d8969b8c16a7087e8bf1210d0a4a90b3848823129961351c18e1267,0x11b0ad64224685,0x48beb6d5b1adb96bcb5a5b0a6e52ec152,0x1a240c5eac688d4ded9593d0e78aae11110555628ec92008dc46173bc5e5b82dba94b31df018e766f52dce551394b9db1fa71556118507a2e42e74739ce4d871738,0x19295590deac98,0xa8a6aad2b329c1210a6c119526386aa732b2a9a816d910c706345c8a542e7aa37465400ae79,0x14e1223ae7c045077b665cc72826964ad2caec73,0x6c5e9ae5102eb48628a1442a23d38648a,0x6354b28b23a7082ca288,0x1a3eb9f4e033525d6b9f8132e5f94b88b638e4445c7896e3c0d2caaeca918acc55,0x3290295d1edcf8b7a227d95dcfedcb95347382be4ab008ca965324d19c72e3f01f2b5a3bc97a52a4a85f3d57d7c4001,0x1705b1557d62f7,0x92ad3509a573ec621c1916b6cab12e4c9352500d59ae366838cb37098acd1294dba04c9c42d326cda1bd04a85f3025ac9d192357ce550d7471ab2cada3882a5,0x2d854f2a2ddc022fcc082cba7256590b74a082cc2892279ed2ad005eb28caa53ef73cb2c12445ee03506187042d355b7413a02ace0ac6c1ca641c430e956b202c9d395435c744133557951afc97c3194,0x485ae8172f5cfe546b58,0x2b2d216b8322c6683a403159a2329b628b42c4c915e7424da087f270740360ee811948e89abc9482a5,0x5b0a825519ca6e30156a,0x1700a2de72f56b9c959642dab28957b6141c6a4017cb60c5f84b39cb604017e1b45974aa632839a,0x8385d0ca3f,0x5caec5117bba218aca3322037ad63ce8795492282d048414f3a15d0138f6c1c786329267,0x6390d1172d58f1394451434a19233a53318d011c08a4d425385622bce5e8bc82442a165a95d55b6532d52951b1cead9183,0x5630e568b9d96e576c517453a00884d529c74ad652b194,0x28b04f2d5c27324f326dcd308629bb8e4929d0a215c427c7680507c43de9f141c765117e60423b22f925982fc368b2e8d54aa6731742ab78e69d17185ba0d97253b56e744ba0d8e7567ba02fcead955a,0x63b84a5ab9395d8aa972226245237f2bf8f38fb9d184912423a2e52d29d8c1ba25d06e80ab3c786389571,0x460cdc76c3a8054431d1327d55dcbc683707dcfe54f2a38bbb1923882a5,0x34835cf0d692e7744568ab694b8a5852ea6ed37355cb2e93c23b6d73068816db9a15cb9ec71909f1da071a9001c2a3f954a7de327481aad8a7838c1ce747383db912a7629c5ddd1ae80614d59ee872b5652b192ad955a,0x463ee5a68894cc08e4d48af39dd3ca14708945e66f2d8d6c62192cbcc612210478396d528f4464cd082920e38464d0a1cd,0x1a3eb654e02d12,0x2b495184afcd0539a185ba1ae8a1d5,0x9bf8e6b2c13789bf058c7b4,0x28953940be9463374,0x462a75072d5985a2339eb305214d5c55a229ba51d26458185ce72cbf2b79cd9cae38068400b5211d24dcca408a79bd4d8562747a638f17121728be3a242a,0x1625a2dd65c72a059279a72f3928e00be690f65900c95382db282633113e538e95230912c53d38f6cbb64db072995e84e3a56b2955f0cb0a90d574,0x125b20a63007a13ce1ed066c30b,0x2c4b45bc990cd6b49b2a85bd681359748cafcd045369cd5d1acb1574,0x15a410b9d232554d794da901662ba3b159a1ee9874b82d1b2cd8594ccb0a90c48c0b49212ad427f]
def reason6 : Array Nat := #[0x18be94c58b4dcf51c28f0df14888c9924d383662b30268930f2c40931482e8ec55687aca273ee996fa345a36e68494cc71c948001,0x53ca9955a5c5d63b24634e0d98acc97475944e7c5f24b26334e62538e9aaba9a1140d66374b6045b0612108c557a3c51e194ac7124ce001,0x4e23644a44a596aa48a8,0x23153a8396acc2d11299ce7a90a55a,0x471ce9c8ee221511ce95058361638f1d1,0xb1f815c0b01c73a7007a31a45422151189bb8e490c52bb38c74f52248a6e9d416116257d48114f4e3e2f32995e84e398591e9417471e52a42a,0xa19062edc3221d189a4cc56932343ca6345e8bcce80926491,0x381268794c650444fba13a81bdab1f5914674d084a508e2818cf6a045013a7e2f3749b2d4a76adb7408e3afce389183,0xc7645f2030626a7950c2c4b,0x1a46a84416472a8e00be4e0b48c,0x1229ce852cac5d629d99acca9ec17ca792c42972,0x2ea37510c490bf19d2a712964c0ea45971aa650574b6332f862e244f,0x31d9abb279532b664961d189a4d1b7692b14da12c3622921a633a31a022934894a156752ca71d43741048d972306e9bc08d57ae992b6639ca56388001,0x9c7ce508563911a08a993739434e88898a3095fc6ec6d948e94cdd36525267,0xce8e738918,0x9a0a6e6856b1f8c7a74a68425b4e91d4e66b95f8db05ee038053b60e4cf18775446ee72774d8f730a57d63ee,0x25435362fba2f729338292c06d82f7,0x54e33a3533a9aeae148f252dd39d54c667549246af0c511f73a9b02355e8f1478652b387,0x53bd63673ba784232685,0xce9838173623936d460a303,0x29bb56d604d11973e18a80f505d74495f464e39374fb2ecaac23535403abab638d481242120053ceacabcc5deaa6eab73a3a3d852e7bba1cad6388024,0x26f064a59054225479a6256e3b94849378ee877232ba48950d630e7a8b99da89c0c5a64fdc7d9383bc944b26d93318a00d9bd8032018a1d52417c3195,0x18c414e2af4bad51014d65643bf5ac49bc914207,0x2a027042818d08c603680a424bf62d,0x540c5399a60ee9b82a0251611d1b6b2ba19a27ee326536,0x26f1b354a628ded5ba49b17a3e0eb2248bac64beeb06f534c289775162ab2529255356442fa9d5ee7a64359a46a2bb7b340e9c1b36678ca8015d5ce7b69cca8d7e6000,0x15d6b6bd44166b9a9914d463297,0x9aa6504a112c93199402a1c95a595d8ab3a85fcbad1b971d628eca95a2d2b308c4e4e33c22d2222e3e3d32b695255f274e0a7672b06a38ebf32ba855639e2b0,0xa805440badab34ea8b53480a4a169855083340e207594c8290a7cea489c43f,0x19d590bc33a7cd2cf8aa10672c1,0x5670e0a59cb44675845175bc64e92b1f134103d8c9e60592fb731d6cd5268b5d4a38e2a4,0x64e0e0ab8fb44a577292,0x2290baa3ae24beeb675cdd4e33d57d,0x238e50e114ea66a0150a9dccee27783eb9aa828d34e,0x53d72c82cab07e75059f8af3aecf982a8c0a24b23071f1370d25a4be4516a9471c89c9ca,0x6cdade85c04648afa957,0x18dec60cf9175575ea558af526c0a3cd3926494dabfb14702aebcb37c721d74eb58cf47a6cdd57d,0x1aa5a92d46ea452d6281d404a33b35cb0491956aaa63af9d6d581ba9c67ab012b66913159a1d3a7053b39594b57d,0x27e73f19fad0ae988965d26693158261f460e593671665525cb3c8276e6362a56a44351a1106c8e1a3a4a2f8ac75670,0x2ce09362382ce4bb9,0x176047a0b5734cab5d60e2e259f2ced268882dc3a4a59c2ead1e295b2fcd053180,0x97ca5992604b052245668b8,0xa14cb3f39e0d999ec4dc45376186910a4cae,0x367393625ceeaece8400526c550ec443055ae4c6b409cc97416512af5f991203b365f,0x31daabb21819722b3ba4b6c94a4c365c728e14784524fd464d30f2c42d72220a412c38dc34998aad0f61f3424550ce68db95d9651754762c5d673e72538f355e7302e47611211d7eebe75b5d4eea51e9b37471d7c549c,0x693b1dc3f7dd6ace92ce170a4a23b574b5d8369c91a927bacdd618a38157631211d7eebe95b02040f2073652b19c5653ad,0x97ca4c16768ed9e313cd47e9414e5e57358495ab1997c3171,0x5be757659c2cec44e59ab31b72c8a49eb4f24b21331664961c6dda4ac3e684964d83ac1c9d41675d9139f691561256b66f9cb113c5500ac,0x693d26c4b9dd5d9d0b286732002936ec98d5113e538d28,0x1a4ec770fdf75ab3a4b385c29288ed5d2d760da7246a49eeb37582424ebf02aeca763bafa3bb2b604081e40e6ca5633c71c5653ad,0x2a595311229b98a5a8ca17749cf678631939037d2a3b3b9da9a1c6f9662527eeb61ad,0x366d5c02880bb85d9,0xa9654c4c6352d139c9c975c9d8bb35442a015093158ed4e639d836a6acb5856644b3c85b26b,0x147eb6a485a6cf62da3f8bb04e7b3c9be598f2d065a86e167515e7671229bd175b5ffc64833b3b2,0x4faa76a70545e433b34e8c9c7c4da0605,0xd9e4bb115e7684eccda0ecf75cbb32c66bf3,0x317075e300875c9ca,0xa526cf4bad8c410c67044f2b1913be5a46f9a500b39ac95655abd0fa4d316566432ec06cc4e2168ea56b12d1,0x193e9e8c7769163ac1be694037016735905551ba8deaa16ebf75e8b29f5cf911f19ab5d75da6d0c355051c28d34e9d0cebc7dced2b37c721da2ecb6a949a594abf3,0x2a0750137309cb6782450a785192a369159dced4d0e37cb31293f75b,0x8a7987648a,0x4e3e7206474ad4e66be29a99e7cf3a7b7,0x13ced9ee3e6d593dcdd845b0ed71ad27ed3ef1932ed605a56acc962a93800973b4,0x295f1be36aa94767d3d5cb587672d576bb6ad9049f7ab713c25a8ed8931e05a3c44448f0b2cecf93b6,0x31876d5bb5ece3180,0xd2909e011a9cd0ecddb53a5baa3b6637781695ac5c596767e,0xd9ecf3a7b91ad5984df24e03b547cce72701,0x13979be9ae51fc8e015389e0168,0x29334af8df1b549368c197c8f5a16376ece80f56c82,0xa3819956720271be4574ede660bb7195d7561d94e70f612d615c59fd0c165f94146ee4c72af8f111123c33961dca8ba76c18b,0x16d74a08d52a7d93124cd26853a51e28e14ae3ce1e61e9e5aedabb40597aec44916a01cb69272b562f316a39e8fd47f13949c44e0,0x5b823b96f5c64cbb4c5e667c6acbf67803beb5b998a6f97704ad4ed4701,0x2b49335cd90d0557aba28ee5bd75778d5b43cd08107770a81e748edf96803641a40c776dbb58908ed576a4629d96caebab34e656aca5967c71e72c18b,0x82c2d022bc660b2b99054898f40aa30287784b9d296ecb764ac332ce5b05c395a4edddc4036765b29589d763,0x36792ec316a73c6ce,0xd9d191c79f3ce9edc5c25bb,0x6eccd5da4ecb6a3fc8281800ab195836c170cb6677157820a47e94f848db1125752312928ee460c2d05f2,0x317b194b5c14d878f,0xa408be137347ea460cd72bf1f9ce95dcd1db773c6eee9a66f9490fb9dc64447721211daaed48c500d9d9766eb3e31397f4bf3,0x13f19fd8fcf2dbc1ca79077aecab40b1753d84576f6b20ac43676c0a1de12e71dc1b102191713992f91742505586babb2d631acb465980e576b2d8227cedc66a1fd94e49a6ec7665,0x6eccd5da4ecb6a3fc82896e32b082896d1b60d4c5c2a71246d88aae148f0b417ca3b6ee7248ca2eb0b767b41b4200e6c6762880d989d3ba,0x56926a7773c624cc23ac1d535a5a18c51,0xcd65990b492f29be4be04f0,0x24f35a04d65b5362915e248691eeec95f9246af048468433018a34a01f98e4459c0a5,0x2daabacc7fa506cac776c76ddd66a2150923088128495f8fce74aeea6f6c6ee7772c52424ebc7dcee96333ba1da8ecb8f0b296cf8be1,0x169e5a1086965359616493ae9744b1cb7654ac1a9ad5da06122b1,0x2a11a53512d96e6a95944d74ee93b4777b72e8f0b90b434a929247713bc93b8574d089d3b3958352df35030665665d60895da5a54eee69ccb7a3d3269b42b0057e71cf,0x50709825a3c9608beb8859348056f52b59bc4a424012c4350948013a15d597463c86a434,0x526e583ab02b6e6949334ba275e8f0acf9df165eed4ef1952ae428ef2e1bb4c73c6122b1,0x8888b2f2e05974d74ee93b47793bc24dd686952524987c7713bc93b8574d089d3b3958325d69ad34a9ddcd3996f0972b01269b42b0057e6be2,0x18cb27ed6d65a95b35134872a10,0x527367ab918e0c44d382,0x2afe577abe07069399dfa46e30651a77ab155de8df1500da1c6fe21d10e2d6086c83496092288e244e6f4529d84b192,0x488cb7421b077dde8a1462bb156d10834239a7d8f9b2c1,0x488cdb74e827692cad7a6a8d5454296883e6a00cffc80421927e88a244e77bb7c5aa41a6639b15d8aab59,0x368957c37c443ac325ababbd5fc2481c1a4e52649533aec6f52be825,0x523437c566389c88482a40dbbe5df13506dd368e3271dc8c1cf06954621ac43bda92acbe40495eaed768a6a934c29532e3628cb8a950c395f54e0c5602ae,0x45765dc2792e016feb905102ea259811a510ca5eedadb5960477c77f26bbb63155873192,0x22ba3ead624226a1a94bc9f4f4b76d,0x115d1f56b1211350d4d8874a2488e31de65b03ae4fb11cc8e2db577e372a2f23c86de8e81b8765c9e131823271e48c1cf043794aaac43bedaa4c7362b47ba36cb59,0x211a2793bd49df2cc510d1156a6c14bb68321b6a3bf10e49ac8e3270,0x4f5e2c37030df159965b5abcb5eb12a1a50ca85e88ab5360a4d425c88ec1d70e787380c8,0x33621d28921b951c650f9f3871c92023991c474022a6da84197daeff0860d78446dba6d5b68e3d12bc8f94f04da01633579a12b10efeb45cb5020e10377eb2c5df4dea6a934c16b33946965d4a3a06c562a45de950ca5372cb957d4be1,0xb6292d08573f5a93a3004539734ee5abf8185a828c6edc621b3e90dc5c49fb8ddce518ae48d4fd3155852432,0x27ea5256061be56818ee5d69af447423920d25948013ff2011e02b575a9894e409670404caaa54ed2dbb7cb898e6c57,0xa5815cf813b39cd3048e246,0x693d2824b02b9d5a2ae3227c6f904adc3,0x1499a5948e88ec1bc84146b4f0349b15fe6989ea58e11f923437c123bc1070238048dbc0a5cd73c497a4a12491834294768b4e57b9e1d636b194aca4ab2f901376b94cd62e56ac5367e32b80f2075a55b296d18bea5f10c269382ae,0x5994edaac34ad43ba0c8,0xb4c4784263341ddc66e63c06b5c6ae3f9770ac7b4c24c2d2d69633f069b2e70e0465ab1d34f,0x9df0f0a4e5ac91e12b22d808e65dc9a2d68e66786d17fa9c84e3d641a6a0f31e734d186a48d699bc1e5cd1bb9ca5dbd2048fe,0x8469e0f58f1a6cb9e32d58e,0x33c4ac91e9eb22d808e65dc9a2d68e667d24f034d351e734d1e1320578403c25d00d47834b9a78781995acb89962be2,0x138993824c67f69dcb568e2271916b36f86c4bbe3bb2594b489ea58e11f9b7b4a3ac34b6075ca2c8f4464c3813a68e9b6008e84721e1bc2874022b69abc265cd1d99e1d637032c538bbc809962c73,0x5a623c233d5dc66e63c06984986356d2d9c887013c29e0,0x13ce1ec9b947a79db564c772dc1a572779e18d731e483a5ad7367696b14a2ee3ae,0x27ab4ba8e85b952d69db5db8a9d67d572d2c07674aeb1d55b49e000b8edbc36b28c59083b1557f23ae0642fb46f22b3058bc2d962f059734f0f0331776570d46957773a57b4a2d19396,0x54824456da28dd4913c53f48e112c31d63f1da3cea47513af160813577463d2da98eac68a27b0967045a9,0x3274339d1308ba43f,0x35666da5a2278a7cd1c24e2eeab25f788370db83193787b1e2962b75,0x14ecac5a4ae47622ebbd5bd0dc84b0d55a5c71d76572faa3291d62d4960813411a4f09a1421a9df,0x630657d77aa46c6fe2305ba5138442dba4ef3c49bd14a9696475d95cbea,0x689d71d6dd2d6232621db44c60e95520678999b98acc231be8df1e228092bd4aaa564d7969852a632f2e2a594f197d5383,0x9ab6d0e47658b05453b2384,0xad9a5c64f2b48330a89b656,0x2f15500a8493a09d81d10e81b693c5,0xcd25e2c5f30284b305680cf69bb2dc8f645d5ba4d858ec673,0x412435f78bbc4417238478c37a1a6b4a98cbcb8a404bd46340e718262ae]
def reason7 : Array Nat := #[0x368f0068160f011f53f19fd0e1c70db158e994535562ee58b0eda76f16a8ad019cd3770cb339402a1862d31646bebbd78c8ab9e292b308d0466565361612d656404c68,0x5e211796e1b706326f1a6f44d86b2b1d7,0x33c548e45e5b683a06e1caf2954f1b78a59426c3202,0x29d978c2c588ecef592b8ee1bd04f2bba464a32f690a5433057d4a21,0x470938b3afd8c5e3adc8277cb325a92b308b0414206c5650fa86a8960cd5f80b405680b578e34d47382ae78a11b6962c681acb04e544f0eb2852a64e31d7a545dce546ca5,0xa150fd4a4a5a9a859402a142230a7dbda9678ee47dcbe54988f9b57f030b725b0ad696bc440171b6d278ade79545dd5a5b271,0x650451b93025910a6440415206d04ecaf78fa4923b448095cb170350de7bbb11b92471832d3a024af602a95551c090f53668a4b880eb4ab15932c58aec56,0x15b75952aaa6bf43335b1a6e8474328ad419e2b46b5837dad43a66b4c6ae3f9770bba0adc17ad1463bb1a0ce638405d2fccb4e1c0,0x4f387a51e4b728f58dafbb75d959074b493a52cd1c83a0123370e89d2cc1d20d3eb2cdbe8c9bc8455cf2014fb7b6e6b2b2a58cf1da75361930d1c090f2a1bbbd2ad8acc38,0xadbaca955535fa199ad8d3763bc6ad08e8658fe0ad419e2b43b79af474c2b706d0364edc76d3b85dc038011a8cb37125642ae3fe9fedaf2d39696b3f18d0c5a,0x27ac6d5b20cf387a5431a46a9668e2,0x48beafa577abed5c734a,0x48bedeb5a45a4635651c28dc9812c0f255a8d2d46f8f2410f8e0056a0b648da14a3b448095cb69c8ee919966caa9a61394bb7b0fad214b2040d2ad9822b2158b2c5826bea,0x2dcaac9cac87927a596bb20d8d14b34710e8048c1a2,0x35936e4ab796a6de2568ab8c7720cd5f82b0959837c793d139b5691b8c193c25983a4acb36fa326f211ce0ab9e4d2d47913c8c90e48014fbc7a5654b1bbc34e9870f0eaa04aa2eeb470950ddde951773,98897587,0x344a75cda48a2e9569e519389ace60ab9398d26494a178b37485b26b6f3ca8c872b5395dd65d9fac729e4ce15878bb3,0x2e64730c97de5559895dd65d9fb779,0x137e1bc4dfcd85162b59a3a369339ac700c4348417f3450880d13627566588d2604afce1576619b,0x18cd0cd5bce9cb6c2d239acf597bbcaece3a3693,0x66b2cdd5a49846894e16218098cc41771160a3ac9195326f3b5c29592b59ddc6ada135979e4cf28c4261f28c135c2d009b,0x51d75321f9ac918e2cfc,0x144322bd11452a9501cc30362c26b85669add665,0x1457d66990581b0040b09bf73992e8472de61696ace3cb991e2f14b98cb92cb49eacdc6e490e4612115df2b3177bc0e33f6792c92903b1118793cb,0x1bbeb988ba13ccb4b8ca51d6453798da5a738972490d23de5d4aca4f566e3733c32115df2b311e2bbde0719fb3c9903b1118793cb,0x5cd0e628bd8144c56f2f1984e95e6492117cd671e5d4acacdcf0c8c377c6f3d5ff0393cd8f033f26fcc3c5d9bca656abf3,0x14d910e975aa85b94ac79bf8b3eb4c8fb5135441bbf12ae79d59fa5c1002b3cd2595248222db3ba,0xa2687db382a20c7382d97376c98c257451841f45cd1bd159e8b74baaefe4a4,0xadfd71ef348ea3cd6d34be835456817c243b,0x11f449adbd0da68c192929755a18c930699fcf3662845b8252be9,0x24a70ac4579cad395ad21c1a2f8e111fdb74652c917ad1b54a5d2c7b9e7c5bab453878ba460cdc26af,0x4914e565ac5684976f3894ecf3e5d9646,0x15a446c963cdfcb48b6b885c97161a12293869b48e75e009564aaa39a23e97759fa5c49aa548be1,0x53517376c9a69538688fa5d8c257451841f45cd1bd177f79d0fb4d46c1b21f36089501648cf10005154b9acf45ba5d5267,0x47da9409df89944c015579d8a49e6ef39094afa57c42a5,0xca0dac916665c4b3a7a369a95252f19fd3d0628306a5db208,0x8aa9ac91ba417cbba2ca5ea2e32ea4d50be1,0xb2ee8d35a1b0fca0d94e43b79f4b45bd12ce6943142d37192,0x160f96ca8922b16ca457a4d63fb,0xa0a2ebeda28b31f4a59d34e8f6482eb4ad01155329d8a169b201afa2307755,0x19d5b2e885e7d2,0x19d5b31c85e7d79e9d0f9e853d27a0cb39aa4d28b4dc7c4dc2605,0x13114d25b5d6265945e045146a979ec6a881f2836b24f422cccb83550519832f3f7a19bdde791f6b4d4bb6b4c2a5,0x2f3b1f20a4451ef44,0x18d92d2166f72a4db25c828d2bf248912297b3a321736a5b451c9253d2ea3b854ea21b5727a84bb9e7cbb6b451c4,0x138345f1c2230b93d3d18474f4548bd5be97b28e974cf518f73cf8b7568a3893ba,0x48287b1ab452f0d5c8238c00c2c5895a76c13550e56bcd961470061c706a46153a90d5748c3bd1c474f45248d2f63d21e160ad2fe7a8c671b4d2fab453ba,0x24ad443a219168b49b2626cd67f2878b1b4887d86a260c1aa0d4ebe1,0x16cc56a6923655b262704878f491f4b64db052e98b748225855a8,0x4deae118cfc94861359e63db19e2dd5a6,0x8c2e4f51be411a68933169c961ca0892648c2428a85e94c7c7a5d5d5e901836c8348acb01697a2b60a56a2fd63dc5bab4d267,0x19b9a5ca57e9b642758fe377475a5d46ae98031e56e2b455c4ce36528780616038a4845b9802be9,0xae056feb8e249a9c47ff5a4185b1f1e96d26ad4d24633a4a50a710f9e9b28e21736a4308da62245d78296f4cababd21e8974c974b14303b387,0x14ba92350fb3a9,0x6ced1aa907a9c082440f,0x296f246a1e104169d,0x4fdc8604cab0d9ea0a7ca60bd450ba7ed1583d3d0c72da8e19fbc1f05d001f1bde5b8f4e2110a4697b2cba5d47723ee54e3914b6dab91f622210016ae4030eacba67a95a1653da798a00596274bb703a297,0x9440fce7e33f7a18de9f56b9652089b5f4a3966560d9751c337e83e0ba003f96720bd82a82da5fcf5241b2085f14602938291,0x8ab1ac9165663da7d0b4cb5,0x4f3a7b8375b20a7a767b00746b5aab1e23db4bba5ad2d541651645a5167,0x22ac6b25a7d0c71653f95d99ab22d876d33292eb4a396920ae3fcf55222105079d2897aa3d4d504c35a5e0d4e5b248d9403d48deef4e76b4ee0474291a5e9bf63ed1e2201875a3c33d4b4f4bb703b3ba,0x630edaa22037aece2cca96646ad972b1865c478905a821,0x22aa6b220a081eb7a95acf42520484,0x27e33f293dd2fc9794cc5a82b566a8,0x93dd2fc9794c95174fca7e3b502176b56b8eaa23d667aed2667f9be598a0d9659b0765051f6ba649a97582b64184f5a41b3d5ad346de8c32dc,0x23fd6f83746d22cc58ba17acbd13d321f329deb4d227ac206deaef5637bbd3a2e6ed67a247d83ab2e9b4f4bb42532ea,0x14d92996d4325d59f52e2d323ed44d0c264d53d6975496461489b,0x15330fc2ab2a63532a5d09069c34e1223d11c8857ae36b87ed3908e751d0957473acfda84950be7aafc975eb74b893531be7ad782,0x32ddad625c6f0641d96f9a8183325d,0x52fc58504ed6b12f2994bc1b7d968f54baa61a842bab2e7af48016597841f88fc1beb4c2676b2e0def5ad7aeb59171f47767f4f425c215492ebd6cdfb1f696f47a48094bf652cf5a5db782,0x1bbec60c2d06212955e2058981f8dccee2f0f598c0f560ed48c7eb51de16d45649a5fb2127ac327906b0064192ea,0x13d8cd35ec02c46aa4f12d4f6a63548050a55788c0f9246b606f96b74f289ae0f8a63de2703d289b5230f0110083b5147d8806d289eb0c9e41b782,0x4ba07a807b3d8688134d7b05df63066a90b41886f115b18dccee2f0e432bc4e07ab076a463f5a8ef0b6a2617b05a97f3d6a5f30064192ea,0x14190c899026ed3749bb00102c47b152541ecf61c0f9246f0f789a6345cad48bb1647b0f2d453a063752fa4195aa,0x1216ba2dd02e8a742ba09d014c88eecf65af84426a9478579a80640692ec196c67,0x51fada94815d3a8d31726743d909152707405321ec7490,0x1a643a01ec6e7a,0x31cc7413a14d0b3b06d4c748e0d62e216acb4914de8bbfbd99b071d13545680876f65bc5319d7c22a5,0xba39d592b21dfc9adbd178cacabd9ef171c4,0xbac0778b571d383658f93da7b437a2f195958ebbd9ef152a3,0x5d1729db2303dcc9ef69755bd8eacb1e1,0x590ceafb34599ce9f1957b55e363074853578080ab6f699ecce82388000,0x5d1ceac953bdada86c603683da6f171c4,0xb82071546e1dc1d3e7b4f6c6e0cf023aef6b6a1cf098c1193a429b4004055b1483da5ec73a0,0xc721d42e9692fbb59edaf66a643d8da509ca,0xb95e5242f7,0x1752bdb9d42e967b786b838725fad93d9a9913d9,0x674739cab80fbae8292fa479296e9cbb97b85d1835c1c392fbb59edaf66755cf658531c4,0xb219d5f66806cd99e32af71ad934e67b2000,0xa6ed5b58134465cf862a03d4175d1257d1938e4dd3ecbb2ab08d4d500eaead248dcd6ea2b1869645de5cf5537b945ceb657437b1cad58531c4,0x4de366a94c51bdab749362f47c1d64c5564a3222cd20d963e4f6800af738dddd456317771a8cb9d7d4f728b9d6caf152b5,0x173445ede5ee620288cc12431837974b259c159ba994e9488826f132bcc8922484795d5e1a1042bacccdf9766f74a57cf6656b68c,0xbca1ec6c3c,0x93768f6e71ab0594dce4dcba3c4b7e3281b473a10e6720a5952d47392e9474092d1e40572a5022934655d59f5c85a1a8ef72029812903581550895da59f55b369db4e652af6396f0972b0126963931c18031cf,0x4018e1e002b9bdd592b2ab0b79e54f271670b279eeee6d61c3dd4944f76799cf66abb1cf,0x23076e6b61e5536a8243bde1cecde718534eaa6d1777bbb0e2b6778b,0xd12062f563446a6f6cac9e873c45e5b8355c22220aaac573d94b31df018f798ecd635ef0dea95931fa9635616f3caa2563271b9dbddd870f752519289eed5b4,0x363664a8e128dd19329b4f69ef44877bc4aca78f53667e3ddeb66f63,0xc5bd61ed08bbcbdeeb66f63,0x14881145c521098d7484234a6e1,0x1016b89ab6ab53636d1827b6e27,0xa2a288339b393c672a832b4ba108e93cd1d9ab7bdf64bef7e1b1379d7a030e09e36b299978e6f55cb6e59185bc6b68d8a74920253675a3c4a35eecbd17b1217979938235e49c5ebd32c21c1098da532aa7f214250d32493a00701348457e6000,0x165154eacd272438f9ce67b4f7f6f3c862f1d5b663546bc2131b490a1276422bf3,0xd9024b6724aa0d2ec9183ed13989c9362a3e51bb911c7c30971edcbe4bec7bb2d8fb87d43e81b486042f6f806f384f1b594ccbc737b62e4db393db6b630b78d6d3347a5e921c97b533635f21924e04bc256bd78da532a5eb53fb54d32493b211,0xaa2d52a41a6f92a4ef1ece453ea56a3b830b45ace64d525d0a420066b713cc53e53056ae40f0288cb83733de1eedaaa30d2bb684b1f188e3ee9ee82905fb3dc90d2fe2b6f2f7,0x153eb3fa9831a86223e06b72c653f8b130fc768f3a91d44ec52f7,0xdaae99ef7c5782c2c46e8e8,0xabc9a0aaf0585a9f94fb4c190fbe126fcf81,0x2af058622969763ed7c11229bc76ab264d33e7c0f817be4a12356265,0x6d58d61bc914ad1171eb7c33e15f06b8f97e8b7df04cfea68cbdaf234d09df5e41aa4c0667ac6219e2c1a,0x54f2a7e6d156959c8a6c8c19880c28bac5420c2d0fb1c3327ac61f0f17320c35454cf5bb20706e63503ee17bcf8c1253e25e60c218072f38d1d6e6b742a5,0x6d5608dade2bc161894e49925045de2ed722822c9934cf9f007fa9a321a908c8965a2207,0xcf4a43f36c,0x51ce6da2003e2644e40e9381b85f1412b7c43e1c7ca1817c1311e9a33e767ad6f67c9210,0x1573932a5f52f9568ab5af2640f5bd534a520cef,0xa41aa8e8b4455ce64a556491f6de3d9c928a60eb38c5bf21b17ba3524352ff6253111766b2e,0x52191b9aa32335896c36a3146dd1788c226f9f90fc67f1354985498ca7daa23e34a864847c63e2c7ccf828d5312881f1a8176a39a9a2c2fa694f994f9725adcb1958992f7,0xa41a372422980b7599af39e8bb2a094f2f8e5973e2c7caf828d5312881f1a8176a39a9a33e890dcc02b73211,0x13d88b12aa8e45ab42484922d498d9dab411a4ca97c9ccce5727663288ec46b1b647530191d1793,0x354748336062e2d4845a22191133e92e48c58c92240,0x27e33faa43e372c4a7c08afce0ebd7adf5a99922c4b3f2137d1848bc4679090c90316,0x520c8c85a5c6e48494d345e23089be4ce021be49be88898f58c859ab1b75943e45894f81a692cbad0623c,0x288645a2cba3549066c0c6e4844d4cb57a224b932f9b572bb29a4c15,0x6a8d462679d6fe8bcc2fa695510845543,0xa3985daf937c0c5a5ef8c15,0x5f26f94176a5b651061ab5737908286da7cb3e562eb1aa5d6104081ef90095be3c908f8c7c58f987ca3277c1481ef28cf55e64f9a4535be,0xcdcaa8488544f9d5ed6201f2acde06f2b25f12db018dc2a6c907d6ec81d3021f2b74e9a8abbb5812f0976f977c1311ef2921a8daaf2a4255ba,0x84dc7b01f7]
def reason8 : Array Nat := #[0x949f04088944322b921e909,0x4824b8e544109120a420a1e3e69758dd75bdbe62b86c2f9d7489481f5c2a6a57040f64c325f92f49780250098019f2ec4a981de511a72155e55e5ab80c0a,0x28fc4832a0a2dae40482908a602f9b7ccacb9f311aa17a84f580a40fae104d69a96b025e12edf2ecdf903cf89795796,0x905aab2f855a22cdd68ab0747c3e0db31790459dadcba36b667f23cf0743e6a6b33959a96b4c10d71c5dad1fae35ace7dd5c4,0x68f68b6596463c7e0f9d47be0ea5face5625b0e8a576ac3b11315835821ae357151a721504431965ef5c4,0x24ccb5c5145616649,0x36ac6b0de48a5688b8f5aca1f3e23847c3e7a31e3f07cede430752fd16fb395875821ae35ace7dd5c4,0x9aaad72e488d8b7f5658b909f62c9af343f01f7b7569b045bbccdac29ae0777d0351c7f6b1b982cc124ba18aae3487a7c52f6914af29777796,0x1b5b9376d6c8b35a2ac1e6ea3d256c4d29a0725a66a0bb5a3f47a9c49059a2aa6567f097180c3e667ab3bd9cb37e60d519ee603f0,0x49be8c245e233168f79b3f21f8cfe76b9915340d8968f792e107ea9663e265088965d7847d12de985a4836774a4092c29f7d0cbe99de327672b0658115c96a73e718936b3979d721898f7c,0x2e48206a1dc90edd76ea30b5ba4da4ae0c6ced5a08d26512fc97a44825e00dc610fa324b0a7df435c96a70bfeb8d3dc97b48a57953db,0x47ecd844a0d3645515ca3701229bc76af416b2e04688e82b4cc1904f3f497db06a7e7180,0x1b5dca09264954aa8913c89cfa56d6ce42f3d2796d030b1b3e362a6e2f66f3b4da2c15ae8ad235003ccfdab973be3255e72b7ac6d62ccc1eb752e1,0x6c70de84a724c92a23e56c1c6485515cc7d34646f3edabb57a088f153664741b84ad33f7616367d7b28e79f9d36ad7435003ccfda5835cb67ad6f67c9210,0x36bd3b89dca4607153889c5c6c4954a1e9d72d7921a6328f7def9551901c82eb4b308,0x8f7ed7b3ab3b89dc8e2a71138b95e011e3627be95b1f511933f0cf04da175d61f2f491a85c2228cc21f4efa6617b67d7b34da2b68d4004c0249fccbfaf41210,0x158bac1d1f13fa8c7114d6af7394b18e2470e3869d3be9183525da66dca16048f77be48c6d7c80214d91547e0363,0x6d8445d5c823e04716c1bcd0a09f55390bcf49e5b31188678d37e7e0b30a6f30223ad6b795e97ced807d42e8d3700920f292e8ad99f4cf67d4b6817b34db2b70d42f433ad7d22f32b7b6bf62ccc1eb742a5,0x3638517284e2f418b,0x6c5eaaa1c657287f0bad49d5364914e38686db1995058d1b4cebdf583bc595538076c3ae1d383622e05b07d5b6b5b415cd651c646f3a5822b8db14ad33fb9f2db125661129852f2820921204648465086aa93cb549a3d18868d5b0c270c08,0x5554b3eb4cdb1af3e91d1c657287aabad9f6536245eb2a93c0e9dba693aa6cc8649156309154ffa7fafad1dc8362f455cd2b74feef234d09423549812b0d,0x8da0e907403a735892b36c73addac4ab31b1542aeb48117a42b8d145f5d3ec6e930fd87522f5954c0874edd355dcfaef46fad1dc8362f455cd9fdcffe508c09,0x96346d33af1fc2eb550b16da0028462ce4144aa0b752889324a5db0531eb26bd287f8778b8f8cf8eb84b63a71b103600f11702d83eadb5ada06cfd73594720abced368b08582b5d0424ad33fbbc8cf8579410490902324231886f2c9e5aa4d1e64bdb0d7b02a5,0x2ab61eaaeb454448a,0x13d10e65c7536a6f1bec5572b286eb2c99ba4c89942b0e91c71679e88f5245f22b8cfb74e4334a191504027fd3fd07ebec2f4a3ae8b85e9a7ff1886f2b02677cb0d,0x47327a29b5378d278c619df517d42b43d,0x149e0e668047b36bb31868bea0eb639f2e9c275bb58980cab2fb393c5e8af2b7a81ea4ffa4617a71b4d0041ff30a0874bed87f3026d2b02580b1b3,0xa5506c5726b639f1a9c2061301de05f68fb1bcaac9a9b03d4bccdea27fc3506d2c8aa366571291d145f657a51d70b5e2e17a65ebaf2a7b7304,0x2af6577abf89e518748b878c6ed6c89fd0aa9f482bc65fb0452703febd4d7227bc8288b32b1d584acb21d150a5ee40e,0x53955b64e2a732428109,0xa408afab80b36bed91fa917b643892b477a959545a687c3dd6f0d3643b41f4581483a2d056c2b4d7399a4c3190c3ed4f032d21f407cd96d172bd532ecadd3069f2c6beb6e3de9082cb45452d1,0x4450d060edbed98a32eba0028804e63ad4a059e84041e20cf85282596c52b60d40ab93f99f2c6beb6e04e62610e8a852f7,0x52803ed9c13ed5a18c517d6536632223e2b8db164613e5959844a35f2fb8d83699aa4138,0x223ebcfb68e464b4d1c60e20f1b19b281ca166052786e9a4e926494555d4facacd7a37dd0f887c2fb96068ee076d5d2ae8bee186240ac1232ef0476c4bd00f7a420b915c82cbd65b2d1,0x2da61a815714d91832be95a6617300043c8454cedd0,0x12834a166043507dd500cf1b2786e98e21b4722a8d99028dc257129188f94d812b7de299dba03b81db57485af5d17dc60930476c49852f2af593f87be2cbd65b2d1,0xa9a4abb4e297fa9a1ba6d1e,0x15bfbeec74efbe5c03ef5f7044e,0x36c8712245eb477a98b4d0fa80918330097c6394fbf7dbb34a618fb53c0cb499763e80f9b2d87bcb588b95eaa60d5c89084da081c2a5,0x11d4bef1e805699182f29775211,0x2ab89868fe4f175d38cd9b84c02a6c90a04adf8318462937064f03b806c3f023271c3341973c52b1ca7dfb1785721aa07848cf049823bd03df081c2a5,0x595837093ac59e2ec9ca,0x138b8d89efa56c7d41c44e2b6bdb5e1f865b04519873f0e2ccf428e445a6809355540c64c7d67d19e09b84da175d8e33f0985f7ad1efceaef5530690d56de7f1210,0x15d28408f8c355542c59eebe7d07d5c599e84a8b547ca01e82c6148a0f7c756b594a20ef23d920b987d17d42b43dad28438f8f6ca98349d636abca94e5eb22d2f7c6f08361b2ec338b4460e3873c13709abcc9f2d3,0xace174918d6ef4c346d2fb759cb230eb5285b8a8aa97815d55dfbe2a8ba3974825eba2e92c8485c6969c6fc51dd8ebaba2fc48b4b785b2f1688e1c5b046a6e1327956c52c28e92fb545f84c2fbd6d750dcac6c97c4841aa02a5,0xd9cd6811894ae0dd43f4b04557aa8d55c2a1,0x63b94844ad2a4d516a992463f1d60ab030fa8dcd22e4612265759f8d23048a0da65ed2ff6f5368a2e2370,0x13f62a4d516a9520d37ca621282490903d1c6bc0155329df908e18b4b78ddacda6582d759b44a6c95fcb3492247a7e355025d730fa60483b04b6cb9fd572e8037258f99cc810ec6500ccbdebae079,0x1b66cd36b4e55c7e4b1465394056f1cb98922fc66f54bae9818252b54fea4692fb,0x680c82d65c2b14a296ce91ac602b96c6591449e5964bd9,0x3180185b5a53ee4916a64d9904473393b4c31f6ebbb908b1458a0c3e,0x25b91f6098cc035d85a498029c82b1040b69ee8b729,0x13c0b34a61877d3c548c105e822,0x4c054e459432cc5611be7e72c79f9a3e90c0b675f98dab6d3532e3665c508715bc4776837e5c851f955d99832f668034d0,0x1a72ca1187f1abc131808a094e465992119655da0123f3df957af,0x19b7ac4d9664915388d4c560079,0xdb353d91bb9a6980a9c928965aca299660247e8c6a87f81817dbd2465917277e8538df952047e330be6234d0,0x32604b62cbaeca85a96d51865b8ca77e436994d92bf96692448f44227e3467df7d4e20944bfe602353,0x58ba8e39a6d69cab8fd37e949d65394056f1cb98922fc6aa04bae61f4c09076096d973fa91a46d010ec6502731300332f7,0x4b2f4085684c31f6f3db8c837058a4c50,0x13c0980169277d3c5a78d2dc96c,0x9639814b401fd534d556aa35540906f62fd6aa45ec167f1891d53698908da5916b2a6628448654574dfaa94b90a3f512649591c8d3806d145403fd39abb2354aedd389648c6b97fd760919284,0x13d3cedada0631b573790772fd5a571245a993c415d1e52f64c1536fbeddfa80d90693f4850f5d998657526154cb08704127b6dab628afcd8a11b3,0x29e3946c6ecf1719b1021a58c0528a,0xa7b0926df4a69c9dd530a8b5489520a2d7b3b689639814fd99862c9c908da598a48c18cb2f7654d771830b2e,0x4f4e3ce4b2ca20ae6af3578379a7886eb6b6dec91d06dabc9b1768b22801c90b485700c07ed574dfb0dab98a088965cb1e7ebc851fa9278a2a3f4a408fc69128d52bb72305ecd0065fec18,0xa1692d92882b9c8c24232da9458905681171,0xa16a5b5546b1dd34ed385160475eceda2fdc6164c446a145497b4bfebb8c18,0x2777a02b345986b28b69539c558fdd8ba904071cfdb593b6966295dc5972c79faefd27e3538a5fec18,0x1249ae387fe1817dbcf5da396d1a2f242e8ba49193d46946a77277ef04adfa8fc68db48ce8034d0,0x1148b8edbae0ab5dbdb4cabafdfa735765f7d4e8,0xcc552c8b492b9890568118955b8e2c71278d4f4a78cf1719b2821211fc0ab5aa45edaf60da30512ede7db7b511cded29c14e6a03cffebb11b2,0x13df1f34818ab43e0942a696b88204b74a33c385919b75eb8291dbdacc4e4613ff,0x6daab3f8c4aaa2f629621c496753d2fe2484db51fc3548bdb23f12237b06d1828976f22d98a157af683655df53829cd40759231ae7ff1b2,0x64ee1007ec88115732192b053a13d91bb91b898965d28a,0x56f448c7f14a41f8d30c6ebdb4e9d0c08,0x12a44c552c572897be0813d29e3,0x28fc4820e61c737ae6a4ae39212ab824992453d89dd7f32c9dfcb8272c75b51fc8b1e7f1dedaf6f40911cded24f0fd27e346da6232ff,0xa424408ab990c9e24ac14e8aa3c66cc0528a,0x64a82cd7cd14330409092b21579879234adf302a372bc63f31f8ed412da,0x24125441081800b8e2123fa704efe88db48cd64edd79f6d0269d0bc6,0x147e3e6920a2d36aab106da8b28b690b3704c502a738ab1fd4b2e9cfb75eb0840f1c73f9d76f6d311cd7758842b6069831dfa540797b46d6b7cc18,0x171fc8cd78c82896e3e902572ff,0x120a4a259194bcb69539dfd95a96e88e3ad9b6d78ba27b25915437f5a371c8a0ab5dbdee2dacfdfa71bf5233f4e69024ee2f5f301,0x2b8ebdc8e61c72fa497f924d3d8c5d,0xdb5dc7ec8aa738e391c6feec13bfb5fd8de14825eba2d12c88d2bfad1b8e45bdc5b59fbf4e37ea467dfa57af,0xd3a9ad28534b22cba51078d8cd9868c0423f94148c6db044f1f74eddfde4617e357527ff301,0x18ed55d90a69835a5d34cb356636e5da725875bf15932ccb3aff08bace7da31231a7488eab088d49cc05ec7dc1301e9ceddfdf40797b46be43b3db,0xa92146ea4922cb7c98bb3de6f09fa6f74774c144baef1f1684b24770fef3b93991654a9c019084a799fe2220ab4acbab27397629b0fadb044f0bdcc383fafef230bf198bc1aa919be924353f48dadeb25ef301,0x53d84576fa56fd8bb2c82c9b0751c73a82cebfca2d34047f8c8c6db03ee9db87f5fdf30caea2fe243b3db,0x159bad15688416aacac1d2d683c9791074dc126d585a9f6982cedad6b2a2ba6b571d40e9d964a6590a04ae9bf2a658dcc1444ac1992eb6b5a2f37596e8d40aba08c096c9698a2d3a92cbfce9d96d9,0x283c4b5acb25e540bbcd0ec2f792dda76c621a351709f8502af776d9,0x132546c5bfb23a6c8acb28173ec58bb74a7d77a37fac63e31c3b0bde4d6e2e13f0a0553b2db2bc5,0x29324a5db0631e9411d80d49fe8dad1db5efa5bb4dda76c5c2f7b40a7d5d38ad7f2ff,0x31b048fad99bb944d2b88895674b385a98e4c71b5de644a4ed8b818c0535ede4a85607fbb101278399155bfd8dc97bc8b83066814c0faedde9ad7f2ff,0x1bc92ca1572603a069f1928e9424993fe2f50563a063fde6baff48b830268156d9,0xc758b06b494b5dce47d23e66c1ac1d5b13e92e223e11ef6be20b0d8d6472869a5120c53eff98c895c4444514a76def459b4dcae4b3b5fe77bb91a8aa8550fa46353196450bd9,0x4b073497d52d26712455b8d0da59503872ce3feaa9840957023e2d7c363591ca1a6944487fcca9af3c22228a53b4ffcd7b68c32e2f7a2cda6e502af773fba66cf92450bd9,0x9409acb25462048d8556bc56d2392071a91f243b75d8b8b2e9ae8635baa4096e945c2b8291dbdacc4c6a002319006041feffb14fbfe58335c97f9c67981ec06aedcfe699b3ff,0xb4a1c5d558,0x1707caea430ffd934b194d5080c24f2402760dab94cb1f074e36059557805337bfaec46c9a3d2f4,0x2be969cb0087a0350,0x1181b61c8554047ff36d64cf1876d5dcfd8f83a768f0d825e8fff90c3ff56555e014cdefc91971c,0x506a84421fadf6db6494519288252e2db16d324015a2fe52a8c614a77494cfc8eedb4c569de33a63c44c5059d3b945929b,0x29b5547d1406208401fdd8f568353c684122d6fa83d41adb6c928a848f3c61533e490a5e10e99fc0fc628c005ffa999a0753bc248c64af0b6c5b5d1ce4cba61af004ab25551cc6032b818439e964cd2161d478846d2eeb6e4712b40be1094b8baec6d2c,0xa6bebc6e914d2d78919e5370d082cd3997c0b6eb4a5a5030168b31964312c2a7812742d614b,0x2de8245c00e3246a6,0x5c509c1249b53409072b93b1b79f6e494516a7de7475b66cbdb429974ca8d9c852d5a4cb250844093e10e24f009901810a0844011ff929963e486179823d,0xd03d190b4ba0826ce52248b6f40fa1b271928bf1aa07d626135312a82d614b,0x19468c01c831a66f727890b74f1af2497dcd23e872137be4f6dac18d00e251cbe1a654bd63676a924f203200c182802bff238ad5068f31f24312f4,0x16d3b8b1a41318b6ec8609163fb,0x286971a0c6ac7d4f10541ca6bc925f8045b798cb1b3275b1317c319f2a250e81560a20178c201b300769034798cf318b6ec86052423d593c00af82000,0xa69535f5e2462d202bc6d95af3361d8962fb018b616f8030168b48625855e5,0xaa686208401fda09252c83541b254a53aa8b54953cc5ef400510a6563853bfa0890bc6cc261,0x40155e772900aa382d8517db70c87e000,0x154926566c94501abb69e3844a693653cc7f682417bca7201900b1864a3af852bc,0x29a050d19e8926deda3336363844a695549862f49f717bb38463e04163f2b652460c5806c5e69ea35d04536aadc36e06d08c323ce43f41546146ce0946d5d5ba014de11a6d11e575218be25f0e477299be131f263227d,0x28bc6cdd7aadc55e8,0x48e6db519a3a4da569fb9a9cafa01e0afa32d5a05f4d854fb5f01aa0bf39611cae6f75e5,0x286418bb70c88536b67b8bed9d519d253055ebd554fa32a0a8606db824911d45069f79d1ca6e3064a2,0x2996b70bedd4f935124a37ba38444d4ad477094c4a59364eeee622f7808ce8e3070108c9a7453a41bd340c97e01cde195d30c446b4ccb6fdf16f832996a85f098f8bcc,0x405e308051404a95ec73,0x1732c8edb4498d8e1460e6f94ba9d10facd416e1095a9b26c83fb904b7858d2c508d248222d1415,0x28bc6cd57aadc55e8,0x2d2b9a99044f6230b1624b6602ad5495b9cae38148c2a5c97db2f2806c135418f8c1a5e64b0abca14c,0x2d27af5516c7fc85eaf5d7a24f4d82618306a33b1d1,0x21464cdc6c55092bf8d34c6e384157253405dff8d50,0x5548e33618306954b2f5097daa425649d]
def reason9 : Array Nat := #[0x15d10c220291841fdc825bc2c1a60148222d048b,0x14160c2e030c6580cca5aebd01663e31a58044a2,0x8c02876a0f2a089b9c0e828a9f1252636c9a940467e8744bb184406e034c651ae4065a36c699e7d05a97d20c0eb2fa48072095f40bda026de11495b7ef8b7c1,0x1796b4a1b38ce047059c91a721e,0x8b05ac764837d9bc4dfa32d3381850a332942155aaaae501d91ddb8ef8cd2958ac648d4c14badc34219f9385,0x325367e33aec85385,0x315f202b375696612a25407ed253b26844e1279462030f14649b009b,0xcf306549419df936270d3b2,0x194fb6392b09324a09d1ce807452945b906542c1,0x24d894fb65a798b9f811408591e2f26d50fedb4f6e58c1c081e5b29447390aa80901e17bc076476d14b71b4219f8c73624b11a70abf39f9922c87e27d,0x5d2630b3320bdd790f2d9b535a1a28c4e67e3119888bf3b49c700c3c54b,0x52988717312340f49696a7c53dc9b13cca205a5e47b5ee194a4a09215ed493a4863072c90b1c092dcd1a6a7b0a3a4bf023473d01203cffcbe3b542776d08639cdf98533f3,0x34f9574c8ec9974cf7330236b79417,0x34fa30c49e51cecd9,0x9be5add3ca396da9ca504d7,0xa2f1cce94c46021c69ee7a807b40a2dcd27d3d88b112431a62485062bdf5ebaf6df248843febe4337edcf554647b1fa63808747430569868e7,0x1b25104524e9218d998629f52b7aaa1ccce573179fbb665a971a66a553f5a5088644493365f2afd577abd6052b18813c5ce04d46b8fb0f9c7ca328170060604ac2f912af306134fc68a33f188ec466222f6a7e62f01778bb85da2ec012c071ff8d50,0x18c3b6a9042ca52be4a511ce42a,0xcfdcad36e8,0xc0ae4776e9b4e90fc81c27d,0x15d05065abb2ce4c54b2e47b5ee170a1fa34d23b6a853f8052c3c8c6a5b6752079,0xa9acd40a81931299d4e0281,0x26a095fcc79503351,0x15d05065ab298a965c8f567b1feaf8249c76835316c40c092102f01b0ac205d31a6f7d3f18cac4e966b0f234918d,0x153caa055d6a844860d4e80aca598f95ae0631b924a07326d2914966c97e05a42a8164770afd40e760d6e24d8d50912d3f25773bb684b4206a14ff614af197720a2,0x2ad42b85ba15a4ae9,0x5994823815cb3197082d819c8eeb7922521fd3f23496e94105a7481d417,0x26f927adb00fa88a768db3118cab8b4480230b0897d4bca63aa012795c54c86640d19be52265964c3c9ea90410506f7,0x1a7d142587acd1a069f5106361f81acd1abe2b7d9905406f946f7,0x336b693ca0484769f42e9a5e8bb3d26c14d9e7aa8288b335adaa13e7a8149018cb6a861e1a9add76ea,0xae09a4f27eaf8cdb67a4d8221187310b319d8dd208e3a2163,0x1be5a65a482b4160f16c54faa7c,0x50b36ec9b5b49d08e85d34bcf49a000d965a30bd83cc06,0x46a6927a9f2a1092931b81d0d566ab0397fe45d5a3cc3c8d24f54820828,0x124847e94f85c15a6266a5975ef6d3ae8631a82daf915dd044821b76c0ec29c57e81c36ae3070373530a42f98ffc991cf9e9f941692031958796eb5e4aee4dfa6f7,0x285a348ad265b4423af9d069c612416b4b54180b5020be49025cac3cb7704ad7acbb9,0x28999a34da531d5039879f447d75f5a0c9cc8ad608781ed7d257f5d715801e51cc41720806e67bcca581e5f322e70347fe4b39aa03e5170540a9febc0,0x303d81645d54cea709ea90448211ba8decc529f478a992cfdda976e881f5f322e70349670f945c018181934799d9416a7faf1c55b2dc1548aa000902a,0x54653bc18a9314166a114ccae2ef9c494a0c578532d20ab3025e23ac4f627adb01aecb8abe6b06a8ec000,0x2494a1da83d19d24198dae9d1796e25a4ce550c26a04f2b6158962fa4fdca363a2315,0x2869228abba63e9e78cea098a97443395131c063041be79e14166783a82279a51b41cb77aed265033518d0c003fa033,0x6bc48ce920d04d6926a09cb8829aa17ce,0x33972313540d40b49,0x145e5b8a088ba793f1192086ffc,94696765,0x1434914608c8474311ca989704582245d6ddf7d09cdaf3e6f75f6,0x66364d30228c69c82464a46a8910b119d0b1c11e08d0446c28c083748280584109ff917541831cefa0bcd5e720ba3a35f6,0x22fa6c2c1153f445169585897ca82d411a089037048be79e16a096ef5da4746650335,0x508e84f4d010bd2313ac434d07c63403daa7df3a9ec82e94b463532d1c28c1855e6f9049a32c64cd4c68158c4102a011733c29e0ea080d202e507ade13216165bae83b1c75da128abec335,0xa13d340ac8b78c7086b492c423d54007a881b2ed3fa6f976bab11252a0affca0fb7b9b7532992fd0724c2d2c63f31f418d7d1614913875c1fd,0x14811292382d8447ea4bd00349b,0x60942f9826412cf0b504a0e34a2a0cbb42510fb866a1fd,0x2869a78ce6ebc972eb70244283f27b652db7893b04d8b98d88946bdc5e791387a63ae,0x5090873acd32090985289501cc3036008,0x34fe8e5b5c51027753b89de858504f6478bc525832e490507d22e20aa7b5a59b393bb98e2c61a1043267eb24d88e8d390f1e0a09cffc8b9d411aa017ca0f2fda610335,0xa4b283e800652b6726391c16c25bc9630ce521933898788d346a2ee69362a882845cea92c0e22705f07dc3510f3879a07ec73,0xe049a2128100b35f2fa4c66228a1a6736bcf8c9cde8e511c0a438eb83fa019,0x1b2251927594684901c46aa4869,0x3812688411208cc5368514ca503179,0xcc89314d8b2534e560a6e559d611460a91832a5c14a73ae5159fdf3e4bf1e3be905f283d1b6a0ec71ecccbf6259dbcefa61fd,0x23152643968a612635195786d084b19371252f9ac2060cc15505d1c7825bff1036e518f1df542f97d1632b0b283a4b391892897677d4,0x1434d3c67375e4b97279a8d141f93db294960bbab6f415a2e76665fb2f3d7677d4,0xd062636d1044f5bd0cdac669d61e313cd468,0x1afc41190c06a0afbc162a00d6b159ce769344326c450805642ae6b53542fa038e3c72fd8f1b231b542ecedd57d3,0x9ef8fb731dc1cd23543e855,0x541ecc1a83b174eed37f82d3208bce77896c0ac90be49410550629f75f9,0x196416518ccd1060f27ae75059e,0x27be3edcc7707348d507b2b995ac825fb1de246c0b0,0xd0845647743b89dd99828914c0abf55deaf71be32b941f50762ecdfe0ba996965ce560b6494a7b2d0631b05ca80246a75932b3535f5595ac655fb5bcd2591831b1021910222c,0x16b00b8db9447f7fe1c7ce415e73e7287d666b31930b0a9802a1b5012814b4a5a3,0x1a0cb568fb67132701dda5b071138c8b5855c8043ff35e86c4bbe9bfc17db7d327124920a9ec47911908c5b76b33930b14d9fac0121908aa0bcffca844b96463183,0x35f88235bd50a659e94099e6bef06082cc5e53fb32b3535f569fc72538f355e8397d1632b0bd85341d918df4c5c81fd,0x3509a10d0618b4dcfa77c828b5a84a28fca957157cdabe0ac996459c,0x99e6a117ba6b52d26be614c04395ecae8bb39932690f1b6ea,0x9c7ce656e0481af00e415e73e717fe80678e,0x8ac913c8854492612a0705c9209dd0ee27763ead4217767cd50d57d4ad65695d9d064e64087,0x2af4b7b2d26835509a1099e6f74d6a3c6cc9521b06547e575577d37f832460e0c6b4c50fcc9e72e20aa0c37baa10d5065757e5774bb3,0x142999e56935f8584c17283741a6d85bd4b3d1a78335421aa150a,0x48c485fb7acdad9436432cf4a04cf35f7833b14ed7921a652c1862f29fd994ac620c505799654022e6d7cbe90d443ce17c069007683cc2f990b0b1852c07aa4b0397ed2319cc5f505c81fd,0x11a6b679a663c36c0319eec51f0,0x6e6518748a215a745030184524284436c4fb4ca60d36f78340da98f705168f1a1d85332d,0x59f8c6737800558b47068caccba9349f7,0xb678e0583bb7c465a0d601a5f152317c2017,0x9da4eca76a27045e473adbba4532527b52be,0x366ac1db56e3e12c7b7d1a040385528cb41b478a82e9474b2593b1832a5c1b139929b72589b8920473140c1aa0d0c869c08da98f64a20002ecc007051343c699ff97c88f14bb9a3d5f9619b0a639ebd8,0xafa4d7c350094c1bafaec29,0xdbec88504624927de65ce5193214ca2f37764d6cdea4871c56a83145a149a5af12e9c610706633ce0496e1925f945b84ba42c0eb0755a5d3a062b34418cd48764d31ed818bb3,0x66fb4533a5b692c8667a56cd539ca0c9462b53d46fcdc38bd124d3ee43f4150c3061630363e2f301b2dd3340df61b6a057643b16a5c96fcafdb712a1a4b35fa5430316003,0x16cf1c0b076d5b8f84b1edf468100e154a32d0711a88795ba71e225853baa1929b,0x6c794533a6b57a6f57328c3b9328c9379afdb451a2643faccb164d021078f74e046d382a83912405262a098c89f60deded8c6c1c20d0c7b997b542dfabe1,0x2683bec28862f44934fb8c3265d49a63e0366a1a18b,0xa3358972643362d2d179425a0826bebc6e91217b61e88f2ba34194de532308,0x2d361e31ca989746f9638e7ce0d6fa00e32818bc53737834366b6c7c8cac1d6e0080740496a09721c68cb41d1bd14af8f153b97d17d994dd7f04c218b,0x4384e4f341d90a8c84f11b3129d34e9a5725578dd0205768a10bc854cfc643316420f1ee1b4e0aa0ed7da91db7b66f2c8798c8e55bd0d2863dd438970bfe5f08002fb238aafe0f2c4c2003,0xc1d4e0d2cf697319a90ec9ab8012e436cb218e88e5096e4a60d7855e34f07798cc9c07155fc130c1ce0d17da996354256abe2,0x24f4991262647723d5a5286912c2ba3eb1f3cf9b324ac1528afb659ea4d362891c2814fb508256aa2499382b195b2315f1508630149c,0x27ab6d556506f891a76c45e53977ddb7848c48e77dc,0x16d50e81b7a7abaca315559b6f15190e7596307a96b4b55db4db5befa7de63d4a2bef028595ac65beddbcd404a042398f36fb85a2,0x9be9ae51fc397c700bde54b,0x27ab6d556506f891a,0x6748edc29c9c060fa9158c1c1f23c57dd8c547e2de1231,0x277f2f7c61e0fa77d6b99ec9b7acfc62aab36de358e658c1f8f612d61da8b625ab6fc83d89ba4777d86dab16afbe9f798f5f798ca29424711cebfb7dc,0x2a611dd52454b2a5b40693a2769761,0x27853be1e109d01cf24783d079b06969c5645a6a34e1a6d6498ce39f84036007900e807551bd8bcc2c610b05982b1f0,0x4f4e3cd9402036789761,0xcb5879b0693d61cb6b24c671cfc209b65680b2f25e52f41238408b5c1b33b16b75dcad1d2c70839a04bf25520e3465a0ff07983441446a2dd353a4c7a5dcbe2996d41aa1828e,0x829c56002e,0x63ec2e07729bf5db51e293533f18cac51,0x11b4a452060cfc653dbdc6a6927,0x303067e0db19594f3,0x1a091f663fcf559e9943a3e6d591a98b624f4ca7a1da8241470872dd09babfd5fd84342159953309694211ff931e8f15f759f9510628b00d7d8bb3,0x16b20da9dcec67a1147f22ca04e,0x2f551a9d69ebff0872088f3610d330844c67e1110840eb5089806bec841c1a20a31a62461192f7f7c869457e6a20c33,0x29de6e227866552c1,0x1840b508926d41271dd701b2cb462d175e7682b0845b442537068628b428b3cbf30c90dbc36e186b80c1452f49796d88804d2a12a02631a659e1d66974a8c52cd278b2b319818c0b996ac8564028e,0x162aa7ed23622e,0x28ec62c0deaa60a4451ba936c5508d225371db7a43f1bf8915b8643821b36d4f9f324ac1116a800a221cab6925c8ceca5145ca3277db2d4967c17508b7fe362904b7de918af8a335180,0x8d35b3ca731e236018cf762a865c7adf139a,0x2dd11dc4d9e2e878f,0x279c83edf80f4750d9dacaf0bf27802f7d449ba751122110fe3c2c67a864cb633418b,0x234e6cf5be2af4d371e383a1ad62b3417467c771367,0x27446ba0d9d7880c45e39380f78120701c5e4f747bb1e536f944aa24a98d4c1b7b4196ac8e8c48acbc3a01d281b20cd066543473c2d41598329b6b1e4667caf0bf27802f7c76e124df3953b2c6122493847b2f47642b6158035211cdef6f6accd63f08c6574a6c3174260f2b74c5262a06a84ad65cabf4a864cb663227e,0x29958e113d1682c1e68029ad9f82bc65faa49516a9b48a0dc86d2ca7b8f248522e1ff,0x4d453645492a2d536208,0x13df35d0e88c823e11eae6907403a4943a3e673505d8e56a9b0956d510fe3c2cfc16732b29e6bf3,0x6308a6c6538feea27096249c2507211ba410b6aa2bf29d99854486ce0eb044b2f006d08468a319d89c43f0eb56658b2c51c150fd47e5093245cb444fd08a6f6accd63f08c828b4a25cb510,0x69005a8414df8504b180,0x8ae89e35122edc74d01a43b]
def reason10 : Array Nat := #[0x4752da652fa9654b68fd47f13a09cd75c9d886ad8be97a4bca660bb676a33817a613355d5f08d997825a80e34e6a314663,0x162b5ddaa9c5fa3c017c6a246c7249c2687642b084c5f19a7350fa772fa25289cb95b319efc53b2,0x46ff08d122b6aa57811b,0x51d8c581bd2b7d48845a2253ff15a2ad751ba9196911b26e3c956800a19596c58cafa57c,0x9ef8f9ea4d3e1143d498a3752231611d837aa9858aa138dbdac110fdb543956d2464c8b494122524fa77f18308dc2758c91f20e216a901257995532c104f68abc64b8a70709bbf190e086cdb594f5db1b152c08fe8d4695f50f5f451aaa1cbe2632d29c4f4c255d9df8a75207915801d455c260,0x2db5bef83207649f7,0x2b375a5b4c968c3c11dfb5ae3f86832788ae8bb6e047fe4aeab1ed3067e4d3d96234d,0xb5f1a2d81a4033600788d35,0x15e10d982350a0850c65a13f7e398cb7a196350ea53c6484c2260,0x31cc68b6069afe0e91e3b4de3c41dc,0x58acd3e33630de1377c64e5c786fc53b2,0x2ae46f9b6f419b50d568ab7c8b5400510c64cd06493851381073ccb184f37b657558fbbac291a3d2171a6c28efc73196f44ad6a1cc65a53c6484c018b,0xc94d990b4b2f31be4be24f1,0x2b375a59aa2112b463315749ad31fc85334327014a016732b18a2be1,0x19e997a4876ca7,0x56965f1844c94da2466c63319c06f70a79774e02524be1,0x568cb3784a4a763063250a6c2a46d30a80a310be844be1,0x59047ab9a40e56a9b0956d50af127641c54b2a2d5253bf96317c6a246a8351124e154ded9ddb30072036d1b48296151084633ca5087e42f8f050887ea3f2852b47a42f0a394f5db162c49058ac6484f426184bc1e20d132fb7eaf86a0cc25,0x463084441aa0e930cb26a794990a60c5a21fadf54aaa5324a48ed45aa2caf0ccb9ca34ef90512e50953ce95c0c21cf4c566874a6e4bc59c5fa12d432236eb80b0088541e1b6d52e25dd6dc9e830257c4bb3,0xcd25b5e582952cd4c5602af,0xa80946ac595039774bad3b4856cc6aac8b7d,0x2b8a2d6d6056fcb8751059aefc2c3951da8e14aaa0150c4b045602af,0x34ef2731be693ea55b3bced215e490a0ac2ba1596786874a6e4bc59c5fa0dbae032cf2150786db56dc9e815d61574268f14bb97c5506,0x9b79c50bcc24a28b534830b1841ba8dd26f039c8158e5e39439449d9f6f5b6912dbf0966bf41b73015a3cd144c3df946d31a4999aeeeda04b22582eea5eb2142501276fc97da63daecc00732f,0x1669500cf1b08bbf34a6e1093cb158028c55e02e,0x13d636ae3670333968ae8f297b2bf34b5a95d1a691d9dd24f8d50afeb52da94cd162cb0cd7f12314fb4a6d1a817c,0xaa06beb2c62b59462b9cbbb,0x2c5d471e0a176c9ec93b9e2eddd5ff85a347ac0135195fd75e80b333bf24cb263cc15,0x27ac96b1cb4dd74591690ae01809ec1e6a7ae4ee78b1b55f9e058dab98a53e9adb19b8ce17fcaab3f7c14352d9a30b5628c2ce16521a9904ca6fca695b00df9265931e,0x31a5af9d069b6090b1ff2e349249ec20cae324fed1d1aaaa8a8552772c78da9a1456b60f30324fc8e18b4b5289290b6628c2ce1650b190d30be641329bf2d802c05429,0xb34a8075cc85923a205929b842209e7e8bb39f9c6000f22b0,0x53be10e819a779b823b81d3cd9e6cd7e6912ca6c31617c,0xad06f96e237fe457e41c1f31b95670ad8518ae73431a14cac608542ae0448b,0x5b732771cad008f6c78bb7757fe1751841fdc9d6fd35e0c15c72195d6001665016e06c15,0x2979715369cf163fba89df9e05897b2ba2bd2ded1b399295bc4773f785db146fd24901505057056d14a13cc62e0628e,0xad06f96e237fe457e41c1f31b95670af856cae73431a14cac608542ae0448b,0x1a0d38a9552caa5d9db547f278b,0x977d69660115f0024a0b40385f369e5223e86d346cca2a23d21db29c7d636a85eca52476d1e8e432b9887318166239ae051691eecccd82abba5d9d0544c2074,0x2b3f85f369ea78da68d9c0ce33650594a0fec7cb513bf38f8a058c3d668c2fe178c51bf4924282b82b68a509e631703,0x19a8dfaa04f31a53f32a06d4fb75684ef8c312795becc82a031a4999d37ea14074,0x303360abedc70d7eb,0x14bcb8b596497d28f91259503fb017544e18449096889f6182e2e2b853b69bf6ce8603015a3cd14a8a46917bf602,0x182804c29feca4922af697b63d3,0xa340f49440208df252994f8438d3dc9b33ccb4bad064655ee194c0c092102f760df1ede41d4670b1f9242c4761e328c10924648a03f977131c03d02a266b31e69cc861852bf2,0x54f2a81afa9859682a84185a1f63864d959fc5d679890c20890400a232e9ef4315d82def99b46e49281cc9b4d6e2d55186b7931f2d46ca392324501fcbb898e01e81500a299ad0a6430bf2,0x1b254b5e050d545f15a98028528,0x126e2301178e678e5b5b529887119121ba3870c7af7d7ad4e2490af6df248843fe6f7ccd92431a69b4b1f00ee129670b37c7eab33b73b23d8fd7ed98e0222f0b82c6a84b957debe1,0x126bd92edef53e94fa1b47d6aeb5d353ec64f2408b9335e63e6165a0c6359acc4a624c6a266f42b30a0222a2c28e,0x66d661b940d1691f890a32157adaa1338,0x1a8bcda51934f826e592d68330f3034912194136864d7d29fa4109ef60f061182d9205fb575661404460b17c628e,0x5f14def323a02900ed818c6b358257704,0x327f67a4a0571af8ab76241640f1a5,0x157a133d17e8bc464c906decb4931ea41a3721cc6a85ae2a2e647,0x148318f56931b9211d7cc99e8bf45e366a4fc4258675ae0c8f0cd86645d48214e5095c32dba722a6d14c705ea15366fd3f707982d8630c224817ed5dc4cd68534cc,0x5bdf30f9e9185098e088,0x64ff6065c6be2add9543,0x701c411aa858fa8b5518423a1700f672998bc3461a1302a6a486554323825f92f8976036867b74e454da298e0bd42a6cdfa7ee0f305b0c66275fb893942c14750a5860c2e,0x2def987cf48ad6569,0x1c071046bab7265db516aa30789992c3461a75c2651c8655437efb6b1574ab8c3c5e32f025b90d286250b2852c30,0x252894fb63adc9692193013dadcbf3,0x4654e5470047729f14f704e13689b11cb86abff01003d76e8db9482ed5068a337abccce1b73cc0d88d337a8b29c663828e,0x12945b90582e689c3483e1ad6e568a3385892c465f9ccdea2d31c,0xb9985be18186bb4518f8c025a0c57c0ec8e521687599c23f2964b3819bacdb473cf8188d3379ef821c0e733991dd4644fc27d,0x37f0722afc434010a86c1a058913e099baee218640e,0x16269cb8582d6faa75a9cc405295a5c57e79443b20398509b12949c3184885e42d21533859babd5473cf7ea2c261,0x1bf8535d9eae4586d024c5e6be0924a378292cde21fb4098413b286cc9011d53e024e50b09204897fe09d84eb4cc612d4647c627d,0x28e56e9b28e455705b748aaa1b640e86a4312e090c3,0x9bc8e0e2c03ed25419e46f4648312d7167be3df81089bc8c145e2325699517af8c5d65f4b8a990adf644a41098133d6478cf0,0x50965265482a2d5295f442421c92a0ddb5c5545c84b51a6ed5fc476ec052084c09bb1238916930897c4bda6b804c5af0dd7fe337e40e2f37173024640131,0x26f3285aa41516a94afa4582d9c950a069f5114eddb5c5545ea5f51a6ed5fc47eec05208570af957ef080158cabf7055e32f00def2dc86f3ff0de270316e04c6480cd966a30257ad516,0x1bf8535d9ea8e59f038ba480bc9,0xb74d056cb291515767ec81b941c38081d0df66cb3521b942c,0x36d7868b22e502f8a869cf9dba65ff5db35947dccad986d46d767236870d0b18b838e,0x37d7987aa122db6cb,0xcd46faea7d283d39231acb4,0x18cd941d4235073c5a78e51a283,0x5c62c8b4825460acac0c93f3184326aa224a43941b30e4085438c31f36e471c3898bd3e70c830164576090c1a58efe4aa1a154a20ae444a654d46d946c7b5d980bac0f33b99a8a42852c34,0x2d583d99e70f407463a01d206ceda16bbd4629c27898cdcc5ca1250511dd12650b294b83103a82f0e6c17b2b154342aa8dd82ae09335,0x68349835a5aaa6dab29155c0e287115cc1eb09861ceda38d99e2633651528288f689328594a5c1aa3341787360befe4caaa8de0c2677335,0x14a83341716ffc990c895ba733662095d459b826644b59426324099d328d7ad2375d9c8d882038e,0x2385bd21f369c256f284c6c5508a1aa83863e6dc8e3874964181aa9f60443a180d22b6e9d82285533ac1850b09295f1,0x51e43963d14daa066c625565b1832aa9aa2b15c4ae0bb3,0x1285d035aed4f95749ed59127b3,0x552e8f547743ad64cdd261cc895ba74562b82ece34122a,0x1a069f3548e50b521a8dd49ec626d20e568050ec55accf170e4081c2de9021d0ed644ca16e0d519a0badf61d523c6ed158d812c088743749873225c17dfca85533ac182f597ab82c,0xad8d6d30ee5b83ff133aa1648e31e088371d4d0a6810a084f,0x6790ddf599a87edf6855423c3bef8e2ff6e2c5e6e671c2a08cd52ac5832a82e0c58a64a3bf9b1fae10c70b83cf1e49560c,0xadbd374ad9a7adfd5338152a5a881db82dba1aeb6aa3931c2253929a554c8f62954798892e26385c2487e304,0x56d8b635b428742e140f462a1e62fc4aa0b585ab068ffc9b160cf01ac27697499e4cc11a,0x1878d48c8bcdc1b99b1da4e53546295fcd8e1709,0x1423cdf408f65a42826858f11c29c5cdf2382d8663f82e24e8304879b16a8cb19387943c25655246b4128c945266b844e2ae0ec68627ca8a1dd2a1,0x54b2a6063b296c24f40f462a20e2fc4aa092046632cdc5b0928ec23aa3a51c29588ff8331821ff4ff6d7968a0c646001a8019015034e2ff01a43d21e12b2a9235a24cd7089c531a189f7f6,0x1b7da11e1df5638e12472823354221584cdd46e970d206d04e384259c3d5bdf1796df60caa0b831629928efe6c7e6382fed8dd7079e3c92851d60c,0x12c05264883563991542595e9e8,0x148cdf80882df023c2d2966eb4150d16848de296,0x6bce7c962247cce692e26382f917c2c6a,0x61df327a90492aa3ed2e629b3f18e035f,0x9105b86c565b4ad8d6e095e23ca6151267ceaf943ea1f32cb87c287d2aab331c224721ee4706e4477263857e95547a2dcd4212d5215a3b40821590aba1ed4b287ab171b8b179c19476441583124334b58a6c449715c298dd709bbc492851d60c,0x6fee82740da0aa1f62ae87b43d5b895219e3c3ba4bf162,0x2b33a5aab29584acc,0x2c8393e9e94790dbda5a49d29668e41d043f5b76dab9984b30739596658c3f21ecdef8bc8d3db7d521a82ad8ac1ccfcb855de249560c,0x33224c02bf16a45805a0c57d5deaf956e887ad129198c195f15c34f5bfad2d47042334af31586fcdc322f081db82dbc,0x36871c254956c126f2302d7e6beb2d8b196a232d0ffba795f893340e404caa9af32a769734b58a5266a5931d180938363831b984ac13,0x56c135f70d4ac98ec686a7a4b9c74cc7c63812cd7f752663531a1871195,0x66be4f1a5a2d818ec673,0x2a0c500a85964a479bfa88bd665261b27dc6cb500ba5fdb1b93b2384,0x362b3868e98d7a5ec63b2d826be5dbb1644086bebbc657c40e59876d3b78ad220211aabd34d64ae3b810d8e8873830416a833819b100599d2d493243fb0a488dbdf2b2930c75c69d70aa934f198257f6,0x368a413a06d055383,0x19bed14ce96da4423a150cfcc789c5b9426c4683240b6f80aec8725a0e8c60c0031574416bf6caf64ac9d3068245b07c412c28ded9594986714bfc5fd31b97a93c762e5fe22f32a1,0x290288123f5b572d293e9e8e20cc83a5a0d7d7797f788212641b23b8b0a3705a7364fa9358462f32a1,0x1b85adbccec673,0x145f12e8390b68613b4b91788d15b7dc2d8e0883b800c64e184b9,0x6e16b6f3601a1874cd6915744266c110863c47f0d0627a34093c45745db29b871838a11a8cb441e20b7f7c1a60ce20961495953d19f92e79c554998d17f6,0x161e157d8d24be6338d42ff370c54f9a44c7b33d,0x6db742e9054f398e04a409f01f0938c69696302667cbcb,0xa0d6218b17a18463a85ec0988520f8614a83,0x564c99721d37d63404901f7c4347e57fa8b6a66490cdae5f0cc242bc1477170f987ca369b0ac82a5bb3cea1831c685ec1a982442aff0001,0x147923bae1cc4b20f549eff77fa97d095279ad2c67809e184934160ccfbe86522e,0x51828bc467312c9bd3f13ec23e098a843576dc3da58c4c66cb06aff8619,0x2645625dff499771188823dd1dc8f441aa0f87e510fa1749e65f4b17a1833c2c2e948b88108566318e6380d42ff2cd9982442ac2c30a68fc9298922ed,0x5c0e3f1b8944411f0aeda175856c30c4366cb06aff8619,0x55a952847c381da0925a1f8cd12ffb11267912244ef10f41aa0f4c788f392e60d58a1615936d8619e0c24677310d290cd9b5a4fbe49f7102481085ff922e,0x518e3e85808a6a67e8bc460937ad6d52aae3b142ffd455532dcc07df4d6b0a90556636186784d058353ef88537161dd5c4,0xc6ce226da40e51086228cd4888ccfe8d6327a18d0be67cc49,0x6e1cb459f96005a08c4b92e54ae4da415c005fee22acd96249da221d42e94d31429ad43197d4d0580d3406785ffe67b7f8,0x147c2ea932d20a2c230f28ae5c8,0x2971632dff4ae1711,0x242144bdbd222eb31a6f4462b79617936d8599ec84165c475ad84582bd0c960def3ad155c4589323fb99fc7da4a0181a18de71a2918ca1833c7007802]
def reason11 : Array Nat := #[0x1b294ef0062ce9507c9bc5f08021f94435084436bfd29e54f8996717482a79d2bd695585c8c0b3118e8c6c08acfa9e6809c9a2bcca1a442908d24a,0x9151a742c1b1ab44a77accc5a1acdd68e9bf21d101932f45524810cea94994216897e21883741ac469ffabe17174c26efc4ab0af4f3a860c70b0d302667c4a4,0x3343888490570eb45,0xab52a508f8703b4124b43f19a244719e448913bc43d06a83d31e23ce4b983563850d6e26cf061233b988694866cdad27df24fb881085ff922e,0x6344630a94abb54cb259b0dacc623b42e087b62d8e143597edc4d9e0c1a9d150c980ccf5,0x6a555c7463a2f11824debff51567e27de248586c0a632faa510e88103d112fc4799a9111a35cd044b6c069178f959eacf0669b1c064e308a1adc4ed8710a68ac92a606c44,0x6e1cb459f96005a08c4b92e54ae4da415c005fee23ecd9a35b456dc74d60be342260738588dd0ba5f53416034d03007802,0x1210a25ede9117598d37a23084165c4b3ac2f26db0b33dad852581fd8b7c30217c672cb76f433ad1558aa224011a4f084513c010f8c8446493243f99fde71b172215e182e45fad3fa1833c59e0c705e64e8aff3802,0x556b33c5c3cd0966242120f07291e48ee47aaa8285cc4903d8095c5ce7a6ed49b47dedd5a6c5e658e1219bf792fc97c4bcab21309813432,0xdc31bb455f6348d42496d19,0x1b89445e2463f172317345720f065ec828b08c3c2e50ada24484bad630ad08ad4692e4bcb06a28b6a3b3e9140cb863950d806f80499f2f1510a897,0x1a945c3d5a8a652d996c2ac8c1a885496a4b324a,0x1499c4627e5125892448d26e58261e448ad735acbc1d865970c7001be01300abc5,0x2aa52b031a46a124b5522ad4d24c08,0x11a8159d1fe8fd6d21a4168a83c979107aa4f1270fccd096624218934fc87df125891b0f224570fa1ab2ca864bc5,0x12aec5a9ba435068bb0e64da28624ac8ee86cc02,0x531952a593345d87245c602dc516973771d3b47a8c77058910ea55d542e58f2c958e54368d10890b66c6716bb00960c43395632c983310ab13571e1dc41c7fe305ec361bb,0x1534374892f12753496ce866b31936c4aa25243a89433b58795ad891353d8e05b0c0233365c324f0252ed005e02d,0x875c3ab1219f444ae49710a,0x506b10c894acc5084433b2931564c8d0e63312c64dc5309e590dac381b625c861706d5818c64f36869432,0x677a435b895426c4f8066873198b249d7a2b86964dd634b8a55f28705ada96881e67e84a952cd72c3533e,0x352856a275cb245219704ef486b34488c44b885a678bb4601b00f279b1a34205a343896e8d40048bb3a96881e67f2a59ae50d25c333e,0x6ed49d74e8276c86638f598918225f4570d2c9b816f4382d6e0dab02d3f638537ac35432,0xb4f2d084359a22d14cf176822f2e1cb31433598915300113023044bf00d80712db6dae34386bf5e0dad1735c6014ab183333e,0x352aa2ac4a63229d72ccdda9305714bff27413b64542198e3ea9438812fc4c700ecee8cf096db6cd3a628d5f070c0b7bf5d0de2592a5b45cd72c3524f,0x2e2e73d44caa5d10a,0x55da9d7a534688ce51904fba7413a87018fc0ec85af8375d9d4b0a6118c9e6b19e496c1a88530e2495231,0x1644b5964a8c401a923d11e52361c8a3c51dc8f85d5377301530d54ad15995183889a44ce24a3b2c1bc48ea5caeda1731c70137fc,0x37a7723b101b48d6597ac8d87209218d995d0ae024b89aaea9bb8c65c054c37071134899c63875f12516be0de246bb3a960a2da8ec71c04c42987124a,0x65c0701a4fc4c8b3112c2984d718cf24b927c641b81231,0x37a71a83695880da4a738e3523f1b32b8319701583889bdc449111369000ec624b439891d4b84e8de95894933013805,0xb3962500aa1cac4e01b12e8899b2ca26533f67d31c1a5924f,0xcce9bfcdd51d7acc6253139a1cd4bac3124f,0x33766e9125e24eb151d7e004b6743389d44e687352e6a7da16497805,76748318,76764702,76772894,72668702,96293182,94335294,94900542,94941502,94974270,90329408,93016386,92328259,92451140,90337605,92639559,92664135,92516681,94744905,92295501,93122893,93139277,93196621,0x875229b143,0xb53a2a313e,0x14cc4b1095835b24fb11ccfa2c46428c9da12a6c67fb14425ca7b53d2a262f67b195b93485606411fa27288a0410140454e390d0f62b34f48831528a8124dbe92c35c1adf97175bf5e60c2229d14c8a545262911448a0c4fe27cffc,0x93b2f6635024e4541898c99a1d112897b14f8a74525ff8000,0x255fb86376c6a0d1bbf890425071558a9c54229d14a8cfe02e286ffc,0x2b7e5c2104d5103ae8a9ae2dbb723891692f897b14f069453a29730266ae02e28713d7fe311d878025,0xb43e5363ae8a99c063f114f16b834a29c5318a4c51a289231,0x56fcb8b6edae0c7fadd9a1548b59523690c0b4258a31588ab455e29d14ac05c50a27cffc,0x8c222b314e,0x62a9159,0xb3be2b513c,0x1242c5722b713f]
def reasonRead (i : Nat) : Nat := ((if i < 768 then (if i < 384 then (if i < 128 then reason0 else (if i < 256 then reason1 else reason2)) else (if i < 512 then reason3 else (if i < 640 then reason4 else reason5))) else (if i < 1152 then (if i < 896 then reason6 else (if i < 1024 then reason7 else reason8)) else (if i < 1280 then reason9 else (if i < 1408 then reason10 else reason11))))).getD (i % 128) 0
def pair0 : Array Nat := #[0x13a89d55092848534a9a11b88e755eaaf855482840da0b4ecc7675a4123163cb275872c3d4e0a673791c2566eb4659cace1732b96,0x13791bd54cea71500a8298b4dc459034b98a2cfc20a2a0d66edf0533a9b1622de859c2ce5624b1306932c961cde71b4b0094f2a7d,0x162cb4fc932b1b3b29da566eb485bfae012048fd403b60d036822533b7451fa902252202100ed8740da0b10104a44242124de2701,0x138f9c90efa7814e2a72938adb45b2b0a1a58c524f0a778dd26ea501281d3bc9e1588ac615e0af24efa77963cb23588ac5563eb20,0x1384b0fd63cb2858f37ad63edef471b11d640b1f14192511f890d1a830097aebbb5692b511fada558f2ca903682b61cb0b108e851,0x11843008922dea414206d1f89055bfae056eeb79617b0b0250bd70822eed1fa90024637ad4fca7948023f58b2bf85ddb194de66f2,0x140335f0efc77d593ac7934a9a74e2a72c864c015abb0cd00cd7d2512f8909084c4bca5f101080738f9c898a2beb416206d044dab,0x1499a4d8efe77d423a17d3ba9e459cb4bd8a4cfc499a4dd090d925c03491af88066be8c2500e80860b34a17c4be14d2a6a1626d2d,0x15abace110cd98538a99c4b6c16501281861682c59cb42d390d164e32721a2cd7c61630583aad28215075500cd7f697ac48612d39,0x13be9dfd650b1e541a9e4efad693789c00fc67e7378b54cefad6b2222d5ce4071f46ea380f7c7c246ba361bd4b1262ab145626d09,0x10bdafe1672c1f4bca5f430219c5f4afa1894c4758c2c45b568fd619bb596b2b381543385a42c3959bacf1624b14410a06d00cd7e,0x15ec0d418068d5469b671548aa561630b86a0c0346aa34db38c6a46ba364334d145ddaee98caf7c7be35494d6a675782bc45bec02,0x15dd31951b88e553429a58d4bd75efbdf11b88e32212fc1858c06632af7d8464425f80669a28c595fc2f5d1c68dc46a31117ae104,0x15bbade0920ffc425a121f48c035462a35770bb73b89dcc04cc3c7d22f5d80cfbe59facdd7e8bf561e3e90400c05602b3d54f4a7b,0x158a442d804d2c8773ff11d68dd5eb01cd792bb8039af2576f0c3536299cd02d7c4f09a05698ffc6013384f8450e4811879682b37,0x147723c911c9c28b537554c6a6641aa1013a09d555f2af566eb3f379c5822be42d3791c1972ab941b48b7e2150ee6380c21636b12,0x140446196b048a0eb34a0854d285ac10b500f17f62233f169ab3737c45f58b4dcc53caa0d63f17849b24cd631173628b42161f16f,0x13b8b59631adb0538c5d12011a18b3c67d3ba9e38ce32891c2c514e6c666330d2f497c60e2c4d2c6f44649402a0c8c836fd62f18e,0x18d204a0844dea59445c56af172499a4d63131b258f2cba35b1ac207b7ad0502aa59446a96411a953845d16feb828d3b7b8f5879c,0x14e5472139719a3b2b58daf91c537c312d402a1040dc6f57e6bf2593c680dea6f262ac6fd67f15f5bb2decdb6c198df46f53ba9ec,0x1600b4b094e4a5404460546ea505b246616711d859c2ce90931d55bfc75233d1d06f3b0e184b1623909c7d098848245922885ada9,0x18c9c60d6711e64e347948c2dea8f1c714f387a621547858591d0229913e3286856be477e3bd1cd8e2c7762e2dcb5e68c39a771dd,0x13bfc7d63845808f99ccd1d71f24eea798e3e72348a460d6251ed4bca5f910f1eb8bf474504f1808f2478d4d717b185a7dcffc801,0x11560aa8a211f3423a16431ca713b89dd0f387ac3ce1e9c5700e015d3304c0a55b3bfc7e491440e8fc0b5d8cec0237bc7da30657b,0x1906482167120b9042f86412d2865e8ad976ece15abc811854c734e3271d84ad2c61f33f1834c1963334396371ff690c67a3ac582,0x11f7487a369211425c755896cf890ec6b9886f7c90dc8692f297b2512f6642d21541aa0ed5064141f74830eccd6460ab4a06d320d,0x161648ce46121b62cc88163eb212270fba4411b401348c23fe6db60cb025892c47471c8adbd517190d468e347211913484c4b63e5,0x147ec8f9bdd18d24a3ff09164715ec469233855545ea2f126a9338d995bc89055d7e330b24672308fb944231ac1e1f70eba432cab,0x15d9c146327243921c7f53bd2422281139402a0d4bda5e63365ff3df48fe2e6d504be25e56fcb83912b4795a4ad3141b54247f1f3,0x15c52dfa49124791532a248f245208a9c0938bd649924f648affc03a42c0250ca585841a20d0bb38c197be0a2ffc185c6f8d4cbe1,0x15a045d5712b7e568ab9d26e9333ce1e8966cb9c442a26225849959e2cdd6fcb8a590ac7d9dcc3a10048ba49b24c885492981110a,0x18c631c07700d992ec63231242e37e9bc4df6c4d8b61abd50aa798c1460504518029aa8814f2a845612b205660c9217ad662ed16d,0x147408d571b27f3ce1ed484adee24511381b2d698cdb34881c3fb535c6116c6b66500b71d6c92733859c416b4b5d589ac4a31e3b0,0x1253129238054b423a1593badb95bf2e2566eb43588ac5e322d05442a2a16932874540c68e24711617b01d624dea62eca156feb8d,0x18ee4aad23918363a31c166eb44936914c9451cf94fa1c188ac4467e3110ff67fd5a6c954966bf3217b3f124038e623b111b1a31f,0x18f529ac63472c8cb27dd10c88a228113d3cb1d95f9af850a28478b94ac5af92b0443221cd086825a9ca99bd52af9574ab6558c1a,0x162aa7e96b31725c7c6210431801c702dcb382a83424a096491ab503280861728e423a16e3d91e6617c74164f1aa8af2d5d05c81b,0x162ab43a31ad0a354af863ef2db24890881a43ae1e728b2592cca3b5462a2f31932178985afb1cc47f23f5a10c515bb2de85622b0,0x18e5b5c17e6bb33be9df98e0cfc55e37818d0de7634304d38a9cd96b9cb49224878f41a123e316c901c761264957561ab158aad3c,0x15d9be0642521137846557e6f635c849b5be91b8637314056082c8b8b494ecf2ef208ca00828b8f8b2b3118cec502554a958e2c70,0x18c4377243322a5782bcd00e80a67a8c2185ec061844bd98472fe8d7cbe243cbb3179be0644322046e46a1756088471c5a45ef21e,0x15e8b2e260d2f62b4b0f24612f61f02f7a4acde101230f129cb0c68a46bd1b88e69000fc4f7e7be96fca3c400c09979cbfe43322d,0x12b0157483ab9092ebfccac055e562ab0e625311561b78d1cd1696f0c5a0f0277d3d11e706a12f650528066152fb2b19580aba350,0x122b35415e0af42ba4c98f7d31d2323ff07f627d5ec8d4091627d25726a934a9c03e11efa3064a64d5269495d3162433ff0f827be,0x19244ce62d2bab91c32a9631323999c84a35ecae998ccbd17a4ae53429a8d88bf567e314510a89e8c9cca88a2def0f331cd80ec0e,0x148223f143ca0137ac94a2e11322ce2fcc64e02c63831a42f924b8de4ab04493426044cf82f8dbf9a0cd0249d24b24cccfd6b8c27,0x163b2dd24de3bc9ac4d5d4d9184442a290606db5442a2a62f43b6568ab90e4471f92e107510b25b3ce1ec62d855b8b3c59926494f,0x1473237170536d211a414dd26ef24f31955db1a2545aa4164d1a00080b5ce867401aa0d415e4af0545aa696e336322eb7056c6b71,0x194f0feced129a4e5b4a085ab584eea7ac5eebb3427a11c5fcdc463339386a00105c746e081e8288d78411446a01589cdbc6aadd1,0x16f02af11168869a5ae189564a992b9176548d22252055639338c8eb057c9532a59c434e80524d65894735aff1cc05231f0dd26ed,0x18be0064df03154fdb1558aaa3118aa7ece0b17c2549290e827422a74a095b8459219201092248a8cb370c3b0a2b11d1aa4de3298,0x11590ac0ffc802413b7116831752884a0a3b678d357981503881e412b2ba58eca06293145ba317425db19c8992c617bb60d41aa01,0x18f9338176f2023681abe5513c0657480962cc292c94b823b868415d176a3b85f261f4ed63f4a7e3789bfe5a0cb28ee18850c6975,0x1541c5b510a89a8e0b60a3d2403900c78810a2f47968bedbbf3c815d33091d28dc1bc32b96e6c74568ab703cad3996aa7dd1b08d7,0x161848613bc9df4d2a69893e49e8ca3aae4be48a93433762e2cda8b133641080839ec10514f32f18b8b0748071e1193b009e88dea,0x104815d51de8f046ea3792653f56e930e897830897e8c9df3930303bb1f16153ea912b3d65f8f819f0cbee5f28e746ca35da28c6a,0x18cf48cdf56c3c8ed0ac8550bb99184bfdacb23606cbf4a43ee453c0c7e42561099185004f7c7c193c0ee4ad2c1a98498fc44a571,0x10ea3479bdcd50562d0195a8ad245e23023864dc23237b95a2ae61a8b4e5228c5158f400233a9a42551291470a3b4e63054119279,0x1a12508e530d7f5ddaecd3088928bcd081402a1e632b0a44944823be359e596b4168f0d42478d19920c5d6480c3c8e197385e6bdf,0x10beb2b2674ca75bec8f091640e47e242527f33692348de669426a13af646d41818edc2423c49cb996b19595d1e258ab1cc770dc1,0x19a2ccfc83cb875a3ac22678b855692bb570f3435f431b8ce6c763c19df16c6b6c5ad2d7e6571df2322d896b742d1af9289946bb3,0x18af8fa063e0464e6466946edcd182361e4e411a612c9c4de0cfca2611ed6af269227b7ae2f445a56fd11268c4255d9c4b286f345,0x15bd4a4171137858acdd97b43544f14a3637328b21237d1bbb1b72094a0120b1a59b8b558ab12826f6b7aa5111b3208b7be50345b,0x1a3acaa890846101e00016471ab21534b28e20f763d513c8fadeb37651b58fc0c63890c688a71c64348c698fc0af48c460dc92372]
def pair1 : Array Nat := #[0x18e246523b52b9227910089147f95bb65dcf738f50911118731e2633b4b28f8ddf182b6f98d035fa3d11568ec15494cce39a432a3,0x161f342005e0a28cb3705bd53948f7c7b485cd12231b7d1be91b70b485a257b2729360bde32803c4b9477092246195e046a32611a,0x178037aa7292e3521111ceb01159698a40e302cf8edb5aa3e92b65bdceba3e917296546f50951d58f490ac8893a11f7029d7e62b0,0x148bc60e96cf2c19201343aacfc219379e2c4d0815a8342324d2c6414b523d13a615eb6785700ee4e336d695ad9e4fd8e74900461,0x18b5b6465b4424094c8225043fca4305a431d27a9784ba961b20e42f0c3d8223fe1f74bb25d6d01252052c612e7a0eb4ba696edab,0x18d8369d4e041191248422d33dfa6736742512f8628b6757e12135f2473deeaf769023db63d4e68730b7aa98b4c47afca685562aa,0x13c69028560fa42ce10224bad4f8dac6ba6eb25a68ad3567bb3dc60348ba7aeddd981374e7db22a8dbb51236ecf28d748a27cd3e5,0x111c888980afbe11ccc4ddacfc6150b7b06a62cc11011212203627d24bd86d2d9d1d58ea41b00d25e903b67f643f043bede5d13fc,0x102a8cc861edd193f4c6a8294132490a0ca1d41221f87569e016b393cc5d67f2534d5503e328e7424809f64733ee3b9c9f2626fdf,0x1259902872a0bc3830c216672e58ed118986a4519940eb95d731f5a645d561341b9924b2884affc41410469323fd59e8fd0822281,0x1a14c58a4563d0a8ec384304dd362cd4721c32406ef4a063ec1819108c9c2fa17ca14545663142834acc6194e36a248104479a281,0x15994c2482a3ef8de4e3439533f638492d6992001f88fbe862dbc87f43d50543055aed48a54524aa9111fc488d37a8fc98640402d,0x12709dc0e1670f6f9924e4c09723aa956d10a89d8b5b63d732b29207ac41652b968b0a9ad3ba9e559aae5905a81b89dbff06d618c,0x118fb63531ab4b246a7daa7672b586122854048b6e231689f6c4d92bb14a314c678c3b6a66ac55b9aaa9fa4cab3e8be3271434b59,0x14d4a696396d6f1621ec6540d5c3b29da0880a338c19abe388b5938d325108e8535a599b18cc4b038f9c9d08e86aaa12ec8302d14,0x10a836ac914b5804ab6ae8fc5858bf12a6538d0e63d25867244ad5b1adb5646b1e18a34f00bea4063c2dd63aec70078b484946be4,0x13ff2000b4c829381367875cc7d0011bbaaf6c7c1c712d17eebf29621481406a024d2a6a5464c559cea08d460b2e423b62e905573,0x1638b19cf3ec8e4992558ed4d119d836a18b45d64b92cba3ee6218f9b5763b857f46ea3acaf68238c9969d8ccbf895b32956febad,0x1639b0a65c8d1468a35e46fe91b500a869432cb0a392e3d8e0c679de31984744843899c4471c96515c21a90d4847652b1c63f6b24,0x196216165dabe9a5cb4a166eb4d4452218588c8663f5675a10d073889c50ef8782160b5c166eb4015d33f0fd05113be9e027224f0,0x13a99d455e44cc5d5a0289424a08e895ece3e7213791bd11becdf66e56be40ec3c3b456b99fcc1a3f8219d0b2847652b28d036828,0x161f2351296b0b2b715b6360da4625af4d10c88b9f8b5d59e2cee61d306ab8ac03545aa60ea27549f592fe7d2cf956aab4909084b,0x156215b0ad656a2b615aeba0cbc1b9329d264947551aa9c21656e592b1b5834c0947723d9616b283e01ef98dac6a47723e8eb4d65,0x191e348d06e9a30eab4b29d75dfa74a3524a8c412b0157d546aab2b2302a45a55e3012eda36ed1b501280cde46f316695d51c6c5d,0x1211b5406b6c158fe17be44ebc0632b4a231acdb499251abd8da49501cbc5f6d1345ed7a58ca49d486a3f164ec1a97a9281808d36,0x18df209c62e8643791bdaa16c678f81a06488a705782c24564cb4442a282462bb38c6b39d584ac9633b1943cec73992a9b104081b,0x1546aa32a46c76973b1c17c4c6ab06b32eb68c6a4719240abac3c5eb2ee2c04d501fda3846d2d644242129806bf95f62fada50c73,0x123937ad65516369d4979120df73ab50fcc472518b1c588f6b348905147da10cfe9a22d30448b4b49924f285cc7047b9914c7e4cb,0x18b8b6b636b1b45a4ca187f8deba3046ba8b936c3b949f02511a3394c6717211881d3379dbcf162629497891526853645ed599350,0x18ecc64d8a71d79544a9d68b389b26ce1c95716b8cb36f8900dea596d1b10552963944ded9f92925324964474e3658c38ba512db3,0x1617c7889232b9a4545f505d18574839d095b2c38ddc5c566f16495a4a3a5812b04164af90052bd9c9c7863c92b8442cdc88dcdba,0x137ccb423152cfb3ad26259b26cabfcb148a72891543b063e34963424e923c72b061cc6da5132b1a41b7c92d31dc8c1461aaef2c5,0x1238b7a00532aaa534ef42a935a41c49625772c53f7cee4be52826be47f58051c7406c730df31f8a514b488294a16d1460e5a725f,0x1795b7aab0b2bb962ca858e13849e3379e32f1776e1c64e54f26108d4ac97d4ef36b6c7c0542dedb46d29090f2e38f4529473d34f,0x16984a9e3baf6369cbd8c7dcde78fdbcbeb614c7b52d31810f4c3593463d0832f2976473e3632f1905475a2c71928e7482ad30dfb,0x1425ca967e4dd58c7c9b645edd3a614eaa7df25d91648a171f3ec97e4f891cf2278d8b75a4472223254be960b20e8b138b86c0dab,0x18da48b1f6b2e865abeae4eae6355dc8659132547d5cfe563cfaf48ec6ccac13fd6593eac1033f69f24fe0ae31b08c8d3763ad4db,0x11d7bfd1a2f4ec429d3a985f23390cc8e176f2199b75396629409aeebf5262adad9b349d8a2d315248b76680f2ff630b6e6466fb5,0x158c40d8b0132215b4ff22c2e686f7d3ec884def21fb7a22d1009b6fc5a20134f297a53d29e4ffc94dd238546ffc9c84644ad32e1,0x14fb466a6614978e5400176719262f371a634deeafd4ec50191fd2274c3a65130e8fed0701a541e617d0762eb329507cc9d6fb501,0x1923ccd4b393cb1a9d1721730b8858cc81b3b2147dbc0b022351403a4cc892140e8c9466a3c71fd62b370e5c8dc4a87d1a88851e1,0x199f468ae1b43359950b861124b6e2c92995f274b08ca848c0ffca90cc9ea3d266b044c357173218b5374e47122a920481e40f337,0x18c9d4dd9671496624f4e86d24bb0e449e24726e158c4b583324f633d0d59e142f98250c9bab22a5c2cd0e85f304a94cddd68b527,0x1bbd5a54e2d6944e45642b1958b51bd62ad0558794cdd8275357e40159b15a3750a45dd289097480d255a44b75586ef54f460d538,0x1039dfb216f7e8b7fdbfadf37d61c7577ab875c0384db3d5876ccbd5db26b9f5b5bcc5ad67e1797548dac831d5b146ede1a5e15aa,0x186460b8de3829a216088e6d81762e5876873808a1bd4b09336195aed8408f960f6dd5fd2a4160ea8ed81ec17609b02d8105bf603]
def pairRead (i : Nat) : Nat := ((if i < 64 then pair0 else pair1)).getD (i % 64) 0
def unroll (w : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => if x <= 1 then [] else (x % (2^w)) :: unroll w n (x / (2^w))
def expand : Nat → Nat → List Nat → List Nat
  | 0, t, tail => t :: tail
  | n+1, t, tail =>
    if t < 4445 then t :: tail else
    let k := t - 4445
    let p := pairRead (k / 16) >>> (26 * (k % 16))
    expand n (p % 8192) (expand n ((p >>> 13) % 8192) tail)
def db (i : Nat) := unroll 11 24 (litRead i)
def hints (i : Nat) := (unroll 13 77 (reasonRead (i - 2970))).foldr (expand 7) []
def opp (l : Nat) : Nat := if l % 2 = 0 then l + 1 else l - 1
def rowOK (i : Nat) : Bool := W93Rup.run db opp i ((db i).foldl W93Rup.mark 0) (hints i)
def rangeOK (start len : Nat) := (List.range len).all fun t => rowOK (start + t)
def Slice (start stop : Nat) := ∀ i, start ≤ i → i < stop → rowOK i = true
theorem sliceOfCheck {start n : Nat} (h : rangeOK start n = true) : Slice start (start+n) := by
  intro i hlo hhi
  have hx : i - start ∈ List.range n := List.mem_range.mpr (by omega)
  have hy := List.all_eq_true.mp h (i-start) hx
  have he : start + (i - start) = i := by omega
  simpa only [he] using hy
theorem joinSlices {a b c : Nat} (p : Slice a b) (q : Slice b c) : Slice a c := by
  intro i ha hc; by_cases hb : i < b
  · exact p i ha hb
  · exact q i (Nat.le_of_not_lt hb) hc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2970 : PLift (Slice 2970 2994) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2994 : PLift (Slice 2994 3018) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3018 : PLift (Slice 3018 3042) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3042 : PLift (Slice 3042 3066) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3066 : PLift (Slice 3066 3090) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3090 : PLift (Slice 3090 3114) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3114 : PLift (Slice 3114 3138) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3138 : PLift (Slice 3138 3162) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3162 : PLift (Slice 3162 3186) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3186 : PLift (Slice 3186 3210) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3210 : PLift (Slice 3210 3234) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3234 : PLift (Slice 3234 3258) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3258 : PLift (Slice 3258 3282) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3282 : PLift (Slice 3282 3306) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3306 : PLift (Slice 3306 3330) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3330 : PLift (Slice 3330 3354) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3354 : PLift (Slice 3354 3378) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3378 : PLift (Slice 3378 3402) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3402 : PLift (Slice 3402 3426) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3426 : PLift (Slice 3426 3450) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3450 : PLift (Slice 3450 3474) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3474 : PLift (Slice 3474 3498) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3498 : PLift (Slice 3498 3522) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3522 : PLift (Slice 3522 3546) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3546 : PLift (Slice 3546 3570) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3570 : PLift (Slice 3570 3594) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3594 : PLift (Slice 3594 3618) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3618 : PLift (Slice 3618 3642) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3642 : PLift (Slice 3642 3666) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3666 : PLift (Slice 3666 3690) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3690 : PLift (Slice 3690 3714) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3714 : PLift (Slice 3714 3738) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3738 : PLift (Slice 3738 3762) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3762 : PLift (Slice 3762 3786) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3786 : PLift (Slice 3786 3810) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3810 : PLift (Slice 3810 3834) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3834 : PLift (Slice 3834 3858) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3858 : PLift (Slice 3858 3882) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3882 : PLift (Slice 3882 3906) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3906 : PLift (Slice 3906 3930) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3930 : PLift (Slice 3930 3954) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3954 : PLift (Slice 3954 3978) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3978 : PLift (Slice 3978 4002) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4002 : PLift (Slice 4002 4026) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4026 : PLift (Slice 4026 4050) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4050 : PLift (Slice 4050 4074) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4074 : PLift (Slice 4074 4098) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4098 : PLift (Slice 4098 4122) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4122 : PLift (Slice 4122 4146) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4146 : PLift (Slice 4146 4170) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4170 : PLift (Slice 4170 4194) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4194 : PLift (Slice 4194 4218) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4218 : PLift (Slice 4218 4242) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4242 : PLift (Slice 4242 4266) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4266 : PLift (Slice 4266 4290) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4290 : PLift (Slice 4290 4314) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4314 : PLift (Slice 4314 4338) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4338 : PLift (Slice 4338 4362) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4362 : PLift (Slice 4362 4386) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4386 : PLift (Slice 4386 4410) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4410 : PLift (Slice 4410 4434) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4434 : PLift (Slice 4434 4446) := ⟨sliceOfCheck (n := 12) (by decide +kernel)⟩
theorem span2970to3018 : Slice 2970 3018 := joinSlices slice2970.down slice2994.down
theorem span3018to3066 : Slice 3018 3066 := joinSlices slice3018.down slice3042.down
theorem span3066to3114 : Slice 3066 3114 := joinSlices slice3066.down slice3090.down
theorem span3114to3162 : Slice 3114 3162 := joinSlices slice3114.down slice3138.down
theorem span3162to3210 : Slice 3162 3210 := joinSlices slice3162.down slice3186.down
theorem span3210to3258 : Slice 3210 3258 := joinSlices slice3210.down slice3234.down
theorem span3258to3306 : Slice 3258 3306 := joinSlices slice3258.down slice3282.down
theorem span3306to3354 : Slice 3306 3354 := joinSlices slice3306.down slice3330.down
theorem span3354to3402 : Slice 3354 3402 := joinSlices slice3354.down slice3378.down
theorem span3402to3450 : Slice 3402 3450 := joinSlices slice3402.down slice3426.down
theorem span3450to3498 : Slice 3450 3498 := joinSlices slice3450.down slice3474.down
theorem span3498to3546 : Slice 3498 3546 := joinSlices slice3498.down slice3522.down
theorem span3546to3594 : Slice 3546 3594 := joinSlices slice3546.down slice3570.down
theorem span3594to3642 : Slice 3594 3642 := joinSlices slice3594.down slice3618.down
theorem span3642to3690 : Slice 3642 3690 := joinSlices slice3642.down slice3666.down
theorem span3690to3738 : Slice 3690 3738 := joinSlices slice3690.down slice3714.down
theorem span3738to3786 : Slice 3738 3786 := joinSlices slice3738.down slice3762.down
theorem span3786to3834 : Slice 3786 3834 := joinSlices slice3786.down slice3810.down
theorem span3834to3882 : Slice 3834 3882 := joinSlices slice3834.down slice3858.down
theorem span3882to3930 : Slice 3882 3930 := joinSlices slice3882.down slice3906.down
theorem span3930to3978 : Slice 3930 3978 := joinSlices slice3930.down slice3954.down
theorem span3978to4026 : Slice 3978 4026 := joinSlices slice3978.down slice4002.down
theorem span4026to4074 : Slice 4026 4074 := joinSlices slice4026.down slice4050.down
theorem span4074to4122 : Slice 4074 4122 := joinSlices slice4074.down slice4098.down
theorem span4122to4170 : Slice 4122 4170 := joinSlices slice4122.down slice4146.down
theorem span4170to4218 : Slice 4170 4218 := joinSlices slice4170.down slice4194.down
theorem span4218to4266 : Slice 4218 4266 := joinSlices slice4218.down slice4242.down
theorem span4266to4314 : Slice 4266 4314 := joinSlices slice4266.down slice4290.down
theorem span4314to4362 : Slice 4314 4362 := joinSlices slice4314.down slice4338.down
theorem span4362to4410 : Slice 4362 4410 := joinSlices slice4362.down slice4386.down
theorem span4410to4446 : Slice 4410 4446 := joinSlices slice4410.down slice4434.down
theorem span2970to3066 : Slice 2970 3066 := joinSlices span2970to3018 span3018to3066
theorem span3066to3162 : Slice 3066 3162 := joinSlices span3066to3114 span3114to3162
theorem span3162to3258 : Slice 3162 3258 := joinSlices span3162to3210 span3210to3258
theorem span3258to3354 : Slice 3258 3354 := joinSlices span3258to3306 span3306to3354
theorem span3354to3450 : Slice 3354 3450 := joinSlices span3354to3402 span3402to3450
theorem span3450to3546 : Slice 3450 3546 := joinSlices span3450to3498 span3498to3546
theorem span3546to3642 : Slice 3546 3642 := joinSlices span3546to3594 span3594to3642
theorem span3642to3738 : Slice 3642 3738 := joinSlices span3642to3690 span3690to3738
theorem span3738to3834 : Slice 3738 3834 := joinSlices span3738to3786 span3786to3834
theorem span3834to3930 : Slice 3834 3930 := joinSlices span3834to3882 span3882to3930
theorem span3930to4026 : Slice 3930 4026 := joinSlices span3930to3978 span3978to4026
theorem span4026to4122 : Slice 4026 4122 := joinSlices span4026to4074 span4074to4122
theorem span4122to4218 : Slice 4122 4218 := joinSlices span4122to4170 span4170to4218
theorem span4218to4314 : Slice 4218 4314 := joinSlices span4218to4266 span4266to4314
theorem span4314to4410 : Slice 4314 4410 := joinSlices span4314to4362 span4362to4410
theorem span2970to3162 : Slice 2970 3162 := joinSlices span2970to3066 span3066to3162
theorem span3162to3354 : Slice 3162 3354 := joinSlices span3162to3258 span3258to3354
theorem span3354to3546 : Slice 3354 3546 := joinSlices span3354to3450 span3450to3546
theorem span3546to3738 : Slice 3546 3738 := joinSlices span3546to3642 span3642to3738
theorem span3738to3930 : Slice 3738 3930 := joinSlices span3738to3834 span3834to3930
theorem span3930to4122 : Slice 3930 4122 := joinSlices span3930to4026 span4026to4122
theorem span4122to4314 : Slice 4122 4314 := joinSlices span4122to4218 span4218to4314
theorem span4314to4446 : Slice 4314 4446 := joinSlices span4314to4410 span4410to4446
theorem span2970to3354 : Slice 2970 3354 := joinSlices span2970to3162 span3162to3354
theorem span3354to3738 : Slice 3354 3738 := joinSlices span3354to3546 span3546to3738
theorem span3738to4122 : Slice 3738 4122 := joinSlices span3738to3930 span3930to4122
theorem span4122to4446 : Slice 4122 4446 := joinSlices span4122to4314 span4314to4446
theorem span2970to3738 : Slice 2970 3738 := joinSlices span2970to3354 span3354to3738
theorem span3738to4446 : Slice 3738 4446 := joinSlices span3738to4122 span4122to4446
theorem span2970to4446 : Slice 2970 4446 := joinSlices span2970to3738 span3738to4446
theorem unsat (p : Nat → Prop) (hop : ∀ l, p l → ¬ p (opp l)) (inputs : ∀ j, j < 2970 → W93Rup.Satisfied p (db j)) : False := by
  have hx := W93Rup.replay (last := 4445) hop inputs (fun i lo hi => span2970to4446 i lo (by omega)) 4445 (by decide)
  have he : db 4445 = [] := by decide +kernel
  rw [he] at hx
  obtain ⟨i,hi,_⟩ := hx; simp at hi
end W93Proof

namespace W93Geom
open W40Coloring W40Rules W40Atoms

def physical : Array Nat := #[18,19,20,21,22,25,28,35,36,37,38,41,44,52,53,54,55,57,69,70,71,73,86,87,88,103,105,108,154,156,291,292,293,294,295,296,297,298,300,301,308,309,310,311,312,313,314,316,317,325,326,327,328,329,330,332,342,343,344,345,346,347,350,359,360,361,362,364,365,366,376,378,410,412,413,461,564,565,566,567,568,569,570,571,572,573,574,581,582,583,584,585,586,587,588,589,590,598,599,600,601,602,603,604,606,615,616,617,618,619,620,621,622,632,633,634,635,636,649,650,651,666,667,668,669,670,683,717,718,734,837,838,839,840,841,842,843,844,845,846,854,855,856,857,858,859,860,871,872,873,874,875,876,877,878,879,888,889,890,891,892,893,905,906,907,908,909,922,923,924,925,926,927,939,940,956,957,973,974,975,990,991,1007,1110,1111,1112,1113,1114,1115,1116,1117,1127,1128,1129,1130,1131,1132,1133,1134,1144,1145,1146,1147,1148,1149,1150,1161,1162,1163,1164,1165,1178,1179,1180,1181,1182,1195,1196,1197,1212,1213,1229,1230,1231,1246,1263,1383,1384,1385,1386,1387,1388,1389,1390,1391,1400,1401,1402,1403,1404,1405,1406,1407,1417,1418,1419,1420,1421,1422,1434,1435,1436,1437,1438,1451,1452,1453,1454,1468,1469,1470,1471,1485,1486,1502,1656,1657,1658,1659,1660,1661,1662,1663,1673,1674,1675,1676,1677,1690,1691,1692,1693,1694,1695,1707,1708,1709,1710,1724,1725,1726,1727,1741,1742,1743,1758,1759,1775,1929,1930,1931,1932,1933,1946,1947,1948,1949,1950,1951,1963,1964,1965,1966,1967,1980,1981,1982,1983,1997,1998,1999,2014,2015,2031,2202,2203,2204,2205,2206,2207,2219,2220,2221,2222,2223,2236,2237,2238,2239,2253,2254,2270,2475,2476,2477,2478,2479,2492,2493,2494,2495,2509,2510,2511,2526,2527,2543,2748,2749,2750,2751,2765,2766,2767,2782,2783,2799,3021,3022,3023,3038,3039,3055,3294,3295,3311,3567,4358,4361,4362,4364,4374,4377,4378,4380,4381,4382,4393,4394,4396,4397,4398,4409,4410,4411,4412,4413,4414,4415,4426,4427,4428,4429,4430,4431,4444,4445,4446,4447,4460,4461,4462,4463,4476,4477,4478,4479,4494,4495,4510,4511,4613,4614,4615,4616,4617,4618,4630,4631,4632,4633,4634,4635,4636,4647,4648,4649,4650,4651,4652,4653,4664,4666,4667,4668,4669,4682,4683,4684,4685,4686,4687,4699,4700,4701,4702,4703,4716,4717,4718,4719,4733,4734,4735,4750,4751,4766,4767,4869,4870,4871,4872,4873,4874,4886,4887,4888,4889,4890,4891,4892,4903,4904,4905,4906,4907,4908,4909,4920,4922,4923,4924,4925,4938,4939,4940,4941,4942,4943,4955,4956,4957,4958,4959,4972,4973,4974,4975,4989,4990,4991,5006,5007,5022,5023,5126,5129,5130,5132,5142,5145,5146,5148,5149,5150,5161,5162,5164,5165,5166,5177,5178,5179,5180,5181,5182,5183,5194,5195,5196,5197,5198,5199,5212,5213,5214,5215,5228,5229,5230,5231,5244,5245,5246,5247,5262,5263,5278,5279]

def point16 (n : Nat) : Fin 16 := ⟨n % 16, Nat.mod_lt _ (by decide)⟩
def tag12 (n : Nat) : Fin 12 := ⟨n % 12, Nat.mod_lt _ (by decide)⟩

def atom (i : Nat) : Atom :=
  let n := physical.getD i 0
  if n < 4096 then .inl (point16 (n / 256), point16 (n / 16), point16 n)
  else .inr (tag12 ((n - 4096) / 256), point16 (n / 16), point16 n)

def asLit (v : Nat) : Atom × Bool := (atom (v / 2), decide (v % 2 = 1))
def model (h : Coloring) (v : Nat) : Prop := atomValue h (atom (v / 2)) = decide (v % 2 = 1)

theorem opposite (h : Coloring) (v : Nat) : model h v → ¬ model h (W93Proof.opp v) := by
  intro hp hn
  have d : (W93Proof.opp v) / 2 = v / 2 := by unfold W93Proof.opp; split <;> omega
  have e : (W93Proof.opp v) % 2 ≠ v % 2 := by unfold W93Proof.opp; split <;> omega
  unfold model at hp hn
  rw [d] at hn
  have eq := hp.symm.trans hn
  by_cases a : v % 2 = 1 <;> by_cases b : (W93Proof.opp v) % 2 = 1 <;> simp_all

def units : List W40Rules.Unit := [((6,7,8),true),((7,8,9),false),((6,7,9),false),((6,8,9),false),((4,5,6),false),((7,10,11),false),((5,7,9),false),((2,3,4),true),((10,11,12),false)]

/-- Recover a geometric rule from a numeric clause. Every proposed rule is tested below. -/
def guess : AtomClause → Rule
  | [(.inl (a,b,c), s)] => .unit a b c s
  | [(.inr (k,a,b), _), (.inr _, _)] =>
      if k.val = 3 then .joined44 a b else .joined35 a b
  | [(.inl (a,x,b), _), (.inr _, _)] => .end3True a x b
  | [(.inl (a,x,y), s), (.inl (_,_,b), _), (.inr _, _)] =>
      if s then .end4False a x y b else .end4True a x y b
  | [(.inl (a,x,y), _), (.inl (_,_,z), _), (.inl (_,_,b), _), (.inr _, _)] =>
      .end5False a x y z b
  | [(.inl (a,b,c), _), (.inl (_,_,d), _), (.inl (_,_,e), _), (.inl (_,_,f), _)] =>
      .noFalse6 a b c d e f
  | [(.inl (a,b,c), f), (.inl (_,y,d), m), (.inl (z,_,e), _)] =>
      if f = m then .noTrue5 a b c d e
      else if b = y then .packet a b c d (if z = a then 0 else 1) (!f)
      else .packet a b y d (if c = y then 2 else 3) (!f)
  | _ => .unit 0 0 0 false

def translated (i : Nat) := (W93Proof.db i).map asLit

def sourceOK (i : Nat) : Bool :=
  let c := translated i
  let r := guess c
  decide (r.Valid units) && decide (r.clause = c)

theorem sourceSound {h : Coloring} (hp : Packet h) (hn : ¬ Outcome h) (hu : UnitsHold h units)
    {i : Nat} (ok : sourceOK i = true) : W93Rup.Satisfied (model h) (W93Proof.db i) := by
  have hpair := Bool.and_eq_true_iff.mp ok
  let r := guess (translated i)
  have valid : r.Valid units := of_decide_eq_true hpair.1
  have shape : r.clause = translated i := of_decide_eq_true hpair.2
  have raw := clause_sound hp hn hu valid
  obtain ⟨entry, hentry, hv⟩ := List.any_eq_true.mp raw
  rw [shape] at hentry
  obtain ⟨v, hm, rfl⟩ := List.mem_map.mp hentry
  refine ⟨v, hm, ?_⟩
  simpa [asLit, model] using hv

def SourceSlice (a b : Nat) := ∀ i, a ≤ i → i < b → sourceOK i = true
theorem sourceChecked {start n : Nat}
    (h : ((List.range n).all fun k => sourceOK (start+k)) = true) : SourceSlice start (start+n) := by
  intro i hlo hhi
  have hmem : i-start ∈ List.range n := List.mem_range.mpr (by omega)
  have hy := List.all_eq_true.mp h (i-start) hmem
  have he : start + (i-start) = i := by omega
  simpa only [he] using hy
theorem sourceJoin {a b c : Nat} (l : SourceSlice a b) (r : SourceSlice b c) : SourceSlice a c := by
  intro i ha hc
  by_cases hb : i < b
  · exact l i ha hb
  · exact r i (Nat.le_of_not_lt hb) hc

end W93Geom

namespace W93Geom
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck0 : PLift (SourceSlice 0 96) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck96 : PLift (SourceSlice 96 192) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck192 : PLift (SourceSlice 192 288) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck288 : PLift (SourceSlice 288 384) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck384 : PLift (SourceSlice 384 480) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck480 : PLift (SourceSlice 480 576) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck576 : PLift (SourceSlice 576 672) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck672 : PLift (SourceSlice 672 768) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck768 : PLift (SourceSlice 768 864) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck864 : PLift (SourceSlice 864 960) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck960 : PLift (SourceSlice 960 1056) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck1056 : PLift (SourceSlice 1056 1152) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck1152 : PLift (SourceSlice 1152 1248) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck1248 : PLift (SourceSlice 1248 1344) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck1344 : PLift (SourceSlice 1344 1440) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck1440 : PLift (SourceSlice 1440 1536) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck1536 : PLift (SourceSlice 1536 1632) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck1632 : PLift (SourceSlice 1632 1728) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck1728 : PLift (SourceSlice 1728 1824) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck1824 : PLift (SourceSlice 1824 1920) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck1920 : PLift (SourceSlice 1920 2016) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck2016 : PLift (SourceSlice 2016 2112) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck2112 : PLift (SourceSlice 2112 2208) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck2208 : PLift (SourceSlice 2208 2304) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck2304 : PLift (SourceSlice 2304 2400) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck2400 : PLift (SourceSlice 2400 2496) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck2496 : PLift (SourceSlice 2496 2592) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck2592 : PLift (SourceSlice 2592 2688) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck2688 : PLift (SourceSlice 2688 2784) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck2784 : PLift (SourceSlice 2784 2880) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck2880 : PLift (SourceSlice 2880 2970) := ⟨sourceChecked (n := 90) (by decide +kernel)⟩
theorem src0to192 : SourceSlice 0 192 := sourceJoin ck0.down ck96.down
theorem src192to384 : SourceSlice 192 384 := sourceJoin ck192.down ck288.down
theorem src384to576 : SourceSlice 384 576 := sourceJoin ck384.down ck480.down
theorem src576to768 : SourceSlice 576 768 := sourceJoin ck576.down ck672.down
theorem src768to960 : SourceSlice 768 960 := sourceJoin ck768.down ck864.down
theorem src960to1152 : SourceSlice 960 1152 := sourceJoin ck960.down ck1056.down
theorem src1152to1344 : SourceSlice 1152 1344 := sourceJoin ck1152.down ck1248.down
theorem src1344to1536 : SourceSlice 1344 1536 := sourceJoin ck1344.down ck1440.down
theorem src1536to1728 : SourceSlice 1536 1728 := sourceJoin ck1536.down ck1632.down
theorem src1728to1920 : SourceSlice 1728 1920 := sourceJoin ck1728.down ck1824.down
theorem src1920to2112 : SourceSlice 1920 2112 := sourceJoin ck1920.down ck2016.down
theorem src2112to2304 : SourceSlice 2112 2304 := sourceJoin ck2112.down ck2208.down
theorem src2304to2496 : SourceSlice 2304 2496 := sourceJoin ck2304.down ck2400.down
theorem src2496to2688 : SourceSlice 2496 2688 := sourceJoin ck2496.down ck2592.down
theorem src2688to2880 : SourceSlice 2688 2880 := sourceJoin ck2688.down ck2784.down
theorem src0to384 : SourceSlice 0 384 := sourceJoin src0to192 src192to384
theorem src384to768 : SourceSlice 384 768 := sourceJoin src384to576 src576to768
theorem src768to1152 : SourceSlice 768 1152 := sourceJoin src768to960 src960to1152
theorem src1152to1536 : SourceSlice 1152 1536 := sourceJoin src1152to1344 src1344to1536
theorem src1536to1920 : SourceSlice 1536 1920 := sourceJoin src1536to1728 src1728to1920
theorem src1920to2304 : SourceSlice 1920 2304 := sourceJoin src1920to2112 src2112to2304
theorem src2304to2688 : SourceSlice 2304 2688 := sourceJoin src2304to2496 src2496to2688
theorem src2688to2970 : SourceSlice 2688 2970 := sourceJoin src2688to2880 ck2880.down
theorem src0to768 : SourceSlice 0 768 := sourceJoin src0to384 src384to768
theorem src768to1536 : SourceSlice 768 1536 := sourceJoin src768to1152 src1152to1536
theorem src1536to2304 : SourceSlice 1536 2304 := sourceJoin src1536to1920 src1920to2304
theorem src2304to2970 : SourceSlice 2304 2970 := sourceJoin src2304to2688 src2688to2970
theorem src0to1536 : SourceSlice 0 1536 := sourceJoin src0to768 src768to1536
theorem src1536to2970 : SourceSlice 1536 2970 := sourceJoin src1536to2304 src2304to2970
theorem src0to2970 : SourceSlice 0 2970 := sourceJoin src0to1536 src1536to2970
theorem finiteOutcome (h : W40Coloring.Coloring) (hp : W40Coloring.Packet h) (hu : W40Rules.UnitsHold h units) : W40Coloring.Outcome h := by
  apply Classical.byContradiction
  intro hn
  apply W93Proof.unsat (model h) (opposite h)
  exact fun j hj => sourceSound hp hn hu (src0to2970 j (Nat.zero_le j) hj)
end W93Geom

-- Combine with the canonical R2 import and the W40Coloring definitions.
namespace W138LeafBridge
open W40Coloring

private abbrev On (g : Coloring) (t : Bool) (s : Finset Point) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x < y → y < z → g x y z = t

private theorem spread {g : Coloring} (hp : Packet g) {t : Bool} {a b c d : Point}
    (ab : a < b) (bc : b < c) (cd : c < d)
    (left : g a b c = t) (right : g b c d = t) :
    g a b d = t ∧ g a c d = t := by
  rcases hp a b c d ab bc cd with ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩
  · exact ⟨h.symm.trans left, k.symm.trans (h.symm.trans left)⟩
  · exact ⟨h.symm.trans left, k.trans right⟩
  · exact ⟨h.trans (k.trans right), k.trans right⟩

private theorem card3 {a b c : Point} (ab : a < b) (bc : b < c) :
    ({a, b, c} : Finset Point).card = 3 := by
  simp [Finset.card_insert_of_notMem, ab.ne, (ab.trans bc).ne, bc.ne]

set_option maxHeartbeats 1200000 in
private theorem on3 {g : Coloring} {t : Bool} {a b c : Point}
    (ab : a < b) (bc : b < c)
    (sabc : g a b c = t) : On g t ({a, b, c} : Finset Point) := by
  have naa : ¬ a < a := lt_irrefl _
  have nba : ¬ b < a := not_lt_of_ge ab.le
  have nca : ¬ c < a := not_lt_of_ge (ab.trans bc).le
  have nbb : ¬ b < b := lt_irrefl _
  have ncb : ¬ c < b := not_lt_of_ge bc.le
  have ncc : ¬ c < c := lt_irrefl _
  intro x hx y hy z hz hxy hyz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;> first | assumption | contradiction

private theorem card4 {a b c d : Point} (ab : a < b) (bc : b < c) (cd : c < d) :
    ({a, b, c, d} : Finset Point).card = 4 := by
  simp [Finset.card_insert_of_notMem, ab.ne, (ab.trans bc).ne, bc.ne, ((ab.trans bc).trans cd).ne, (bc.trans cd).ne, cd.ne]

set_option maxHeartbeats 1200000 in
private theorem on4 {g : Coloring} (hp : Packet g) {t : Bool} {a b c d : Point}
    (ab : a < b) (bc : b < c) (cd : c < d)
    (sabc : g a b c = t)
    (sbcd : g b c d = t) : On g t ({a, b, c, d} : Finset Point) := by
  obtain ⟨sabd, sacd⟩ := spread hp ab bc cd sabc sbcd
  have naa : ¬ a < a := lt_irrefl _
  have nba : ¬ b < a := not_lt_of_ge ab.le
  have nca : ¬ c < a := not_lt_of_ge (ab.trans bc).le
  have nda : ¬ d < a := not_lt_of_ge ((ab.trans bc).trans cd).le
  have nbb : ¬ b < b := lt_irrefl _
  have ncb : ¬ c < b := not_lt_of_ge bc.le
  have ndb : ¬ d < b := not_lt_of_ge (bc.trans cd).le
  have ncc : ¬ c < c := lt_irrefl _
  have ndc : ¬ d < c := not_lt_of_ge cd.le
  have ndd : ¬ d < d := lt_irrefl _
  intro x hx y hy z hz hxy hyz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl <;> first | assumption | contradiction

private theorem card5 {a b c d e : Point} (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) :
    ({a, b, c, d, e} : Finset Point).card = 5 := by
  simp [Finset.card_insert_of_notMem, ab.ne, (ab.trans bc).ne, bc.ne, ((ab.trans bc).trans cd).ne, (bc.trans cd).ne, cd.ne, (((ab.trans bc).trans cd).trans de).ne, ((bc.trans cd).trans de).ne, (cd.trans de).ne, de.ne]

set_option maxHeartbeats 1200000 in
private theorem on5 {g : Coloring} (hp : Packet g) {t : Bool} {a b c d e : Point}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (sabc : g a b c = t)
    (sbcd : g b c d = t)
    (scde : g c d e = t) : On g t ({a, b, c, d, e} : Finset Point) := by
  obtain ⟨sabd, sacd⟩ := spread hp ab bc cd sabc sbcd
  obtain ⟨sbce, sbde⟩ := spread hp bc cd de sbcd scde
  obtain ⟨sabe, sace⟩ := spread hp ab bc (cd.trans de) sabc sbce
  have sade := (spread hp (ab.trans bc) cd de sacd scde).2
  have naa : ¬ a < a := lt_irrefl _
  have nba : ¬ b < a := not_lt_of_ge ab.le
  have nca : ¬ c < a := not_lt_of_ge (ab.trans bc).le
  have nda : ¬ d < a := not_lt_of_ge ((ab.trans bc).trans cd).le
  have nea : ¬ e < a := not_lt_of_ge (((ab.trans bc).trans cd).trans de).le
  have nbb : ¬ b < b := lt_irrefl _
  have ncb : ¬ c < b := not_lt_of_ge bc.le
  have ndb : ¬ d < b := not_lt_of_ge (bc.trans cd).le
  have neb : ¬ e < b := not_lt_of_ge ((bc.trans cd).trans de).le
  have ncc : ¬ c < c := lt_irrefl _
  have ndc : ¬ d < c := not_lt_of_ge cd.le
  have nec : ¬ e < c := not_lt_of_ge (cd.trans de).le
  have ndd : ¬ d < d := lt_irrefl _
  have ned : ¬ e < d := not_lt_of_ge de.le
  have nee : ¬ e < e := lt_irrefl _
  intro x hx y hy z hz hxy hyz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | assumption | contradiction

private theorem card6 {a b c d e f : Point} (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f) :
    ({a, b, c, d, e, f} : Finset Point).card = 6 := by
  simp [Finset.card_insert_of_notMem, ab.ne, (ab.trans bc).ne, bc.ne, ((ab.trans bc).trans cd).ne, (bc.trans cd).ne, cd.ne, (((ab.trans bc).trans cd).trans de).ne, ((bc.trans cd).trans de).ne, (cd.trans de).ne, de.ne, ((((ab.trans bc).trans cd).trans de).trans ef).ne, (((bc.trans cd).trans de).trans ef).ne, ((cd.trans de).trans ef).ne, (de.trans ef).ne, ef.ne]

set_option maxHeartbeats 1200000 in
private theorem on6 {g : Coloring} (hp : Packet g) {t : Bool} {a b c d e f : Point}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f)
    (sabc : g a b c = t)
    (sbcd : g b c d = t)
    (scde : g c d e = t)
    (sdef : g d e f = t) : On g t ({a, b, c, d, e, f} : Finset Point) := by
  obtain ⟨sabd, sacd⟩ := spread hp ab bc cd sabc sbcd
  obtain ⟨sbce, sbde⟩ := spread hp bc cd de sbcd scde
  obtain ⟨scdf, scef⟩ := spread hp cd de ef scde sdef
  obtain ⟨sabe, sace⟩ := spread hp ab bc (cd.trans de) sabc sbce
  have sade := (spread hp (ab.trans bc) cd de sacd scde).2
  obtain ⟨sbcf, sbdf⟩ := spread hp bc cd (de.trans ef) sbcd scdf
  have sbef := (spread hp (bc.trans cd) de ef sbde sdef).2
  obtain ⟨sabf, sacf⟩ := spread hp ab bc ((cd.trans de).trans ef) sabc sbcf
  have sadf := (spread hp (ab.trans bc) cd (de.trans ef) sacd scdf).2
  have saef := (spread hp ((ab.trans bc).trans cd) de ef sade sdef).2
  have naa : ¬ a < a := lt_irrefl _
  have nba : ¬ b < a := not_lt_of_ge ab.le
  have nca : ¬ c < a := not_lt_of_ge (ab.trans bc).le
  have nda : ¬ d < a := not_lt_of_ge ((ab.trans bc).trans cd).le
  have nea : ¬ e < a := not_lt_of_ge (((ab.trans bc).trans cd).trans de).le
  have nfa : ¬ f < a := not_lt_of_ge ((((ab.trans bc).trans cd).trans de).trans ef).le
  have nbb : ¬ b < b := lt_irrefl _
  have ncb : ¬ c < b := not_lt_of_ge bc.le
  have ndb : ¬ d < b := not_lt_of_ge (bc.trans cd).le
  have neb : ¬ e < b := not_lt_of_ge ((bc.trans cd).trans de).le
  have nfb : ¬ f < b := not_lt_of_ge (((bc.trans cd).trans de).trans ef).le
  have ncc : ¬ c < c := lt_irrefl _
  have ndc : ¬ d < c := not_lt_of_ge cd.le
  have nec : ¬ e < c := not_lt_of_ge (cd.trans de).le
  have nfc : ¬ f < c := not_lt_of_ge ((cd.trans de).trans ef).le
  have ndd : ¬ d < d := lt_irrefl _
  have ned : ¬ e < d := not_lt_of_ge de.le
  have nfd : ¬ f < d := not_lt_of_ge (de.trans ef).le
  have nee : ¬ e < e := lt_irrefl _
  have nfe : ¬ f < e := not_lt_of_ge ef.le
  have nff : ¬ f < f := lt_irrefl _
  intro x hx y hy z hz hxy hyz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | contradiction

theorem semanticToLeaf
    (solve : ∀ g : Coloring, Packet g →
      g 6 7 8 = true → g 7 8 9 = false → g 6 7 9 = false → g 6 8 9 = false →
      g 4 5 6 = false → g 7 10 11 = false → g 5 7 9 = false →
      g 2 3 4 = true → g 10 11 12 = false → Outcome g) :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H3_R2_H1_R1.H3 := by
  intro g
  dsimp only
  intro hp no5 _ no6 hbase hbranch p0 p1
  obtain ⟨h678, h789, h679, h689, h456⟩ := hbase
  obtain ⟨h7_10_11, h579⟩ := hbranch
  rcases solve g hp h678 h789 h679 h689 h456 h7_10_11 h579 p0 p1 with h | h | h | h
  · obtain ⟨a,b,c,d,e,ab,bc,cd,de,s1,s2,s3⟩ := h
    exact False.elim (no5 ⟨{a,b,c,d,e}, card5 ab bc cd de,
      on5 hp ab bc cd de s1 s2 s3⟩)
  · obtain ⟨a,b,c,d,e,f,ab,bc,cd,de,ef,s1,s2,s3,s4⟩ := h
    exact False.elim (no6 ⟨{a,b,c,d,e,f}, card6 ab bc cd de ef,
      on6 hp ab bc cd de ef s1 s2 s3 s4⟩)
  · obtain ⟨a,b,x,y,u,v,ax,xy,yb,au,uv,vb,haxy,hxyb,hauv,huvb⟩ := h
    apply Or.inl
    refine ⟨a,b,{a,u,v,b},{a,x,y,b},ax.trans (xy.trans yb),
      by simp, by simp, by simp, by simp, ?_, ?_, ?_, card4 au uv vb, card4 ax xy yb⟩
    · intro q hq
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;> constructor <;>
        first | exact le_rfl | exact (ax.trans (xy.trans yb)).le | exact au.le | exact (uv.trans vb).le | exact (au.trans uv).le | exact vb.le | exact ax.le | exact (xy.trans yb).le | exact (ax.trans xy).le | exact yb.le
    · intro i hi j hj k hk ij jk _
      exact on4 hp au uv vb hauv huvb i hi j hj k hk ij jk
    · intro i hi j hj k hk ij jk _
      exact on4 hp ax xy yb haxy hxyb i hi j hj k hk ij jk
  · obtain ⟨a,b,x,u,v,w,ax,xb,au,uv,vw,wb,haxb,hauv,huvw,hvwb⟩ := h
    apply Or.inr
    refine ⟨a,b,{a,u,v,w,b},{a,x,b},ax.trans xb,
      by simp, by simp, by simp, by simp, ?_, ?_, ?_, card5 au uv vw wb, card3 ax xb⟩
    · intro q hq
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> constructor <;>
        first | exact le_rfl | exact (ax.trans xb).le | exact au.le | exact (uv.trans (vw.trans wb)).le | exact (au.trans uv).le | exact (vw.trans wb).le | exact (au.trans (uv.trans vw)).le | exact wb.le | exact ax.le | exact xb.le
    · intro i hi j hj k hk ij jk _
      exact on5 hp au uv vw wb hauv huvw hvwb i hi j hj k hk ij jk
    · intro i hi j hj k hk ij jk _
      exact on3 ax xb haxb i hi j hj k hk ij jk

end W138LeafBridge

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H3_R2_H1_R1.H3 := by
  apply W138LeafBridge.semanticToLeaf
  intro h hp h0 h1 h2 h3 h4 h5 h6 h7 h8
  apply W93Geom.finiteOutcome h hp
  intro u hu
  simp only [W93Geom.units, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8
