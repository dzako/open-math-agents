import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H3.R1.H2`

Verified kernel-checked V16 Trie-LRAT refutation (2171 original clauses, 476
learned clauses, 15391 unit-propagation hints, max 102 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2

private abbrev C := Fin 16 → Fin 16 → Fin 16 → Bool

private def Packet (fn : C) : Prop :=
  ∀ a b c d : Fin 16, a < b → b < c → c < d →
    (fn a b c = fn a b d ∧ fn a b d = fn a c d) ∨
    (fn a b c = fn a b d ∧ fn a c d = fn b c d) ∨
    (fn a b d = fn a c d ∧ fn a c d = fn b c d)

private def Mono (fn : C) : Prop :=
  ∀ a b c d : Fin 16, a < b → b < c → c < d →
    (fn a b c = fn a c d → fn a b d = fn a b c) ∧
    (fn a b d = fn b c d → fn a c d = fn a b d) ∧
    (fn a b c = fn b c d → fn a b d = fn a b c)

private def CupCap6 (fn : C) : Prop :=
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    fn a b c = true ∧ fn b c d = true ∧ fn c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    fn a b c = false ∧ fn b c d = false ∧ fn c d e = false ∧ fn d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    fn a x y = true ∧ fn x y b = true ∧ fn a u v = false ∧ fn u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    fn a x b = true ∧ fn a u v = false ∧ fn u v w = false ∧ fn v w b = false)

private lemma mono_of_packet {fn : C} (hp : Packet fn) : Mono fn := by
  intro a b c d hab hbc hcd
  rcases hp a b c d hab hbc hcd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ => h1.symm, fun _ => by rw [h2], fun _ => h1.symm⟩
  · exact ⟨fun _ => h1.symm, fun e => h2.trans e.symm, fun _ => h1.symm⟩
  · exact ⟨fun e => h1.trans e.symm, fun _ => h1.symm, fun e => (h1.trans h2).trans e.symm⟩

private inductive H
  | A | B | D | E | F | G | I | J | K | L | M | O | Q | R | S | T

private def H.toFin : H → Fin 16
  | .A => 0 | .B => 1 | .D => 2 | .E => 3 | .F => 4 | .G => 5 | .I => 6 | .J => 7
  | .K => 8 | .L => 9 | .M => 10 | .O => 11 | .Q => 12 | .R => 13 | .S => 14 | .T => 15

private def H.toNat : H → Nat
  | .A => 0 | .B => 1 | .D => 2 | .E => 3 | .F => 4 | .G => 5 | .I => 6 | .J => 7
  | .K => 8 | .L => 9 | .M => 10 | .O => 11 | .Q => 12 | .R => 13 | .S => 14 | .T => 15

private lemma H.toFin_val (x : H) : x.toFin.val = x.toNat := by cases x <;> rfl

private def H.ltb (x y : H) : Bool := decide (x.toNat < y.toNat)

private lemma H.lt_of_ltb {x y : H} (h : x.ltb y = true) : x.toFin < y.toFin := by
  change x.toFin.val < y.toFin.val
  rw [H.toFin_val, H.toFin_val]
  exact of_decide_eq_true h

private def H.succ : H → H × Bool
  | .A => (.B, false) | .B => (.D, false) | .D => (.E, false) | .E => (.F, false)
  | .F => (.G, false) | .G => (.I, false) | .I => (.J, false) | .J => (.K, false)
  | .K => (.L, false) | .L => (.M, false) | .M => (.O, false) | .O => (.Q, false)
  | .Q => (.R, false) | .R => (.S, false) | .S => (.T, false) | .T => (.A, true)

private inductive Cid
  | k (x y z : H)

private def cidSucc : Cid → Cid
  | .k x y z =>
      match z.succ with
      | (z', false) => .k x y z'
      | (z', true) =>
          match y.succ with
          | (y', false) => .k x y' z'
          | (y', true) => .k x.succ.1 y' z'

private inductive Lit
  | P (x y z : H)
  | N (x y z : H)

private def evalLit (fn : C) : Lit → Prop
  | .P x y z => fn x.toFin y.toFin z.toFin = true
  | .N x y z => fn x.toFin y.toFin z.toFin = false

private def negLit : Lit → Lit
  | .P x y z => .N x y z
  | .N x y z => .P x y z

private lemma evalLit_negLit (fn : C) (l : Lit) : evalLit fn (negLit l) ↔ ¬ evalLit fn l := by
  cases l <;> simp [evalLit, negLit]

private def EvalCl (fn : C) (cl : List Lit) : Prop :=
  ∃ l ∈ cl, evalLit fn l

-- Generic 16-way node (zero arithmetic!)
private structure V16 (α : Type) where
  xa : α
  xb : α
  xc : α
  xd : α
  xe : α
  xf : α
  xg : α
  xh : α
  xi : α
  xj : α
  xk : α
  xl : α
  xm : α
  xn : α
  xo : α
  xp : α

private def v16Const (v : α) : V16 α := ⟨v,v,v,v,v,v,v,v,v,v,v,v,v,v,v,v⟩

private def v16Get (t : V16 α) : H → α
  | .A => t.xa | .B => t.xb | .D => t.xc | .E => t.xd
  | .F => t.xe | .G => t.xf | .I => t.xg | .J => t.xh
  | .K => t.xi | .L => t.xj | .M => t.xk | .O => t.xl
  | .Q => t.xm | .R => t.xn | .S => t.xo | .T => t.xp

private def v16Set (t : V16 α) (k : H) (v : α) : V16 α :=
  match k with
  | .A => { t with xa := v } | .B => { t with xb := v } | .D => { t with xc := v } | .E => { t with xd := v }
  | .F => { t with xe := v } | .G => { t with xf := v } | .I => { t with xg := v } | .J => { t with xh := v }
  | .K => { t with xi := v } | .L => { t with xj := v } | .M => { t with xk := v } | .O => { t with xl := v }
  | .Q => { t with xm := v } | .R => { t with xn := v } | .S => { t with xo := v } | .T => { t with xp := v }

private lemma v16Get_const (v : α) (k : H) : v16Get (v16Const v) k = v := by cases k <;> rfl

private lemma v16All_set {α : Type} {P : H → α → Prop} {t : V16 α} {k : H} {v : α}
    (ht : ∀ j, P j (v16Get t j)) (hv : P k v) : ∀ j, P j (v16Get (v16Set t k v) j) := by
  intro j
  cases k <;> cases j <;> first | exact hv | exact ht _

-- 3-level 16-way optional trie (maps H × H × H → β with default d)
private inductive T1 (β : Type) | e | n (v : V16 β)
private inductive T2 (β : Type) | e | n (v : V16 (T1 β))
private inductive T3 (β : Type) | e | n (v : V16 (T2 β))

private def t1Get (d : β) : T1 β → H → β
  | .e, _ => d
  | .n v, k => v16Get v k

private def t2Get (d : β) : T2 β → H → H → β
  | .e, _, _ => d
  | .n v, j, k => t1Get d (v16Get v j) k

private def t3Get (d : β) : T3 β → H → H → H → β
  | .e, _, _, _ => d
  | .n v, i, j, k => t2Get d (v16Get v i) j k

private def t1Set (d : β) (t : T1 β) (k : H) (f : β → β) : T1 β :=
  match t with
  | .e => .n (v16Set (v16Const d) k (f d))
  | .n v => .n (v16Set v k (f (v16Get v k)))

private def t2Set (d : β) (t : T2 β) (j k : H) (f : β → β) : T2 β :=
  match t with
  | .e => .n (v16Set (v16Const .e) j (t1Set d .e k f))
  | .n v => .n (v16Set v j (t1Set d (v16Get v j) k f))

private def t3Set (d : β) (t : T3 β) (i j k : H) (f : β → β) : T3 β :=
  match t with
  | .e => .n (v16Set (v16Const .e) i (t2Set d .e j k f))
  | .n v => .n (v16Set v i (t2Set d (v16Get v i) j k f))

private lemma t1Set_pres {β : Type} {d : β} {P : H → β → Prop}
    (hd : ∀ k, P k d) {t : T1 β} (ht : ∀ k, P k (t1Get d t k))
    {k : H} {f : β → β} (hf : P k (f (t1Get d t k))) :
    ∀ k', P k' (t1Get d (t1Set d t k f) k') := by
  cases t with
  | e => exact v16All_set (fun j => by rw [v16Get_const]; exact hd j) hf
  | n v => exact v16All_set ht hf

private lemma t2Set_pres {β : Type} {d : β} {P : H → H → β → Prop}
    (hd : ∀ j k, P j k d) {t : T2 β} (ht : ∀ j k, P j k (t2Get d t j k))
    {j k : H} {f : β → β} (hf : P j k (f (t2Get d t j k))) :
    ∀ j' k', P j' k' (t2Get d (t2Set d t j k f) j' k') := by
  cases t with
  | e =>
    exact v16All_set (P := fun j' t1 => ∀ k', P j' k' (t1Get d t1 k'))
      (fun j' k' => by rw [v16Get_const]; exact hd j' k')
      (t1Set_pres (t := .e) (hd j) (fun k' => hd j k') hf)
  | n v =>
    exact v16All_set (P := fun j' t1 => ∀ k', P j' k' (t1Get d t1 k'))
      ht (t1Set_pres (hd j) (ht j) hf)

private lemma t3Set_pres {β : Type} {d : β} {P : H → H → H → β → Prop}
    (hd : ∀ i j k, P i j k d) {t : T3 β} (ht : ∀ i j k, P i j k (t3Get d t i j k))
    {i j k : H} {f : β → β} (hf : P i j k (f (t3Get d t i j k))) :
    ∀ i' j' k', P i' j' k' (t3Get d (t3Set d t i j k f) i' j' k') := by
  cases t with
  | e =>
    exact v16All_set (P := fun i' t2 => ∀ j' k', P i' j' k' (t2Get d t2 j' k'))
      (fun i' j' k' => by rw [v16Get_const]; exact hd i' j' k')
      (t2Set_pres (t := .e) (hd i) (fun j' k' => hd i j' k') hf)
  | n v =>
    exact v16All_set (P := fun i' t2 => ∀ j' k', P i' j' k' (t2Get d t2 j' k'))
      ht (t2Set_pres (hd i) (ht i) hf)

-- Assignment trie: Val records forced polarity for each (a, b, c)
private inductive Val | u | t | f | b

private def valOk (v : Bool) : Val → Prop
  | .u => True
  | .t => v = true
  | .f => v = false
  | .b => False

private def valSetT : Val → Val
  | .u => .t | .t => .t | _ => .b

private def valSetF : Val → Val
  | .u => .f | .f => .f | _ => .b

private def isFalseT : Val → Bool
  | .f => true | .b => true | _ => false

private def isFalseF : Val → Bool
  | .t => true | .b => true | _ => false

private abbrev BT := T3 Val

private def BTValid (fn : C) (bt : BT) : Prop :=
  ∀ i j k, valOk (fn i.toFin j.toFin k.toFin) (t3Get .u bt i j k)

private lemma btValid_e (fn : C) : BTValid fn .e := fun _ _ _ => trivial

private def hasFalse (bt : BT) : Lit → Bool
  | .P i j k => isFalseT (t3Get .u bt i j k)
  | .N i j k => isFalseF (t3Get .u bt i j k)

private def setLit (bt : BT) : Lit → BT
  | .P i j k => t3Set .u bt i j k valSetT
  | .N i j k => t3Set .u bt i j k valSetF

private lemma hasFalse_sound {fn : C} {bt : BT} {l : Lit}
    (hv : BTValid fn bt) (hf : hasFalse bt l = true) : ¬ evalLit fn l := by
  cases l with
  | P i j k =>
    have hok := hv i j k
    unfold hasFalse at hf
    cases hg : t3Get .u bt i j k with
    | u => simp [hg, isFalseT] at hf
    | t => simp [hg, isFalseT] at hf
    | f => simp [hg, valOk] at hok; simp [evalLit, hok]
    | b => simp [hg, valOk] at hok
  | N i j k =>
    have hok := hv i j k
    unfold hasFalse at hf
    cases hg : t3Get .u bt i j k with
    | u => simp [hg, isFalseF] at hf
    | f => simp [hg, isFalseF] at hf
    | t => simp [hg, valOk] at hok; simp [evalLit, hok]
    | b => simp [hg, valOk] at hok

private lemma btValid_setLit {fn : C} {bt : BT} {l : Lit}
    (hv : BTValid fn bt) (hl : evalLit fn l) : BTValid fn (setLit bt l) := by
  cases l with
  | P i j k =>
    apply t3Set_pres (fun _ _ _ => trivial) hv
    have hok := hv i j k
    cases hg : t3Get .u bt i j k <;> simp [hg, valOk, valSetT] at hok ⊢ <;> first | exact hl | (rw [hl] at hok; exact Bool.noConfusion hok)
  | N i j k =>
    apply t3Set_pres (fun _ _ _ => trivial) hv
    have hok := hv i j k
    cases hg : t3Get .u bt i j k <;> simp [hg, valOk, valSetF] at hok ⊢ <;> first | exact hl | (rw [hl] at hok; exact Bool.noConfusion hok)

-- Clause trie: maps Cid → Option (List Lit)
private abbrev CT := T3 (Option (List Lit))

private def CTValid (fn : C) (ct : CT) : Prop :=
  ∀ i j k, match t3Get none ct i j k with | none => True | some cl => EvalCl fn cl

private lemma ctValid_e (fn : C) : CTValid fn .e := fun _ _ _ => trivial

private def ctGet (ct : CT) : Cid → Option (List Lit)
  | .k x y z => t3Get none ct x y z

private def ctSet (ct : CT) : Cid → List Lit → CT
  | .k x y z, cl => t3Set none ct x y z (fun _ => some cl)

private lemma ctValid_set {fn : C} {ct : CT} {c : Cid} {cl : List Lit}
    (hct : CTValid fn ct) (hev : EvalCl fn cl) : CTValid fn (ctSet ct c cl) := by
  cases c with
  | k x y z =>
    exact t3Set_pres (d := (none : Option (List Lit)))
      (P := fun _ _ _ o => match o with | none => True | some c' => EvalCl fn c')
      (fun _ _ _ => trivial) hct hev

private inductive ScanRes | conf | unit (u : Lit) | open2

private def scanAux (bt : BT) : List Lit → Option Lit → ScanRes
  | [], none => .conf
  | [], some u => .unit u
  | l :: ls, cur =>
      match hasFalse bt l with
      | true => scanAux bt ls cur
      | false =>
          match cur with
          | none => scanAux bt ls (some l)
          | some _ => .open2

private lemma scanAux_some_ne_conf (bt : BT) : ∀ ls u, scanAux bt ls (some u) ≠ .conf
  | [], _ => by simp [scanAux]
  | l :: ls, u => by
    unfold scanAux
    cases hasFalse bt l
    · simp
    · exact scanAux_some_ne_conf bt ls u

private lemma scanAux_conf {fn : C} {bt : BT} (hv : BTValid fn bt) :
    ∀ ls, scanAux bt ls none = .conf → ∀ l ∈ ls, ¬ evalLit fn l
  | [], _, _, hl => absurd hl List.not_mem_nil
  | l :: ls, hsc, x, hx => by
    unfold scanAux at hsc
    cases hf : hasFalse bt l with
    | false => simp only [hf] at hsc; exact absurd hsc (scanAux_some_ne_conf bt ls l)
    | true =>
      simp only [hf] at hsc
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hasFalse_sound hv hf
      · exact scanAux_conf hv ls hsc x hxs

private lemma scanAux_unit_some {fn : C} {bt : BT} (hv : BTValid fn bt) :
    ∀ ls u0 u, scanAux bt ls (some u0) = .unit u → u = u0 ∧ ∀ l ∈ ls, ¬ evalLit fn l
  | [], u0, u, hsc => by simp [scanAux] at hsc; exact ⟨hsc.symm, fun _ hl => absurd hl List.not_mem_nil⟩
  | l :: ls, u0, u, hsc => by
    unfold scanAux at hsc
    cases hf : hasFalse bt l with
    | false => simp [hf] at hsc
    | true =>
      simp only [hf] at hsc
      obtain ⟨heq, hrest⟩ := scanAux_unit_some hv ls u0 u hsc
      refine ⟨heq, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hasFalse_sound hv hf
      · exact hrest x hxs

private lemma scanAux_unit_none {fn : C} {bt : BT} (hv : BTValid fn bt) :
    ∀ ls u, scanAux bt ls none = .unit u → u ∈ ls ∧ ∀ l ∈ ls, l ≠ u → ¬ evalLit fn l
  | [], u, hsc => by simp [scanAux] at hsc
  | l :: ls, u, hsc => by
    unfold scanAux at hsc
    cases hf : hasFalse bt l with
    | true =>
      simp only [hf] at hsc
      obtain ⟨hu, hrest⟩ := scanAux_unit_none hv ls u hsc
      refine ⟨List.Mem.tail _ hu, fun x hx hne => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hasFalse_sound hv hf
      · exact hrest x hxs hne
    | false =>
      simp only [hf] at hsc
      obtain ⟨heq, hrest⟩ := scanAux_unit_some hv ls l u hsc
      subst heq
      refine ⟨List.Mem.head _, fun x hx hne => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact absurd rfl hne
      · exact hrest x hxs

private def checkHints (ct : CT) : BT → List Cid → Bool
  | _, [] => false
  | bt, hid :: rest =>
      match ctGet ct hid with
      | none => false
      | some cl =>
          match scanAux bt cl none with
          | .conf => true
          | .unit u => checkHints ct (setLit bt u) rest
          | .open2 => false

private lemma checkHints_sound {fn : C} {ct : CT} (hct : CTValid fn ct) :
    ∀ hints bt, BTValid fn bt → checkHints ct bt hints = true → False
  | [], _, _, hc => by simp [checkHints] at hc
  | hid :: rest, bt, hv, hc => by
    unfold checkHints at hc
    cases hget : ctGet ct hid with
    | none => simp [hget] at hc
    | some cl =>
      simp only [hget] at hc
      have hev : EvalCl fn cl := by cases hid with | k x y z => have := hct x y z; dsimp [ctGet] at hget; rwa [hget] at this
      obtain ⟨w, hwmem, hwev⟩ := hev
      cases hsc : scanAux bt cl none with
      | conf => exact scanAux_conf hv cl hsc w hwmem hwev
      | unit u =>
        simp only [hsc] at hc
        obtain ⟨_, hrest⟩ := scanAux_unit_none hv cl u hsc
        have huev : evalLit fn u := by
          by_cases hwu : w = u
          · rwa [← hwu]
          · exact absurd hwev (hrest w hwmem hwu)
        exact checkHints_sound hct rest (setLit bt u) (btValid_setLit hv huev) hc
      | open2 => simp [hsc] at hc

private def assumeNeg : BT → List Lit → BT
  | bt, [] => bt
  | bt, l :: ls => assumeNeg (setLit bt (negLit l)) ls

private lemma assumeNeg_sound {fn : C} :
    ∀ ls bt, BTValid fn bt → (∀ l ∈ ls, ¬ evalLit fn l) → BTValid fn (assumeNeg bt ls)
  | [], _, hv, _ => hv
  | l :: ls, bt, hv, hne =>
    assumeNeg_sound ls (setLit bt (negLit l))
      (btValid_setLit hv ((evalLit_negLit fn l).mpr (hne l (List.Mem.head _))))
      (fun x hx => hne x (List.Mem.tail _ hx))

private def checkStep (ct : CT) (cl : List Lit) (hints : List Cid) : Bool :=
  checkHints ct (assumeNeg .e cl) hints

private lemma checkStep_sound {fn : C} {ct : CT} (hct : CTValid fn ct)
    {cl : List Lit} {hints : List Cid} (hc : checkStep ct cl hints = true) : EvalCl fn cl := by
  by_contra hne
  have hneg : ∀ l ∈ cl, ¬ evalLit fn l := fun l hl he => hne ⟨l, hl, he⟩
  exact checkHints_sound hct hints (assumeNeg .e cl) (assumeNeg_sound cl .e (btValid_e fn) hneg) hc

-- Original base clause specs using H directly
private inductive OrigSpec
  | m1F (a b c d : H) | m1T (a b c d : H)
  | m2F (a b c d : H) | m2T (a b c d : H)
  | m3F (a b c d : H) | m3T (a b c d : H)
  | k5 (a b c d e : H) | k6 (a b c d e f : H)
  | j44 (a b x y u v : H) | j35 (a b x u v w : H)

private def specClause : OrigSpec → Option (List Lit)
  | .m1F a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.P a b c, .P a c d, .N a b d] else none
  | .m1T a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.N a b c, .N a c d, .P a b d] else none
  | .m2F a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.P a b d, .P b c d, .N a c d] else none
  | .m2T a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.N a b d, .N b c d, .P a c d] else none
  | .m3F a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.P a b c, .P b c d, .N a b d] else none
  | .m3T a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.N a b c, .N b c d, .P a b d] else none
  | .k5 a b c d e => if a.ltb b && b.ltb c && c.ltb d && d.ltb e then some [.N a b c, .N b c d, .N c d e] else none
  | .k6 a b c d e f => if a.ltb b && b.ltb c && c.ltb d && d.ltb e && e.ltb f then some [.P a b c, .P b c d, .P c d e, .P d e f] else none
  | .j44 a b x y u v => if a.ltb x && x.ltb y && y.ltb b && a.ltb u && u.ltb v && v.ltb b then some [.N a x y, .N x y b, .P a u v, .P u v b] else none
  | .j35 a b x u v w => if a.ltb x && x.ltb b && a.ltb u && u.ltb v && v.ltb w && w.ltb b then some [.N a x b, .P a u v, .P u v w, .P v w b] else none

private lemma specClause_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn) {sp : OrigSpec} {cl : List Lit}
    (hs : specClause sp = some cl) : EvalCl fn cl := by
  cases sp with
  | m1F a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = false := by cases hv : fn a.toFin b.toFin c.toFin; rfl; exact absurd ⟨.P a b c, by simp, hv⟩ hne
      have h2 : fn a.toFin c.toFin d.toFin = false := by cases hv : fn a.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P a c d, by simp, hv⟩ hne
      have h1 : fn a.toFin b.toFin d.toFin = true := by cases hv : fn a.toFin b.toFin d.toFin; exact absurd ⟨.N a b d, by simp, hv⟩ hne; rfl
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).1 (h0.trans h2.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | m1T a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = true := by cases hv : fn a.toFin b.toFin c.toFin; exact absurd ⟨.N a b c, by simp, hv⟩ hne; rfl
      have h2 : fn a.toFin c.toFin d.toFin = true := by cases hv : fn a.toFin c.toFin d.toFin; exact absurd ⟨.N a c d, by simp, hv⟩ hne; rfl
      have h1 : fn a.toFin b.toFin d.toFin = false := by cases hv : fn a.toFin b.toFin d.toFin; rfl; exact absurd ⟨.P a b d, by simp, hv⟩ hne
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).1 (h0.trans h2.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | m2F a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin d.toFin = false := by cases hv : fn a.toFin b.toFin d.toFin; rfl; exact absurd ⟨.P a b d, by simp, hv⟩ hne
      have h3 : fn b.toFin c.toFin d.toFin = false := by cases hv : fn b.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P b c d, by simp, hv⟩ hne
      have h2 : fn a.toFin c.toFin d.toFin = true := by cases hv : fn a.toFin c.toFin d.toFin; exact absurd ⟨.N a c d, by simp, hv⟩ hne; rfl
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.1 (h1.trans h3.symm)
      rw [h1, h2] at this; exact Bool.noConfusion this
    · cases hs
  | m2T a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin d.toFin = true := by cases hv : fn a.toFin b.toFin d.toFin; exact absurd ⟨.N a b d, by simp, hv⟩ hne; rfl
      have h3 : fn b.toFin c.toFin d.toFin = true := by cases hv : fn b.toFin c.toFin d.toFin; exact absurd ⟨.N b c d, by simp, hv⟩ hne; rfl
      have h2 : fn a.toFin c.toFin d.toFin = false := by cases hv : fn a.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P a c d, by simp, hv⟩ hne
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.1 (h1.trans h3.symm)
      rw [h1, h2] at this; exact Bool.noConfusion this
    · cases hs
  | m3F a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = false := by cases hv : fn a.toFin b.toFin c.toFin; rfl; exact absurd ⟨.P a b c, by simp, hv⟩ hne
      have h3 : fn b.toFin c.toFin d.toFin = false := by cases hv : fn b.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P b c d, by simp, hv⟩ hne
      have h1 : fn a.toFin b.toFin d.toFin = true := by cases hv : fn a.toFin b.toFin d.toFin; exact absurd ⟨.N a b d, by simp, hv⟩ hne; rfl
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.2 (h0.trans h3.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | m3T a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = true := by cases hv : fn a.toFin b.toFin c.toFin; exact absurd ⟨.N a b c, by simp, hv⟩ hne; rfl
      have h3 : fn b.toFin c.toFin d.toFin = true := by cases hv : fn b.toFin c.toFin d.toFin; exact absurd ⟨.N b c d, by simp, hv⟩ hne; rfl
      have h1 : fn a.toFin b.toFin d.toFin = false := by cases hv : fn a.toFin b.toFin d.toFin; rfl; exact absurd ⟨.P a b d, by simp, hv⟩ hne
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.2 (h0.trans h3.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | k5 a b c d e =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨hab, hbc⟩, hcd⟩, hde⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin c.toFin = true := by cases hv : fn a.toFin b.toFin c.toFin; exact absurd ⟨.N a b c, by simp, hv⟩ hne; rfl
      have h2 : fn b.toFin c.toFin d.toFin = true := by cases hv : fn b.toFin c.toFin d.toFin; exact absurd ⟨.N b c d, by simp, hv⟩ hne; rfl
      have h3 : fn c.toFin d.toFin e.toFin = true := by cases hv : fn c.toFin d.toFin e.toFin; exact absurd ⟨.N c d e, by simp, hv⟩ hne; rfl
      exact hnc (Or.inl ⟨a.toFin, b.toFin, c.toFin, d.toFin, e.toFin, H.lt_of_ltb hab, H.lt_of_ltb hbc, H.lt_of_ltb hcd, H.lt_of_ltb hde, h1, h2, h3⟩)
    · cases hs
  | k6 a b c d e f =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨⟨hab, hbc⟩, hcd⟩, hde⟩, hef⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin c.toFin = false := by cases hv : fn a.toFin b.toFin c.toFin; rfl; exact absurd ⟨.P a b c, by simp, hv⟩ hne
      have h2 : fn b.toFin c.toFin d.toFin = false := by cases hv : fn b.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P b c d, by simp, hv⟩ hne
      have h3 : fn c.toFin d.toFin e.toFin = false := by cases hv : fn c.toFin d.toFin e.toFin; rfl; exact absurd ⟨.P c d e, by simp, hv⟩ hne
      have h4 : fn d.toFin e.toFin f.toFin = false := by cases hv : fn d.toFin e.toFin f.toFin; rfl; exact absurd ⟨.P d e f, by simp, hv⟩ hne
      exact hnc (Or.inr (Or.inl ⟨a.toFin, b.toFin, c.toFin, d.toFin, e.toFin, f.toFin, H.lt_of_ltb hab, H.lt_of_ltb hbc, H.lt_of_ltb hcd, H.lt_of_ltb hde, H.lt_of_ltb hef, h1, h2, h3, h4⟩))
    · cases hs
  | j44 a b x y u v =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨⟨⟨hax, hxy⟩, hyb⟩, hau⟩, huv⟩, hvb⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin x.toFin y.toFin = true := by cases hv : fn a.toFin x.toFin y.toFin; exact absurd ⟨.N a x y, by simp, hv⟩ hne; rfl
      have h2 : fn x.toFin y.toFin b.toFin = true := by cases hv : fn x.toFin y.toFin b.toFin; exact absurd ⟨.N x y b, by simp, hv⟩ hne; rfl
      have h3 : fn a.toFin u.toFin v.toFin = false := by cases hv : fn a.toFin u.toFin v.toFin; rfl; exact absurd ⟨.P a u v, by simp, hv⟩ hne
      have h4 : fn u.toFin v.toFin b.toFin = false := by cases hv : fn u.toFin v.toFin b.toFin; rfl; exact absurd ⟨.P u v b, by simp, hv⟩ hne
      exact hnc (Or.inr (Or.inr (Or.inl ⟨a.toFin, b.toFin, x.toFin, y.toFin, u.toFin, v.toFin, H.lt_of_ltb hax, H.lt_of_ltb hxy, H.lt_of_ltb hyb, H.lt_of_ltb hau, H.lt_of_ltb huv, H.lt_of_ltb hvb, h1, h2, h3, h4⟩)))
    · cases hs
  | j35 a b x u v w =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨⟨⟨hax, hxb⟩, hau⟩, huv⟩, hvw⟩, hwb⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin x.toFin b.toFin = true := by cases hv : fn a.toFin x.toFin b.toFin; exact absurd ⟨.N a x b, by simp, hv⟩ hne; rfl
      have h2 : fn a.toFin u.toFin v.toFin = false := by cases hv : fn a.toFin u.toFin v.toFin; rfl; exact absurd ⟨.P a u v, by simp, hv⟩ hne
      have h3 : fn u.toFin v.toFin w.toFin = false := by cases hv : fn u.toFin v.toFin w.toFin; rfl; exact absurd ⟨.P u v w, by simp, hv⟩ hne
      have h4 : fn v.toFin w.toFin b.toFin = false := by cases hv : fn v.toFin w.toFin b.toFin; rfl; exact absurd ⟨.P v w b, by simp, hv⟩ hne
      exact hnc (Or.inr (Or.inr (Or.inr ⟨a.toFin, b.toFin, x.toFin, u.toFin, v.toFin, w.toFin, H.lt_of_ltb hax, H.lt_of_ltb hxb, H.lt_of_ltb hau, H.lt_of_ltb huv, H.lt_of_ltb hvw, H.lt_of_ltb hwb, h1, h2, h3, h4⟩)))
    · cases hs

private def loadInit : CT → Cid → List (List Lit) → CT × Cid
  | ct, idx, [] => (ct, idx)
  | ct, idx, cl :: rest => loadInit (ctSet ct idx cl) (cidSucc idx) rest

private lemma loadInit_sound {fn : C} :
    ∀ cls ct idx, CTValid fn ct → (∀ cl ∈ cls, EvalCl fn cl) → CTValid fn (loadInit ct idx cls).1
  | [], _, _, hct, _ => hct
  | cl :: rest, ct, idx, hct, hev =>
    loadInit_sound rest (ctSet ct idx cl) (cidSucc idx)
      (ctValid_set hct (hev cl (List.Mem.head _)))
      (fun c hc => hev c (List.Mem.tail _ hc))

private def loadSpecs : CT → Cid → List OrigSpec → Option (CT × Cid)
  | ct, idx, [] => some (ct, idx)
  | ct, idx, sp :: rest =>
      match specClause sp with
      | none => none
      | some cl => loadSpecs (ctSet ct idx cl) (cidSucc idx) rest

private lemma loadSpecs_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn) :
    ∀ sps ct idx ct' idx', CTValid fn ct → loadSpecs ct idx sps = some (ct', idx') → CTValid fn ct'
  | [], ct, idx, ct', idx', hct, hl => by simp [loadSpecs] at hl; obtain ⟨rfl, _⟩ := hl; exact hct
  | sp :: rest, ct, idx, ct', idx', hct, hl => by
    unfold loadSpecs at hl
    cases hsp : specClause sp with
    | none => simp [hsp] at hl
    | some cl =>
      simp only [hsp] at hl
      exact loadSpecs_sound hm hnc rest _ _ ct' idx' (ctValid_set hct (specClause_sound hm hnc hsp)) hl

private inductive SpecTree
  | leaf (xs : List OrigSpec)
  | node (l r : SpecTree)

private def loadSpecTree (ct : CT) (idx : Cid) : SpecTree → Option (CT × Cid)
  | .leaf xs => loadSpecs ct idx xs
  | .node l r =>
      match loadSpecTree ct idx l with
      | none => none
      | some (ct', idx') => loadSpecTree ct' idx' r

private lemma loadSpecTree_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn) :
    ∀ tr ct idx ct' idx', CTValid fn ct → loadSpecTree ct idx tr = some (ct', idx') → CTValid fn ct'
  | .leaf xs, ct, idx, ct', idx', hct, hl => loadSpecs_sound hm hnc xs ct idx ct' idx' hct hl
  | .node l r, ct, idx, ct', idx', hct, hl => by
    unfold loadSpecTree at hl
    cases h1 : loadSpecTree ct idx l with
    | none => simp [h1] at hl
    | some p =>
      simp only [h1] at hl
      exact loadSpecTree_sound hm hnc r p.1 p.2 ct' idx' (loadSpecTree_sound hm hnc l ct idx p.1 p.2 hct h1) hl

private def runSteps : CT → Cid → List (List Lit × List Cid) → Option (CT × Cid × Bool)
  | ct, idx, [] => some (ct, idx, false)
  | ct, idx, (cl, hints) :: rest =>
      match checkStep ct cl hints with
      | false => none
      | true =>
          match cl with
          | [] => some (ct, idx, true)
          | _ :: _ => runSteps (ctSet ct idx cl) (cidSucc idx) rest

private lemma runSteps_sound {fn : C} :
    ∀ st ct idx ct' idx' done, CTValid fn ct →
      runSteps ct idx st = some (ct', idx', done) →
      if done then False else CTValid fn ct'
  | [], ct, idx, ct', idx', done, hct, hr => by
    simp [runSteps] at hr; obtain ⟨rfl, rfl, rfl⟩ := hr; exact hct
  | (cl, hints) :: rest, ct, idx, ct', idx', done, hct, hr => by
    unfold runSteps at hr
    cases hcs : checkStep ct cl hints with
    | false => simp [hcs] at hr
    | true =>
      simp only [hcs] at hr
      have hev := checkStep_sound hct hcs
      cases cl with
      | nil => obtain ⟨_, hm, _⟩ := hev; exact absurd hm List.not_mem_nil
      | cons l ls => exact runSteps_sound rest _ _ ct' idx' done (ctValid_set hct hev) hr

private inductive StepTree
  | leaf (xs : List (List Lit × List Cid))
  | node (l r : StepTree)

private def runStepTree (ct : CT) (idx : Cid) : StepTree → Option (CT × Cid × Bool)
  | .leaf xs => runSteps ct idx xs
  | .node l r =>
      match runStepTree ct idx l with
      | none => none
      | some (ct', idx', true) => some (ct', idx', true)
      | some (ct', idx', false) => runStepTree ct' idx' r

private lemma runStepTree_sound {fn : C} :
    ∀ tr ct idx ct' idx' done, CTValid fn ct →
      runStepTree ct idx tr = some (ct', idx', done) →
      if done then False else CTValid fn ct'
  | .leaf xs, ct, idx, ct', idx', done, hct, hr => runSteps_sound xs ct idx ct' idx' done hct hr
  | .node l r, ct, idx, ct', idx', done, hct, hr => by
    unfold runStepTree at hr
    cases h1 : runStepTree ct idx l with
    | none => simp [h1] at hr
    | some p =>
      rcases p with ⟨c1, i1, b1⟩
      simp only [h1] at hr
      have h1s := runStepTree_sound l ct idx c1 i1 b1 hct h1
      cases b1 with
      | true => exact False.elim h1s
      | false => exact runStepTree_sound r c1 i1 ct' idx' done h1s hr

private def checkProof (inits : List (List Lit)) (specs : SpecTree) (st : StepTree) : Bool :=
  let (ct1, i1) := loadInit .e (.k .A .A .A) inits
  match loadSpecTree ct1 i1 specs with
  | none => false
  | some (ct2, i2) =>
      match runStepTree ct2 i2 st with
      | some (_, _, true) => true
      | _ => false

private lemma checkProof_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn)
    {inits : List (List Lit)} {specs : SpecTree} {st : StepTree}
    (hinit : ∀ cl ∈ inits, EvalCl fn cl) (hchk : checkProof inits specs st = true) : False := by
  unfold checkProof at hchk
  have hct1 := loadInit_sound inits .e (.k .A .A .A) (ctValid_e fn) hinit
  cases hs : loadSpecTree (loadInit .e (.k .A .A .A) inits).1 (loadInit .e (.k .A .A .A) inits).2 specs with
  | none => simp [hs] at hchk
  | some p2 =>
    simp only [hs] at hchk
    have hct2 := loadSpecTree_sound hm hnc specs _ _ p2.1 p2.2 hct1 hs
    cases hr : runStepTree p2.1 p2.2 st with
    | none => simp [hr] at hchk
    | some p3 =>
      rcases p3 with ⟨c3, i3, b3⟩
      simp only [hr] at hchk
      cases b3 with
      | false => simp at hchk
      | true => exact runStepTree_sound st p2.1 p2.2 c3 i3 true hct2 hr

open H Lit Cid

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [P B D E], [P O R S], [N I L Q,N E F G], [N I L Q], [P E F G], [N F I L]]

private def sp0 : List (OrigSpec) := [
  .m3T A B D E, .m1F A B D F, .m1T A B D F, .m2F A B D F, .m3F A B D F, .m3T A B D F, .m3F A B D G, .m1F A B D I,
  .m2F A B D I, .m3F A B D I, .m3F A B D Q, .m2F A B E F, .m1T A B E G, .m3T A B E G, .m1T A B F G, .m1F A B F Q,
  .m3F A B F Q, .m1T A B G J, .m1F A D E F, .m2F A D E F, .m3F A D E F, .m1T A D E G, .m3F A D E I, .m2T A D F I,
  .m3T A D F I, .m3F A D F L, .m3F A D F M, .m2F A D F Q, .m3F A D F Q, .m1F A D G I, .m3F A D G Q, .m3F A D I L
]
private def sp1 : List (OrigSpec) := [
  .m3F A D I Q, .m3F A D J Q, .m3F A D L Q, .m2F A E F I, .m2T A E F I, .m2F A E F Q, .m3T A E G J, .m3F A E G Q,
  .m3T A E I J, .m1F A F G I, .m3F A F G I, .m3F A F I L, .m3F A F I Q, .m3F A F L M, .m3F A F L Q, .m2F A F M Q,
  .m3T A G I J, .m1T B D E F, .m3T B D E F, .m1T B D E G, .m2F B D E G, .m3T B D E G, .m3T B D E I, .m1T B D E J,
  .m3T B D E J, .m1T B D F G, .m3T B D F G, .m1T B D F I, .m2T B D F I, .m3F B D F I, .m3T B D F I, .m2F B D F L
]
private def sp2 : List (OrigSpec) := [
  .m3F B D F L, .m3F B D F M, .m2F B D F Q, .m3F B D F Q, .m1F B D G I, .m2T B D G I, .m3F B D G I, .m1T B D G J,
  .m1T B D G K, .m1T B D I J, .m3T B D I J, .m1F B D I K, .m3T B D I K, .m1F B D I L, .m2F B D I L, .m3F B D I L,
  .m3F B D I Q, .m3F B D L Q, .m1T B E F I, .m1T B E I J, .m3T B E I J, .m1F B F G I, .m3F B F G I, .m2T B F G K,
  .m2T B F I J, .m3T B F I J, .m1F B F I L, .m2F B F I L, .m3F B F I L, .m3F B F I M, .m3F B F I Q, .m3F B F L Q
]
private def sp3 : List (OrigSpec) := [
  .m3T B G I J, .m1F B G K L, .m3F B G K L, .m3T B J K O, .m3T B J M R, .m3T D E F G, .m1F D E F I, .m1F D E F L,
  .m2F D E F L, .m3F D E F L, .m1F D E F M, .m2F D E F M, .m1F D E F Q, .m2F D E F Q, .m3F D E F Q, .m1F D E G I,
  .m2F D E G I, .m3F D E G I, .m1F D E G J, .m3F D E G J, .m3T D E G J, .m1F D E G K, .m2F D E G L, .m1T D E I J,
  .m1F D E I K, .m1F D E I L, .m2F D E I L, .m3F D E I L, .m2F D E I M, .m2F D E I Q, .m3F D E I Q, .m1F D F G I
]
private def sp4 : List (OrigSpec) := [
  .m3F D F G I, .m2T D F G J, .m3T D F G J, .m3F D F G L, .m3T D F G L, .m1T D F I J, .m2T D F I J, .m3T D F I J,
  .m1F D F I K, .m3F D F I K, .m1F D F I L, .m2F D F I L, .m3F D F I L, .m1T D F I M, .m3F D F I M, .m2F D F I Q,
  .m3F D F I Q, .m3F D F K L, .m1F D F L M, .m2F D F L M, .m2T D F L M, .m3F D F L M, .m3T D F L M, .m1F D F L Q,
  .m3F D F L Q, .m3T D F L Q, .m2F D F L R, .m3F D F L R, .m3F D F M Q, .m2T D F Q R, .m3F D F Q R, .m3T D F Q R
]
private def sp5 : List (OrigSpec) := [
  .m1T D G I J, .m3T D G I J, .m2F D G I L, .m3F D G I L, .m2F D G I M, .m2F D G J L, .m2T D G J O, .m3T D G J O,
  .m2T D G L O, .m2T D G Q R, .m3T D G Q R, .m2F D I J K, .m2F D I K L, .m3F D I K L, .m3F D I L M, .m2T D I L O,
  .m2F D I L Q, .m3F D I L Q, .m3F D I O Q, .m2T D I Q R, .m3T D I Q R, .m2F D J K L, .m2T D J Q R, .m3T D J Q R,
  .m3T D K L M, .m2T D L M R, .m2T D L Q R, .m3T D L Q R, .m3F D M O Q, .m2F D M Q R, .m3F D M Q R, .m3F D Q R S
]
private def sp6 : List (OrigSpec) := [
  .m1T E F G I, .m1T E F G J, .m2T E F G J, .m1T E F I J, .m2T E F I J, .m3T E F I J, .m1T E F I K, .m2F E F I L,
  .m1T E F I M, .m2T E F J O, .m1F E F K L, .m2T E F L M, .m1T E F L O, .m3F E F L Q, .m1F E G I J, .m1T E G I J,
  .m2T E G I J, .m3T E G I J, .m1F E G I K, .m3F E G I K, .m3T E G I K, .m1T E G I L, .m2F E G I L, .m3F E G I L,
  .m3T E G I O, .m2F E G I Q, .m3F E G I Q, .m1F E G J K, .m2F E G J K, .m2T E G J K, .m3T E G J K, .m2T E G J M
]
private def sp7 : List (OrigSpec) := [
  .m3T E G J M, .m2T E G J O, .m3T E G J O, .m2T E G K O, .m3T E G K O, .m2T E G L O, .m1T E I J K, .m2F E I J K,
  .m1T E I J M, .m1T E I J O, .m2T E I J O, .m3F E I K L, .m1T E I K O, .m3T E I L M, .m2T E I L O, .m3T E I L O,
  .m2T E I M O, .m2F E J K L, .m3F E J K L, .m1T E J K M, .m2F E J K M, .m2T E J K M, .m3F E J K M, .m3T E J K M,
  .m1T E J K O, .m3T E J K O, .m3T E J L M, .m2T E J L O, .m3F E J M O, .m3T E J M O, .m2F E K M O, .m3T E K M O
]
private def sp8 : List (OrigSpec) := [
  .m2T F G I J, .m3T F G I J, .m1F F G I K, .m2T F G I K, .m1F F G I L, .m2T F G I L, .m1F F G I M, .m1F F G I Q,
  .m3F F G I Q, .m2F F G J K, .m1F F G J M, .m3F F I J K, .m2F F I J L, .m1T F I J M, .m3F F I J M, .m3T F I J M,
  .m1F F I K M, .m3F F I K M, .m1F F I L M, .m2F F I L M, .m3F F I L M, .m2F F I L Q, .m3F F I L Q, .m2F F I L R,
  .m3F F I L R, .m3F F I L T, .m2F F I M Q, .m2F F I O Q, .m2F F I Q R, .m2F F I Q T, .m3F F I Q T, .m2F F J K L
]
private def sp9 : List (OrigSpec) := [
  .m1F F J K O, .m1F F J O R, .m1T F L M Q, .m2F F L M Q, .m1F F L M R, .m3T F L M R, .m2F F L M T, .m3F F L M T,
  .m1F F L O R, .m2F F L O T, .m3F F L O T, .m1F F L Q R, .m2T F L Q R, .m2F F L R S, .m3F F L R S, .m2F F L R T,
  .m3F F L R T, .m1F F M O Q, .m3F F M O Q, .m1F F M O T, .m2F F M Q R, .m3F F M Q R, .m2F F Q R S, .m3F F Q R S,
  .m1T G I J K, .m2F G I J K, .m1T G I J L, .m1T G I J M, .m1T G I J O, .m2T G I J O, .m1F G I K L, .m2F G I K L
]
private def sp10 : List (OrigSpec) := [
  .m3F G I K L, .m2T G I K O, .m2F G I K Q, .m3F G I K Q, .m3T G I L M, .m1T G I L O, .m2T G I L O, .m3T G I L O,
  .m2F G I L Q, .m3F G I L Q, .m3F G I O Q, .m2F G J K L, .m3F G J K L, .m1T G J K M, .m2T G J K M, .m3F G J K M,
  .m3T G J K M, .m1F G J K O, .m1T G J K O, .m2T G J K O, .m3T G J K O, .m3T G J K Q, .m2F G J K R, .m3F G J K R,
  .m1F G J L M, .m1F G J L O, .m1T G J L O, .m3T G J L R, .m2T G J M O, .m3T G J M O, .m3T G J M R, .m2T G J O S
]
private def sp11 : List (OrigSpec) := [
  .m3T G J R S, .m1T G K L M, .m3T G K L M, .m3T G K L O, .m1F G K L Q, .m1T G K M R, .m2F G K M R, .m3F G L M O,
  .m3T G O Q R, .m2F I J K L, .m3F I J K L, .m1F I J K M, .m2F I J K M, .m3F I J K M, .m1F I J K O, .m3F I J K O,
  .m3F I J K Q, .m1F I J K R, .m2F I J K R, .m3F I J K R, .m1F I J L M, .m2F I J L M, .m2F I J L O, .m1F I J L Q,
  .m2F I J M O, .m2F I J M R, .m1F I J O R, .m1T I K L O, .m1F I K L Q, .m2T I K L Q, .m2T I K M O, .m3F I K M O
]
private def sp12 : List (OrigSpec) := [
  .m1F I K M R, .m2F I K M R, .m1F I K O R, .m2F I K O R, .m3F I K O R, .m2F I K O S, .m2T I K O S, .m3T I K O S,
  .m2F I K R S, .m2T I K R S, .m3T I K R S, .m1F I L M O, .m2T I L M O, .m3F I L M O, .m1T I L M Q, .m2F I L M Q,
  .m3T I L M Q, .m1F I L M R, .m2F I L M T, .m3F I L M T, .m1T I L O Q, .m3T I L O Q, .m1F I L Q R, .m3F I L Q R,
  .m2F I L Q S, .m3F I L Q S, .m2F I L Q T, .m3F I L Q T, .m3F I M Q R, .m2F I O Q T, .m3F I O Q T, .m1F J K L M
]
private def sp13 : List (OrigSpec) := [
  .m1F J K L O, .m3F J K L O, .m2F J K L Q, .m3F J K L Q, .m1F J K M O, .m1T J K M O, .m2T J K M O, .m3F J K M O,
  .m3T J K M O, .m2F J K M Q, .m1T J K M R, .m2T J K M R, .m3T J K M R, .m2T J K M S, .m3F J K O R, .m2T J K O S,
  .m3F J K O S, .m1T J K Q R, .m1T J K R S, .m2T J K R S, .m3T J K R S, .m2T J L M O, .m3F J L M T, .m1T J L O T,
  .m2F J M O R, .m3T J M O R, .m2T J M R S, .m3T J O Q R, .m3T J O R T, .m2T K L M O, .m3T K L M O, .m1T K L M Q
]
private def sp14 : List (OrigSpec) := [
  .m3T K L M Q, .m1T K L M R, .m3T K L M R, .m1T K L O Q, .m1T K L Q R, .m2T K L Q R, .m3T K L Q R, .m1F K L Q S,
  .m3T K M O Q, .m2F K M O R, .m3F K M O R, .m1F K M O S, .m2T K M O S, .m3T K M O S, .m2T K M O T, .m3T K M O T,
  .m1T K M Q R, .m2T K M R S, .m3T K M R S, .m1T K O Q R, .m3T K O Q R, .m2T K O Q S, .m2F K O Q T, .m3F K O Q T,
  .m2T K O R S, .m3T K O R S, .m3F K O R T, .m3T K O R T, .m2T K O S T, .m2F K Q R S, .m2T L M O Q, .m1F L M O R
]
private def sp15 : List (OrigSpec) := [
  .m3F L M O R, .m1T L M Q R, .m2F L M Q R, .m3F L M Q R, .m2F L M Q S, .m3F L M Q S, .m1T L M Q T, .m2F L M R S,
  .m1F L M R T, .m3T L M R T, .m2F L M S T, .m2F L O Q T, .m2F L O R T, .m3F L O R T, .m2F L O S T, .m3F L Q R S,
  .m3F L Q S T, .m1T M O Q R, .m3T M O Q R, .m3T M O Q S, .m2F M O Q T, .m3F M O Q T, .m2T M O R S, .m3T M O R S,
  .m2F M O R T, .m3F M O R T, .m3T M O R T, .m1F M O S T, .m2F M O S T, .m2T M O S T, .m1F M Q R S, .m2F M Q R S
]
private def sp16 : List (OrigSpec) := [
  .m2F M R S T, .m3F M R S T, .m2F O Q R S, .m3F O Q R S, .m1T O R S T, .m2F O R S T, .m3T O R S T, .m2F Q R S T,
  .m3F Q R S T, .k5 A B D E F, .k5 A B D E G, .k5 A B D E I, .k5 A B D E J, .k5 A B D E K, .k5 A B D E L, .k5 A B D E M,
  .k5 A B D E O, .k5 A B D F G, .k5 A B D F I, .k5 A B D F J, .k5 A B D F K, .k5 A B D F Q, .k5 A B D G J, .k5 A B D I J,
  .k5 A B D J K, .k5 A B D J O, .k5 A B D L O, .k5 A B E F G, .k5 A B E G J, .k5 A B E G K, .k5 A B E G M, .k5 A B E G O
]
private def sp17 : List (OrigSpec) := [
  .k5 A B E I J, .k5 A B E J K, .k5 A B E J M, .k5 A B E J O, .k5 A B E K O, .k5 A B E L O, .k5 A B F G J, .k5 A B F I J,
  .k5 A B G I J, .k5 A B G J M, .k5 A B G J O, .k5 A B G K O, .k5 A B J K O, .k5 A B J R S, .k5 A D E F G, .k5 A D E G J,
  .k5 A D E G K, .k5 A D E G O, .k5 A D E I J, .k5 A D E J K, .k5 A D E J M, .k5 A D E J O, .k5 A D E K M, .k5 A D E K O,
  .k5 A D F G J, .k5 A D F I J, .k5 A D F I K, .k5 A D F L M, .k5 A D G I J, .k5 A D G J K, .k5 A D G J O, .k5 A D G J S
]
private def sp18 : List (OrigSpec) := [
  .k5 A D G K O, .k5 A D G M O, .k5 A D I J M, .k5 A D I J O, .k5 A D I L O, .k5 A D J L O, .k5 A E F I J, .k5 A E G I J,
  .k5 A E G J K, .k5 A E G J M, .k5 A E G J O, .k5 A E G K M, .k5 A E G K O, .k5 A E G L O, .k5 A E I K M, .k5 A E I L R,
  .k5 A E J K M, .k5 A E J K O, .k5 A F G J K, .k5 A F G J M, .k5 A F G J O, .k5 A F I J L, .k5 A F I J M, .k5 A F I J O,
  .k5 A F I J Q, .k5 A F I M O, .k5 A F I Q R, .k5 A G I J M, .k5 A G I J O, .k5 A G I K R, .k5 A G I L O, .k5 A G J K O
]
private def sp19 : List (OrigSpec) := [
  .k5 A G J K S, .k5 A I J R S, .k5 A J K M O, .k5 A J K O S, .k5 A J K R S, .k5 B D E F G, .k5 B D E F J, .k5 B D E G I,
  .k5 B D E G J, .k5 B D E G K, .k5 B D E G M, .k5 B D E G O, .k5 B D E I J, .k5 B D E I K, .k5 B D E J K, .k5 B D E J M,
  .k5 B D E J O, .k5 B D E K M, .k5 B D E K O, .k5 B D E L M, .k5 B D E L O, .k5 B D E M O, .k5 B D E M Q, .k5 B D F G J,
  .k5 B D F G K, .k5 B D F G O, .k5 B D F I J, .k5 B D F I K, .k5 B D F I M, .k5 B D F I O, .k5 B D F I Q, .k5 B D F L M
]
private def sp20 : List (OrigSpec) := [
  .k5 B D F M R, .k5 B D F Q R, .k5 B D G I J, .k5 B D G J K, .k5 B D G J M, .k5 B D G J O, .k5 B D G K M, .k5 B D G K O,
  .k5 B D G L M, .k5 B D G L O, .k5 B D G M O, .k5 B D I J M, .k5 B D I J O, .k5 B D I K M, .k5 B D I K O, .k5 B D I K R,
  .k5 B D I K S, .k5 B D I L M, .k5 B D I L O, .k5 B D I M O, .k5 B D I Q R, .k5 B D J K M, .k5 B D J K O, .k5 B D J K R,
  .k5 B D J K S, .k5 B D J L M, .k5 B D J L O, .k5 B D J M O, .k5 B D J M S, .k5 B D J O S, .k5 B D K M O, .k5 B D K O S
]
private def sp21 : List (OrigSpec) := [
  .k5 B E F I J, .k5 B E G I J, .k5 B E G J K, .k5 B E G J M, .k5 B E G J O, .k5 B E G K M, .k5 B E G K O, .k5 B E G L O,
  .k5 B E G M O, .k5 B E G O S, .k5 B E I J M, .k5 B E I K M, .k5 B E I K O, .k5 B E I L M, .k5 B E I L O, .k5 B E J K M,
  .k5 B E J K O, .k5 B E J L M, .k5 B E J L O, .k5 B E J M O, .k5 B E K M O, .k5 B F G I O, .k5 B F G J M, .k5 B F G J O,
  .k5 B F G K O, .k5 B F I J M, .k5 B F I J O, .k5 B F I K M, .k5 B G I J M, .k5 B G I J O, .k5 B G I K M, .k5 B G I K O
]
private def sp22 : List (OrigSpec) := [
  .k5 B G I L M, .k5 B G I L O, .k5 B G I O S, .k5 B G J K M, .k5 B G J K O, .k5 B G J O S, .k5 B G K M O, .k5 B I J M O,
  .k5 B I K M O, .k5 B J K M O, .k5 B J K O S, .k5 B J K Q R, .k5 B J K R S, .k5 B J O R S, .k5 B K L Q T, .k5 D E G I J,
  .k5 D E G J K, .k5 D F G I J, .k5 D F G J K, .k5 D F G J M, .k5 D F G J O, .k5 D F G K M, .k5 D F I J M, .k5 D F I J O,
  .k5 D F I K M, .k5 D F I M O, .k5 D F J K O, .k5 D F K M O, .k5 D F L M O, .k5 D F L M R, .k5 D F L Q R, .k5 D F L Q T
]
private def sp23 : List (OrigSpec) := [
  .k5 D F M R S, .k5 D F O R S, .k5 D G I J M, .k5 D G I J O, .k5 D G I K M, .k5 D G I K O, .k5 D G I L M, .k5 D G I L O,
  .k5 D G I M O, .k5 D G I R S, .k5 D G J K M, .k5 D G J K O, .k5 D G J M O, .k5 D G J R S, .k5 D I K L M, .k5 D I K M O,
  .k5 D I K R S, .k5 D I L M O, .k5 D I L M R, .k5 D I L O R, .k5 D I M R S, .k5 D I O R S, .k5 D J K M O, .k5 D J L M O,
  .k5 D J L Q R, .k5 D J M R S, .k5 D K L Q R, .k5 D K L Q T, .k5 D K M R S, .k5 D M O Q S, .k5 E F G I J, .k5 E F G J K
]
private def sp24 : List (OrigSpec) := [
  .k5 E F G J M, .k5 E F G J O, .k5 E F G K M, .k5 E F G K O, .k5 E F I J M, .k5 E F I J O, .k5 E F I K M, .k5 E F I K O,
  .k5 E F I K R, .k5 E F I K S, .k5 E F I M O, .k5 E F I M S, .k5 E F I O S, .k5 E F J K M, .k5 E F J K O, .k5 E F J M O,
  .k5 E F K M O, .k5 E F K O S, .k5 E F L M R, .k5 E F L M S, .k5 E F L Q R, .k5 E F M O S, .k5 E F O R S, .k5 E G I J M,
  .k5 E G I J O, .k5 E G I J R, .k5 E G I J S, .k5 E G I K M, .k5 E G I K O, .k5 E G I K R, .k5 E G I K S, .k5 E G I L M
]
private def sp25 : List (OrigSpec) := [
  .k5 E G I L O, .k5 E G I M O, .k5 E G I M S, .k5 E G I O S, .k5 E G I Q R, .k5 E G J K M, .k5 E G J K O, .k5 E G J K Q,
  .k5 E G J K R, .k5 E G J K S, .k5 E G J L M, .k5 E G J L O, .k5 E G J M O, .k5 E G J M S, .k5 E G J O R, .k5 E G J O S,
  .k5 E G J Q R, .k5 E G J R S, .k5 E G J S T, .k5 E G K L M, .k5 E G K M O, .k5 E G K M R, .k5 E G K O S, .k5 E G K Q R,
  .k5 E G K Q S, .k5 E G K R S, .k5 E G L M O, .k5 E G L Q R, .k5 E G L Q T, .k5 E G M O S, .k5 E G M R S, .k5 E I J R S
]
private def sp26 : List (OrigSpec) := [
  .k5 E I K L M, .k5 E I K M O, .k5 E I K O S, .k5 E I K R S, .k5 E I L M O, .k5 E I L M Q, .k5 E I L M R, .k5 E I L O Q,
  .k5 E I L O R, .k5 E I L O S, .k5 E I M O S, .k5 E I M R S, .k5 E I O R S, .k5 E J K M O, .k5 E J K M S, .k5 E J K O R,
  .k5 E J K O S, .k5 E J K O T, .k5 E J K Q R, .k5 E J K Q S, .k5 E J K R S, .k5 E J K S T, .k5 E J L M O, .k5 E J L M R,
  .k5 E J M O R, .k5 E J M O S, .k5 E J M O T, .k5 E J M Q R, .k5 E J M R S, .k5 E J M S T, .k5 E J O R S, .k5 E J O S T
]
private def sp27 : List (OrigSpec) := [
  .k5 E K L M O, .k5 E K L M R, .k5 E K L Q R, .k5 E K L Q S, .k5 E K L R S, .k5 E K M O T, .k5 E K M Q R, .k5 E K M R S,
  .k5 E K M R T, .k5 E K O Q R, .k5 E K O Q S, .k5 E K O R S, .k5 E K O S T, .k5 E M O R S, .k5 E O R S T, .k5 F K O R S,
  .k5 G I J M O, .k5 G I J M S, .k5 G I J O S, .k5 G I J R S, .k5 G I K L M, .k5 G I K M O, .k5 G I K O S, .k5 G I K R S,
  .k5 G I L M O, .k5 G I L M Q, .k5 G I L M R, .k5 G I L M S, .k5 G I L O S, .k5 G I L O T, .k5 G I L R S, .k5 G I L R T
]
private def sp28 : List (OrigSpec) := [
  .k5 G I M O S, .k5 G I M R S, .k5 G I M S T, .k5 G I O R S, .k5 G I O S T, .k5 G I R S T, .k5 G J K M O, .k5 G J K M R,
  .k5 G J K M S, .k5 G J K O R, .k5 G J K O S, .k5 G J K O T, .k5 G J K Q R, .k5 G J K Q S, .k5 G J K Q T, .k5 G J K R S,
  .k5 G J K S T, .k5 G J L M O, .k5 G J L Q R, .k5 G J M O S, .k5 G J M O T, .k5 G J M Q R, .k5 G J M R S, .k5 G J M S T,
  .k5 G J O R S, .k5 G J O S T, .k5 G J R S T, .k5 G K L M O, .k5 G K L Q R, .k5 G K L Q S, .k5 G K L Q T, .k5 G K M O S
]
private def sp29 : List (OrigSpec) := [
  .k5 G K M O T, .k5 G K M Q R, .k5 G K M R S, .k5 G K O Q R, .k5 G K O Q S, .k5 G K O R S, .k5 G K O S T, .k5 G K R S T,
  .k5 G L M O S, .k5 G L M Q R, .k5 G M O Q R, .k5 G M O R S, .k5 G M O S T, .k5 G O R S T, .k5 I K L M O, .k5 I K L Q T,
  .k5 I K M O S, .k5 I K M R S, .k5 I K O R S, .k5 I L M O T, .k5 I L M R S, .k5 I L O R S, .k5 I L R S T, .k5 I M O R S,
  .k5 I M R S T, .k5 I O R S T, .k5 J K M O S, .k5 J K M O T, .k5 J K M Q R, .k5 J K M R S, .k5 J K M S T, .k5 J K O Q R
]
private def sp30 : List (OrigSpec) := [
  .k5 J K O Q S, .k5 J K O R S, .k5 J K O S T, .k5 J K R S T, .k5 J L M Q R, .k5 J L M R S, .k5 J M O Q R, .k5 J M O Q S,
  .k5 J M O R S, .k5 J M O S T, .k5 J M R S T, .k5 J O R S T, .k5 K L M O Q, .k5 K L M O R, .k5 K L M O S, .k5 K L M O T,
  .k5 K L M Q R, .k5 K L M Q S, .k5 K L M R S, .k5 K L M R T, .k5 K L Q R T, .k5 K L Q S T, .k5 K L R S T, .k5 K M O Q R,
  .k5 K M O Q S, .k5 K M O R S, .k5 K M Q S T, .k5 K M R S T, .k5 K O R S T, .k5 M O R S T, .k6 A B D F I L, .k6 A B D F L M
]
private def sp31 : List (OrigSpec) := [
  .k6 A B D F L Q, .k6 A B D F L T, .k6 A B D F M Q, .k6 A B D F M S, .k6 A B D F M T, .k6 A B D F O Q, .k6 A B D F Q R, .k6 A B D F Q S,
  .k6 A B D F Q T, .k6 A B D F R S, .k6 A B D F R T, .k6 A B D F S T, .k6 A B D G I L, .k6 A B D G I Q, .k6 A B D G L Q, .k6 A B D I L Q,
  .k6 A B D I M Q, .k6 A B D I O Q, .k6 A B D I Q T, .k6 A B D J K L, .k6 A B D J L Q, .k6 A B D K L Q, .k6 A B D L M Q, .k6 A B D L O Q,
  .k6 A B D L Q T, .k6 A B D L R S, .k6 A B D L S T, .k6 A B D M Q R, .k6 A B D Q R S, .k6 A B D Q S T, .k6 A B E F L Q, .k6 A B E G L Q
]
private def sp32 : List (OrigSpec) := [
  .k6 A B E I K L, .k6 A B E I L Q, .k6 A B F I L M, .k6 A B F I L Q, .k6 A B F K O Q, .k6 A B F L M Q, .k6 A B F L O Q, .k6 A B F L Q T,
  .k6 A B F L R S, .k6 A B F L R T, .k6 A B F M R S, .k6 A B F M S T, .k6 A B F Q R S, .k6 A B F Q S T, .k6 A B G I L Q, .k6 A B I J K L,
  .k6 A B M Q R S, .k6 A B Q R S T, .k6 A D E F L Q, .k6 A D E I L Q, .k6 A D E K L Q, .k6 A D F G I L, .k6 A D F I L M, .k6 A D F I L Q,
  .k6 A D F K L Q, .k6 A D F L M Q, .k6 A D F L M T, .k6 A D F L Q T, .k6 A D F L R S, .k6 A D F Q R S, .k6 A D F Q R T, .k6 A D F Q S T
]
private def sp33 : List (OrigSpec) := [
  .k6 A D G I L Q, .k6 A D G K M Q, .k6 A D I K L Q, .k6 A D I K M Q, .k6 A D I L M Q, .k6 A D I L Q T, .k6 A D I L R S, .k6 A D L M O Q,
  .k6 A D L M O R, .k6 A D M Q R S, .k6 A D Q R S T, .k6 A E F K M Q, .k6 A E F L Q T, .k6 A E F Q R S, .k6 A E G I K L, .k6 A E G I L Q,
  .k6 A E G I M Q, .k6 A E G I M S, .k6 A E G I Q T, .k6 A E G J K L, .k6 A E G K L Q, .k6 A E G K M Q, .k6 A E I J K L, .k6 A E I L R S,
  .k6 A F G I L Q, .k6 A F G I Q T, .k6 A F G K L Q, .k6 A F I J K L, .k6 A F I K L Q, .k6 A F I K M Q, .k6 A F I K O Q, .k6 A F I L M Q
]
private def sp34 : List (OrigSpec) := [
  .k6 A F I L M S, .k6 A F I L M T, .k6 A F I L Q R, .k6 A F I L Q S, .k6 A F I L Q T, .k6 A F I L R S, .k6 A F I Q R S, .k6 A F L M O Q,
  .k6 A F L M O R, .k6 A F L M R S, .k6 A F M Q R S, .k6 A F Q R S T, .k6 A G I L M Q, .k6 A G I L M T, .k6 A G I L Q T, .k6 A G I Q R S,
  .k6 A M Q R S T, .k6 B D F G I L, .k6 B D F I L Q, .k6 B D F J K L, .k6 B D F J M O, .k6 B D F L M O, .k6 B D F L M Q, .k6 B D F L M T,
  .k6 B D F L O Q, .k6 B D F L O R, .k6 B D F L Q S, .k6 B D F L Q T, .k6 B D F L R S, .k6 B D F L R T, .k6 B D F M Q R, .k6 B D F O R T
]
private def sp35 : List (OrigSpec) := [
  .k6 B D F Q R S, .k6 B D F Q S T, .k6 B D F R S T, .k6 B D G I L Q, .k6 B D G I M Q, .k6 B D G I M T, .k6 B D G I Q T, .k6 B D G J K L,
  .k6 B D I K M Q, .k6 B D I L M Q, .k6 B D I L Q S, .k6 B D I L Q T, .k6 B D I L R T, .k6 B D I Q R T, .k6 B D L M O Q, .k6 B D M Q R S,
  .k6 B D Q R S T, .k6 B E F I L Q, .k6 B E F L Q T, .k6 B E F L R S, .k6 B E F M Q R, .k6 B E F Q R S, .k6 B E G I K Q, .k6 B E G I L Q,
  .k6 B E G I M T, .k6 B E G I O Q, .k6 B E G I Q T, .k6 B E G J K L, .k6 B E I J K M, .k6 B E I L Q T, .k6 B E J K L Q, .k6 B F G I L Q
]
private def sp36 : List (OrigSpec) := [
  .k6 B F G K L Q, .k6 B F I J K L, .k6 B F I L M Q, .k6 B F I L Q T, .k6 B F I L R S, .k6 B F I Q R S, .k6 B F L M O Q, .k6 B F L O R T,
  .k6 B F M Q R S, .k6 B F Q R S T, .k6 B I J K L Q, .k6 B M Q R S T, .k6 D E F I L M, .k6 D E F I L Q, .k6 D E F J K L, .k6 D E F K L Q,
  .k6 D E F K M Q, .k6 D E F L M Q, .k6 D E F L M R, .k6 D E F L M T, .k6 D E F L O Q, .k6 D E F L Q S, .k6 D E F L Q T, .k6 D E F L R S,
  .k6 D E F L R T, .k6 D E F Q R S, .k6 D E F Q S T, .k6 D E G I K L, .k6 D E G I K Q, .k6 D E G I K R, .k6 D E G I L Q, .k6 D E G I M Q
]
private def sp37 : List (OrigSpec) := [
  .k6 D E G I M T, .k6 D E G I O Q, .k6 D E G I Q R, .k6 D E G I Q S, .k6 D E G I Q T, .k6 D E G J K L, .k6 D E G J L Q, .k6 D E G J O R,
  .k6 D E G K L Q, .k6 D E G M R S, .k6 D E I J K L, .k6 D E I K L Q, .k6 D E I K M Q, .k6 D E I K O Q, .k6 D E I L M Q, .k6 D E I L M T,
  .k6 D E I L Q S, .k6 D E I L Q T, .k6 D E I L R S, .k6 D E I M O Q, .k6 D E J K L Q, .k6 D E J O R T, .k6 D E K M O R, .k6 D E K O R T,
  .k6 D E K O S T, .k6 D E L O R T, .k6 D E M Q R S, .k6 D E Q R S T, .k6 D F G I L Q, .k6 D F G I Q T, .k6 D F G J K L, .k6 D F G J L Q
]
private def sp38 : List (OrigSpec) := [
  .k6 D F G J M Q, .k6 D F G J O R, .k6 D F G K L Q, .k6 D F G L Q T, .k6 D F I J K L, .k6 D F I K L Q, .k6 D F I K M Q, .k6 D F I L M Q,
  .k6 D F I L M R, .k6 D F I L M T, .k6 D F I L Q R, .k6 D F I L Q S, .k6 D F I L Q T, .k6 D F I L R S, .k6 D F I L R T, .k6 D F I L S T,
  .k6 D F I M O Q, .k6 D F I M O R, .k6 D F I M R S, .k6 D F I M R T, .k6 D F I O R T, .k6 D F I O S T, .k6 D F I Q R S, .k6 D F I Q S T,
  .k6 D F I R S T, .k6 D F J K L Q, .k6 D F J K M Q, .k6 D F J O R T, .k6 D F L M O Q, .k6 D F L M O R, .k6 D F L M Q S, .k6 D F L M Q T
]
private def sp39 : List (OrigSpec) := [
  .k6 D F L M R S, .k6 D F L O Q T, .k6 D F L O R T, .k6 D F L O S T, .k6 D F M Q R S, .k6 D F M R S T, .k6 D F Q R S T, .k6 D G I K L Q,
  .k6 D G I L M Q, .k6 D G I L Q T, .k6 D G I Q R S, .k6 D G J K L Q, .k6 D G J L M Q, .k6 D I J K L Q, .k6 D I J K M Q, .k6 D I M R S T,
  .k6 D I Q R S T, .k6 D J K L Q T, .k6 D L Q R S T, .k6 D M Q R S T, .k6 E F Q R S T, .k6 E G I K L Q, .k6 E G I L Q T, .k6 E G I Q R S,
  .k6 E G J K L Q, .k6 E G J K O R, .k6 E G K O S T, .k6 E G L O R T, .k6 E I J K L Q, .k6 E I J K Q T, .k6 E I J O R T, .k6 E J K L Q T
]
private def sp40 : List (OrigSpec) := [
  .k6 E M Q R S T, .k6 F G I K L Q, .k6 F G I K M Q, .k6 F G I L M Q, .k6 F G I L M T, .k6 F G I L Q S, .k6 F G I L Q T, .k6 F G I L R S,
  .k6 F G I L R T, .k6 F G I M O Q, .k6 F G I M R S, .k6 F G I M R T, .k6 F G I O R T, .k6 F G I Q R S, .k6 F G J K L Q, .k6 F G J K M Q,
  .k6 F G J K M R, .k6 F G J K Q T, .k6 F G J L M Q, .k6 F G J L M T, .k6 F G J L R S, .k6 F G J M O R, .k6 F G J M Q T, .k6 F G J O R T,
  .k6 F G K M Q T, .k6 F G L M O Q, .k6 F G L O R T, .k6 F G L O S T, .k6 F G M Q R S, .k6 F G Q R S T, .k6 F I J K L Q, .k6 F I J K L R
]
private def sp41 : List (OrigSpec) := [
  .k6 F I J K L T, .k6 F I J K M O, .k6 F I J K M Q, .k6 F I J K M R, .k6 F I J K O Q, .k6 F I J K O R, .k6 F I J K O S, .k6 F I J K Q T,
  .k6 F I J L M Q, .k6 F I J L M T, .k6 F I J L Q S, .k6 F I J L Q T, .k6 F I J L R S, .k6 F I J M O Q, .k6 F I J M Q T, .k6 F I J O R T,
  .k6 F I J O S T, .k6 F I J R S T, .k6 F I K M Q T, .k6 F I K O S T, .k6 F I K Q R S, .k6 F I K R S T, .k6 F I L M Q S, .k6 F I L M Q T,
  .k6 F I L M R S, .k6 F I L M R T, .k6 F I L Q R S, .k6 F I L Q S T, .k6 F I L R S T, .k6 F I M Q R S, .k6 F I M R S T, .k6 F I Q R S T
]
private def sp42 : List (OrigSpec) := [
  .k6 F J K L Q S, .k6 F J K M Q T, .k6 F J K M S T, .k6 F L M O Q T, .k6 F L M O R T, .k6 F L M O S T, .k6 F L M Q R S, .k6 F L M R S T,
  .k6 F M Q R S T, .k6 G I L Q R S, .k6 G I Q R S T, .k6 G J K L Q T, .k6 G J K O S T, .k6 G J L O R T, .k6 I J K L Q T, .k6 I J K L S T,
  .k6 I J K M O Q, .k6 I J K M O R, .k6 I J K M R T, .k6 I J K O Q T, .k6 I J K O R T, .k6 I J K O S T, .k6 I J K Q R S, .k6 I J K R S T,
  .k6 I J L O R T, .k6 I J L O S T, .k6 I J M O Q T, .k6 I J M O R T, .k6 I J M O S T, .k6 I J Q R S T, .k6 I K M O R T, .k6 I K Q R S T
]
private def sp43 : List (OrigSpec) := [
  .k6 I L M O R T, .k6 I L M R S T, .k6 I L Q R S T, .k6 I M Q R S T, .k6 J K M R S T, .k6 L M Q R S T, .j44 A G B F B D, .j44 A G D F B E,
  .j44 A I B D E G, .j44 A I B F D G, .j44 A I B F E G, .j44 A I D E B G, .j44 A I D F B E, .j44 A I D F B G, .j44 A I D F E G, .j35 A I D B E G,
  .j35 A I F B D F, .j35 A I F B D G, .j35 A I F B E G, .j35 A I F D E G, .j44 A J B D E G, .j44 A J D E B G, .j44 A J D F B E, .j44 A J D F E G,
  .j44 A J D I B E, .j44 A J D I B G, .j44 A J F G B D, .j44 A J F I B D, .j44 A J F I B E, .j44 A J F I D E, .j44 A J F I E G, .j44 A J G I B D
]
private def sp44 : List (OrigSpec) := [
  .j44 A K B D E G, .j44 A K D E B G, .j44 A K D F B E, .j44 A K D F E G, .j44 A K F G B D, .j44 A K F I B E, .j44 A K F I E G, .j44 A L B D E F,
  .j44 A L B D J K, .j44 A L B F D G, .j44 A L D F F I, .j44 A L D F J K, .j35 A L D B E K, .j35 A L D B G K, .j35 A L D B J K, .j35 A L D I J K,
  .j35 A L F B D J, .j35 A L F B D K, .j35 A L F E G J, .j44 A M D F E G, .j44 A M D I E G, .j44 A M F I E G, .j35 A M B D F L, .j35 A M B E G I,
  .j35 A M D B E F, .j35 A M D F I L, .j35 A M F B D G, .j35 A M F B D I, .j35 A M F G I L, .j44 A Q B D D F, .j44 A Q B D E F, .j44 A Q D F F I
]
private def sp45 : List (OrigSpec) := [
  .j35 A Q B D F L, .j35 A Q B E F L, .j35 A Q B E G K, .j35 A Q B E G L, .j35 A Q B E I L, .j35 A Q D B D L, .j35 A Q D B E F, .j35 A Q D B F L,
  .j35 A Q D B G L, .j35 A Q D D F L, .j35 A Q D E F L, .j35 A Q D E G K, .j35 A Q D E I L, .j35 A Q D F I L, .j35 A Q D G I K, .j35 A Q D G I L,
  .j35 A Q D J K L, .j35 A Q F B D F, .j35 A Q F B D G, .j35 A Q F B D I, .j35 A Q F B D L, .j35 A Q F B G I, .j35 A Q F D G L, .j35 A Q F D I L,
  .j35 A Q F F I L, .j35 A Q F G I L, .j35 A Q F G J L, .j35 A Q F J K L, .j35 A Q M B D F, .j35 A Q M D F L, .j35 A Q M F I L, .j44 B I D F E G
]
private def sp46 : List (OrigSpec) := [
  .j44 B J D F E G, .j44 B J D I E G, .j44 B J F I D F, .j44 B J F I D G, .j44 B J F I E G, .j44 B K D E G I, .j44 B K D F E G, .j44 B K D F G I,
  .j44 B K D F G J, .j44 B K D I E G, .j44 B K D I E J, .j44 B K E F G J, .j44 B K F I E G, .j44 B L D E G J, .j44 B L D F E J, .j44 B L D F E K,
  .j44 B L D F G J, .j44 B L D F G K, .j44 B L D F J K, .j35 B L D E G K, .j35 B L D E I K, .j35 B L D E J K, .j35 B L D G I K, .j35 B L D G J K,
  .j35 B L F D I K, .j35 B L F D J K, .j35 B L F E G J, .j35 B L F E G K, .j35 B L F E I K, .j35 B L F E J K, .j35 B L F G J K, .j35 B L F I J K
]
private def sp47 : List (OrigSpec) := [
  .j44 B M D F G J, .j44 B M D I E J, .j44 B M D L E J, .j44 B M F L E J, .j44 B M F L J K, .j35 B M D D I K, .j35 B M D E G I, .j35 B M D E I L,
  .j35 B M D E J K, .j35 B M D F I L, .j35 B M F D G I, .j35 B M F D I K, .j35 B M F D J K, .j35 B M F D J L, .j35 B M F G I L, .j44 B O G L J M,
  .j35 B Q D D F L, .j35 B Q D D I L, .j35 B Q D E F L, .j35 B Q D E G I, .j35 B Q D E G L, .j35 B Q D E I L, .j35 B Q D E L M, .j35 B Q D F I L,
  .j35 B Q D G I K, .j35 B Q D G I L, .j35 B Q F D F L, .j35 B Q F D G I, .j35 B Q F D G L, .j35 B Q F D G O, .j35 B Q F D I L, .j35 B Q F D J L
]
private def sp48 : List (OrigSpec) := [
  .j35 B Q F D L M, .j35 B Q F E G I, .j35 B Q F E K M, .j35 B Q F F I L, .j35 B Q F J K L, .j35 B Q M D F L, .j35 B Q M D I L, .j35 B Q M E G I,
  .j35 B R Q D F L, .j35 B R Q D I K, .j35 B R Q D I M, .j35 B R Q D K M, .j35 B R Q D K O, .j35 B R Q D L M, .j35 B R Q D L O, .j35 B R Q E F K,
  .j35 B R Q E F O, .j35 B R Q E I L, .j35 B R Q F L O, .j44 D J F I E F, .j44 D J F I E G, .j44 D K F G E J, .j44 D K F I E J, .j44 D K F I G J,
  .j44 D K G I E J, .j35 D L F E F J, .j35 D L F E F K, .j35 D L F E G I, .j35 D L F E G J, .j35 D L F E G K, .j35 D L F E I K, .j35 D L F E J K
]
private def sp49 : List (OrigSpec) := [
  .j35 D L F G I K, .j35 D L F G J K, .j35 D L F I J K, .j35 D L I E J K, .j35 D L I G J K, .j44 D M F G E J, .j44 D M F G J K, .j44 D M F I E J,
  .j44 D M F I E K, .j44 D M F I J K, .j44 D M F K E G, .j44 D M F L E F, .j44 D M F L E G, .j44 D M F L E J, .j44 D M F L E K, .j44 D M F L G J,
  .j44 D M F L G K, .j44 D M F L J K, .j44 D M G I E J, .j44 D M G I E K, .j44 D M G L E J, .j44 D M G L E K, .j44 D M G L J K, .j44 D M I L E G,
  .j44 D M I L E J, .j44 D M I L E K, .j44 D M I L G K, .j44 D M I L J K, .j35 D M F E G I, .j35 D M F E I L, .j35 D M F F I L, .j35 D M F G I L
]
private def sp50 : List (OrigSpec) := [
  .j35 D M F G J L, .j35 D M L E F K, .j35 D M L E G I, .j35 D M L E G J, .j35 D M L E G K, .j35 D M L E J K, .j35 D M L F G J, .j35 D M L F I K,
  .j35 D M L F J K, .j35 D M L G I K, .j35 D M L G J K, .j44 D O F I E J, .j44 D O F I E K, .j44 D O F L E J, .j44 D O F L J K, .j44 D O F M E J,
  .j44 D O G I E J, .j44 D O G I E K, .j44 D O G I E M, .j44 D O G I J K, .j44 D O G J E M, .j44 D O G K E J, .j44 D O G L E G, .j44 D O G L E I,
  .j44 D O G L E J, .j44 D O G L E M, .j44 D O G L J K, .j44 D O I K E M, .j44 D O I L E G, .j44 D O I L E I, .j44 D O I L E J, .j44 D O I L E K
]
private def sp51 : List (OrigSpec) := [
  .j44 D O I L E M, .j44 D O I L G J, .j44 D O I M E K, .j44 D O K M E J, .j44 D O L M E J, .j35 D O F E G J, .j35 D O F E G M, .j35 D O F J K M,
  .j35 D O K E J M, .j35 D O L E J M, .j35 D O L F I M, .j35 D O L G J M, .j35 D O L I K M, .j35 D O M I J K, .j44 D Q F M E L, .j44 D Q F M G J,
  .j44 D Q F M G K, .j44 D Q F M I L, .j44 D Q F M J K, .j44 D Q G M J K, .j44 D Q I M E L, .j44 D Q I M G K, .j35 D Q F E F L, .j35 D Q F E G I,
  .j35 D Q F E G L, .j35 D Q F E I L, .j35 D Q F E I O, .j35 D Q F E J L, .j35 D Q F E J M, .j35 D Q F E K L, .j35 D Q F E K M, .j35 D Q F E K O
]
private def sp52 : List (OrigSpec) := [
  .j35 D Q F E L M, .j35 D Q F F I L, .j35 D Q F G I L, .j35 D Q F G J K, .j35 D Q F G J L, .j35 D Q F G J M, .j35 D Q F G J O, .j35 D Q F G K L,
  .j35 D Q F G K M, .j35 D Q F G L M, .j35 D Q F I J K, .j35 D Q F I L M, .j35 D Q F I M O, .j35 D Q F J K L, .j35 D Q F J K M, .j35 D Q F J K O,
  .j35 D Q F J L M, .j35 D Q F L M O, .j35 D Q L F I L, .j35 D Q M E F L, .j35 D Q M E G I, .j35 D Q M E I K, .j35 D Q M E I L, .j35 D Q M F I L,
  .j44 D R F I E O, .j44 D R F I K M, .j44 D R F K G M, .j44 D R F L E O, .j44 D R F L G M, .j44 D R F L I K, .j44 D R F L J K, .j44 D R F L J M
]
private def sp53 : List (OrigSpec) := [
  .j44 D R F L K M, .j44 D R F L K O, .j44 D R F M G J, .j44 D R F M G K, .j44 D R F M J K, .j44 D R F M J O, .j44 D R F M K O, .j44 D R F Q E O,
  .j44 D R F Q G J, .j44 D R F Q G K, .j44 D R F Q J K, .j44 D R F Q J M, .j44 D R F Q K M, .j44 D R G I E O, .j44 D R G Q J K, .j44 D R G Q J M,
  .j44 D R G Q K M, .j44 D R G Q K O, .j44 D R I J E O, .j44 D R I K E O, .j44 D R I L E O, .j44 D R I L J M, .j44 D R I M J K, .j44 D R I Q G J,
  .j44 D R I Q G K, .j44 D R I Q G M, .j44 D R I Q J K, .j44 D R J K E O, .j44 D R J L E O, .j44 D R L M E O, .j44 D R L M F K, .j44 D R L M M Q
]
private def sp54 : List (OrigSpec) := [
  .j44 D R L Q G J, .j35 D R F E I O, .j35 D R F G I M, .j35 D R L I K O, .j35 D R Q E F K, .j35 D R Q E F O, .j35 D R Q E G I, .j35 D R Q E G J,
  .j35 D R Q E G K, .j35 D R Q E G M, .j35 D R Q E G O, .j35 D R Q E I K, .j35 D R Q E I L, .j35 D R Q E J K, .j35 D R Q E J M, .j35 D R Q E K M,
  .j35 D R Q E K O, .j35 D R Q E L M, .j35 D R Q E L O, .j35 D R Q F I K, .j35 D R Q F I L, .j35 D R Q F I M, .j35 D R Q F I O, .j35 D R Q F J K,
  .j35 D R Q F J M, .j35 D R Q F K M, .j35 D R Q F K O, .j35 D R Q F L M, .j35 D R Q F L O, .j35 D R Q F M O, .j35 D R Q G I K, .j35 D R Q G I L
]
private def sp55 : List (OrigSpec) := [
  .j35 D R Q G I O, .j35 D R Q G J K, .j35 D R Q G K M, .j35 D R Q I J K, .j35 D R Q I K M, .j35 D R Q I K O, .j35 D R Q I L M, .j35 D R Q I M O,
  .j35 D R Q J K M, .j35 D R Q J M O, .j35 D R Q L M O, .j44 D S F Q Q R, .j35 D S F G J M, .j35 D S F G L R, .j35 D S F I L R, .j35 D S F J L R,
  .j35 D S L F K R, .j35 D S Q F I R, .j35 D S Q F K R, .j35 D S Q F L R, .j35 D S Q F Q R, .j35 D S Q I K R, .j35 D S Q L M R, .j35 D S Q M Q R,
  .j44 D T L Q Q R, .j44 E K F G G J, .j44 E K F I G J, .j44 E L F G J K, .j44 E L G I J K, .j44 E L G J J K, .j35 E L F G J K, .j35 E L F I J K
]
private def sp56 : List (OrigSpec) := [
  .j35 E L I G J K, .j35 E L I I J K, .j44 E M F I G J, .j44 E M F I G K, .j44 E M F I J K, .j44 E M F K G J, .j44 E M F L G J, .j44 E M F L G K,
  .j44 E M F L J K, .j44 E M G I J K, .j44 E M G L J K, .j44 E M I K G J, .j44 E M I L G J, .j44 E M I L G K, .j44 E M I L J K, .j44 E M J K I J,
  .j35 E M F G I L, .j44 E O F I G J, .j44 E O F I G K, .j44 E O F I G M, .j44 E O F I J M, .j44 E O F K G J, .j44 E O F K G M, .j44 E O F L G K,
  .j44 E O F L G M, .j44 E O F L J M, .j44 E O F M G K, .j44 E O G I J M, .j44 E O G I K M, .j44 E O G J J M, .j44 E O G K J M, .j44 E O G L J K
]
private def sp57 : List (OrigSpec) := [
  .j44 E O G L J M, .j44 E O I K G M, .j44 E O I K J M, .j44 E O I L G J, .j44 E O I L G K, .j44 E O I L G M, .j44 E O I L J K, .j44 E O I L J M,
  .j44 E O I L K M, .j44 E O K M G I, .j44 E O K M G J, .j44 E O L M G J, .j35 E O F G J M, .j35 E O F J K M, .j35 E O L G J K, .j35 E O L I J K,
  .j44 E Q F M J K, .j44 E Q G I J K, .j44 E Q I M G O, .j35 E Q F G I L, .j35 E Q F G J O, .j35 E Q F I L M, .j35 E Q F J K L, .j35 E Q G J K L,
  .j35 E Q I J K L, .j35 E Q M G I L, .j35 E Q M I J K, .j44 E R F I G O, .j44 E R F I J M, .j44 E R F I J O, .j44 E R F K G O, .j44 E R F K J O
]
private def sp58 : List (OrigSpec) := [
  .j44 E R F L G O, .j44 E R F Q G I, .j44 E R F Q J K, .j44 E R F Q J M, .j44 E R F Q K M, .j44 E R G I J O, .j44 E R G L J O, .j44 E R I K G O,
  .j44 E R I K J M, .j44 E R I L G O, .j44 E R I L J O, .j44 E R I L K O, .j44 E R J K G O, .j44 E R J L G O, .j44 E R L M G O, .j44 E R L Q G O,
  .j35 E R Q G I K, .j35 E R Q G J K, .j35 E R Q G K M, .j44 E S K O G J, .j35 F L G I J K, .j35 F L K I J K, .j44 F M J K I L, .j35 F M I G J K,
  .j35 F M L G I K, .j35 F M L G I L, .j35 F M L G J K, .j35 F M L I J K, .j44 F O K M G I, .j44 F O K M G J, .j44 F O K M I J, .j44 F O L M G I
]
private def sp59 : List (OrigSpec) := [
  .j44 F O L M G J, .j44 F O L M I J, .j44 F O L M I K, .j35 F O L G I K, .j35 F O L G I M, .j35 F O L G J K, .j35 F O L G J M, .j35 F O L I J K,
  .j35 F O L I J M, .j35 F O L I K M, .j35 F O M I J K, .j44 F Q I J I L, .j44 F Q L M I L, .j35 F Q G G I L, .j35 F Q L G I L, .j35 F Q M G I L,
  .j35 F Q M G J K, .j35 F Q M G J L, .j35 F Q M G J O, .j35 F Q M I J K, .j35 F Q M I J O, .j35 F Q M I L M, .j44 F R K M G I, .j44 F R K M G O,
  .j44 F R L M G I, .j44 F R L M G J, .j44 F R L M I J, .j44 F R L M I O, .j44 F R L M M Q, .j44 F R L Q I J, .j44 F R M Q G J, .j44 F R M Q I L
]
private def sp60 : List (OrigSpec) := [
  .j35 F R L G I M, .j35 F R L G I O, .j35 F R L G J K, .j35 F R L G J M, .j35 F R L G J O, .j35 F R L G K M, .j35 F R L I J M, .j35 F R L I J O,
  .j35 F R L I K O, .j35 F R M G I K, .j35 F R M G J K, .j35 F R Q G I K, .j35 F R Q G I L, .j35 F R Q G I M, .j35 F R Q G I O, .j35 F R Q G J K,
  .j35 F R Q G J M, .j35 F R Q G J O, .j35 F R Q G K M, .j35 F R Q G K O, .j35 F R Q G L M, .j35 F R Q G L O, .j35 F R Q G M O, .j35 F R Q I J K,
  .j35 F R Q I J M, .j35 F R Q I J O, .j35 F R Q I K M, .j35 F R Q I K O, .j35 F R Q I L M, .j35 F R Q I M O, .j35 F R Q J K L, .j35 F R Q J K M
]
private def sp61 : List (OrigSpec) := [
  .j35 F R Q J K O, .j35 F R Q J L O, .j35 F R Q K M O, .j35 F R Q L M O, .j44 F S K O G J, .j44 F S K O I M, .j44 F S K R G J, .j44 F S K R I J,
  .j44 F S K R I M, .j44 F S K R I O, .j44 F S O R I O, .j35 F S M I L R, .j35 F S M I Q R, .j35 F S Q G I R, .j35 F S Q G J K, .j35 F S Q I J K,
  .j35 F S Q I J R, .j35 F S Q I K M, .j35 F S Q I K R, .j35 F S Q I L Q, .j35 F S Q I L R, .j35 F S Q I Q R, .j35 F S Q L M R, .j35 F S Q M Q R,
  .j35 F T L I L Q, .j35 F T M I L M, .j35 F T M I L Q, .j35 F T M I O R, .j35 F T M Q R S, .j35 F T Q G I L, .j35 F T Q G I Q, .j35 F T Q G L M
]
private def sp62 : List (OrigSpec) := [
  .j35 F T Q G L Q, .j35 F T Q I L M, .j35 F T Q I L Q, .j35 F T Q I L R, .j35 F T Q I O R, .j35 F T Q I O S, .j35 F T Q I R S, .j35 F T Q J R S,
  .j35 F T Q K O S, .j35 F T Q K R S, .j35 F T Q L M R, .j35 F T Q L O R, .j35 F T Q L O S, .j35 F T Q L R S, .j35 F T Q M O R, .j35 F T Q M R S,
  .j35 F T S I Q R, .j35 F T S M Q R, .j35 F T S Q R S, .j44 G M I L J K, .j44 G M K L J K, .j44 G O I K J M, .j44 G O I L J K, .j44 G O I L J L,
  .j44 G O I L J M, .j44 G O I L K M, .j44 G O L M J K, .j44 G Q I M J K, .j44 G Q I M J O, .j44 G Q I M K O, .j44 G Q J K I L, .j35 G Q I J K L
]
private def sp63 : List (OrigSpec) := [
  .j35 G Q I J K M, .j35 G Q I J K O, .j44 G R I K M O, .j44 G R I L J K, .j44 G R I L J M, .j44 G R I L J O, .j44 G R I L K M, .j44 G R I L K O,
  .j44 G R I L M O, .j44 G R I M J K, .j44 G R I M J O, .j44 G R I M K O, .j44 G R I Q J K, .j44 G R I Q J M, .j44 G R I Q J O, .j44 G R I Q K M,
  .j44 G R I Q K O, .j44 G R I Q M O, .j44 G R L Q J O, .j44 G R L Q K O, .j35 G R Q J K M, .j35 G R Q J K O, .j35 G R Q J M O, .j35 G R Q K M O,
  .j44 G S I R K O, .j44 G S K O I K, .j44 G S M O J K, .j44 I M K L J K, .j44 I O L M J K, .j35 I O L J K L, .j35 I O L J K M, .j35 I O L J L M
]
private def sp64 : List (OrigSpec) := [
  .j35 I Q M J K L, .j35 I Q M J K O, .j44 I R K M J O, .j44 I R L M J K, .j44 I R L M J O, .j44 I R L M K O, .j44 I R M Q J K, .j35 I R L J K L,
  .j35 I R L J K M, .j35 I R L J K O, .j35 I R L J M O, .j35 I R L K M O, .j35 I R M J K L, .j35 I R M J K O, .j35 I R Q J K L, .j35 I R Q J K M,
  .j35 I R Q J K O, .j35 I R Q J L M, .j35 I R Q J L O, .j35 I R Q J M O, .j35 I R Q K M O, .j44 I S K O J M, .j44 I S K R J M, .j44 I S K R J O,
  .j44 I S L O J K, .j44 I S L O J M, .j44 I S L R J M, .j44 I S L R J O, .j44 I S L R K M, .j44 I S L R K O, .j44 I S L R M O, .j44 I S M O J K
]
private def sp65 : List (OrigSpec) := [
  .j44 I S M R J K, .j44 I S M R J O, .j44 I S M R K O, .j44 I S O R J K, .j44 I S O R J M, .j44 I S O R K M, .j35 I S L J K M, .j35 I S Q J K L,
  .j35 I S Q J K R, .j35 I S Q K Q R, .j44 I T L M O S, .j44 I T L R O S, .j44 I T M O K O, .j44 I T M O L Q, .j44 I T M R K O, .j44 I T M R O S,
  .j44 I T M S Q R, .j44 I T O R J S, .j44 I T O R K S, .j44 I T O R M S, .j44 I T O S L Q, .j44 I T Q S M R, .j44 I T R S K O, .j44 I T R S M O,
  .j35 I T L J O R, .j35 I T L K O R, .j35 I T L K O S, .j35 I T L K R S, .j35 I T Q J L M, .j35 I T Q J O R, .j35 I T Q K O R, .j35 I T Q K R S
]
private def sp66 : List (OrigSpec) := [
  .j35 I T Q M R S, .j35 I T Q Q R S, .j44 J R L M K O, .j44 J R L Q K M, .j44 J R L Q K O, .j44 J R L Q M O, .j44 J S K R M O, .j44 J T L M O R,
  .j44 J T L M O S, .j44 J T L M R S, .j44 J T L Q O R, .j44 J T L Q R S, .j44 J T M Q O R, .j44 J T M Q O S, .j44 J T M Q R S, .j44 J T O R M S,
  .j44 K R L M M O, .j44 K R L Q M O, .j44 K S L M Q R, .j44 K S L Q M O, .j44 K S L Q M R, .j44 K S L R M O, .j44 K S O Q Q R, .j44 K S O R Q R,
  .j44 K T L M O Q, .j44 K T L M O R, .j44 K T L M O S, .j44 K T L M R S, .j44 K T L O O S, .j44 K T L Q M O, .j44 K T L Q M S, .j44 K T L Q O R
]
private def sp67 : List (OrigSpec) := [
  .j44 K T L Q O S, .j44 K T L Q R S, .j44 K T L R O S, .j44 K T M O O S, .j44 K T M Q O R, .j44 K T M Q O S, .j44 K T M Q R S, .j44 K T M R O S,
  .j44 K T O R M S, .j44 K T O R R S, .j44 K T Q S M O, .j44 K T R S M O, .j35 K T L Q R S, .j35 K T Q Q R S, .j35 L S Q M Q R, .j44 L T Q R M O,
  .j44 L T Q S M O, .j44 L T Q S M R, .j44 L T R S M O, .j35 L T Q M O R, .j35 L T Q M O S, .j35 L T Q M R S, .j35 L T Q Q R S, .j44 M T O Q R S,
  .j44 M T O R R S, .j35 O T R Q R S, .j35 O T S Q R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.leaf sp3))) (.node (.node (.leaf sp4) (.leaf sp5)) (.node (.leaf sp6) (.leaf sp7)))) (.node (.node (.node (.leaf sp8) (.leaf sp9)) (.node (.leaf sp10) (.leaf sp11))) (.node (.node (.leaf sp12) (.leaf sp13)) (.node (.leaf sp14) (.node (.leaf sp15) (.leaf sp16)))))) (.node (.node (.node (.node (.leaf sp17) (.leaf sp18)) (.node (.leaf sp19) (.leaf sp20))) (.node (.node (.leaf sp21) (.leaf sp22)) (.node (.leaf sp23) (.leaf sp24)))) (.node (.node (.node (.leaf sp25) (.leaf sp26)) (.node (.leaf sp27) (.leaf sp28))) (.node (.node (.leaf sp29) (.leaf sp30)) (.node (.leaf sp31) (.node (.leaf sp32) (.leaf sp33))))))) (.node (.node (.node (.node (.node (.leaf sp34) (.leaf sp35)) (.node (.leaf sp36) (.leaf sp37))) (.node (.node (.leaf sp38) (.leaf sp39)) (.node (.leaf sp40) (.leaf sp41)))) (.node (.node (.node (.leaf sp42) (.leaf sp43)) (.node (.leaf sp44) (.leaf sp45))) (.node (.node (.leaf sp46) (.leaf sp47)) (.node (.leaf sp48) (.node (.leaf sp49) (.leaf sp50)))))) (.node (.node (.node (.node (.leaf sp51) (.leaf sp52)) (.node (.leaf sp53) (.leaf sp54))) (.node (.node (.leaf sp55) (.leaf sp56)) (.node (.leaf sp57) (.leaf sp58)))) (.node (.node (.node (.leaf sp59) (.leaf sp60)) (.node (.leaf sp61) (.leaf sp62))) (.node (.node (.leaf sp63) (.leaf sp64)) (.node (.leaf sp65) (.node (.leaf sp66) (.leaf sp67)))))))

private def rs0 : List (List Lit × List Cid) := [
  ([N G J K,N F I J,N F M Q,N A F I,N J K O,P F M T,N D F I,N K Q R],[k A A J,k E E E,k D K J,k E L L,k I D B,k D B J,k E T B,k G K K,k I J T,k D M E]), ([N E G J,N D F L,P D G I,N G K O,N A F I,N F M Q,N D F M,N K Q R,N I M Q,P G K L,P E G I,P I M T,N J K O],[k A A B,k A A J,k E E E,k D J G,k F M R,k I D M,k J S K,k E F F,k E G T,k I J R,k I D Q,k D L F,k D B L,k G J S]),
  ([N G J K,P K Q T,N F M Q,N A F I,N J K O,P F M T,N D F I,N K Q R],[k A A A,k E L L,k K K K,k G E F]), ([N D F M,N G K O,P D G I,N A F I,N F M Q,N E G J,N K Q R,N I M Q,P G K L,P E G I,P I M T,N J K O,P F L M],[k K K L,k A M D]),
  ([N D F L,P D F M,P F M T,P E J K,P B J K],[k A A B,k A A J,k G R T,k I D Q,k E T B,k D B L]), ([P J K O,N D F M,N F M Q,N J Q R,N D F I,N A F I,N E I L,N G I L,P O Q T],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A M,k G I A,k D T F,k J E E,k J S E,k D A T,k I J S,k E J J,k E O B,k K I E,k I I Q,k J E B,k E G T,k D B M,k D J I,k J K A,k G J S,k I D B,k D L A,k E E R,k I J Q]),
  ([N K O Q,N F M Q,P L Q T,N J Q R,P O Q T,N D M O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k D A T,k D J D,k E A O,k B D E,k F G B,k F R L,k J Q J,k E A M,k E J J,k E Q R,k G B E,k B D D,k B E T,k I J M,k F M E,k J J J,k J A Q,k D K J,k D J L,k F O S,k K K R,k E T B,k D B M,k D D F,k I I Q,k F J K]), ([P M Q S,P M O Q,P R S T,P O Q T,P O S T,P L Q T,N K L S],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k B J J,k G G O,k D B G,k B M K,k G I T,k D J D,k E A O,k B D E,k F G B,k F R L,k J Q J,k B K F,k B K M,k D B F,k E M L,k G B E,k B D D,k G I M,k G I Q,k G F K,k D T F,k E D R,k F M E,k B T B,k J A Q,k B T D,k E D A,k D J L,k E R R,k F O S,k G A A,k G G G,k G J A,k D O O,k A Q L,k K K S,k B S F,k G I A,k K I G,k B S E,k B L T,k K K M,k J A O,k D J G,k F M R,k J S K,k J S M,k D R K,k E G T,k K K O,k K K Q,k F D J,k F I F,k G J L,k G Q Q,k D D L]),
  ([N A D F,N M Q R,P I K M,P M Q T,N F L M,N D F I],[k A A A,k D F I,k D F J,k J I K,k G E T,k E Q L]), ([P K O R,N K M O,N B F I,N A F I,P M Q T,P I K M,N M Q R,N F L M,N D F L,N E I L,N I L R,N G I L],[k A A A,k A A B,k A A J,k A A O,k A A Q,k D G Q,k J G K,k J T F,k K B I,k I D T,k A L L,k A E A,k D J T,k E B A,k A L D,k I E O,k D S J,k D Q B,k E J E,k G D G,k G E T,k G F S,k E F B,k G L D,k E L E,k G R L,k J A J,k D D L]),
  ([P M R S,P M S T,P R S T,P O Q T,P O S T,N K L S,P L Q T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k G G O,k D A E,k D A T,k G I T,k D J D,k E A O,k B D E,k F G B,k F L A,k F R L,k D A F,k D A K,k D A A,k E M L,k G B E,k B D D,k A E J,k K G S,k D A B,k K K T,k B F O,k F M E,k D A O,k E R S,k E K D,k J A Q,k G F F,k B J K,k D J L,k E K G,k E K K,k G I J,k F O S,k G G A,k B T F,k K L A,k G F L,k F D K,k K L B,k E O D,k E Q S,k J E B,k B O D,k J E E,k J S E,k D J I,k J I K,k D J O,k D G T,k I D B,k I E M,k E E L,k E I K,k G D E]), ([N E G J,N G J K,P O Q T,N G J M],[k A A A,k A A G,k A A I,k A A K,k E E D,k E E L,k D A T,k B J M,k K A O,k G I J,k E S G]),
  ([N K O R,N F L M,N D F L,P O Q T,N I Q R,N M R S,P L Q T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k D F K,k D S L,k B J J,k E O D,k E Q S,k B M K,k D J D,k E A O,k A L L,k B D E,k G F J,k B L M,k B M J,k A D A,k G B E,k B D D,k E D Q,k J S E,k F E L,k J A Q,k D J L,k F O S,k J E B,k J E E,k D J I,k D J O,k F O B,k I E M,k E I L,k J T M,k K L E,k I D B,k I D L,k G E K,k E L T]), ([P E G J,N F L M,N I Q R,N E I L,N M R S,N K L Q,N D F L,N D F I,N B F I,P K Q T,N J K O,N K Q R,N E F L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k J A O,k J E A,k G F J,k D T K,k E L L,k B I A,k G E F,k G R A,k I D B,k D L F,k D J J,k I E R,k J E D,k E M T,k E O K,k K B Q,k K G S,k E L E]),
  ([N F L M,N D F L,N K Q R,N I Q R,N M R S,P O Q T,P O R T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k D F K,k D S L,k E Q D,k B M B,k D J D,k E A O,k A L L,k B D E,k G F J,k B L M,k B T M,k B M O,k A D A,k B D D,k B T K,k B M M,k F E L,k F G B,k F L A,k G B E,k G G O,k K L F,k J A Q,k A E J,k E D Q,k E M L,k B S J,k G I B,k D J L,k B S E,k F O S,k K L G,k D J G,k E E E,k F O B,k I D M,k J S A,k J T R,k E Q M,k D G L,k D O E,k J T Q,k G J J,k G J T,k E F B,k F B F,k K G S,k E R G,k J D O,k J S G,k D D T,k D I A,k G S M,k G B S,k E G T]), ([P J M O,P G J K,N D F L,N K Q R,P K Q T,N E I L,N G I L],[k A A B,k A A I,k A A J,k A A O,k J E F,k J S G,k D J Q,k E A R,k I D Q,k G B S,k E G T])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P M O Q,P F L M,N G I L,P O Q T,P L M Q],[k A A Q,k D A D,k G G A,k D A B,k E K G,k G F F]), ([P G J K,N D F L,P O Q T,N K Q R,P J M O,N E I L,N G I L],[k A A G,k A A I,k A A K,k K L J,k J S E,k D A T,k B S E,k E Q R,k B S F]),
  ([N D F L,N M R S,N K Q R,N I Q R,P O Q T,P O R T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K L I,k B J J,k E R T,k D A Q,k D A T,k E Q D,k D J D,k E A O,k A L L,k G F J,k E R S,k D B A,k B T M,k F L T,k B T K,k J A Q,k G B E,k D J L,k K L K,k F O S,k E O J,k E R E,k J E D,k J S G,k K L L,k D J J,k K L E,k I D B,k I D L,k G E K,k E L T]), ([P D F L,P O Q T,N K Q R,P L Q T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k D A T,k B M D,k D J D,k E A O,k B D E,k F R L,k D B A,k F S S,k G B E,k B D D,k E D R,k F D K,k F I K,k F M E,k A D B,k D F I,k G Q Q,k J A Q,k J J F,k D E T,k E Q Q,k F O S,k B S F,k D O O,k B S E,k G J L,k G E F,k D D L,k E L L,k J A O]),
  ([P O Q T,P O R T,P O S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k B J J,k E Q D,k B D E,k B J I,k B T M,k G F Q,k B K L,k B T K,k B T O,k G I Q,k G G Q,k K L O,k K L M,k D A S,k K L D,k D A R]), ([P K Q T,N J K O,P O R T,P M R S,P R S T,P J K M,N D F L,N G I L,N A F I,P F Q T,P E G J,N G J K,P F M T],[k A A A,k A A E,k A A G,k A A J,k A A K,k A A M,k A A Q,k B O B,k G J B,k E L I,k G I T,k A L L,k E R G,k B Q S,k B R D,k E L L,k K K M,k G A M,k G E F,k G G G,k D J L,k D K J,k I D B,k E R R,k D B J,k E T G,k G K K,k I K I,k D M E,k I E S,k I L O,k G G B,k K J B,k E G B,k G F F]),
  ([N F I J,N J K O,P O R T,P M R S,P R S T,P J K M,N D F L,N G I L,N A F I,P F Q T,P E G J,N G J K,P F M T],[k A A E,k A A G,k A A J,k A A K,k A A M,k A A Q,k B O B,k D I F,k B I B,k E L I,k K L R,k A L L,k E R G,k E M G,k K J M,k D K J,k I D B,k G A O,k K K K,k D B J,k D J L,k G G G,k E T G,k G K K,k E R R,k I K I,k D M E,k I E S,k I L O,k G G B,k K J B,k E G B,k G F F]), ([N J K O,N G I L,P O R T,P M R S,P R S T,P J K M,N D F L,N A F I,P F Q T,P E G J,N G J K,P F M T],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A Q,k B O B,k E L I,k K L R,k K L S,k B J J,k E R G,k K I I,k E L O,k G D T,k J I K,k G E I,k J K A,k K J B,k G G B,k G G G,k E K G,k E R B,k G F F]),
  ([P L Q T,P E G J,P O R T,P M R S,P R S T,N D F L,N G J K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k G G O,k A R S,k D A E,k G I T,k D J D,k A L L,k F G B,k J Q J,k J Q T,k G A E,k D A F,k D S O,k K G S,k F M E,k E L E,k J A Q,k K L T,k D J L,k B J Q,k G I B,k F O S,k E O D,k J E A,k J E B,k E M G,k D J I,k G E Q,k I D B]), ([N F I J,P G K O,P O R T,P I L M,P I O R,N E F J,N D F I,P E G J],[k A A I,k A A J,k A A Q,k A R B,k D K J,k I D B,k D J E,k D J L,k D B J,k D J I,k F L L,k J E B,k J B T,k I F M,k J Q K,k E T B]),
  ([P J K O,P I L M,P E G J,P R S T,P O R T,P I O R,N E F J,N D F I,N G J K,P O S T],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A K,k B J Q,k G I B,k G I D,k D J E,k E O D,k K I F,k B S G,k K M B,k E L L,k E L Q,k G E Q,k J K A,k J M F,k E M G,k G G G,k F M I,k J E A,k E R R,k J F D]), ([N G I L,P E G J,P M R S,P R S T,N D F L,P O R T,N G J K,P O S T],[k A A A,k A A B,k A A E,k A A I,k A A J,k A A K,k A A O,k A A Q,k K M A,k B J J,k B G F,k D A E,k D J D,k A L L,k K K D,k B B L,k E L A,k D A F,k E K J,k I D I,k K G R,k K M D,k E L E,k E L I,k K I I,k F F S,k J Q I,k J Q S,k K L T]),
  ([P E G J,P M R S,P R S T,N G J K,N D F L,P O R T,P O S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k K M A,k K M E,k I D T,k A R S,k D A E,k E Q D,k K K D,k A S F,k F K F,k F M O,k J F I,k K K B,k G A K,k A F A,k D B J,k G A R,k D K T,k D L I,k E R R,k A M T,k F T G,k E T Q,k K A L,k D L L,k B I B,k K B B,k E M G]), ([P L M R,P E K M,N G J K,N D F L,P G J M,P M R S,P R S T],[k A A D,k A A J,k A A M,k A A O,k A A Q,k G G F,k G I S,k K K D,k E A O,k I E O,k I E Q,k F G B,k G B E,k D B M,k D L A,k D T E,k G J S]),
  ([P L Q T,P D G J,P O R T,P I L M,P R S T,P G J M,P D E J,P G J Q,P A B D,P B D F],[k A A B,k A A E,k A A G,k A A I,k A A M,k A A Q,k B L K,k J Q G,k J Q J,k J Q T,k K E M,k E S S,k E T B,k E T G,k D A G,k I D S,k I J Q,k I L D,k G F I,k G G G,k E R T,k E R R,k K M A,k G F F,k I L K,k K G L,k I I S,k E E O]), ([P E J O,P L M Q,P B D F,P I L M,P A B D,P M O R,P O R T,P D E J,N D F M],[k A A I,k I G Q,k I I O,k J R O,k I L K,k E T G])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P F M Q,P A B D,P B D F,P I L M,P D E J,P O R T,N L Q T,P M O R,N L M R,P G J L,P D G J,P R S T],[k A A E,k A A G,k A A K,k A A Q,k E S T,k G I R,k G G G,k I F R,k E R R,k E I E,k K M J,k E I O,k K G F,k K G J,k J Q S,k I K K,k E T G]), ([P A B D,N A F I,P D E J,P I O R,P O R T,P B D F,P G J Q,P G J L,P I L M,P M O R,N L M R,P R S T,P G J M,N G J K,N D F I,P D G I],[k A A K,k A A O,k G J S,k E A Q,k D L A,k K M I,k K M K,k I J Q,k J J S,k E T B,k K G J,k J Q K,k E I O,k I G K]),
  ([N A B D,P I L M,P R S T,P E K O,N D I J],[k A A E,k A A G,k A A I,k A A J,k A A M,k D D F,k D B M,k I I Q,k F J I,k I B E,k E R R,k F L K]), ([N F M Q,P D E J,P I O R,P O R T,P A B D,P G J Q,P G J L,P M O R,N L M R,P R S T,P G J M,N G J K,N D F I,P J K R],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A M,k A A O,k A A Q,k B I D,k K B A,k E A O,k J K A,k J K D,k J J Q,k D K J,k E R R,k D T F,k F G R,k K M L,k G Q O]),
  ([P M R S,N G J K,P R S T,P O R T,N D F L,P O S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K L Q,k K M F,k B J J,k I D T,k D A E,k E Q D,k E A O,k A L L,k K K F,k A S O,k D M T,k E E D,k E E E,k E E G,k E E I,k B K F,k D A F,k G I G,k A S M,k B J M,k G G R,k G I B,k K E A,k G I M,k E E K,k D J O,k G I K,k E J K,k E E R,k E E L,k B A Q,k K M G,k K B A,k K M M,k K M O,k G G G,k E R R,k F F Q,k G B A,k D T F,k E D R,k K M L,k G Q Q]), ([P I L M,P L M R,P O R T],[k A A E,k A A I,k A A Q,k B L M,k G F I,k E R Q,k D A G]),
  ([N B D F,N G J K,P O R T,N D F L,N I L M],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k D K Q,k G R T,k I D T,k E Q D,k E A O,k A L L,k B B B,k A F O,k D K J,k G D J,k D L L,k G E Q,k D R M,k E M G,k A J A,k B I J,k K A L,k G R R,k G G B,k D R A,k E S I,k G D S]), ([P G J L,P G M O,P A B D,P O R T,P B D F,N D F L,P E G J,P B G J],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k I D L,k G R M,k E Q D,k D J J,k A J G,k J E D,k J A Q,k J D G,k D J L,k J R K,k I K I,k E T G]),
  ([P F I J,P D E K,N D I J,P O R T,P J L Q,P J O R],[k A A A,k A A B,k A A K,k G E Q,k B J J,k G D O,k B J O,k G E K,k E O T,k K I Q]), ([P D E J,P G M O,P A B D,P B D F,P J O R,P O R T,N D F I,P E G J,N D I J,P J L Q,N J K M,P J M O],[k A A I,k A A J,k A A M,k A A Q,k A B B,k F Q D,k A K F,k F B A,k B A L,k B A D,k D J S,k K O A,k D Q J,k I D B,k K F G,k K F M,k D J J,k B D I,k J E D,k B D M,k I K I,k E T G]),
  ([N M O R,P A B D,P B D F,P O R T,N D F L,N G J K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k I D T,k A E S,k A E T,k E O K,k E Q D,k E R G,k E S I,k E A O,k A L L,k B D E,k G F J,k F J S,k K A O,k B B B,k B D D,k D R A,k E E D,k G D J,k K M T,k B F J,k B I J,k E L T,k B G D,k E M G,k E L A,k K O B,k D J Q,k J D B,k J E F,k J R B,k E T G,k I K E,k I K I,k J A Q,k D J L]), ([N F I J,P J O R,N D F L,N I Q R,N G J K,P A B D,P O R T,N M R S],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A M,k A A O,k A A Q,k E R T,k D J D,k E A O,k A L L,k B D E,k G F J,k K M R,k D K J,k D S E,k D S F,k B D D,k K O D,k G A O,k K F G,k K F M,k D A I,k G I K,k D J L,k B D I,k D A G,k B D M,k E T G,k I K E,k I K I,k E G B,k G G B,k K K A,k F G B,k G B E,k G G O,k D T E,k K G S,k G J S,k E L E,k D L A,k G G T,k I E Q,k E M T,k E E L,k J B F,k I D B,k D J I]),
  ([P J O R,P A B D,P O R T,N G J K,N D F L,N I Q R,N M R S],[k A A A,k A A B,k A A E,k A A G,k A A M,k A A Q,k K O E,k I D T,k E R T,k G F J,k G D O,k G E Q,k K M R,k D L L,k K M S,k E T Q,k K O D,k D T S,k K G S,k G G B,k E L E,k J I K]), ([P A B D,N M R S,P O R T,N D F L,N G J K,N I Q R],[k A A A,k A A E,k A A J,k A A K,k A A M,k A A Q,k K O F,k E R T,k B D E,k E M G,k K M R,k B D D,k B I B,k K M S,k G I B,k K A L,k A B B,k A E S,k K O D,k A B K,k B Q G,k B R I,k G G B,k K K A,k E I L,k E L F,k F E L,k I E M,k J B G,k D J O]),
  ([N J O R,N G J K,P O R T,N I L M,P B D I,P D E G,N D F O,N E J K,P D E J],[k A A A,k A A I,k A A K,k A A M,k E I O,k E M G,k B A I,k I I O,k I J D,k K A L,k F J K,k E E D,k K K A,k K A O,k E S I]), ([N L M O,P D E G,N D F L,N G J K,N J L M,N I L M],[k A A A,k E L S,k K A L,k I D L,k E E E])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P J K M,P D E K,N D F L,P L M O,P O R T,N M R S,N I Q R],[k A A A,k A A I,k A A K,k K B Q,k K A O,k E J F,k E S I,k I E O,k G G B]), ([N G J K,N D F L,P O R T,P R S T,P O S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k K M Q,k B J J,k I D T,k E Q D,k G I T,k A L L,k B D E,k E R T,k G F Q,k K M R,k K B S,k K O G,k K M S,k D B J,k D B L,k D B M,k D B O,k D D F,k K O J,k I D Q,k A J G,k F Q I,k K O K,k A R L,k E E D,k E D E,k I D B,k I D L,k F I Q,k E L T,k K O I,k K O A]),
  ([P E F L,N D F L],[k A A J,k A A O,k A J G,k D J D,k A J I]), ([P M O R,P K M O,P L M O,P O R T],[k A A A,k A A B,k A A G,k A A M,k A A Q,k K K A,k G F J,k G G O,k K G S]),
  ([N A B D,N J K M,N D G J,P L M O,P O R T,P J O R,N D F L],[k A A A,k A A B,k A A D,k A A I,k A A J,k A A K,k A A M,k A A O,k D D E,k K O M,k I D T,k D B L,k D B Q,k E Q D,k E A O,k J A Q,k D D F,k F Q D,k I D Q,k B T M,k A T I,k E G M,k B T L,k E G L,k K O O,k G B L,k E J M,k I G T,k I I B,k I I R,k F J A,k F J L,k J T D]), ([P G J O,P K O R,P O R T,P A B D,P J M O,P B D I,N B F G,P J O R,N I Q R,N G I O],[k A A A,k A A B,k A A I,k A A M,k A A Q,k G D F,k J T O,k B F M,k D Q D,k G I B,k B D E,k D Q E,k K F M,k B O B,k J S G,k E T T,k F F I,k G B E,k A L Q,k G K J,k K I Q,k D M D,k I L M]),
  ([P B D I,N G I O,P O R T,P G J K,N D G J,P J M O,P J O R,N I Q R,P A B D,P D E K,N D F I],[k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A Q,k A F O,k B G L,k E Q D,k E T Q,k E A O,k A B B,k G G M,k I I Q,k F B A,k B Q D,k E J K,k A I E,k B L M,k K O R,k D L D,k D Q F,k G B O,k K I Q,k F G B,k G B E,k G J S,k D T E]), ([N G J O,N K L Q,N I L M,P O R T,N B D I,N D G J,P G J K],[k A A D,k A A K,k A A M,k A A O,k D L D,k B G S,k E A O,k A G B,k E O D,k D Q R,k K I Q,k G B E]),
  ([P D E J,P J M O,P O R T,P J O R,N I L M,P G J K,P A B D,N J K M,N I Q R,N D F L],[k A A A,k A A B,k A A D,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k F Q D,k K O M,k I D Q,k I D S,k I D T,k E A O,k A L L,k B A L,k J A Q,k B A D,k A T I,k D J S,k E G L,k G B L,k K O S,k A F L,k A G J,k D L L,k A I E,k D M D,k G E Q,k K F G,k K F M,k D K J,k B D I,k B D M,k E T G,k I L M,k K O T,k G D F,k D Q E,k J S G,k G B E,k I K T,k K I Q,k I I A,k E G Q]), ([P J M O,P A B D,P J O R,P O R T,N I L M,P G J K,N J K M,N I Q R,N D F L],[k A A A,k A A B,k A A D,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O M,k K Q A,k E Q D,k E A O,k A L L,k J A O,k J A Q,k D J Q,k A K R,k D J L,k J D I,k J D M,k J E F,k J R K,k G D F,k I K I,k D K F,k E T G]),
  ([N J K M,P J O R,N I Q R,P L M O,P O R T,P G J K,N D F L],[k A A B,k A A D,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O M,k I D S,k B L M,k E A O,k J A O,k K O Q,k D J G,k K Q B,k E R G,k K K A,k B M K,k F G B,k G B E,k B M J,k D T E,k E D Q,k G J S,k F O B,k D L D,k J T O]), ([P J K M,P L M O,P O R T,P G J K],[k A A A,k A A D,k A A I,k A A K,k A A M,k A A O,k B L M,k K A O,k E A O,k J S A,k E S I,k G B E,k K K A]),
  ([P D G I,P D J K,N D F L,P O R T,P G I L,P A B D,P K M R,P R S T,N E G I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k B J J,k E Q D,k I K T,k E A O,k A L L,k B J I,k F T E,k I D R,k E D K,k E D L,k J M J,k D K K,k E T G,k J Q M,k J R K,k K F I,k I G O,k E Q S]), ([N B D I,P A B D,P E J O,P J M O,N D F L,P O R T,P G I L,P K M R,P R S T,N E G I,N J K M,N I L M],[k A A A,k A A B,k A A D,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O M,k D L S,k I D T,k E Q D,k B G I,k E A O,k J A Q,k A G J,k B G G,k B B B,k D J L,k D M D,k G D J,k A K I,k K Q F,k D K T,k E T O,k A K E,k I I G,k J D R,k D J Q]),
  ([P A B D,N E G I,P J M O,P O R T,P E J O,N D F L,P G I L,P K M R,P R S T,N J K M,N I L M],[k A A D,k A A I,k A A J,k A A K,k A A M,k A A O,k K Q G,k B M B,k E A O,k E T Q,k E T S,k I I O,k E A D,k D J Q,k G B L,k J D K]), ([P G I L,P J M O,P R S T,P O S T,P E J O,N J K M,N D F L,P O R T,P K M R,N I L M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O M,k K O L,k B J J,k I D T,k E Q D,k B G I,k E A O,k I D S,k J A O,k B J I,k B G G,k B B B,k D J G,k G D J,k F M O,k K Q I,k D B L,k D B M,k D D E,k D D F,k I D Q,k I G M,k I I G,k F J A,k B A G,k E G O,k F L F,k I A L,k I G R,k F Q G,k G S G,k F L I,k G B L,k B S G,k K E D,k D T R,k D T B,k J L K])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N L Q T,P L M O,P R S T,P O S T,N D F L,P O R T],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k K K B,k K K A,k K O L,k B L M,k E A O,k A L L,k B D E,k D A E,k E R G,k K Q E,k A K R,k G F Q,k E Q M,k K Q D,k E I O,k K Q J,k J S E,k J S G,k E Q S,k D S A,k K I Q,k G B O]), ([P L M O,N D F L,P O R T,P R S T,P O S T],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O M,k K O L,k K Q K,k B L M,k G I T,k E A O,k B D E,k B G L,k J A O,k K Q E,k B M K,k F G B,k G G K,k J Q T,k B L O,k G B E,k G F Q,k B G K,k D J G,k B M J,k G J A,k D T E,k E D Q,k J S E,k K Q D,k I D M,k E Q L,k F O B,k G K A,k E Q S,k D R M,k E I O,k J T R,k A J A,k B A I,k G R T,k I D Q,k D B L,k D F B,k E T G,k G J S,k J D O,k D L F,k E R G,k I L G,k K G S,k E F B]),
  ([N G I L,N J K M,P R S T,P G K M,N D F M,P G K Q,P A B D,P B D F,P L M T,P M R T,P D E G,N L M O],[k A A B,k A A G,k A A I,k A A K,k A A Q,k E K G,k B M Q,k D T F,k E D R,k J S I,k B D B,k F F S,k G F I,k J Q S,k I F L,k B O G,k G J S,k E R D,k E T G,k E Q S,k G F O,k J T K,k D L F,k I J R,k I L G,k G G G,k E Q L]), ([N J K M,P D E G,P O R T,P R S T,P G K M,P G K Q,N L M O,N D F L],[k A A A,k A A B,k A A D,k A A E,k A A J,k A A K,k A A M,k A A O,k D S L,k K O M,k B Q O,k E O O,k E R Q,k E A O,k J A Q,k B Q M,k D A G,k D J L,k B O G,k D R I,k E G M,k E Q S,k G R T,k I D Q,k K I I,k D B L,k B E F,k B E E,k E T B,k K Q M,k F M O,k G B B,k G B E,k E G B,k K I Q,k I K I,k G A S,k E T G,k E D L,k J R J,k K B D]),
  ([P G I L,N D F L,P R S T,P O R T,N L M O,P D E G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k K O M,k D B D,k D S L,k I D K,k E O O,k E R Q,k B L L,k E A O,k J A Q,k K O L,k D A G,k E D S,k F Q L,k G B E,k J J Q,k D J L,k G B K,k G G G,k E R R,k G B A,k E G B,k K A L,k I K I,k E Q S,k K I Q,k G A S,k G B O,k E D L,k D K F,k K B D,k G G F,k J R J,k K D T,k E T G,k E G R,k D B L,k F Q B]), ([N E J K,P G J K,P O R T,P J K M,P I L M,N G I M,N I M R,P R S T,N J K O],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A Q,k B A I,k E G Q,k B G L,k K B L,k G I T,k E I O,k K I I,k B R D,k J T J,k E G T,k E A S,k J S K,k G B Q,k G D A,k B M L,k K J B,k E R B,k G F F]),
  ([N D F L,P O R T,P R S T,P O S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k K O M,k K O L,k K Q L,k K A M,k A L L,k J A O,k B L L,k E M K,k E O O,k E R Q,k B Q M,k D J G,k D S I,k B K L,k D A G,k I D M,k K Q Q,k G I Q,k E F B,k D T F,k E D R,k E K G,k J S E,k E F F,k G F I,k E Q S,k K Q O,k E R T,k K I I,k G F O,k B M A,k F F S,k J Q I,k J Q S,k B L T,k G K A,k F M R,k J T K,k K Q R,k A T B,k D O E,k B A E,k I D Q,k A T A,k G Q Q,k B A B,k D B L,k D F F,k E T B,k E T G,k G J S,k I K O,k D L F,k K J B,k I J R,k G F F,k G G G,k E R R]), ([P I L M,P E G I,P K O R,P O R T,P J K M,P R S T,P B G I,P D F L,P D G I],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k K M R,k B J J,k K I I,k G I T,k D J D,k B D B,k B Q T,k E R T,k F R I,k B D A,k B R D,k A M D,k F D J,k F I F,k F M A,k F T D,k A D B,k D F I,k G Q Q,k J A Q,k G D T,k G E I,k D E T,k K J B,k F O Q,k F S Q,k D O O,k E R B,k G J L,k B F D,k D D L,k J K A,k J A O,k E L L]),
  ([P L M O,P J K M,P D F L,P O R T],[k A A A,k A A I,k A A K,k A A M,k A A Q,k K A O,k B D E,k E S I,k B D D,k F S M,k K K A,k J I K,k F D K,k F R L,k D F I]), ([N D E G,N L Q T,P R S T,N I L M,P F I M,P M R T,P K L Q,N J K O,P D F L,P J K M,N A D E],[k A A A,k A A B,k A A E,k A A J,k A A K,k A A M,k A A O,k A A Q,k D E Q,k G D O,k K A K,k D B J,k D E O,k B D E,k G A G,k F L M,k B D D,k B I B,k E L J,k E B D,k E S R,k E M G,k D K J,k K B B,k F R D,k F S A,k K K D,k E B F,k K D T]),
  ([N I L M,P K O R,P D F L,P R S T,P J K M,P O R T],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A J,k A A M,k A A O,k A A Q,k K R A,k G I B,k K A K,k D J D,k E A O,k B D E,k B L L,k E G B,k E K G,k E Q A,k F L M,k B D D,k B F J,k F Q L,k G B E,k D A G,k E B J,k K I Q,k B O A,k G A L,k G A S,k B M T,k D J L,k F D A,k K R B,k F M O,k F O E,k E D L,k E D S,k E E E,k K B D,k G B K,k G B O,k K K D,k D K F,k K D T,k E S R,k E G R,k D B L,k F Q B]), ([P K O R,P J K M,P O R T,P R S T,P D F L],[k A A D,k A A E,k A A I,k A A O,k K R D,k K I I,k E A O,k G B B,k D Q S,k D T F,k E D R,k K Q T]),
  ([P D F I,P I L M,P R S T],[k A A E,k A A G,k A A M,k A A Q,k F R F,k I M F,k E R R,k G A A]), ([P J K M,P D F L,P R S T,P O R T],[k A A A,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K R A,k K R E,k E Q D,k D J D,k B L L,k E J K,k E Q S,k F S T,k F L M,k K A L,k J J F,k E B J,k K R F,k B D A,k A L F,k D K J,k A L E,k E S Q,k K M M]),
  ([P I L M,P D F L,P O R T,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A J,k A A K,k A A O,k A A Q,k K R F,k K R G,k B L M,k K A M,k D J D,k E A O,k B D B,k B Q M,k B D A,k B O G,k E L E,k E Q S,k K I I,k F D J,k F I F,k F M A,k G B B,k A D B,k J A O,k J A Q,k E D R,k D E T,k G Q Q,k F O Q,k D D L,k D O O,k G J L]), ([N B D F,N D F I,N J K M,P O R T,N I L M,P D F L,P K O R,N F Q R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k D K J,k D K O,k E Q D,k D J D,k E A O,k G F J,k G D O,k B D D,k F S T,k K I Q,k F D K,k F M E,k G B E,k A D B,k J A Q,k E D Q,k D E T,k G Q Q,k F O S,k D O M,k G J L,k D D L,k D D O,k J A O,k J D G,k E L E,k E O K,k K G S])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N D F I,P K O R,N J K M,P O R T,P D F L,N I L M,N F Q R],[k A A A,k A A B,k A A D,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K R J,k B J J,k K A M,k E A O,k B D E,k B J I,k B D D,k E S R,k F I K,k D B J,k D B K,k D B L,k D B M,k D B Q,k K I Q,k F Q F,k F O K,k F Q B,k G D O,k A T L,k B A G,k E G M,k D S F,k I D B,k E G L,k E I O,k B Q M,k E E D,k G B L,k K F M,k K K A,k F T K,k J S Q,k E J M,k D D E,k I G T,k F J E]), ([P G J K,P I Q T,N A D F,P K L Q],[k A A B,k A A D,k A A O,k G B O,k J S Q,k E A O,k D F G,k F Q M]),
  ([P K O R,N J K M,P O R T,P D F L,N I L M,N F Q R],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k K R K,k B J J,k D B E,k D J D,k F D F,k F G T,k F R B,k F R L,k B J I,k F L M,k A D B,k K I Q,k A R D,k F R D,k E B M,k E B E,k E B F,k E B G,k F S I,k K B D,k K F O,k B L A,k K K D,k K R L,k F S B,k B G R,k E E D,k E L E,k E M E,k G Q R,k G I O,k B Q I,k E O K,k J D B,k J D A,k D F B,k D D O,k F Q B,k G K E,k D O Q]), ([P K L Q,P D F I,P G K O,P O R T,N G K M,P K M S,P E G J,P F J K],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k B J J,k F S I,k D J D,k F D F,k B J I,k F L M,k G K F,k F R D,k D G K,k E B E,k J B T,k K E D,k F S B]),
  ([P D F I,P E G J,P O R T,P F J O,N G K M,P G K O,P I J M,N G J M,P K M S,P F J K],[k A A J,k A A K,k A A M,k A A O,k A A Q,k K R O,k D J D,k F D F,k F R L,k F L M,k K I O,k E M F,k K E B,k F S B,k J B S,k J B T,k E M G,k D G K,k F S K,k G K F]), ([N G J K,P D F L,N F I J,P O R T,P F J O,P G K O,P F J K,N J K M],[k A A J,k A A M,k A A O,k A A Q,k B G R,k E E D,k E L G,k D J D,k B D E,k B G O,k F L M,k B D D,k E B B,k K R Q,k D K J,k I D B,k E S R,k D B J]),
  ([P O R T,P O S T,P R S T],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K Q S,k E Q D,k D J D,k E A O,k B D E,k K R G,k K R I,k F S T,k A J F,k F L M,k B D D,k F Q I,k A M G,k F T E,k K R M,k E J K,k E J Q,k E O D,k E O T,k E Q S,k J J A,k B O G,k J E Q,k J J F,k A R A,k E B M,k B D R,k K R R,k J E O,k J J D,k J S E,k D J G,k F Q L,k F M O,k A K T,k D F G,k D K F,k E D K,k A K S,k F D F,k E S R,k J J I,k D B L,k D B M,k D D E,k I D E,k F J A,k E G O,k I G S,k K E D,k G B L]), ([P D F L,N J K M,P E M O,P B D F,P R S T,N E G I,N D F J,P I K O,P G J K,P J K O],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k A F R,k B O G,k E D R,k E Q D,k E A O,k B D E,k F G T,k A F Q,k F I I,k J J O,k G F Q,k J J A,k J J D,k A I Q,k E S R,k K B R,k E D K,k A K S,k F L I,k D B L,k D B M,k E J K,k J J I,k D D E,k I D E,k F J A,k E G O,k I G S,k K E D,k J L O]),
  ([N I O R,P K M S,P R S T,N E G I,P D E I,P I K R],[k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k E G L,k K E D,k B M B,k E A O,k E D K,k I K J,k J L K,k F T E]), ([N G I O,N D G J,P B D F,P G I L,P O S T,P E K O,P K M O,N E G I],[k A A J,k A A M,k A A Q,k E E A,k J D L,k F G T,k D J S,k I G L,k I G S,k J R D,k F J A,k I K T,k D D E,k E T G]),
  ([N A B D,P G I O,P R S T,N E G I,P D E I,P I K R,N J K M,P E K O,N D F L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A M,k A A O,k I D T,k D B L,k D B M,k E A O,k D D F,k I D Q,k I I Q,k E G O,k I A O,k K S A,k F L I,k J L O]), ([P F Q R,N J K M,P O S T,P J K O,P A B D,P D E I,P G I O,P G I L,P R S T],[k A A D,k A A G,k A A I,k A A M,k A A O,k A A Q,k F G K,k F T E,k B G I,k E A O,k G Q I,k I K I,k I K T,k B G G,k B B B,k G K Q,k E G I,k D F L,k D M D,k G D K,k G Q E,k I I J]),
  ([N J K M,N E G I,P R S T,P D E I,P O S T,P J K O,P E K O,P B D F,N K R S,P G J K,P I K O,N E F J],[k A A B,k A A D,k A A I,k A A K,k A A O,k K R S,k B O D,k B O G,k E B M,k E D F,k B K K,k E D R,k E A O,k B A O,k F I A,k G I L,k K R T,k D A E,k I D O,k I D S,k E Q M,k E G A,k K S B,k B K S,k K S D,k K S E,k J L M,k J L O,k E D T,k K S A,k K F A,k E Q O]), ([N F L M,N D F L,P E J M,P J K M],[k A A J,k K O M,k I E M,k J B G,k D J O]),
  ([P F Q R,P E J M,N M O S,P J K M,N G L M,P D E I,P G I L,P A E G,P R S T],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k E O G,k F T E,k K A O,k D A T,k E A O,k B L M,k I K I,k I K T,k E S G,k A T M,k J B O,k E G J,k D J O,k G B I,k I E T]), ([N K O R,P B D F,P G J K,P R S T,P D E I,P O S T,N E F J,P D E G],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K R S,k E J K,k E O T,k E Q S,k E A O,k B D E,k F G T,k K J I,k K K I,k J S E,k B B B,k B B F,k B D D,k A K R,k F M O,k G B E,k J J Q,k G D M,k D G F,k E D F,k K S F,k G G G,k B G Q,k B J L,k K A O,k E R R,k E S F,k E S I,k G B A,k K A E,k K A L,k G D I,k K K B,k E I I,k K S I,k J O A,k J I G,k J I J,k K S G,k E D O,k A K T,k D F G,k A F R,k E S R,k A K S,k G M R,k F J O,k D B L,k D B M,k D D E,k F B S,k I E D,k I G D,k F J A,k I B G,k J M E,k I G S,k K A J,k J K S,k E I D,k K E T])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P J K M,N L Q T,N F Q R,P R S T,P K O R,P D E G,P G J K,P D I L,P L M Q,N A B D,N D F J,N F L M],[k A A A,k A A D,k A A G,k A A J,k A A M,k A A O,k J I J,k B J M,k J I K,k D B L,k D B M,k A O S,k E A O,k A K S,k B J L,k A L E,k F T R,k D D E,k J I G,k D D F,k K B Q,k K B R,k F J I,k J S A,k F J A,k D T D,k I D G,k K B D,k E G R,k K K D,k E J F,k K D T,k I F A,k J L M]), ([N E J K,P G I L,N I Q R,P I J M,P G J K,P B D F,P D F L,P O S T,N E K O,N J K M,N J K O],[k A A A,k A A B,k A A D,k A A J,k A A K,k A A M,k A A O,k B A G,k B A F,k E G M,k J B Q,k E G R,k B M S,k K B O,k E A O,k A T I,k B Q M,k K I T,k G B E,k J J O,k E G L,k F I M,k G B G,k K I R,k K K B,k E S R,k J K S,k F T K,k E I I,k D B Q,k D D E,k K B J,k F J A,k E J M,k I G T]),
  ([P G I L,N J K M,P O S T,N F Q R,P R S T,P K O R,P G J K,P B D F,P D F L,P D E G],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K R S,k B G L,k B M Q,k E Q D,k B G I,k F M O,k G G I,k E A O,k F G T,k B G K,k F I I,k B G G,k G G J,k D G F,k E D F,k F G S,k G B E,k J J O,k J J Q,k B J B,k K B R,k E S R,k G T R,k G G G,k D B L,k D B M,k F J R,k E Q L,k E R B,k I R R,k F I E,k K S L,k F Q B,k I D D,k I D E,k K I R,k J M A,k J M K,k E F E,k B L F,k K D D,k F F D,k G K R,k G M T,k B L E,k F B S,k E E A,k I B L,k J I Q,k J L O,k K K B,k E M Q,k K G S,k E Q F,k E R G,k J J B,k I J G,k E D T,k E I M,k K F A]), ([P E J K,N G I K,P K O R,N F Q R,N L Q T,P O S T,N D F I,P D E J],[k A A B,k I D E,k F Q B,k J M K,k K I R,k E K E]),
  ([P D F L,N F Q R,P O S T,P K O R,P G J K,P R S T,P B D F,P D E G,N D F J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k B G L,k F O D,k E A O,k A L K,k B D E,k F G T,k B G K,k B D D,k G F Q,k A K R,k E S R,k F I K,k G T R,k I B D,k K B O,k K B R,k D B L,k D B M,k F J R,k F L K,k I R R,k E R R,k F I E,k K S K,k K S M,k B F O,k E D R,k K S O,k B A G,k D G R,k E G R,k E I O,k A E E,k K I R,k K I T,k G J G,k G B O,k F J L,k D S B,k J T D]), ([N A B D,P G I L,N G I O,P E M O,N D G J],[k A A J,k A A M,k D D E,k D B Q,k F J A,k I G T]),
  ([N L Q T,N E J M,P B D F,N G I O,N D G J,P K O S,P O S T,N I Q R,N J K O,P G J K,P L M O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A Q,k K I R,k K K B,k B J J,k E A O,k F G T,k G B O,k G D O,k E I I,k B J I,k E A R,k D S E,k B O B,k G A S,k J S G,k K D A,k J S D,k F F G,k E J M,k K F J,k K S R,k J Q M,k G K J,k E T G,k D M D,k I L M]), ([N J K M,P A E G,N I Q R,N D G J,N L Q S,P B D F,N G I O,P O S T,N J K O,P G J K,N E J K],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k B A F,k B A I,k E G M,k E G R,k B M S,k B T Q,k E A O,k E I O,k B Q M,k B L M,k K S S,k B M K,k F G B,k G B E,k G G K,k B M J,k D T E,k E D Q,k K G S,k F E T,k E J M,k J T O,k D L D,k I I B,k G J S,k D B Q]),
  ([N G I L,P B D G,P O S T,P G J K,P J K M,P R S T,P J O R,P J K Q,P K O S,N F Q R],[k A A E,k A A I,k A A Q,k J S A,k K I J,k D I O,k D T F,k B D B,k J M L,k B M A,k F F S,k E R T,k B L T,k A E I,k G F O,k F J D,k J S K,k J T J,k B M L,k D I B,k E R R,k G B Q,k G F F,k K J D]), ([P G I L,P K O S,N F Q R,P R S T,N E F L,P J O R,P M O S,P O S T,P D E G],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A M,k A A O,k B J J,k K I J,k F M O,k E A O,k B J I,k E D G,k G B B,k G B E,k K B B,k K I R,k K K B,k K K D,k G A S,k B L L,k E D L,k E D S,k K D T,k J L M]),
  ([N E J K,N F Q R,P O S T,P G J K,P R S T,P B D F,N E G J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k A T F,k B J J,k A R R,k D B G,k D J G,k E Q D,k A Q S,k E A O,k B D E,k D J M,k E F R,k B B L,k D B F,k G F Q,k K S J,k B K L,k J M S,k G F K,k K B R,k G I Q,k B A I,k D G S,k E B O,k E G R,k E G T,k A T I,k B A K,k E I O,k A E E,k F I A,k K I J,k E G L,k D K B,k K S Q,k J L O,k A J G,k I D S,k K S T,k B O F,k K J A,k D A L,k G F T,k B R L,k K T B,k E D R,k J S A,k K T A,k J Q S,k D D E,k D L D,k E T G,k J T O,k I K F]), ([P J K M,N B D G,P G K Q,P R S T,P K O S,P O S T,P K O R,P D J K,P D E G,P B D F,P A B D,N F Q R,P G J K,N G I L,P E J K],[k A A B,k A A E,k A A G,k A A Q,k J S A,k J A L,k K I J,k B D B,k J M L,k B M A,k J Q I,k J Q S,k E R T,k B L T,k E T B,k E T G,k G F O,k F M R,k I L O,k J T K,k K J D,k D L F,k G F F,k I J R,k E R R,k G G G]),
  ([P I L M,N J K M,N G I L,P R S T,P A B D,P B D F,P L M T,P D E G,N E G K,P M O R,N F Q R],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A Q,k B L M,k K A M,k G I T,k J I E,k J M L,k J Q I,k B Q M,k J M O,k B T I,k E T B,k E F B,k B R D,k K Q M,k E F F]), ([N K M O,N B D G,P K O R,P E G I,P D E G,N I Q R,N D F L,N F L M,P L M O,P O S T,N E G K,N J K M],[k A A M,k E F B,k E Q J,k I E R,k K K B,k D L F,k B M K,k J T R,k B M J,k F O B]),
  ([N B D G,P K O S,P B D F,P O S T,P K O R,P D E G,N D F L,N F Q R,P R S T,N G I L,P G J K,P E J K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k G G L,k B G L,k B J J,k I D Q,k I D S,k J A L,k K I J,k G I T,k B D E,k B G K,k B J I,k A F G,k D B L,k D L B,k G F Q,k I D M,k B K L,k D M E,k J S G,k K B O,k G I Q,k E R G,k K I T,k E F F,k K T E,k K T F,k E K G,k J O A,k I E L,k K T G,k K G S,k F T S,k I L M,k K K B,k E T G,k E F M,k J R A,k J T G]), ([P K O S,N G I L,P G J K,P B D F,P K O R,P D E G,N D F L,N F Q R,P R S T,P O S T,P E J K],[k A A B,k A A I,k A A J,k A A M,k A A Q,k K T I,k I D Q,k D T F,k D B L,k E T M,k G J S,k J S Q,k F G B,k K I R])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N G I L,N D F L,P D E G,P K O R,P O S T,N F Q R,P G J K,P R S T,P B D F,P E J K],[k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O M,k K T J,k A T T,k B G L,k I D Q,k J A L,k D T F,k J S E,k D A T,k G I T,k J A K,k B D E,k A T S,k B G K,k D B L,k A J S,k D J A,k E Q R,k A L A,k G F Q,k A R J,k I D M,k A B B,k G L K,k E B S,k E F E,k F B B,k J M A,k J T F,k J T R,k K A A,k A I F,k D S D,k E T M,k I K F,k I M B,k J S I,k A G G,k A D L,k E T G,k G A A,k D M Q,k F E J,k J Q R,k J K Q,k I R L,k E S T,k I O E,k J R Q,k E R T,k J M L,k E G B,k J B O,k K K B,k E Q J]), ([N J K M,P I K R,N E G I,N F Q R,N L R S,N I L R,N M R S,N K M O],[k A A D,k A A O,k E Q M,k E Q J,k E A O,k B K S,k K D O,k J L M,k E D S]),
  ([N B D G,P E J K,P O S T,N E G I,N F Q R,P B D F,P R S T,P K O R,N D F L,P G I L],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k B J J,k I D Q,k D K T,k B G I,k E A O,k B J I,k D B L,k D J Q,k A O A,k F T I,k I K T,k F T J,k J J Q,k J L L,k I D R,k A B B,k A M T,k A G A,k E T G,k K B R,k E S T,k E D K,k E D L,k E D M,k E T Q,k F A L,k J Q M,k I F Q,k B L A,k I T D,k K F J,k K B D,k I S R,k A G L,k D R J,k K K D,k E E A,k J D K,k D M Q,k K E K,k E R G,k I M S,k K B K,k B E R,k F B I,k J R M,k B E Q,k K T L,k E T J,k G T B,k J B I,k J R J,k I Q T,k K E Q]), ([P J K M,P A B D,P B D F,P D E I,P L M T,P E J K,N I L M,P D J K,N D G L],[k A A B,k A A M,k A A O,k J B O,k I F E,k J A K,k I K I,k J Q Q,k E T G]),
  ([N K M O,N F Q R,P K O R,N I L M,N E G L,N E G I,N L Q T,P O S T,P K M Q,N J K M,N E I K],[k A A B,k A A D,k A A O,k E G M,k E Q J,k E F S,k E A O,k J A K,k K K B,k G A T,k E F J,k E D L,k J M B,k K B D]), ([N F Q R,P B D F,P O S T,P R S T,P G J K,N E G J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K T D,k B J J,k A R R,k D J G,k E Q D,k G I T,k A Q S,k E A O,k B D E,k J A K,k B J I,k D J L,k G F Q,k J M D,k K S J,k K B R,k E B O,k F I A,k K S Q,k I D O,k I D Q,k K T K,k A F G,k D B L,k D J Q,k B G I,k F M O,k G B E,k J J Q,k J L L,k D M E,k B G G,k K T M,k G G G,k A B E,k E T O,k E R R,k F B O,k I I E,k I I F,k G B A,k A T D,k E G L,k D K B,k J L O,k A K E,k D Q T,k J D K,k K E J,k E R G,k K T O,k E Q L,k K T Q,k K B K,k K G S,k D Q O,k G A S]),
  ([P A B D,N L Q T,P O S T,N D F Q,N J K O,N J L O,N G Q R,P K O R,N A G I,N A F Q,P B D G],[k A A B,k A A D,k A A I,k A A M,k A A O,k G O T,k G K Q,k D I O,k E A O,k I O S,k D M E,k D M J,k J J O,k I L M,k A Q D,k A E O,k K I R,k G L S,k D M Q]), ([N E G I,P B D G,N G L O,P O S T,N D F Q,N G Q R,P K O R,N A F Q,N I Q R,N B F Q,P L M O],[k A A A,k A A B,k A A D,k A A I,k A A J,k A A K,k A A M,k A A O,k E E B,k B J F,k K B R,k E D F,k E D R,k E A O,k B G G,k B M R,k G Q I,k G B E,k I A L,k K K B,k K T S,k D B L,k D B Q,k I F B,k I I I,k E I I,k E J M,k K D A]),
  ([P B D G,P K M O,N L Q S,P B D F,P O S T,P G J K,N J K M,N B F Q,N I Q R,P D E G,P D E I,N D F Q,N G Q R,P K O R,N A F Q],[k A A A,k A A B,k A A D,k A A I,k A A J,k A A M,k A A O,k A A Q,k A F B,k K A D,k B G L,k F J F,k K A M,k B M B,k I K I,k E A O,k B D E,k G Q G,k B G K,k B Q M,k E G I,k B B B,k B D D,k G D K,k A I Q,k A M G,k K T T,k G S K,k A J R,k F K F,k F K I,k G J S,k J S I,k D B L,k D G K,k I D Q,k K S T]), ([P K M O,N J K M,N L Q S,P B D F,P O S T,P G J K,N D F Q,N B F Q,N I Q R,P D E G,P D E I,N G Q R,P K O R,N A F Q],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k L A A,k B T Q,k B D E,k D K T,k B D D,k I K T,k A M G,k E D R,k I D S,k I K F,k D L B,k J S Q,k J S G,k K G S,k E R G]),
  ([N B D G,P M O S,P O S T,P R S T,N J K M,P A B D,P B D F,N D F M,P D E G,P G K M,N D F L,N E G K,P K O R,N D F Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A M,k A A Q,k B J J,k D K T,k B D E,k B J I,k I K T,k G F Q,k B K L,k E D R,k G I Q,k I K F,k E F F,k J T R,k D L F,k I J R,k I L G,k G G G,k E Q L]), ([N J K M,N D F Q,P O S T,P K O R,N A F Q,P R S T,P B D F,P D E G,P F M T,P G J K,N B F Q,P D E I],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k B G L,k D B G,k G I T,k E A O,k B D E,k G Q G,k B G K,k D B F,k B B F,k B D D,k G F Q,k G F K,k G D M,k A E O,k A M G,k L A B,k I D M,k D I T,k D R I,k E G M,k E Q J,k E F B,k G Q K,k I D Q,k K K Q,k E A J,k D B L,k G L S,k L A D,k G J S,k G O T,k D T F,k I O S,k G B E,k D M Q,k K I R]),
  ([P G I L,P B D G,P O S T,N D F Q,P K O R,N A F Q,N B F Q,N E I L,P R S T,P D E G],[k A A D,k A A E,k A A G,k A A I,k A A M,k A A O,k A A Q,k E G I,k B G I,k F M O,k E A O,k G G J,k B B B,k B B G,k J J Q,k G D K,k G D M,k G G G,k K T T,k E R R,k E G B,k G B A]), ([P B D G,N D F L,P R S T,P O S T,P G J K,P J K M,P K O R,N B F Q,N D F Q,N A F Q,N E I L,P D E G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L A F,k J S B,k K A K,k E A O,k B D E,k G Q G,k D Q S,k D T F,k J S A,k I D M,k B K L,k G F Q,k A E J,k A G B,k G J S,k I A K,k G I Q,k I A O,k D B L,k J S R,k J T R,k I D Q,k I I O,k E F E,k E G T,k E I O,k K J D,k J T O,k G F F,k D I B,k E R R,k J J R,k G G G]),
  ([P B D F,N E G J,P O S T,P G J K,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k K T R,k B G L,k B J J,k A R R,k D J G,k A Q S,k B D E,k F G K,k F I R,k F L I,k J Q L,k B G K,k B J I,k D J L,k B D D,k G F Q,k B K L,k I K I,k K S J,k A I Q,k A M G,k G I Q,k K B R,k L A E,k G S O,k I D M,k I D S,k L A G,k E F F,k A G F,k D D E,k D K T,k D M E,k E T B,k I K T,k I L O,k E D R,k J S A,k I K F,k J T R,k D L F,k E F E,k I J R,k K J D,k G G G,k G F F,k E R R]), ([N D F Q,P E G I,P K O R,P D E G,P G K L,N B D F,N I Q R,P B G I],[k A A M,k A A Q,k I K F,k B D E,k I K S,k J T R,k B D D,k G Q Q,k A M G,k D O E,k I D M])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N D F L,N E G K,P K O R,N F Q R,N B D F,P E G I],[k A A D,k A A O,k A A Q,k E A O,k A L L,k A K R,k G Q Q,k D K G,k D O E,k J M A]), ([N G K O,N E G K,P G J K,P O S T,P E G I,N B D F],[k A A B,k A A E,k A A M,k A A O,k A A Q,k D O E,k E F E,k E F A,k E B A,k G Q Q,k F D F,k F R L,k K I R,k F Q T,k G B O,k D F G]),
  ([P G K O,N G I L,P G J K,P O S T,P R S T,N B D F,P K O R,N F Q R],[k A A G,k A A I,k A A M,k A A O,k A A Q,k J M A,k D T F,k G I T,k B B D,k D K G,k E A T,k K A A,k A K Q,k J S I,k F R A,k K R F,k E K G,k J S A,k K K B,k E Q J]), ([N L Q T,N J K M,P K O R,N B D F,P E G K,N E G J,N G I L,N K L Q,N F Q R,P R S T,P L M O,P O S T],[k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k A S O,k E M O,k K I R,k K K B,k A R R,k K K E,k D A T,k D J D,k J S E,k B F O,k E Q J,k D J L,k F L M,k E Q R,k E K E,k K G S,k F O M,k J M K,k E R G,k A R E,k D K K,k J S G,k E B S,k F D F,k D G I,k G L A,k G L E,k I S J,k G O M,k F E J]),
  ([P L Q T,P E G I,N B D F,N E G J,P D F L],[k A A I,k A A J,k A A M,k A A Q,k A R O,k B D E,k F R L,k D J L,k B D D,k G Q Q,k F O S,k F D K,k D D L,k D O O,k G J L]), ([N G I L,P K O R,N E G J,P R S T,P O S T,P G J K],[k A A B,k A A G,k A A I,k A A J,k A A M,k A A Q,k L A I,k B G L,k D Q S,k E D R,k D J G,k B D E,k B G K,k G F Q,k B F O,k L A J,k F T E,k L A M,k L A L,k F O G,k I D M,k L A Q,k K I R,k E K E,k J M K,k D K K,k K R F,k E K G,k J S A,k L A O]),
  ([P K O R,P D G I,P R S T,P O S T,P G J K,N E G J],[k A A B,k A A D,k A A G,k A A J,k A A M,k A A O,k K R S,k L A I,k L A R,k B G L,k D J G,k E A O,k B G I,k F T I,k I K T,k B G K,k F M O,k F Q L,k B G G,k F T E,k D G F,k D M S,k E D J,k D K F,k D K G,k B J B,k G B O,k J M A,k K I R,k E F E,k A S B,k G O K,k G R E,k K A I,k F E J,k B L E,k I S J,k E E A,k J O B,k I S R,k E E T,k K E S]), ([P D G I,N E G J,P G J K,P O S T,P R S T],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K R S,k L A I,k L A S,k D J G,k E Q D,k E A O,k E Q S,k K J I,k B B B,k J S E,k B G I,k F M O,k F Q L,k I K T,k B G G,k D M S,k D B S,k D K F,k F T E,k J J D,k J L Q,k J M D,k D R L,k E I B,k G R T,k J D Q,k I S L,k I A B,k F A L]),
  ([N E G J,P G J K,P O S T,P R S T],[k A A D,k A A I,k A A M,k A A O,k L A I,k L A T,k E A O,k D K T,k D T F,k A F I,k F K Q]), ([N D F I,P K O R,P R S T,P G I K,N B D F,P G I L,N F L O,N K L Q,N J K M,N L Q T,P O S T,P I J O,N F Q R,N F L M],[k A A D,k A A G,k A A K,k A A M,k A A O,k D K J,k D K L,k K I Q,k K I R,k K K E,k B K M,k E A O,k J I S,k J M I,k J I G,k K K B,k E O R,k K G S,k E Q F,k E R G,k J J B,k J J G,k D I K,k D Q L,k E J S,k G O O,k G R F,k K G Q,k F E J,k E K T,k I S J,k J O D]),
  ([P G J K,P O S T,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K R S,k L B A,k B G L,k B J J,k D B G,k B M D,k G I T,k D J D,k E A O,k B D E,k F F A,k F O D,k G A G,k J A I,k J A O,k J A R,k B G K,k B J I,k D B F,k F L M,k B D D,k D B J,k B B I,k A J I,k F M B,k K O M,k J A J,k A R M,k F B T,k F M E,k I M A,k F L O,k A K J,k E S R,k F M I,k F M J,k A D D,k K I R,k G A A,k A Q T,k E T Q,k E R R,k J J D,k J O O,k F L S,k E Q S,k B O Q,k J I J,k J M K,k E J T,k E Q L,k B L F,k D L O,k E F T,k E K E,k B L E,k B F O,k E B L,k L B B,k A J E,k A L G,k F R B,k A K G,k F O J,k D G E,k D M R,k E B B,k G O J,k F A O,k K D D,k F E J,k D D R,k I R R,k I S E,k I S J,k G S B,k J I A,k E L A,k E B S,k F A F,k D F Q,k F E K,k J I L,k K G S,k E Q F,k E R G,k I J J,k I J K,k E B K,k E M F,k K F A]), ([P G I L,P K O S,P R S T,P I O R,P J O R,N B D F,P O S T,P A G I,P D G I,P E G I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L B D,k A O A,k G I D,k B J J,k B F J,k K I J,k F G O,k F M O,k G O Q,k D J D,k J S O,k B J I,k A O D,k F G M,k K I R,k D B J,k D J I,k D J J,k F E J,k F L M,k B M T,k G D O,k I S Q,k F A B,k D K J,k E B D,k D M E,k F R D,k I S E,k K B B,k E B E,k E B F,k J D A,k K K D,k E O K,k K D T,k K B K,k I S D,k E L E,k J B A,k I T G,k E M T]),
  ([N L Q T,N J K O,N B D F,P R S T,P O S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L B D,k B J J,k B M S,k D J D,k B D E,k B I B,k D I Q,k D T K,k E E E,k E L J,k B J I,k F L M,k G F Q,k B F L,k E M G,k A E R,k A M S,k A R S,k K I J,k K I L,k K I R,k K B O,k E L A,k B T E,k B T O,k G A L,k G D O,k K I T,k L B E,k A R A,k D G E,k D K J,k E B O,k F D F,k F R D,k F R F,k F R O,k F R Q,k F S I,k A B T,k E B E,k E B I,k E K G,k G Q R,k B L D,k K K B,k F S D,k B R L,k B R M,k K E E,k K B K,k E O K,k E R G,k J D A,k J D B,k D D O,k D F B,k G K E,k F Q B,k D O Q]), ([N J K O,N B D F,P R S T,P O S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L B D,k L B F,k B J J,k G I T,k D J D,k E A O,k B D E,k B I B,k D R B,k E E E,k E L J,k F L A,k F R L,k G G O,k G B E,k B D D,k G F Q,k E M G,k A R S,k K I J,k A F K,k D B T,k D K J,k D K K,k B K M,k E K L,k F M E,k G Q Q,k D L T,k D M B,k G E I,k G E K,k G F B,k J A Q,k F E D,k A O R,k E L T,k E L L,k D J L,k F A G,k G R R,k J K A,k F O S,k A M F,k F D K,k F T A,k G G G,k A T Q,k D O O,k F T E,k E R B,k G J L,k J M I,k D D O,k A T J,k D G A,k J D G,k D E A,k E O K,k G S D,k K G S,k E G M,k F T O,k J I K,k K J D,k F S Q]),
  ([N D F I,N B D F,P O S T,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k A F O,k D K J,k D K O,k K R S,k L B D,k L B G,k B J J,k B M B,k B M D,k G I T,k D J D,k E A O,k D L T,k G D Q,k K K I,k G E B,k G E D,k J J F,k J J J,k B D K,k A K R,k A O S,k B R D,k E O A,k K J I,k F M B,k B E S,k A F J,k A O R,k E L L,k E L Q,k J A Q,k G G G,k D K T,k J M F,k D J L,k E R R,k F G K,k F T E,k G E G,k G Q F,k A M F,k I K I,k I K T,k I L J,k A D E,k J E B,k J E E,k E D R,k D E R,k D F A,k G Q Q,k D D M,k D M T,k G K G,k I D L,k D O S,k E L T,k I K K]), ([N K M O,P I M O,P E G J,N I Q R,P D F I,N M O S],[k A A A,k A A J,k A A K,k A A M,k A A O,k A A Q,k E O R,k E S I,k D J D,k B J K,k F R S,k F L M,k K D A,k J A T,k E M A])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P E G K,P I O R,P R S T,P D F I,P G K O,N F L O],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k J D F,k F R B,k D J D,k B D E,k F L M,k B D D,k D G E,k J B T,k G O J,k I S E,k F E J]), ([N G I L,P E G J,P R S T,N B D F,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L B D,k L B G,k L B I,k B G F,k E K L,k D J D,k B D E,k G I D,k A L L,k F D F,k F R B,k F R L,k K R F,k E L A,k F L M,k F S E,k B S G,k F T A,k B G B,k E K G,k A R D,k K B R,k E L Q,k K K B,k E O D,k E K R,k L B K,k L B J,k J S I,k K A O,k D G K,k E B M,k G K F,k G K O,k I S F,k G O M,k F E J]),
  ([N F L O,P E G K,P I K R,P D F I,N G J K,P R S T,P G K O,N O R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J D F,k L B K,k F R B,k D J D,k B D E,k K E A,k F L M,k B D D,k E L R,k D G E,k K E T,k G O J,k E B I,k F E J,k I S A]), ([P E G J,N B D F,P O S T,P R S T],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k K R S,k L B D,k L B G,k L B I,k L B L,k A R S,k E Q D,k B D E,k B F G,k G I D,k A L L,k F M O,k F S E,k B S G,k D J I,k K B R,k E K F,k E O D,k L B M,k F T A,k I S L,k K D G,k F E J,k D I R,k G O Q,k A E R]),
  ([N B D F,P O S T,P R S T],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K R S,k L B D,k L B G,k L B I,k L B O,k D J D,k B D E,k K K I,k E A Q,k F D F,k F R L,k I K S,k K R F,k A Q S,k D G G,k E E D,k E E I,k A J E,k F L M,k F S E,k F T E,k K A L,k B J M,k K A O,k K K B,k E S F,k E S I,k K D Q,k K D A,k F Q A,k F R R,k E B Q,k A R G,k B B J,k E D D,k J M E,k E F M,k G M A,k G M D,k I S M,k G O M,k F E J]), ([N E G J,P D G J,N D F Q,N M Q R,N B D L,N I Q R,P I J M,P L M O,N E J K,N A D I,P E G I,N G J K],[k A A A,k A A G,k A A I,k A A K,k D M T,k E E D,k D A T,k G J Q,k K A O,k D D S,k E S G,k E S I,k I L S,k K D A,k G S T,k E E L,k E I K,k I L D]),
  ([P D Q R,N E G K,P R S T,P O S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L B D,k L B Q,k B J J,k F E J,k F J R,k D J I,k E Q D,k G I T,k E A O,k B D E,k A S M,k B K F,k A G A,k A Q J,k B B F,k B D D,k G F Q,k A T F,k D J O,k G I M,k I T K,k A Q K,k G D M,k A M G,k A Q A,k K B T,k D J M,k A Q E,k B F E,k A G S,k A O I,k I D T,k A Q B,k I K I,k A Q F,k F I T,k A O J,k A D R,k A G R,k A D S,k A M M,k A D O,k D F T,k D G B,k D D F,k D G D,k J Q L,k D F L,k D F M,k E T B,k I K T,k I J S,k E D R,k G G G,k E R R,k I L K,k I L R,k E G B,k L B R,k G Q S,k I D L,k D D M,k E L T,k G K G,k I K K,k D O S]), ([N B E G,N A F Q,P B E J,N D I J,N G O S,N E G K],[k A A I,k A A J,k A A M,k D O I,k D D M,k D J I,k G K G,k I I L,k G Q F]),
  ([P E G J,N E G K,P O S T,P R S T,P G K O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k A S K,k K R S,k L B O,k L B S,k B J J,k A R S,k D J I,k B M B,k B M D,k G I T,k B D E,k D J O,k K K I,k F G T,k B J I,k A J S,k I R F,k F M S,k G F Q,k I D B,k B K L,k B F S,k E L A,k B B K,k F F K,k G I Q,k B J O,k B K T,k G F A,k G K A,k E G T,k B K J,k G E R,k G F D,k E G R,k J K A,k G E S,k E I B,k G E B,k J J F,k G G G,k B I R,k I T A,k J M F,k E J I,k F I G,k E R R,k B I Q,k F G K,k F I R,k F L I,k I D L,k G E G,k I K F,k I K I,k E L T,k E L S,k G E K,k I K K,k B L M,k K K B,k D O S,k L B T,k G Q S,k I A O,k I F F,k I I Q,k E F M,k D F E,k J T S,k J E G,k E S I]), ([N D F Q,P E G I,N D Q R,P M O R,P R S T,P L M O,P O S T,P D E J,P G J M,P E K M,P D E G,P A E G],[k A A G,k A A I,k A A M,k A A Q,k B S R,k K R S,k L B D,k A J S,k I K F,k B L M,k B D E,k K K I,k I K I,k B D D,k G F Q,k B T T,k A T M,k A M G,k J T M,k J T S,k K M G,k E I L,k I E M,k I F G,k G G D,k J O A,k E F M,k E G J,k F G K,k I L L,k G Q F,k G M B]),
  ([N D F L,N J M R,N F L M,P D E J,N G J K,P G J M,P L M R,P E K M,P R S T],[k I E M,k K M G,k E I L]), ([P E G I,P L M O,P E K M,P M O R,P O S T,P D E J,P G J M,P R S T,N D Q R,P D E G,P A E G],[k A A G,k A A J,k A A M,k A A O,k A A Q,k B S R,k L B D,k L B Q,k I T J,k L D B,k B D E,k E A Q,k F G T,k I F T,k F I R,k B D D,k G J O,k J L R,k J O A,k L D D,k E S R,k F D K,k D B M,k K K B,k I E G,k E K R,k J M M]),
  ([P L M O,P J K M,P D E I,P A E G,P R S T,P D E J,P J K S,P O S T,P E K M,P G J M,N D Q R,P D E G],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L B D,k L B Q,k B L M,k K A O,k D A T,k E A O,k E A Q,k F G T,k E S I,k E S G,k B B B,k G D D,k L D E,k G D I,k E D Q,k G B E,k K K B,k E I I,k K D Q,k I E F,k K S I,k J M M]), ([P G I L,P I L M,P R S T],[k A A D,k A A E,k A A G,k A A M,k A A O,k E A O,k G B A,k J J Q,k E R R,k G G G]),
  ([P D F Q,N F Q R,P O S T,N E G J,P D E J,N D F L,P R S T,P I L M,P A B D],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A M I,k L B A,k L B Q,k L D G,k B J J,k J M L,k E A Q,k E E G,k E T G,k G Q L,k E K L,k E R T,k J M F,k J Q S,k F G R,k G I I,k J R L,k J R Q,k E R R,k E E K,k I G M,k B E A,k F F Q,k G B T,k E I O,k E S T,k G K K,k K G G,k I O D,k D M M]), ([P L M Q,N D F Q,P O S T,N E G J,P G J M,N G J K,P D E J,P A B D,P D G I,P I L M],[k A A I,k A A Q,k I L K,k F F Q,k G F F,k G J S,k D L A,k I I S,k I L D,k E E Q,k K G M])
]
private def rs10 : List (List Lit × List Cid) := [
  ([N F Q R,P A B D,P R S T,N E G J,P O S T,P D E J,P I L M,N D F L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A M,k A A O,k A A Q,k L B A,k L B Q,k L D G,k L D I,k B J J,k B L M,k E A Q,k D T F,k E K L,k B K B,k B K F,k E R O,k G I I,k G I M,k G I L,k E E K,k E E R,k E E L,k L D J,k E R R,k F G R,k G G G,k G Q O,k J J S,k G J S,k D L A,k I J Q,k I O G,k E T B,k E E S,k J Q J,k K G K]), ([N E G K,P G K O,P O S T,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k L B D,k L B Q,k L B S,k L D A,k B J J,k D J I,k B D E,k A S M,k A R R,k D G G,k E E D,k E E E,k E E G,k E E I,k B K F,k B D D,k G F Q,k D J O,k D J L,k B J M,k K A O,k I T A,k G I M,k K B R,k E S I,k E E R,k E J K,k K D A,k B A Q,k E E L,k L D F,k K A L,k K M M,k L D G,k E S R,k D T F,k L D K,k E T E,k F G K,k J Q L,k L D J,k A E L,k E T B,k E R R,k G J S,k G G G,k D L A,k I J Q]),
  ([P M Q R,P E I L,P J K Q,P R S T],[k A A A,k A A G,k A A J,k A A M,k G A A,k G A R,k I M E,k J F J,k D J L]), ([P G J M,N F Q R,P L M O,P E G J,N E F L,N E F O],[k A A K,k J B E,k J E L,k J O A,k E R G]),
  ([P A B D,P G K O,P R S T,P O S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K R S,k L B D,k L B Q,k L D L,k D A T,k B M B,k B M D,k D J D,k B D E,k A B B,k A S O,k G A J,k J E B,k B D D,k B D K,k G F Q,k A B A,k B S D,k E L J,k E S R,k E T D,k E L M,k K B R,k I D T,k K O M,k D S S,k L D M,k J A Q,k J D F,k E R R,k D J L,k F B E,k A K K,k F O O,k F O S,k I K I,k G S Q,k A K J,k K A L,k A D L,k E T E,k E T G,k E T Q,k K K B,k F E J,k J R L,k A G I,k D L K,k I R D,k K D G,k K D I,k L D O,k D M G,k D M L,k E M A,k E M F,k I T I,k K J G,k E S I,k E L G,k I J F]), ([P G K O,P O S T,P R S T],[k A A A,k A A B,k A A I,k A A J,k A A M,k A A Q,k L B D,k L B Q,k L D L,k L D Q,k K A M,k B M D,k F G T,k A S O,k G A J,k D B J,k B J A,k E L J,k I D B,k I D M,k J J F,k F I G]),
  ([P D E G,P E G J,P B D F,P K O S,P O S T],[k A A A,k A A B,k A A G,k A A M,k A A Q,k B J J,k B D E,k F G T,k G F J,k B D D,k I D B,k G D O,k K I R,k F I K,k G E K,k I D L,k E L T]), ([P F I J,N G J M,P O S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k L B D,k L B Q,k L D R,k B J J,k G D O,k G D R,k G I T,k B D E,k A E S,k E O D,k K J L,k B D D,k G E D,k E L L,k E E E,k E L J,k J K A,k K I R,k L D S,k G G G,k F J T,k G E K,k D B J,k D J J,k E M D,k J A Q,k A B B,k D J L,k F B F,k F O S,k G S Q,k J E D,k E O K,k K G D,k K G S,k D R F,k E L E,k G E O,k G D T,k K J D]),
  ([P L Q T,N F I J,P R S T,P O S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L B D,k L B Q,k L D R,k G G O,k G I T,k D J D,k B D E,k F G B,k F R L,k J Q J,k J Q T,k E O D,k B K M,k G F Q,k I D A,k G I Q,k K B R,k A R B,k E E E,k E L J,k K K K,k D J L,k G K O,k I D B,k G G G,k F O S,k D G L,k D B J,k D J J,k E R R,k E T G,k G K K,k J E D,k D M E,k E O K,k K G S,k E L E,k I L O,k E M S,k K J D,k J B M,k G F F]), ([N L M O,P I J O,P J O R,P K O S,P O S T,N I Q R,P B D F,P A B D,N G J K,P K L Q,P D G K],[k A A A,k A A E,k A A M,k A A Q,k B Q O,k E M K,k K I J,k B D E,k B Q M,k I L F,k B D D,k E L E,k E T G,k E S R,k K B Q,k J Q S,k D S L,k K J F,k K B B,k J R J]),
  ([P G M O,P B D F,P A B D,P K O S,P O S T,P E G M],[k A A A,k A A B,k A A I,k A A J,k A A M,k A A Q,k B J J,k J E D,k A E T,k B D E,k B B L,k B D D,k B D Q,k E S R,k I D J,k K O M,k J D E,k J A Q,k J R G,k D J L,k E T G,k I K I]), ([P D F Q,P O S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k L B D,k L B Q,k L D R,k F T E,k B M B,k B D E,k A E S,k A G A,k B G T,k E O D,k B D D,k B D K,k G F Q,k E M G,k K B O,k K B R,k E E E,k E L J,k K I T,k L D S,k A F D,k D B J,k D J J,k D L F,k A B B,k A B J,k E S R,k E T D,k E T G,k L E D,k F B A,k F B S,k K O M,k D S S,k J Q T,k J R A,k E O K,k I B R,k K I R,k G D O,k D Q I,k D Q J,k K B J,k L E B,k K K B,k L D O,k E M A]),
  ([P K L Q,P O S T,N I Q R,P M O R,P D G J,N D F Q,P J K Q,P D G K],[k A A A,k A A B,k A A E,k A A M,k A A Q,k I L A,k I L F,k G D O,k G G O,k I K S,k B I T,k E M K,k D S E,k B G M,k K K B,k K D A,k E M A]), ([P O S T,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L B D,k L B Q,k L D R,k L E E,k B J J,k G I T,k D J D,k B D E,k E O D,k B J I,k B D D,k G F Q,k B K L,k I K E,k K B R,k G I Q,k J A Q,k D T K,k E E E,k E L J,k E L L,k D J L,k K I J,k L D S,k I K I,k A F D,k D J J,k D L F,k J E D,k E O K,k L E F,k K G S,k K I R,k E L E,k L E A,k G D T,k G E I,k J K A,k L D T,k K J D,k G G G,k J B L,k E R B,k G F F]),
  ([P E G J,P A B D,P D J L,N J K O,P R S T,P F I J,P I Q T,N D F Q,N K M O,P G J M,N E I L,N E F L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A M,k A A Q,k J B L,k G D R,k J A O,k G I T,k B D E,k K J L,k B G R,k E D B,k G F Q,k E L L,k G D T,k J K A,k G G G,k E R R,k G F F,k I L K,k K J E,k D L T,k E L Q,k E T T,k J M F,k I Q J,k F G K,k D M E,k A E O,k G L R]), ([P A B D,P B D F,P R S T,N D F Q,N G I L,P K O R,N K M O,P G K L,N J K O,P D J L,P F I J,P G J M,N E I L,N E F L,P F M T,P I Q T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A M,k A A Q,k E T B,k L E I,k F F K,k G D R,k D T F,k E D R,k G I T,k B D E,k D J G,k E E E,k K J L,k G J S,k E D B,k G F Q,k F O B,k A M G,k J T R,k I D M,k D L F,k E F B,k E F F,k I L G,k I J R,k G G G,k E Q L,k E R R,k J S A,k G F F,k I L K,k K J E,k D L T,k E F I,k E T T,k I Q G])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N A B D,N D F L,N G I L,P F I J,N K M O,N J K O,P R S T,P I Q T,P G J L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A M,k A A Q,k G D R,k B A R,k E D R,k D B J,k D B L,k B D E,k K J L,k F O B,k I D L,k I D Q,k G F Q,k E E E,k E G M,k E G T,k J T L,k G B Q,k J S A,k J J R,k E I B,k G G G,k K J E,k E R R,k G F F]), ([N D F Q,P G J M,P G K L,P R S T,N G I L,N K M O,N J K O,P D J L,P F I J,P K O R,N E I L,N E F L,P F M T,P I Q T,P G J L],[k A A G,k A A I,k A A J,k A A M,k A A Q,k D Q S,k E D R,k G I T,k B D E,k E D B,k G F Q,k A M G,k L E K,k L E I,k L E J,k D J G,k L A J]),
  ([N B D F,N E G J,N G K O,P L Q T,P G K L,N D F I],[k A A D,k A A I,k A A J,k A A M,k A A O,k D J G,k E A O,k G B E,k E D R,k G Q Q,k L A Q,k D O E,k I D M]), ([P B D F,P D F Q,N K M O,N J K O,P R S T,P F I J,P L Q T],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A O,k A A Q,k B J J,k B M K,k G I T,k E A O,k B D E,k J Q T,k G E K,k B M J,k G B E,k B D D,k E T G,k E L T,k F I K,k L E K]),
  ([P G J M,N J K O,P F I J,N K M O,P L Q T,P G K L,P R S T,P K O R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A M,k A A O,k A A Q,k B B K,k B J J,k F R B,k G D R,k B M K,k G I T,k D J D,k E A O,k B D E,k J Q J,k G E K,k K J L,k B M J,k B A T,k G B E,k B D D,k E A G,k E L T,k F M E,k J A Q,k D J L,k F O S,k L E L,k F T E,k L E O,k J M A,k J M F,k L E M,k J A O,k J B E,k B G R,k D R B,k E L L,k E L Q,k G D T,k G R R,k G S R,k J K A,k K J E,k F T B,k F S Q,k E R R]), ([P K O S,N K M O,P F I J,P R S T,N J M O,P L Q T,P G K L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k G E E,k B J J,k G D R,k E J R,k B S I,k B M K,k G I T,k D J D,k E A O,k B D E,k G E K,k K J L,k L E Q,k B M J,k G B E,k B D D,k G F Q,k E A G,k E L T,k B I M,k E E L,k F M E,k B I G,k B I A,k J A O,k J A Q,k E L E,k E L L,k D J L,k G D T,k J K A,k F O S,k G G G,k E M D,k E M S,k E O I,k G E O,k K J E,k E L Q,k J M F,k F G K,k F T E,k A E O,k A M G,k G L T,k L E K,k D G L,k G L R,k J B M,k D M E,k I L K,k I Q J,k D L T,k E T T]),
  ([P A B D,P J K O,P M O Q,N D F Q,P B E J,P L Q T,N A F Q,N M Q R,P G J R,N I Q R,P G J M,N A F I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k D I J,k E R R,k B M K,k D J D,k E A O,k G F J,k B D D,k B M J,k G B E,k F M E,k D T F,k J S E,k J A Q,k G J S,k A I B,k D L A,k F K M,k I L D,k I Q F,k I Q R,k E I K,k E T T,k F A G,k D L T,k G S T,k I L K,k I L S,k E G B]), ([P M O R,P L Q T,P R S T,P F I J,N K L Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E G,k B J J,k F F K,k G D R,k B M B,k G I T,k D J D,k E A O,k B D E,k K F B,k K K J,k G E K,k K J L,k E M L,k K G S,k G B E,k B D D,k B D K,k G F Q,k B T T,k E L T,k K G D,k E D R,k F M E,k L E R,k J A Q,k B L E,k B S G,k E J L,k E O E,k E Q T,k D J L,k B L J,k J J J,k J S E,k F O S,k B J S,k B E S,k E L L,k E L Q,k J E B,k J E E,k G E S,k G G G,k J M F,k D J I,k F G K,k F T E,k A M G,k I L J,k I D L,k D M T,k E E L,k E E S,k G J T,k D D S,k L E S,k D B M,k D D F,k I I Q,k F J K]),
  ([N A B D,P L Q T,P E M O,N D F G],[k A A A,k A A B,k A A I,k A A J,k A A M,k A A Q,k D B S,k D B Q,k B D E,k I I R,k B D D,k F J K,k F I K,k D D F,k I D T]), ([N D F L,N J K M,P D G J,P G J L,P D E G],[k A A B,k I D L,k I D S,k E E D]),
  ([P L Q T,P F I J,P R S T,N K L Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E T,k B J J,k F F K,k F R B,k G I T,k D J D,k E A O,k B D E,k E J M,k E O K,k E Q F,k E R G,k E S I,k G E K,k A K R,k G B E,k B D D,k B L K,k G D S,k E L T,k L F A,k D T F,k E D R,k J S G,k F M E,k G J S,k J A Q,k D L B,k D J L,k F O S,k D O M,k J E D,k D J J,k L F B,k E S R,k F D K,k G Q Q,k G J L,k D D O]), ([N A B E,P G M O,P E G M,P K O R,P F K R,N B D F,P G J K,P R S T,N G J M,P E F L,N B E G],[k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k A S R,k A B M,k D D K,k D J D,k B D E,k F O D,k D E I,k B D D,k D B J,k G R G,k G T T,k F A L,k I R B,k I S J,k J D E]),
  ([N G J M,P E F L,P A B D,P D L Q,P R S T,P E G M,N B D F,N B E G,N K L Q,P F I J,N F Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E G,k L F D,k B B K,k J M F,k F R B,k B F K,k B M D,k D J D,k B D E,k E O Q,k K I S,k D K L,k F M B,k B D D,k B Q B,k E L Q,k J J F,k F B T,k I M A,k B Q A,k E Q S,k G A A,k E K A,k J M K,k E R R,k F L S,k J K J,k K K D,k E M E,k J M G,k D Q L,k E J R,k E J S,k K G E,k B O M,k E O L,k K I O,k J D S,k E K T,k J O G,k L F E,k F A O,k F A R,k D O J,k F O J,k G J K,k D E I,k G R K,k G S F,k I R B,k A G S,k F A L]), ([P D Q R,P G I K,P B G L,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A M,k B J J,k F E J,k F J R,k B J I,k B F R,k B G I,k I A I,k B G G,k D E G,k G O G]),
  ([N B G I,P E G J,N K M O,N O S T,P K M R,N D Q R,N I K R,N K R S,N A D E,P B G K],[k A A D,k A I R,k D E G,k D Q M,k G K S,k K D F,k I R Q,k D R D,k J E J]), ([P E G J,N B D F,P R S T,N F Q R,N K L Q,P A B D,P D L Q,P F I J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L B O,k D K S,k L F D,k B B K,k J M F,k F R B,k A R S,k B A R,k F T T,k B M D,k D J D,k B D E,k D R O,k K I S,k D K M,k G Q Q,k A J L,k B D D,k B Q B,k E I B,k E L Q,k F Q K,k B Q A,k A S K,k F O D,k J A O,k E K A,k D J J,k F B T,k F M B,k I M A,k L F F,k G A A,k J J E,k E R R,k E R G,k F L S,k K G S,k J I J,k J K J,k K K D,k E Q M,k J G T,k J M J,k D R E,k E K D,k A I S,k J G R,k L F G,k L F I,k G R D,k G R F,k I R Q,k I S I,k J E I,k E B R,k E L B,k I R B,k J O I])
]
private def rs12 : List (List Lit × List Cid) := [
  ([P K M R,N K M O,P F I J,N D Q R,P B G I,N B D F,P D E G,N F Q R],[k A A A,k A A B,k A A D,k B B K,k B J J,k J M J,k B J I,k E K D,k F M K,k G R F,k E D G,k I S I,k J I O]), ([P G I K,N K M R,N L Q T,P R S T,P A B D,P F I J,N K R S,P B G I,N B D F,P D E G,P G K L],[k A A A,k A A B,k A A D,k A A M,k G R F,k B F O,k B J J,k F K S,k F M O,k L D G,k B J I,k A F K,k E D J,k B L R,k G S E,k A G D,k J O F,k F A E,k I G I,k I Q O,k E O S,k K K D]),
  ([N K M R,P B G I,P R S T,P F I J,P D F L,N E G J,N D Q R,N K R S,P A B D,N L Q T,P G K L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k B B K,k F K S,k F R B,k A R R,k D J G,k E Q D,k E A O,k B D E,k D J L,k I S L,k B A T,k B D D,k J J F,k A M G,k E S R,k E Q S,k F T E,k L F L,k J M A,k J M K,k E K F,k E D L,k I R K,k G Q Q,k D O L,k D D L,k D O E,k A G T,k G J L,k F A O,k G Q M,k F G R,k E R R,k F D I,k E B T,k J B F,k K K D,k E M T]), ([P J M O,N F L O,N E G J,N B D F,P F I J],[k A A A,k A A B,k A A D,k J J G,k F R B,k B A R,k E D F,k J J E,k G Q Q,k D O A]),
  ([P K M R,N D Q R,N B D F,P F I J,N K M O,P D E G,N F Q R],[k A A A,k A A D,k A A I,k A A M,k A A O,k L F K,k B B K,k E A O,k D Q M,k D Q S,k B A T,k J I O,k F M O,k J L T,k I S I,k D M S,k E F B,k G R E]), ([N F L M,N K M R,N L Q T,P R S T,P F I J,P I J R],[k A A A,k J K J,k J I K,k K K D,k E Q M]),
  ([N D Q R,P A B D,P R S T,P F I J,P D F L,N K L Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L F D,k B B K,k F K S,k F R B,k E Q D,k G I T,k E A O,k A L K,k B D E,k E M O,k E O Q,k K I S,k I S L,k A I E,k A K R,k A O S,k B D D,k J J F,k A O R,k A M G,k E S R,k E Q S,k F T E,k A F I,k J M F,k J M K,k L F J,k D K T,k B Q B,k A R R,k D J G,k L F O,k B Q A,k E R G,k E F Q,k K G S,k L F Q,k L F M,k L F R,k D Q Q,k D Q S,k A M D,k F M K,k I S O,k L D G,k A M A,k D M S,k E G A,k B L R,k F A E,k F D I,k G S B,k G J F,k D D R]), ([N B G I,P F L M,P D F L,N B D Q,N E I J,P B J M,N D F G,N A D Q,P R S T,P D E G],[k A A D,k A A G,k A A I,k A A K,k A A M,k A L B,k L E G,k D E G,k D R S,k D Q S,k E Q D,k K K J,k B G I,k F M O,k J J O,k L D G,k B G G,k D M S,k A M G,k G O I,k G O G,k F T E,k G J F,k J M D,k D D R,k G T Q,k I A D,k E R E,k E G B,k F S L]),
  ([N K M R,N E G J,P D F L,P R S T,N B D F,P G J K,N B D Q,N A D Q,N A B J,N L Q T,P F I J,P I J R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k L E G,k G E S,k L F R,k B B K,k F R B,k G D O,k A R R,k B A R,k K K E,k D J G,k K K J,k D E M,k E E S,k B K M,k D J L,k F Q O,k J K M,k A M G,k G O I,k F T E,k J L Q,k B O K,k A J B,k B I O,k L F T,k I A I,k E D R,k J S E,k J S G,k G Q Q,k E Q S,k E R E,k D D L,k J M K,k F S L,k G J L,k E K G,k D O L,k D O O,k I M D,k F O O,k G A A,k E R R]), ([P B G I,N B G J,N K L Q,N I K M,N B D Q,N D F I,N A D F,N B D L],[k A A G,k A A I,k A A K,k A A M,k A A Q,k G J M,k B K M,k I A I,k G F J,k D E I,k I A G,k J S G,k E K D,k E R G,k K G S]),
  ([P A B D,P D F L,P R S T,P F I J,N K L Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L F D,k L F S,k B B K,k F R B,k J I B,k D B G,k E Q D,k G I T,k E A O,k B D E,k E M O,k K I S,k F A L,k F E J,k J A G,k B A T,k B D D,k A D T,k A G S,k A M F,k E S R,k G O I,k G L Q,k F T E,k J M D,k J M F,k L F J,k B Q B,k D R L,k E L Q,k B Q A,k G L O,k G S F,k D I S,k D E M,k L G A,k J L T,k J M J,k L G B,k D E G,k D Q L,k D Q O,k G L M,k J M G,k L F G,k D R E,k A J B,k K G S,k G T Q,k E R G]), ([N K M O,P K M R,P R S T,N F Q R,P F I J,N A B D,P G K L],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k B B K,k B J J,k G D O,k D B J,k D B L,k E A O,k J M J,k B J I,k B K M,k B A T,k E K D,k J L T,k B G A,k F M K,k E F B,k B F T,k D G F,k E D G,k G K R,k G M T,k J M I,k F B S,k E I O,k I B K,k I J A]),
  ([P D F L,P F I J,P R S T,N K L Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k L F D,k L G D,k B B K,k F K S,k F R B,k B A R,k D B G,k B M D,k G I T,k B D E,k E M O,k E O Q,k K I S,k D B J,k D B K,k D B Q,k D B T,k D B F,k B D D,k F O J,k F I G,k A M G,k I A J,k I B D,k J J F,k F I R,k F I S,k F L K,k E Q S,k J M F,k J O Q,k E R R,k J M K,k E L Q,k B Q A,k F I E,k F O D,k E F Q,k L F R,k L G E,k K G S,k E J M,k E R G,k I I K,k J J E,k J J G,k D G I,k E D F,k F E O,k G J G,k G J J,k E K F,k A B R,k I B I,k F B S]), ([N F Q R,P J M O,N D F L,N K R S,P K M R,P F I J],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k K O M,k B B K,k J M F,k B J J,k G D O,k B M B,k E A O,k B D E,k G F J,k J A Q,k J M J,k D R L,k E I B,k E L Q,k E R A,k K G E,k B J I,k B A T,k B D K,k E M L,k D J L,k G R T,k I D Q,k J A O,k L B D,k J L T,k I D O,k D B L,k D J Q,k D J G,k E O L,k E G A,k E T D,k I D M,k J L K,k I J E,k D G K,k E D K,k A S Q,k F E Q,k J S G]),
  ([P E G I,P A B D,N A F Q,N D I J,P G K R,N I Q R,N J K M,N E G K,P J K R,P K M O,N A F I,N D F Q,P D E G,N E F Q,P D E I],[k B O L,k I K F,k A J R,k J T L,k J T Q,k G J S,k E E D,k D O D,k D L E,k G Q S,k I Q G,k G Q A]), ([P A B D,P J K R,N G Q R,N J K M,N A F Q,N D F Q,N D I J,P G K R,N I Q R,N E G K,P K M O,N A F I,P D E G,N E F Q,P D E I],[k A A D,k A A I,k A A M,k L G I,k E D R,k G Q I,k I K T,k G K Q,k D K T,k D M D,k G O T,k I O O])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P K M O,P K M R,P R S T,P F I J,N K L Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L F D,k L G F,k G D S,k F F K,k G I T,k D J D,k E A O,k B D E,k E M O,k K I S,k I D T,k K O M,k K G S,k B B F,k G F Q,k J A Q,k E J M,k E O K,k E R G,k G D M,k D J L,k L G G,k F G K,k F L I,k F M I,k F T E,k I K I,k J E D,k J E F,k D J J,k D J Q,k I D M,k I D Q,k E F I,k E I B,k L G J,k D B Q,k D D F,k I I R,k I A O]), ([P K M R,P F I J,P R S T,N K L Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k L F D,k L G F,k L G K,k B B K,k G E A,k E A O,k B D E,k E A K,k E M O,k E O Q,k D S Q,k K O M,k D R I,k E G M,k E L E,k B B F,k G F Q,k J A Q,k G R T,k I D Q,k J A O,k G D M,k D J L,k D B L,k D J G,k I D O,k I D M,k E F S,k E F B,k J M J,k J T Q,k E T E,k F G K,k I K F,k A E O,k E D R,k G L S,k I K T,k D M O,k D K T,k I O R,k G O T]),
  ([N E G I,N J M O,N K M R,N E I L,N A F Q,P A B D,N L Q T,P R S T,P M O Q,N D F Q],[k A A D,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k A S D,k E D R,k E A O,k E F L,k G Q I,k I K T,k L D G,k B B B,k J J M,k G K Q,k D F L,k D K T,k E G B,k E G E,k G D M,k D M K,k G Q E,k G O T,k G D I,k K K D,k I O Q,k E Q M,k E I L,k J B J,k I F B,k D J O]), ([N E G J,N D L M,N E J K,N M R S,N A F Q,P A B D,N A F I,P E G I,N I Q R,N G I Q,P D G J,N G J K,N J M O,N J R S],[k A A G,k A A M,k A A Q,k D M T,k E E L,k E E S,k G F J,k G J T,k J T M,k I Q R,k D D S,k E I L,k G Q B,k G S T]),
  ([P B D I,N M R S,P D G M,N I Q R,P D E G,N I L M,N A F Q,P A B D],[k A A M,k G Q A,k E T Q,k I Q I,k I F F,k E F O]), ([N I L M,N J L M,N A F Q,P D G M,P D E G,P A B D,N E G K,N D F Q,P D E J,N D F L,N A F I,P E G I,N G J K,N J M O,N J R S,N L Q T,P R S T,P M O Q],[k A A A,k A A B,k A A G,k A A M,k A A Q,k A J S,k I D K,k I K F,k A S M,k K O J,k I D T,k K K E,k B D E,k A J R,k E K J,k I L S,k G F Q,k G J S,k K K D,k D L A,k L G Q,k L G O,k D L S,k G Q S,k I D L,k G Q F,k D D M,k E L T,k G K G,k I K K,k D O S]),
  ([P D E J,P D G M,P A B D,N D F L,P D E G,N D F Q,N A F Q,N E G K,P E G I,N J M O,N L Q T,P R S T,P M O Q,P F I J,N K R S],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A M,k A A Q,k A J S,k A R T,k I K F,k B J J,k F F K,k I D Q,k B S M,k B D E,k A J R,k E G A,k E I B,k E I A,k G F Q,k G J S,k B J S,k J K A,k J T L,k G E S,k G G G,k D L A,k E R R,k G E G,k L G R,k B L M,k I L K,k E L S,k D L T,k I D L,k G Q A,k E E S,k I Q F]), ([N K M O,N D F Q,P R S T,N A F Q,P A B D,N D F L,P F M T,N K R S,N E G K,P D E G,N L Q T,P F I J,N K M R],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k K O M,k E F B,k E F I,k B J J,k F F K,k B S M,k D A T,k E S I,k B D E,k J A Q,k B J I,k E F G,k E S G,k G F Q,k D J L,k I D O,k I K I,k E F S,k B J K,k G E M,k L G M,k A J R,k G K A,k I K F,k G J S,k J T S,k D L J,k L G S,k A J T,k D F A,k D L A,k J E E,k J T L,k E Q S,k D R L,k J T R,k K K Q,k D L F,k I J R,k I L G,k I Q G,k G G G,k G Q A,k E Q L,k E R R,k D L T,k J B O,k I L K]),
  ([P K M O,N K M R,N L Q S,N K L Q],[k A A A,k A A I,k A A K,k K I A,k K A O,k D A E,k E Q M]), ([N I L M,P G J K,N L Q T,P R S T,N G I L,N K M R],[k E K J,k J S A,k K K D,k E Q M]),
  ([N D F Q,P K O R,P R S T,P E G I,P D E G,N K M O,P A B D,N D F L,N A F Q,N K R S,N E G K,N L Q T,P F I J,N K M R],[k A A A,k A A B,k A A G,k A J S,k A S A,k E F I,k L G T,k B B K,k F F K,k A J R,k J Q L,k B B A,k G J S,k I O I,k J M A,k D L F]), ([P K O R,N E G K,N D F L,P E G I,P A B D,N A F Q,P R S T,P D E G,N K M O,N K R S,N L Q T,P F I J,N K M R],[k A A G,k L I D,k F T E,k G O S,k L A K]),
  ([P D E G,P E G I,N K M O,P A B D,N D F L,N A F Q,N K R S,N L Q T,P F I J,N K M R,P R S T,P G K L],[k A A A,k A A G,k A A I,k A A K,k I D K,k I D M,k E K M,k L I E,k E Q S,k J J F,k J J J,k J S E,k B E J,k E L Q,k B E I,k J M F,k B F A,k F T E,k L G T]), ([N D E G,N A F Q,P A B D,P F I J,P R S T,N K R S,N K M O,N E F L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A M,k A A Q,k L E G,k B J J,k G D R,k J A Q,k D J G,k D J I,k G I T,k B D E,k K K J,k K J L,k D J L,k J A O,k E D B,k G F Q,k E L E,k E L L,k E L Q,k A E O,k G D T,k J K A,k J M F,k G G G,k F T E,k E M S,k E R R,k I K I,k G E G,k J B M,k J E B,k B L M,k I L K,k E O A,k E A F,k D L T,k G E B,k G L R,k G Q A,k D M E,k I Q J]),
  ([N D F Q,N A F Q,N J M O,N K M R,P A B D,N L Q T,P R S T,P M O Q,N E G I,P D E I],[k A A M,k L G M,k I K I]), ([N A F Q,P A B D,N D F L,P F I J,N K R S,P R S T,N K M R,N L Q T,N K M O,P G K L],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k K O M,k D A T,k J A Q,k L I G,k E S G,k D J L,k L I F,k E D F,k G E M,k L I I,k A D K,k F T E,k A D L,k J M F,k G L K,k D J B])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N E G I,N L M O,P F I K,N F Q R,P R S T,N G I K],[k A A A,k A A I,k A A K,k E D L,k E D R,k J M K,k L D G,k E Q S,k K A L]), ([P A B D,P F I J,P R S T,N K R S,N D F L,P G K L,N K M R,N L Q T,N K M O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O M,k L I J,k B B K,k B J J,k F F K,k B A R,k E S I,k E A O,k J A Q,k F G K,k B J I,k B A T,k D J L,k J M F,k I D O,k B Q B,k D R L,k E L Q,k E G A,k B Q A,k G R T,k I D S,k J A O,k B J S,k J L K,k D T M,k D J G,k L F R,k I D M,k J O A,k E F I,k L I K,k A J R,k F M O,k G J S,k E K G,k J S E,k J M L,k E Q S,k E R T,k J M A,k D L F,k I O I,k E T G,k G Q L,k J R Q,k F G R,k I O A,k J K O,k E S T]),
  ([P F I J,N K L Q,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k L E G,k L F D,k L G F,k L G L,k B J J,k G D R,k D B G,k E A O,k B D E,k K K J,k E M O,k K I S,k D S Q,k I D T,k K J L,k D B F,k G F Q,k B T R,k L I A,k L I L,k A A R,k D B J,k D B L,k D B M,k D D F,k I D M,k I D Q,k D D M,k E G M,k E G T,k E I B,k G D T,k J K A,k J M F,k G G G,k F L I,k E J E,k E R R,k A I Q,k I A O,k G E G,k I F I,k I I Q,k B L M,k G B A,k E J I,k E L S,k E D R,k G E B,k G S J,k I A S,k E E E,k J T L]), ([P F Q R,N A B D,N K L Q,P R S T,P E G I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L I M,k F G K,k F L I,k F T E,k G A B,k D B J,k D B L,k D B M,k D B Q,k B K M,k G I T,k E A O,k B D E,k G Q G,k I B A,k D D D,k I K S,k J F A,k I K F,k G I Q,k B D D,k G F Q,k A E J,k G Q T,k I D B,k A M G,k A L E,k I D Q,k D D F,k E G T,k I A O,k I I O,k I I Q,k I I R,k E I O,k E J K,k E J M,k J T O,k K B R,k K G S,k D I B,k E E E,k E G M,k J J R,k J T L,k G B Q,k J S A,k G G G,k E I B,k E R R,k K J E,k G F F]),
  ([P K R S,P I L M,P R S T,P G J K,P D E G,P E G I,P B E G,P D E J,N K L Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A M,k A A Q,k K R F,k K I S,k L I M,k K I K,k B L M,k K A M,k B K M,k B D B,k B M K,k D F I,k B Q M,k G I Q,k B D A,k B L T,k B M J,k F D J,k F K G,k F K J,k I D Q,k E G M,k E G T,k J S R,k J S K,k K J E,k G F M,k G F F,k E R R]), ([N E J K,P B E G,P E G I,P R S T,N I M R,N E G J,N K R S,N J K O],[k A A A,k A A G,k A A M,k A A Q,k E I B,k D G S,k E E E,k B D E,k A E E,k J T I,k G F Q,k F E R,k G M F,k J T L,k K B E,k I B F,k F B R]),
  ([P I L M,N A B D,P E G I,N K L Q,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A Q,k K R F,k L I M,k L I O,k A A R,k D B J,k D B L,k B D B,k B D E,k A L F,k D F I,k J M L,k I D B,k B D A,k B D D,k A L E,k E R T,k D D L,k K M M,k G F O,k E J K,k K B M,k E E E,k L I Q,k L I R,k I D Q,k F D I,k G Q M,k E R R,k F G R]), ([N D F I,P I K M,P R S T,N I L M,P G J K,N F Q R,N G I L,P E J K,P D E J,N F I J],[k A A B,k A A M,k A A Q,k I D E,k D F I,k I D Q,k B D E,k J M J,k B D D,k L I B,k F D K]),
  ([N K M O,P G J K,P R S T,N I L M,N G I L,N A B D,N F Q R,P E J K,N F I J,N G I K],[k A A B,k A A G,k A A J,k A A M,k A A Q,k E K I,k J S A,k E K D,k D B I,k D B K,k D B L,k G J D,k D I T,k F L M,k L I T,k E Q L,k G L G,k F G T,k F R L,k I L T,k F O L,k D D B,k L I B,k A G S,k A R E,k F J R,k E B R,k I S I]), ([P G J K,P I K R,P R S T,P E J K,N A B D,P E G I,N K L Q],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L I M,k L I O,k L I S,k D B J,k D B L,k D B Q,k G I T,k B D E,k F M M,k F M O,k F O D,k I D Q,k B D D,k J S E,k L J A,k E Q S,k K G S,k E J M,k E R G,k J S G,k D G I,k E A R,k G J G,k F Q O,k D B S,k F G T,k D F I,k I D E,k G M R,k J M K,k F B S,k I I K,k I B I]),
  ([P J K R,P E J K,N A B D,P A E F,P R S T,N F Q R],[k A A G,k A A J,k J F T,k D B L,k G M O,k I R M,k F J R]), ([N G J K,N J K R,N K L Q,P R S T,P D E G],[k A A M,k A A Q,k E E G,k E L Q,k L I M,k K I S,k I D B,k F R L]),
  ([P E J K,N A B D,N K L Q,P R S T,P E G I],[k A A B,k A A J,k A A M,k A A Q,k L I M,k L I O,k D B I,k D B J,k D B L,k B K M,k B D E,k F L M,k I D Q,k F M L,k B D D,k D G E,k L J D,k L J E,k F O D,k L J B,k E K F,k K I S,k F I K,k L A Q]), ([P G J K,N A B D,P R S T,P E G I,N K L Q],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k L I O,k L I S,k L J F,k D B J,k D B Q,k G I T,k F M O,k F O D,k J S A,k B A F,k D G R,k E G M,k A E E,k K G S,k G J G,k E I G,k E J M,k J S G,k I I R,k E A R,k F J K,k J L Q,k K I S,k E I B]),
  ([N E G J,N A B D,N F I J,P R S T,N G I M,P L M R,P L M O,N F Q R,P E G I,N G J K],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E G,k D G G,k E E D,k E E E,k D B L,k D B M,k E A Q,k B D E,k K K J,k G J G,k B J M,k K A O,k B D D,k G F Q,k E S F,k E S I,k K B R,k J O A,k K D A,k E J K,k E E L,k B A Q,k I I Q,k J L R,k I E O,k A G Q,k F J K,k F J O,k K K D,k I G E,k E I L,k E K S,k D B S,k F G T,k D F I,k I E F,k G M R,k J M M,k F B S,k I I T,k I B J]), ([N A B D,P E G I,P R S T,N K L Q],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k L I M,k L I O,k L I S,k L J G,k D B I,k D B J,k B L O,k F L M,k F M O,k L J E,k F M Q,k A R D,k E B B,k E K G,k E K J,k L J I,k I D B,k F D F,k F G T,k F R L,k A A T,k D D A,k K K D,k D E F,k E K S,k I A F,k F J R,k I S B,k I S D,k I S F,k J A T,k E B M,k E M E,k K A O,k I S G,k E S I,k E B Q,k K B J])
]
private def rs15 : List (List Lit × List Cid) := [
  ([N D Q R,P J M R,P G K M,P E G J,N B D I,P D E J,N J M O,P F J M,P D F I,P I M R,P J K R],[k A A J,k A A M,k A A O,k A A Q,k I R O,k I S G,k A F M,k I S D,k D J D,k F D F,k D Q A,k G Q R,k F L M,k G K E,k J B A,k D D M]), ([P J M R,N F L M,N F Q R,N F I J,P E G J,N J M O,P G K M,P R S T,N B D I,P D E J,P D F I,P I M R,P J K R],[k A A G,k A A J,k A A M,k A A O,k A A Q,k D J D,k B D E,k F L M,k B D D,k A R D,k D G E,k D M R,k E B Q,k L J K,k F E J,k F J R,k G O J,k G O M,k I A F,k J B F,k G R B,k D D M,k G K L,k G O E,k D Q A,k J G A]),
  ([P D E G,P M O R,P R S T,P E G J,N F Q R,N F I J,P J K R,N K M R,N L Q T,P M O Q,P A B D,P E G I],[k A A A,k A A G,k A A M,k A A O,k A A Q,k A K A,k I D B,k B O L,k F M O,k A J D,k B D E,k A L L,k K R F,k B J M,k F L M,k B D D,k F S E,k A L K,k B G B,k E K G,k E K J,k D M R,k K D A,k E T Q,k F S L,k K K D,k E K S,k E M T,k L J L,k E M E,k I G A,k J B E,k I T J,k G T T,k F A L]), ([P D Q R,P M O R,N F Q R,P E G I,P E G K,N K M R,N L Q T,P R S T,P J K R,N F I J],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A M M,k B R J,k F E J,k F J R,k D A T,k D J D,k B D E,k A M Q,k E S G,k F L M,k B D D,k A D L,k A R D,k D G E,k D M R,k D F I,k A R B,k G O J,k A L L,k K R F,k K B A,k K K D,k E M T,k J B F,k J B M,k F S L,k I A D,k E K G,k D D R,k J F A,k G O E]),
  ([P D F I,N M R S,P I K R,P E G K,P R S T,N G J K,N D Q R,P F I M],[k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E G,k I S A,k I S D,k E Q D,k D J D,k A L L,k D B B,k F L M,k I S L,k E B F,k L B M,k K D T,k E O E]), ([N I L M,P M O R,P E G J,N F Q R,P R S T,P E G K,P A B D,N F I J,N G J K,N D Q R,N K M R,N L Q T,P J K R],[k A A A,k A A J,k A A M,k A A O,k A A Q,k L E G,k B K A,k K B A,k B L O,k D J D,k B D E,k B J T,k K K D,k F L M,k B D D,k B D J,k E M T,k A R D,k E B D,k J B A,k J B M,k A R B,k L J Q,k D J L,k D K J,k A K K,k I K I,k I R L,k E S R,k E S T,k I R S,k E T G,k A J G,k D S R,k J B F,k B E B,k J O A,k J R M,k J E K,k K D K,k E M I]),
  ([P D F Q,N B D J,P J K R,P E G K,P A B D,P B D F,P D E I,P I L M,P R S T,P M R S],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k E T G,k G Q L,k B D B,k B D E,k J R Q,k F G R,k G F O,k B D D,k E R R,k B E A,k F O O,k E S T,k J E B,k I O B,k E O D,k D M E,k K B M]), ([N B D J,P E G K,N F Q R,P J K R,P D E I,P A B D,P B D F,P I L M,P R S T],[k A A A,k A A E,k A A I,k A A K,k A A M,k A A Q,k B D B,k J M L,k E R T,k G F O,k L J S,k I K I,k I O J,k J E B,k D M E,k E O D,k K B M]),
  ([N K M O,N L Q T,N F I J,P A B D,N F Q R,P J K R,P E G J,N G J K,P R S T,P E G I],[k A A A,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k E L E,k D A T,k E S I,k D J D,k B D E,k E S G,k F L M,k G F Q,k A R D,k K B Q,k A R B,k L J M,k D J L,k D J I,k L J O,k L J R,k K R F,k D K J,k L J T,k G K K,k F F Q,k G Q O,k E R R,k F G R]), ([N D F I,P J M S,P R S T,P A B D,P G M O,N F I J,P E G J],[k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k D F I,k D K J,k D S E,k I D B,k B M B,k D J D,k B D E,k D J J,k I D A,k B D D,k B D K,k J E D,k A R B,k E S R,k E T D,k D J L,k K O M,k D S S,k I K I,k J D G,k A D L,k E T G,k B E G,k F E J,k J R M,k I R L,k K D J]),
  ([N D Q R,N J K M,P J K R,P J M O,P G M O,P E G J,N B D I,P D F I,P I O R,P F J K],[k A A J,k A A M,k A A O,k A A Q,k A F M,k I S E,k I S F,k D J D,k F D F,k G Q R,k F L M,k A D B,k J D A,k J D B,k D D O,k D F B,k G K E,k I R M,k D O Q]), ([P E I L,N A D Q,P J K R,P B E F,N F Q R,N J K M,N E I J,N B D Q],[k A A M,k G O L,k I A D,k A E G,k D D R,k D G R,k G O E,k J F T]),
  ([N L Q T,P E G J,P J K R,N F Q R,P R S T,N G J K,N K L Q,P E G I],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E G,k L I M,k L J J,k K K E,k D J D,k L K A,k F L M,k K A O,k K G S,k K I M,k A R D,k D M R,k E B B,k B G R,k E O K,k E R G,k D A M,k A R B,k E B M,k E M F,k K E B,k L K B,k A L L,k A L K,k E T Q,k L K D,k F A L,k F E J,k I A F,k G O M,k L K E,k G R B,k J E D,k D D O,k G K L,k G O E,k D O Q,k J F T]), ([P E G J,P J K R,N F Q R,P R S T,N G J K,N K L Q,P E G I],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L I M,k L J J,k L K F,k D J D,k B D E,k F G B,k F R L,k J Q T,k G F Q,k G K K,k D K J,k I D A,k I D B,k E T G,k A R B,k D J I,k I O J,k D J L,k D M E,k F O S,k K B R,k J E B,k E O D]),
  ([P L Q T,P B D F,P R S T,N F Q R,N E G J,P G J M,P A B D,N G J K,P D G I],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k B G R,k D R R,k E E E,k E E F,k F G B,k J Q G,k J Q J,k J Q T,k K A O,k A J Q,k B J Q,k B J R,k G J S,k E S S,k E T B,k E T G,k E S I,k F O S,k B K E,k G I M,k D L A,k E E K,k E E R,k I E Q,k I L D,k I O G,k I F R,k I J Q,k J O A,k E E S,k G G G,k E G B,k K G O,k E R B,k G F F]), ([P D G J,N D F Q,N L Q T,P R S T,N E G J,N F Q R],[k A A A,k A A B,k A A I,k A A K,k A A Q,k I O G,k B J J,k E Q D,k E E S,k B B L,k K G K,k J M S,k I L B,k E E K])
]
private def rs16 : List (List Lit × List Cid) := [
  ([P A F I,P I L M,P R S T],[k A A E,k A A G,k A A M,k A A Q,k F F Q,k G Q O,k E R R,k F G R]), ([P I L M,P B D F,P R S T,P A B D,N E G J,N L Q T,N F Q R,N G J K,P D G I],[k A A A,k A A E,k A A G,k A A I,k A A M,k A A Q,k L K K,k E E E,k B D E,k J M L,k G J S,k B J Q,k B D D,k E R T,k D L A,k B K E,k L K J,k E E K,k E T G,k G Q L,k J Q S,k J R Q,k F G R,k E R R,k B E A,k F T L,k E S T,k K G I,k I M T,k E E S]),
  ([P B D F,P G J M,N G J K,N F Q R,P R S T,N G I L,P J K R,P A B D,N E G J,P D G I],[k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k A S O,k L K I,k J S G,k E A Q,k B D E,k A S M,k L K L,k E R G,k J L R,k B D D,k D J O,k E K G,k E K J,k E S R,k J O A,k K K D,k I E M,k E I L]), ([N D Q R,P D I M,P M O R,P D F I,P I M R],[k A A J,k A A M,k A A O,k A A Q,k I T F,k I S D,k D J D,k E B J,k F L M]),
  ([P B E J,P M O R,P R S T,N F I J,P D F I,P I M R,N B D I,P E J M,N F L M],[k A A G,k A A M,k A A Q,k G S S,k G T A,k B D E,k L K O,k B D D,k F E J,k F J R,k G O F,k I A F,k D E F]), ([P J K R,N F Q R,P E G I,P R S T,N G J K,N K L Q],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E G,k L I M,k L J J,k L K G,k E A Q,k B D E,k K K J,k A R O,k A S O,k D G G,k D M T,k E E D,k G F Q,k D J L,k A S M,k F E Q,k B J M,k K A O,k A J R,k E S F,k E S I,k K D A,k E E L,k J L R,k L K M,k D K J,k A L L,k F D F,k F R L,k K R F,k A L K,k B G B,k E K G,k E K J,k E T Q,k F S L,k K K D,k E I L,k E K S,k L K Q,k D D S,k G J F,k G J Q,k I G E,k A D Q,k F E F]),
  ([N J K R,N G J K,P R S T,N K L Q,P A B D],[k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k E L Q,k L I M,k L J E,k B K M,k G I T,k D J D,k B S G,k K I S,k D J I,k D J J,k G I Q,k F L M,k B S I,k F G B,k F R L,k J Q J,k J Q T,k A R D,k B O O,k G K K,k D K J,k A R B,k K K K,k D M E,k E T G,k D J L,k G G G,k F O S,k E R R,k J E D,k E O K,k K G S,k E L E,k I L O,k E M S,k K J E,k J B M,k G F F]), ([N J K O,P I Q T,P I L M,P A B D,N D F Q,P J K R,P R S T,N F I J,N G J K,N A F I,P F M T],[k A A E,k A A G,k A A I,k A A M,k A A Q,k K R F,k D I G,k G K K,k B D E,k D K J,k G I M,k D M E,k G F Q,k E T B,k B O S,k I Q J,k I J T,k E T T,k G G G,k D L T,k E R R,k I L K]),
  ([P L Q T,P I L M,P R S T,P A B D,N A F Q,N D F Q,P E G I,N G J K,N F I J,P J K R,P F M T],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K R F,k L D G,k L K K,k B L K,k B L M,k B M K,k D J D,k B D E,k J J K,k D K J,k D S F,k D T F,k E R L,k B M J,k I D A,k G F Q,k G I M,k E T B,k B K E,k B K G,k G J S,k L K T,k A R B,k D L A,k K B R,k D J L,k E O D,k F O S,k J E B,k J E E,k D J I,k I D B,k D M T,k E E K,k E E L,k E E R,k G J T,k I F R,k I L D,k I J Q,k D D S,k G G G,k E R B,k L E S,k G F F,k E E S,k K G O]), ([P L M Q,N L Q T,N B D J,P J K R,P D G J,N E I L,P R S T,P A B D,N A F Q,N D F Q,P I L M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k I L K,k K R F,k L K K,k G I F,k B J J,k B L M,k E G G,k K A M,k B D E,k A L K,k D L T,k I E B,k E M K,k B Q M,k G F Q,k G Q A,k E L E,k K B T,k I Q F,k I Q J,k K B Q,k D M J,k D M E,k L I J,k I L R,k J E E,k K B R,k E L S,k D J O,k E O D,k I L B,k G K M,k J E B,k K G K,k D E R,k E E S,k I D B]),
  ([P M Q R,N E I L,N D F L,N D F M,P D G J,P D J L,N F I J,N G J K,N A F I,P F M T,N D F I,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k D I D,k D I G,k L E G,k G A R,k G G G,k G J A,k G J D,k E G F,k B J I,k G I M,k K K J,k D K E,k I J Q,k B S O,k B K L,k A J K,k E E R,k B E T,k G I Q,k I D B,k K K K,k D J I,k K A S,k J D J,k E O A]), ([N D E G,N D F Q,N E I L,N M Q R,P A B D,N A F Q,N I Q R,P J K R,N G J K,N B D J,N K L Q],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k E R R,k D J I,k D J J,k G F J,k J E B,k J E D,k E O D,k E O K,k K B R,k K G S,k D M E,k E L E,k I Q J,k I L O,k G Q A,k E M S,k D L T,k J B M,k I L K]),
  ([P I L M,P J K R,P R S T,P A B D,N A F Q,N D F Q,P E G I,N G J K,N F I J,P F M T],[k A A E,k A A I,k A A J,k A A O,k A A Q,k K R F,k L D G,k L K K,k L L A,k D J D,k B D B,k D K J,k D S F,k D T F,k G K K,k I D A,k B D A,k E T B,k B K E,k G J S,k A R B,k E S Q,k D M J,k D L A,k D J L,k I F M,k L L B,k L L D,k E R R]), ([N G J K,P E G I,P R S T,N K L Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E G,k L I M,k L J J,k D J D,k B D E,k K K J,k L K S,k F L M,k B D D,k G F Q,k L K R,k A R D,k E B B,k F G K,k F M I,k F T E,k J Q L,k J R T,k A R B,k A E L,k J F A,k A L R,k A M G,k L L F,k D J L,k G K K,k D T F,k D K J,k B L O,k E K G,k E K J,k I K I,k G J S,k E T K,k G J A,k D L A,k L L E,k A J T,k I D B,k I K F,k I D Q,k E E D,k E E E,k K A O,k K B R,k E S F,k E S I,k E J K,k I L S,k K D A,k B A Q,k E E L,k I T L,k K M G,k B Q J,k L G O]),
  ([P D Q R,N E G J,P E G I,P G I Q,P B E F,P E F Q,P R S T],[k A A G,k F E J,k F J R,k G O E,k I A A,k D D L]), ([P J K R,N I L M,P E G I,N K L Q,P R S T],[k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k L E G,k L I M,k L J J,k L L G,k G I T,k D J D,k B D E,k B I F,k F L M,k G F Q,k B I E,k A R D,k D M R,k J T L,k A R B,k A S J,k D J L,k A S I,k A J R,k A K O,k E T M,k F Q K,k J G S,k D J G,k F M O,k I K F,k J S A,k J S E,k J T A,k F T E,k B O J,k B O L,k E Q T,k B D G,k J L Q,k E A R,k J S G,k B Q I,k K G S,k E G M,k J F T,k L L I,k I R E,k I R G,k I S B,k E F B,k D K J,k I S T,k E T G,k D L F,k J R E,k K A G])
]
private def rs17 : List (List Lit × List Cid) := [
  ([P B D F,P D F Q,N K L Q,P D E G,P E G I,N I L M,P R S T],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k A G A,k L E E,k L J J,k L L G,k L L J,k F I R,k F M O,k G I T,k B D E,k F J R,k A B B,k E T G,k D Q R,k J S E,k E M L,k B D D,k I R E,k F B A,k J Q T,k E Q T,k E S R,k A I D,k K I S,k L I B,k I D M,k E I B,k E F I,k I D Q,k B J E,k D J Q,k I R I,k A S Q,k J S G,k E R G,k K G S,k E F B,k J L T,k J T E,k D Q G,k B D G,k K A G,k J R E]), ([P G K M,N F Q R,P E G I,P K O S,N E G J,P B E F,P R S T,P D F I,P K M R],[k A A G,k A A J,k A A M,k A A O,k A A Q,k J L T,k D J G,k B D E,k E B A,k F M O,k F S E,k J T E,k J T Q,k B D G,k I S B,k F S G,k L L I,k K A G,k J F S]),
  ([N K M O,N E K M,N A D L,P E K L,N B D L,P G K L,N E G J,N G K M],[k D Q B,k E F B,k G L L,k G S A,k D D L]), ([N E F Q,N B E J,N A F I,P E G I,N F Q R,N E G J,N M R S,N O S T,N L Q S,N K L Q,N A D L,N B D L,N G K M,P K M R],[k A A G,k A A I,k A A K,k A A M,k E J A,k E M M,k J G B,k B T Q,k J F A,k L L M,k K G S,k E R G,k J S G,k A S R,k D O A,k A S Q,k G J T,k D D T]),
  ([P D Q R,N G K M,N K L Q,N E G J,P E G I,N F Q R,N M R S,P K M R,P E J K,P D L Q,P R S T],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E G,k L G L,k L J F,k L L G,k J A M,k D B G,k F E J,k F T T,k D J G,k D J D,k E A T,k B G K,k D B F,k A D T,k G O D,k G O M,k F M O,k F L M,k G F K,k G S D,k J S E,k D M R,k L L O,k E Q S,k G O E,k J M A,k D D L,k D D T,k G S A,k E F B,k J D O,k K G S,k E R G]), ([P J M O,N A D F,P G J K,N B E J,N E G J,N F I O,N G I L],[k A A B,k A A I,k A A O,k J S G,k A S R,k D O A,k E A R,k A S Q,k F Q O,k D D T,k G J F]),
  ([P D F Q,N E G J,N K L Q,P E G I,P R S T,N I L M],[k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k A R O,k L E E,k L I M,k L J J,k L L G,k L L J,k F T E,k D J G,k B K M,k B M B,k D J D,k B D E,k D J L,k F M O,k L L K,k F M L,k F M S,k F L M,k A L Q,k D Q R,k E K J,k J S E,k D K J,k E L A,k D M R,k A O R,k E Q T,k A L L,k F D F,k F R L,k A L K,k K I S,k K K D,k L I B,k E T Q,k E I B,k E K F,k L L L,k A G B,k L L Q,k D L E,k I R K,k I S A,k I S B,k I S E,k A K D,k A R E,k E B E,k I R Q,k I T B,k G R J,k L L R,k E R G,k K B K,k D Q B,k E B R,k E F B,k I S I,k G R I,k G K T,k D D L]), ([P G K M,N G I L,P D G I,P G J K,P R S T,N I L M,P A B D,N D F Q,N G I Q],[k A A G,k A A I,k A A K,k A A M,k A A Q,k E K I,k J S A,k J S E,k B D E,k G J D,k E Q S,k G F Q,k E Q L,k J T Q,k J T R,k I L G,k L I B,k D L F,k F G B,k G J S]),
  ([N E G J,N I L M,P R S T,N K L Q,P E G I],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k A R O,k L J J,k L L G,k L L J,k L L S,k D J G,k G I T,k B D E,k D J L,k F M O,k I K F,k E M L,k B D D,k G F Q,k A J R,k J S E,k A M G,k L L T,k E Q S,k I D M,k I D S,k J T R,k E F B,k K G S,k E R G,k J D O,k J S G,k D J Q,k D L B,k I D Q,k G J S,k E I B,k F G B,k K I S]), ([N I L M,P E G I,P R S T,N K L Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E G,k L I M,k L J J,k L L G,k L M A,k B J J,k B L O,k B L R,k B M D,k G I T,k D J D,k B D E,k F F A,k J A O,k B J I,k G J A,k F L M,k B D D,k F L S,k F M B,k K O M,k A R D,k D G E,k D M R,k E B B,k E B D,k J A J,k F B T,k F M E,k E S R,k A Q T,k A R B,k G M S,k G O J,k F A O,k A D D,k K I S,k D K J,k J I J,k J J D,k F B S,k F E J,k D D R,k A L I,k E Q L,k E Q S,k E Q T,k I S A,k I S J,k E G A,k K D E,k K D F,k G S B,k E M I,k F A F,k J D D,k F E K,k I B Q,k J I M,k J O E,k B R K,k K G S,k D F Q,k K I O,k E R G,k E M F,k I J K]),
  ([P D F Q,P E G I,P R S T,N K L Q],[k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k L I M,k L J J,k L L G,k L M B,k F T E,k G I T,k B D E,k B D B,k K R F,k L D G,k L K K,k J M L,k E M L,k B D D,k B D A,k D K J,k D T F,k J S E,k E R T,k E S Q,k E T G,k G Q L,k G J S,k E Q S,k G F O,k K O M,k J Q S,k J R Q,k F G R,k J A O,k K I K,k E R R,k D J G,k B E A,k B L Q,k I D M,k E S T,k F M Q,k E F I,k J T K,k I O A,k D L F]), ([P G K R,P I L M,P R S T,N D F Q,P G K Q,P D G K,P A B D,P B D F],[k A A E,k A A G,k A A I,k A A M,k A A Q,k I O I,k B D E,k F G K,k J Q L,k G F Q,k E T B,k I Q G,k I J R,k G Q A,k G G G,k D L T,k E R R,k I L K]),
  ([P E G I,N K L Q,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E G,k L I M,k L J J,k L L G,k L M B,k L M D,k K A M,k B K M,k G I T,k D J D,k B D E,k D B B,k B G L,k B L M,k K R F,k L D G,k L K K,k G I Q,k E M L,k B D D,k G F Q,k B Q M,k D K J,k D T F,k J S E,k J S F,k A M G,k I K E,k G J S,k E Q S,k I D S,k J A O,k D L D,k D J G,k I D M,k I K F,k E F B,k E F F,k J T O,k J T R,k B Q L,k D L F,k B Q F,k I L G,k L M E,k E F I,k K I K,k K J E,k B Q E,k J Q I,k G F F,k E T B,k E R B,k I J R,k G G G]), ([N A F Q,N K M O,P A B D,P D K L,N E G I,N J M O,P R S T,N D F Q,P D E I],[k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k E D R,k D A T,k I K I,k E A O,k I K T,k E R F,k G B E,k J J M,k J J O,k D K T,k L G M,k G D M,k A E O,k G O T,k G L S,k I O R,k D M O]),
  ([P K M R,N K M O,P A B D,N A F G,P G K M,N F Q R,N D F Q],[k J L T,k I O L,k G L B,k D M O]), ([N K M O,P G K M,N D F Q,P A B D,P R S T,P D K L,N E G I,P D E I,N E G J,P I J M],[k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k E D R,k E S I,k I K I,k E A O,k B D E,k I K T,k L D G,k F F G,k G B E,k J J O,k G F Q,k A M S,k E G B,k E G E,k A M G,k K D A,k K K D,k D T L,k L M G,k F G K,k J O A,k L M I,k E Q M,k K S G,k E I L,k I O K,k J L R,k D M K,k G K J])
]
private def rs18 : List (List Lit × List Cid) := [
  ([N F Q R,N J K M,P A B D,N A F G,N D F Q,P J K R,P G J M,P J M R],[k I O J,k J L R,k D M D,k G K J]), ([P G K M,N D F Q,P A B D,P R S T,N K L Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L I M,k L M F,k B I T,k G I T,k E A O,k B D E,k I K S,k A Q R,k A R S,k D J F,k E D F,k E D R,k E A J,k B B F,k B D D,k G F Q,k A L F,k D G E,k A R R,k F F G,k G B E,k L D G,k G D M,k A M G,k A L E,k D J L,k K I S,k I D M,k I K I,k L M J,k E F I,k E G E,k K A F,k K A O,k K K D,k E R G,k B G O,k J E F,k D J Q,k E I L,k I D Q,k E I B,k L M K,k F E M,k F G K,k A E L,k L G J]),
  ([P F Q R,N D F Q,N J K M,P K M O,N D I J,P A B D,N E G K,P G K R,P J K R,P D E G,P D E I,P R S T],[k A A D,k A A G,k A A M,k A A O,k A A Q,k F G K,k G A B,k E A O,k B D E,k G Q G,k B B F,k G F Q,k G D M,k L G J]), ([N D F Q,P A B D,P R S T,N K L Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L I M,k L M F,k L M L,k G I T,k E A O,k B D E,k I K S,k A R S,k D J F,k E D R,k E M L,k B D D,k A L F,k A R R,k F F G,k G B D,k G B E,k I K T,k A M G,k A L E,k D J L,k K I S,k A M S,k I D M,k I K I,k E F B,k E F D,k E F I,k K A O,k K G S,k K I B,k D T J,k E R G,k J E F,k D J Q,k E I L,k I D Q,k E I B,k L M M,k J L Q,k L M K,k D I A]),
  ([N G J M,P K M O,P A B D,N F I J,N E G I,N F Q R,N K R S],[k A A A,k A A B,k A A D,k A A I,k A A J,k A A M,k A A O,k A A Q,k A R S,k D M S,k E D F,k E D R,k K A O,k B M D,k E A O,k E A R,k A S R,k E E M,k E E D,k F Q L,k G B D,k A S Q,k K D E,k G B O,k J L Q,k D J Q,k J L K,k L I A,k E I B,k E D K,k I E A,k J M J,k E T Q,k I D E,k F D F,k G J F,k D D T,k G R J,k G S D,k I J L,k F A F]), ([N E J M,P E J K,P A B D,N F Q R,P G J M,N D F G,N M R S],[k A A B,k A A J,k A A M,k A A Q,k E I L,k D J Q,k B D E,k J L R,k I D Q,k B D D,k D K F,k E S R]),
  ([N J K R,P G J M,P J M O,P A B D,N K R S,P R S T,N E G I,P D E I,P K M S,N F Q R,N M R S],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k E I B,k B J J,k F O J,k D G F,k D M S,k E D R,k E Q D,k E A O,k J A K,k B J I,k B G I,k F Q L,k J J O,k J M D,k B G G,k L M R,k J D K,k J D R,k J L O,k F A Q,k G O A,k K S A,k D D R,k F B S,k E G A,k G S L,k I D O,k I B T,k E S R,k J J E,k D K F]), ([P K M O,P A B D,P R S T,N K L Q],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E G,k L I M,k L M F,k L M O,k K A O,k G I T,k E A O,k B D E,k D B B,k A R S,k E D I,k E D R,k F T E,k K G S,k B D D,k A R R,k E E D,k F F G,k F Q L,k G B E,k J L L,k D A J,k E R G,k K K G,k D J L,k K I S,k D A M,k L M Q,k E Q O,k L M S,k B J T,k J L Q,k J L K,k D K F,k G K J,k E D K,k E S R,k E T G,k D M D,k K D L,k I M O,k J R M]),
  ([N E J M,N M R S,P I J O,N F Q T,P R S T,P D J M,N D F L,N J M O,N I L R],[k E I L,k L E G,k B A M,k I M Q,k E I Q,k J R M,k K D K]), ([N L R S,P E J M,N F Q R,N O S T,N D F L,P G J K,N E G I,N K M O,N M R S,P I K R],[k A A D,k A A E,k A A I,k A A K,k A A O,k A A Q,k E R T,k E D R,k E S I,k E A O,k B B B,k J L K,k J L L,k J M B,k E D L,k K T L,k K D M,k K S G,k E Q T,k J O A,k J S J]),
  ([N M R S,P G J K,P A B D,N D F L,N F Q R,P G K M,N F Q T,P R S T,N K M O,N E G I,P I K R,P I J O,P D J M,N J M O,N D F M],[k A A D,k A A I,k A A M,k A A O,k L B D,k D S R,k E D R,k E A O,k F F G,k J L L,k L O A,k L O B,k J R M,k B E B,k K S G,k E Q M,k I M R,k J L D,k D M O,k G L B]), ([N L M R,P I K O,N I L M],[k A A A,k A A I,k A A K,k K B D,k E Q D,k E Q S,k B S Q,k K A L]),
  ([N J K M,N D F L,P A B D,N J M O,N F Q R,P G K M,N F Q T,P R S T,N K M O,N E G I,P I K R,P I J O,N D F M,N E G J],[k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A Q,k B O D,k E A E,k E L E,k E D R,k E A O,k J Q T,k E Q S,k F A A,k L D G,k J L K,k D M K,k E D L,k L O D,k K B D,k K K D]), ([N D J M,N M R S,N A F G,N F Q R,P G J M,N J M O,P A B D],[k E A I,k D M K,k J L R,k G K J]),
  ([N D F L,P A B D,P R S T,N K M O,N E G I,P D F Q,N K R S,N F I J,P G K L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O M,k B J J,k A R S,k D R Q,k E D F,k E D G,k F T E,k E D R,k E S I,k E A O,k A L L,k J A Q,k B J I,k I D M,k L D G,k F F G,k G B E,k J J Q,k J L L,k D K J,k D J L,k E F B,k B K D,k K B J,k E S T,k E T G,k I D O,k E E L,k E G A,k J L K,k L O F,k E D L,k L O E,k K K D,k L O G,k L O A,k L O D,k K S G,k K O J,k J O A]), ([P F L M,P L M R,P R S T,N I L M,P D F L,P B E I,P M O R,N F Q R],[k A A G,k A A M,k I S K,k F S M,k F J R,k E G B,k I A D])
]
private def rs19 : List (List Lit × List Cid) := [
  ([N G J K,P E J M,N F I J,P R S T,P M O R,N B D I,P D F I,N F L M,N A B E,N M R S,N E G J],[k A A A,k A S O,k E E I,k A S M,k K D R,k D D S,k L K Q]), ([P K M R,N K M O,P I J O,N K R S,P R S T,N F Q R,P G K L,N B D F,N E G I],[k A A D,k A A I,k A A M,k A A O,k A R S,k D M S,k E D R,k E A O,k F Q L,k D K F,k D K G,k J L T,k D R E,k E F B,k A I T,k A S B,k G R E,k J L K,k L F G,k K D F,k I S I,k E E Q,k J I M]),
  ([N M R S,N F L M,P F G J,N F I J,P R S T,P M O R,N B D I,P D F I,N A B E,N E G J,N K M R,N J M R],[k E Q M,k E I L,k J I J,k L O K]), ([N F L M,P F G J,N I L M,N L Q T,P R S T,N F I J,P M O R,N B D I,P D F I,N A B E,N E G J,N K M R,N J M R],[k A A I,k A A K,k A A M,k A A O,k A A Q,k L O M,k E Q D,k D D K,k K K D,k F J S,k B S Q,k E B D,k J I R,k K B B,k E E O]),
  ([P A B D,N K L Q,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L I M,k L M F,k L M O,k L M T,k B J J,k G I T,k E A O,k B D E,k A R S,k D M S,k E D F,k E D G,k E D R,k F T E,k E S I,k B J I,k E M L,k B D D,k G F Q,k A R R,k F Q L,k G B E,k L D G,k K D A,k K I S,k B L R,k E E L,k L O I,k A L K,k E S R,k E T Q,k D K F,k D K J,k L O L,k J L R,k F D F,k G J F,k D D R,k L O O,k A M D,k L O J,k A M A,k E Q B,k L O E,k F A E,k F T D,k E D L,k G S B,k J L I,k E G A]), ([P M O R,P F G J,P F L M,P R S T,N K L Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A M,k A A Q,k L M F,k L O Q,k B A S,k G I T,k B D E,k D J F,k E D F,k E D R,k D B L,k D B M,k K G S,k G F Q,k F Q L,k G B E,k L D G,k D B S,k K I S,k B K D,k B L R,k F I E,k I D Q,k I D T,k E G M,k E I B,k D D F,k K B Q,k K B A,k G G F,k E J F,k I F I,k I A O,k F L I,k J L Q,k J O A,k K O J]),
  ([P F G J,P F L M,P R S T,N K L Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k L I M,k L M F,k L O Q,k L O R,k B A S,k B B T,k A R S,k E D R,k D B L,k D B Q,k E J M,k E R G,k E R M,k E S I,k B B M,k F Q L,k G B E,k I I R,k K A O,k D B S,k K I S,k E E D,k F I B,k F I D,k A L E,k I D Q,k D D F,k E I B,k I A O,k J L Q,k F L I]), ([N M O R,P I K R,N E G I,P D E I,P R S T,N E J K,P B D I,N A B D,N D G J],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k E D R,k D B Q,k E J M,k E S I,k E A O,k I I R,k K S R,k K A O,k I A O,k E G O,k F L I,k K S A,k J L O]),
  ([P F L M,N K L Q,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k L E G,k L I M,k L M F,k L O Q,k L O S,k B J J,k G I T,k E A O,k B D E,k A R S,k E D G,k E D R,k A A R,k D B K,k D B L,k D B M,k E A Q,k B J I,k B B F,k A R R,k F K Q,k F Q L,k G B E,k L D G,k G D M,k D D R,k D E E,k A K T,k D F G,k K I S,k B L R,k A K S,k A L E,k F B D,k F D I,k D D E,k D D F,k G S L,k I D Q,k F J A,k E G A,k E I B,k L O T,k K B A,k K G S,k G G F,k E G M,k K A B,k E J F,k I F A,k I F I,k A G Q,k I A O,k A B R,k F B L,k F B S,k J L M,k J O A,k I B M,k K D S,k I J B,k E I Q]), ([P J K M,P G J K,N A B D,P R S T,N F L M,N F Q R,N D F J,N D G I,N E G I,P I J M],[k A A A,k A A D,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L B D,k B J L,k D R Q,k D T F,k D B L,k D B M,k E A O,k J J L,k D B B,k L D G,k G B E,k J I G,k J L L,k D T D,k I D G,k K B G,k L O E,k K K D,k E J F,k I F A,k I F I,k J L M,k K S K,k K D R,k B S K,k E I D,k B S L]),
  ([N F G J,N F Q R,N F L M,N E G I,N K M O,P B D I,N K R S,P I J O,P R S T,P A D F,N A B D,N D F J,P I J M],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E G,k A K S,k E D R,k D B L,k E S I,k E A O,k E A Q,k J J L,k D D E,k F D D,k G B E,k J J O,k J L L,k G J D,k F J A,k K B J,k D F L,k L Q B,k B O D,k E G M,k E Q L,k E Q S,k I D D,k I D G,k I D Q,k J M A,k G A T,k J L K,k G M R,k D R G,k B L J,k K D F,k F B S,k A G K,k B L I,k E I Q,k D T I,k I I D,k I J A,k J K G,k F D S,k I B K,k K K D,k E M T]), ([N J K M,P F G J,N K M O,P B D I,P R S T,N K R S,P I J O,N F L M,P D E J,N F Q R,N E G J,N E G I,P A D F,N D F I,N J M R],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k B O G,k E G M,k L E G,k B O J,k B A S,k E D R,k J J L,k E Q S,k I D E,k I D Q,k B Q B,k G B E,k J J O,k G J D,k J M K,k B Q A,k G M R,k E Q L,k E D L,k E E S,k F B S,k G A T,k J L K,k J K I,k D R G,k K D F,k K K D,k A G K,k E I Q,k E O S,k I J A,k I B K]),
  ([N F Q R,P M O R,P R S T,N K L Q],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L I M,k L M F,k L O Q,k L Q A,k G I T,k E A O,k B D E,k A R S,k E D F,k E D G,k E D R,k D B L,k D B M,k K G S,k G F Q,k F Q L,k G B E,k J I I,k J L L,k K D A,k D B S,k K I S,k E E L,k F G T,k A L F,k D F I,k A L E,k D D F,k L Q D,k J L R,k L Q E,k J I J,k E E E,k E E G,k E E I,k K B I,k K B A,k E J K,k K K D,k B A Q,k K D R,k I E G,k J L M,k J M M,k E D S]), ([P M O R,N K L Q,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k L M F,k L O Q,k L Q A,k L Q F,k G I T,k E A O,k B D E,k E D R,k D B L,k D B M,k F T E,k B E L,k K G S,k B D D,k G F Q,k G B E,k B E D,k A M G,k K K D,k I D Q,k I E O,k E G M,k E J F,k K B Q]),
  ([N E J K,N E G I,P D E I,P R S T,N M O R,P B D I,N A B D,P G J K,N K R S],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A M,k E I B,k A T F,k D B Q,k E J M,k E G A,k I I R,k L O T,k G T S,k I S S,k F J R]), ([N K L Q,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E G,k L I M,k L M F,k L O Q,k L Q G,k E Q D,k E A O,k B D E,k D B B,k A Q R,k A R S,k E D F,k E D R,k D B K,k D B L,k D B Q,k E J M,k E R G,k E S I,k B D D,k D A J,k A R D,k F Q L,k G B D,k G B E,k I I R,k K A O,k D A M,k D B S,k L I A,k K I S,k E B M,k E E D,k F G T,k F I A,k D F I,k A L E,k D D F,k A G Q,k I A O,k L Q I,k F L I,k I D E,k I D Q,k J M J,k G M R,k E D K,k F B S,k J L K,k I B O,k K D E,k I J I,k E I M])
]
private def rs20 : List (List Lit × List Cid) := [
  ([N E G I,N D F L,P A B D,P R S T,P D F Q,N I Q T,P M O R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A O,k L O Q,k B J J,k F T E,k E D R,k E A O,k G D O,k B J I,k J L L,k B F Q,k G A S,k E D K,k E D M,k K B K,k K F Q,k L O I]), ([P K M R,N G I R,P K O S,N F Q T,P R S T,P G K M,N F Q R,N D F I,P D K M],[k A A O,k J L T,k I M I,k E B A,k J R E,k K A G]),
  ([N J K M,N K R S,P K O R,N I Q T,P R S T,P K O S,N F Q T,N F Q R,N D F I,P D K M,N D I M,N K M O,N D Q R,P E G I,P A B D],[k A A A,k A A B,k A A J,k L Q J,k A L M,k E L E,k G A L,k K A R,k B G L,k G A G,k J S Q,k D J L,k B G K,k D J G,k A J R,k F M Q,k F O G,k I R E,k E T M,k E F B,k E F I,k L Q L,k E Q M,k J R Q,k K F R,k I O A,k J T K,k D L F]), ([N K R S,N K M O,N D I M,P R S T,N I Q T,N F Q R,N D I L,P E J K,N D Q R],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A O,k A A Q,k L E G,k L Q J,k B J J,k I E A,k K F S,k D L T,k E A A,k E S I,k D J D,k J A K,k A L K,k B Q R,k J F E,k A F G,k D B L,k A F E,k K B T,k A L A,k A L L,k A J O,k I I M,k D M J,k A F O,k A L M,k A J M,k A T O,k A Q D,k E T G,k L Q K,k D K B,k F A D,k A J R,k A K J,k D M O,k J E E,k D M E,k E Q S,k E Q T,k L Q M,k I E E,k I E I,k I E S,k I F K,k J M E,k J O A,k F F Q,k J M L,k E M K,k G J S,k E R T,k D L J,k G F O,k J R Q,k A O B,k I Q E,k J T K,k E L Q,k D L F,k G A G,k I O A,k D J G,k E F I,k F O G]),
  ([N K M O,N D I L,P R S T,N I Q T,N D I M,N F Q R,P E J K,N D Q R],[k A A A,k A A B,k A A E,k A A I,k A A J,k A A O,k A A Q,k L Q J,k L Q O,k B J J,k I E A,k D L T,k D J D,k A L K,k G A Q,k J F E,k K F Q,k K I K,k B J I,k D B L,k A L L,k A J O,k A O M,k A F O,k A J M,k D T Q,k E T G,k B K R,k J Q S,k E A B,k D T T,k K K D]), ([P B D I,P E J K,N F Q R,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E G,k L Q J,k A T T,k B J J,k K A M,k A F E,k E Q D,k D J D,k E A O,k J A K,k B D E,k F K O,k F Q B,k G A Q,k J F E,k J F G,k K A R,k A T S,k B B L,k B J I,k J M D,k G F Q,k A F F,k D B L,k D J Q,k A J O,k B D Q,k G A S,k K B O,k A B I,k E T Q,k E T R,k A J M,k A K M,k F L Q,k A B G,k A L K,k I I M,k A G R,k E T T,k A L L,k A L S,k A T O,k F A L,k A D G,k A F O,k D K B,k L Q Q,k A A S,k E T G,k A K J,k B Q M,k F B A,k J E F,k J E G,k B J F,k B S Q,k D M K,k E R G,k E R I,k D J S,k K K D,k J M T,k K D B,k K I D,k F D B,k D Q K,k D T B,k G F L,k J R M,k F F L,k I Q D,k G J S,k E M E,k D L G,k J B D,k A M T,k D E Q,k J T G,k I E J,k D L J,k E F O,k I M L]),
  ([P K R S,N I Q T,P R S T,P K M O,N F Q R,P A B D,P D F Q,P E J M,N B D G],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k K F Q,k L Q J,k B J J,k D K T,k K I K,k K A M,k K A O,k B S G,k E Q D,k D J D,k G A L,k G D O,k G G O,k B B L,k B J I,k K F L,k B Q M,k B A F,k B S I,k F L M,k D J L,k B D Q,k F T F,k B A J,k B S Q,k L Q R,k B L B,k E B G,k F O K,k D I M,k A T S,k K K D,k D L Q,k B K Q,k F R D,k J D T,k J G G,k A K G,k F D T,k D F I,k D K J,k E R G,k E M E,k F D B,k A D M,k F D G,k E T G,k J M T,k J S T,k J B K,k J R I,k D F S,k D E Q,k I M J,k I E J,k E F O]), ([P M O R,P I K R,P R S T,P A B D,P D F Q,P K M O,N B D I],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k L E G,k L Q G,k B J J,k D J D,k B D E,k F T M,k G D O,k B J I,k F L M,k B D D,k G F Q,k D L K,k K B O,k K D B,k K D A,k D L M,k E B E,k E R I,k F R D,k K I D,k D K J,k E S R,k E T G,k I M M,k J R M]),
  ([N I K M,N M S T,P E G I,P R S T,P I K R,P E I L,P A B D,P D F Q,N B D I],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k L M F,k D L M,k B J J,k D J D,k B D E,k F T M,k G A L,k G D O,k B J I,k F L M,k B D D,k D L K,k D J L,k E B E,k F O K,k F R D,k D G O,k D O K,k D K J,k G O B,k F A S,k E S R,k E T G,k F B S,k I M M,k I B S,k J R M,k E K O,k K D J,k F K F,k E M F,k D D L,k J B K]), ([P B D F,N F Q T,P R S T,P K M S,P I K M,P E J M,P J M O,P A B D,P D F Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E G,k L Q J,k A G A,k E T E,k J E F,k A E S,k K E D,k E A O,k B D E,k G A L,k F A L,k F J S,k J L O,k B D D,k D J L,k J D B,k E L B,k E S R,k I R L,k J O J,k K O M,k K D L,k J D I,k J R M,k B E G]),
  ([P D Q R,N K R S,P E I L,N F Q R,N J K M,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k L Q J,k F E J,k F J R,k D J D,k G A L,k G D O,k G O R,k F L M,k D J B,k D M R,k L K E]), ([N K R S,P K M O,P E J M,P A B D,P D F Q,N F Q R,P E G I,N B D I,P R S T],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E E,k L M D,k B J J,k K A O,k D J D,k D B B,k G D O,k B J I,k F L M,k G A D,k E K F,k L Q T,k D A J,k E R G,k D A M,k J D B,k J E F,k E Q O,k L R A,k L R D,k K E D,k I S E,k D K J,k E T G,k L R B]),
  ([P K M O,P E G I,P R S T,N B E J,P E F Q,P A B D,N F Q R,P E J M,N B D I],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L M F,k B J J,k K A M,k K A O,k A F F,k E Q D,k D J D,k B D E,k G A L,k G D O,k G G O,k B J I,k B Q M,k D M D,k F L M,k D J L,k B S Q,k I L M,k A J R,k K K D,k L R E,k A G E,k L Q S,k B D O,k B D M,k E T G,k D K J,k F D F,k F R D,k K R L,k E B I,k B G R,k B L G,k E M E,k F S G,k J F L]), ([N G J K,P D F I,N D Q R,P E J K,P R S T,N K M O],[k A A A,k A A E,k A A J,k A A M,k A A O,k A A Q,k A S M,k K R F,k L Q J,k E L E,k D J D,k F R L,k K A K,k F L M,k F R D,k J B B,k E B F,k E B G,k L O E,k L J Q,k K K D]),
  ([N B D F,N D Q R,P R S T,P E J K,N K M O],[k A A A,k A A B,k A A D,k A A E,k A A J,k A A M,k A A O,k A A Q,k L Q J,k D J D,k E A O,k B Q R,k G A Q,k G D O,k F L M,k D K J,k D G E,k F D F,k F R F,k I S B,k L R G,k A B T,k B G L,k G A G,k G B O,k B G K,k D E Q,k D F G,k F O G,k F Q L,k E F B,k L I B,k J T E]), ([P G J K,N D F M,N B D G,N F Q T,P R S T,P D I L,N F Q R,N D F I,P D K M,N K M O,N D Q R,P E G I],[k A A A,k A A B,k A A E,k A A I,k A A J,k A A K,k A A M,k A A Q,k L B D,k L Q J,k B G L,k J Q T,k B Q R,k G A G,k K A R,k B G K,k D J G,k F M O,k F M Q,k F O G,k I R E,k D I O,k J S E,k E F B,k E Q S,k E Q T,k L Q L,k L I B,k A O O,k F E B,k I T E,k J Q S,k A D M,k E R T,k K I K,k F T Q,k J R Q,k E F I,k J T K,k I O A,k D F R])
]
private def rs21 : List (List Lit × List Cid) := [
  ([N D Q R,P E G I,N F Q R,P R S T,P E J K],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L M F,k L Q R,k B J J,k E Q D,k B M B,k D J D,k B D E,k F K O,k F Q B,k G A L,k G A Q,k G D O,k J F E,k K A R,k D L T,k B B L,k B J I,k B D D,k B D K,k D B L,k D J Q,k D J R,k D J L,k A J O,k B D J,k B D Q,k A O L,k L R F,k A J R,k A K I,k A J M,k F L Q,k F A D,k L R I,k A G E,k I R T,k D M O,k A F M,k E S R,k E S T,k E T D,k E T G,k A J G,k D S S,k L R J,k A R L,k A S M,k A R I,k A S O,k B D S,k L K A,k J R F,k E L Q,k B O T,k B S G,k J R I,k B O R,k J F Q,k B I B,k E M G]), ([P E G I,P E J K,P R S T,N F Q R],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A M,k A A O,k A A Q,k L M F,k L Q R,k L R K,k D J D,k B Q R,k F K O,k F Q B,k G A L,k G D O,k J F E,k A M M,k F E J,k F J R,k F L M,k D B L,k D J Q,k A M Q,k G O R,k D M R,k L R F,k A D L,k G O E,k D I T,k D F I,k D D R,k F R F,k I A D,k J B O]),
  ([P E J K,N F Q R,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E G,k L Q J,k L R L,k B J J,k B M B,k D J D,k E A O,k B D E,k D B B,k B O A,k F Q B,k G D O,k J F E,k J F F,k A Q R,k D G F,k E D R,k B J I,k B D D,k B D K,k J E S,k D B L,k D J Q,k A J O,k D M R,k A E F,k F K Q,k F Q L,k B F Q,k G A S,k A J M,k A E D,k F F B,k E D K,k E D M,k A S M,k G B O,k D E E,k D K F,k A B Q,k E S R,k E T D,k E T G,k F B S,k D S S,k J Q M,k J Q O,k I B R,k K F K,k L Q K,k L O I,k D A J,k E R G,k J E M,k D A M,k L R B,k E Q O]), ([N E G I,N F G J,P R S T,N D G J,N F Q R,P K M O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k L Q J,k L R M,k B J J,k E D R,k K A O,k E A O,k B J I,k E G O,k F F G,k F Q L,k J J O,k J L L,k G A S,k D K F,k E D K,k E D M,k K B K,k K D L,k K E D,k E J M,k J L O,k K S R,k E S R,k G K J,k D M D,k I L M,k E T G,k J Q M,k J R M,k K F K,k I M O,k E I B]),
  ([P G J K,P K M O,P R S T,N F Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L Q J,k L R M,k K A M,k K A O,k E Q D,k B D E,k F T K,k G A G,k G B O,k G G K,k B Q M,k B A F,k G F Q,k D J G,k E A R,k L R O,k B S Q,k K B O,k F M O,k K K D,k J S G,k E I L,k E I I,k J T B,k K I D,k G F L]), ([P M O R,P A B D,N E J M,P R S T,P K M O],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A M,k A A O,k A A Q,k L O Q,k G G S,k B J J,k K G R,k D J D,k B D E,k G D O,k G G O,k B J I,k F L M,k B D D,k G F Q,k K K D,k E B B,k E B D,k K B O,k K D B,k K D A,k E B E,k E I I,k F F L,k F R D,k K I D,k G K K,k D K J,k G F L,k D M D,k D M K,k E S R,k I L M,k L O A,k E T G]),
  ([P A B D,P E G J,P R S T,P B E J,N E J M,P K M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E G,k L O Q,k L R R,k K A O,k D J D,k D B B,k F L J,k G A L,k G D O,k E O K,k F L M,k D A J,k A I A,k A R A,k E B B,k D A M,k E B M,k E I M,k F S I,k K E B,k L K B,k E S O,k F D F,k G Q R,k G K E,k D D O,k J D A,k J E D,k I S E,k I A D,k F A L]), ([P K M O,N F Q R,P R S T],[k A A A,k A A B,k A A I,k A A J,k A A M,k A A O,k A A Q,k L Q J,k L R M,k L R Q,k K A O,k D J D,k G A L,k G D O,k B A F,k D O Q,k E E D,k F L M,k L R S,k A R A,k D B J,k E B M,k I D B,k F S I,k F G T,k D D A]),
  ([N G J K,N E J M,N A B D,P R S T,N F Q R,N E G J],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k L Q J,k L R T,k E E D,k E E E,k E E G,k E A Q,k B D E,k F T M,k G G O,k E S I,k B J M,k G F Q,k K B R,k K D A,k E J K,k E E L,k K M M,k J L R,k K B A,k E I L,k K K D]), ([N I L M,N E I M,P D E K,N F Q R,P R S T,P B D G,P J O R,P G J K],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A M,k A A O,k A A Q,k L Q J,k L R M,k L R T,k D J D,k E A O,k B D E,k G D O,k G G K,k E G M,k F L M,k G F Q,k J S A,k E B D,k K B Q,k F J A,k K B B,k K K D,k E G K,k E J F,k J L M,k I F A]),
  ([N E J M,N E G J,N F Q R,N A B D,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L Q J,k L R M,k L R T,k L S A,k A R R,k D B M,k E A O,k B D E,k B Q R,k K A R,k E G M,k E S I,k F T K,k G B O,k A T G,k G F Q,k B J M,k D D E,k E A S,k K D A,k B A M,k E I O,k L S B,k B D B,k G B A,k J M L,k D T F,k E R T,k F J B,k G F O,k J T J]), ([P I L M,P G J O,P F I M,P R S T,P B D G,P B D I,N F Q R],[k A A A,k A A B,k A A E,k A A I,k A A J,k A A K,k A A Q,k L D G,k L Q J,k L Q R,k J M L,k D T F,k B Q R,k K A R,k D J O,k E R T,k F J I,k F J B,k G F O,k I I O,k J T J,k E I O]),
  ([P G J K,N D F J,N F Q R,N A B D,P R S T,P F I M],[k A A A,k A A B,k A A D,k A A J,k A A K,k A A M,k A A O,k L Q J,k L R M,k L R Q,k B J J,k A A R,k E A O,k F T K,k F T M,k G A G,k G B O,k G D O,k E G M,k E S I,k B J I,k D D E,k D D F,k D D L,k E A S,k B B Q,k J M M,k G A S,k L S E,k J S A,k F J A,k F K F,k D T D,k D T G,k L Q B,k L O E,k J L M,k J O A,k G G F,k K A L,k K D T,k E G R]), ([P B D F,N A B D,N F Q R,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k L Q J,k L R T,k D B J,k D B L,k D B M,k B D E,k F G T,k F T M,k G D O,k G G O,k E S I,k B D D,k G F Q,k A L D,k D D F,k D F I,k I D B,k L S D,k I E F,k J M M,k L S F,k E E E,k E E G,k E E I,k K B R,k E J K,k I I T,k K M M,k K A L,k K B A,k J O A,k K K D,k I E M,k K D R,k G M R,k I B J,k F B S]),
  ([N A B D,N F Q R,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L Q J,k L R M,k L R T,k L S G,k D B I,k E A O,k B D E,k B O A,k B Q Q,k B Q R,k G A L,k G D O,k G G O,k E G M,k E S I,k A B D,k D B S,k D B T,k D D A,k F L M,k G F Q,k B O I,k B J M,k D E F,k F Q L,k F R F,k A R A,k K D A,k I A F,k E K J,k J S A,k E B Q,k F J R,k K K D,k E A Q,k I S G,k F Q R,k E M E]), ([N G I L,P J K R,N I L M,N F Q R,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k D T E,k E D Q,k E K G,k E K J,k L Q J,k L R M,k L R T,k L S I,k J M F,k B J J,k B D E,k B O A,k G G O,k D J O,k E G M,k E S I,k K A Q,k G F Q,k B M T,k K K D,k B J M,k J S A,k J O A,k K D A,k E A Q,k L K A,k D M T,k E E J,k E E L,k F Q Q,k J L R,k L K M,k E I L,k D K J,k I F G,k F D F,k E T Q,k G J F,k L O K])
]
private def rs22 : List (List Lit × List Cid) := [
  ([N E G J,P D F I,P R S T,N I L M,N F Q R,N D F G,N G J K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A Q,k L R T,k L S I,k D M T,k D R T,k E E D,k E E E,k E E G,k F R B,k A L L,k B D E,k F D F,k F R L,k E S I,k B J M,k K A L,k K B A,k A L K,k F S E,k G J F,k F S M,k K K D,k E T Q,k K B Q,k K D A,k L O M,k E E L,k J L R]), ([P E G J,N G J K,P J K R,P R S T,N F Q R],[k A A A,k A A B,k A A D,k L Q J,k L R T,k L S I,k J M F,k A R S,k G G O,k L K A]),
  ([N G J K,N K R S,P R S T,P D K L,P G K M,N I L M,N F Q R],[k A A A,k A A B,k A A D,k A A E,k A A J,k A A M,k A A O,k A A Q,k E L Q,k L Q J,k L R M,k L R T,k L S I,k B I T,k E A O,k B D E,k J M F,k L S J,k L S L,k G A L,k E G M,k B D D,k F Q L,k D G G,k D J L,k B J M,k L S K,k F E Q,k D K J,k L M J,k E S R,k L O I]), ([N M R S,N I L M,P R S T,N F Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A M,k A A O,k A A Q,k E Q B,k L Q J,k L R M,k L R T,k L S I,k E A O,k B D E,k G A L,k G D O,k E G M,k B B B,k B D D,k G F Q,k D J L,k B J M,k J M B,k K B Q,k B R T,k E A L,k E M T,k B R S,k A Q G,k B I S,k E I B,k L S M,k L S J,k A S L,k G A G,k G B O,k F Q L,k D J I,k D K F,k F M O,k E S R,k L M J,k L O I]),
  ([N I L M,N F Q R,P R S T],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L Q J,k L R M,k L S O,k E Q D,k D J D,k G D O,k G G O,k F L M,k K K D,k E B D,k B S Q,k K B B,k K A L,k E I O,k B A I]), ([P G J K,N I M R,N E J K,N G I L,P K L Q],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A O,k A S L,k G B O,k K A R,k E D R,k J S E,k D J I,k E A S,k B A I,k F M Q,k E I O,k J T J]),
  ([N F Q R,P R S T],[k A A A,k A A B,k A A E,k A A I,k A A Q,k L Q J,k L R M,k L R T,k L S I,k L S Q,k G D O,k G G O,k B D B,k J M L,k K R F,k L D G,k L K K,k E R T,k D K J,k D T F,k E D R,k G K K,k G F O,k L S R,k L K L,k L K A,k D M F,k E I B,k I L M,k K I K,k E T G,k J Q S]), ([N L M O,N A F I,N J L O,N D F Q,P K L Q,N E J L],[k A A A,k A A B,k A A E,k A A J,k E I E,k G D O,k B Q R,k E I R,k I L R,k I K M,k D M J,k D B M,k G K K]),
  ([P A B D,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L O Q,k L S S,k B J J,k E Q D,k D J D,k B D E,k B O A,k B Q Q,k B Q R,k G A L,k G D O,k G G O,k F G K,k F L I,k F T E,k G A B,k F L M,k G F Q,k B M T,k B O I,k D J L,k A E L,k A I O,k I L M,k J F E,k E B B,k K B T,k I K I,k G K K,k D J O,k D M D,k D M E,k D M J,k I K K,k I K L,k K A O,k K B Q,k K B R,k I L R,k D O T,k B R G,k E S I,k E O D,k E I F,k G K L,k K D A,k J E B,k K K D,k L G M,k D D M,k E I L,k G R B,k I A S,k E E L,k J T M]), ([P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L Q J,k L S S,k L T A,k B J J,k K A M,k E Q D,k E A O,k B D E,k B O A,k B Q Q,k F T M,k G D O,k G G O,k F G K,k F L I,k F T E,k D B J,k D B M,k D B Q,k B J I,k B R A,k G F Q,k B M T,k D D F,k G Q K,k I B B,k A L R,k I K M,k I K O,k G A S,k I K Q,k K B O,k K B T,k I A O,k I D B,k E I S,k E J K,k E J B,k I I R,k E E K,k K K D,k K B R,k G F L,k E J M,k G Q J,k E J F,k D E L,k E E E,k K B G,k A B S,k J S Q,k D I T,k G Q D,k K B K,k D Q O]),
  ([P K M O,N G I Q,N E G J],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k L T B,k K A O,k G F J,k E S M,k E E D,k K G S,k J S Q]), ([N I Q R,P B D J,N F I J,P F L R,P G J K,P J K Q,P I L M,P J K M,P D E O,N G I Q],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A Q,k L T B,k J T L,k K B O,k E J O,k E R K,k E S E,k I Q K,k J T O,k G S I,k G T L,k E A S,k F B G,k J J R,k D E F,k F L G,k F K T,k E R R]),
  ([P I Q R,P Q R T,P A D F,P E G I,P A E G,P G J K,P J K Q,P F I M,P D L M,N A B D,P F Q R,N F I J,P B D I],[k A A E,k A A G,k A A I,k A A J,k A A M,k A A Q,k F D O,k F J M,k A F E,k B M B,k B D E,k I L A,k A J R,k A O T,k F L D,k J O L,k D D E,k A O Q,k D E F,k D D J,k F B L,k I A R,k E R R,k G F M,k J S K,k F E S,k G T J,k K E R,k F B K]), ([P G J K,N G I Q,N F I J,N A B D,P A D F,P E G I,P F Q R,P B D I,N E G J,N D F L],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k L T B,k L T D,k I D S,k J S Q,k D B L,k D B R,k B G I,k G F J,k E J O,k E R K,k I D Q,k J S E,k B E L,k B R E,k E S B,k E G M,k D G S,k B R D,k J S A,k J S R,k A E E,k E G T,k B D B,k B R R,k E S K,k G F G,k I Q M,k L T F,k J T O,k L T E,k A O F,k D D I,k A O E]),
  ([P E G I,N D F Q,N F I J,N A B D],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L T B,k A A R,k D B J,k D B L,k D B M,k D B R,k D A T,k E A O,k B D E,k G F J,k I K S,k E J O,k E S L,k I K F,k D B A,k B D D,k A K R,k A L F,k D F I,k D S F,k I D B,k I O F,k B S B,k A M G,k A L E,k B K E,k L T D,k I K Q,k D D F,k E E K,k D E B,k L T G,k D R T,k E E E,k E E F,k I L Q,k K B R,k K G B,k G I E,k D D G,k F G E,k F L D,k I K K,k D E F,k F B L,k I A Q,k I Q L,k G D B,k E S E,k B Q S,k B R B,k B R R,k L S T,k I A T,k K J T,k E J D]), ([N D F Q,N A B D,N F I J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L T B,k L T I,k D B K,k D B L,k D B R,k D A T,k E A O,k B D E,k G F J,k I K S,k E J O,k E S L,k E S M,k E D R,k I K I,k D B A,k B D D,k A L F,k I O F,k B G I,k F K Q,k I K T,k J J Q,k B T T,k A M G,k A L E,k G B M,k A M S,k I D Q,k D D F,k K B O,k K B R,k E S E,k D T K,k G B F,k I Q B,k A G Q,k I A O,k A G O,k F B L,k D E E,k D E F,k G B O,k A I J,k K G S,k E G M,k J I F,k J I J,k A I M,k F L E,k F L G,k E G B,k E R R,k F J I])
]
private def rs23 : List (List Lit × List Cid) := [
  ([N L M O,N F Q S,N A B D,P G J K,N E G I,P A D F,P I J O,P L M R,N K L Q,N F Q R],[k A A A,k A A D,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L T B,k B L L,k E D R,k D B L,k D B R,k E A O,k F D F,k J M L,k J Q A,k E J O,k E R K,k E D S,k K A L,k J L M,k E Q G,k J Q E,k K I B,k K A T,k J I G,k E D L,k J I T,k I D E,k I D F,k E G S,k D D E,k K F E,k F J A,k J O M,k I O M]), ([N E J K,N F Q S,N E G I,N A B D,N F L M,P G J K,N D L M,N K M O],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k L T B,k E G M,k A T F,k B F F,k E D R,k D B R,k E A O,k E J O,k E S L,k I G J,k E F S,k J L L,k D D E,k J I G,k K B I,k F J A,k E D L,k E G S,k I O M,k K F E,k J O M]),
  ([N K L Q,N K M O,N E G I,P I J O,N A B D,P G J K,P A D F,P B D I,P D F Q],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L T B,k F D M,k E D R,k D B L,k D B R,k D A T,k E S I,k E A O,k F D F,k E J O,k E R K,k E S L,k E S G,k G B D,k J J Q,k J L L,k E S D,k E Q E,k I Q B,k F D Q,k A G Q,k J Q F,k E R R,k F J I,k K B B,k L T K,k F J O,k J O A,k L T L,k I D E,k I D Q,k I G D,k J M K,k F D L,k E Q L,k B K O,k E D L,k E D S,k G A T,k J K R,k K A T,k E Q G,k K I B]), ([N K M O,P A D F,P D F Q,P F J K,P I J O,N A B D,N E G I,P B D I,P G J K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k L T B,k G M M,k L T M,k B J J,k F D M,k E D R,k D B L,k D B M,k D B R,k E A O,k E J O,k E R K,k E S L,k A F T,k B Q R,k F T K,k G B O,k G F R,k B J I,k F Q B,k F K Q,k J M R,k G B A,k D D E,k G A S,k E G M,k D E E,k E G S,k K B B,k F J A,k E D L,k J M Q,k I O M,k K F E,k E S K,k J O M,k F B M,k K J S,k E J G,k K E O,k I F A,k G B J]),
  ([N E G I,P G J K,N A B D,N F I J],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L T B,k L T J,k B J J,k A R S,k E D G,k E D R,k E A O,k G F J,k E S L,k E S M,k B J I,k A Q S,k B G I,k F Q L,k G B M,k D B S,k K B R,k F G T,k F I R,k E B O,k A L F,k D F I,k J L L,k A L E,k D D F,k L T O,k K B K,k K G S,k E D K,k G A S]), ([P K M O,N G I L,P D F Q,P I J M,P G J K,P D E J,N E G J,P D E K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L T B,k A K B,k L T D,k B G L,k D I O,k E D R,k J S I,k G F J,k E R K,k E S M,k B G K,k F G Q,k F O A,k E A T,k F Q E,k K G S,k K B O,k K D A,k K E F,k F F J,k F K R,k F O G,k F Q B,k G B O,k E S E,k B R F,k D O D,k B A A,k D E E,k D I B,k I A S,k E I J,k J T D,k K J J,k J Q B,k F B M]),
  ([P K L Q,P G J K,N F I J,N A B D],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L T B,k L T J,k L T Q,k F T M,k G A G,k G B O,k J S Q,k K A R,k D B I,k D B J,k D B L,k D B M,k E R K,k D D F,k E A S,k G A F,k F L M,k F M O,k F M Q,k F O A,k F Q B,k K B O,k E B B,k J T D,k J T J,k E S E,k L T R,k F L B,k J Q B,k E G M,k A F K,k J S A,k F I R,k F I S,k J M L,k K F D,k E S A]), ([P L Q S,N I Q S],[k A A M,k B M G,k B M I]),
  ([N E J K,P D I L,P B D I,N F Q S,P G J K,N G I L,P F G J,N K M O,N K Q R],[k A A E,k A A G,k E G M,k E G T,k J S A,k J J R,k F J I,k J Q F,k E R R]), ([P G I Q,P B D I,P G J K,P D E O,P D E J,N D F I,N K M O,P D F Q,P B D F,N K L Q,P E G I,P D E G,P B E G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A Q,k L T B,k F M T,k F O A,k I M B,k F K K,k B K M,k F K F,k E A O,k E J O,k E R K,k K B O,k L T T,k F K E,k K E I,k A K R,k E S E,k E S D,k E K D,k F I S,k J Q B,k I Q B,k J T A,k J T D,k E R A,k D G J,k D S B,k G J O,k M A A,k I D E,k I D Q,k J O T,k I Q A,k F J G,k G T D,k F J Q,k E Q L,k E R R,k J I J,k F D I]),
  ([P J K M,P B M Q,P A D F,P D F L,P D I L,P B D I,P G J K,P F G J,N G I L],[k A A E,k A A G,k J I J,k F D I,k G M E,k E R R,k F B R]), ([P E J K,P A D F,P B D I,P G J K,P F G J,N G I L,P I K M,P D E O,P K R S,P D F Q,P B D F,N K L Q,P D E J],[k A A B,k A A G,k A A K,k A A M,k A A Q,k L T B,k I D Q,k I E A,k B D E,k F D F,k E J O,k F J J,k I B E,k B D D,k I D E,k E S D,k M A D,k F D Q,k J O T,k I Q A,k F J G,k G T K,k E Q L,k F B R,k F L G,k G M E,k B D T]),
  ([P M Q R,P A M Q,P F M Q,N F Q R],[k B F D,k B F B]), ([P A D F,P G J K,N A B D,N F I J],[k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L T B,k L T J,k L T Q,k L T S,k A A R,k D B J,k D B L,k D B R,k E A O,k F D F,k G F J,k E J O,k E R K,k E S M,k A D L,k F D M,k G M M,k B K M,k F M O,k F O D,k A K R,k A L F,k D B T,k B R E,k I M G,k K G S,k A D K,k A F T,k F M L,k D D L,k A L E,k B R D,k E S E,k B D L,k E K D,k D D F,k M A B,k J T L,k J T O,k E R A,k D S B,k M A E,k E G M,k E G T,k G B Q,k J S A,k J J R,k A E Q,k M A F,k E R R,k F J I,k F K T,k G F E,k I Q B,k D E F,k E S J,k J Q B,k F B M]),
  ([P G J K,N A B D,N F I J],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L T B,k L T Q,k L T S,k M A G,k D B J,k G F J,k E R K,k A A T,k D F I,k F M O,k B R E,k D E F,k F G T,k E S E,k D B S,k F L B,k F Q O,k J T D,k E A S]), ([P D F I,N M Q R,P A E F,N A B D,N G J K,N E F J,N G I L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L T B,k F R B,k E R R,k E D R,k E A Q,k A L L,k B D E,k F D F,k F G T,k F R J,k E R K,k E S L,k E S M,k F R F,k F S E,k A A T,k D B S,k D D A,k B T S,k E K G,k K B R,k D E F,k F Q S,k F S L,k E B O,k A I L,k B I A,k F S I,k A I K,k K G S,k E L E,k F S J,k I G G,k E M S,k F J O,k A G M,k G L F,k G J G,k J B F,k D G L])
]
private def rs24 : List (List Lit × List Cid) := [
  ([N D F I,N G J K,P D F Q,N F I J,P D E G,P D E O],[k A A A,k A A G,k A A K,k L T B,k D F I,k I D B,k E J O,k E S L,k F D M,k E E E,k I M G,k K B R,k B D L]), ([N A B D,N F I J],[k A A D,k A A G,k A A J,k A A M,k A A O,k A A Q,k L T J,k M A I,k D B I,k D B J,k D B R,k E A O,k G F J,k F L M,k M A K,k A R D,k D G E,k F D F,k F G T,k I M F,k A A T,k D B S,k D E F,k F Q L,k M A J,k B S T,k F J Q,k E K J,k G T I]),
  ([P B E J,N B E G,N I L R,P I L M,N B D M,N F I J,N A F I],[k A A K,k A A Q,k L T B,k G K L,k G T I,k E O M,k D D Q,k A I I,k J G I,k A I G,k G T F,k A I A]), ([P M Q R,N G I L,P J K Q,N J K O,N F I J,P E G J,P D F L,N I L R,P D M Q],[k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L T B,k M A L,k A Q O,k F E I,k F J Q,k B M F,k D J D,k E O M,k A Q M,k B S T,k F L M,k F A L,k E K J,k I Q Q,k A R D,k D M R,k I A F,k G M I,k A L T,k A R B,k G R B,k F T B,k M A M,k D O R,k J E R,k G M G,k D D Q,k D D R,k J G I,k G T F]),
  ([P E J K,P D E J,P B E F,P L M O,N F L M,P A B D,N G J K],[k A A B,k A A G,k A A K,k A A M,k A A Q,k L T B,k F Q B,k B D E,k G F J,k E S M,k B D D,k K G S,k E L E,k I G D,k J B G,k I T J,k G T T,k F A L]), ([P D L M,P J K M,P B E J,N B E G,N M Q R,N I L R,N F L M,P E G K,P B E I,P B E F,P D I L,P A B D,P L M O],[k A A A,k A A G,k A A K,k A A M,k A A Q,k L T B,k A M B,k F K L,k B D E,k F J S,k E O M,k E S L,k E S M,k A M E,k B D D,k A R A,k K B I,k F E G,k I T J,k E B O,k A D I,k F A L,k G T T,k I A D,k J B F,k J G I,k E M S,k D D Q,k F S J,k G K E]),
  ([N K L Q,P D E G,P F J K,N B E G,N M Q R,P B E I,P B E F,P A B D,P L M O,P D F I,N G J K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A Q,k L T B,k D M T,k F R B,k A L L,k B D E,k F D F,k F J S,k F R J,k F R K,k E O M,k E R K,k E S L,k E S M,k A K A,k A L K,k F S E,k E B B,k B R E,k E S D,k F O F,k F S M,k K G S,k K B R,k K D A,k E S E,k F S F,k M A Q,k E L E,k B I A,k B I L,k F R M,k D O R,k K B Q,k D O E,k D O G,k E S K,k M A R,k F O I,k I G B,k I G G,k B J D,k G K E,k E O F,k D D Q,k K E G,k J G L]), ([P D E G,N B E G,P A B D,P F J K,N M Q R,P B E F,P L M O,P D F I,N G J K,N E I J],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A Q,k L T B,k D M T,k A L L,k B D E,k F D F,k E O M,k E S L,k E S M,k A K A,k F S E,k F S M,k K B O,k K B R,k M A Q,k E S E,k D O R,k F R M,k A I B,k M A S,k F S I,k G K E,k D D Q,k I R J,k J G I,k F A L,k I A D]),
  ([N E J K,P D Q S,N J M O,P K O T,P L M O,P L M R,P A B D,P D F I,N E I J,P E G O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L T B,k A T E,k E R G,k D J D,k B D E,k F R K,k E O M,k E S L,k F L M,k F S E,k J G F,k K B O,k K B R,k E S E,k D O R,k F R M,k A I B,k J G I,k I A D,k F A L,k F A M,k I S A,k K J R,k E B E,k B R O,k K B K,k B R Q]), ([P K M O,P D F I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L T B,k B J J,k D J D,k B D E,k F R J,k E S M,k B J I,k F L M,k F S E,k K G S,k K D B,k F R D,k E B E]),
  ([P E J K,P L M O,P D F I,P A B D,P B E F,N G J K],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L T B,k M B B,k B F I,k D A T,k D J D,k A L L,k B D E,k F D F,k F J S,k F R K,k E R K,k E S L,k E S M,k E L E,k E K D,k E S G,k B D D,k F S E,k A D B,k F S M,k J B B,k K B R,k J B G,k M A Q,k F R R,k E L K,k G T T,k D F D,k F A L,k J F M,k I T J,k I G F,k E B F,k K E L,k K F E,k K J R,k I T S,k F A M]), ([N D Q R,P L M O,N J M O,P K O T,P D F I,P A B D,N E I J,N E J K,P E G J,P I K M,P F J K,P J K M,P I J O],[k A A A,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L T B,k E Q D,k E R G,k D J D,k E S O,k F D F,k I S B,k E O M,k E S L,k B S Q,k I T J,k F L M,k K B I,k I G F,k I G G,k D O R,k E B F,k G Q R,k G K E,k K F E,k D D Q,k J F K,k M B A,k I T S]),
  ([P L M O,P D F I,N G J K,N F I J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L T B,k M B B,k M A L,k B F I,k B L M,k E Q D,k D J D,k B D E,k F D F,k F R K,k E S L,k E S M,k E L E,k E K D,k B L R,k B S Q,k A J E,k F L M,k F S E,k A D B,k B J M,k K J O,k F O J,k A R D,k D M R,k E B D,k K B R,k K D A,k M B D,k E B O,k E E E,k E L K,k M B E,k A Q Q,k F A L,k M B A,k I A F,k D E S,k G R B,k M A T]), ([N G I L,P D F I,N L M O,P J K Q,N F I J,P E G J],[k A A A,k A A E,k A A G,k A A K,k A A M,k A A Q,k L T B,k E K G,k A L L,k B D E,k I M F,k E S L,k F R F,k F R G,k F S E,k E R R,k B Q T,k K B R,k E S E,k M A O,k F R M]),
  ([P I K O,P B D Q,P A B D,P L M R,P D F I,P F I R,P K O T,N I M R],[k A A M,k A A Q,k L T B,k K E O,k F R K,k K F E,k K J S,k I T S,k F A M]), ([P D F I,N G J K,N F I J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L T B,k M B B,k M A L,k M B F,k B F I,k D J D,k B D E,k F D F,k F R J,k F R K,k E O M,k E R K,k E S L,k E L E,k B L L,k E O O,k E K D,k A J E,k F L M,k F S E,k A D B,k F O J,k E B D,k E B J,k K B O,k K B Q,k K B R,k A L O,k B R D,k E S K,k D I Q,k D R B,k E E E,k E L K,k A J J,k E L L,k F R T,k A E R,k A I R,k A R Q,k M B G,k F M O,k I A I,k J F I,k D E S,k F Q J,k J F K,k E R R,k F G L,k K B B,k M B I,k E B F,k F R D,k I G F,k E S D,k J A E,k F A M])
]
private def rs25 : List (List Lit × List Cid) := [
  ([N D F Q,P L M R,N L M O,N G J K,N F I J],[k A A D,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k L T B,k L T J,k M B J,k B Q O,k D J D,k E A O,k G F J,k D S F,k B Q M,k I D A,k B S S,k B K E,k E L E,k A R B,k D J L,k I K I,k E G B,k F F Q,k G B A,k G F G,k G K K,k D T F,k E S K,k D M J,k G J S,k K G A,k I L R,k D L A,k E L S,k I L B]), ([P L M R,N L M O,N G J K,N F I J],[k A A A,k A A E,k A A G,k A A M,k A A Q,k L T B,k M A L,k M B J,k M B K,k B Q O,k B D E,k D K J,k B Q M,k B D D,k E T F,k E L E,k E S R,k J Q D,k D S L,k K B Q,k J Q E,k E S K]),
  ([P E I L,P I L M,P D E I,P B D F],[k A A E,k A A G,k A A M,k F O O,k I F M,k I M E,k E R R,k A F S,k F J Q]), ([N L M Q,P L R S,P J K Q,N F I J,N E I L,N G J K,P F I M],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k L T B,k M A L,k E G D,k M B J,k B Q R,k E R R,k G I E,k A T Q,k D A T,k G F J,k E O M,k E S L,k B L K,k D K J,k G F M,k A T O,k D B A,k E S B,k B S A,k A T R,k D K B,k B J G,k K A S,k D K D,k E E E,k I D B,k D J K,k J E T,k J G I,k J G Q,k A K L,k J O K,k E T A,k I J O,k F G J,k J R S,k G M K,k E T K,k D L T,k I T O]),
  ([N D F Q,N L M R,N G J K,N L M O,P L M Q,P D J L,P D E L,P I L M],[k A A J,k A A K,k A A Q,k L T B,k I L R,k I K R,k I L K,k E O M,k E S L,k E L S,k A L K,k J G O,k K F T,k D J K,k E E E,k I D L]), ([N L M O,N G J K,N F I J],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L T B,k M A L,k M B J,k M B L,k B L L,k D J D,k G F J,k E O M,k E R K,k E S L,k D K J,k D S F,k B Q T,k D S I,k I D A,k B K E,k K B B,k B R D,k E S E,k A R B,k E L L,k D J L,k M B M,k A T Q,k M B O,k A T O,k F F Q,k D K B,k G K K,k D M J,k M B Q,k E T F,k J Q B,k J G I,k K B I,k D J K,k E E E,k I D B]),
  ([P D F Q,N G J K,N F I J],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L T B,k M A L,k M B J,k M B R,k B F I,k D J D,k B D E,k E O M,k E S L,k E S M,k D F I,k D K J,k D S E,k E K B,k I D A,k B D D,k A A S,k F D M,k A G A,k E T F,k A R B,k E S R,k F B A,k J O A,k J Q A,k J Q D,k D J L,k A I I,k I E K,k K B O,k K B R,k K D A,k I D O,k A I G,k A R K,k E S E,k D T K,k E E E,k D K A,k J Q B,k I E Q,k I D B,k E M B,k D J K,k K J R,k J G F,k J G I,k F A M,k A K J,k E T Q,k A G I,k D M E,k I E S,k E L E,k K B K,k K J K,k D L M,k J A D]), ([P D J K,P K M Q,N D F Q,N G J K],[k A A B,k A A G,k A A K,k A A M,k A A Q,k L T B,k I L O,k I L M,k G F J,k E S M,k E L E,k K G S]),
  ([N J K M,N D J K,N F I J,N G J K],[k A A A,k A A E,k A A G,k A A K,k A A M,k A A Q,k L T B,k D M D,k E A E,k M A L,k M B J,k A O K,k B D E,k G F J,k E S M,k G K K,k D T O,k K G S,k F G E,k F F L,k K D B,k D S G]), ([N D E G,N G J K,N F I J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L T B,k M A L,k M B J,k M B R,k M B S,k B J J,k D J I,k D J K,k D A T,k E Q D,k D J D,k B D E,k G F J,k E O M,k E S L,k E S M,k D K J,k B L M,k K A Q,k D B A,k B S Q,k I D A,k B T T,k B S T,k A R B,k D J L,k I K I,k J B M,k J G I,k E M S,k M B T,k M D A,k G G R,k J B O,k E M R,k D J O,k K J Q,k K J T,k F G D,k G K K,k D M E,k D M I,k K B R,k K G B,k J R R,k I K K,k E T K,k J G M,k I T Q]),
  ([N G J K,N F I J],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L T B,k M A L,k M B J,k M B R,k M B S,k M D B,k B J J,k E A O,k B D E,k G F J,k E S L,k B L M,k I D B,k K A Q,k E E E,k E E J,k K B R,k K G B,k F G E,k G B M,k I L B,k B G I,k D L A,k D T E,k G J S]), ([P I Q R,N A F I,N D F Q,P A B D,P B D F,P G J K,N B D J],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L T B,k G J R,k A E T,k D A T,k B M B,k B M E,k E A O,k B D E,k G F J,k E R K,k E S L,k E S M,k D B A,k G B M,k B D D,k J O L,k B Q K,k B S B,k B G I,k B G J,k J S Q,k A M G,k I K E,k E T A,k J S S,k D T F,k E D R,k B G E,k B R E,k E S B,k K G S,k I D S,k J A O,k D M E,k G J S,k E S E,k J R R,k D J G,k D L D,k D L I,k E T K,k G K A,k I F L,k J T T,k I T M,k I T O,k J S L,k I K G,k J G E,k D F D,k I D Q,k E G M,k I E I,k I F K,k G F M,k B L M,k E R R,k E F J,k I L I]),
  ([N G I L,N I Q R,N D G J,P D E G,N D F Q,P A B D,N A F I],[k A A I,k A A K,k L T B,k D T F,k E D R,k E R K,k G J S,k I K F,k D L D,k J T O]), ([N A F I,N D F Q,N F I J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L T B,k L T J,k M D D,k D A T,k D J D,k E A O,k B D E,k G F J,k I K S,k E R K,k E S L,k E S M,k G K K,k D B A,k B B B,k B D D,k A K R,k D K J,k I D A,k B T T,k A M G,k I K E,k M D E,k A R B,k I D S,k J A O,k K B O,k K B R,k D J L,k D J G,k B R D,k E S E,k D M E,k I K I,k M D F,k I L M,k A S E,k G B F,k I K T,k J J Q,k K G S,k E F K,k J G J,k D K T,k D J R,k E T O,k I D Q,k E G M,k E G T,k I E E,k I F E,k G D I,k E G B,k G B A,k E R R,k F G J,k G D L,k G M J,k I K A]),
  ([P F L M,P F M Q,P A F I,N E I L],[k A A E,k A A G,k A A K,k A A Q,k L T B,k A E K,k E S M,k A E M,k F G G,k F G J,k E G B,k E R R,k F F Q]), ([P G I L,P J K M,P G J K,P A B D,N D F L,P A F I,N E I L],[k A A A,k A A D,k A A G,k A A K,k A A M,k A A O,k L T B,k B G I,k E A O,k E S L,k F F G,k G B M,k J J Q,k K B R,k M D I,k I E S,k J I J,k D M E,k G K J])
]
private def rs26 : List (List Lit × List Cid) := [
  ([P J K M,P A F I,N E I L,P G J K,N D F L,P A B D],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k L T B,k M D J,k B D E,k G L J,k E R K,k D Q S,k J S A,k F G E,k A A S,k B D B,k F F R,k K B O,k F A T,k B D A,k K G T,k E S E,k A I D,k M D I,k F G D,k J G J,k J T D,k D J R,k D Q F,k I D Q,k J J R,k E G T]), ([N D F Q,N F I J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L T B,k L T J,k M D D,k M D G,k B J J,k D J D,k B D E,k G F J,k I K S,k E R K,k E S M,k B J I,k B D D,k F G E,k G M Q,k I D A,k A M G,k K B O,k A A S,k A R B,k E S E,k F B A,k D J L,k F G D,k I K I,k J G J,k M D K,k D J R,k I D Q,k E G M,k K B K,k K G S,k D Q K,k F F L]),
  ([P K M O,P A F I],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A Q,k L T B,k M B B,k B J J,k B D E,k F F T,k E S M,k B J I,k F G E,k K G S,k K D B,k F F L,k D S G]), ([P B E J,P I K O,P A B D,P L R S,P E J K,N B D I],[k A A B,k A A K,k L T B,k G R J,k G S D,k E S L,k F A I,k I R A]),
  ([P G I L,P A B E,N A D F,P D E G],[k A A D,k A A M,k A A O,k F M O,k E A O,k D M S,k F Q L,k G J F]), ([P A B E,N A D F,P G J K,N E G J,N I L R],[k A A B,k A A J,k A A K,k A A O,k L T B,k D J G,k E R K,k M D Q,k J T D,k D O B,k E A S,k G J F,k F Q O]),
  ([N J K M,P I K M,P L R S,N E J O,N E G J,N I L R,N F I J,N L Q S,N K M O],[k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k E E D,k M A L,k M D L,k E G M,k D J R,k D J D,k B D E,k F Q B,k I D Q,k I E A,k F L M,k A L Q,k B D D,k E S D,k E T Q,k A O R,k E S R,k D K J,k F D F,k I M F,k M D R,k D E A,k G S D,k M D O,k A G S,k E B F,k F A M,k F R E,k J A F,k E Q L]), ([P I L M,P D F I,P A F I],[k A A E,k A A G,k A A M,k A A Q,k F F Q,k G M I,k I M F,k E R R,k F E I]),
  ([N E I L,P A F I,N F I J],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k L T B,k M D M,k M A L,k M D D,k B J J,k D A T,k E A O,k A E K,k B D E,k F G A,k E R K,k J A R,k B J I,k E S G,k B D D,k F G E,k A T K,k K B O,k E F S,k E S E,k F G D,k J G J,k M D S,k M D K,k E S R,k D K J,k F D F,k M D T,k E G B,k J S A,k F G F,k F Q L,k J I J,k D F G]), ([P J K M,P L M R,P A F L,P G J K,P F G J,N I Q R],[k L T B,k G B R,k J I J,k E S K,k F G I]),
  ([N E G J,N J K M,P L R S,N I L R,N F I J,N L Q S,N K M O,P F G J,P E I L,N A D F,N J M O],[k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L T B,k E E D,k M A L,k D I T,k E E L,k A R R,k D J G,k D J D,k E O M,k E R K,k G B O,k M D R,k G L K,k F L M,k E S D,k D D R,k E B D,k I A D,k F A L,k F A M,k I R J,k J A A,k J L A,k J L B,k E R J,k A S S,k K I B,k M D S,k K A T]), ([P D F I,N D F G,N F I J,P A F I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L T B,k M B B,k M A L,k M B J,k M D T,k M E A,k D A T,k D J D,k A E K,k A L L,k B D E,k F D F,k F G A,k E R K,k E S L,k E S M,k B L R,k D B A,k F L M,k A L K,k B D D,k F G E,k D F G,k K J O,k B S B,k A E B,k D M R,k E B B,k E B D,k E T Q,k K B O,k G B O,k K D A,k K B B,k E S E,k M E B,k F F F,k E Q L,k M E D,k J A J,k J A O,k F F M,k F F O,k G T T,k K A T,k B K O,k F A L,k K I B,k D M A,k E Q G,k L K O]),
  ([N J K M,N D Q R,N E G I,P G L Q,N F Q S,P D E L,N B D I,P A D I,P I K M,P L R S,N E G J,N I L R,N F I J,N L Q S,N K M O,N M Q R],[k A A D,k A A G,k A A K,k A A O,k L T B,k E Q K,k M D S,k E Q L,k E D I,k B F F,k E A O,k E R K,k F E A,k J G D,k D L R,k J O M,k B L G,k K F F,k E R A,k E D S,k B O J,k J L M,k B K I]), ([P G I L,P A F I,N F I J],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L T B,k M D M,k M A L,k M D D,k M D L,k M E A,k B J J,k B G I,k D J D,k E A O,k A E K,k F G A,k G Q O,k E R K,k E S L,k B J I,k B G G,k F L M,k F Q L,k G B M,k J J O,k J J Q,k A E B,k E B D,k M E E,k K B O,k K B R,k F F E,k A D F,k D F I,k D K J,k E S E,k D J L,k A B F,k F D M,k A G A,k E S R,k E T F,k F F F,k A K K,k F D A,k M B M,k F B Q,k M A F,k F A L,k I D O,k K O M,k A K J,k K B B,k E F S,k J A O,k E T Q,k D E Q,k A G I,k F M O,k D M E,k M E F,k I E S,k I T G,k F G I,k E S K]),
  ([P A F I,N F I J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L T B,k M A L,k M D D,k M E A,k M E G,k D J D,k B D E,k E R K,k D Q S,k F L M,k B D D,k F G E,k A E B,k K B O,k F F E,k E S E,k D J L,k F F F,k A K K,k J T D,k A K J,k E A S,k E T Q,k F Q O,k A G B,k M E E,k D L D,k D K J,k I D S,k E S R]), ([P B D F,P L M R,P M R S,P J K M,P D J K,P A B D,P D F Q],[k A A M,k A A Q,k E T F,k B D E,k J Q E,k B D D,k I E S,k E S R])
]
private def rs27 : List (List Lit × List Cid) := [
  ([N I L M,P M R S,P J K M,N F I J,P D J K],[k A A D,k A A K,k A A M,k A A O,k L T B,k M A L,k M D D,k M D L,k M E I,k I F K,k E A O,k E R K,k J S A,k D I F,k F Q L,k K B B,k M E J,k D K F,k D K J,k J I J,k A L J,k F S R]), ([P I L M,N E G J,P E I L,N I L R,N F I J],[k A A D,k A A E,k A A J,k A A M,k A A Q,k M A L,k M D D,k A R R,k D J L,k F O O,k I M E,k M B M,k E R R,k D K J,k F A K,k F D E,k G T F,k M D R,k D D R]),
  ([P J K M,N I L M,N F I J,P D J K,N I Q R],[k A A A,k L T B,k M E K,k K B Q,k E S K]), ([P D F I,N E G J,N F I J,N I L R,P E I L],[k A A A,k A A D,k A A K,k A A M,k A A O,k A A Q,k L T B,k M B B,k M A L,k M E I,k M E L,k B M E,k E A O,k F D F,k F R K,k E Q E,k E R K,k E S L,k E S M,k D I E,k G K K,k A E J,k K B I,k K B J,k D M E,k M E M,k M E D,k D F G,k D I B,k F Q L,k J T D]),
  ([N K M O,N E G I,N J K M,N D Q R,P G L Q,N F Q S,P D E L,P K M Q,N E G J,N I L R,N F I J,N L Q S,N E I K],[k A A D,k A A G,k A A K,k A A O,k L T B,k E Q K,k E F S,k E D I,k B F F,k E A O,k E Q E,k E R K,k G A T,k M D S,k E D O,k J G D,k J O M,k B L G,k K F F,k E R A,k E D S,k B O J,k J L M,k B K I]), ([P G J O,N J K M,N D Q R,N F Q S,P D E L,P K M Q,N E G J,N I L R,N F I J,N L Q S,N E I K],[k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k L T B,k E F R,k B T Q,k D J G,k E A O,k E R K,k E S M,k J T D,k J T T,k F M O,k M E Q,k K B K,k K G S,k E D K,k G A S]),
  ([N E G J,P E I L,N F I J,N I L R],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L T B,k M A L,k M D D,k M D L,k M E I,k M E L,k M E O,k B J J,k A R R,k D J G,k B M E,k B M F,k E A O,k B D E,k E O M,k E R K,k E S L,k E S M,k D I F,k G K K,k D K J,k B J I,k D J L,k A E J,k B D D,k K B I,k K B B,k A G A,k E T F,k A K K,k F D A,k F O R,k E S R,k D M E,k B S T,k F A L,k I D O,k M E M,k I R J,k E Q L,k M E R,k A S S,k D I B,k D F D,k G B O,k I D Q,k K G S,k E G M]), ([P E I L,N I L R,N F I J],[k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L T B,k M A L,k M D D,k M E I,k M E S,k B M F,k D J D,k E A O,k B D E,k E O M,k E Q E,k E R K,k E S L,k E S M,k F F A,k F O D,k G A G,k J A O,k F L M,k B D D,k D J K,k K G S,k F M F,k K O M,k A R D,k D M R,k J A J,k F M D,k I M A,k J F K,k E S R,k A Q T,k F A O,k G T T,k J L G,k E S D,k D K J,k J K T,k J L B,k A B L,k F A L,k B K O,k F A M,k A L I,k E R A,k D E J,k D I I,k I T S,k J A F,k I T T,k G S F,k I S D,k E L D,k E R R,k J F O,k E Q G,k F A E,k K I B,k I F S,k J K E]),
  ([P D F L,P J K M,N I L R,N F I J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L T B,k M A L,k M D D,k M E I,k M E T,k K B G,k K B F,k B M F,k E A O,k B D E,k E R K,k E S L,k G K K,k J A R,k E S K,k B R D,k B D D,k J G J,k K B I,k E S R,k D M E,k D K J,k M E K,k F D F,k I M F,k B L S,k F R F,k I F O,k M D R,k E R R,k D D L,k D E A,k B M L,k F A K,k F T B,k G T G,k J J Q,k E G T,k E D R,k J S K,k G T E]), ([N F M Q,P J K Q,P G J K,N I L R],[k A A D,k A A K,k A A M,k A A O,k L T B,k J J R,k E A O,k E R K,k E A S,k J J Q,k J T D]),
  ([P J K M,N I L R,N F I J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L T B,k M A L,k M D D,k M D L,k M E I,k M E T,k M F A,k K B G,k K B F,k B M F,k E A O,k E R K,k E S L,k G K K,k A L L,k I D S,k E S K,k B R D,k J G J,k K B I,k D K J,k D J R,k D M E,k E T F,k I D Q,k M E K,k E G T,k M F B,k J Q F,k E R R,k G B A,k D T F,k J T D,k G J S,k D L D]), ([P K M O,N I Q R,P G J K,P I J M,P D F Q,P D E J,N E G J,P D E K],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k L T B,k A K B,k L T R,k B J J,k E A O,k G F J,k E S M,k F M O,k B J I,k K D B,k K G S,k E D K,k G A S]),
  ([P L Q S,N F I J],[k A A M,k A A Q,k M A L,k M D L,k F R K,k J Q A,k D K J,k E T F]), ([P B D F,N F I J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k L T B,k M A L,k M D D,k M D L,k M E I,k B D E,k E R K,k E S L,k E T F,k D I E,k B D D,k J Q D,k E S R,k K B O,k K O M,k E S E,k J A O,k J Q B,k M E S,k M F D,k J G J,k J G K,k D J R,k D J T,k I D Q,k M F E,k E G M]),
  ([N F I J],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A Q,k L T B,k M D D,k M F F,k M F G,k B J J,k B D E,k E R K,k D K J,k B J I,k A L L,k F S E,k M B B,k K B O,k E S E,k F R M,k M E T,k M F A,k A T K,k J A R,k J G J,k E F S,k M D S]), ([P B E G,N E J O,P E J K,P D F Q,N B D F],[k A A A,k A A B,k A A D,k A A J,k A A K,k A A O,k L T B,k M F I,k D J R,k E I O,k E A O,k F R B,k G D Q,k I D Q,k A K R,k D B T,k G Q Q,k E S E,k E D G,k J L F,k A M K,k F D L,k A M J,k G J F,k F A I,k D E A,k G S D])
]
private def rs28 : List (List Lit × List Cid) := [
  ([N B E G,N E G J,N I L R],[k A A D,k A A J,k A A K,k A A M,k L T B,k D O B,k D M S,k D J G,k E R K,k F M O,k J T D]), ([N E G J,N I L R,N B D F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k L T B,k M F I,k M F K,k A R R,k D A T,k B M F,k E A O,k E R K,k E S L,k E S M,k B A R,k F K S,k F R B,k G D O,k D B A,k G E D,k A I E,k A K R,k D B T,k G Q Q,k E I T,k K G S,k B Q K,k B T T,k E E E,k A F I,k E D G,k E D R,k D K T,k J K B,k J M I,k G B D,k I K T,k E S D,k F D M,k J A B,k G J F,k F A M,k D D R,k I A D,k J G J,k J G K,k M F J,k D E B,k E G M,k G R Q,k J I J,k A M D,k F S L,k F T B,k E G B,k E R R,k F T G]),
  ([P G I L,P E G O,P F K M,P K R S,P G J K,N B D F,N G J O,P Q S T,N F Q S,P B G I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k L T B,k M F I,k F B O,k I A I,k D J D,k E A O,k E O M,k F R B,k D E J,k J J Q,k D B T,k G R G,k G S F,k J Q F,k F A M,k E R R,k I T T,k F A E,k J F O,k I F S]), ([N M Q R,P E G O,N B D F,P G J K,P L R T,P E F L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L T B,k M F I,k B G L,k E R R,k D J D,k B D E,k G F J,k E O M,k E Q I,k E R K,k E S L,k E S M,k B A R,k B B K,k F R B,k G D O,k B G K,k F L S,k F M G,k B D D,k G E D,k F Q O,k D B T,k D K M,k K G S,k J I J,k J K T,k J L B,k J L F,k A R M,k F B T,k F M D,k D K I,k J K K,k B O E,k E Q L,k E R A,k D Q M,k E S D,k B T G,k E J R,k F M J,k J L E,k J O T,k E R J,k J G F,k K I B,k J K F,k F L R,k M F M,k J F O,k B F O,k E K D,k F O L,k J O S,k G J K,k E Q O,k D E J,k B T J,k G R G,k G S F,k I T R,k F A J]),
  ([N I L R,N B D F,P G J K],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L T B,k M F I,k M F L,k B M F,k D J D,k B D E,k E O M,k E Q E,k E R K,k E S L,k E S M,k B A R,k F R B,k G D O,k F O D,k J A O,k B D D,k G A I,k F Q O,k D B T,k K G S,k D J K,k F M F,k A R M,k F M D,k I M A,k D K I,k B O E,k B E K,k J K T,k J L B,k J L F,k E S D,k E J R,k E R A,k D Q M,k F M J,k J L E,k E R J,k K I B,k J K F,k M F M,k E K Q,k M F O,k A Q O,k B F B,k B S T,k F E I,k D K R,k A Q I,k A D J,k F A I,k G J M,k G S F,k D E J]), ([N B D F,P G J K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k L T B,k M F I,k M F Q,k D J D,k E A O,k G F J,k E R K,k B A R,k F R B,k G D Q,k B D G,k E S E,k B D F,k G B F,k F M F,k B G F,k E D R,k J A O,k J A Q,k B G E,k G Q Q,k D J G,k D J L,k D D L,k D O B,k D O F,k F O T,k J L S,k J T T,k D O O,k I K G,k G J L,k F D M]),
  ([P A B D,N B G J,P D G I,N D F Q,P G J K,P I Q R],[k A A A,k A A B,k M F I,k M F R,k F F K,k G J S,k M D E,k A G F]), ([N G I L,P G J O,P G J K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k L T B,k M F I,k M F R,k B G F,k D T F,k E D R,k D A T,k G F J,k E J O,k E O M,k E R K,k E S M,k B A R,k B B K,k F K S,k G D O,k G D Q,k A E S,k B G E,k D B A,k J T T,k J L B,k J L S,k K G S,k E S E,k B J G,k B Q K,k F I R,k F K D,k J I M,k F I L,k J J T,k I L E,k J F B,k B B R,k A M L,k D J G,k I F L,k I K F,k I K G,k J S L,k J T O,k D G M,k G F M,k G J J,k E R R,k F B G,k F B L,k G S O,k M F S,k D B L,k D B R,k D D E,k I D Q,k I A M,k E G M,k A O G,k G B R,k J S A,k D D J,k E S K,k I A R,k G F G,k I Q M]),
  ([N M Q R,N A B F,P A D G,P M R S,P F L M,N E I L,P G I L,N K M Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k M F I,k E J E,k E R R,k D A E,k D A T,k F D R,k E A O,k J I B,k D A A,k D K T,k F K Q,k G B A,k G J E,k E G B,k D B M,k F L E,k G D I,k G L I,k I F D]), ([N A B F,P G I L,P I J O,P F M Q,P A D G,P M R S,P F L M,N E I L,N K M Q],[k A A D,k A A G,k A A M,k A A O,k M D I,k M G A,k E A O,k F L G,k G G E,k A E J,k B L R,k A B O,k G T O,k D E G]),
  ([N A B D,N B F Q,N I L R,N D I J],[k A A J,k A A K,k A A M,k L T B,k D D F,k D B R,k E J O,k I A O,k I Q B]), ([P M Q R,P J K Q,P A B D,P B D G,P G I L,P I J O,P F M Q],[k A A A,k A A D,k A A G,k A A K,k A A M,k A A O,k L T B,k M F I,k E T L,k F G J,k G G I,k E A O,k E R K,k E S L,k D S T,k G M J,k B S T,k G E D,k B B O,k K B B,k B B E,k G M L,k G D L,k G K Q,k I K A,k D M E]),
  ([P G J O,P G J K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L T B,k M F I,k M F R,k M F T,k D A T,k E A O,k G F J,k E R K,k E S L,k E S M,k B A R,k G D O,k G D Q,k J I B,k A E S,k D B A,k J J Q,k J T T,k J L B,k J L S,k K G S,k B R D,k E S E,k B T T,k F I R,k F I L,k F K A,k G B F,k I K T,k I D T,k J A Q,k D F L,k D K T,k D T A,k D J L,k I K I,k J G J,k J G K,k D J R,k D J T,k I D Q,k E G M,k E G T,k G B Q,k G B R,k J I J,k E S K,k M G B,k F B L,k I A L,k M G D,k M G E,k E J E,k E R R,k I F D,k G B A,k G D I,k E G B]), ([P A B D,N M Q R,P G I L,P G J K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k L T B,k M F I,k M F R,k M G F,k B G L,k E R R,k B G I,k G G I,k E A O,k E R K,k E S M,k B A R,k G D O,k B G S,k B I I,k B G G,k G B A,k J J O,k K G S,k E S R,k I D S,k K O M,k D F O,k D L D,k J A O,k J A Q,k F D R,k E T O,k A S T,k D J L,k D T A,k A S S,k A T A,k J M I,k D J R,k D J T,k E T E,k I D Q,k I K I,k E G M,k E G B,k G B Q,k B J F,k E J E,k I F D]),
  ([N M Q R,P G I L,P G J K],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k L T B,k M F I,k M F R,k M G F,k M G G,k G G I,k E A O,k E R K,k E S M,k B A R,k G D O,k G D Q,k D B J,k D B K,k D B L,k K G S,k E S E,k F M O,k G B F,k E D G,k J L F,k J M I,k F I L,k F I R,k I D Q,k I D S,k I D T,k I K I,k E G M,k D F O,k M G D,k G B Q,k G B R,k J I J,k F B L,k E S K,k M G A]), ([P G I L,P G J K],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A M,k A A O,k L T B,k M F I,k M F R,k M G F,k M G I,k G G I,k E A O,k G D Q,k A E S,k B F L,k B S T,k F F G,k J J Q,k B R D,k E S E,k B T A,k B F D,k F G J,k F I O,k F K B,k F L G,k J K L,k G B F,k B L R,k B F B,k A M D,k G M L,k G T O,k I F Q,k J B R,k I D T,k D I L,k D E G,k D K T,k A S G,k A B O,k A S S,k F B L,k D J R,k M G D,k I D Q,k M G E,k E G T])
]
private def rs29 : List (List Lit × List Cid) := [
  ([P A B D,P G J K],[k A A A,k A A B,k A A I,k A A M,k A A Q,k M F I,k M F R,k M G F,k M G J,k B D E,k F F K,k D T F,k B D D,k G J S,k E S R,k D L D,k I D S]), ([N D F L,P G J K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k L T B,k M F I,k M G F,k M G J,k M G K,k B G L,k I D S,k G F J,k E J O,k E S M,k B A R,k B B K,k F K S,k G D O,k G D Q,k J I D,k D T F,k D B L,k D B R,k B I I,k A O F,k D D E,k D F O,k K G S,k B R D,k E S E,k A L S,k I D Q,k I M K,k A O E,k A O G,k G J I,k G D B,k D S K,k E G M,k E G T,k D D I,k D D J,k F B G,k I Q L,k B B R,k G B R,k J S A,k G S I,k E S K,k I Q K,k G F G,k J L J,k J L Q,k I Q M,k F B J,k F B L,k G T J,k G T M,k I A R,k J S K,k E R B,k G F M]),
  ([P G J K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k L T B,k M F I,k M F R,k M G F,k M G J,k M G K,k M G L,k B G L,k B D E,k G F J,k E S M,k B A R,k F R B,k G D O,k G D Q,k E D R,k D B J,k D B L,k D B R,k A L K,k B G K,k B D D,k K G S,k B R D,k E S E,k F O D,k B F O,k A M G,k F I J,k F I L,k D G J,k E K D,k E S D,k J K T,k G J G,k G J O,k F I S,k E R A,k M A A,k M A E]), ([P D F L,P B D F],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A Q,k L T B,k M F I,k M G M,k B D E,k G F J,k E S M,k G D O,k G D Q,k B D D,k K G S,k B R D,k A M G,k F I J,k E L E,k E L L,k E S D,k J I K,k J K A,k F I S,k F I E,k J Q F,k E R R]),
  ([N A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k L T B,k M F I,k M G M,k B J J,k D B J,k D B K,k D B R,k G F J,k E J O,k E S L,k F K S,k F R B,k G D O,k G D Q,k F O J,k G E D,k D B T,k E M L,k E S E,k B I B,k E E E,k M G O,k G E L,k B I A,k A R Q,k I D L,k I D M,k I D T,k I Q L,k B I K,k E L T,k D G L,k I O T,k E M J,k G E J,k G J J,k G K B,k J O R,k E S D,k I A Q,k F B M]), ([P D E G,N D F L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k L T B,k M F I,k M G M,k M G Q,k B J J,k I D T,k G F J,k E S L,k E S M,k B B K,k F F K,k G D O,k G D Q,k B F G,k G E D,k E M L,k K G S,k B R D,k B I B,k D T K,k E E E,k I D M,k E K D,k E L L,k B I A,k A M R,k I D L,k E F B,k E F F,k B B S,k J K A,k D O E,k G J S,k G Q S,k D L F,k E T Q,k I F J,k B L M,k E L S,k G E G,k E R R,k F G J,k G F M,k G M K,k I K D]),
  ([P M Q R,P B D F,P D E I,P E G O,P D E L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k L T B,k M F I,k M G M,k M G Q,k M G O,k G F J,k E O M,k G D O,k G D Q,k B S T,k J G Q,k E S B,k B R D,k E S E,k B T A,k D S M,k E L L,k B L R,k B B T,k J K A,k M B M,k G F M,k F G J,k J R S,k J G I,k I K B,k E T K,k G M K,k I T O,k D L T]), ([P I L M,P B D F,P E G O,P D E L,P D E I],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A Q,k L T B,k M F I,k M G M,k M G Q,k M B M,k M G S,k B J J,k B L M,k K A M,k E O M,k G D Q,k E R R,k B Q M,k J G I,k E S E,k G E G,k E L E,k J Q B,k E A F,k G E A,k E T F,k E S K,k M B Q,k G F G]),
  ([P B D F,N D I J,P D E I,P E G K,P E G O,P F R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k L T B,k M F I,k M G M,k M G Q,k M G O,k G F J,k E Q I,k E R K,k E S L,k E S M,k G D O,k E T I,k M G R,k G E D,k K G S,k I Q S,k A F D,k B I B,k E L E,k A T O,k B I A,k G D T,k D K B,k D L F,k M G S,k M G T,k E M S,k I F J,k J B M,k E T Q,k I K I,k D L L,k A M O,k J M I]), ([N D F L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k L T B,k M F I,k M G M,k K O M,k M G R,k B J J,k I D T,k G F J,k E O M,k E S L,k F K S,k G D O,k G D Q,k J A Q,k D J I,k D J K,k G E D,k E M L,k E S E,k D J L,k J F R,k B I B,k D R B,k G E L,k B E O,k B I A,k J G M,k B E M,k M I A,k A F K,k G R O,k G R S,k D L T,k D O R,k D E K,k I D Q,k G K I,k G K D,k F E E,k F D A,k J G I]),
  ([N E I L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k L T B,k M F I,k M G M,k M G Q,k M I B,k J A S,k A T Q,k D O O,k A R F,k G F J,k E O M,k E S L,k E S M,k F R B,k G D O,k G D Q,k M G O,k A T O,k G E D,k K G S,k B R D,k E S E,k E E E,k E L E,k E L L,k A R Q,k G D T,k G E A,k J I K,k J K A,k G Q Q,k E S K,k A M D,k F S R,k F T B,k E R R,k F D I,k F S O,k G J L,k E S J,k D D Q,k D E D,k J F R,k J G O,k J A A,k I A E,k F A M]), ([],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L T B,k M F I,k M G M,k M G Q,k M I B,k M I D,k D A T,k D J D,k G F J,k E O M,k E S L,k E S M,k G D O,k G D Q,k D B A,k G E D,k K G S,k B R D,k E S E,k B T T,k D R B,k E E E,k E L E,k E L L,k A I R,k A R S,k G D T,k J I K,k J K A,k A M D,k F S L,k F T B,k E R R,k F D I,k F L S,k F S O,k A D B,k J A Q,k E S J,k D E T,k F O O,k E K G,k F M O,k I A I,k D E S,k F A M,k J F R,k J A A])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.node (.leaf rs3) (.leaf rs4)) (.node (.leaf rs5) (.leaf rs6)))) (.node (.node (.node (.leaf rs7) (.leaf rs8)) (.node (.leaf rs9) (.leaf rs10))) (.node (.node (.leaf rs11) (.leaf rs12)) (.node (.leaf rs13) (.leaf rs14))))) (.node (.node (.node (.leaf rs15) (.node (.leaf rs16) (.leaf rs17))) (.node (.node (.leaf rs18) (.leaf rs19)) (.node (.leaf rs20) (.leaf rs21)))) (.node (.node (.node (.leaf rs22) (.leaf rs23)) (.node (.leaf rs24) (.leaf rs25))) (.node (.node (.leaf rs26) (.leaf rs27)) (.node (.leaf rs28) (.leaf rs29)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
  by_contra hnc
  have he0 : EvalCl fn [N I J K] := ⟨N I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [N J K L] := ⟨N J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P G I J] := ⟨P G I J, List.Mem.head _, p2⟩
  have he3 : EvalCl fn [P K L M] := ⟨P K L M, List.Mem.head _, p3⟩
  have he4 : EvalCl fn [N Q R S,N M O Q] := by by_contra hne; exact p4 ⟨(by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨N Q R S, by simp, hv⟩ hne), (by cases hv : fn 10 11 12 <;> first | rfl | exact absurd ⟨N M O Q, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [N Q R S] := ⟨N Q R S, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 12 13 14 <;> first | rfl | exact absurd hv p5⟩
  have he6 : EvalCl fn [P I L O] := ⟨P I L O, List.Mem.head _, p6⟩
  have he7 : EvalCl fn [P B D E] := ⟨P B D E, List.Mem.head _, p7.1⟩
  have he8 : EvalCl fn [P O R S] := ⟨P O R S, List.Mem.head _, p7.2⟩
  have he9 : EvalCl fn [N I L Q,N E F G] := by by_contra hne; exact p8 ⟨(by cases hv : fn 6 9 12 <;> first | rfl | exact absurd ⟨N I L Q, by simp, hv⟩ hne), (by cases hv : fn 3 4 5 <;> first | rfl | exact absurd ⟨N E F G, by simp, hv⟩ hne)⟩
  have he10 : EvalCl fn [N I L Q] := ⟨N I L Q, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 6 9 12 <;> first | rfl | exact absurd hv p9⟩
  have he11 : EvalCl fn [P E F G] := ⟨P E F G, List.Mem.head _, p10⟩
  have he12 : EvalCl fn [N F I L] := ⟨N F I L, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 4 6 9 <;> first | rfl | exact absurd hv p11⟩
  have hinit : ∀ cl ∈ initClauses, EvalCl fn cl := by
    intro cl hcl; simp only [initClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact he0
    · exact he1
    · exact he2
    · exact he3
    · exact he4
    · exact he5
    · exact he6
    · exact he7
    · exact he8
    · exact he9
    · exact he10
    · exact he11
    · exact he12
  exact checkProof_sound (mono_of_packet hp) hnc hinit cert_ok

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2.main
