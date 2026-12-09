import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H2`

Verified kernel-checked V16 Trie-LRAT refutation (5949 original clauses, 1535
learned clauses, 47091 unit-propagation hints, max 93 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2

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

private abbrev a (y z : H) : Cid := .k .A y z
private abbrev b (y z : H) : Cid := .k .B y z
private abbrev c (y z : H) : Cid := .k .D y z
private abbrev d (y z : H) : Cid := .k .E y z
private abbrev e (y z : H) : Cid := .k .F y z
private abbrev f (y z : H) : Cid := .k .G y z
private abbrev g (y z : H) : Cid := .k .I y z
private abbrev h (y z : H) : Cid := .k .J y z
private abbrev i (y z : H) : Cid := .k .K y z
private abbrev j (y z : H) : Cid := .k .L y z
private abbrev l (y z : H) : Cid := .k .M y z
private abbrev m (y z : H) : Cid := .k .O y z
private abbrev n (y z : H) : Cid := .k .Q y z
private abbrev o (y z : H) : Cid := .k .R y z
private abbrev q (y z : H) : Cid := .k .S y z
private abbrev w (y z : H) : Cid := .k .T y z
private abbrev a0 : Cid := a A B
private abbrev a1 : Cid := a A A
private abbrev a2 : Cid := a A J
private abbrev a3 : Cid := a A M
private abbrev a4 : Cid := a A K
private abbrev a5 : Cid := a A O
private abbrev a6 : Cid := a A L
private abbrev a7 : Cid := e I G
private abbrev a8 : Cid := a A G
private abbrev a9 : Cid := c D Q
private abbrev b0 : Cid := a A I
private abbrev b1 : Cid := b S E
private abbrev b2 : Cid := b S T
private abbrev b3 : Cid := c D O
private abbrev b4 : Cid := b M K
private abbrev b5 : Cid := e I I
private abbrev b6 : Cid := e D M
private abbrev b7 : Cid := d S F
private abbrev b8 : Cid := e D I
private abbrev b9 : Cid := o E L
private abbrev c0 : Cid := b M J
private abbrev c1 : Cid := l T J
private abbrev c2 : Cid := e L T
private abbrev c3 : Cid := e I M
private abbrev c4 : Cid := n F R
private abbrev c5 : Cid := o S K
private abbrev c6 : Cid := b S D
private abbrev c7 : Cid := o F T
private abbrev c8 : Cid := e Q I
private abbrev c9 : Cid := q F M
private abbrev d0 : Cid := c S T
private abbrev d1 : Cid := d Q J
private abbrev d2 : Cid := n D I
private abbrev d3 : Cid := c S K
private abbrev d4 : Cid := e A T
private abbrev d5 : Cid := e O G
private abbrev d6 : Cid := d A G
private abbrev d7 : Cid := d F L
private abbrev d8 : Cid := l F A
private abbrev d9 : Cid := f J S
private abbrev e0 : Cid := c S M
private abbrev e1 : Cid := q M D
private abbrev e2 : Cid := d L G
private abbrev e3 : Cid := h R T
private abbrev e4 : Cid := c T F
private abbrev e5 : Cid := e M T
private abbrev e6 : Cid := d Q B
private abbrev e7 : Cid := d S R
private abbrev e8 : Cid := i I K
private abbrev e9 : Cid := c K T
private abbrev f0 : Cid := e J D
private abbrev f1 : Cid := d G I
private abbrev f2 : Cid := o B L
private abbrev f3 : Cid := h R R
private abbrev f4 : Cid := e L S
private abbrev f5 : Cid := d L M
private abbrev f6 : Cid := n O F
private abbrev f7 : Cid := o S E
private abbrev f8 : Cid := d I J
private abbrev f9 : Cid := b S S
private abbrev g0 : Cid := c L D
private abbrev g1 : Cid := a F J
private abbrev g2 : Cid := d A S
private abbrev g3 : Cid := i I G
private abbrev g4 : Cid := d A F
private abbrev g5 : Cid := g M K
private abbrev g6 : Cid := e M A
private abbrev g7 : Cid := c S J
private abbrev g8 : Cid := d O L
private abbrev g9 : Cid := h F L
private abbrev h0 : Cid := d M Q
private abbrev h1 : Cid := j M E
private abbrev h2 : Cid := i L O
private abbrev h3 : Cid := m S O
private abbrev h4 : Cid := c S Q
private abbrev h5 : Cid := l T G
private abbrev h6 : Cid := m R E
private abbrev h7 : Cid := e A F
private abbrev h8 : Cid := d M G
private abbrev h9 : Cid := o J G
private abbrev i0 : Cid := b A D
private abbrev i1 : Cid := i L A
private abbrev i2 : Cid := h F I
private abbrev i3 : Cid := l M O
private abbrev i4 : Cid := e R G
private abbrev i5 : Cid := h D D
private abbrev i6 : Cid := m L F
private abbrev i7 : Cid := l I I
private abbrev i8 : Cid := i K S
private abbrev i9 : Cid := d F M
private abbrev j0 : Cid := c A T
private abbrev j1 : Cid := d B Q
private abbrev j2 : Cid := d O J
private abbrev j3 : Cid := d B F
private abbrev j4 : Cid := c Q Q
private abbrev j5 : Cid := c K R
private abbrev j6 : Cid := d G A
private abbrev j7 : Cid := h D G
private abbrev j8 : Cid := c M I
private abbrev j9 : Cid := i L J
private abbrev l0 : Cid := h J K
private abbrev l1 : Cid := l I A
private abbrev l2 : Cid := i K R
private abbrev l3 : Cid := h R E
private abbrev l4 : Cid := c I O
private abbrev l5 : Cid := g L L
private abbrev l6 : Cid := e M D
private abbrev l7 : Cid := b M O
private abbrev l8 : Cid := f A G
private abbrev l9 : Cid := d I O
private abbrev m0 : Cid := d K R
private abbrev m1 : Cid := a G B
private abbrev m2 : Cid := b T I
private abbrev m3 : Cid := e S A
private abbrev m4 : Cid := e O O
private abbrev m5 : Cid := e I J
private abbrev m6 : Cid := e S D
private abbrev m7 : Cid := f A L
private abbrev m8 : Cid := e L J
private abbrev m9 : Cid := h R F
private abbrev n0 : Cid := h D F
private abbrev n1 : Cid := f D D
private abbrev n2 : Cid := e K R
private abbrev n3 : Cid := e Q S
private abbrev n4 : Cid := l G T
private abbrev n5 : Cid := d I R
private abbrev n6 : Cid := l F F
private abbrev n7 : Cid := d S Q
private abbrev n8 : Cid := c L T
private abbrev n9 : Cid := d Q D
private abbrev o0 : Cid := l I E
private abbrev o1 : Cid := j S D
private abbrev o2 : Cid := m A F
private abbrev o3 : Cid := h J E
private abbrev o4 : Cid := d A L
private abbrev o5 : Cid := a A E
private abbrev o6 : Cid := e L M
private abbrev o7 : Cid := c I L
private abbrev o8 : Cid := f O K
private abbrev o9 : Cid := d O D
private abbrev q0 : Cid := e O L
private abbrev q1 : Cid := m A A
private abbrev q2 : Cid := a I D
private abbrev q3 : Cid := l F I
private abbrev q4 : Cid := e S B
private abbrev q5 : Cid := l I G
private abbrev q6 : Cid := b S G
private abbrev q7 : Cid := h D E
private abbrev q8 : Cid := o D R
private abbrev q9 : Cid := d J G
private abbrev t0 : Cid := h J M
private abbrev t1 : Cid := e O Q
private abbrev t2 : Cid := e B T
private abbrev t3 : Cid := e K B
private abbrev t4 : Cid := e R I
private abbrev t5 : Cid := e L Q
private abbrev t6 : Cid := b A B
private abbrev t7 : Cid := h G R
private abbrev t8 : Cid := d S D
private abbrev t9 : Cid := c O K
private abbrev u0 : Cid := d M T
private abbrev u1 : Cid := j S M
private abbrev u2 : Cid := d G G
private abbrev u3 : Cid := b D S
private abbrev u4 : Cid := e M B
private abbrev u5 : Cid := d B M
private abbrev u6 : Cid := i G K
private abbrev u7 : Cid := j M L
private abbrev u8 : Cid := h I F
private abbrev u9 : Cid := e G K
private abbrev v0 : Cid := m G I
private abbrev v1 : Cid := d G T
private abbrev v2 : Cid := n D K
private abbrev v3 : Cid := h R D
private abbrev v4 : Cid := f D L
private abbrev v5 : Cid := e M K
private abbrev v6 : Cid := m B S
private abbrev v7 : Cid := e O M
private abbrev v8 : Cid := f D M
private abbrev v9 : Cid := e L R
private abbrev w0 : Cid := f A E
private abbrev w1 : Cid := q R B
private abbrev w2 : Cid := c R A
private abbrev w3 : Cid := l Q G
private abbrev w4 : Cid := e S E
private abbrev w5 : Cid := e R E
private abbrev w6 : Cid := n O M
private abbrev w7 : Cid := e M J
private abbrev w8 : Cid := o A L
private abbrev w9 : Cid := e R F
private abbrev x0 : Cid := e M M
private abbrev x1 : Cid := d E I
private abbrev x2 : Cid := h S Q
private abbrev x3 : Cid := a F I
private abbrev x4 : Cid := f E Q
private abbrev x5 : Cid := c M Q
private abbrev x6 : Cid := e L G
private abbrev x7 : Cid := g B A
private abbrev x8 : Cid := d M M
private abbrev x9 : Cid := m S Q
private abbrev y0 : Cid := l L S
private abbrev y1 : Cid := d A M
private abbrev y2 : Cid := e I O
private abbrev y3 : Cid := a A R
private abbrev y4 : Cid := a M D
private abbrev y5 : Cid := d F T
private abbrev y6 : Cid := g O F
private abbrev y7 : Cid := e I T
private abbrev y8 : Cid := l I J
private abbrev y9 : Cid := c K L
private abbrev z0 : Cid := c T T
private abbrev z1 : Cid := m T D
private abbrev z2 : Cid := l B T
private abbrev z3 : Cid := e R O
private abbrev z4 : Cid := d K A
private abbrev z5 : Cid := h J L
private abbrev z6 : Cid := l M Q
private abbrev z7 : Cid := h E E
private abbrev z8 : Cid := c S S
private abbrev z9 : Cid := m K O

private def initClausesT : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [P F G I], [P L M O], [N G J K], [N J K M], [N B D E,N O Q R], [P B D E], [P G M O]]
private def initClausesF : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [P F G I], [P L M O], [N G J K], [N J K M], [N B D E,N O Q R], [P B D E], [N G M O]]

private def spT0 : List (OrigSpec) := [
  .m1T A B D E, .m3T A B D E, .m1F A B D F, .m3F A B D F, .m3T A B D F, .m1F A B D G, .m1T A B D G, .m2F A B D G,
  .m3F A B D G, .m3T A B D G, .m3F A B D M, .m1F A B E F, .m1T A B E F, .m2F A B E F, .m3T A B E F, .m1F A B E G,
  .m2F A B E G, .m2T A B E I, .m3T A B E I, .m2F A B E M, .m1F A B F G, .m3F A B F G, .m3F A B F M, .m1F A B G K,
  .m1F A D E F, .m3F A D E F, .m1F A D E G, .m1T A D E G, .m3F A D E G, .m3T A D E J, .m3F A D E M, .m1F A D F G
]
private def spT1 : List (OrigSpec) := [
  .m3F A D F G, .m3T A D F G, .m1F A D F J, .m3T A D F J, .m1F A D F M, .m3F A D F M, .m3T A D G I, .m2T A D G J,
  .m3F A D G M, .m3F A D J K, .m3F A D J M, .m3T A E F G, .m3F A E F I, .m3T A E F I, .m3T A E F J, .m1F A E G K,
  .m1F A F G M, .m3T A F I L, .m3F A G J K, .m2F A G J M, .m3F A G J M, .m3T A I K L, .m2T A K M O, .m1T B D E F,
  .m2T B D E F, .m3T B D E F, .m1T B D E G, .m3T B D E G, .m1T B D E I, .m3T B D E I, .m3T B D E J, .m1T B D E M
]
private def spT2 : List (OrigSpec) := [
  .m2T B D E M, .m3T B D E M, .m1F B D F G, .m1T B D F G, .m2T B D F G, .m3F B D F G, .m3T B D F G, .m3F B D F I,
  .m1F B D F J, .m2T B D F J, .m3F B D F J, .m2F B D F M, .m3F B D F M, .m3F B D F R, .m1T B D G I, .m3T B D G I,
  .m1T B D G J, .m2T B D G J, .m3T B D G J, .m1F B D G M, .m1T B D G M, .m2F B D G M, .m3F B D G M, .m3T B D G M,
  .m3F B D G R, .m1F B D I J, .m3T B D J L, .m3F B D J M, .m2T B D M O, .m3T B D M O, .m2F B E F G, .m3F B E F G
]
private def spT3 : List (OrigSpec) := [
  .m3T B E F G, .m2F B E F I, .m3F B E F I, .m3T B E F I, .m1F B E F J, .m1T B E F J, .m3T B E F J, .m1F B E F L,
  .m1T B E G I, .m1T B E G J, .m1F B E G M, .m2F B E G M, .m3F B E G M, .m1F B E I J, .m3T B E I L, .m2T B F G I,
  .m3T B F G I, .m1F B F I J, .m1T B F I L, .m3T B F I L, .m1F B G I J, .m3F B G J K, .m2F B G K M, .m3T B G M R,
  .m3T B J K O, .m2T B K M O, .m3F B M O Q, .m1F D E F G, .m1T D E F G, .m2F D E F G, .m2T D E F G, .m3F D E F G
]
private def spT4 : List (OrigSpec) := [
  .m1F D E F I, .m3F D E F I, .m3T D E F I, .m1F D E F J, .m3F D E F J, .m2F D E F K, .m3F D E F L, .m3T D E F L,
  .m1F D E F M, .m1T D E F M, .m2F D E F M, .m2F D E F O, .m1F D E G I, .m1F D E G J, .m1T D E G J, .m2F D E G J,
  .m2T D E G J, .m3F D E G J, .m3T D E G J, .m1F D E G K, .m2F D E G K, .m1F D E G M, .m2F D E G M, .m3F D E G M,
  .m1F D E G O, .m2F D E G O, .m3F D E G O, .m2F D E G R, .m1F D E I J, .m1F D E I L, .m1T D E I L, .m3T D E I L
]
private def spT5 : List (OrigSpec) := [
  .m1F D E J K, .m1F D E J M, .m3F D E J O, .m3T D E J O, .m3F D E J R, .m1F D E M O, .m2F D E M O, .m3F D E M O,
  .m2F D E M R, .m2T D F G I, .m3T D F G I, .m1F D F G J, .m1T D F G J, .m2T D F G J, .m3T D F G J, .m1F D F G K,
  .m2F D F G K, .m3F D F G K, .m1F D F G M, .m1T D F G M, .m2F D F G M, .m2T D F G M, .m3F D F G M, .m2F D F G O,
  .m3F D F G O, .m1T D F G R, .m3T D F G R, .m1F D F I J, .m3F D F I J, .m2F D F I L, .m2T D F I L, .m3T D F I L
]
private def spT6 : List (OrigSpec) := [
  .m1T D F J K, .m2T D F J L, .m3T D F J T, .m1F D F K M, .m2F D F M O, .m2T D F M O, .m3F D F M O, .m3T D F M O,
  .m3T D F M S, .m3F D F O R, .m1F D F R S, .m1F D G I J, .m3F D G I K, .m1F D G J K, .m2F D G J K, .m3F D G J K,
  .m2T D G J L, .m3T D G J L, .m1T D G J M, .m2F D G J M, .m3T D G J M, .m2F D G J O, .m3T D G J O, .m1F D G K M,
  .m3F D G K M, .m1F D G K O, .m3F D G K O, .m3T D G K O, .m1F D G M O, .m1T D G M O, .m2T D G M O, .m3T D G M O
]
private def spT7 : List (OrigSpec) := [
  .m2T D G M Q, .m2F D G M R, .m3F D G M R, .m3T D G M R, .m2F D G M S, .m3F D G M S, .m3T D G O Q, .m3T D G O R,
  .m1F D I J K, .m1F D I J L, .m2T D I J L, .m1F D I J O, .m2F D J K M, .m3F D J K M, .m2F D J K O, .m3F D J K O,
  .m2T D J M O, .m3T D J M O, .m2T D K M O, .m3F D M O Q, .m3T D M O Q, .m3F D M O R, .m3F D M O S, .m3F D M Q R,
  .m2F D M R S, .m1F E F G I, .m2T E F G I, .m3T E F G I, .m1T E F G J, .m3T E F G J, .m1F E F G K, .m3F E F G K
]
private def spT8 : List (OrigSpec) := [
  .m1F E F G M, .m2F E F G M, .m3F E F G M, .m3F E F G O, .m1F E F I J, .m2F E F I L, .m2T E F I L, .m3F E F I L,
  .m3T E F I L, .m2T E F I Q, .m3T E F I Q, .m1F E F J K, .m2T E F J L, .m2F E F J M, .m2T E F K L, .m1T E F K O,
  .m2F E F M O, .m2T E F M O, .m2T E F O R, .m1F E G I J, .m2T E G I L, .m3T E G I O, .m2F E G I R, .m2F E G J K,
  .m3F E G J K, .m1T E G J L, .m2T E G J L, .m1T E G J M, .m2F E G J M, .m1T E G J O, .m3T E G J O, .m1T E G J Q
]
private def spT9 : List (OrigSpec) := [
  .m3T E G J R, .m2T E G K L, .m2T E G M O, .m3T E G M O, .m2F E G M R, .m3F E G M R, .m3T E G M R, .m1T E G O Q,
  .m2T E G O Q, .m2T E G O R, .m1F E I J L, .m2T E I J L, .m2T E I K L, .m3T E I K L, .m2T E I L O, .m3F E I L O,
  .m3T E I L O, .m2T E I L Q, .m3T E I L Q, .m3T E I O R, .m2T E J K L, .m2T E J M Q, .m2F E K L Q, .m2T E K M O,
  .m1T E L O Q, .m3T E L O Q, .m3T E L O R, .m3T E L Q R, .m2T E M O Q, .m2T E M O R, .m3F E M O R, .m3F E M Q R
]
private def spT10 : List (OrigSpec) := [
  .m1F E O Q R, .m3F E O Q R, .m1T F G I K, .m1T F G I L, .m2T F G I L, .m3T F G I L, .m1T F G J K, .m2F F G J K,
  .m3F F G J K, .m2T F G J L, .m3F F G J L, .m3T F G J L, .m1T F G J M, .m2F F G J M, .m1T F G J O, .m3T F G J O,
  .m3T F G J R, .m2T F G K L, .m2F F G K M, .m3F F G K M, .m3F F G K O, .m2F F G L M, .m2T F G M O, .m3T F G M O,
  .m2F F G M R, .m2T F G M R, .m3F F G M R, .m3T F G M R, .m3F F G M S, .m2F F G O R, .m3F F G O R, .m2F F G R S
]
private def spT11 : List (OrigSpec) := [
  .m2T F I J K, .m3T F I J K, .m1F F I J L, .m2T F I J L, .m3F F I J O, .m2T F I K L, .m3F F I K L, .m3T F I K L,
  .m3F F I K O, .m1F F I L O, .m2F F I L O, .m3F F I L O, .m3T F I L O, .m1F F I L Q, .m2T F I L Q, .m3T F I L Q,
  .m3T F I O Q, .m2T F J K L, .m3T F J K L, .m2F F J K M, .m3F F J K M, .m2F F J K O, .m3F F J K O, .m2F F J M T,
  .m3T F J O Q, .m3F F J O R, .m2T F K M O, .m3F F K M R, .m3T F K M R, .m1T F L O Q, .m2T F L O Q, .m3T F L O Q
]
private def spT12 : List (OrigSpec) := [
  .m3T F L O R, .m3T F L Q R, .m1F F M O Q, .m3F F M O Q, .m3F F M O R, .m3F F M O T, .m2F F M R S, .m2F F M S T,
  .m1F F O Q R, .m3F F O Q R, .m2F F R S T, .m3F F R S T, .m2T G I J K, .m2T G I J L, .m1F G I J M, .m1F G I J O,
  .m1F G I K O, .m2F G I K O, .m1F G I K Q, .m2F G I K R, .m1F G I L O, .m2F G I L O, .m1T G I M O, .m2F G I M O,
  .m2F G I M S, .m1F G J K L, .m2T G J K L, .m2F G J K M, .m3F G J K M, .m1F G J K O, .m2F G J K O, .m3F G J K O
]
private def spT13 : List (OrigSpec) := [
  .m1F G J K Q, .m3F G J K Q, .m2F G J K R, .m3F G J K R, .m3F G J K S, .m2F G J L M, .m1F G J L O, .m2F G J L O,
  .m3F G J L O, .m3F G J L Q, .m3F G J L R, .m2F G J M O, .m3F G J M O, .m2F G J M Q, .m2F G J M R, .m2F G J O Q,
  .m2F G J O R, .m3F G J O R, .m1F G J Q R, .m2F G J Q R, .m2F G J R S, .m3F G J R S, .m1F G K L O, .m3F G K L O,
  .m3F G K L Q, .m1T G K M O, .m1F G K M R, .m1T G K O R, .m2T G K O R, .m3T G K O R, .m2F G K Q S, .m3F G K Q S
]
private def spT14 : List (OrigSpec) := [
  .m1T G M O Q, .m2T G M O Q, .m3T G M O Q, .m1T G M O R, .m3T G M O R, .m1T G M O S, .m3F G M Q R, .m2F G M Q S,
  .m2F G M R S, .m2T G M R S, .m3F G M R S, .m2T G M R T, .m3F G M R T, .m2F G M S T, .m1F G O Q R, .m2F G O Q R,
  .m3F G O Q R, .m2F G O Q T, .m2F G O R S, .m3F G O R S, .m2F G O S T, .m3F G O S T, .m2T I J K L, .m3T I J K L,
  .m1T I J K M, .m1T I J K O, .m3T I J K O, .m1T I J K Q, .m2T I J K Q, .m3T I J K Q, .m1T I J K R, .m3T I J K R
]
private def spT15 : List (OrigSpec) := [
  .m1F I J L O, .m1T I J L O, .m2T I J L O, .m1T I J L Q, .m2T I J L Q, .m3T I J L Q, .m1T I J L R, .m1T I J M O,
  .m3T I J M O, .m1T I J M R, .m1T I J O Q, .m3T I J O Q, .m1T I J O R, .m3T I J O R, .m2F I K L M, .m2F I K L O,
  .m1F I K L Q, .m1T I K L R, .m1T I K M O, .m3T I K M O, .m3T I K M R, .m1T I K O Q, .m2T I K O Q, .m3T I K O Q,
  .m1T I K O R, .m3T I K O R, .m2T I K Q R, .m3T I K Q R, .m3T I L M O, .m3T I L M Q, .m1F I L O Q, .m1T I L O Q
]
private def spT16 : List (OrigSpec) := [
  .m2F I L O Q, .m2T I L O Q, .m3F I L O Q, .m3T I L O Q, .m3T I L O R, .m1T I L Q R, .m2T I L Q R, .m3T I L Q R,
  .m2F I O Q R, .m1T J K L M, .m1T J K L O, .m3T J K L O, .m1T J K L Q, .m1T J K L R, .m1F J K M O, .m1F J K M Q,
  .m2F J K M R, .m3F J K M R, .m2F J K M S, .m3F J K M S, .m2F J K M T, .m3F J K M T, .m2T J K O Q, .m1F J K O R,
  .m1T J K O R, .m2T J K O R, .m2F J K Q R, .m3F J K Q T, .m1F J L M Q, .m1F J L O Q, .m2T J L O Q, .m3T J L O Q
]
private def spT17 : List (OrigSpec) := [
  .m2F J L Q R, .m3F J L Q R, .m1T J M O Q, .m2T J M O Q, .m3T J M O Q, .m1T J M O R, .m2F J M O R, .m2T J M O R,
  .m2F J O Q R, .m2T J O R S, .m2T J R S T, .m2F K L M Q, .m2F K L M R, .m2F K L O Q, .m2T K L O Q, .m2F K L O R,
  .m2F K L Q R, .m2F K L Q S, .m2F K L R S, .m1T K M O Q, .m2T K M O Q, .m3T K M O Q, .m1T K M O R, .m2F K M O R,
  .m2T K M O R, .m3T K M O S, .m1F K M Q R, .m2T K M Q R, .m2T K M Q S, .m2T K M R S, .m3F K M R T, .m2F K O Q R
]
private def spT18 : List (OrigSpec) := [
  .m3F K O Q R, .m2F K O Q S, .m2T K O Q S, .m3F K O Q S, .m3T K O Q S, .m2F K O R S, .m2T K O R S, .m3T K O R S,
  .m2T K Q R S, .m2T K Q S T, .m3T K Q S T, .m1T L M O Q, .m1T L M O R, .m2T L M O R, .m3T L M O R, .m1F L O Q R,
  .m2F L O Q R, .m3F L O Q R, .m3T L O Q R, .m2T L O Q S, .m3T L O Q S, .m2F L O R S, .m3F L O R S, .m2T L Q R S,
  .m3T L Q R S, .m3T L Q R T, .m2T L Q S T, .m3T L Q S T, .m1F M O Q R, .m2F M O Q R, .m3F M O Q R, .m1F M O Q S
]
private def spT19 : List (OrigSpec) := [
  .m2F M O Q S, .m3F M O Q S, .m1F M O R S, .m2F M O R S, .m3F M O R S, .m2F M O R T, .m3F M O R T, .m2F M O S T,
  .m1F M Q R S, .m2F M Q R T, .m3F M Q R T, .m3T M Q R T, .m2F M R S T, .m2T M R S T, .m3F M R S T, .m1F O Q R S,
  .m1T O Q R S, .m2F O Q R S, .m3F O Q R S, .m1F O Q R T, .m2F O Q R T, .m3F O Q R T, .m2F O Q S T, .m3F O Q S T,
  .m1T O R S T, .m2F O R S T, .m2T O R S T, .m3F O R S T, .m3T O R S T, .m1F Q R S T, .m2F Q R S T, .m2T Q R S T
]
private def spT20 : List (OrigSpec) := [
  .m3T Q R S T, .k5 A B D E F, .k5 A B D E G, .k5 A B D E I, .k5 A B D E J, .k5 A B D E K, .k5 A B D E L, .k5 A B D E O,
  .k5 A B D E Q, .k5 A B D F G, .k5 A B D F I, .k5 A B D F J, .k5 A B D F L, .k5 A B D G I, .k5 A B D G J, .k5 A B D G K,
  .k5 A B D I L, .k5 A B D J L, .k5 A B D M O, .k5 A B E F I, .k5 A B E F J, .k5 A B E F L, .k5 A B E F Q, .k5 A B E G I,
  .k5 A B E G J, .k5 A B E I K, .k5 A B E I L, .k5 A B E I O, .k5 A B E I Q, .k5 A B E J L, .k5 A B E M O, .k5 A B F G I
]
private def spT21 : List (OrigSpec) := [
  .k5 A B F I L, .k5 A B F I Q, .k5 A B F J L, .k5 A B F L Q, .k5 A B G J L, .k5 A B I K L, .k5 A B I L Q, .k5 A D E F I,
  .k5 A D E F L, .k5 A D E G I, .k5 A D E G O, .k5 A D E I L, .k5 A D E I Q, .k5 A D E J L, .k5 A D E J Q, .k5 A D E K L,
  .k5 A D F G I, .k5 A D F G J, .k5 A D F I L, .k5 A D F I Q, .k5 A D F J L, .k5 A D F J O, .k5 A D F K L, .k5 A D G I L,
  .k5 A D G J L, .k5 A D G J O, .k5 A D G K L, .k5 A D G K O, .k5 A D G M O, .k5 A D I L Q, .k5 A D J K L, .k5 A D J L O
]
private def spT22 : List (OrigSpec) := [
  .k5 A D J L Q, .k5 A D J L R, .k5 A E F G I, .k5 A E F G L, .k5 A E F I L, .k5 A E F I Q, .k5 A E F J L, .k5 A E F K L,
  .k5 A E F L Q, .k5 A E G J L, .k5 A E G K L, .k5 A E I K L, .k5 A E I L O, .k5 A E I L Q, .k5 A E J K L, .k5 A F G I L,
  .k5 A F G J O, .k5 A F G K L, .k5 A F G M O, .k5 A F I K L, .k5 A F I L Q, .k5 A F J K L, .k5 A F L Q R, .k5 A G M O Q,
  .k5 A I J K L, .k5 A I L O R, .k5 B D E F G, .k5 B D E F I, .k5 B D E F J, .k5 B D E F K, .k5 B D E F L, .k5 B D E F M
]
private def spT23 : List (OrigSpec) := [
  .k5 B D E F O, .k5 B D E F Q, .k5 B D E G I, .k5 B D E G J, .k5 B D E G K, .k5 B D E G L, .k5 B D E G O, .k5 B D E I K,
  .k5 B D E I L, .k5 B D E I O, .k5 B D E I Q, .k5 B D E J K, .k5 B D E J L, .k5 B D E J O, .k5 B D E J Q, .k5 B D E J R,
  .k5 B D E K L, .k5 B D E K O, .k5 B D E L O, .k5 B D E L Q, .k5 B D E M O, .k5 B D E M Q, .k5 B D E O Q, .k5 B D E O R,
  .k5 B D F G I, .k5 B D F I L, .k5 B D F I O, .k5 B D F I Q, .k5 B D F J K, .k5 B D F J L, .k5 B D F J O, .k5 B D F J Q
]
private def spT24 : List (OrigSpec) := [
  .k5 B D F K L, .k5 B D F L O, .k5 B D F L Q, .k5 B D F L R, .k5 B D F M O, .k5 B D G I L, .k5 B D G I O, .k5 B D G I Q,
  .k5 B D G J L, .k5 B D G J M, .k5 B D G J O, .k5 B D G J Q, .k5 B D G J R, .k5 B D G J S, .k5 B D G K L, .k5 B D G K O,
  .k5 B D G M O, .k5 B D G M R, .k5 B D G O Q, .k5 B D G O R, .k5 B D I K L, .k5 B D I L O, .k5 B D I L Q, .k5 B D I L R,
  .k5 B D I L T, .k5 B D I O Q, .k5 B D I Q S, .k5 B D J K L, .k5 B D J L O, .k5 B D J L Q, .k5 B D J L R, .k5 B D J L T
]
private def spT25 : List (OrigSpec) := [
  .k5 B D L O Q, .k5 B D L Q S, .k5 B D M O Q, .k5 B D M O R, .k5 B E F G I, .k5 B E F G L, .k5 B E F I L, .k5 B E F I Q,
  .k5 B E F J K, .k5 B E F J L, .k5 B E F J O, .k5 B E F J Q, .k5 B E F K L, .k5 B E F L Q, .k5 B E F L R, .k5 B E F O Q,
  .k5 B E G I L, .k5 B E G J L, .k5 B E G J O, .k5 B E G K L, .k5 B E G K O, .k5 B E G M O, .k5 B E I J K, .k5 B E I K L,
  .k5 B E I L O, .k5 B E I L Q, .k5 B E I L R, .k5 B E I L S, .k5 B E I L T, .k5 B E I O Q, .k5 B E J K L, .k5 B E J L Q
]
private def spT26 : List (OrigSpec) := [
  .k5 B E J L R, .k5 B E J O Q, .k5 B E L O Q, .k5 B F G I L, .k5 B F G I O, .k5 B F G J L, .k5 B F G J O, .k5 B F G K L,
  .k5 B F G M O, .k5 B F I K L, .k5 B F I L O, .k5 B F I L Q, .k5 B F I L R, .k5 B F I L S, .k5 B F I M O, .k5 B F I O Q,
  .k5 B F I Q R, .k5 B F J K L, .k5 B F J L Q, .k5 B F J O Q, .k5 B F L O Q, .k5 B F L O S, .k5 B F L Q R, .k5 B F L Q S,
  .k5 B F L R S, .k5 B G I L Q, .k5 B G J L Q, .k5 B G J M O, .k5 B G J O Q, .k5 B G J R S, .k5 B G M O Q, .k5 B G M O R
]
private def spT27 : List (OrigSpec) := [
  .k5 B G R S T, .k5 B I J K L, .k5 B I J K O, .k5 B I L Q R, .k5 B I L Q T, .k5 B J L O Q, .k5 B J O R S, .k5 B L Q S T,
  .k5 D E F G I, .k5 D E F I L, .k5 D F G I L, .k5 D F G I O, .k5 D F G J L, .k5 D F G J R, .k5 D F G K L, .k5 D F G M O,
  .k5 D F G M R, .k5 D F G O R, .k5 D F I K L, .k5 D F I L Q, .k5 D F J K L, .k5 D F J M O, .k5 D F L O Q, .k5 D F L Q R,
  .k5 D F L Q S, .k5 D F L Q T, .k5 D F M O Q, .k5 D F O Q S, .k5 D G I L Q, .k5 D G I O Q, .k5 D G J L Q, .k5 D G J O Q
]
private def spT28 : List (OrigSpec) := [
  .k5 D G J O R, .k5 D G K L O, .k5 D G K O Q, .k5 D G K O R, .k5 D G L O Q, .k5 D G L O R, .k5 D G M O Q, .k5 D G M O R,
  .k5 D G M O S, .k5 D G M O T, .k5 D G M R S, .k5 D G O Q S, .k5 D G O R S, .k5 D G R S T, .k5 D I J K L, .k5 D I J K Q,
  .k5 D I K O Q, .k5 D I L O Q, .k5 D I L O R, .k5 D I L Q R, .k5 D J K O R, .k5 D M O Q R, .k5 D M O R S, .k5 D M Q R S,
  .k5 D M R S T, .k5 E F G I K, .k5 E F G I L, .k5 E F G I O, .k5 E F G I Q, .k5 E F G I R, .k5 E F G J L, .k5 E F G J O
]
private def spT29 : List (OrigSpec) := [
  .k5 E F G J Q, .k5 E F G J R, .k5 E F G J S, .k5 E F G K L, .k5 E F G K O, .k5 E F G K Q, .k5 E F G M O, .k5 E F G M R,
  .k5 E F G O Q, .k5 E F G O R, .k5 E F I J K, .k5 E F I K L, .k5 E F I K Q, .k5 E F I L O, .k5 E F I L Q, .k5 E F I L R,
  .k5 E F I M O, .k5 E F I O Q, .k5 E F I Q R, .k5 E F I Q S, .k5 E F I R S, .k5 E F J K L, .k5 E F J K Q, .k5 E F J L O,
  .k5 E F J L Q, .k5 E F J L R, .k5 E F J M O, .k5 E F J O Q, .k5 E F K M O, .k5 E F K O Q, .k5 E F K Q R, .k5 E F L M O
]
private def spT30 : List (OrigSpec) := [
  .k5 E F L O Q, .k5 E F L O R, .k5 E F L O S, .k5 E F L Q R, .k5 E F L Q S, .k5 E F L Q T, .k5 E F L R S, .k5 E F O Q S,
  .k5 E F O R S, .k5 E G I L Q, .k5 E G I O Q, .k5 E G J L Q, .k5 E G J M O, .k5 E G J O Q, .k5 E G J S T, .k5 E G K L O,
  .k5 E G K M R, .k5 E G K O R, .k5 E G L O Q, .k5 E G M O Q, .k5 E G M O S, .k5 E G O Q S, .k5 E G Q R S, .k5 E G R S T,
  .k5 E I J K L, .k5 E I J K O, .k5 E I J K Q, .k5 E I J K R, .k5 E I K M O, .k5 E I K O Q, .k5 E I K Q S, .k5 E I L M O
]
private def spT31 : List (OrigSpec) := [
  .k5 E I L O Q, .k5 E I L O R, .k5 E I L O S, .k5 E I L O T, .k5 E I L Q R, .k5 E I L Q S, .k5 E I L Q T, .k5 E I L R S,
  .k5 E I O Q S, .k5 E I O R S, .k5 E I Q R S, .k5 E J K L O, .k5 E J K O Q, .k5 E J K O R, .k5 E J K Q R, .k5 E J K Q S,
  .k5 E J L O Q, .k5 E J L O T, .k5 E J L Q T, .k5 E K O Q S, .k5 E K O Q T, .k5 E K O R S, .k5 E K Q R S, .k5 E L O Q S,
  .k5 E L O Q T, .k5 E L O R S, .k5 E L O S T, .k5 E L Q R S, .k5 E L Q R T, .k5 E L Q S T, .k5 E L R S T, .k5 E M O Q R
]
private def spT32 : List (OrigSpec) := [
  .k5 E M O R S, .k5 E O Q S T, .k5 E Q R S T, .k5 F G I L O, .k5 F G I L Q, .k5 F G I L R, .k5 F G I O Q, .k5 F G J L Q,
  .k5 F G J M O, .k5 F G J O Q, .k5 F G J O R, .k5 F G J S T, .k5 F G K M R, .k5 F G K O Q, .k5 F G K O R, .k5 F G K O S,
  .k5 F G K R S, .k5 F G L O Q, .k5 F G L Q S, .k5 F G M O Q, .k5 F G M O R, .k5 F G M O S, .k5 F G M O T, .k5 F G M R S,
  .k5 F G O Q S, .k5 F G R S T, .k5 F I J K L, .k5 F I J K O, .k5 F I J K Q, .k5 F I J K R, .k5 F I K O Q, .k5 F I K Q R
]
private def spT33 : List (OrigSpec) := [
  .k5 F I L M O, .k5 F I L O Q, .k5 F I L O R, .k5 F I L O S, .k5 F I L O T, .k5 F I L Q R, .k5 F I L Q S, .k5 F I L Q T,
  .k5 F I L R S, .k5 F I L S T, .k5 F I O Q S, .k5 F I O Q T, .k5 F I O R S, .k5 F J K L O, .k5 F J K L Q, .k5 F J K L R,
  .k5 F J K O Q, .k5 F J K Q S, .k5 F J K R S, .k5 F J L O Q, .k5 F J L Q R, .k5 F J L Q S, .k5 F J L Q T, .k5 F J M Q S,
  .k5 F J M R S, .k5 F J O Q S, .k5 F J O R S, .k5 F J Q R S, .k5 F K M S T, .k5 F K O Q S, .k5 F K O R S, .k5 F K Q R S
]
private def spT34 : List (OrigSpec) := [
  .k5 F K R S T, .k5 F L O Q S, .k5 F L O Q T, .k5 F L O R S, .k5 F L O S T, .k5 F L Q R S, .k5 F L Q R T, .k5 F L Q S T,
  .k5 F L R S T, .k5 F M R S T, .k5 F O Q S T, .k5 F Q R S T, .k5 G I J K L, .k5 G K M O Q, .k5 G K O R S, .k5 G L M O R,
  .k5 G L O Q S, .k5 G L O R S, .k5 G L Q R T, .k5 G L Q S T, .k5 G M O Q S, .k5 G M O R S, .k5 G M R S T, .k5 G O Q S T,
  .k5 I J K L M, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R, .k5 I J K L S, .k5 I J K L T, .k5 I J K O Q, .k5 I J K O R
]
private def spT35 : List (OrigSpec) := [
  .k5 I J K O S, .k5 I J K O T, .k5 I J K Q R, .k5 I J K Q S, .k5 I J K R S, .k5 I J K S T, .k5 I J L O Q, .k5 I J L O R,
  .k5 I J L O S, .k5 I J L O T, .k5 I J L Q R, .k5 I J L Q S, .k5 I J L Q T, .k5 I J L R S, .k5 I J L S T, .k5 I J M O Q,
  .k5 I J M O R, .k5 I J M Q S, .k5 I J M R S, .k5 I J O Q S, .k5 I J O Q T, .k5 I J O R S, .k5 I J O S T, .k5 I J Q R S,
  .k5 I J Q R T, .k5 I J Q S T, .k5 I J R S T, .k5 I K M O Q, .k5 I K M Q S, .k5 I K M R S, .k5 I K M S T, .k5 I K O Q S
]
private def spT36 : List (OrigSpec) := [
  .k5 I K O Q T, .k5 I K O R S, .k5 I K O R T, .k5 I K O S T, .k5 I K Q R S, .k5 I K Q R T, .k5 I K Q S T, .k5 I K R S T,
  .k5 I L M O Q, .k5 I L O Q S, .k5 I L O Q T, .k5 I L O R S, .k5 I L O R T, .k5 I L O S T, .k5 I L Q R S, .k5 I L Q R T,
  .k5 I L Q S T, .k5 I L R S T, .k5 I M R S T, .k5 I O Q R S, .k5 I O Q R T, .k5 I O Q S T, .k5 I Q R S T, .k5 J K O R S,
  .k5 J K Q R S, .k5 J L Q R S, .k5 J L Q R T, .k5 J L Q S T, .k5 J M O R S, .k5 J M Q R S, .k5 J M R S T, .k5 J O Q S T
]
private def spT37 : List (OrigSpec) := [
  .k5 J Q R S T, .k5 K M Q R S, .k5 K M Q S T, .k5 K M R S T, .k5 K O Q S T, .k5 K O R S T, .k5 K Q R S T, .k5 L M O Q R,
  .k5 L M O Q S, .k5 L M O R S, .k5 L M Q R S, .k5 L M R S T, .k5 L O Q R S, .k5 L O Q S T, .k5 L O R S T, .k5 L Q R S T,
  .k6 A B D F G M, .k6 A B D F G O, .k6 A B D F G R, .k6 A B D F G S, .k6 A B D F G T, .k6 A B D F J K, .k6 A B D F J M, .k6 A B D F K M,
  .k6 A B D F L M, .k6 A B D F M O, .k6 A B D F M R, .k6 A B D F M S, .k6 A B D F M T, .k6 A B D F O R, .k6 A B D F R S, .k6 A B D F R T
]
private def spT38 : List (OrigSpec) := [
  .k6 A B D F S T, .k6 A B D G J K, .k6 A B D G K M, .k6 A B D G K O, .k6 A B D G K R, .k6 A B D G K T, .k6 A B D G L M, .k6 A B D G M R,
  .k6 A B D G M S, .k6 A B D G M T, .k6 A B D G O R, .k6 A B D G O S, .k6 A B D G Q R, .k6 A B D G Q S, .k6 A B D G Q T, .k6 A B D G R S,
  .k6 A B D G R T, .k6 A B D G S T, .k6 A B D I J M, .k6 A B D J K M, .k6 A B D M O Q, .k6 A B D M O R, .k6 A B D M O S, .k6 A B D M O T,
  .k6 A B D M Q R, .k6 A B D M R S, .k6 A B D M R T, .k6 A B D M S T, .k6 A B D R S T, .k6 A B E F G M, .k6 A B E F G R, .k6 A B E F G S
]
private def spT39 : List (OrigSpec) := [
  .k6 A B E F K M, .k6 A B E F M T, .k6 A B E G K M, .k6 A B E G M R, .k6 A B E G M S, .k6 A B E G M T, .k6 A B E G R S, .k6 A B E J K M,
  .k6 A B E J M R, .k6 A B E M R S, .k6 A B F G J K, .k6 A B F G K M, .k6 A B F G M R, .k6 A B F J K M, .k6 A B F M O Q, .k6 A B F M O R,
  .k6 A B F M R S, .k6 A B F M S T, .k6 A B F R S T, .k6 A B G J K M, .k6 A B G M R S, .k6 A B M O Q R, .k6 A B M O R S, .k6 A B M Q R S,
  .k6 A B M R S T, .k6 A D E F G M, .k6 A D E G K M, .k6 A D E G M R, .k6 A D E G M S, .k6 A D E G M T, .k6 A D E I J M, .k6 A D E I K M
]
private def spT40 : List (OrigSpec) := [
  .k6 A D E J K M, .k6 A D E K M R, .k6 A D E M O R, .k6 A D E M O S, .k6 A D E M O T, .k6 A D E M R S, .k6 A D E M R T, .k6 A D F G K M,
  .k6 A D F G M R, .k6 A D F G M S, .k6 A D F G M T, .k6 A D F G O R, .k6 A D F G R T, .k6 A D F G S T, .k6 A D F K M R, .k6 A D F K M T,
  .k6 A D F M O Q, .k6 A D F M O R, .k6 A D F M Q R, .k6 A D F M R S, .k6 A D F O Q R, .k6 A D F R S T, .k6 A D G I J M, .k6 A D G J K M,
  .k6 A D G J K O, .k6 A D G J O R, .k6 A D G K M R, .k6 A D G K M S, .k6 A D G K M T, .k6 A D G K O R, .k6 A D G M R S, .k6 A D G M R T
]
private def spT41 : List (OrigSpec) := [
  .k6 A D G M S T, .k6 A D G O Q R, .k6 A D G R S T, .k6 A D J K M R, .k6 A D J K M S, .k6 A D J K M T, .k6 A D J M S T, .k6 A D K R S T,
  .k6 A D M O Q R, .k6 A D M O R S, .k6 A D M O R T, .k6 A D M O S T, .k6 A D M R S T, .k6 A E F G K M, .k6 A E F G M R, .k6 A E F G M S,
  .k6 A E F G M T, .k6 A E F G R T, .k6 A E F G S T, .k6 A E F J M R, .k6 A E F J M T, .k6 A E F M R S, .k6 A E F R S T, .k6 A E G J K M,
  .k6 A E G K M T, .k6 A E G M R S, .k6 A E G M R T, .k6 A E G M S T, .k6 A E G R S T, .k6 A E K O Q S, .k6 A E M O Q R, .k6 A E M O R S
]
private def spT42 : List (OrigSpec) := [
  .k6 A E M Q R S, .k6 A E M R S T, .k6 A F G J K M, .k6 A F G J K O, .k6 A F G K M R, .k6 A F G K M S, .k6 A F G K M T, .k6 A F G K O R,
  .k6 A F G M R S, .k6 A F G M R T, .k6 A F G M S T, .k6 A F G R S T, .k6 A F M O Q R, .k6 A F M O R S, .k6 A F M O R T, .k6 A F M O S T,
  .k6 A F M R S T, .k6 A G J K M R, .k6 A G J K M S, .k6 A G J K M T, .k6 A G J K O R, .k6 A G J K Q R, .k6 A G J K R S, .k6 A G J M O Q,
  .k6 A G J M R S, .k6 A G J M R T, .k6 A G J M S T, .k6 A G J O Q R, .k6 A G J Q R T, .k6 A G K O Q R, .k6 A G M R S T, .k6 A I J Q R T
]
private def spT43 : List (OrigSpec) := [
  .k6 A J M R S T, .k6 A K O Q R T, .k6 A M O Q R S, .k6 A M O Q R T, .k6 A M O Q S T, .k6 A M O R S T, .k6 B D F G J K, .k6 B D F G K M,
  .k6 B D F G M R, .k6 B D F G M S, .k6 B D F G M T, .k6 B D F G R T, .k6 B D F I K M, .k6 B D F J K M, .k6 B D F J L M, .k6 B D F J O R,
  .k6 B D F M O R, .k6 B D F R S T, .k6 B D G J K M, .k6 B D G J K O, .k6 B D G K M R, .k6 B D G K M S, .k6 B D G K M T, .k6 B D G K R S,
  .k6 B D G M Q R, .k6 B D G M Q T, .k6 B D G M R S, .k6 B D G M R T, .k6 B D G M S T, .k6 B D G O Q R, .k6 B D G O S T, .k6 B D G R S T
]
private def spT44 : List (OrigSpec) := [
  .k6 B D I J M R, .k6 B D I J M T, .k6 B D I J Q R, .k6 B D I K M S, .k6 B D J K M R, .k6 B D J K M S, .k6 B D J K M T, .k6 B D J K O R,
  .k6 B D J K Q R, .k6 B D J K R S, .k6 B D J M R S, .k6 B D J M S T, .k6 B D J O Q R, .k6 B D J O R S, .k6 B D M O Q R, .k6 B D M O R S,
  .k6 B D M O R T, .k6 B D M O S T, .k6 B D M Q R S, .k6 B D M Q S T, .k6 B D M R S T, .k6 B E F G J K, .k6 B E F G K M, .k6 B E F G M R,
  .k6 B E F G M T, .k6 B E F G R S, .k6 B E F I J M, .k6 B E F I K O, .k6 B E F J K M, .k6 B E F M R T, .k6 B E G J K M, .k6 B E G K M T
]
private def spT45 : List (OrigSpec) := [
  .k6 B E G L Q R, .k6 B E G M R S, .k6 B E I J M R, .k6 B E I J M S, .k6 B E I J Q R, .k6 B E I L O R, .k6 B E J K M R, .k6 B E M O Q R,
  .k6 B F G J K M, .k6 B F G K M T, .k6 B F J K M R, .k6 B F J K M T, .k6 B F J K O R, .k6 B F J K Q R, .k6 B F J O Q R, .k6 B G J K M R,
  .k6 B G J K M T, .k6 B G J K O R, .k6 B G J K R S, .k6 B G J M R S, .k6 B G K L Q R, .k6 B G M R S T, .k6 B K M R S T, .k6 B K O Q R T,
  .k6 B M O Q R S, .k6 B M O Q R T, .k6 B M O Q S T, .k6 B M O R S T, .k6 D E F G J K, .k6 D E F G K M, .k6 D E F G L M, .k6 D E F G M R
]
private def spT46 : List (OrigSpec) := [
  .k6 D E F G M S, .k6 D E F G M T, .k6 D E F G O R, .k6 D E F G R S, .k6 D E F G R T, .k6 D E F G S T, .k6 D E F I J M, .k6 D E F I J O,
  .k6 D E F I J R, .k6 D E F I L O, .k6 D E F J K M, .k6 D E F J K O, .k6 D E F J L M, .k6 D E F J M R, .k6 D E F J M S, .k6 D E F J M T,
  .k6 D E F K M R, .k6 D E F K M S, .k6 D E F M O T, .k6 D E F M R S, .k6 D E F M R T, .k6 D E G I J M, .k6 D E G I K M, .k6 D E G J K M,
  .k6 D E G K M R, .k6 D E G K M S, .k6 D E G K M T, .k6 D E G K O R, .k6 D E G K R S, .k6 D E G M Q R, .k6 D E G M R S, .k6 D E G M R T
]
private def spT47 : List (OrigSpec) := [
  .k6 D E G M S T, .k6 D E G O Q R, .k6 D E G Q R T, .k6 D E G R S T, .k6 D E I J M R, .k6 D E I J M S, .k6 D E I J M T, .k6 D E I J O R,
  .k6 D E I J Q R, .k6 D E I L M R, .k6 D E I L O R, .k6 D E I L Q R, .k6 D E J K M R, .k6 D E J K M S, .k6 D E J K M T, .k6 D E J K O R,
  .k6 D E J K O S, .k6 D E J K Q R, .k6 D E J K R S, .k6 D E J L M R, .k6 D E J L Q R, .k6 D E J M R S, .k6 D E J M R T, .k6 D E J O Q R,
  .k6 D E K O Q R, .k6 D E L O Q R, .k6 D E M O Q R, .k6 D E M O R S, .k6 D E M O R T, .k6 D E M O S T, .k6 D E M Q R S, .k6 D E M Q R T
]
private def spT48 : List (OrigSpec) := [
  .k6 D E M Q S T, .k6 D E M R S T, .k6 D E O Q S T, .k6 D E O R S T, .k6 D F G J K M, .k6 D F G J K O, .k6 D F G J O R, .k6 D F G K M R,
  .k6 D F G K M S, .k6 D F G K M T, .k6 D F G K O Q, .k6 D F G K O R, .k6 D F G K R S, .k6 D F G L Q R, .k6 D F G M R S, .k6 D F G M R T,
  .k6 D F G M S T, .k6 D F G O Q R, .k6 D F G O R S, .k6 D F G Q R S, .k6 D F G Q R T, .k6 D F G Q S T, .k6 D F G R S T, .k6 D F I J M S,
  .k6 D F I K M R, .k6 D F I K O R, .k6 D F I K Q R, .k6 D F I L O R, .k6 D F I O Q R, .k6 D F J K M R, .k6 D F J K M S, .k6 D F J K M T
]
private def spT49 : List (OrigSpec) := [
  .k6 D F J K O R, .k6 D F J K O S, .k6 D F J K Q R, .k6 D F J K R S, .k6 D F J L O R, .k6 D F J L Q R, .k6 D F J O Q R, .k6 D F J R S T,
  .k6 D F K O Q R, .k6 D F K O R S, .k6 D F K R S T, .k6 D F M O Q R, .k6 D F M O R S, .k6 D F M O R T, .k6 D F M O S T, .k6 D F M Q S T,
  .k6 D F M R S T, .k6 D F O Q R S, .k6 D F O R S T, .k6 D G J K M O, .k6 D G J K M Q, .k6 D G J K M R, .k6 D G J K M S, .k6 D G J K M T,
  .k6 D G J K O R, .k6 D G J K O S, .k6 D G J K Q R, .k6 D G J K R S, .k6 D G J L O R, .k6 D G J L O S, .k6 D G J L Q R, .k6 D G J L R S
]
private def spT50 : List (OrigSpec) := [
  .k6 D G J M O Q, .k6 D G J M O R, .k6 D G J M R S, .k6 D G J M R T, .k6 D G J M S T, .k6 D G J O Q R, .k6 D G K L Q R, .k6 D G K L R S,
  .k6 D G K M Q R, .k6 D G K M S T, .k6 D G K O Q R, .k6 D G K O R S, .k6 D G K O R T, .k6 D G K Q R S, .k6 D G K Q S T, .k6 D G K R S T,
  .k6 D G M Q S T, .k6 D G M R S T, .k6 D G O Q R S, .k6 D G O Q R T, .k6 D G O Q S T, .k6 D G O R S T, .k6 D I K Q S T, .k6 D I L O Q R,
  .k6 D I L Q R S, .k6 D J K M Q R, .k6 D J K M R S, .k6 D J K M R T, .k6 D J K M S T, .k6 D J K O Q R, .k6 D J K O R S, .k6 D J K Q R T
]
private def spT51 : List (OrigSpec) := [
  .k6 D J K R S T, .k6 D J L Q R S, .k6 D J M O Q R, .k6 D J M R S T, .k6 D K O Q R S, .k6 D K O Q R T, .k6 D M O Q R S, .k6 D M O Q R T,
  .k6 D M O Q S T, .k6 D M O R S T, .k6 E F G J K M, .k6 E F G M R S, .k6 E F G M R T, .k6 E F I J M R, .k6 E F I J M T, .k6 E F I K M R,
  .k6 E F I K M S, .k6 E F I L M R, .k6 E F I L Q R, .k6 E F I O Q R, .k6 E F J K M R, .k6 E F J K Q R, .k6 E F J L O R, .k6 E F J M R S,
  .k6 E F K L Q R, .k6 E F K M S T, .k6 E F L O Q R, .k6 E F M O R T, .k6 E F O Q R S, .k6 E F O Q S T, .k6 E G J K M O, .k6 E G J K M Q
]
private def spT52 : List (OrigSpec) := [
  .k6 E G J K M R, .k6 E G J K M S, .k6 E G J K M T, .k6 E G J K O R, .k6 E G J K Q R, .k6 E G J K R S, .k6 E G J L O R, .k6 E G J L Q R,
  .k6 E G J M R S, .k6 E G J O Q R, .k6 E G J Q R T, .k6 E G K L Q R, .k6 E G K O Q R, .k6 E I L O Q R, .k6 E J K M S T, .k6 E K L O Q R,
  .k6 E K L Q R T, .k6 E K O Q R T, .k6 E K O R S T, .k6 E M O Q R S, .k6 E M O Q R T, .k6 E M O Q S T, .k6 E M O R S T, .k6 F G J K M O,
  .k6 F G J K M Q, .k6 F G J K M R, .k6 F G J K M S, .k6 F G J K M T, .k6 F G J K O R, .k6 F G J K O S, .k6 F G J K O T, .k6 F G J K Q R
]
private def spT53 : List (OrigSpec) := [
  .k6 F G J K R S, .k6 F G J L O R, .k6 F G J L Q R, .k6 F G J L Q S, .k6 F G J M O R, .k6 F G J M R S, .k6 F G J M R T, .k6 F G J O Q R,
  .k6 F G J O R T, .k6 F G K L Q R, .k6 F G K O Q R, .k6 F G K Q S T, .k6 F G K R S T, .k6 F G M Q S T, .k6 F G M R S T, .k6 F G O Q R S,
  .k6 F G O Q R T, .k6 F G O Q S T, .k6 F G O R S T, .k6 F I K O R T, .k6 F I L O Q R, .k6 F I L O R T, .k6 F I L Q R T, .k6 F I L Q S T,
  .k6 F J K M Q S, .k6 F J K R S T, .k6 F J L O Q R, .k6 F J M R S T, .k6 F K L O Q R, .k6 F K L Q R T, .k6 F K O Q R S, .k6 F K O Q R T
]
private def spT54 : List (OrigSpec) := [
  .k6 F K O Q S T, .k6 F K O R S T, .k6 F L O R S T, .k6 F M O Q R S, .k6 F M O Q R T, .k6 F M O Q S T, .k6 F M O R S T, .k6 G I K O Q R,
  .k6 G I K Q S T, .k6 G I L O Q R, .k6 G I L O R T, .k6 G I L Q R S, .k6 G I L Q R T, .k6 G I L Q S T, .k6 G I L R S T, .k6 G I M O Q R,
  .k6 G I O Q R S, .k6 G I O Q R T, .k6 G I O Q S T, .k6 G J K M O Q, .k6 G J K M O S, .k6 G J K M Q R, .k6 G J K M R S, .k6 G J K M R T,
  .k6 G J K M S T, .k6 G J K O Q R, .k6 G J K O Q S, .k6 G J K O R S, .k6 G J K O R T, .k6 G J K O S T, .k6 G J K Q R S, .k6 G J K Q R T
]
private def spT55 : List (OrigSpec) := [
  .k6 G J K Q S T, .k6 G J K R S T, .k6 G J L O Q R, .k6 G J L O R S, .k6 G J L O R T, .k6 G J L Q R S, .k6 G J L Q R T, .k6 G J M O Q R,
  .k6 G J M O R S, .k6 G J M O R T, .k6 G J M O S T, .k6 G J M Q S T, .k6 G J M R S T, .k6 G J O Q R S, .k6 G J O Q R T, .k6 G J O Q S T,
  .k6 G J O R S T, .k6 G K L O Q R, .k6 G K L Q R S, .k6 G K L Q R T, .k6 G K L Q S T, .k6 G K L R S T, .k6 G K O Q R S, .k6 G K O Q R T,
  .k6 G K O Q S T, .k6 G K O R S T, .k6 I L O Q R S, .k6 I L O Q R T, .k6 I L O R S T, .k6 J L O Q R T, .k6 J M O R S T, .k6 K L O Q R S
]
private def spT56 : List (OrigSpec) := [
  .k6 K L O Q R T, .k6 K L O Q S T, .k6 K L O R S T, .k6 K M O R S T, .k6 K O Q R S T, .k6 M O Q R S T, .j44 A G B D E F, .j44 A G D E B F,
  .j44 A G E F B D, .j35 A G D B E F, .j44 A I D G B E, .j44 A I F G B D, .j44 A J B D E F, .j44 A J B D E I, .j44 A J B D F I, .j44 A J B E F I,
  .j44 A J B F E I, .j44 A J B G E F, .j44 A J B G E I, .j44 A J B G F I, .j44 A J D E B F, .j44 A J D E B I, .j44 A J D F B E, .j44 A J D F B I,
  .j44 A J D F E I, .j44 A J D G B E, .j44 A J D G B F, .j44 A J D G B I, .j44 A J D G E F, .j44 A J D G F I, .j44 A J E F B I, .j44 A J E G B F
]
private def spT57 : List (OrigSpec) := [
  .j44 A J E G F I, .j44 A J F G B D, .j44 A J F G B E, .j44 A J F G E I, .j35 A J D B E I, .j35 A J D E F I, .j35 A J G B D F, .j35 A J G B D G,
  .j35 A J G B D I, .j35 A J G B E F, .j35 A J G B E I, .j35 A J G B F I, .j35 A J G D E I, .j35 A J G E F I, .j44 A K B G D F, .j44 A L D G B E,
  .j44 A L F G B D, .j44 A L F J B D, .j44 A L G J B D, .j44 A L G J B E, .j44 A M B D E F, .j44 A M B D F G, .j44 A M B D I J, .j44 A M B D I K,
  .j35 A M B B D F, .j35 A M B B D G, .j35 A M B D F G, .j35 A M B D G K, .j35 A M B E F G, .j35 A M B E F J, .j35 A M D B D G, .j35 A M D B E F
]
private def spT58 : List (OrigSpec) := [
  .j35 A M D B E G, .j35 A M D B F G, .j35 A M D B G K, .j35 A M D E F G, .j35 A M D E F K, .j35 A M D E G K, .j35 A M D F G K, .j35 A M D G J K,
  .j35 A M E B D G, .j35 A M E D F G, .j35 A M E D G K, .j35 A M E G J K, .j35 A M F B D F, .j35 A M F B D G, .j35 A M F D E G, .j35 A M F D G K,
  .j35 A M F G J K, .j35 A M G B D F, .j35 A M G F J K, .j35 A M G G J K, .j44 A O D G E F, .j44 A O G J E F, .j44 A O G M F I, .j35 A O M B D F,
  .j35 A O M B D G, .j35 A O M B E F, .j35 A O M B E G, .j35 A O M B E J, .j35 A O M B F G, .j35 A O M D E G, .j35 A O M D F G, .j35 A O M D G K
]
private def spT59 : List (OrigSpec) := [
  .j35 A O M D J K, .j35 A O M F G K, .j35 A O M F I K, .j35 A O M G J K, .j35 A O M G J L, .j44 A Q M O I J, .j44 B G D E E F, .j44 B I D G E F,
  .j44 B I F G D F, .j44 B I F G E F, .j44 B J D E F I, .j44 B J D F E I, .j44 B J D G E F, .j44 B J D G E I, .j44 B J D G F I, .j44 B J E G F I,
  .j44 B J F G E I, .j35 B J D D F I, .j35 B J D E F I, .j35 B J G D F I, .j35 B J G E F I, .j44 B L D E E G, .j44 B L D F E I, .j44 B L D G E F,
  .j44 B L D J E F, .j44 B L D J E I, .j44 B L D J F I, .j44 B L F J E I, .j44 B L G J E F, .j44 B L G J E I, .j44 B L G J F I, .j44 B L G K E I
]
private def spT60 : List (OrigSpec) := [
  .j44 B L J K F I, .j44 B M D E F G, .j44 B M D E F J, .j44 B M D E G I, .j44 B M D E I J, .j44 B M D E I K, .j44 B M D E J K, .j44 B M D E J L,
  .j44 B M D F E G, .j35 B M D D F G, .j35 B M D E F G, .j35 B M D E F J, .j35 B M D E F K, .j35 B M D E G K, .j35 B M D E I J, .j35 B M D E I K,
  .j35 B M D E I L, .j35 B M D E J K, .j35 B M D E J L, .j35 B M D F G K, .j35 B M D F I J, .j35 B M D F I K, .j35 B M D F J K, .j35 B M D G J K,
  .j35 B M F D G K, .j35 B M F D J K, .j35 B M G D I K, .j35 B M G D J K, .j44 B O D E D G, .j44 B O D F E J, .j44 B O D F I J, .j44 B O D F I K
]
private def spT61 : List (OrigSpec) := [
  .j44 B O D G E I, .j44 B O D G I J, .j44 B O D G I K, .j44 B O D J F I, .j44 B O D M E F, .j44 B O D M E G, .j44 B O D M E I, .j44 B O D M F L,
  .j44 B O D M I J, .j44 B O D M I K, .j44 B O D M I L, .j44 B O D M J K, .j44 B O E G F J, .j44 B O E G I J, .j44 B O E G I K, .j44 B O E J F I,
  .j44 B O F G I J, .j44 B O G J E I, .j44 B O G J F I, .j44 B O G K E I, .j44 B O G K F I, .j44 B O G M E F, .j44 B O J K E G, .j35 B O M D F G,
  .j35 B O M D F I, .j35 B O M D F L, .j35 B O M D G K, .j35 B O M D J K, .j35 B O M D J L, .j35 B O M E F G, .j35 B O M E F J, .j35 B O M E F L
]
private def spT62 : List (OrigSpec) := [
  .j35 B O M E G K, .j35 B O M E I J, .j35 B O M G K L, .j44 B R D E L Q, .j44 B R G M I J, .j35 B R D E F G, .j35 B R D E F M, .j35 B R D E G M,
  .j35 B R D E G O, .j35 B R D E J O, .j35 B R D I J M, .j35 B R D I K Q, .j35 B R F D J O, .j35 B R M D G K, .j35 B R M D J O, .j35 B R M E G O,
  .j44 D I F G E F, .j44 D J F G E I, .j35 D J F E F I, .j35 D J G E F I, .j35 D J G E G I, .j44 D K F G E I, .j44 D L F G G I, .j44 D L F J E F,
  .j44 D L F J E I, .j44 D L F K E I, .j44 D L G J E F, .j44 D L G J E G, .j44 D L G J E I, .j44 D L G J F I, .j44 D L G K E F, .j44 D L G K E G
]
private def spT63 : List (OrigSpec) := [
  .j44 D L G K E I, .j44 D L G K F G, .j44 D L G K F I, .j44 D L J K E F, .j44 D L J K E I, .j35 D L E E F G, .j44 D M F J J K, .j35 D M E F G K,
  .j35 D M E F I K, .j35 D M E F J K, .j35 D M E G I K, .j35 D M E G J K, .j35 D M F E F K, .j35 D M F E G K, .j35 D M F E I J, .j35 D M F E I L,
  .j35 D M F E J K, .j35 D M F G J K, .j35 D M G E F G, .j35 D M G E F J, .j35 D M G E F K, .j35 D M G E G K, .j35 D M G E I J, .j35 D M G E I K,
  .j35 D M G E I L, .j35 D M G E J K, .j35 D M G F G K, .j35 D M G F I J, .j35 D M G F I K, .j35 D M G F J K, .j35 D M G G J K, .j44 D O F G G K
]
private def spT64 : List (OrigSpec) := [
  .j44 D O F G J K, .j44 D O F G J L, .j44 D O F J E L, .j44 D O F K E I, .j44 D O F K I L, .j44 D O F K J L, .j44 D O F M E F, .j44 D O F M E K,
  .j44 D O F M E L, .j44 D O F M G K, .j44 D O F M I L, .j44 D O F M J K, .j44 D O F M J L, .j44 D O G I F L, .j44 D O G J E F, .j44 D O G J E I,
  .j44 D O G J E K, .j44 D O G J E L, .j44 D O G J F I, .j44 D O G J F L, .j44 D O G K E I, .j44 D O G K E L, .j44 D O G K F I, .j44 D O G K F L,
  .j44 D O G K I L, .j44 D O G K J L, .j44 D O G M E F, .j44 D O G M E G, .j44 D O G M E I, .j44 D O G M E K, .j44 D O G M E L, .j44 D O G M F I
]
private def spT65 : List (OrigSpec) := [
  .j44 D O G M F K, .j44 D O G M F L, .j44 D O G M I J, .j44 D O G M I K, .j44 D O G M I L, .j44 D O G M J K, .j44 D O G M J L, .j44 D O J K E L,
  .j44 D O J K F I, .j44 D O J M E L, .j44 D O J M F K, .j35 D O F E I J, .j35 D O F E I K, .j35 D O F E J K, .j35 D O F G J L, .j35 D O G E F J,
  .j35 D O G E F K, .j35 D O G E I J, .j35 D O G E I K, .j35 D O G E J K, .j35 D O G F I J, .j35 D O G F I K, .j35 D O G F J K, .j35 D O G G J K,
  .j35 D O M E F G, .j35 D O M E F J, .j35 D O M E F K, .j35 D O M E F L, .j35 D O M E G K, .j35 D O M E G L, .j35 D O M E I J, .j35 D O M E I K
]
private def spT66 : List (OrigSpec) := [
  .j35 D O M E I L, .j35 D O M E J K, .j35 D O M E J L, .j35 D O M F G K, .j35 D O M F G L, .j35 D O M F I J, .j35 D O M F I K, .j35 D O M F I L,
  .j35 D O M F J K, .j35 D O M F J L, .j35 D O M G I J, .j35 D O M G I L, .j35 D O M G J K, .j35 D O M G J L, .j35 D O M G K L, .j44 D Q F I E I,
  .j44 D Q F M J L, .j44 D Q F O J K, .j44 D Q F O J L, .j44 D Q G I E L, .j44 D Q G J E L, .j44 D Q G J F I, .j44 D Q G J F L, .j44 D Q G K E L,
  .j44 D Q G K F I, .j44 D Q G K F L, .j44 D Q G M E L, .j44 D Q G M F I, .j44 D Q G M F L, .j44 D Q G M I L, .j44 D Q G M J L, .j44 D Q G O E G
]
private def spT67 : List (OrigSpec) := [
  .j44 D Q G O E I, .j44 D Q G O E K, .j44 D Q G O E L, .j44 D Q G O F I, .j44 D Q G O F K, .j44 D Q G O F L, .j44 D Q G O I J, .j44 D Q G O I K,
  .j44 D Q G O I L, .j44 D Q G O J L, .j44 D Q J K E F, .j44 D Q J K E J, .j44 D Q J K E L, .j44 D Q J K E O, .j44 D Q J O E L, .j44 D Q M O E I,
  .j44 D Q M O E L, .j44 D Q M O E M, .j44 D Q M O F L, .j35 D Q G E F L, .j35 D Q G E G L, .j35 D Q M E G L, .j35 D Q M E I J, .j35 D Q M E I L,
  .j35 D Q M E M O, .j35 D Q M F G M, .j35 D Q M F I J, .j35 D Q M F I K, .j35 D Q M F I L, .j35 D Q M G J K, .j35 D Q M J K M, .j44 D R F G G M
]
private def spT68 : List (OrigSpec) := [
  .j44 D R F J E Q, .j44 D R F K I O, .j44 D R F K L O, .j44 D R F M I O, .j44 D R F M L O, .j44 D R F O E F, .j44 D R F O J L, .j44 D R G J E Q,
  .j44 D R G K I O, .j44 D R G K L O, .j44 D R G M E Q, .j44 D R G M I L, .j44 D R G M I O, .j44 D R G M L O, .j44 D R G O E G, .j44 D R G O E M,
  .j44 D R G O F I, .j44 D R G O F L, .j44 D R G O I L, .j44 D R G O I Q, .j44 D R G O J L, .j44 D R G O L Q, .j44 D R I K E Q, .j44 D R J K E L,
  .j44 D R J K E Q, .j44 D R J L E Q, .j44 D R K M E Q, .j44 D R M O E M, .j44 D R M O F I, .j35 D R F E G M, .j35 D R F E G O, .j35 D R F E J O
]
private def spT69 : List (OrigSpec) := [
  .j35 D R F G K M, .j35 D R F G O Q, .j35 D R F I J Q, .j35 D R F J K M, .j35 D R F J K O, .j35 D R F J K Q, .j35 D R F J L O, .j35 D R F J O Q,
  .j35 D R F M O Q, .j35 D R G E F K, .j35 D R G E F Q, .j35 D R G E G K, .j35 D R G E I J, .j35 D R G E I K, .j35 D R G E K M, .j35 D R G E L Q,
  .j35 D R G E O Q, .j35 D R G F G M, .j35 D R G F I M, .j35 D R G F I Q, .j35 D R G F K M, .j35 D R G F L M, .j35 D R G F L Q, .j35 D R G I K M,
  .j35 D R G I L M, .j35 D R G I L Q, .j35 D R G J K M, .j35 D R K G I O, .j35 D R M E F G, .j35 D R M E F J, .j35 D R M E F O, .j35 D R M E F Q
]
private def spT70 : List (OrigSpec) := [
  .j35 D R M E G O, .j35 D R M E G Q, .j35 D R M E I J, .j35 D R M E J O, .j35 D R M E J Q, .j35 D R M E L Q, .j35 D R M E M O, .j35 D R M F G K,
  .j35 D R M F G O, .j35 D R M F G Q, .j35 D R M F I J, .j35 D R M F I K, .j35 D R M F I L, .j35 D R M F I O, .j35 D R M F J K, .j35 D R M F J O,
  .j35 D R M F L Q, .j35 D R M F O Q, .j35 D R M G I K, .j35 D R M G I O, .j35 D R M G J K, .j35 D R M G J O, .j35 D R M G K O, .j35 D R M G L O,
  .j35 D R M G O Q, .j35 D R M I O Q, .j35 D R M J K O, .j35 D R M J K Q, .j35 D R M J L Q, .j35 D R M J O Q, .j35 D S F E K M, .j35 D S F G K R
]
private def spT71 : List (OrigSpec) := [
  .j35 D S F G M R, .j35 D S F I K O, .j35 D S F J K M, .j35 D S F J K R, .j35 D S G E I J, .j35 D S G F K R, .j35 D S G I K R, .j35 D S M E G R,
  .j35 D S M E M R, .j35 D S M F G Q, .j35 D S M F G R, .j35 D S M F J R, .j35 D S M F K R, .j35 D S M G J R, .j35 D S M G K R, .j35 D S M G O R,
  .j35 D S M J O Q, .j35 D S R E M O, .j35 D S R F G Q, .j35 D S R F K Q, .j35 D S R G K Q, .j35 D S R M O Q, .j35 D T F J K M, .j44 E L G J F I,
  .j44 E L G K F I, .j44 E L J K F I, .j44 E M G J F G, .j35 E M G F I J, .j35 E M G F I K, .j35 E M G F I L, .j44 E O F G I J, .j44 E O F G I K
]
private def spT72 : List (OrigSpec) := [
  .j44 E O F G I L, .j44 E O F G J L, .j44 E O F K I L, .j44 E O F K J L, .j44 E O F M I J, .j44 E O F M I K, .j44 E O F M I L, .j44 E O F M J K,
  .j44 E O F M J L, .j44 E O F M K L, .j44 E O G I F L, .j44 E O G I J L, .j44 E O G J F I, .j44 E O G J F L, .j44 E O G J I L, .j44 E O G K F I,
  .j44 E O G K F L, .j44 E O G K I L, .j44 E O G K J L, .j44 E O G M F I, .j44 E O G M F K, .j44 E O G M F L, .j44 E O G M I J, .j44 E O G M I K,
  .j44 E O G M I L, .j44 E O G M J K, .j44 E O G M J L, .j44 E O G M K L, .j44 E O J K F I, .j44 E O J K F L, .j44 E O J K I L, .j44 E O J M F L
]
private def spT73 : List (OrigSpec) := [
  .j44 E O K M I L, .j35 E O G F I K, .j35 E O G F I L, .j35 E O J F I L, .j35 E O K F I L, .j35 E O M F I J, .j35 E O M F I K, .j35 E O M F I L,
  .j35 E O M F J K, .j35 E O M F J L, .j35 E O M G I L, .j35 E O M G J K, .j35 E O M G J L, .j35 E O M G K L, .j44 E Q F G I K, .j44 E Q F G I L,
  .j44 E Q F G J L, .j44 E Q F K I L, .j44 E Q F K I O, .j44 E Q F M I L, .j44 E Q F O I L, .j44 E Q F O J K, .j44 E Q G J F L, .j44 E Q G J I L,
  .j44 E Q G J J L, .j44 E Q G K F L, .j44 E Q G K I L, .j44 E Q G K I O, .j44 E Q G M I L, .j44 E Q G M J O, .j44 E Q G O F I, .j44 E Q G O F L
]
private def spT74 : List (OrigSpec) := [
  .j44 E Q G O I L, .j44 E Q G O J L, .j44 E Q J K F L, .j44 E Q J K F O, .j44 E Q J K I L, .j44 E Q J K I O, .j44 E Q J L F I, .j44 E Q J O F I,
  .j44 E Q J O F L, .j44 E Q J O I L, .j44 E Q K M I L, .j44 E Q K M I O, .j44 E Q K O F L, .j44 E Q K O I L, .j44 E Q M O F L, .j44 E Q M O I L,
  .j44 E Q M O J L, .j35 E Q G F I K, .j35 E Q G F I L, .j35 E Q M F I J, .j35 E Q M F I K, .j35 E Q M F I L, .j35 E Q M G J K, .j44 E R F G I L,
  .j44 E R F G I Q, .j44 E R F J I Q, .j44 E R F K I Q, .j44 E R F M I O, .j44 E R F M J O, .j44 E R G J F Q, .j44 E R G J I Q, .j44 E R G K I O
]
private def spT75 : List (OrigSpec) := [
  .j44 E R G K I Q, .j44 E R G K J Q, .j44 E R G K L O, .j44 E R G M I O, .j44 E R G M I Q, .j44 E R G M L O, .j44 E R G M L Q, .j44 E R G O F L,
  .j44 E R G O I L, .j44 E R G O J L, .j44 E R I K F Q, .j44 E R I L F Q, .j44 E R I O F Q, .j44 E R J K F Q, .j44 E R J K I Q, .j35 E R F I O Q,
  .j35 E R G F I K, .j35 E R G F I M, .j35 E R G F I Q, .j35 E R G F O Q, .j35 E R G J K M, .j35 E R G L O Q, .j35 E R J G O Q, .j35 E R M F I J,
  .j35 E R M F I K, .j35 E R M F I Q, .j35 E R M F J O, .j35 E R M F L Q, .j35 E R M G I O, .j35 E R M G J K, .j35 E R M G J L, .j35 E R M G J O
]
private def spT76 : List (OrigSpec) := [
  .j35 E R M G L O, .j35 E R M G O Q, .j35 E R M I L Q, .j35 E R M J K M, .j35 E R M J K O, .j35 E R M J L Q, .j35 E R M J O Q, .j35 E R M K L Q,
  .j35 E R M K O Q, .j44 E S G J J R, .j44 E S M O J L, .j44 E T Q R F G, .j44 F L J K G J, .j35 F M G G J K, .j35 F M K G J K, .j44 F O G I I L,
  .j44 F O G I J K, .j44 F O G J I L, .j44 F O G K I L, .j44 F O G K J L, .j44 F O G K K L, .j44 F O G M I J, .j44 F O G M I K, .j44 F O G M I L,
  .j44 F O G M J K, .j44 F O G M J L, .j44 F O G M K L, .j44 F O J M I K, .j44 F O J M I L, .j35 F O M G J K, .j35 F O M G J L, .j35 F O M G K L
]
private def spT77 : List (OrigSpec) := [
  .j44 F Q G K I L, .j44 F Q G K J L, .j44 F Q G K J O, .j44 F Q G M I K, .j44 F Q G M I L, .j44 F Q G M J K, .j44 F Q G M J O, .j44 F Q G M L O,
  .j44 F Q G O I J, .j44 F Q G O I K, .j44 F Q G O I L, .j44 F Q G O J K, .j44 F Q G O J L, .j44 F Q G O K L, .j44 F Q J K I L, .j44 F Q J K I O,
  .j44 F Q J M I L, .j44 F Q J M I O, .j44 F Q J O I K, .j44 F Q J O I L, .j44 F Q K M I L, .j44 F Q K M I O, .j44 F Q K M L O, .j44 F Q K O I L,
  .j44 F Q M O I L, .j35 F Q M G J K, .j35 F Q O G J K, .j44 F R G J I Q, .j44 F R G J L O, .j44 F R G J L Q, .j44 F R G K I O, .j44 F R G K I Q
]
private def spT78 : List (OrigSpec) := [
  .j44 F R G K J Q, .j44 F R G K L O, .j44 F R G K L Q, .j44 F R G M I J, .j44 F R G M I K, .j44 F R G M I L, .j44 F R G M I O, .j44 F R G M I Q,
  .j44 F R G M J K, .j44 F R G M J O, .j44 F R G M L O, .j44 F R G M L Q, .j44 F R G M O Q, .j44 F R G O I L, .j44 F R G O J L, .j44 F R G O J M,
  .j44 F R G O J Q, .j44 F R G O K L, .j44 F R G O L Q, .j44 F R J K I Q, .j44 F R J K L Q, .j44 F R J L I Q, .j44 F R J M I O, .j44 F R J M I Q,
  .j44 F R J M L O, .j44 F R J M L Q, .j44 F R J O I Q, .j44 F R K M I Q, .j44 F R K M L Q, .j44 F R K O I Q, .j44 F R K O L Q, .j44 F R M O I Q
]
private def spT79 : List (OrigSpec) := [
  .j35 F R G I K M, .j35 F R G I K Q, .j35 F R G I L M, .j35 F R G I L Q, .j35 F R G I O Q, .j35 F R G J K M, .j35 F R G J K O, .j35 F R G J L Q,
  .j35 F R G L O Q, .j35 F R M G J K, .j35 F R M G J O, .j35 F R M G J Q, .j35 F R M G K O, .j35 F R M G L O, .j35 F R M G O Q, .j35 F R M I O Q,
  .j35 F R M J K O, .j35 F R M J K Q, .j35 F R M J L Q, .j35 F R M K L Q, .j35 F R M K O Q, .j44 F S G I I K, .j44 F S G M L R, .j44 F S G O J R,
  .j44 F S G O L R, .j44 F S J M L Q, .j44 F S J O L R, .j44 F S J R L Q, .j44 F S K M L O, .j44 F S K M L Q, .j44 F S K M L R, .j44 F S K O L R
]
private def spT80 : List (OrigSpec) := [
  .j44 F S K R L Q, .j44 F S M R G Q, .j44 F S O Q J L, .j44 F S O R J L, .j44 F S Q R G Q, .j35 F S G I K M, .j35 F S G I K R, .j35 F S G J K M,
  .j35 F S G J K R, .j35 F S G J M R, .j35 F S G L Q R, .j35 F S M G J R, .j35 F S M G K M, .j35 F S M G K R, .j35 F S M G M R, .j35 F S M I Q R,
  .j35 F S M J K M, .j35 F S M K O R, .j35 F S M O Q R, .j35 F S R G K L, .j35 F S R G K M, .j35 F S R G K O, .j35 F S R G K Q, .j35 F S R G M Q,
  .j35 F S R G O Q, .j35 F S R I K O, .j35 F S R K O Q, .j35 F S R M O Q, .j44 F T R S M O, .j35 F T G J K M, .j35 F T G J M R, .j35 F T G M R S
]
private def spT81 : List (OrigSpec) := [
  .j35 F T M G K M, .j35 F T M G M S, .j35 F T M G Q R, .j35 F T M J K M, .j35 F T M K R S, .j35 F T M O Q R, .j35 F T M O Q S, .j35 F T M O R S,
  .j35 F T R G K M, .j35 F T R G R S, .j35 F T R J K M, .j35 F T R K O S, .j35 F T R M O Q, .j35 F T R M O S, .j35 F T R M Q S, .j35 F T R M R S,
  .j35 F T S G M R, .j35 F T S M O Q, .j35 F T S M O R, .j44 G O L M J K, .j35 G O M J K M, .j44 G Q K O I L, .j44 G Q K O J L, .j44 G Q M O I J,
  .j44 G Q M O I L, .j44 G Q M O J K, .j44 G Q M O J L, .j44 G Q M O J M, .j44 G Q M O K L, .j35 G Q M J K M, .j35 G Q M J K O, .j44 G R K M I Q
]
private def spT82 : List (OrigSpec) := [
  .j44 G R K M J Q, .j44 G R K O I Q, .j44 G R M O I J, .j44 G R M O I L, .j44 G R M O I Q, .j44 G R M O J K, .j44 G R M O J M, .j44 G R M O J Q,
  .j44 G R M O K Q, .j44 G R M O L Q, .j35 G R J J L Q, .j35 G R K I L O, .j35 G R K J K M, .j35 G R M I K M, .j35 G R M I K O, .j35 G R M I K Q,
  .j35 G R M I L O, .j35 G R M I L Q, .j35 G R M I O Q, .j35 G R M J K M, .j35 G R M J K O, .j35 G R M J K Q, .j35 G R M J L O, .j35 G R M J L Q,
  .j35 G R M J M O, .j35 G R M J O Q, .j35 G R M K L Q, .j35 G R M K O Q, .j35 G R M L O Q, .j35 G R O J K M, .j35 G R O K L Q, .j35 G R Q J K M
]
private def spT83 : List (OrigSpec) := [
  .j44 G S M O J R, .j44 G S M O O R, .j44 G S M Q I L, .j44 G S M Q J L, .j44 G S M Q J O, .j44 G S M R I L, .j44 G S M R J K, .j44 G S M R J L,
  .j44 G S M R J Q, .j44 G S M R K L, .j44 G S M R O Q, .j44 G S O Q J L, .j44 G S O Q K L, .j44 G S O R I L, .j44 G S O R J K, .j44 G S O R J L,
  .j44 G S O R J O, .j44 G S O R K L, .j44 G S O R K Q, .j44 G S Q R I L, .j44 G S Q R J L, .j44 G S Q R K L, .j35 G S M I K M, .j35 G S M I K R,
  .j35 G S M I O R, .j35 G S M I Q R, .j35 G S M J K M, .j35 G S M J K O, .j35 G S M J K Q, .j35 G S M J K R, .j35 G S M J L O, .j35 G S M J L R
]
private def spT84 : List (OrigSpec) := [
  .j35 G S M J O Q, .j35 G S M J O R, .j35 G S M J Q R, .j35 G S M K L R, .j35 G S M K O R, .j35 G S M K Q R, .j35 G S M O Q R, .j35 G S R I K M,
  .j35 G S R I L Q, .j35 G S R I M R, .j35 G S R I O Q, .j35 G S R J K M, .j35 G S R J K O, .j35 G S R J K Q, .j35 G S R J K R, .j35 G S R J L O,
  .j35 G S R J L Q, .j35 G S R J M Q, .j35 G S R K L Q, .j35 G S R K O Q, .j44 G T M R J K, .j44 G T O Q K L, .j44 G T Q R K L, .j44 G T Q S K L,
  .j44 G T R S I L, .j44 G T R S J L, .j44 G T R S J R, .j44 G T R S K L, .j44 G T R S O R, .j44 G T R S Q R, .j35 G T K J K M, .j35 G T M J K M
]
private def spT85 : List (OrigSpec) := [
  .j35 G T M J K O, .j35 G T M J K R, .j35 G T M J O R, .j35 G T M J O S, .j35 G T M J Q R, .j35 G T M J R S, .j35 G T M K Q S, .j35 G T M K R S,
  .j35 G T M L O R, .j35 G T M O Q R, .j35 G T M O Q S, .j35 G T M O R S, .j35 G T R J K M, .j35 G T R J M Q, .j35 G T R J M S, .j35 G T R J Q S,
  .j35 G T R M Q S, .j35 G T S J M R, .j44 I Q J K L O, .j44 I Q J M L O, .j44 I Q K M L O, .j44 I R J K L O, .j44 I R J K L Q, .j44 I R J K O Q,
  .j44 I R J M L O, .j44 I R J M L Q, .j44 I R J M O Q, .j44 I R J O L Q, .j44 I R K M L O, .j44 I R K M L Q, .j44 I R K M O Q, .j44 I R K O L Q
]
private def spT86 : List (OrigSpec) := [
  .j44 I R L O O Q, .j44 I R M O L Q, .j35 I R J L O Q, .j44 I S J K L Q, .j44 I S J M L Q, .j44 I S J M L R, .j44 I S J M O R, .j44 I S J O L R,
  .j44 I S J Q L O, .j44 I S J R L Q, .j44 I S J R O Q, .j44 I S K M L Q, .j44 I S K M L R, .j44 I S K M O Q, .j44 I S K O L Q, .j44 I S K O L R,
  .j44 I S K O Q R, .j44 I S K Q L O, .j44 I S K Q L R, .j44 I S K R L Q, .j44 I S K R O Q, .j44 I S L O O R, .j44 I S M R O Q, .j44 I S O Q K O,
  .j44 I S O R L Q, .j35 I S J L Q R, .j35 I S K L Q R, .j35 I S M L Q R, .j44 I T K M Q S, .j44 I T K O Q R, .j44 I T K O Q S, .j44 I T K O R S
]
private def spT87 : List (OrigSpec) := [
  .j44 I T K R Q S, .j44 I T M R Q S, .j44 J R M O L Q, .j44 J S M R K M, .j35 J S M L Q R, .j44 J T M S L Q, .j44 J T R S L Q, .j35 J T M L Q S,
  .j35 J T M O R S, .j44 K R M O L Q, .j44 K R M O O Q, .j35 K R M L O Q, .j35 K R O L O Q, .j35 K R Q L O Q, .j44 K S M O L Q, .j44 K S M O L R,
  .j44 K S M O O R, .j44 K S M O Q R, .j44 K S M Q L O, .j44 K S M R L Q, .j44 K S M R O Q, .j44 K S O R L Q, .j35 K S M L O Q, .j35 K S M L O R,
  .j35 K S M L Q R, .j35 K S M O Q R, .j35 K S O L Q R, .j35 K S R L O Q, .j44 K T M O L Q, .j44 K T M O Q R, .j44 K T M O Q S, .j44 K T M O R S
]
private def spT88 : List (OrigSpec) := [
  .j44 K T M Q O S, .j44 K T M R L Q, .j44 K T M R L S, .j44 K T M R O Q, .j44 K T M R Q S, .j44 K T M S L O, .j44 K T M S L Q, .j44 K T M S O Q,
  .j44 K T M S Q R, .j44 K T O Q L S, .j44 K T O R L Q, .j44 K T O R Q S, .j44 K T O S L Q, .j44 K T O S Q R, .j44 K T Q R L S, .j44 K T Q R R S,
  .j44 K T Q S L O, .j44 K T R S L O, .j44 K T R S L Q, .j44 K T R S O Q, .j35 K T M L O R, .j35 K T M L O S, .j35 K T M L Q R, .j35 K T M L Q S,
  .j35 K T M L R S, .j35 K T M O Q R, .j35 K T M O Q S, .j35 K T M O R S, .j35 K T O L Q R, .j35 K T O L Q S, .j44 L T M R Q S, .j44 L T O R Q S
]
private def spT89 : List (OrigSpec) := [
  .j44 L T Q R O Q, .j44 L T Q R R S, .j44 M T Q R O S, .j44 M T Q R R S, .j44 M T R S O Q, .j44 M T R S Q R, .j35 M T Q O R S, .j35 M T R O Q S,
  .j35 M T R O R S, .j35 M T S O Q R, .j35 M T S O R S, .j44 O T Q S R S, .j44 O T R S Q R
]

private def origSpecsT : SpecTree := .node (.node (.node (.node (.node (.node (.leaf spT0) (.leaf spT1)) (.node (.leaf spT2) (.node (.leaf spT3) (.leaf spT4)))) (.node (.node (.leaf spT5) (.node (.leaf spT6) (.leaf spT7))) (.node (.leaf spT8) (.node (.leaf spT9) (.leaf spT10))))) (.node (.node (.node (.leaf spT11) (.leaf spT12)) (.node (.leaf spT13) (.node (.leaf spT14) (.leaf spT15)))) (.node (.node (.leaf spT16) (.node (.leaf spT17) (.leaf spT18))) (.node (.leaf spT19) (.node (.leaf spT20) (.leaf spT21)))))) (.node (.node (.node (.node (.leaf spT22) (.leaf spT23)) (.node (.leaf spT24) (.node (.leaf spT25) (.leaf spT26)))) (.node (.node (.leaf spT27) (.node (.leaf spT28) (.leaf spT29))) (.node (.leaf spT30) (.node (.leaf spT31) (.leaf spT32))))) (.node (.node (.node (.leaf spT33) (.node (.leaf spT34) (.leaf spT35))) (.node (.leaf spT36) (.node (.leaf spT37) (.leaf spT38)))) (.node (.node (.leaf spT39) (.node (.leaf spT40) (.leaf spT41))) (.node (.leaf spT42) (.node (.leaf spT43) (.leaf spT44))))))) (.node (.node (.node (.node (.node (.leaf spT45) (.leaf spT46)) (.node (.leaf spT47) (.node (.leaf spT48) (.leaf spT49)))) (.node (.node (.leaf spT50) (.node (.leaf spT51) (.leaf spT52))) (.node (.leaf spT53) (.node (.leaf spT54) (.leaf spT55))))) (.node (.node (.node (.leaf spT56) (.leaf spT57)) (.node (.leaf spT58) (.node (.leaf spT59) (.leaf spT60)))) (.node (.node (.leaf spT61) (.node (.leaf spT62) (.leaf spT63))) (.node (.leaf spT64) (.node (.leaf spT65) (.leaf spT66)))))) (.node (.node (.node (.node (.leaf spT67) (.leaf spT68)) (.node (.leaf spT69) (.node (.leaf spT70) (.leaf spT71)))) (.node (.node (.leaf spT72) (.node (.leaf spT73) (.leaf spT74))) (.node (.leaf spT75) (.node (.leaf spT76) (.leaf spT77))))) (.node (.node (.node (.leaf spT78) (.node (.leaf spT79) (.leaf spT80))) (.node (.leaf spT81) (.node (.leaf spT82) (.leaf spT83)))) (.node (.node (.leaf spT84) (.node (.leaf spT85) (.leaf spT86))) (.node (.leaf spT87) (.node (.leaf spT88) (.leaf spT89)))))))

private def rsT0 : List (List Lit × List Cid) := [
  ([N E F L,N F L Q,P D F J,N G K L,N L O Q,P K M T,N J M O,N I L Q,P E F J],[a1,a0,a2,a4,a3,a5,c R F,d E L,d Q Q,b8,b4,c D B,f G T,g F E,i3,c0,c D A,h E L,h D K,l0,f F A,d O M,f D K,j M K,n7,x2,e9,i4,h E D,i D R,g2]), ([N D E F,P G M T,N D G J,N I L Q,N L O Q,N A G J,N E G K,N G K L],[a1,a0,a3,a5,f5,b8,j5,g7,h E F,j A F,d D D,d G J,e D R,t0,i E A,i4]),
  ([N B D F,P F L O,N J K R,P L Q R,P J L O,P K M T,P D E F,N G K L,P B D G],[a1,a2,a4,a5,a F T,e D L,l Q D,b4,d9,i3,c0,e3,f K D,f O G,d O M,u0,h S S,f Q R,c L I,j M G,i4,o4,i D R,g D O,g2,j S A]), ([P A B D,P B D F,P L Q R,P Q R T,N G K L,P K M T,P B D G],[a1,a0,a2,a4,a3,a5,b1,a7,b4,f G T,g M J,i3,a6,c0,h E D,i4,h A Q,z4,f0,l D L,i E D,e Q A,d J K,d J M,g T D,f G D,d D L,h D R]),
  ([P B D G,N G K L,P L Q R,P Q R T,P K M T,N J K R],[a1,a0,a2,a4,a3,a5,d S J,e D L,l Q D,b1,a7,b4,f G T,d9,g M J,i3,x3,a6,c0,h A Q,f K D,f M O,f0,m E M,e3,h S M,d O M,d Q Q,m E O,m E Q,e9,f3,x2,f J I,n7,h1]), ([P L R S,N F M O,P R S T,P Q R T],[a1,a0,a8,a2,a4,a3,a5,c K M,b1,f5,b8,a7,m5,e I K,b L K,b4,a6,h A B,m D F,c E S,c0,h A Q,o5,f G T,f O Q,g F E,g K S,i3,g S R,f0,c G F,c I E,a R J,d0,g R F,c I F,f S I,b S J,l Q D,m E R,c R I,e K E,m E M,a G Q,c L L,j3,u5,e3,g T D,f D K,g G O,d D L,a D I,j I R,i B K,c O M,f T M,c R M,i9,j7,n8,l0,a E M,e6,d Q F,l D T,j M G,e Q K,x4,g4,u0,g B G]),
  ([P D F J,N A D G,N B D G,P K M T,P D E F],[a1,a0,a2,a4,a K T,b8,g D O,g F E,f T M,e6,e3,i9,l0,j7,n8]), ([N B D F,P K M T,N G K L,P J L O,P D E F,N D F J],[a8,a2,a4,a5,o4,g4,b4,i3,j M G,c0,f Q R,g B G,u0]),
  ([P K M T,N G K L,P Q R T,N F M O,P D E M,N B D G,N Q R S,P D E F],[a1,a0,a2,a4,a3,u5,b1,f5,b7,a7,b4,c D B,g F E,g K S,g M J,a6,a R M,c0,c D A,a R J,c L M,j3,d0,h A Q,f E B,j A D,f D K,d B D,f0,a D K,m E T,g R R,a Q S,m F A,b K E,m1,e Q K,f3,a L I,i B K,c O J,j4,j B D,g T D,c A O,o6]), ([P B D F,P I L Q,P Q R T,P D E O,N F G J,P D F M,P A B D,N A M O,N B D G],[a1,a0,a3,e Q K,h I E,m1,b7,a6,a L J,f3,l E B,e4,j F A]),
  ([N G K L,P D E F,N D M O,P Q R T,N A M O,N B D G,N F M O,N E M O,N Q R S],[a1,a0,a8,a2,a3,u5,b7,b8,a7,b5,d A A,a6,a R M,m F B,h A Q,m D D,m D G,e G B,o6,c3,b K O,a T O,l7,i B J,u6,j E J,u7,i F J,a T M,b M M,c L M,z5,e3,d0,a S G,h I O,a M F,g G T,m F D,g4,i F T,u0,i F F,j O I,b B D,d E D,j8,h B G]), ([N F J K,N J K Q,N D G J,N B D G,P I L Q,N E F I],[n9,j O M,l0,d E D]),
  ([N E I L,P D F G,P J K O,N D M O,N D G J,N B D G,P I L Q,N E F I,P Q R T,P G J Q,N Q R S,N I O Q],[a1,a0,a3,a5,a G S,b1,f5,b7,e4,d D J,c6,z5,a M K,i F M,j8,d F E,i F R,m2,i F O,i9,e K E,c A B,l O A,e L A,g I O,m F F,i G F,j M F,i5,f B I]), ([P D F G,P I L Q,P Q R T,P D E F,N D M O,N E F L,P J K O,N D G J,N B D G,P G J Q,N Q R S,N I O Q,P G Q R],[a1,a0,a5,c A O,c2,g D A,b8,e3,m F G,b B D,j E O,h1,i F F,f Q R,j O I,l O G]),
  ([P D E F,N B D G,N D M O,P Q R T,N Q R S,N F M O,N B M O,N E M O,N A M O],[a1,a0,a8,a2,a3,m F E,b7,a7,b5,e I K,b L K,a6,b Q E,h Q S,i G M,j E L,j M O,b Q F,g T T,l K B,g T R,b L Q,h A E,a K B,a R O,c L O,c T A,b G F,b M Q,e G B,o6,g R R,c3,a G Q,b K O,d D J,i F J,i B J,m F I,a K L,g4,f3,e Q K,e4,l D S,j E O]), ([P J K O,P A B F,N A D E,N D M O,P E J K,N E M O,P E F J],[a0,i F R,j E F,h D A,d G R])
]
private def rsT1 : List (List Lit × List Cid) := [
  ([N D G J,N F I L,P Q R T,N D M O,N E M O,P E F J,N A M O,N B E F,N Q R S,P E F L,P J Q R,P J L Q,N B D G],[a1,a0,a4,a3,a5,d E D,j3,d B G,d B I,d B J,b8,a7,a6,g T D,c0,f I K,g L I,l O A,t0,g T M,h A Q,e G B,h E L,d0,x5,b K O,j G F,a B K,j D B,h I J,e T B,m7,i9,m F K,c3,h A E,m D G,d F A,f S I]), ([P D G J,N D M O,P Q R T],[a1,a2,a4,a3,u6,g F E,a6,c3,m D G]),
  ([N B D G,N J K O,N I O Q,N D M O,P Q R T,N Q R S,N F M O,N B M O,N E M O,N A M O],[a1,a2,a4,a3,m F M,c2,m F J,e D J,c3,b4,g7,t0,h A E,m D G,c0,d G O,g K S,j B O,d0,f S I]), ([N J K O,N D M O,P Q R T,N F M O,N B M O,N E M O,N A M O,P R S T,P O R S],[a1,a0,a2,a4,a3,m F M,m E S,d S G,e D J,c3,y2,e I Q,b1,a7,b4,a6,c I B,h A G,m D J,c G B,c0,c F O,h A Q,h B A,e J F,b Q E,f G T,g K S,g M J,g S R,g S O,d0,l Q E,f S I,m F O,j B S,f K D,m E R,c T K,e A J,e G B,o6,f T M,b F G,c A O,j F S,j G A,i D B,e0,e4,g0,e3,f3,d O R,g B G,i D D,j L S,d6,e Q A,h E D,l D L,z4]),
  ([P F J K,P D F G,P G M T,P B D G,P J K O,N D M O],[a1,a0,a5,i G F,f5,j M F,a Q J,a Q D,f J I,a Q A,c L I,i4]), ([N D F G,N D G O,P I L Q,P Q R T,P D E J,N J O Q,N F G J,P D E G],[a1,a0,a8,a3,a K L,b7,d J J,a6,f3,g R R,e4,c A O,j G G,j A Q,a M S,g O Q,a M G,j F Q]),
  ([P F G O,N D G O,P D F G],[a Q E,a Q F]), ([P F J K,N F G O,P I L Q,P Q R T,P D F G,P A B D,P B D G,P J K O,N D M O],[a1,a0,a3,a5,i G F,m F R,f5,a6,j M F,a Q J,l O G,t1,j O I,d6]),
  ([P A B D,N E F L,P Q R T,N D G K,P J K O,P Q S T,P B D G,N D M O,N Q R S,P I L Q,P D E F,P D E J,N F G J,P D E G,N A M O],[a1,a0,a2,a3,a5,m F M,u8,b1,b8,u9,l7,h I T,a6,c6,e3,b L O,g T M,j2,g R R,m F S,d O R,m F T,m G A,z4,e6,h E D,i E O,b K F,j O T,e F J,d6,i D O,i F B,i4,z6,l O A,l S L,i I B,d O S]), ([P D E F,P D E J,P J K O,P E L Q,P Q R T,N Q R S,P I L Q,N D M O,P B D G,N F G J,P Q S T,N B M O,P D E G,N A M O,P F L O],[a1,a0,a2,a3,m F M,i F J,b1,b7,b8,u9,l7,a6,c6,e3,b L O,b M M,g T M,j2,g R R,h Q I,m G B,y3,e9,g0,n8,f3,i F M,i I A,m2,e K E,l O A,m F R,e6,h Q M,j O S,j O T,e L A,w2,g S O,h B K,i J K,h Q J]),
  ([P D E J,P F L Q,P Q R T,N Q R S,P B D G,N E G J,N E M Q,P J K O,P E L Q,P I L Q,N D M O,N F G J,P Q S T,N B M O,N A M O],[a1,a0,a3,a5,a L S,c B I,b8,d A B,a6,h A L,b K O,m G D,j5,g7,e0,j G T,j D B,j F D,e K E,y4,l O A,i4]), ([N L Q R,P B D G,P Q R T,N Q R S,P D E M,N A M O,N E G J,P J K O,N D M O,N F G J,P Q S T,N B M O],[a1,a0,a2,a4,a3,a5,e A J,e G B,o6,e M G,f5,a6,d8,g S G,c E T,e M R,g A O,m G E,a F M,c L A,c T K,d D J,u8,j F F,i E B,i4,l O A,l O G,e K E,i J D]),
  ([P A B D,P L Q R,N A G J,N E G K,N K O R,N J M O,N J O R,P B D G,P J K O,N D M O,P Q R T],[a1,a0,a2,a4,a3,a5,d R R,z7,c B I,f5,b5,a6,e Q T,g Q L,g T T,m D D,h A L,i3,m E Q,i4,a G D,d A Q,i D S,i E B,m F R,i D Q,l Q J,a Q Q,e6,u1,m E M,m E L,h S M]), ([P B D G,N J O R,N D M O,N F G J,N K O R,N J M O,P J K O,P Q R T,N Q R S,P D E M,N A M O,N E G J,P Q S T,N B M O],[a1,a0,a2,a4,a3,a5,e B I,c E B,e B F,m F M,m G F,c B I,b7,b8,b5,h I T,x3,a6,b M M,c0,g T T,m D D,h A L,h Q I,h Q Q,c D B,i3,m G G,c D A,y3,j5,e9,e3,f T D,f3,x2,n8,w3,g B G,n7,d O M,u0,h1,f M F]),
  ([N I L Q,N D E F,P Q R T,N D G J,N A G J,N E G K,P G M T,N Q R S],[a1,a0,a3,o6,a7,b5,a6,g T T,h A Q,m E M]), ([P M O R,N J M O,P Q R T,P Q S T,P O R S,P R S T],[a1,a0,a2,a3,f J B,f Q J,g J G,g M D,g R D,b8,a6,m F M,d A A,m F Q,o7,o5,l7,g S J,h I T,j E J,u7,g A O,b M M,g T Q,d0,v0,i F K,d B J,d B K,m F J,a F G,g7,d3,e0,a F F,j G T,e K E,b O T,l O A,f S S,m G J,b T A,j G S,m F L])
]
private def rsT2 : List (List Lit × List Cid) := [
  ([P M O S,P O R S,P Q S T,P Q R T,P R S T],[a1,a0,a8,a2,a4,a3,a5,c I T,c K J,b1,n5,b8,b5,b4,g S A,a6,g S D,c K G,c6,o5,g T I,m G K,c F F,c I M,e D A,e J Q,h5,y2,h L A,e A J,e G B,o6,g A L,n6,j G M,j G O,b G B,d J I,d M I,e0,e4,b G A,f Q R,f R D,z6,w2,j2,h F T,f E J,i J O,i J Q,d T I,g0,l S L,t1,i G D,d6]), ([N D M O,P F I K,P F G M,N M O R,N F M O,N K O T,P Q R T,N Q R S,N M O Q,P D E I],[a1,a0,a2,a3,a5,m F M,i J O,e I R,f5,b7,b5,d T I,u7,a R J,m D K,j S O,l G A,l S L,f3,e A J,i G D,i G T,d A J,g0,t1]),
  ([P D E F,P F G M,N M O R,P Q R T,N Q R S,N M O Q,P J K O,P E F M,P I J M],[a1,a0,a8,a2,a4,a3,a5,b1,b8,u9,b5,d8,l F G,c6,f R D,l F E,h5,e I S,b A I,j2,e K E,e A J,o6,m A L,z8,l G E,n6,f R S,f S E,d M I,j Q F,j F E,f Q R,w2,d E D,e4,z6,h L I,m G M,w4,g0,h B D,i I A,d9]), ([P O R S,P Q R T,P Q S T,P R S T],[a1,a0,a8,b0,a2,a4,a3,a5,m G L,b8,u9,a7,b5,a6,d8,c J A,d S A,e D B,h A Q,o5,l T Q,c I M,l G B,h5,c G J,y2,l F E,e J A,e G B,o6,e O I,l7,e K E,m A O,n6,b O J,l G E,b G B,y5,d M I,e J O,b G A,h K R,b A Q,g A O,m G O,b F K,j5,e0,d A D,j F D,j G M,f S E,a O D,f B A,w4,h B E,h M A,x5]),
  ([P D M O,N F M O,P I L Q,P Q R T,P M O R],[a1,a0,a8,a2,a4,a3,a5,b8,b4,a6,c K B,g J E,c K A,t2,j Q F,n6,f E I,f L Q,g T G,y5,e J O,h F R,h M A,x5]), ([P J K O,P D F I,P D G M,P A B D,N D M O,N D G J,P O R T,N O R S],[a1,a0,a2,b1,b8,l7,g S K,c6,i G B,n2,t3,i G D,l M S,u2,i4,t0]),
  ([N F I L,P D G M,P A B D,P Q R T,N D M O,N Q R S,P E F L,N B E F,P E F J,N O R S,P I L Q,N B D F],[a1,a0,a2,a4,a3,m F M,d M D,d6,c S F,b8,a6,i G B,o7,c K B,t3,g S B,c K A,c E F,m G S,f I O,c3,b T A,c F A,m D G,f I T,g M A,i3,m F L,i4]), ([P F I L,P E F I,P Q R T,N F M O,P I L Q],[a1,a0,a3,j Q F,a7,a6,g M A,h A Q,j E E,j0]),
  ([N D E F,P I L Q,N O R S,P Q R T,P R S T],[a1,a0,b0,a2,a4,a3,a5,b1,b8,a7,d5,b4,a F G,j5,g7,d3,e0,c S O,a6,c6,a F F,o7,c K B,h A Q,o5,c J I,c K A,j0,c J G,g K J,g S E,m G R,m I A,b I S,b J B,d6,m G T,o4,d A Q,d L D,i A J,i A L,i D Q,g M A,e F M,d A A,g S K,y4,e E Q,j D B,e F R,e F T,q1,l Q F,g T K]), ([P D F I,N D G M,N E F I,N K M R,N D G K,N G K O],[a1,a0,a3,i D D,b1,a6,d O R,c6,l Q M,j2,i A K]),
  ([P A B D,P K M T,P D F G,N F I L,N E F I,N K M R,N G K O,P B D G],[a0,a2,a4,f G T,l M M,i3,e R B,i4,m I D,d6,e Q A,h E D,l D L,z4]), ([P K O Q,P I L O,P R S T,N O R S,P D E F,P Q R T],[a1,a0,b0,a2,a4,a3,a5,b7,b8,d5,b4,a6,d8,c0,o7,f I R,f Q E,g J B,g L R,g Q O,h A E,h A J,h B A,m D G,c J I,a F D,a K G,a T S,b F E,b K I,c D B,g F E,g K S,g M J,c J G,m F J,c D A,e3,d0,g S E,f K D,f S I,j B R,e4,f T D,f3,g B G,j L S,m I E,g0,i D B,e A E,e A G,q1,l Q F,g T K]),
  ([N D M O,P F I K,P G J O,P O R T,N O R S,N F I L,P I K O,P D E I],[a1,a0,a5,i G D,b7,j M D,c O S,i F M,t3,y6,l M S,f3,f B I]), ([P D M O,N A B D,P Q R T,P M O R],[a1,a0,a2,a4,a3,c S F,b4,a6,c K B,g J E,c K A,f L Q,g T G,h F D,e J O]),
  ([N A B D,P I K O,P G J O,P M R T,N O R S,N K R S,P D E F,P Q R T,P E K O],[a1,a0,b0,a3,a5,b1,b7,b8,d5,e9,a6,c6,m I I,c K B,i F M,m F M,c K A,t3,e3,y6,l M S,j2,f3,i G D,j M D,c L I,f J I]), ([P D F G,N D M O,N Q R S,P J K O,P Q R T,P Q S T,P D E F,P I L Q,P M O R,N D F I,P A B D,P F G M],[a0,a2,a4,a3,a5,a K J,a Q D,t1,c B I,l7,g B B,a6,f S E,a L F,d6,b O E,c K B,g Q D,i G A,c K A,b G A,g A K,g E L,n6,f I T,f Q G,m F J,m G F])
]
private def rsT3 : List (List Lit × List Cid) := [
  ([N D M O,P J K O,N Q R S,P Q R T,P Q S T,P D E F,P I L Q,P M O R,P A B D,P I K O],[a1,a0,a8,a2,a4,a3,a5,m F M,b1,b8,a6,c6,e3,b A I,j2,z8,i G D,j M D,f S E,m I K,d J I,g R K,n6,f I T,f Q G,g M A,g R A,d A A,u7,m F J,m G F]), ([P I L Q,P Q R T,P Q S T,P R S T],[a1,a0,a8,a2,a3,a5,m G Q,a7,a6,e I B,m I B,c K B,h A Q,o5,o7,c K A,c K D,j0,c J I,m I F,c J G,c3,l7,g S K,g S L,e A B,n2,c G D,m I J,m I L,g J E,m G R,c S E,n6,f G M,c R O,a E Q]),
  ([N B D G,N O R S,N I L Q,P Q R T,N Q R S],[a1,a0,a2,a4,a3,o6,b1,b7,a7,b5,b4,a6,g T T,m D D,c0,c K B,h A Q,u5,g F E,g K S,c K A,f0,j3,z5,d0,g T A,g T D,d F G,f S I,m8,e J J,j B R,m A B,g G K]), ([P A B D,N O R S,P R S T,N I L Q,P Q R T],[a1,a0,b0,a2,a4,a3,a5,b1,f5,a7,b5,d5,b4,a6,c0,o7,c K B,h A Q,o5,c J I,c K A,f0,o6,m I O,c J G,g L Q,g T T,m D D,x3,e Q R,n3,g S E,c T Q,c D B,f G T,i3,m E Q,f M O,c D A,h E F,i4,m E M,d D D,i D L,h S M,m F A,i E A,e A B,d Q Q,g D O,x6,m8,g S K,e6,e E Q,f R O,q1,j S F,g T K]),
  ([P Q R T,P Q S T,P R S T],[a1,a0,a2,a4,a3,a5,m G Q,m I M,b7,b8,a7,b5,b4,a6,e I B,m I Q,c0,h A Q,o5,j5,e9,m I I,o6,m I O,m F M,g T T,m D D,e3,f K D,g M J,i3,d O M,x2,f3,h S S,n7,c L I,h1,f J I]), ([P I L O,P O R T,P D E I,P B D F,N O R S,P B D G,P D E L,P F I L,P G I L],[a1,a0,b0,a2,a4,a5,g Q B,b7,d5,d9,h1,e A G,i B R,i D M,q2,f L Q,i F M,t3,y6,l M S,f3,f J I]),
  ([N L O Q,N I L O,N O R S,P D E I,P B D F,P B D G,P Q S T,P D E F,N I L Q],[a1,a0,a2,a4,a5,n7,x6,m8,b1,f5,b7,d9,h T A,f0,a M K,h S K,g M R,l I D,f3,f J F,t2,j M G,m E E,h S F,f K J,a G I,i A G,i E B,f L D,d T K,m D I]), ([N I L O,P B D F,N I L Q,P Q S T,P D E I,P B D G,N O R S,P D E F],[a1,a0,b0,a2,a4,a3,m I T,b7,b8,a7,b5,b4,d9,a6,c0,e3,g T R,c1,g8,f K A,g M G,g S E,x2,f3,c R K,d S O,d T B,f J E,a E L,m D E,m D M,u0,l O K,j S S,f E R]),
  ([P D F G,N O R T,P Q S T,P K Q R,P F I L,P I L O,P B D F],[a1,a2,a4,a3,a5,b4,a6,h1,c0,f J F,f J E,l I B,j L S,y7,y8,m B J,c3,l1]), ([P F G J,P L Q R,P D E I,N D G J,N I L Q,P Q S T],[a1,a0,a2,a4,b1,b5,g M J,m D E,d T B,e J J,h S K,g M S]),
  ([P B D F,P K Q R,P Q S T,P D F G,N I L Q,P D E I,P B D G,N O R S,P D E F,P D E L],[a1,a0,a8,a2,a4,m J A,b8,e B A,d9,e3,d O M,m I S,m J B]), ([P I L O,N O R T,P B D G,P Q S T,P D I L,P F I L,P D F I],[a1,a0,a2,a4,a3,a5,g D J,i G E,b1,d9,a6,i E A,m D O,h S L,q2,e J J,f L M,q3]),
  ([P L O Q,P F I L,P B D G,P D F I],[a1,a0,a2,a4,a3,a7,b4,a6,c0,g T R,c1,h S S,f K A]), ([N I L O,P D F I,P Q S T,P F I L,P B D G,P D G M,N O R S],[a1,a0,a2,a4,a3,a5,m J G,m8,b1,f5,d9,x3,x6,f0,a Q J,h S L,f M M,g E A,l I D,w5,f K J,j5,m E E,t2,q3,f Q O,d Q F,b A K]),
  ([N I L Q,N O R S,P Q S T,P B D G,N A B D,P D E F,N Q R S],[a1,a0,b0,a2,a4,a3,a5,o6,b7,b8,m5,d5,d9,e9,g0,c E Q,e3,m J D,d O M,f3,m J E,c L I,c L K,m J G,a Q L,c A R,d O R,i D O,q2,m J I,i G E,m J F,f L Q]), ([P O R T,P F I L,N O R S,P I L O,N A B D,P B D G],[a1,a0,b0,a2,a4,a3,a5,g Q B,b7,d5,d9,e9,g0,h1,e A G,i B R,i D M,q2,f L Q,i F M,i G E,t3,c L I,y6,l M S,f3,f J I])
]
private def rsT4 : List (List Lit × List Cid) := [
  ([N F G J,P B D F,P F I K,P Q S T,N O R S,P D E I,P I L Q,P F I L,P R S T,P I L O,N O R T],[a1,a0,b0,a3,a5,m I M,j L R,b7,d5,a6,h1,y9,f3,a Q D,f J F,f J I,h L G,m J B,f J Q,q5,e L A,j Q F,f L M,i F M,e J T,f Q I,l O I,h Q E,j O G]), ([N K Q R,P M O Q,P D E I,P Q S T,P F G J,P D E K,N D G J,N O R S,N Q R S],[a1,a0,a8,a2,a4,a3,e M F,b7,x7,g M F,a6,j Q G,j Q I,c O Q,e M R,c F O,f D A,f B S,e A B,i E J,i B E,i B Q,g R B,g O E,e J T]),
  ([P F G J,N L O Q,P D E L,N D G J,P Q S T,N O R T,P D E I,P D E K,N O R S,N Q R S,P I L Q],[a1,a8,a2,a4,a5,e O K,f F S,g M J,c R O,n6,m J M,g M O,y7,m B J,g5,b S I,c3,m D I,e A E,e J T,i B R,g O E]), ([P F I L,P I L O,P Q S T,P B D G,N A B D,P F I K,N O R S,P I L Q,P R S T],[a2,a4,a3,m J K,m I M,d9,e9,c L B,g0,a6,y9,g Q A,m J O,m J L,c L I,c L K,m J F,a Q L]),
  ([N O Q S,N I J O,P B D J,P K Q R,P B D G,P D G M,P D E L,P G J O,N L O Q,P Q S T,N I K O],[a1,a2,a4,a3,e J T,e A E,e K O,a6,g S G,q5,i E E,f K J,f L A,f L F,m B A,y7]), ([P M O Q,P B D J,P Q S T,P D F I,P B D G,P D G M,N E F I,P G I O,P K Q R,P D E L,P G J O,N L O Q,N O R S,P D E I],[a1,a0,a2,a4,a3,q2,b1,b7,a6,c6,f L M,j2,i F M,i G D,n2,m J R,g R S,m E E,d O R,f K J,l1,c3,i E F,m D I,f L D]),
  ([N M O Q,P D F I,P Q S T,P F I K,N O R T,P I L Q,N K M Q],[a1,a8,a2,a4,a5,c F A,t2,d8,n6,l F G,c3,e K J,c R O,y7,g D F,m B J,m B A,l1,f G G]), ([N B D F,P K Q R,P Q S T,P B D G,N A B D,P A E F,N E F I,N L O Q,N O R S,N O R T,P I L Q,P F L O],[a1,a0,b0,a2,a4,a3,a5,a B A,c L I,c L J,c L K,b1,f5,b7,d5,d9,e9,g0,a6,i D R,c6,f0,a R J,i B T,o7,q2,j2,i B L,g S B,m J T,f L M,m J S,i F M,i G D,i G G,h B K,n2,c M S,e6,f O I,f O J,o8,f O L,c3,y7,m D I,m B A,e J T,f K J,q5]),
  ([P D F I,P M O Q,P Q S T,P B D G,N E F I,P K Q R,P D E L,N L O Q,N O R S,P D E I,P R S T,P I L O,P B D F],[a1,a0,a2,a4,a3,a5,d O I,b1,f5,d9,a6,h J R,h J T,c6,a R J,f O O,j2,f J K,l Q K,l Q M,e A G,d K L,i B R,i D M,m J S]), ([P K M T,N G M R,P F L O,N O R S,P D E L,N G K O,P D F G,P B D F,P B D G],[a2,a4,b4,i3,c0,f J I,f K D,j R I,i D B,e A G]),
  ([N G M R,P B D F,N L O Q,P Q S T,P F L O,N O R S,P D F G,P D E L,P B D G,N O R T,P K Q R],[a1,a2,a4,a3,b L K,l I B,d9,a6,y7,m B J,l G M,l1,q6,c3,y8,m K D,m D I,e A E,e J T,i B R,q5]), ([N E L O,N K M T,P I L Q,N I K O,P B D G,P G M R,N L O Q,P D E I,P Q S T,P M O Q,N O R S],[j0,e A E,e A G,m D I,m E E,d S L,c F M,f K J,l Q K,i A E]),
  ([N K M T,P M O Q,P Q S T,P B D G,P G M R,N I J O,P K Q R,P B D J,P D E L,N L O Q,N I K O,P I L Q,P D E I,N O R S,N F G K],[a2,a4,a5,m K F,d9,i D M,i B R,f K J,m J R,m E E]), ([P O Q S,N I K O,P D E I,P R S T,P I L O,N I J M,N O R S,P D E L,P B D G,P G M R,P M O Q,P Q S T],[a2,a4,a5,m E E,b4,f K J,g S E,i D M,e A G,l Q F,l Q K,g T K,i A E,q1,d S L]),
  ([P K Q R,N L O Q,P R S T,P I L O,N O R S,P B D G,P Q S T,P I L Q,N A B D,N E F I,P D F G,N O R T],[a1,a0,a2,a4,a3,a5,d O I,b1,f5,b4,e9,g0,a6,c6,c0,j2,m J Q,b B F,b I S,w2,d Q Q,m K A,f J E,m K E,f J F,t2,j M B,j M D,m K B,a Q O,a Q M,a Q R,c L Q,c L R,m K G,c D B,f L D,c D A,f K R,m K I,e A E,e K O,i E E,g S G]), ([N K Q R,P D F G,P F I K,P Q S T,N A B D,N O R S,P B D G,P R S T],[a1,a0,a2,a4,a3,a5,m I R,e I S,b7,a7,d9,j5,e9,c L B,a6,y9,e L B,m B O,l F G,c F O,l T L,m J J,e J A,e A B,n2,j0,b M T,i B Q,i D L,j M D,m J Q,q2,f L M,i F M,i G D,t3,c L I,c O S,b O Q,f J F,f J I,f B J,q5,j O G,e J T,l O I])
]
private def rsT5 : List (List Lit × List Cid) := [
  ([P D F G,N O R T,P Q S T,P R S T,N O R S,P B D G,P I L Q,N A B D,N E F I,P I L O],[a1,a0,a8,b0,a2,a4,a3,b1,f5,a7,b5,d5,b4,g0,a6,c6,o7,j2,g S B,m J Q,m K K,w2,m K J,c A Q,c E L,g A G,g I E,g R G,l O S,l Q A,c1,l Q E,g S G,c L Q,d M I,b M R,j S Q,c B Q,c D I,e I Q,f E R,f K Q,f K S,l O O,l O T,l R F,l O L,e A I,m A Q]), ([N O R T,P I L O,N O R S,P I L Q,P Q S T,P R S T,P B D G,N A B D,N E F I],[a1,a0,a8,a2,a4,a3,m I M,m K L,b7,d9,e9,c L B,g0,a6,y9,d J I,f3,g R G,m J O]),
  ([N O Q S,P M R T,P B D G,P D E I,P D E L],[a1,a0,b0,a2,a4,a3,a5,b7,a7,e O F,d9,g S E,a6,c1,e A E,i B R,i D M,q2,f K J,f L M,q5,i F M,e J T]), ([P E L O,N G M R,P B D G,P Q S T,P D E L,N O R S,P D E I,N F I L,P O R T,P F I K,P M S T],[a1,b0,a2,a4,a5,d5,b4,d9,i D M,c J D,c0,i B R,q2,c J B,f L Q,z9,m I G,n2,g S K,c3,h A F,m D I,i D B,f K D]),
  ([N G M R,P F L O,N A B D,P O R T,P I L O,N O R S,P B D G,P Q S T,N F I L,P F I K,P M S T],[a1,a0,a8,a2,a4,a3,b I R,a7,b F T,d9,n4,j5,e9,g0,a6,e3,m K Q,c1,w2,e A G,e B R,g R I,j R I,l O F,d M I,x4]), ([P I L O,N O R S,P R S T,P B D G,P Q S T,N A B D,P I L Q,N E F I],[a1,a0,b0,a2,a4,a3,a5,m K M,b1,b7,a7,d5,e9,c L B,g0,a6,c K F,m J K,c6,c J D,b B F,j2,c J B,c J E,g S E,z9,c1,d Q Q,m K R,f K J,d L D,i A D,i D L,m K I,e A B,g O T]),
  ([N O R S,N A B D,P Q S T,P B D G,P R S T,P D E F],[a1,a0,b0,a2,a4,a3,m I R,b7,b8,a7,d5,d9,e9,a6,y9,e3,o7,m J J,g S B,m K S,j0,g8,m8,c1,m J G,c G Q,g M G,n4,c L I,f T J,j S T,f3,d S S,f J F,f J J,l T S,j O A,l O Q]), ([P G M R,N L O Q,N E F I,N A B D,P R S T,P B D G,P O R S],[a1,a0,a2,a4,a3,a5,b1,b7,b4,e9,g0,c L E,a6,b Q T,b R A,f0,g A T,o5,l I R,m E F,b F R,c I T,f K J,f I M,f Q B,g O M,g T K,i A D,i D M,i E D,l Q I,b F F,c L R,d O R,e A J,h M J,h I D,w3,h T A,c S A,n7,h1]),
  ([N I L Q,P I L O,N A B D,P Q S T,P F I L,P O R S,P R S T,N D G J],[a1,a0,a2,a4,a3,a5,m G Q,b7,b5,e9,h1,d8,e L O,h5,m J D,g J G,f3,i F Q,i G E,d T B,c L I,m D E,f J I,i3]), ([P D F G,P I L R,P F I L,P O R S,P R S T,P B D F,N B M O,P F G M],[h Q E,f J I,j R L,l O J]),
  ([P M O R,N L R S,P F I L,P O R S,P R S T,P Q S T,N A B D,P I L O],[a1,a0,a2,a4,a3,a5,f Q J,g J G,g R D,b7,e9,a6,h1,i G E,i F Q,c J O,c L I,d T E,m L D,f3,g M J,u7,m D I,c3]), ([N G I L,P F I L],[a8,b G A,b G B]),
  ([P I L O,P F I L,P O R S,P R S T,P Q S T,N A B D,N D G J],[a3,a5,i6,m G Q,m L B,a6,y9,g Q E,n6,c I E,c I M,m L E]), ([N I L O,P D E I,P B D G,P Q S T,N G M R,N Q R S,N L O R,N L O Q],[a1,a0,a2,a4,e7,j0,b1,b5,b4,d9,o6,c0,h S K,i7,o0,x2,e J J,f K D,m D E]),
  ([P L Q S,N J M R,P I L Q,P D E I,P J L Q,P Q S T,N Q R S],[a1,a0,l T E,c I F,b7,w3,f T D]), ([P L Q R,N I J O,P R S T,P D E I,P I L Q,P O R S,N J M R],[a1,a0,l Q J,w3,b7,l T F,f T D])
]
private def rsT6 : List (List Lit × List Cid) := [
  ([P K M T,N J M T],[a4,c D A,c D B]), ([P B D F,P F G M,N Q R S,P F I K,P G K Q,P Q S T,P O Q S,P D F G,N B M O,N G M R],[a1,a2,f J I,h Q E,l O D,l O I,y7,j O G,l I B,e L A]),
  ([N B D F,P J K O,P E L Q,N B M O,N G M R,N A B D,P A E F,N Q R S,P F I K,N D M Q,N D M O],[a0,a2,a3,c L I,c L J,g0,i K J,i G F,e L A,e6,l I B,h B K,i J K,h Q J]), ([N K O R,P E L Q,N G M R,N Q R S,N B M O,P F I K,N A B D,P Q S T,P O Q S,P D F G,N F J L,P F L O,P B D G,P A E F,N D M Q,N D M O],[a1,a2,a3,d M E,y2,g0,b R D,l7,m L O,b M M,h Q G,h Q I,a Q R,i I E,c L R,m L M,h Q J,j M T,i J K,e L A,l I B]),
  ([P M O R,P O R S,P B D G,P R S T,N G M R,P F I K,N A B D,P Q S T,P F L O,P A E F,P I L Q,P B E I],[a1,a0,a2,a4,a3,c J A,f Q J,g J G,g R D,m E D,m E F,m G Q,g Q S,b I R,b7,b4,d9,e9,g0,c L E,a6,c I T,c L S,c J J,y9,h Q R,c0,z9,c G R,g T K,f M A,g A S,j0,m L K,b A E,m L G,e A J,i K D,b I S,b F F,i I A,e K E,i B F,g E Q,j T J,f3,m L Q,h A G,m D J,i D B,f K D]), ([N A B D,P B D G,P R S T,P Q S T,P D E F],[a1,a0,b0,a2,a4,a3,a5,m I R,m K T,b1,b8,u9,a7,b5,d9,y3,e9,g0,a6,d8,y9,c6,h A S,e3,c G R,j2,c G J,m L A,e O I,m L I,m L G,b B F,w2,d O M,b B D,d Q Q,j8,m L R,c I K,h5,l F E,e A J,e K E,i I A,l G E]),
  ([P E L Q,P O Q S,P Q S T,P B D G,P A B D,P D E L,N G M Q],[a1,a2,a4,a5,i I I,b4,i4,c0,l O I,n3,i I S,i I E,u8,l O D,f J A,y7,l F G]), ([N I L Q,P D E I,P B D G,P Q S T,P A B D,P I L O,N E I L,P L Q R,N E F I],[a1,a0,a2,a4,a5,d T B,d O M,b7,b5,e Q R,h1,m D E,m J D,i3,f3,i4,a Q D,a Q A]),
  ([P D E I,P L Q R,P R S T,N G M R,P A B D,P O Q S,P Q S T,P B D G,N E F L,N I J Q,N E F I],[a1,a0,a8,a2,a4,a5,m I R,b1,b7,a7,b5,b4,d8,y9,c6,h A R,i7,c0,h5,j2,n3,x2,n7,m M A,b T A,l G R,l Q D,d J I,i6,b M T,b O M,w3,m L J,f T D,i A D,d R A,m L L,q2,j R J,m D I,q4,t1,c3,d6,l1,i G D,l Q O]), ([N O R S,P J K O,P A B D,P F G M,P L Q R,P J L Q,N G J L,P D E F,P E I L,P O R T,P M R T,P B D G,P D I L,N L O R],[a1,a0,b0,a2,a5,a B F,m8,b1,d5,l7,g S K,a B E,i E A,c6,n2,a E F,i4,h G L,b E L,f E I,l M S,f G M,e F I,j B B,u7,i F G,f S A,d J K,e6,j T S,t1,i G F,o4]),
  ([N K M T,P L Q R,P R S T,P D E F,P B D G,P E I L,P D I L,P K Q S,P Q S T,N G M R,P O Q S],[a1,a0,a2,a4,a5,m L S,m D I,b1,b5,m5,b4,n4,d8,c3,i7,m D E,c0,m B A,h5,l1,e J J,n3,c E O,m B J,o0,h S M,d R A,j R J,m M D,f J B,g R D,u8,h I T,u7,h E S,x8,d D R,f Q R,i M B,l O J]), ([N E F G,N D J L,P A B D,N G M R,P L Q R,P K M T],[a1,a0,a2,a4,b5,b4,g M J,i7,c0,x8,u0,o0,f G D,d D L,h D R]),
  ([P O Q S,P D E L,P D E F,P B D G,P R S T,P Q S T,N G M R],[a1,a0,b0,a2,a4,a3,a5,m I R,m L S,b1,b8,a7,b5,b L K,b4,d9,g1,y9,h A R,c0,e3,c G J,f0,n3,e O I,b R D,m L T,b F D,e A J,e A D,i7,l G O,l I B,h S M,b S J,y7,d Q Q,m M B,a M M,a M O,m M E,f G T,i3,i4,i D R,i E D,m M F,a K L,f Q R,j R J,g2,e Q A,h E D,l D L,z4]), ([P E F G,P B D M,P R S T,N G M R,P J L S,N O Q S,P I J O,N D F J,P A B D,P D E G,P D E F],[a1,a0,b0,a2,a3,a5,a K L,b S I,n5,z4,a6,l E T,j M F,f Q M,t1,o4,h M M,b G G,l A S,l J E,i R R,e S G]),
  ([P D E L,N G M R,P R S T,P D E F,P B D G,P Q S T],[a1,a0,a2,a4,a3,a5,m I R,m L S,m M G,b1,b7,a7,e I K,b4,d9,n4,x3,g1,a6,a B F,e I A,c0,c1,a B E,a B Q,n3,e A E,i B R,i D B,i D M,q5,y8,a E F,q2,h G L,e F G,e J T,c G A,c3,f E F,f G K,c F S,i F G,j B A,u7,y7,e6,l I B,i G F,m B M,e J M,m M I,a E J,x8,j A M,l J E,l J J,f F B,j T M]), ([P G J L,N O Q S,N G M R,P R S T,N Q R T,P B D G,P A B D,N E F G],[a1,a0,a8,b0,a2,a4,a3,a5,h B F,b1,f5,b7,a7,e I K,d M J,e O F,n4,a6,l G S,c1,e G Q,b O D,q5,e J T,q6,i D S,j A M,l S E,h G L,c F S,f G K,y7,j B A,l I B,m B M,e J M,l J E,l J J,f F B,j T M])
]
private def rsT7 : List (List Lit × List Cid) := [
  ([N G K O,P I L O,N E G K,N D G K,P E I O],[a3,j B R,i D A,e4]), ([N O Q S,N E F G,P A B D,N G M R,N E G L,P B D G,P R S T,N Q R T],[a1,a0,a8,b0,a2,a4,a3,a5,m M K,a7,d M J,e O F,b4,n4,a6,b D I,b M G,x8,c0,l G S,c1,b F A,u0,n3,d T F,x6,c T Q,a M A,m M L,g O I,d T T,c3,i D L,u7,h G L,f G K]),
  ([P F G J,P J K O,P D E F,P B D G,P Q S T,N G M R,P O Q S,P G I L,P R S T],[a1,a0,a8,a2,a4,a5,m I R,m L S,b5,f F T,g M M,u7,g M J,y9,h B J,m D L,g R B,n6,l F G,d D D,d T B,o6,y7,m M E]), ([P F M O,P G J L,P A B D,P B D G,P O Q S,P Q S T],[a1,a0,a2,a4,a5,c K E,g R B,b1,b5,d8,c K D,d L D,q3,h G L,e J J,f G O,l T M]),
  ([N G M T,N F G J,P B D G,P A B D,P O Q S,P Q S T,N Q R S,N G M R,N E F G],[a1,a0,a2,a4,a3,a5,l O I,x8,b1,b7,b5,i3,g1,d O F,m D E,e J J,q3,o0,f J A,o6,u8,i I O,m F T,b E F,f3,d A D,e4,a M G,j F Q]), ([P J K O,N E F G,P B D G,P Q S T,N G M R,P D E F,P R S T],[a1,a0,a8,a2,a4,a3,a5,d O E,m I R,m L S,m M J,b7,d M I,l1,x3,a6,d8,y9,z0,h K B,c F Q,m M M,c E T,m M O,e M R,m M R,b R D,i4,a Q A,d L D,a Q D,g M B,f3,d A A,e4,y4,j F K,j J D,o6]),
  ([N E F G,N G M R,P B D G,P Q S T,P D E F,P R S T],[a1,a0,a2,a4,a3,m I R,m L S,m M J,m M S,b1,b7,a7,b4,n4,x3,a6,y9,a B F,c3,e I Q,c0,h K B,c1,a B Q,y8,n3,m M M,f0,d O A,c F R,m D I,i D G,g O J,f F F,g B G,g M J,m M F,f3,o6,e4,j F I]), ([P K O Q,N F I L,P D F G,N E F I,P A B D,P B D G,N G M R,P O Q S,P Q S T],[a2,a4,h A F,m D I,n4,m I E]),
  ([N D G M,P I L R,N G M R,P O Q S,P Q S T,P B D G,P R S T,P D E I,P D E F],[a1,a0,a2,a4,a3,a5,d L I,m L S,m M T,f5,b7,b8,b4,d9,g1,a6,d L D,h T S,a M K,i A D,g T K,e3,a K L,f J A,j R B,i A G,l Q I,m O A,d O R,d T K,i D O,h I T,j M F,d6,z4,h E D]), ([P M O Q,N F I L,P A B D,P D F G,P F I K,P Q S T,N G M T,P R S T,N G M R,P D E K,P D E I,P B D G,P O Q S],[a1,a0,a2,a4,a5,m I R,f J A,g J F,l O I,f5,b7,i3,y9,u8,a M K,i F M,m D I,i I Q,i I R,c3,d T I,e A D,l7,h I T,i E T,l1,z6,l I B,h E F,d T O,m B J,l M S,t3,l O J,i L T,d D I,l S M,i F B,j M D,d6,t1]),
  ([N F I L,P B D M,N E F I,P A B D,P Q S T,N G M T,P D F G,P R S T,N G M R,P D E K,P D E I,P B D G,P O Q S],[a1,a0,a2,a4,a5,m O A,b1,b4,d8,c3,c6,c0,z6,j2,n3,m O D,t2,l F G,t1,y7,d6,l O D,m A M,i I F,w4,d O T,i G D,l S M]), ([N E I L,P I L Q,P Q S T,P D E F,P O Q S,P R S T,N G M R,P B D G,N L R S],[a1,a0,b0,a2,a4,a3,a5,m I M,m L S,m M G,m M T,d T E,b1,b8,a7,d9,g1,e4,y9,h T B,b E J,h A R,e3,a K L,m O B,b F A,c G J,q2,i4,c T Q,e O I,l O I,m O E,e S F,b G A,j O I,n6,i F F,a T T]),
  ([N L Q R,P O Q S,P Q S T,P D E F,P R S T,N G M R,P B D G],[a3,a5,c K E,m I R,m M G,m M T,x3,e L O,m D Q,m D R,a L D,h K B,j0,m O F,b B D,b D A,h1,n6,f Q R,g J F,l O I,i F F,j O I]), ([P O Q S,N G M R,P D E F,P B D G,P Q S T,P R S T],[a1,a0,a2,a4,a3,m L S,m M G,m O G,b8,b5,m5,b L K,b4,d9,x3,g1,a L D,z0,i7,c E Q,c0,e3,h K B,j J D,l G O,l I B,n3,b D R,a M E,b S J,y7,c T Q,y4,m M B,a M A,i4,a F L,e4,i3,l O D,m M E,j F I,d D D]),
  ([P F I L,N G M R,P R S T,N Q R T,P E F G,N O Q S,P A B D,P D E F,P B D G],[a1,a0,b0,a2,a4,a3,a5,a K O,a B F,b1,a7,e I K,e O F,f Q K,b4,n4,a6,a B E,c0,c1,f Q L,x6,j L R,j L S,h1,q5,y8,h T S,e F G,e J T,c G A,c3,a E F,q2,c F S,f E F,y7,i F G,l I B,e6,m B M,i G F,e J M,m M I]), ([P B D M,N G M T,P A B D,N D G K,P Q S T,N F I L,P D F G,N G M R,N O Q S,N E G K,N D G J,P D E I,P D E F],[a1,a0,b0,a2,a4,a3,b1,b7,b8,e O F,n4,a6,c6,e3,m3,j2,i F M,e J T,q5,b M L,i B M,i B O,d K T,d R E,d T F,c F O,j R K,l Q E,l I B,t1,l M R,y7,d6,l O D,m B A,i I F,e S I,d O T,i R J,l S Q])
]
private def rsT8 : List (List Lit × List Cid) := [
  ([N B D M,N O Q S,N G M R,P B E F,P E F G,P B D G],[a3,a5,h L I,a G T,a6,h Q B,j R K,d R E]), ([N G M R,P B D G,P D E F,P Q S T,P R S T],[a1,a0,a2,a4,a3,a5,m I R,m L S,m M J,m M T,m O I,b1,b8,b4,d9,g1,a6,a L D,m O J,c6,c0,e3,a K L,b B D,n3,w2,d E D,b E K,e4,m O L,c T Q,a M A,m O K,i4,x4,i D I,j R K,d R E]),
  ([P I Q S,P D F I,P B D G,P F I M,P A B D,N I K M,P Q S T,N M R T],[a2,a4,l S K,l S R,l O K,i O S,e R Q]), ([P K M R,P B D F,P A B D,N F G R],[a0,a2,a4,f G R,j T B,h E D,z4]),
  ([P B D F,P K Q S,P A B D,P J M R,N J M O,P Q S T,P D F G],[a2,a4,e O S,e Q A,b4,m O Q,m B A,f I G,l D M,h E D,d K B]), ([P D F I,P F I Q,P B D G,P Q S T,N K M Q,P A B D,P I Q R,N D G M,P F I K],[i O T,i I J,i A K,e R Q,e K K,l O Q]),
  ([P B D F,P K M R,P A B D,P D F G],[m O Q,e O S]), ([P K M R,P D F G,P B D G,P A B D,P Q S T,N K M Q,P I Q R,N D G M,N F I L,N E F I],[a1,a0,a2,a4,a3,a5,m O T,b1,u9,b4,g S E,a6,d L D,d6,c6,b L M,j2,g R O,g D F,m O S,d O Q,d O T,m O O]),
  ([P D F G,N F I L,P A B D,P K Q R,N D G M,P I O Q,P B D G,P Q S T,N K M Q,P I Q R,N E F I,P K O Q,N M R S],[a1,a0,a2,a4,a3,b B F,m Q A,c F A,b1,b7,b4,a6,b B D,e K L,c6,g T E,e4,j2,i A D,i A E,i A K,e J S,d6,e O S,m O R,j S R,d S M]), ([N F I L,N O Q S,P A B D,N D G M,P B D G,N K M Q,N E F I,P R S T,P Q S T],[a1,a0,a2,a4,a3,a5,b B F,b1,b7,b4,a6,b B D,c6,c J O,b E I,e4,b E K,c T K,i A D,i D K,c T Q,i A G,d T F,d T G,i D L,l Q I,c B F,d T T,e A B,g T K,c F O,m Q B,f3,g M G,g M O,g O D,d T O,m B A]),
  ([N K M R,P F I L,N D G M,P G M R,P R S T,P Q S T,N E G M,N O Q S],[a1,a0,a2,a4,a3,a5,b1,b7,a7,b4,a6,j D J,c J O,c1,c T Q,f0,x6,i D L,j D I,j D F,h1,e A B,c T K,e4,a Q A,g O M,c F O,i A G,i A D,a Q D,e J S,f3,g M O,g O D,d T O,m B A]), ([N D F G,P K M R,P A B D,N D G M,P Q S T,N K M Q,N O Q S,P D E G],[a1,a0,a8,a2,a4,a3,a5,b1,b7,a7,b5,c O Q,g4,b4,g M G,n4,a6,d J O,i D J,a A S,c0,d J K,f3,u3,e T K,e4,d A A,y4,j D F,x6,g S S,g T R,e J F,d G E,l T S,f G A,g O L,h D R,d D J,d D K,i M T,i I M,e Q O,e J J,l E F,m D E]),
  ([P G R T,N M R T,P Q S T,P L Q R,N B D F,P L O Q,P D E F,P E F G,P A B D,P B D G],[a1,a0,b0,a2,a4,a3,b R J,f R A,e R Q,a7,b4,a6,i4,c0,g T R,j T F,a S F,d A R,h S M,i Q D,d Q O,d R A,i Q B,m D M]), ([N F L O,N G R T,P Q S T,N D G M,N K M Q,N B D F,N E F L],[a1,a0,a2,a4,d A R,d Q S,a7,b5,l O K,l T S,m D E,l O Q,d R A,e8]),
  ([N O Q S,P B D G,P Q S T,P D E F,P R S T],[a1,a0,a2,a4,a3,a5,m L S,m O M,b1,b8,a7,b4,d9,g1,a6,b Q T,b R A,w5,c0,e3,c J O,t4,o7,i D J,a S F,d L J,g S B,u3,m Q D,d A A,y4,j D J,m Q E,c T Q,c B R,g S E,m Q F,i D L,c B Q,g B R,m O T,d T T,b I D,g S G,d B A,e I Q,a Q A,o9,h1,j M I,x6,m8,d A Q,g T R,c G Q,h S M,m Q G,m Q I,j O E,j Q D,l O Q,f B M,f R Q,l T S,c R E,e J F,e L L,g Q I,m A Q,c Q A,l O L,g D L,e F E,e6,f E T]), ([P L Q R,P F L Q,N K M R,N F K O,P R S T,N D G M,P D E F,N F J M,P O Q S],[a2,a4,j S K,j S G,b4,i A A,g T K,d Q L,q1])
]
private def rsT9 : List (List Lit × List Cid) := [
  ([P D F I,N K M R,N E F I,N D G M],[a1,a0,a3,a5,b1,a6,i D O,c6,d O R,j2,l Q M,i A K]), ([N B D F,P A B D,P D E F,N L O Q,N D G M,P R S T,P O Q S,P G M R,P M R T,N D F I],[a1,a0,a8,a2,a4,a3,a5,d6,b1,a7,g4,g S E,a6,i D I,f0,g B O,o5,i E D,h1,j M G,j M I,j0,o4,d A Q,o6,i A L,i D Q,e6,h T T,m Q K,b K M,g2,d E O,i D R,d Q Q,h K F,h S T,e R T]),
  ([P F J K,N F G T,P Q S T,P O Q S,N F G M],[a1,a4,a5,l D L,j M F,m D I,c3]), ([P D F J,P G M R,P R S T,P M R T,P F I M,P A B D,P B D F],[a2,a4,e Q D,h E D,b4,h G T,f I G,f I M,e F F]),
  ([N F G M,P A B D,P B D F,P Q S T,P O Q S,P F J K],[a5,m Q O,d J O,e Q A]), ([P B D G,P D E F,P Q S T,P R S T],[a1,a0,a2,a4,a3,a5,m L S,m O M,m Q J,b1,b8,u9,a7,b4,d9,x3,a6,a B F,w5,h A R,b L M,e3,a B Q,d L D,d L F,f0,g R B,g R O,m E E,d O Q,f F I,g S E,j D I,j D J,m Q L,c T K,c T Q,m Q M,i A G,i D L,m Q Q,z4,m Q R,a Q A,f G G,g O M,c I T,q1,e A B,d T K,g5,i B J,h D R,d D J]),
  ([P G M R,N K M R,P Q S T,N B D G,P B D F,P O Q S,P R S T],[a1,a0,a8,a2,a4,a5,a F S,m1,b1,b5,j1,h J F,g G R,i K O,a O G,l T T,q1,b I F,c L L,e J J,c3,c8,h T R,a G S,j3,d D J,q3,i B J,g R B]), ([P D F M,P J L Q,P B D F,P A B D,N Q R S,P O Q S,P Q S T,N G M R,P D E O,N D F G,N E F G,P J K O],[a1,a0,a2,a3,a5,e Q G,e Q K,b7,u7,l E D,d J K,f3,q3,o0,e4,f J A,o6,h I E,j F A,a L J]),
  ([P J L Q,P D J K,P Q S T,N B D G,P O Q S,P J K O,P B D F,N Q R S,N G M R],[a8,a2,a4,a3,a5,a F S,m1,a F E,h J F,i A Q,h J G,a O G,g O R,b A I,c L L,d B S,z8,a K L,a M F,m R A,h T R,i B J,j3,g R B,q3]), ([P D J K,P J K O,P B D F,P R S T,P F J K,P Q S T,N B D G,P O Q S,N G M R],[a1,a0,a8,a2,a4,a5,m I R,a F S,b1,b5,l7,l1,d8,y9,h J F,b M M,m R B,a O G,e J I,e J J,c L L,i7,h5,m A B,m D E,u5,g R D,l D T,i B G,e Q K]),
  ([N D J K,N B D G],[a0,a2,d D J,a R M,a G S,a R O]), ([N G M R,P O Q S,P Q S T,P R S T,P B D F,N B D G],[a1,a0,a8,a2,a4,a3,a5,m I R,a F S,m1,h6,b1,b7,a7,b4,a F E,y9,d G F,h J F,h A R,c0,h J G,b G L,a O G,f0,b G S,b A I,c L L,z8,e Q D,e Q E,a K L,z4,m R D,c3,e I Q,g Q Q,h A F,m D I,c F R,i B B,d B O,f S I,g M J,m M F,g G M,f3,o6,e4,j F I]),
  ([P O Q S,P B D F,P Q S T,N B D G,P R S T],[a1,a0,a8,a2,a4,a5,a F S,m1,h6,m R F,b1,b5,h J F,c O Q,m Q T,a O G,f D T,g F B,g I J,i M T,c L L,a D S,j3,m E E,e Q O,c S B,q3,l E I,e J J,m D E]), ([P J K O,P G J L,P Q S T,P A B D,P B D F,P D E G,P G M R,P E I K,N O Q S,P D J K,N D F M],[a1,a0,b0,a3,a5,i B J,b1,e I K,e O F,a6,b R A,b K T,g I L,o7,e K O,j D E,f S L,i M L,e Q O,l E K,l E M,m B G,l I T,e J M]),
  ([N F R T,P F K O,P M Q R,P G J O,P E I L,N I J O,P K O S,P D E G,P F M Q,P Q S T],[a1,a0,a2,a4,a5,l E J,l E M,a7,g S B,e K D,l T S,l J A,e L L,f S L,j D F]), ([N D F R,P E I L,N O Q S,P D E G,P G M R,P D J K],[a1,a0,a4,a3,a5,i M L,a7,i M T,a6,j D F,c1,x6])
]
private def rsT10 : List (List Lit × List Cid) := [
  ([P L O Q,N F R T,P Q S T,P J L Q,N D F M,N K M Q,P D J K,P G J L],[a1,a0,a4,a3,b1,a7,a6,g S S,c1,e J F,f D T,l T S,c Q O,l E M,i G Q]), ([P G M R,N O Q S,P Q S T,P B D F,N B D G,P D E F],[a1,a0,a8,a2,a4,a3,a5,a F S,m1,h6,b1,b7,b5,b4,a6,b Q T,b R A,j1,d G F,h J F,h R Q,c6,c0,o7,i K O,b G L,a O G,b A I,b G S,g I G,b I F,b I L,c L L,z8,e Q D,c8,e Q L,a M B,z4,h T K,h T R,d K J,a L I,j3,d B I,z5,d F E,m R I,b S I,e I Q,e J T,g O E,f3,e4,m R K,e Q O,l E I,m D E,e J J,m R L,x6,j A S,j B D,m R J,b K S]),
  ([P G J L,N F R T,P R S T,N O Q S,N G M R,N Q R T,N I O Q,N D F G],[a1,a0,a8,a2,a4,a3,b L J,g6,u4,b1,n5,a7,e I K,a O I,g4,n4,c6,a F G,c1,d J S,m O M,e G Q,a F S,b O D,q5,e J T,q6,h O Q,l D G,c F S,y7,l I B,m B M,e J M,l J E,l J J,l E O,j T M]), ([N G J L,P E I O,P I L O,P B D F,N B D G],[a1,a8,a2,a4,a3,a F S,j3,a F E,a6,d G B,h J F,a R O,f D E,h T R,h J G,j L M,a O G,b A I,c L L,z8,e Q E,e Q G,c8,a D K,a L T,u7,a L B,c3,l A A,i A T,j A S,c O J]),
  ([P B D F,P D E F,P Q S T,P R S T],[a1,a0,a8,a2,a4,a3,m I R,m Q S,b1,n5,f5,a7,e I K,a6,a F S,m1,h6,m R G,j6,h J F,a T F,m R M,a O G,l G S,n4,c L L,d T F,c1,e G Q,x6,m R Q,b O D,m R O,q5,b L I,e Q O,e J T,e Q Q,q6,h M R,i S R,i M R,c F S,l J J,y7,e J M,i O B,m B M]), ([N G M R,N O Q S,P D F G,P D E G,P R S T,P G J L,N Q R T,N B D G],[a1,a0,b0,a2,a4,a3,a5,d B R,b1,n5,b7,b8,a7,e I K,e O F,n4,a6,a M B,b L L,c1,g A I,e G Q,b M A,b O D,l G S,q5,e J T,q6,h M R,j D D,j E B,j M B,l S E,c F S,y7,l I B,m B M,e J M,l J E,l J J,f S R,g B R,i S F,h O L,j A M,f E K,f M A,h F Q,h L I,n8]),
  ([P I J O,N O Q S,P D F G,P G J L,P D E F,P G M R],[a1,a0,a2,a4,a3,a5,a K J,b1,b7,b8,e I K,b4,a6,j D D,j M B,c0,f S O,f Q O,j A M,g B R,l J J,l J K,e J M,u0,m A S,g B E]), ([P M R T,N E F I,N B E I,P I L O,P D F G,P G M R,P D E G,P D G M],[a5,g B O,f S O,f D O,o9,h1,j D F,d E D,j8,h B G]),
  ([N F G M,P J K Q,N B D G,N D G J,N E F I,N B D F,N O R S,P I L O,P J L O],[a1,a0,a3,a5,d O I,b1,a6,h1,j M G,t0,c6,d E D,o4,u2,l0,j M D,e6,n2,g D S,c F O]), ([N K M R,P G M R,P D E F,N B D G,N B D F,P Q S T,P G J L,N O Q S],[a1,a0,a8,a2,a4,a3,a5,b1,b7,b8,a7,g4,a6,j1,c6,a K J,m R T,c J O,c1,f S E,e J T,e G Q,f0,x6,c D M,b O D,b O G,g G B,b O O,z5,e3,g B R,d F E,m S A,m B A,y7,m S B,f B F,f Q O,a D G,b A K,j A O,j A Q,j A R,e6,n2,j8,c O L,c F O,f T R,g D S,i9,i5]),
  ([P F G M,P K M R,N B E I,N F G O,N O Q S,P D E F,P G M R,P D F G],[a1,a0,a2,a4,a3,f Q O,f B F,b1,a7,b4,x7,a6,a D G,c0,b A L,g B E,e6,u0,g D L,g T R,f0,x6,j A R,j A Q,c O L,j8,f T K,i5,i9]), ([P I L O,P K M R,N B D F,N B D G,N E F I,N F G M,N O R S,N I J O],[a2,a4,a5,f9,g F B,h1,j M G,m S B,d O M,o4,m F F,g D L]),
  ([P G M R,N E F I,N B D G,N D G J,N F G M,P O Q S,P D E G,P M R T,P R S T],[a1,a0,a2,a4,a5,f S O,g S E,j1,f D O,g G R,q1,c3,j D G,j M F,i9,e6,j7,l0,n8]), ([P L Q R,P D F J,N B D G,P D E F,P Q S T,N G M R,P G J L],[a1,a0,a2,a4,o0,b1,b5,b4,e J J,i7,c0,m D E,u5,m E T,f D K]),
  ([N F G M,P O Q S,P Q S T,P D E F,P G J L,P R S T],[a1,a0,a2,a4,a5,m I R,m Q S,m R R,b1,b8,a7,d J O,t2,e D B,y9,j1,c6,h A R,a K J,g J F,m E E,c I Q,f0,g G Q,i G L,j M G,t0,e3,o4,u2,m S G,j M T,m S I,e L A,o6,l I B,m F F,g D O,i G F,m D I,c3]), ([P D F J,P F J K,P O Q S,P Q S T,N Q R S,N B D G,P D E F,N G M R,P G J L],[a1,a4,a5,m S I,g D O,e M G,m D I,q3,c3,g J F,i G F])
]
private def rsT11 : List (List Lit × List Cid) := [
  ([P B E F,P E I L,P Q S T,P O Q S,P I L Q,P A B E,P E F M,N A M O],[e S R,h I G,l E D,j F A]), ([N B E F,N E F K,P Q S T,P F G M,P D E F,N D M O,P O Q S],[a1,a0,a8,d E K,b5,d E A,f Q R,i F F,l O I,j O L]),
  ([P E I L,P A B E,P O Q S,P I L Q,P B E F,P Q S T,N A M O,N F M Q],[m S L,j E T]), ([P A B E,P G K Q,P Q S T,P D F G,P F G M,N G M R,N D F J,N Q R S,N I O Q,P J K O,N D M O,P E I K,P O Q S,P I L Q,P B E F,N A M O,N F M Q],[a1,a0,a2,a3,h3,f5,e4,a M K,i F O,i F R,c A B,i9,e L A,i5,l I B,f B I,d T O,l O D]),
  ([P K Q S,P E I L,P I L Q,P D F G,P Q S T,P F G M,P D E F,P G K Q],[b Q O,l O D,b Q M,f Q R,g D B,j E O]), ([N K O Q,P I L Q,P D E F,P J L Q,P O Q S,P Q S T,P R S T,P G J L,N G M R,P F J K],[a1,a0,a8,a5,c K E,m I M,m Q S,m R R,l F D,m S J,o0,b I Q,c3,b1,b7,e I K,q3,y9,j1,g4,m D Q,b K D,j L Q,c6,c I R,f J A,f Q I,g J F,g R B,m E E,m S K,a O S,j0,b K B,g R S,c I Q,i F T,c L J,o4,h J J,i F I,g E O,j M R,d F E,m S M,x9,a B S,j8,c O B,j B D,m S R,f M L,y7,j T R,e L A,m B M,c A B,e J M,h M S,h O G,l K A,g I A,e S I,j O G,i R G,h Q L,j E M]),
  ([P K O Q,N D F J,N B D F,P D E F,P O Q S,P Q S T],[a1,a0,h A F,m D I,b1,a7,b Q E,h A R,m F A,f0]), ([P I L Q,P F J K,P O Q S,P Q S T,P R S T,P G J L,N G M R,P D E F],[a1,a0,m I M,m O I,m R R,b1,y9,b L L,m S K,g R L,m S T,e J J,m S S]),
  ([P F J K,N G M R,P D E F,P Q S T,P G J L,P O Q S,P R S T],[a1,a0,m I R,m O I,m R R,m T A,b1,a7,b5,y9,e L O,h A R,m S K,o0,i7,f0,e J J,m F A,m D E]), ([N G M R,P O Q S,P G J L,P D E F,P Q S T,P R S T],[a1,a0,a5,m I R,m O I,m R R,m S J,m T B,b8,a7,y9,b J S,d A K,e6,j L K,h A R,m S I,b A L,e E T,e F A,o6,f Q R,q3,l O I,g J F,i F F,i G L,j O I,l0,e3,d E D]),
  ([P O Q S,P G J L,P D E F,P Q S T,P R S T],[a1,a0,a8,a2,a4,a5,m R R,m S J,z1,b5,b4,g4,f Q O,c0,g B O,m E E,l F G,l F K,y7,u0,m B A,g B E]), ([P G J L,P D E F,P Q S T,P R S T],[a1,a0,a8,a2,a4,a3,a5,m I R,m Q S,m R R,m T E,b1,b7,b8,a7,b4,a6,j1,h6,g4,e I A,c0,c J O,a K J,c I M,m R S,o7,m R T,m S D,g I G,e J T,g F B,d B J,z5,e3,b O O,g B R,m S E,c R S,m S F,x6,g S S,g T R,e J F,u5,l T S,f D I,g G Q,a D O,j O D,c Q B,a K T,g D L,f T K,e6,i9,l0,j7,n8]),
  ([P G M R,N O Q S,P Q S T,P D E F,P R S T],[a1,a0,a8,a2,a4,a3,a5,m Q J,m R R,m T F,b7,b8,a7,b4,a6,j1,g4,j3,c0,a S S,g G R,a K J,x7,g F B,b Q I,a S R,x8,c1,f Q O,x6,j M B,h1,e J T,g G B,b M L,b Q L,c F O,g F I,y7,m B A,g F T,e J S,f R D,w2,m S A,h B D,h L M,e S I]), ([P A E F,P M R S,P R S T,P G O Q,N A D G,P E F O,N G J O],[a2,a4,a3,h I A,h I B,a6,h G E,i S F,f E K]),
  ([N F G M,N O Q S,N E G J,P D E F,P R S T,N A D G,N G M R,P I L O],[a1,a0,a2,a4,a3,a5,e D E,b8,b4,a6,b I E,h1,j M B,g T K,j R K,e D F,e J T,d R E,q5,m T I,w2,f R D,j B K,l Q I,e E I]), ([P E F I,N J M R,N O Q S,N G J O,N E G J,P D E F],[a1,a0,a3,j B K,b8,a6,e E I,f R D,l Q I])
]
private def rsT12 : List (List Lit × List Cid) := [
  ([P J O Q,N O Q S,P D G J,P E F G,P F G M,N B D G,N E G J,P D E F,P Q S T,N F G J,N G M R],[a1,a0,a2,a4,a3,b A S,a L Q,j A I,b G K,a7,g F B,a6,c0,b B L,g A E,g G B,c1,f Q L,b D L,b M L,x6,d S B,e B M,j B M,j L R,c F O,g F I,y7,m B A,g A D,m T K,w2,d E D,h B D,e S L,h L I,j8,e S I,i S A,i S F,l Q E,h M Q,d T F]), ([N O Q S,P D E F,P Q S T,P R S T],[a1,a0,a8,b0,a2,a4,a3,m Q J,m R R,m T F,m T G,b8,a7,e O F,a6,g4,j3,n4,a K J,x7,f D E,c1,f S E,x8,x6,d E R,m T J,b A S,m T L,b A R,e J T,b S I,f R E,u6,f E F,f L M,h F Q,h L I,n8]),
  ([N B E F,P D M O,N Q R S,P O R T,N F G K,N G K Q,P E G M,P B E G,N E F I],[a1,a0,a2,a4,a5,n8,d E D,b5,d8,h F Q,j M Q,f E I,o6,h5]), ([P D E F,P Q S T,P R S T],[a1,a0,a8,a2,a4,a5,m I R,m Q S,m R R,m T F,m T M,b8,b5,b4,d8,y9,g4,b M G,j3,c0,a K J,x7,u5,g F D,g F E,f S E,b G J,x8,m D E,m D I,d E R,f Q L,e B S,c3,l7,g F F,u6,b O J,g J F,d R T,t2,e J O,l F G,f R D,y7,c F K,g G M,m A M,m B J,m T O,h L I,w4,f L Q,f L T,c L I,h B D,l G G,w2,o6,i K K]),
  ([P D G J,N J M O,P E F L,P A B D,P Q S T,N E G J,N F I L,P O Q S],[a1,a0,a2,a4,a5,d R K,b7,b8,b5,a R O,g E T,g F E,c0,b B T,m D E,m D I,e E D,c3,u6,g J F,e J O,n6,l F G,d E Q,y7,g G M,m A M,w4,h L L,h M A,j F G,a J T,d I E]), ([P B E G,P F L Q,P E F L,P K Q S,P Q S T,P A B E,P E G M],[a2,a4,e T B,b4,l O D,c0,j F G,e S S]),
  ([P E G K,P I L Q,P G I L,P O Q S,P Q S T,P D E G],[a2,a4,a5,b4,n6,c0,g J F,f S I,i F K,m D I,l F B]), ([P G J O,N B D G,P O Q S,P R S T,P F G M,N F I L,P Q S T,N E G J],[a1,a0,a2,a3,a5,g T O,m I R,m R G,m T Q,b1,f5,b8,u9,d0,a6,b O J,j1,y9,d6,a F F,j5,g7,d3,e0,c S O,c6,b L O,c D S,a M B,a Q J,m T R,b A R,g R S,e M L,a R J,t0,f S L,d B B,a J T,x5,u2,d G J,d G L,d G O,a B M,g R L,n6,m T T,l I S,d I E,f J A,g A I,g J F,m E E,j B O,g A Q,j F G,j G F,f S O,h A F,j I A,h I J,c3,e L A,i9,i G F,l I B,m F K,e E R,m7,l O D]),
  ([N B D G,N E G J,P Q S T,N F I L,P O Q S,P R S T,P F G M],[a2,a4,a3,m T Q,n A A,b4,j5,e0,d B I,b O K,m T R]), ([P K Q S,N I J O,P I L Q,N Q R S,N G M T,P G J O,P E F L,N E G K,N K O R,P Q S T],[l O D,m B J,j F G,l M S,e G B,l Q J]),
  ([P J K Q,N G O Q,P D F K,P B D G,P A B D,N Q R S,P O Q S,P Q S T,N G M R],[a2,a5,l I B,l F G,e F O,f J A,i J A,u8]), ([N E G J,N F I L,P O Q S,P Q S T,P R S T,P F G M],[a1,a0,a2,a4,a3,a5,m I R,m T Q,n A B,b1,b8,b5,b4,d0,d8,y9,a F G,j5,e0,b I T,c0,a K K,d6,b J R,n3,a Q D,d A Q,a Q A,q2,w5,i4,i3,l O I,m D E,m D I,n A E,e E D,d K S,c3,y7,b M L,l1,m A M,w4,i F K,i G B,n A D]),
  ([N F I L,P F G M,P O Q S,P R S T,P Q S T],[a1,a0,a8,a2,a4,a3,a5,m T Q,n A F,b1,n5,b8,b5,d8,j5,f M M,f S E,g K S,b I T,x3,m D E,m D I,e E D,e F B,c3,l7,j E J,b O J,g M B,e J O,n6,l F G,q3,h L A,y5,y7,j3,m A M,u6,f B A,w4,h B E,h M A,x5]), ([P E G J,P K Q S,P G I L,N J M O,P O Q S,P Q S T,N Q R S,P D F G,P F G M],[a1,a0,a2,a4,a3,a5,b1,n5,b5,g K S,m D E,m D I,e J J,c3,g K T,j E J,m B J,g M B,e J O,n6,h L A,o6,g A K,l S S]),
  ([P J L Q,P G J L,P F G M,P O Q S,P Q S T,P E F G,P L Q R],[a5,o0,q3,g J K,m E E]), ([P K Q S,N J M O,P F I L,P Q S T,P F G M,P O Q S,P E F G,N Q R S,P E F I,P D F G],[a1,a0,a2,a4,a3,a5,i6,c K E,a Q D,b1,b7,b5,j A G,b4,d8,n A I,c K D,a Q A,b B A,b G L,c0,m A M,d0,j A E,b B J,b J T,c J E,a M B,g K G,c F K,g A Q,j I B,o6,n A J,e J J,h A A,m D E,j A F,f S I])
]
private def rsT13 : List (List Lit × List Cid) := [
  ([P G J O,P F G M,N Q R S,P O Q S,P Q S T,P E F G,P E F I,P F I L,P D F G],[a1,a0,a2,a5,b1,u9,b O J,c6,b L O,n A K,b J E,g R S,y7,l F G,g M B,m E E,j E D,g B O,c A B,l I B,e L A]), ([P F G M,P O Q S,P Q S T,P R S T],[a1,a8,a2,a4,a3,m I R,m T Q,n A G,b4,y9,a F G,c S I,g7,g4,n A L,l7,b O K,e I Q,n A K,c F R]),
  ([P F I L,P J L Q,P M R T,N Q R S,P J K O,P E F I,N E G J,N E M Q],[a0,a3,a5,j A E,j I B,j A G,d0,o6,j D G,o0,f S O]), ([P L Q R,P D I K,P A B D,N D G J,N K O Q,N I O Q,P E F I,P M R T,P D E G,P J K Q,P I L Q],[a1,a0,a2,a4,a5,b1,b8,m5,g S E,c6,c E Q,l Q L,l I B,f S O,j A K,c R T,b6,h D L,i D T,f D O]),
  ([N K Q S,P O Q S,P Q S T,P D F K,P A B D,N Q R S,P E F I,N E M Q,P M R T,P D E M,P E F L,N D M O,N A M O,N F G K],[a1,a0,a2,a3,a5,c F R,y7,b1,f5,b8,e I K,b L K,c F T,e B O,e I Q,c B K,j I D,c6,c E R,b L Q,h I T,u6,d0,n A O,g R S,h E F,e3,e E D,d D A,h4,n A Q,g K L,e G B,b K L,j D B,y4,f S O,l I B,e L A,j I A,u2,t0,i4,n A E,l O I]), ([P J K O,P D E G,N D M O,N E M O,P E J K,P E G M,P E F J,N F I L,N I J O,N Q R S,P K Q S,P G J O,P E F L,P I L Q,P Q S T,N E M R],[a1,a0,a3,i F R,j E F,b M M,j L A,b8,d G R,i F K,h J I,n A D,x5,m7,h D A]),
  ([P K O Q,P O Q S,P R S T,P Q S T],[a1,a0,a2,a4,a3,a5,h A F,m D I,m I R,m T Q,n A M,b8,a7,b4,f G T,g F E,g K S,i3,m L L,y9,g7,e0,h4,t2,b Q E,h A R,c0,d0,g J M,g K L,m E E,f S I,g S E,j B Q,m E M,q1,b K L,g T K,e G B,w3]), ([P F L Q,N F I L,N F G M,N D M O,N E M O,P D E G,P J K O,P R S T,P K Q S,P I L Q,P Q S T,P M R T,N L O Q],[a1,a0,a2,a3,a5,m I M,m T Q,b K O,b8,l7,g S Q,d A A,y9,d3,e0,j M B,j D B,j F S,f S O,n A S,e D E,g A R]),
  ([P E G M,P D F I,P Q S T,P J K O,P K Q S,N O R S,P A B D,N D M O,P M R T,P D E G,P D E M],[a2,f S O,y4,u6,l1,m G S,m B J]), ([P I L Q,P D I K,N K O Q,P Q S T,P K Q S,N D M O,P M R T,P D E G,P R S T,N F G M,N E M O,N L O Q,N E M Q],[a1,a0,a2,a4,a3,a5,g I D,m I M,m T Q,j0,c3,b8,g S E,d A A,b T Q,y9,a F G,j5,g7,h1,l7,u6,j M B,d6,n B A,e G B,l Q D,l Q J,l Q L,b M T,g T Q,n B B,j A J,j A K,w3,c R T,b6,b O M,h D L,i D T,f D O]),
  ([N E G M,P D I L,P Q S T,P A B D,N I L Q,N L O Q,N D G J,P E F I,N I O Q,P J K O],[a1,a0,a2,a4,a5,b8,b5,j B T,j D G,d G O,j A G,t0,e D R,e E D,i E A,m D E,i4,i3]), ([P O Q S,P Q S T,P R S T],[a1,a0,a2,a4,a3,a5,m I R,m T Q,n A M,n A T,b1,f5,u9,a7,b5,b4,y9,a F G,j5,g7,e0,t2,e D B,c3,c6,h A R,j M I,c0,f J A,g J F,g M B,m E E,c I Q,l7,d A Q,b G T,h I T,u6,d A A,j E J,b L O,b M M,h E F,g A Q,d0,g R S,d D A,n A R,i F K,n B D,d D D,o6,n B E,f S O,i7,j A F,m E M,e E D,i3,m D E]),
  ([P F I L,P G J O,N O Q S,P D F M,P E F I,P I L O],[a1,a0,a8,b0,a3,a5,b J J,j E E,n5,j L O,e O F,a6,j B T,b M E,g A I,a M E,h L A,d0,b T E,g L G,e J T]), ([N D E M,P D F I,P I K M,P D J M],[a1,a0,a3,h T F,a M R,b1,b8,c6,h J I,u2]),
  ([P J K O,P A B D,N O Q S,P E F I,N B D F,P D F M],[a1,a0,b0,a2,a3,a5,b1,b8,u9,b5,e O F,l7,a6,c6,b L O,b O J,g S G,b M E,c E L,e F L,e K O,x6,b T S,n B G,b J B,d6,d A Q,i D Q,i E I,n B I,g A I,j E B,j E D,e J T,u2,g G B,q5,t0,w5]), ([N D G J,P D G M,P E F L,P J O Q,N O Q S,P A B D,P B F I],[a1,a0,a2,a4,a3,b8,a7,a6,h J I,t0,a L O,w5,n4,q5,c1,j B L,e F R])
]
private def rsT14 : List (List Lit × List Cid) := [
  ([P D G J,P B F I,P D E M,P R S T,P Q S T],[a1,a0,a8,a2,a4,a3,a5,m T Q,n B F,n5,b8,a7,a J Q,b4,g F B,h T R,a6,a F G,j5,g7,e0,e I A,a J R,h J I,f O F,c1,n B J,g F Q,e F R,b S I,y2,j D L,j D O,e J T,c F O,f A Q,f O M,g G B,f T R,b G M,j B L,y7,e D F,f S E,m B A,c O I,g A D,j K D,j K R,a O A,g A R,a O F,e J S,e S I,h M A]), ([P I L Q,P M Q S,P B D G,P A B D,P Q S T,P D I L,P L Q R,N D G M],[i Q G,i I L,e R Q,l O Q]),
  ([N J K Q,P B D G,P A B D,P Q S T,N F I L,P L Q R,N D G M,N I J M,P L O Q],[a1,a0,b0,a2,a4,a3,d L O,l O S,a7,b5,e D Q,c B O,a6,e J R,c1,f G R,g S E,h E F,d D B,n B M,e E D,m D E,m D M,l O K,i Q F,e R Q]), ([P D I L,P B D G,N F I L,N K M Q,P A B D,P Q S T,P I L Q,P L Q R,N D G M],[a1,a0,a5,n B M,a7,i E A,l T S,e D T]),
  ([P B F I,N F I L,P Q S T,P D E M,P R S T],[a1,a0,a2,a4,a3,a5,m T Q,n B F,n B L,b1,f5,b8,a7,e I K,b4,a6,a F G,a L G,j5,g7,e0,e I A,c6,t0,c J O,d6,n B J,c I M,b S I,e I Q,o7,e J T,g S B,n B K,y4,i A J,j D B,e F R,e F T,c1,c G Q,f G R,n B O,h E F,g S Q,d D A,c E R,e E D,n B Q,d D B,l O T,l Q A,g T J,i Q E,l T S,e R Q,e G A,l O L,m A Q]), ([N D G M,P I L O,N O Q S,P E F L,P D F I,P F I K,P D E M],[a2,a4,a3,a5,i A K,y4,a6,d L E,j D B,o7,e F R,g S B,l Q A]),
  ([P B D G,P F L O,P E F L,P J O Q,P D G M,P A B D],[a2,a4,a3,w5,x3,a6,f M M,q5,j B L]), ([N G J O,P K Q S,P E M R,P A B F,P D E M,P Q S T,P E F L,P F L O,N B D G,N F G J],[a2,a4,j B L,d G D,f S E,g K Q,h B E,m B A,f B D]),
  ([P K Q S,P E M R,P E J K,P D F J,P Q S T,P J O Q,P A B F,P D E M,P E F L,P F L O,N B D G,N F G J],[a0,a4,a3,a5,n D A,a6,j D B,g L G,q5,d0,f A J,f S O,m B A,f T K,g D L,h D A,d G R]), ([P J K Q,P E G M,P A B F,P K Q R,P E J K,P E F J],[a0,a2,a3,f T R,g K B,g L A,l I B,d G R,d0,h D A,f A J]),
  ([P F L O,N B F I,P E F I,P Q S T,N O Q S,P E F O,P D F J,P A B F,P D E M,P E F L,N F G J,P E F J,P D G M,P A B D,N J K O],[a1,b0,a2,a4,a3,a5,a I R,j D L,b S I,y2,e O F,a6,j D B,a I S,e J T,c F O,g A I,g K I,a B M,g E D,n B T,n D D,c I A,x6,b G M,y7,c G T,j E E,e D F,n D B,a J T,j K R,j K T,d I E,c T D,m B A,m T S,f S E,f S O,d E S,q5]), ([N F I L,P D E M,P Q S T,P R S T],[a1,a0,a2,a4,a3,m T Q,n B F,n B R,b1,a6,a F G,a L G,j5,c S I,g7,d3,e0,h4,a J T,x5,f1,b I T,c6,d6,g J I,n B J,o4,u2,y2,n B S,c F O,n D E,g D I,d I A,d I B,l O S,l R R,g S Q]),
  ([P D E M,P Q S T,P R S T],[a1,a0,a2,a4,a3,a5,m T Q,n B F,n D F,a7,b4,a6,g7,e I A,c0,g A I,j E E,x6,g T R,c1,j A F,g K Q,f S F,d0]), ([P Q S T,P R S T],[a1,a0,a2,a4,a3,a5,n B F,n D G,n5,b4,a6,e I A,a F R,d A A,h T J,h L A,g T E,a F Q,u3,b T F,b D T,e J T,a J K,a M E,x3,d0,d B I,g L G]),
  ([P K O Q,N D E M,P R S T],[a1,a0,a8,a2,a4,a3,a5,d2,n5,b8,u9,a7,b4,c B G,h T J,d A A,h L D,a6,d8,h L A,b L M,c0,h L E,u3,c F Q,g S G,b F E,h K T,b D T,a K F,c B M,h Q D,g A F,g L S,a M E,e J O,x3,a J F,c T Q,d J D,z8,d0,c T A,f F M,j3,d B I,j1,t0,g L O,b A I,g K Q,g L K,g L G,d J B,q0,a I S,b Q E,d B O,g L D,q1,a F E,h G I,m8,g G R,g4,h T E,d G E,j L S,h K R,x5,j R G,h D I,v1]), ([N D E M,P R S T],[a1,a0,a8,a2,a4,a3,a5,n D J,b1,n5,b8,u9,b4,h T J,a F R,d A A,a6,c3,c6,h L A,b L M,a F Q,u3,l7,h K T,b D T,b L O,b O J,a J K,a M E,b M E,e J O,e J Q,x3,a J F,z8,d0,f F M,g M D,t0,b A I,g K T,u2,a I S,n2,a F E,b T S,j M D,j M J,g4,h L B,h K S,h G G,c O B,d G R,q7,h T G])
]
private def rsT15 : List (List Lit × List Cid) := [
  ([P G J L,P E G J,P R S T],[a1,a0,a2,a4,a3,a5,v2,b1,a7,b5,m5,g K Q,g K S,a6,m D F,c1,e J L,f0,j K M,j E K,g A R,g A I,l T T,q3,e J J]), ([P A D E,P E M O,P R S T],[a1,a2,a4,a5,v2,d8,f A S,f B A,l G B,m A O,e J A]),
  ([N I L Q,P E M O,P R S T,N K O R],[a1,a0,a2,a4,a5,d2,v2,b5,d8,c K M,t5,e L O,m A B,h5,g A J]), ([P E M O,P E G J,P R S T],[a1,a0,a8,a2,a4,a3,a5,v2,n D L,n D M,b8,f F E,f S E,g K M,g K O,a6,a O E,a D J,c K S,c O G,g A I,a O D,c Q F,b A I,c F A,b A J,c3,g J I,l7,g F F,b G J,d G B,b O J,n D O,h B E,e J O,n6,b G A,x5,h M A,q4,w4,l G B,m A O,e J A]),
  ([P E G J,P D J K,P R S T],[a1,a0,a8,a2,a4,a3,d2,v2,n D L,n D Q,a7,b D F,f S E,g K Q,g K S,a6,j E J,b D E,c K S,z8,c T B,c1,b S I,c3,y2,e R T,b A I,q0,m D J,b A J,q1,t3,g J I,g A R,b G J,d G B,j K L,j K O,e B R,l Q E,e B G,j K Q,e B D,j L D,m8,j K K,c T L,j D T,e E K,f A Q,h B E,x5,h M T,h O O,i S L,h L R,e S G]), ([P E F I,N I O Q,P R S T,N A D G,P M R S,N G K R,P B E G,N E F L,N O R S,N B D J,N E G J,N G J O],[a1,a0,a8,a2,a4,a3,j B K,d D J,b7,b8,b A J,e B D,b4,e0,e E K,h J S,c0,c M B,f Q L,e S S,e B Q,j I O,d7,h B I,h E A,i Q J,a E G,f E E]),
  ([P F I O,P A B D,P M S T,P O Q S,P B F I,N G J O,N B D J],[a8,a2,a4,h O S,h M T,a J Q,h M E,f O F,e S J,e B G,i T Q]), ([N J K R,N B D J,N G J O,P R S T,N A D G,P M R S,P B E G,N O R S,N E G J,N F I O,P D G K,P I L O],[a1,a3,e J A,l Q B,a6,g G O,e F T,l Q E,j B L,d O R,n D S]),
  ([P A B D,N G J O,N G M R,N O R S,P I L O,P B F I,P M R S,P R S T,P D G J,P D J K],[a1,a0,a2,a4,a3,c J M,d2,a R L,n D R,b7,b8,a7,a T L,e R T,f D E,g F B,a6,c J K,d E S,g I T,c1,q0,n D T,e E K,n E A,i S A,e S G,f E K,h M A,a E I,l Q F,l Q I,e F T,d O R,j B L,h J S,c M B,h E A,h F Q,d7,j I T]), ([N G J O,P M R S,P R S T,N O R S,N F I L,N B D G,P B F I],[a1,a0,a8,a2,a4,a3,a5,d B I,h6,b7,b8,a7,a J Q,b F T,b4,g S D,a6,j1,f D E,n D R,f O F,g F S,c1,g G R,b B T,d M O,e B R,e D R,b O D,n E B,a B D,j5,c L L,h B D,c O A,w2,h M E,f R D,j B K,f M A,l Q I,e E K,d R I,i R T]),
  ([N F I O,N G M R,N I O Q,P B E G,N A D M,N E F L,N B G J,N O R S],[a1,a0,a2,a4,d O R,e E K,b7,b8,h G E,h K A,c M B,h E I,h F Q,d7,j I T]), ([P B F I,P K O R,P R S T,N B D G,N F I L],[a1,a0,a2,a4,a3,a5,d2,h6,n5,b8,u9,a7,b4,a6,j1,n D R,a J R,t0,c0,h J O,a R L,g F B,g F E,g F F,c1,m D J,b S I,c3,e D R,q0,t3,g G I,q1,g F S,g G R,n E D,b L O,i S B,l G S,f E K,f M A,h L L,h M A,h M D,h M E,l Q F,e6,e F T,j B Q,n E E,h Q A,j B O,h F S,w2,h B R]),
  ([N F M R,P I O R,N A D M,P B E F,N E I L,N I O Q,N B F G,P J O R,P G J O],[a1,a0,j T I,b7,h J Q,j8,d7,h F O,j I J]), ([P I O R,N A D M,N B D G,P M R S,P R S T,N F G L,P B E F,N E I L,N I O Q,P J O R,P G J O,P A B F,P F I O],[a1,a0,a2,a4,a3,a5,b7,e4,j1,a E F,g G R,j R D,h F R,n E G,g E Q,a O S,h T R,f3,c Q F,b G I]),
  ([N D F M,P D E I,N B D G,N F G L],[a1,a0,a2,a4,a5,b7,h T R,j1,j3,a O S,b G I,f3]), ([P F G J,P G J O,P D F M,N O R S,N B D G,N F G L,P K O R],[a1,a8,a2,a4,g5,f F S,x7,b S I,c R O,g4,t3,h S D,j T I,c L L,c8])
]
private def rsT16 : List (List Lit × List Cid) := [
  ([P B E I,N A D M,P A B F,N G K O,P E I O,N F G J],[a1,a0,a2,a4,h O T,b7,b4,h J Q,c0,a D B,h F S]), ([P D G J,N F M R,P J O R,P B E F,N E I L,P A B F,N O R S,N B D G,P R S T,N F G L,N I O Q,P G J O,P F I O,P K O R],[a1,a0,a2,a4,a3,d2,f D G,i S B,j T I,a7,a R O,g F F,b4,g F B,a6,u4,c3,c0,g G B,g G I,q1,b Q E,f E K,n E I,d T G,n E L,j8,h B G,h F O,u0,j I K,h G D,d F R,h D S]),
  ([N F M R,P J O R,P B E F,P R S T,P D F J,P G J O,P K O R,N E I L,N B D G,P A B F,N O R S,N F G L,N I O Q,P F I O],[a1,a0,a4,a3,a5,d2,n E M,b7,a6,j1,u4,l0,z5,e6,j8,e T L,g D L,g D Q,c3,q1,g G R,q5,v1,i R O,f E K,a E F,h F O,j7,j I K,d F R]), ([P F J K,N M R S,P O Q S,P K O R,P D F J],[a1,a4,g D Q,g D L,c3,q1]),
  ([P G J O,N I O Q,P B E F,N B D G,P R S T,N E I L,N O R S,P K O R,P F I O,N F I L],[a1,a0,a8,a2,a4,a3,d2,n E F,b1,b7,b F T,e4,u4,x5,b I T,c6,n E J,u2,n E K,f3,m1,d6,o4,g D G,q6,t3,n E O,g E Q,n E Q,e6,l0,g F B,g F F,q1,e E Q]), ([N F G J,P M R S,P R S T,P B E F,P F I O,N O R S,N G J O,N E I L,N F I L,P A B F,N B D G],[a2,a4,a5,c R Q,d G D,d M O,d B I,j1,a D A,a F S,f D E,g G R,e T T,d6,h B G,j8,h O R,d T G,i R L,j R D,f E K,h F R]),
  ([N I O Q,P B E F,N O R S,N B D G,P R S T,P F I O,N E I L,N F I L,P K O R],[a1,a8,a2,a4,a3,d2,b J K,n E F,n E R,b F T,e B D,e4,u4,a J O,x5,l7,d B I,b M B,n E J,a G M,c3,g F B,b O D,d D G,q1,g E Q,n E S,e T I,x7,j L M,j T G,y5,g4,e J A,h S D,m R Q,c L L,d T G,e Q E,e Q K,l2,l E A]), ([N E F I,N O R S,N F I L,P F I O,N B D G,P R S T,P K O R],[a8,a3,b B F,d E D,b F T,a6,b B D,e4,n E T,n E J,g D K,j T O,a O G,d6,c L L,c8]),
  ([N J K O,N M R S,P O Q S,P D E J,P F I O,P E F I],[a1,a4,j D K,c3,f T K,q1]), ([P J K O,P D E J,P E G M,P A B E,P K O R,N E G J],[a0,a2,f T O,f O R,l1,i9,e S T,a J G]),
  ([P D E J,P J O R,P R S T,N E G J,P A B F,P F I O,P E F I,P D G M,P A B E,P K O R],[a1,a0,a2,a4,a3,a5,d2,v2,a L S,j B K,b7,b4,a6,j B T,b B A,c0,g J T,n F D,u4,c3,j D K,n F B,e T E,f S M,g A R,q5,y8,j K I,d F R,j B O,v1,i Q T,h D O,f E K,h G B]), ([P M R S,P K O Q,P A B F,N D E J,P F I O,P E F I,P D E G,P J O R,P D G M,P R S T],[a1,a0,a2,a4,a3,a L R,a M B,g G R,b7,b4,a6,j B K,g A R,b B A,c0,y8,q5,j K I,j B O,v1,f A I,h D A]),
  ([N M R S,N D E J,P A B F,P E G M,P D E G,P J Q S,P G J Q,P O Q S,P K O R,P D F J],[a0,l J F,n E Q,f A J,d G R,h D A]), ([N O R S,P F I O,P K O R,P R S T,N B D G,N E M O,N F I L],[a1,a0,a2,a3,a5,d2,h6,n E F,n F A,b1,b8,a6,j1,n D R,x5,a I R,j B T,b I T,j E B,g J T,d0,a I S,t3,m2,u4,a B M,a F E,e K G,n F E,o4,a L L,d B J,n F G,f S M,n F F,l1,c3]),
  ([P O R S,P I L O,N B D G,P K O R,P R S T],[a1,a0,a2,a4,a3,h6,h A G,h A K,m D J,b1,b7,b4,n D R,d B O,g F E,e J E,c0,d0,z5,f D K,f S I,a D K,j B R,j B S,j8,c O L,j7,f T M,i9]), ([P M R S,P A B F,P R S T,P F I K,P I O Q,N B D G],[a1,a0,a8,a2,a4,a3,a5,d2,h6,a7,b L K,g S D,a6,j1,l Q E,c1,g G R,g I Q,q0,l G S,l S A,d B D,j6,j R A,i R S,h F R,f E K])
]
private def rsT17 : List (List Lit × List Cid) := [
  ([P K O Q,P O Q S,P I O Q,P R S T,N B D G,P I L O,P D E J,N M R S],[a1,a0,a2,a4,h6,q1,f5,b7,g S I,f T K,g F B,i Q I,i9,j D M,a R J,z5,d B D,j8,l L I,j7,f D S]), ([N K O Q,N I K O,P I O Q],[c A E,c A D]),
  ([P L O Q,P J L O,N B D G],[a1,a0,a2,a4,a3,a7,a6,g S S,c1,j3,g F B]), ([P K O R,N F I L,N B D G,N E M O,P R S T],[a1,a0,a4,a3,h6,d2,n E F,b1,b7,b8,n D R,x5,f1,c6,b B T,d0,n F J,u2,n F I,b J A,b J F,d G O,f9,n F K,n F M,n F O,q0,q1,n F L,c T J,c T K,j K A,j B J,f S T,l L I]),
  ([N D E J,N M R S,N E M O,N K O R,N F I L,P J L S],[a1,a0,a3,b1,b8,c T K,b I T,c6,h J I,j L I,b B K,u2,c I T,b B F,n2,j E D]), ([N E G M,P E F I,N F K L,P D M O,P F K O],[a1,a0,a2,a4,a3,a5,b8,a6,d R T,j D A,f E F,c R E,h G E,h E L]),
  ([P B E F,P D M O,N J M O,P E F I],[a1,a0,a3,a T Q,b8,a6,a T R,f M I,h J S,e J O,a I J,f L M]), ([P B G J,N B E F,N E M O,P F L Q,P D M O,P A E G],[a2,a4,a3,e T T,h M E,a6,a B O,f L M,c M B,j G M]),
  ([N F I K,P F K O,P G J R,P O Q S,N M R S,P M O R,N B D G,N E M O,P F L Q,N F K L,P R S T,P J K O],[a1,a0,a2,a5,b1,b8,l7,j E J,c6,b O J,c R T,u2,j2,h D Q,t0,h J O,u6,n F S,n F T,n G A,a G Q,h B M,q4,h M A,e J O,e J S,j A B,b O M,e S K,l3]), ([N B D M,P I K O,P B E F,P R S T,P O Q S,P D F M,N M R S,P I L S,P I L Q,P F I K,N F I L,P I K M],[a1,a0,a8,a2,a4,a3,a5,a G K,b J D,h M B,b7,a6,j M D,g4,d6,x5,h L I,x7,i G D,a B A,d M I,n6,l J B,g E J,j A B,b I I,e T K,e S K,b I F,h J Q,v3,d F E,j B B]),
  ([N D M O,P I K O,N B D G,P D E I,P J K O],[a1,a0,a2,i F O,b1,b7,u6,c6,z5,d F E]), ([N O R S,N M R S,P R S T,N B D G,N F I L,N E M O],[a1,a0,a8,a2,a3,a5,d2,e A Q,n F Q,b1,b5,b F T,a6,c F E,c G E,e F M,y2,n2,b I T,m A B,c F Q,e K L,c G D,b J R,c I J,e E D,e G E,e O A,e J A,c I I,b M T,e E G,n G B,j E D,b B F,w2,d E D,b B D,e4,n E J,n G E,n G D,q4,f L M,h B D,n6,d M I]),
  ([N M R S,N F I L,N B D G,P R S T,N E M O],[a1,a2,a4,a5,n G F,d8,c I T,c F G,c J A,c F L,l G B,e J A]), ([P B E F,N B M O,P J K O,N D M O,N F I L,N B D G,P F L O],[a1,a0,a8,a2,a3,h Q O,b1,b7,b F T,u6,b B D,b I T,j3,l0,e4,b G I,e6,f3,i G F,m1,o4]),
  ([P B D M,N D M O,P R S T,N E M O,N F I L,N B D G],[a1,a0,a2,a3,a5,a I A,h6,n F Q,n G G,b1,f5,b8,a7,a6,n D R,y2,f M A,f Q B,b I T,c6,l T K,o5,d0,a T O,u6,a T J,a R J,c L M,t0,i S G,d B B,a B I,a J T,x5,u2,d G J,d G K,d G L,d G O,d I A,n6,l G R,g R M,l F T,l J T,f A B,d I D,d I F,i Q R,n G I,d E D,d E G,e3,j B T,j E D,j G R,e0,n2,e L A,f J B,i S J,j F S,m F K,m7,h I L,l O J,j J E]), ([N D M O,N F I L,N E M O,P R S T,N B D G],[a1,a0,a2,a3,a5,d2,v2,h6,n F Q,n G G,n G J,b1,f5,b8,u9,a7,a6,j1,c K M,n D R,y2,g A R,a I L,d D T,b I T,c6,l T K,o5,g G R,m D T,d0,l7,u6,a I K,b F O,b L O,a R J,t0,l G S,d B B,a J T,x5,u2,d G J,d G K,d G O,d I A,l G R,g R M,n G I,d I D,d I F,d E D,d E G,e3,j B T,j E D,j I A,e0,n2,e L A,f J B,l I B,j F S,m F K,m7,h I L,l O J,j J E])
]
private def rsT18 : List (List Lit × List Cid) := [
  ([P M O R,N B E F,N J O Q,P R S T,P E F K,N E M O,P E F I,P D J K,P M R S,N K O R,P D M O],[a1,a0,a4,a5,d2,n D R,c I S,t6,g J G,b1,b8,b5,a T L,i0,f E K,f M A,e F M,n2,c6,j E B,m A B,b A F,a I J,j D A,j E D,t3,e G E,c R T,u2,h B M,h J O,e S K,h F Q,c M B,h B O,j G F,h R G]), ([N B E F,N J O Q,P R S T,N E M O,P D J K,P M R S,N K O R,P D M O,N F I L],[a1,a0,a2,a4,a3,a5,n D R,d E D,b1,b8,b5,a6,d8,d R L,b I T,j E B,o5,b O J,b J R,b T J,d E K,e K E,n G L,e J Q,l G E,h5,f R D,e G B,e0,j F D]),
  ([N M O R,P D M O,N B D G,P A E F,P B E F,P R S T,P I L R],[a1,a8,a2,a4,a5,e D A,d8,l F T,l G B,d M I,e J A,h B D,h L I,m A O,w4]), ([N F I L,N E M O,N B D G,P R S T],[a1,a0,a8,a2,a3,a5,h6,n F Q,n G G,n G K,b1,b7,u9,b F T,a6,j1,y2,c6,g G R,l7,b L O,b O J,q5,b M E,n G M,n F T,b B F,w2,j2,d O O,b B D,n G O,e4,t6,g J G,n E J,f E K,f M A,n2,g E Q,b T S,j M D,b L A,h M B,u7,x5,h F R,h J Q,j8,d F E,h F O,j B B]),
  ([P A B E,N F M O,P I K O,P B E F,N A D M,N A D J],[a1,a0,h F O,b1,b7,j B B,c6,h E A,d F E]), ([N B E I,P B E G,P G O R,P D R S,P R S T,P I L Q,N B D M,P D F G,P I K O,N F M O,N E F G,N A B E],[a8,a3,c M G,j8,c Q S,a6,j A O,j B B,g B R,h F A,j F Q,e S K,m9]),
  ([P D F M,P M R S,P F G M,N B D M,P D R S,P R S T,P I L Q,P I K O,N E G I,P B E F,N A D J,N O R S,P J L S,P J K R,P M O Q,N A D M],[a1,a0,a8,b0,a2,a4,a G K,g E Q,h L I,b1,b7,d5,g R T,g4,j T G,c6,b L A,b T T,b A L,x8,n G R,e6,l J O,c M E,h M D,n G S,h J Q,h L O,h F R,c R J,h B Q]), ([P M R S,P D F R,P R S T,P D M R,P F G M,N B D M,P D R S,P I L Q,P I K O,N E G I,P B E F,N A D J,N O R S,P J L S,P J K R,P M O Q,N A D M],[a8,a R I,n G T,a Q D,a R F,c O Q,b L D,f D B]),
  ([N D F M,P E G M,P R S T,P M O Q,P O Q S,P D F R,P B E G,P D J K,P J K O],[h L F,i B J,f J R,l D J]), ([N B E I,N A B E,P J L S,N E F G,P D R S,P R S T,P I L Q,N B D M,P I K O,N O R S,P J K O,P M O Q,P O Q S,P D F R,P D J K],[a8,a2,a5,c M G,c J Q,n D R,j D E,c M F,n I B,a G K,g E J,g4,u7,n G S,x8,l J O]),
  ([P B E I,P F G M,P J K O,N B F J,P G J R,P M O Q,N M R S,P I K M,N B D M,N B D G],[a1,a0,a2,a4,a3,h L O,b1,b7,a6,c6,z5,c R J,h T R,u6,h B Q,g E J,f E F,u7,h F R,h J Q]), ([N K O R,N B D M,P B E F,P R S T,N O R S,N B D G,P D M R,P D M O,P G I L,P F I K],[a1,a0,a8,a2,a4,a3,a5,d2,v2,c G E,n2,e M E,h6,b1,b5,b4,a6,j1,d8,c G D,f M J,j M D,a T L,m A B,c F Q,b T T,e J A,b A I,b G L,h L I,c I J,t5,e O A,b M T,h L J,c I I,n6,e6,e J M,f E F,i O F,j A B,h M D,a D M,a E I,n I A,n I E,n I D,a A Q,n G R,e S K,g E J,a G L,a O S,g4]),
  ([P M O Q,P A B E,N E G K,N D F M,P M Q S,P F M O,P D G M,P R S T,P D M O],[a1,a0,a8,a2,a4,a3,a O S,a Q B,d2,v2,a7,h T R,y3,a6,g4,d J J,a O B,f E F,i O F,a E F,e Q M,j7,l D E,l D J,i9,u4,e M O,q0,h T Q,l G S,g T R,a M T,d E T,j F L,e S T]), ([N M O Q,P B D F,P F J K,P F M O,P A B D,P A D F,P R S T,P K O R,P D J K,P G J Q,P G J L,N K M Q],[a1,a0,a2,a4,a5,c F A,b1,b5,b I D,d8,q3,c3,l F K,e O R,e J J,e J K,l7,i O A,d J M,l T M,b M M,e Q M,e Q O,l D B,l E L,m B K]),
  ([N D F M,N B E I,P R S T,P F M O,N B D G,P D M O,P F J K,P K O R,N K M Q],[a1,a0,a8,a2,a4,a3,a5,d2,h6,b1,a7,b4,h T R,a6,j1,e M S,n D R,c0,c L M,j3,d B J,a O S,d0,c O Q,g4,h T L,n I I,f E F,i O F,n I G,a E F,a G L,e Q M,c M J,e S K,l D J,u4,q0,j F J,g S S,g T R,e J G,c Q I,m B Q,j A A]), ([P D F M,N E F G,P K O R,N K M Q,P F M O,N B D M],[a1,a0,a8,a2,a4,a3,a5,a G K,b5,a6,b I D,g4,g E J,x7,c F A,l F K,b G O,c3,u0,b M M,g B J])
]
private def rsT19 : List (List Lit × List Cid) := [
  ([P F M O,P K O R,P R S T,P D M O,N B D G,N K M Q,N B D M,N E M O],[a1,a0,a2,a4,a5,h6,b B Q,b7,b I D,n D R,b A T,b A K,n I K,e6,h T R,n I J,z5]), ([N M O Q,P K O R,P D F G,N B D M,P B E F,N K M Q],[a1,a0,a2,a5,c F A,b5,t2,c3,l F K,h L I,l7,u0,b M M,g B J]),
  ([P B E I,N B D M,P F I L,N O R S,P K O R,N F G J,N B D G],[a1,a0,a2,a4,a3,h6,n5,b7,a7,b4,c B G,h M E,a6,a J L,z5,h J Q,c0,h L R,h L S,a R L,g F B,g F F,h L T,c1,d T K,d T Q,g G I,j L S,n7,m8,h K L,g F K]), ([P E F G,N G M R,P B E F,P D G J,N O R S,P F I L,N G K O,N B D M,P D E F],[a1,a0,a2,a4,a3,a5,h L I,b1,a7,g F B,h M E,a6,h1,c1,m8,f0,j R I,g F K,d Q Q,h K K]),
  ([P D G J,P J O R,P B E F,N A D M,N B E I,N O R S,N B D M,P F I L,P D E F,P D F M,P R S T,P D G M,P K O Q],[a1,a0,a8,a2,a4,a3,a5,a E B,m T Q,b1,a7,a R O,b4,g F B,a6,c O Q,c0,g G I,c1,a O O,x7,b Q E,f0,q0,g E F,q1,g E Q,g G R,n I Q,c Q S,x8,d M O,u0,o9,g F K,g G B,h G D,b G S,m8,h G A,j A S,j8,h D S,h F O,d F R,j I K]), ([N G K O,N E F G,P B E F,N A D M,N B E I,N E F K,N O R S,P G J L,P G J O,P D F M,P R S T,P K O Q,P D F G,P J O R,N B D G],[a1,a0,a2,a4,a3,a5,d O A,d2,g B D,b1,a7,b4,a6,o9,a O R,c0,g E F,g B E,h G D,c1,f0,q0,q1,g B M,g E Q,l I D,q5,m8,j A S,j8,h D S,h F O,d F R,j I K]),
  ([N E F G,P K O Q,P D F G,P R S T,N B D G,P B E F,N A D M,N B E I,N E F K,N O R S,P G J L,P G J O,P D F M,P J O R],[a1,a0,a3,a5,d2,n I S,a7,a6,o9,g B I,y8,u0,b I I,g T R,g D D,q0,l L T]), ([P G K O,P F J K,P K O R,N B D F,N F G M,N B D G,P R S T,P K O Q],[a1,a0,a3,a5,d2,b1,a7,a6,j1,g G I,y8,u5,g G R,g T R,f0,q0,j M G,n E Q,o4]),
  ([N L O Q,P F J K,N B D F,P K O Q,N B D G,N F G M,N E F I,N D G J,P R S T,P L O R,N I L O],[a1,a0,a5,j3,c G S,x6,b1,j1,c F Q,f0,j M G,l I D,o4,g G R,n E Q]), ([N J K O,N B E I,P B E F,N B D G,N E F I,N O R S,P R S T,P F I L,N B D M,N A D M,P D F M,N J M O],[a1,a0,a8,a4,a3,a5,e M E,d2,a E B,a G K,b S I,c3,b1,a7,g7,a6,j1,c O Q,t3,a E F,n I R,c L M,c Q F,c Q G,l0,e6,d Q I,b J T,h L K,n I T,b A O,h L I,h1,j M I,n J A,m8,c Q D,c Q J,n J B,g S S,c1,e J G,b K J,g D L,j T B,m B Q,g E I,c Q B,h R B,m A J,e S K,e J T,j A A,j M S]),
  ([N B D M,N E F I,P B E F,P D M O,N B D G,P R S T,N O R S,N K M Q,N E M O,P D M R],[a1,a0,a8,a2,a4,a3,a5,h6,d2,n G Q,b1,n5,b5,a6,j1,a T L,i6,c6,b J E,n I F,c F O,n I L,a R B,a R E,a G K,g4,x7,n I M,n I O,f E F,g I S,a E B,a E F,n J D,l7,g F F,g I L,l1,b M M,c L M,h D J,l0,e O A,g B J,c O B,e6,j A B,g D Q,j M F,j T D,j T Q,e S K,f M E,g D D,v3,h R J,u0,j B E,e L D,y0,i9,l L L,t5,i5,j G A,j8]), ([P B D M,P M O R,P G I L,P D M O,N B D G,P R S T],[a1,a0,a2,a4,a3,a5,t6,q4,d2,b5,a6,f M A,c L M,f L M,g F B,n6,l T T,t5]),
  ([P M O R,P B E F,P D M O,N B D G,P R S T,N E M O],[a1,a0,a4,a3,t6,h6,g J G,n G Q,b8,a6,a T L,i6,o7,n J F,g I G,a I J,n J E,h J S]), ([N M O R,P G I L,N Q R S],[a1,a0,a2,a4,a3,a5,b5,a6,d8,c I M,h5,n6,o6]),
  ([P D M O,N G K L,P F G M,P G K O,P J K O,P L Q S,N B D G,P R S T,N E M O],[a1,a0,a8,a2,a3,u5,n G Q,b5,j E J,a6,i6,d0,o5,n J I,g J G,n J G,m A B,d E A,v4,f S J,l1,a D K,j A F,f Q O,c O E]), ([N B E F,N J L Q,N D G J,P B E G,P D G K,P G K O,P M O R,P R S T,P D G O,P L Q S,P J K O,P F G M,N E F I],[a1,a0,a2,a4,a3,a I Q,n8,b1,b5,m5,g7,f Q O,f Q R,l1,i3,m A B,m D F,f J B,g I B,e J L,h I I,h I O,j J G,j7,d F O])
]
private def rsT20 : List (List Lit × List Cid) := [
  ([P E F G,N G O R,N D F J,P J Q R,N B D G,N D M O,P D E F,P D E G],[i F F,a K L,j R Q,m1,d A O]), ([P O R S,P F J K,P R S T,N D M O,N B D G,P D E F,N M O Q,P M O R],[a1,a0,a8,a2,a4,a3,a5,h6,b A A,d M B,f J B,g R D,h A M,h A T,b1,c S F,b5,m5,b Q S,n D R,i K M,o5,d K I,c E A,e G L,h J B,l F K,b Q R,d0,c F A,c D T,e K E,d B S,c3,d R L,g I B,h I Q,i G F,u6,b M M,n J L,c L M,j3,u0,q3,i F T,j4,g4,e Q K,h I E,l D Q,l E E,m D F,i L D,e J L]),
  ([N M O Q,N E M O,N B D G,P R S T],[a1,a0,a8,a2,a4,a3,a5,e A O,h6,d2,n G Q,b5,b4,b Q S,t2,o5,n D R,i6,l F K,c0,l F J,b Q R,l F L,d0,n6,n J I,u5,c D T,d B S,c F A,t5,d R L,c3,b M M,n J J,d D S,i F K,u6,d E T,j A F,c L M,j3,d B J,g7,q3,n J K,l0,e6,n J M,m A B,i S D,j T Q,l1,e S G,f M E,l T T,u0,g B E,c O Q,g4,c8,n I I,d K I]), ([N D F R,P J K O,N O R S,N Q S T,N B D G,N D M O,P D E G,P D G O],[a1,a0,a2,a3,h6,b1,b5,u6,a6,i O A,j3,i M R,n2,m A B,n G E,c I J,t5,e4,c I I,j F Q,e J M,i M M,l J O]),
  ([P D G K,P B D F,N O R S,P F J K,P R S T,P M O Q,N B D G,N D M O,P G K O],[a1,a0,a8,a2,a3,d2,a F S,m1,h6,a S I,b1,b7,a7,b5,a6,h J F,i A O,n D R,i G M,g G I,a O G,d0,d G E,c3,e O A,c L L,i F K,u6,n J Q,d E T,j3,a Q I,e Q M,l D F,l D J,i B G,u7,c8,h F F,f3,b I F,j T K,e4,m A B,c I J,t5,c I I,j F Q,e J M,l J E,l J O,f A F,h R O]), ([P D F R,P J K O,P G O R,N E F G,P B D F,P A B D,P D J K,P R S T,P E I K,N D F G,P G K L,P M O Q],[a1,a0,a8,a3,e Q M,e Q O,d2,n D R,a Q I,i A Q,b5,e I K,e I L,c O Q,a6,d0,l E G,z2,l M E,g I L,y0,h S B,e O A,t5,e4,l D F,l D J,j E O,j F Q,i B J,i Q Q,a E B,c8,f E K,l A R]),
  ([P J K O,P G K L,P R S T,N O R S,P E I K,N B D G,N D M O,N E F G,P B D F,P M O Q],[a1,a0,a2,a3,a5,d2,h6,m1,b1,n5,b5,e I K,u6,a6,a T O,n D R,i A Q,c6,l J R,c L M,d0,b I M,n J S,b I L,i O A,i O E,n J Q,a R G,n2,m A B,d B S,h M R,h M S,i E K,j D E,t5,j T M,t3,c O B,e4,i M L,j G G,l J G,i M O,f G Q,h D B,h G M]), ([P B D F,P G K O,P R S T,N O R S,N B D G,N D M O,N E F G,P M O Q],[a1,a0,a8,a4,a3,a5,d2,a F S,h6,b1,b7,a7,a6,j1,o9,h J F,n D R,c6,a O G,b A K,c L L,e6,n J R,a R L,u5,z5,g T R,d F E,q0,n J T,c3,y8,l L T,b I I,g G R,l E G,q1,e Q O,i M T]),
  ([N G M R,N D F J,P R S T,N D M O,P D F G,P E I K,N E F G,N O R S,P J K O,P G K L],[a1,a0,a2,a3,b1,n5,e I K,l1,c6,l J G,l J R,n2,i F O,j A O,e9,f B J,i R F,q7,e S G,c O B,h O G]), ([P I K O,P I L Q,P G Q S,P A B D,P R S T,P D F G,N E F G,P F M R,N F M O,P E I K,N B D G,N D M O,P J K O],[a8,a3,j B B,i F O,d E A,e4,v3,j E O,e S K,i T S]),
  ([P E I L,P F M R,P R S T,P A B D,P D F G,P G Q S,N F M O,P I L O,P I L Q,N E F G],[a8,j B D,j E O,d E A,i T S,v3,e S K]), ([P J K O,P D F G,P R S T,N F M O,N E F G,N O R S,N B D G,N D M O,P G K L],[a1,a0,a8,a2,a5,d2,b1,c B I,b7,b5,e I L,c Q S,d M J,g B B,u6,o9,c6,n F O,l M E,b A L,c L M,z5,q0,e6,d F E,i G F,n K B,b I I,f B F,b I F,g D D,a D F,l L I,y0,t5,c A O,n K D,n K E,n2,b E I,j8,c O L,i5,f T O,i9]),
  ([P G K O,N O R S,N E F G,P R S T,N B D G,N D M O,P M O Q],[a1,a0,a8,a3,a5,d2,n K A,a7,a6,j1,o9,g4,a O S,i F T,g E J,u0,g T R,n K F,q0,c3,y8,l L T,b I I,g D D]), ([N E I L,N F G L,P R S T,N B D G,N O R S,N E F G,N G K O,N B E I,P D F G],[a1,a0,a8,a2,a4,a3,a5,d2,v2,c Q T,d E B,d O A,e G M,a J M,j8,d F F,d F G,f5,d M I,d M J,b4,x7,e4,a6,o9,b F S,a J E,a B J,l F B,n6,b L R,c0,x8,d M O,a M K,n E J,g R G,g A I,q6,b G S,f B E,g B E,d I A,q0,n F Q,t3,e S Q,q1,b J G,n I S,g B M,g E Q,n F K,f E K,q5,n E O,i Q T,i5,d F R]),
  ([P D F G,N O R S,N E F G,N B D G,P R S T,N G K O,N D M O],[a1,a0,a8,a2,a4,a3,a5,d2,d B O,d O A,b1,b7,a7,d E A,d M J,b4,x7,a6,o9,a O O,b L R,c0,x8,d M O,d M R,q6,b G S,g B E,b M M,t3,c1,c3,b O Q,f0,q0,g E F,b O E,i G L,q1,i G A,c L M,z5,g B M,n K I,l I D,m8,j A Q,j A S,i R F,h L K,e S G]), ([N F M R,N G M R,P B D F,P A B D,N B F G,N D F K,P R S T,N O R S,N B D J,N E F K,P E I L,P K O Q],[a1,a0,a2,a4,a3,b1,a7,n4,a6,l A A,c1,j A S,f0,m8,i B B,l I D,a I I,d G B,d D Q,j T G,i8,i1,e J A,e Q K,l E A])
]
private def rsT21 : List (List Lit × List Cid) := [
  ([N G M R,P K O Q,N B D G,N G K O,P E I L,P B D F,P A B D,N B F G,N D F K,P R S T,N O R S],[a1,a0,a2,a4,a3,h6,d B O,b1,a7,b4,n4,a6,e R T,n D R,c0,c1,d0,f0,a L T,a L B,n K K,c8,h T L,h T R,j B R,j3,m8,l I D]), ([N L O Q,P G J L,N D F M,P F G R,P R S T,P M O Q,P B D F,P A B D,P A D F,P D J K,P K O Q,N M R S,N I L O],[a1,a0,a4,d2,j0,x6,b1,a T L,t5,q1,f0,a T K,f D T,i M T,a Q T,e Q M,e Q O,l D I,l E G,i B B,l L Q,j4]),
  ([P K O Q,P E I L,P A D F,P R S T,P F G K,P M O Q,P B D F,P A B D,N B D G,N G K O,P F G M,N B F G,N O R S],[a1,a0,a2,a4,a3,a5,d2,h6,d B O,b1,a7,b G E,b4,a6,j1,n D R,b K A,c0,d0,b J T,e Q E,n K L,b I I,b Q I,g G R,b I F,g G O,c8,h T L,h T R,j B R,j3,n K M,g Q K,g S S,c1,m A J,h S G,e J G,i M Q,u4,c T G,m B Q,e Q M,j F J,l D D]), ([P J K O,N G K O],[a2,b M M,l7]),
  ([P G J L,P D G K,N E I L,P M O Q,N B D G,P F G J,N D F O],[a1,a0,a2,a4,a3,b1,f5,b7,a7,b4,g M G,e4,a6,b E J,c0,a M K,c1,d T Q,i E M,j M M,z5,a R D,f G K,j8,h T Q,h G O,i9,j7]), ([N O R S,N E F G,N B D G,P M O Q,P F I K,P R S T,N D M O],[a1,a0,a8,a2,a4,a3,a5,h6,d2,n K G,b7,a7,b4,a6,o9,n D R,d B O,d O A,n K J,n K Q,c0,d0,a G A,a O I,c O Q,g4,c3,b G S,a L T,c M O,a O G,g A F,a G O,c L L,e Q E,n K O,a L B,e4,b B O,f3,d R F,g M G,e Q L,c1,n K R,n7,q0,j3,m R Q,q1,h T R,d T G,n F K,c8,e Q K,d D G,j T G,l2,e J A,l E A]),
  ([P D G J,P O R S,P R S T,N D M O],[a1,a2,a4,u6,g F E,y2,m D J]), ([N J K O,N G M R,P A B D,N E F G,P O R S,P R S T,N B D G],[a1,a0,a8,a2,a4,a3,d O E,c3,y2,b1,a7,d M J,b4,a6,g Q R,h A G,m D J,n F J,h A S,b G L,c0,h B A,l G S,d O A,e J E,b J T,c A O,g B G,o6,c O Q,m M F,f B O,i B B]),
  ([P B D F,N G M R,P G J L,N B D J,P D E F,P R S T,P O R S,P F J K,N F G J,P D F M,P A B D,N A M O,N B D G],[a1,a0,a4,a3,n D L,e Q K,h I E,m1,h6,b1,b7,m5,a6,d0,l D T,l E E,f3,o5,a K L,m D F,b L G,i L B,e4,n L A,e J L,b B S,h I Q,i L D,d A E,j4,a L J,o0,j F A,o6]), ([P E I L,N L R S,N D M O,P O R S,P R S T,P M S T,P A B D,P D F G,P G Q S,N E F G,P I L Q],[a8,a3,c I B,j E O,d E A,a6,c I D,i T G,o5,c G R,e S J,l B A,j0,h O A,j A Q,j F A,a Q F,b L F,g E S]),
  ([N E F G,N E M O,N B D G,P R S T],[a1,a0,a8,a3,a5,h6,d2,n G Q,n J O,b1,b7,a7,b5,m5,e I L,d E A,d J F,a6,j1,o9,n D R,c6,c I M,h B B,b A K,b J E,n J G,e6,n K S,c J A,f J B,g R D,h A S,m E I,n K T,c I T,e J E,a G S,c L M,j3,d B I,z5,g G R,j M M,n L A,b M M,i B J,i G F,n L B,g4,i F T,u0,h A B,i7,l M E,o6,n L D,b E I,j8,c T K,i F R,i9,i5,f B I,h I M,l O J,d O G]), ([P O R S,N E I L,P F I L,P E F G,P R S T,N B D G],[a1,a0,a3,a5,b B B,i6,b7,a7,a6,e0,h A S,o5,e7,n J I,h1,g J G,f Q R,i F F,n K T,l O J,z5,j R L,d F I]),
  ([N D G J,N O R S,N B D G,P M O Q,P D E G,P F I L,P E F G,N E I L],[a1,a0,a2,a4,a3,a5,d B G,i6,b B B,b1,n5,b7,e4,a6,c0,e0,c6,z5,f Q L,j8,d F E,d F F,d F G,d F J,j L S,h1,l J L,b A S,f Q O,f Q S,b A R,y8,j O I,c3,f S R,l1,n2,i E S,i F O,f D R,f E F,h D J,h F Q,c O B,h O M]), ([N E I L,N E M O,P R S T,N B D G],[a1,a0,a2,a4,a3,a5,h6,n G Q,n J O,n L E,b1,n5,a7,b5,b4,a6,n D R,b B B,i6,g J I,n L F,c6,c0,c I M,d0,b B E,e0,n L G,f Q L,a R L,g F B,c1,n7,j L R,j L S,h1,g G B,g G I,b A S,c3,b A R,g F F,u6,n2,m A B,f E F,n J G,d T B,h F T,a I T,n8,j O T,d F J,h F Q,l J L,f Q S,j O I,f S R,h O K,h O M,d G R,c O B,f R I,h D M]),
  ([P G K O,N A D M,P F I L,P E F G,N E G J,N O R S,N B E F,N Q S T,P E I K,N E M O,P D G J],[a1,a0,a2,a4,a3,a5,b1,n5,b5,a R O,b M L,h T J,d0,a6,c6,a D M,g G B,g G I,b J E,c3,g F F,n2,m A B,j D E,j E D,j M D,c I J,t5,n8,c O E,h F T,c I I,j O T,h F Q,e J M,d E R,l J O,f Q S,j O I,f S R,h O K,h O M,d G R,c O B,f R I,h D M]), ([P L O R,N G M R,N L O Q,N A D M,N B E F,N E G J,P F I L],[a1,a0,a2,a4,b1,h G E,f0,l I D,d E R,j A E,n8,h E T,h F Q,d F S,j J B])
]
private def rsT22 : List (List Lit × List Cid) := [
  ([P D M O,N O R S,P R S T,N E M O,P D G J,N B D G],[a1,a0,a2,a4,a3,d2,v2,e A Q,h6,n G Q,n J O,n L E,n L I,b1,a7,b4,g F B,i A M,a6,n J G,n D R,c6,c0,f E F,c1,a L Q,b E L,a D M,q0,a M Q,n L J,n K Q,c3,g A F,q1,g G R,n L K,m8,j E A,j L S,c O E,f Q L]), ([N B E F,P L O R,P R S T,P G L O,P D G J,P M R S,P B E G,N G M R,N E G J,P F I L,N E F I],[a1,a2,a4,a3,n8,a R O,b4,f D E,a6,c0,l I K,e S S,n L K,f E K,i S A,i S E,e J A,h E O,g G O,d F S,j I S]),
  ([N O R S,P D G J,N B D G,P R S T,N E M O],[a1,a0,a2,a4,a3,h6,d2,n G Q,n L E,n L L,b1,a7,a R O,b4,f D E,g F B,i A M,a6,n D R,u6,c0,c1,a L Q,d0,c3,f0,q0,a D K,g G I,i F S,i G L,q1,b D G,d E R,j A E,g G R,d R S,c O E,f Q L,j L S,m8,n L M,n I Q,f M A,i S A,i S E,e J A,h K E,g G O,d Q Q,j Q R]), ([P D G J,N E M O,N B D G,P R S T],[a3,n J O,n L O,a6,n K T,c I M,g J G]),
  ([N J K O,P D E F,N B D F,P F J K,P O R S,P R S T,N G M R],[a1,a0,a4,y2,b1,a7,h A G,m D J,h A S,b Q E,g D O,e J E,m F A]), ([P B E F,P O R S,P R S T,P E F G,N D M O,N G M R,N D G J,N B D G,N B M O],[a1,a0,a2,a4,a3,a5,a I O,l0,h Q L,b1,m5,a I M,d3,e6,a F S,n L R,i G F,j M F,o4,f M F,i3,l O J,m D F,j R M,e J L]),
  ([P F J K,P D E F,P O R S,P R S T,N D M O,N B E F,P E F G,P J K O],[a1,a0,a5,i F F,b K D,m5,j M F,b K B,f Q R,i F I,l O J,d E K,j R R]), ([P D E F,P J K O,N G M R,N D G J,P F I L,N B D G,P O R S,P R S T,P E F G],[a1,a0,a3,n K Q,i6,d B I,a K O,b8,b5,a6,a K L,e3,q5,o5,m1,n J I,f J B,f Q J,g J G,n L S,n8,n L T,d A K,d E F,a K T,i F G,i F R,j O T,i9,o6,j7,i7,h I O,u5]),
  ([P J K O,N G M R,P F I L,N E M Q,N D G J,N B D G,P O R S,P R S T,P E F G],[a1,a0,a3,n K Q,i6,j3,n M A,b5,a6,n D L,g7,o5,d0,j I B,n J I,o6,g J G,i7,i F K,j A F]), ([P O R S,N D G J,N B D G,P R S T,P F I L,P E F G,P M O S],[a1,a0,a2,a4,a3,a5,j3,d B G,d B I,h6,c K J,d2,v2,i6,c I T,b1,u9,a7,a6,j1,n D L,c0,c K G,c K M,g A R,g I I,b L O,h A S,o5,g G R,d0,m D S,c1,e J E,n J I,l G S,a K L,b F O,b O E,f J B,m1,n M B,h J A,c3,y2,y8,m D J,n F J,b Q D,d B O,f S I,g B G,i3,c A O,f D K,j L T,m E M,o4,m E T]),
  ([N G M R,P L O R,P G J L],[a1,a0,a2,a4,a3,l I D,b1,a7,n4,a6,f0,c1]), ([N D F J,N F K L,P R S T,P E F G,P M Q S,P D E F,N K R S,P L O R,N B D G,N D G J,P K O Q,N I L O,N J M O],[a1,a0,a4,a3,a5,d2,a K O,c L M,j3,d B G,d K B,b1,z4,b8,a7,m5,a6,a K L,n M E,c0,b J T,b S R,h R S,c E O,m1,f Q O,f Q L,o4,y1,n J A,n J B,j M G,d B O,c1,m A J,e J G,f R Q,j T B,e J T,m B Q,d E K,j M S,h R B,j A A,e S K]),
  ([P L O Q,P D G K,N B D G,P D E F,N Q S T,N D G J,P D F J,N K R S],[a1,a0,a4,a3,d B G,a K T,b8,a7,a6,c0,e3,c1,f D I,f T K,g D L,i9,e6,j7,l0,n8]), ([N G K O,P K O Q,N B D G,N D G J,P R S T,P D E F,P E F G,N J M O,N O R S,P F I L],[a1,a0,a4,a3,a5,d B O,j3,d B G,d2,a K O,v5,b8,a7,a6,j1,c0,a K L,e3,o7,f Q L,m1,g G F,j L S,j M A,e M S,m8,n M E,b Q I,f Q O,g G R,g G O,n M F,a K T,n M G,x6,n J B,q1,e6,f D I,f T K,l0,i9,n8,j7]),
  ([N J K O,P D E F,P R S T,N B D G,N D G J,P E F G,N J M O,N O R S,P F I L],[a1,a0,a4,a3,a5,m T Q,a K O,e M E,e D J,c3,a7,a6,j1,a K L,e3,n M I,m1,g G I,y8,u5,a S S,f Q O,g G R,g T R,n J A,q0,d A K,e6,l L T,q1,a K T,l0,f D S,f T K,n8,i9,j7]), ([P G M R,P J K O,P R S T,N D G J,N B D G,P D E F,N O R S,P F I L,P E F G],[a1,a0,a5,n K Q,d2,f Q O,c B I,c B J,b8,b5,j1,b Q G,h1,j M F,n F O,e3,a S S,g G R,b T O,z4,e6,j0,n2,a K T,l0,t5,f T O,n8,l T T,i9,j7,f D I,f D S,u5,y0])
]
private def rsT23 : List (List Lit × List Cid) := [
  ([N F J K,P A B E,P E G M,P M O Q,P F J O,P D E F,N E G O],[a0,a3,d G R,e6,a6,h O K,i F G,h F Q,f E F]), ([P A B E,P D F J,N E G O,N D G J,P E G M,P G O Q,P M O Q,P I K O,P J K O,P F J O,P D E F],[a1,a0,a3,n M L,b1,n5,a6,i F D,i G F,c6,f D R,f E F,h D J,h F Q,c O B,h O M]),
  ([P D F J,P D E F,P R S T,N E M O,N B D G],[a1,a0,a2,a4,a3,a5,m T Q,h6,n G Q,n J O,n L E,n L I,n L Q,b1,b8,b5,b4,a6,a K O,j3,d B I,c6,e3,c I M,g T E,b E L,o7,g I G,e M S,l4,n M D,n M J,n M K,l1,q5,n2,m A B,j D E,c I J,t5,c I I,j O T,e J M,l J O,f Q S,j O I,f S R,n M M,n8,l0,n J G,e6,i G F]), ([N A B E,P G O Q,P I K O,N B D G,P M R S,P R S T,P E F G,P F G M,N B E I,N E F I],[a1,a0,a3,a B S,n8,b1,a6,h L I,c6,f M A,c O B,i S F,h M S]),
  ([N D M O,P G O Q,P M R S,P R S T,P I K O,N B D G,N A D E,P J K O,P E J K],[a1,a0,a3,n G E,i F R,b1,n5,a6,e9,c6,h D B,c O B,h M S,h O G,i S F,e S G]), ([P D E F,N E M O,N B D G,P R S T],[a1,a0,a2,a4,a3,a5,h6,m T Q,n G Q,n J O,n L E,n L Q,n M O,b1,n5,b7,b8,b5,b4,a6,j1,a K O,a G S,j3,z4,c6,z5,h R S,c I M,g T E,a G G,o7,g I G,e M S,l4,n M D,n M J,j M F,n M K,b A S,l8,l1,b A R,n2,m A B,c I J,t5,c I I,e J M,l J E,l J O,f Q S,j O I,f S R,n M Q,e S L,a J B,i9,n M R,a S K,f E F,f D R,h F Q,h D J,h O M,c O B]),
  ([N E M O,N B D G,P R S T],[a1,a0,a2,a4,a3,a5,h6,d2,n G Q,n J O,n L E,n L Q,n M S,b5,b4,a6,j1,n D R,j3,g7,c0,c I M,d0,j A G,j E E,o7,g I G,e M S,l4,n M D,m8,c G Q,n M E,g J S,g G R,t5,l T T,f S F,j K A,j A F,f S T,y0]), ([P G M R,N J M R,N M O Q,P I J M,P D G K,P R S T,P D M O,P A B D,P D G M],[a1,a0,a8,a4,a5,d2,g G R,b8,b5,b R A,t2,l S T,q4,c F L,h M A,e J A,c B Q,l T T,t5,n6,y5,i6,e T K,x5]),
  ([N M R S,P E F L,N E G J,N Q S T,N G M R,P J Q S],[a1,a0,a2,a4,l J F,b5,n4,j F D,l T T,e G E]), ([N D E F,N E G J,P E M O,P R S T,P D G K,P D G M],[a1,a0,a2,a4,a3,a5,d2,v2,b7,b8,u9,j5,g7,e0,d0,a6,u3,d8,a O E,b B T,a L T,g A I,o5,b D M,b F E,a O D,b D B,l F E,b O J,g A F,b M E,e K E,e K G,e J O,c3,g J L,n O A,l1,n O B,n D O,g A R,b F M,l G E,l Q R,j F D,e G B]),
  ([N G I L,N B D G,P R S T],[a1,a0,a8,a2,a3,a5,i6,d B B,h6,v2,n M T,b8,d M I,e B B,b L K,a6,j1,n D R,a O E,u3,a R K,g A I,a O D,b D M,n O D,t2,b O J,e J O,f R D,w2,d E D,h B D,h L I,n G O,q4]), ([N B D G,P R S T],[a1,a0,a2,a4,a3,a5,h6,d2,v2,n M T,n O E,c S F,n5,b5,a6,j1,d8,n D R,a O E,u3,g A I,o5,a O D,b D M,c F B,n6,l F K,n J I,b O J,c F A,t5,n D O,u5,n J F,e J O,c3,l T M,h F D,l1,i T R,n O A,e S K,h R I]),
  ([P G M R,N M O Q,P R S T,P I J M,P D G M],[a1,a0,a8,a2,a3,a5,d2,f6,a S S,g G R,b S F,b7,b5,b L K,t2,w5,f K O,j5,e9,l L E,f Q O,f T A,c F L,d M I,e J A,n6,c B Q,t5,l T T]), ([P G I L,P D M O,P R S T],[a1,a0,a2,a4,a3,a5,d2,f6,b5,b L K,a6,a S M,d8,d9,o5,a S O,a S D,n J I,q2,b O J,t6,f L M,f M A,e J O,e K J,n6,n O G,t5,l G L,l T T]),
  ([P L Q S,P D M O,P R S T],[a1,a0,a8,a2,a4,a3,a5,f6,n O I,b1,b5,a6,a S M,d8,d9,d M I,e B A,b L L,o5,a S O,l T M,l Q T,c Q F,c I F,q2,a E F,h5,m6,f L M,t6,j5,t2,f E K,f Q O,l J D]), ([P M O R,P D M O,P R S T],[a1,a0,a8,a2,a4,a3,a5,t6,d2,f6,n O I,n O J,u9,a6,a S M,d9,d M I,e A L,a S O,q2,q4,f L M,f M A,j5,g0,t2,l F E,i I A,f Q O,e K G,l J F])
]
private def rsT24 : List (List Lit × List Cid) := [
  ([P D M O,P R S T],[a1,a0,a2,a4,a3,a5,d2,f6,n O J,n O K,u9,a6,d8,d9,e A L,l9,l G B,c I M,o5,a G T,e J A,l F E,m A O,e K E,w4,l G E,g0,i I A]), ([N M O R,P R S T],[a1,a0,a8,a2,a4,a3,a5,v2,f6,n O L,b1,b8,b5,b4,a6,d L E,e D A,d8,d9,i M J,c6,l G D,c I M,o5,h5,l T I,b F L,c E E,n J I,e A J,e G B,c3,d A E,d K Q,d J I,i6,i J Q,a O D,b O J,g0,j G M,e J O,t1,i4,e0,d6,z6,f R D,i M K,j2,d Q A,i G D,l S O]),
  ([N L Q S,N M O Q,P R S T,P A B D],[a1,a0,a8,a2,a4,a3,a5,d2,v2,f6,n O L,w6,b1,b7,b8,b4,b Q S,d L D,t2,e G E,e G T,t5,g1,b A A,i J R,c6,l F L,w5,i4,n6,i K B,b F K,c F A,l I F,d J I,i6,b D A,d A D,c3,e J O,t1,e4,a O D,l1,z6,d6,f A M,j G M,c O F,f R D,j2,i G D,n2,l S O,f J B,l O J,d Q A,u8,i L Q]), ([P I L R,P L Q R,P R S T,P O R S,N J M R,N B D I,N G O R,N D G O,N E G O],[a1,a0,a3,i L S,j J F,b7,d D D,e4,i E R,m L K]),
  ([P D F G,P L Q R,N G O R,N D F L,N D G O,P A B D,P F G M],[m F T,t1,j R S,g2]), ([N M O Q,P A B D,P R S T],[a1,a0,b0,a2,a4,a3,a5,v2,f6,n O L,w6,n O O,b1,f5,b5,m5,e O E,b4,b Q S,c S E,d L D,t2,g1,i J R,l F K,o5,c0,l F L,a E T,w5,i4,h G L,b F K,c I F,n3,c F A,n4,l I F,i3,d A D,d K S,c3,l T T,e J O,m D F,i F K,l1,f G Q,f I Q,e R S,e J L,m A B,b L A,f J B,l O J,u7,u8,a M G,i M A,n O Q,e E F,j A F,g7,h S M,d R D,i L R,n O R,d J K,d J M,q3,h I R,d D L,h D R]),
  ([N K M T,N D F G,P A B D,P L Q R,N D G O,N G O R,P R S T],[a1,a0,a8,a2,a5,d J R,d L K,w6,b1,b5,m5,c O Q,b Q T,m D J,f J B,g R D,l I M,m D F,a A S,y2,d J M,e J L,h I K,u7,n K Q,i M A,d G B,h I R,o0,h D R,d D L]), ([N D F G,N G O R,P L Q R,N D G O,P A B D,P R S T],[a1,a0,a2,a4,a3,a5,d B T,d L K,n O T,b1,a7,b Q T,g1,i3,h A S,a K L,i4,e J E,m M F,i E D]),
  ([N G O R,P F G M,P L Q R,N D G O,P A B D,P R S T],[a1,a0,a2,a4,a3,d B T,d L K,v2,w6,n Q A,f5,b5,m5,b4,g1,h2,f J B,a Q D,m F T,n O R,l I M,b G L,c0,i L M,j L E,a Q A,i L R,j R O,n3,b E G,c T Q,i4,d A E,a M A,i3,a M G,m D F,m D J,d R D,y2,h S M,h I T,g7,h E F,j A F,n O Q,e E F]), ([P K O Q,P D F L,P R S T,N G M R,N G K L,N D G K,N O R S,N G M T],[a1,a0,a2,a4,a3,d2,n D J,f6,c Q I,m0,b1,n5,b8,n4,a6,x3,y8,c1,f M M,i D E,f0,q0,b K O,d Q Q,e F T,q1,e G E,h S M,l I D,g A R,j5,g7,a B B,j A E,j K E,e T T,e D R,a K A,l G Q,l Q B,d I G,b M T,l R G,l O B]),
  ([P D F L,P B D M,P R S T,N G M R,P L Q R,N O R S,N D G K,N G M T],[a1,a0,a2,a3,a5,d2,f6,b5,m5,a R O,b L K,g1,i7,c E Q,c Q I,h S O,n Q D,l G O,b D R,c3,b S J,c T Q,l1,e K G,e A B,m A B,i D L,e G E,a E F,i I D,i R Q,l J F,f E K]), ([N K O R,P D F I,P F L Q,N J K Q,N D G O,N D G J,N D M O,P D E J,N O R S],[a1,a3,n2,e M E,b S L,e D K,i F B,i E T,b S K,j F S,d O K,e0,e3]),
  ([N L Q S,N J R S,P A D M,P R S T,N D G K,P F L O,N G M R,P F L Q,N D G O,N O R S,N B D F,P L Q R,N J M R],[a1,a0,a8,a2,a4,a3,d2,f6,n O L,b7,b8,a7,b5,m5,g4,a R O,n4,a6,e G T,t5,w7,x3,i7,c E Q,c1,g B L,l G R,w3,o0,f M Q,l I B,q0,b G A,b D A,b D I,b D R,d6,e4,c T K,c T Q,f A M,n Q F,a M A,l1,c3,y8,q1,i D D,j B Q,f E K,c O F,i Q S,f R D,l R I,d O R]), ([P D F G,P F G M,P R S T,N D G O,P A B D,P L Q R],[a1,a0,a2,a4,a3,a Q D,f6,t1,n Q B,b1,a7,b5,b4,x7,a6,a Q A,c0,q2,w5,i4,h F M,h G F,n3,n4,i7,l O J,c1,h S R,n Q E,f0,b G R,d A R,g2,d A Q,j Q L,a O Q,b O M,l O B,j Q S,n Q G,l O E,l A J,l T T,m A B,e J A,e S G,f F R,l1,j K J,c3,e0,y8,i Q L,j L T,e6,o4,i R M]),
  ([N F G J,N E G K,N O R S,N G K O,N G M R,N D F G],[a1,a0,a3,d J K,b7,n M E,f3,m8,e4,j B R]), ([N F M R,P L O R,P A B D,N O R S,P B D F,N B F G,P R S T,N D F K,P E I L,N G M R,P K O Q,P F G J],[a1,a0,a2,a4,a3,f6,n M E,a7,b G F,j T G,b4,f F S,g M G,a6,e Q R,e J A,c0,c1,a R R,g O K,n3,d L A,i L G,j T L,d D Q,h E Q])
]
private def rsT25 : List (List Lit × List Cid) := [
  ([N G M R,P K O Q,P R S T,N O R S,P A B D,N D F G,P L Q R],[a1,a0,a8,a2,a4,a3,d2,f6,d J Q,b1,a7,b5,c O Q,g4,d J I,b4,n4,a6,g1,i7,a A S,l G R,b G L,c0,y8,c1,d J M,t5,b J T,n3,f0,e T J,l T T,e Q E,h S O,b D R,c T Q,a M A,n Q J,f F S,h B J,d D D,i D F,n7,m8,g M R,n Q K,f G Q,h G L,h G Q,i L L,h E S,d D Q]), ([N K M R,P K O Q,N Q S T,N M R S],[a1,a0,a3,q1,a7,a6,q0,c1]),
  ([N L O Q,P K O Q,N D F G,P F G R,P R S T,P A B D,N M R S,N D F M,N I L O],[a0,a8,a2,a4,a5,c E M,d2,n O S,j0,c O Q,g4,b4,d J O,n Q M,t5,a A S,c0,g M G,n4,d J K,e T K,n K M,d D J,h D R,f G A,f G J,d G E,y0]), ([P K O Q,N O R S,N D F G,P A B D,P F G M,P R S T,P L Q R],[a1,a0,a8,a2,a4,a3,a5,d2,n D J,f6,n Q L,b1,b7,a7,c O Q,g4,b4,a6,g1,e Q R,b I I,w5,g O M,a A S,a F E,c0,a O K,y4,a O T,n Q M,e T K,a B L,i A B,z4,c B R,g M G,g Q G,d G B,f3,e4,c T G,j D F,n Q O,g S S,g T R,m A J,e J G,d G E,u4,m B Q,j F J,j J O,l D D,f F D]),
  ([N K O Q,P K O R,P R S T,P A B D,N D F G],[a1,a0,a8,a2,a3,a5,d2,v2,f6,c3,b7,b5,c O Q,d J O,g5,l1,n K Q,c E L,a A S,f3,b I I,w5,e T K,e4,y4,i E B,j D F,d D J,j0,h D R,t5,f G E,f G J,d G E,y0]), ([P K O R,N D F G,P L Q R,P A B D,P F G M,P R S T,P G O R],[a1,a0,a3,f6,w6,n Q R,b1,a7,g1,n Q Q,a K L,c J A,g O S,h A S,m D J,c I T,e J E,g O M,i A R,m M F]),
  ([N G M R,P G O R,P R S T,N K O R,P G K O,N D F G,P L Q R],[a1,a0,a8,d2,b5,d J I,i7,l G R,d J M,t5,b I A,m A B,g O S]), ([P F G M,P L Q R,P A B D,P R S T,N D G O],[a1,a0,a3,a5,d2,v2,f6,n O S,n Q B,n Q I,a7,a6,n Q S,b Q K,c F Q,b Q L,e O A,n Q T,c I R,w5,g O M,y4,c I T,j D J,e A B,c T Q,i D L]),
  ([N L Q S,N I O Q,N D G M,N D G J,N B D F,N F K O,N K O Q,N E K O,N Q S T],[a1,a0,a3,a5,e G E,t5,b8,j G K,j Q E,e0,d6,e3,i D O,d O R]), ([P I L Q,N I K O,P R S T,P L Q S,N K R S,N E K O,N K O Q],[a1,a2,a3,f6,l R M,l R T,d S L,j G L,c3,e4,l L K,i O L,f K O]),
  ([N K O Q,P K O R,N D G M,P A B D,P R S T,P J O R,N F G M],[a1,a0,a2,a4,a3,a5,d2,v2,f6,c3,b1,f5,a7,b5,i A M,y4,c D E,f I A,i E B,j M F,c6,j M I,c E L,j D G,j D J,g S R,h E F,z4,c T Q,d D A,h E D,i D L,i D T,d A Q,n F M,i D Q,d Q L,n R B,n R D,d D D,i E A,e D R,j A G,g7,h S T,i A A,d Q Q,i D R,g2,l A L,l A Q,l L J,i O G,z3]), ([P D E F,N K R S,N B D F,P L Q S,N D G R,N L O Q,P D F K,P K O Q,P A B D,P R S T,P G M R,N F J K,N I L Q,N I O Q],[a1,a0,a8,a2,a4,a5,m T Q,f6,a S S,b8,g4,d8,u4,e Q R,i O R,e3,d O M,d O R,h1,i D O,e L I,m Q M,m A T,i Q A,i Q I,d Q K,h S T,i O G,d Q Q,l A Q,i D R,g2]),
  ([N D E F,N L O Q,P O Q S,P A B D,P R S T,N I L Q,N D G M,N O R S,P K O Q],[a1,a0,a2,a4,a3,a5,n B F,v2,c E M,b1,f5,b8,b4,g7,e0,t5,y4,f0,j A J,j D B,j D I,e F T,c T K,i A G,j A G,e D R,i E A,l Q F,d D D,g T K,h E F,l T T,f G R]), ([P E F L,N D J L,N E F O,P A B D,N L O Q,P D E F,N D G Q],[a0,a4,i J T,h S T,b K M,e R T,d E O,h K F]),
  ([N F L Q,N F J L,P A B D,N L O Q,P L O R,P R S T,P G M R,P F I M,P K O Q,P D F G,N D F L],[a0,a4,c E M,g2,d K F,d K G,e Q A,m O T,l T T,m A R,f I M,l D O,m Q Q,t7,z4,i1,h G S,d D Q,h E R]), ([N K M R,N L O Q,N F J L,P A B D,P L O R,P R S T,P D F G,P G M R,P O Q S,N D F I,P D E F,P K O Q,P O Q T],[a0,a2,a4,f6,q1,m A T,b4,w5,f I M,m Q M,a F A,e Q A,t7,h E D,l D O,z4,i1,h G S,d D Q,h E R])
]
private def rsT26 : List (List Lit × List Cid) := [
  ([N L O Q,N I O Q,P A B D,P R S T,P G M R,N I L Q,P L Q S,N O R S,N F G M],[a1,a0,a8,a2,a4,a3,a5,d2,f6,b1,b8,a7,b5,e B D,b4,a6,b Q T,d J O,u4,e Q R,w5,f0,j M B,j M I,m A B,b M E,b R O,i E D,j M G,t3,e R K,n R E,n R G,e3,i D I,d O M,d O Q,d O R,n R I,h1,i D O,d Q Q,e L I,m8,i D R,n R K,n R J,c B R,m O T,c B Q,g S R,o4,d A Q,g D L,e6,n R F,f R L,z3,e R Q,l A G,l L J,l O M,m B E]), ([N I O Q,N I L Q,P A B D,P G M R,P R S T,P L Q S,N O R S,N F G M],[a1,a0,a2,a4,a3,d2,n R L,a7,a6,u4,c1,m A J,c B R,g S R]),
  ([P D E F,P I O Q,N B D F,P K Q S,N D G M,P E F G,P A B D,P R S T,N F K L,P A F G,N I L Q],[a1,a0,a2,a4,a3,f6,w6,d A Q,c A M,c A R,b7,b8,a7,b4,i A M,a6,c0,e3,o7,g T R,c1,a S F,g8,g S B,h S S,d A I,j Q B,j T A,f R Q,i Q A,f G J,d E K,a I F,l L L,e S M,e S K,j O O,i T T,g D L,j E S,h J J,c M J]), ([N I L Q,P L Q S,P A B D,P G M R,P R S T,N O R S,N F G M],[a1,a0,a2,a4,a3,a5,d2,f6,n R M,b8,a7,e I K,b4,a6,c R S,d J O,o9,a B F,x3,g1,w5,c A M,c A R,j M I,c E R,c0,l Q E,a B Q,g T R,c1,i A B,g S R,m O T,m A J,n R O,e G I,g7,h4,j A F,j J T,f1,f F K,h J I,l L L,f T K,j F T]),
  ([N G R S,P L O Q,P I L Q,P L Q S],[a1,a0,a8,a2,l L F,e I K,d4,c E R,l O S,l L L]), ([P L O Q,P I L Q,P L Q R,P R S T,P L Q S,P A B D],[a1,a0,a2,a4,a3,f6,w6,n R R,b1,f5,a7,a6,z3,c6,o7,c1,i Q G,g S B,f G R,h E F,d D A,d D B,i Q E,l Q A]),
  ([N D G R,P I K R,P D E I,P K M R,P D I K],[a2,a4,a5,i O L,i Q E,d8,d S K]), ([P L Q S,N O R S,P R S T,P L Q R,N F G M,P G M R,P A B D],[a1,a0,a2,a4,a3,a5,d2,v2,f6,n R Q,b1,f5,b7,b8,b5,b4,d J O,g1,w5,l Q D,l Q T,n R S,c6,j M B,m A B,c0,y4,g S R,b O A,j0,q0,t3,i A B,l R T,j D F,h1,n R E,e4,i A D,w3,l R A,g T K,l T T,f G R,m O T,h E F,h E K,d6,d D A,n R T,z3,e R Q,b Q A,l L J,l L T,l O M,l R G,l R J,m B E,g D F,e F S,j2,j B Q,f R F,c O F]),
  ([N L O Q,P K O Q,N D G M,P A B D,P R S T,P L Q R,P I L Q,N F G M,P F L Q],[a1,a0,a2,a4,a3,a5,d2,n D J,f6,j0,b K O,l Q D,b1,b7,b8,b4,i A M,d J O,d8,q0,y4,h1,g S R,c6,j D B,j D F,e0,e4,e3,i A D,j2,w3,g T K,q1,m O T,d6,g D F,i D O,d S K,d O R,l R L,l S A,l L J,i O L,z3]), ([P I L O,N J M Q,P L O Q,N D G M],[a1,a0,a3,l O T,b7,a6,i A D,l5,e4]),
  ([P D E I,N I L O,P F L Q,P L O Q,P I L Q,P E L Q,N G R S,N D G M,N Q S T,N B D F,P I L M],[a1,a0,a2,a4,a3,a5,i A F,f5,b7,b8,a7,i A M,a6,i D K,d F F,d S T,a M K,c1,b E M,h J J,m B Q,i A G,c T S,g D L,l L L,j F S,j O M,a L E,g8,e3]), ([N F I L,P E I O,P I O Q,N G R S,N D G M,N Q S T,N I L O],[a1,a0,a2,a4,a3,f1,e E A,b8,a7,h J I,m B Q,i A G,l L L,j G B]),
  ([P D G R,P I L Q,N D G M,N F G M,P L Q R,P F L Q,P L O Q,P E L Q,P A B D,P R S T],[a1,a0,a2,a4,a3,a5,c A Q,d2,f6,w6,l Q D,b1,a7,b5,b4,a6,d J O,a I F,z3,j M I,o7,g L O,c1,e S K,g S B,c T Q,c B Q,m O T,c E J,e M S,d A Q,c A L,l L R,n S D,n S E,e4,c T G,j G I,n S F,f A R,g J S,j O Q,j Q A,c O E,f B M,f R L,f R Q,e6,j E R,g D L,i T T,c Q A,m B Q,g Q I,e J G]), ([N O R S,P G M R,N F G M,P A B D,P R S T,P L Q R],[a1,a0,a3,a5,d2,v2,f6,n S A,b8,a7,a6,w5,d J E,e A L,e G E,t5,j M B,y4,h Q T,t3,j D J,c T Q,i D L,e A B,n R E,n S B,n S G,a M J,i O O,j K B,c T S]),
  ([P I L O,P O R S,P L Q R,P R S T,N I J O,N J M R,N B D I,N D G M],[a3,a5,v2,i E A,y4,d D D,j D F,m L K,e4]), ([P G M R,N F G M,P R S T,P A B D,P L Q R],[a1,a0,a2,a4,a3,a5,d2,v2,f6,w6,n S I,b1,f5,b8,a7,b4,d J O,e D B,w5,m E F,m E J,j M B,h A S,c I T,y4,g S E,c G O,e J E,f I M,g T K,j D I,a F A,c T K,h E F,i A G,n S J,e D R,j A G,g7,m Q L,m Q M,e Q A,h E D,z4,j M F,l D L,d T L,m D J])
]
private def rsT27 : List (List Lit × List Cid) := [
  ([P F J K,N F G T,P R S T,P O R S,N F G M],[a1,a4,a5,l D L,j M F,m D J,y2]), ([P B D F,P O R S,P R S T,N L O Q,N G K L,N I L Q,N E F L,N F L Q,P A B D,N F G M],[a0,a2,a4,a5,w6,d J O,f J B,h A M,e Q A,n S L,d G R,z4,e6,a G F,h E D,m E L,e R T,h I T,m D J,d M A]),
  ([N I L O,N F L Q,P R S T,P A B D,N D G O,N G K L,N F G M,N G M R],[a1,a0,a2,a4,a3,a5,d2,v2,f6,e D E,a7,b5,m5,b4,n4,a6,c K M,g A R,c0,c1,e G D,n3,j0,e D R,j L E,c T Q,a M A,j A F,g7,h S M,d Q Q,j R I,m8,n S M,g2,i D R,i4,i3,l O J,m D F,i L R,d R D]), ([N G M T,N I L Q,P A B D,N D G O,N F I L,P O R S,P R S T],[a1,a0,a2,a4,l O J,w6,f5,m5,i3,f J B,m D F,m D J,e E F,y2,i L S,h I T,d D D,h E F]),
  ([P A G J,P O R S,P R S T],[a1,a2,a4,w6,f G T,f J B,m D J,h I T,y2]), ([P O R S,P L Q R,P R S T,N D G O,P A B D],[a1,a0,a2,a4,a3,a5,v2,f6,w6,n S R,n R A,f5,b8,b5,b4,c J A,n S K,h E F,j M B,c I T,j R J,i7,g A R,g T K,n S O,h1,n S J,i4,n S Q,j K S,m L K,e4]),
  ([P I L Q,P D E I,P R S T,P A B D,N I J R,P L Q S,P L Q R,N J M R],[a1,a0,a2,f6,l R G,w3,l Q D,b7,b M T,i A D,l O B,i4]), ([P L Q R,N D G O,P A B D,P R S T],[a1,a0,a2,a4,a3,d2,v2,f6,n R A,n S S,n5,b8,b5,b4,a6,a B F,n S K,c0,e T T,e D E,j Q T,j R J,i7,n3,a K A,g A R,g T K,e G E,n S O,j L E,m A B,c T Q,l1,a M A,c3,y8,j B R,e4,n S T,b E S,d I G,b E R,l G Q,z0,e A G,i D B]),
  ([N F G M,N E F I,P O Q S,P R S T,N G M R,P I O R],[a1,a0,a2,a3,j R D,b1,a6,d O R,c6,l Q E,j2,g S R,j R A,l S A]), ([P J K R,N G K O,P I L O,N E F I,N D M R,P A B D,P O Q S,N G M R,N E G K,N O R S,N G M T,P R S T,N F M R],[a1,a0,a2,a3,j B R,f6,b7,b M T,j T G,e4,b M S,l O B,n Q J,i Q S,e R A,i R E,l R I,i D A,j L S,d O R,d T G,i D D,j R D,d6,t1]),
  ([P K O Q,P A B K,P A B D,P R S T,N G M T,P I L O,P O Q S,N G M R,N O R S,P F L O,P A F M,P B D M,P A E K],[a1,a0,a8,a2,a4,a3,f6,c J Q,f F L,b7,b8,b4,n4,e Q R,y8,c T R,c0,q1,n3,e S G,f G Q,a M A,j B Q,j B R,m M L,e0,e4,d T G,e3,n T D,e J A,l Q E,l O E,d O R,i L F,j Q M,d D G,a O Q,h B J,a O R,f F S,f3]), ([P D F G,P D E F,P R S T,P A D J,P F G M,N O R S,P A B D,P B D M,P J K O,N G M R,N D F I,N D G O],[a1,a0,a2,a3,m T Q,t1,m F T,n Q I,b1,b7,l7,l1,a6,c K M,d6,c6,n2,c F Q,q5,c I G,e L O,e O A,c I I,j O I,j O T,e J M,l J I,i E O,e S G,e6,i F D,a D T,o4,h J J,l A T,d F E,i Q M,i E S,j A O,e4,l8,j F A,j G G,a D L,f D A,i E T,h M L,i9]),
  ([N D F G,P I K O,P G O R,P A F M,P R S T,P B D M,P I L Q,P J L S,N G M R,N F G J],[a1,a0,a3,f6,c O R,d J K,b7,a6,g1,a E A,l J E,f3,a K L,f E K,f G Q,c T E,e4,i Q Q,j A O,j F Q,j T M]), ([P F I L,N E G O,P A D J,P D F G,N O R S,P A B D,P B D M,P J K O,N G M R,P F G M,N D G O,N D M Q,P R S T],[a1,a0,a2,a3,d2,n Q I,b1,l1,c K M,c6,n2,e L O,b J E,i K K,j D R,n T F,g7]),
  ([N D M R,P F G M,N D G O,P A D J,P D F G,P A B D,P B D M,P J K O,N G M R,N O R S,N D M Q,P R S T],[a1,a0,a2,a3,t1,d L K,d2,f6,n Q I,b1,b8,l7,i F E,l1,a6,c K M,g1,c6,n2,q5,e G D,i Q Q,n T I,d6,i F A,i F B,t3,u2,j2,h J I,e3,i Q T,e0,j G F]), ([P F G M,P A D J,N O R S,N G M R,P B D M,P R S T,N D G O,P D F G,P A B D,P J K O,N D M Q],[a1,a0,a2,a4,d2,v2,n O L,m F T,t1,n O S,n Q I,i K G,n T J,b1,e I K,i F E,l1,n4,c K M,i K F,l F M,e S G,e S I,e G D,e L O,e O A,l J D,l M A,m A S,l J I,e J B,e J M,j O I,c G G,d6,c4,c D J,n Q F])
]
private def rsT28 : List (List Lit × List Cid) := [
  ([P A G J,P B D M,P R S T,N O R S,N G M R,N D G O,P A B D,N D M Q,P A F M,N G M T],[a1,a0,a2,a4,a3,a5,d2,f6,d L K,n O S,n T A,b1,b8,a7,a E S,b4,f G R,a6,c K M,a B F,x3,e Q R,c6,c0,c G Q,f G K,c1,c I G,e G D,e L O,a D E,a B Q,a E E,n3,e F T,m8,q0,c I I,a E O,e J M,n T E,d K S,c3,b M L,f I A,u7,f I J,n2,n T G,n T K,e D E,j M B,j M D,e S G,t3,u2,j2,h J I,e3,i Q T,e0,j G F]), ([P J K O,N D M R,P F L Q,N D G J,N F G M,N O R S,N G M R],[a1,a0,a2,a3,a5,b1,b8,l7,l1,a6,c6,j M B,n2,q5,t3,j M D,u2,j2,h J I,e3,i Q T,e0,j G F]),
  ([N F G M,N G M R,P R S T,P O Q S,N O R S,P F L O,N D G K,P I L O,P F L Q,P B D M],[a1,a0,a2,a3,e D E,v2,c J Q,b8,a R O,f M A,g A R,n T M,c3,j L F,y8,c T R,a M A,j B Q,m M L,e0,d T G,e3,n T B]), ([P E F I,P D G M,N O R S,P R S T,P F L Q,N D M Q,P F L O,P A B D,P I L O],[a1,a0,a2,a4,a3,d2,v2,f6,n O S,b1,b8,u9,a6,x3,g1,q2,e Q R,w5,i K F,c6,f M M,e3,h S A,j E B,j E E,a F G,e0,t3,b I S,d6,j B I,j B L,j F D,n B T,o4,i K I,l G S,b O R,j G F,e K G,b O Q,l J F,t4,e S G,i Q T,i R O,a F M,h J I,v1,d D J,x5,u2,d G O,e T L,i F B,n F F,n2,e E Q,i S I]),
  ([P J K O,P D E F,N O R S,P A B D,P B D M,P R S T,N G M R,N D G O,P F I K,P A F M],[a1,a0,a2,a3,a5,m T Q,n O S,d L K,n T A,b1,n5,b7,l7,l1,a6,c K M,c6,n2,c F Q,f G K,q5,c I G,e L O,i F B,j M D,e O A,u7,c I I,e J M,n T G,t1,m F T,d6,j O I,j O T,l J I,i E O,e S G,e6,i F D,o4,h J J,l A T,d F E,i Q M,i E S,j A O,e4,l8,j F A,j G G,i R R,h M L,h M O,i9,c O B,i E L,h D B]), ([P D G M,N O R S,P R S T,P A B D,N D G O],[a1,a0,a2,a4,a3,d2,f6,w6,d L K,n T A,b1,f5,b4,a6,c K M,g1,q2,w5,i4,h G L,c6,c0,b R O,c G Q,o7,e G D,e G S,n4,n3,e R K,c G R,e F T,e G R,m8,e S F,i K A,q0,n T L,n T Q,h E F,g7,j2,n T R,c3,y8,q1,b Q D,e S G,f G Q,b D R,c T Q,a M A,m M L,n T D,d T G,e J A,l Q E,l O E,d D G,i L F]),
  ([N G M R,P B D F,P A B D,P D E I,N I O Q,P O Q S,P R S T,N E F I,P I O R,N D G M],[a1,a0,a8,a2,a4,n T B,i L K,b7,t1,d D G,f3,h B J,f F S]), ([P M R S,P I O R,P R S T,P A B D,P D E I,P O Q S,N D G M,P D E F],[a1,a0,a2,a4,a3,a5,f5,b7,b8,b4,i A M,a6,i D K,i A D,g T K,e3,l Q I,d7,d O R,o1,h T T,e6,i A L,h J J,n T T,f I M,g O M,a F A,t7,d J O,h E F,e Q A,d D G,l D O,i K T]),
  ([P D F I,P F I M,P R S T,P O Q S,N M R S,N E F I,N D G M],[a1,a0,a2,a4,a5,m Q L,b1,c Q K,i D O,c6,d O R,j2,l S D,g D F,i O S,l R L,f D S,l L J]), ([N F G M,N M R S,P A B D,N D F I,N D G M,P R S T,P J O R,P K O R,P I L O],[a5,d2,n R E,d J O,h1,n Q M,d6,m O T]),
  ([N O R S,N D G O,P A B D,P R S T],[a1,a0,a2,a4,a3,a5,d2,v2,f6,n O S,n T A,n T S,f5,b7,b8,u9,a7,b4,a6,e Q R,y4,i D S,b L M,c G Q,j D J,t3,g R O,c G R,e F T,m8,c T Q,q0,j D B,j D F,i D L,e0,e4,e A B,e3,i D K,d O Q,d T G,o A A,o A B,o A D,a Q A,a Q D,f3,n Q R,g M G,q1]), ([P K O R,P I L O,P A B D,P F L O,P O R S,P R S T],[a1,a0,a2,a4,a3,h A G,m D J,n F J,w6,b7,b8,b4,g F E,g M J,x3,m E F,c0,g S E,f M O,j B Q,j B R,e0,e4,e3,f3,g B G,m I E,j L S]),
  ([P F G M,P D F G,N D G M],[a Q D,a Q A]), ([N D G M,N A G J,P A B D,P J K O,P I L O,N K M R,N D G J,N F G J,P F L O,P D E M],[a1,a0,a3,a5,y4,b7,b8,j D B,j D F,e0,e4,e3,f3,m Q L,o A G,h1,j M F,d6,z4,h E D]),
  ([N F G M,N D G O,P A B D,P R S T],[a1,a0,a2,a4,a3,a5,d2,v2,f6,w6,n T A,o A E,b1,b8,a7,j L L,a6,c K M,g1,e Q R,m E F,n S R,c6,h A S,e G D,e L O,g S E,c G R,b K O,j0,h1,o A F,y2,j M F,o A I,z4,i4,h E D,z6,l O J,d6,b R Q,i L M,i L Q,b E G,d A E,a M G,j F O,e0,e3,j2,d Q A,i F B,l S O]), ([N D G O,P A B D,P R S T],[a1,a0,a2,a4,a3,d2,v2,f6,w6,n T A,o A E,o A J,b1,b7,b8,a7,a6,c K M,g1,e Q R,g R D,m E F,n S R,c6,h A S,e G D,e L O,g S E,c G R,b K O,j0,o A F,y2,u7,o A I,i4,z6,l O J,b R Q,i L M,b E G,d A E,a M G,j F O,j F Q,e0,e4,e3,f3,j2,t1,m F T,j O I,d6,i F B,i L Q,l S O,d Q A])
]
private def rsT29 : List (List Lit × List Cid) := [
  ([P A B D,P R S T],[a1,a0,a2,a4,a3,d2,f6,n O L,w6,n O S,o A K,b7,b5,b4,a6,a B F,x3,e Q R,a S L,t4,u8,c0,e T T,a S D,w5,h F G,f J B,n3,f A B,l J M,l J Q,a S J,e J B,c E G,h Q Q,y8,c G G,d I L,c3,c G I,b O Q,l1,l J S,t3,m A B,i F M,t5,e4,j F I]), ([N O R S,N G M R,P A B M,P R S T,P B D J,P D J O,N K O R],[a1,a0,a2,a4,a3,d2,f6,n O L,w8,b7,b5,a6,d9,e9,g0,m A B,f L K,i F M,e A L,b T J,t3,i I A,e K G,h R M,l J F,f A F]),
  ([P D F G,N G O Q,P I L Q,P B D J,P J K O,P A D F,P D J O,P R S T,P F G M,P B D F],[a1,a0,a2,a4,a3,a D Q,n O L,w6,w8,f B F,i2,b1,b7,b8,a F G,a6,f D E,e9,g0,l1,c6,o5,e3,i F M,o A M,j2,f A D,f L L,h Q E,h Q J,l Q J,j O G,e A J,e L A,i J K,l I B]), ([P D G O,P B D J,P R S T,P J K O,P I L Q,P A D F,P F G M,P B D F],[a1,a0,a8,a2,a4,a3,a5,d2,f6,n O L,w6,w8,b7,l7,a6,e9,a S B,f K L,i F M,e I E,o A O,d J I,f3,n6,f O F,u7,c M O,g R D,l D J,t3,e T S,h R K]),
  ([N D F G,N O R S,P R S T,P B D J,P J K O,P I L Q],[a1,a0,a8,a2,a4,a3,a5,d2,n O L,w8,b7,b5,d J I,l7,a6,e9,g0,n6,g S G,f3,i F M,e O A,f O F,g5,g O E,u7,t3,c M O,m A B,l D J,e A L,e T S,i J M,h R K]), ([N O R S,P B D J,P R S T,P J K O,P F G M,P A D F,P B D F,P I L Q],[a1,a0,a2,a3,d2,w8,o A R,b5,l7,a6,g0,f B F,i2,l1,q5,m A B,o A M,e A L,i J M]),
  ([N F I L,P J K O,P F G M,P R S T,N D F I],[a1,a0,a2,a3,n O L,w6,w8,a Q O,c O S,d6,d J T,f5,b7,l7,a6,e9,g0,c L E,a Q M,o5,i F M,a T G,c L R,o A Q,o A S,a M G,g A T,g R D,g T Q,b F R,u7,l Q J,b E E,f3,e A J,t8,f B I,i I S,l O J,b R M]), ([P O R S,P D F G,P B D F,P F I L,P G K O,P R S T,P F G M],[a1,a0,a2,a4,a3,m1,w6,w8,f J F,f J I,b5,m5,a6,f Q J,e9,i3,l O J,o5,h Q E,h Q I,m L D,m D F,b R Q,d T E,j O I,x2,o6,i7]),
  ([P D F G,P J K O,P R S T,P F G M,P B D F,P F I L],[a1,a0,a2,a3,n K Q,d2,n O L,w8,f J F,b1,b7,b5,l7,a6,o B A,e9,l1,c6,q5,i F M,n2,m A B,t3,i F O,t5,c R J,j O T,h B L,f J O,o A S,n0]), ([P J K O,N D F I,P F G M,P R S T],[a1,a0,a2,a3,d2,n O L,w6,w8,o A T,b1,b7,b5,e9,c L I,c6,o B B,f3,g5,u7,a R A,g R D,n2,m A B,i E K,t5,c R J,o A R,h B L]),
  ([N D G K,P G I L,N G M R,N L O Q,N O R S,P D E I,P D E L,N G K O],[a1,a0,i D B,a7,e A G,b Q E,l G Q,x2,n7]), ([N D F G,P K O R,P D G M,P R S T,P K O Q],[a1,a0,a8,a2,a4,a3,d2,f6,n O L,w6,w8,b1,b7,a7,d J I,b4,a6,d9,e9,g0,c0,o7,f3,i F M,g S B,b G F,f O F,g M G,g M J,c F A,g O I,c M O,c1,n Q M,m D J,f0,f K I,t3,o B E,h M F,a D D,e T M,e T Q,f A F,j M M,j T I,h R L,h S K,i B R,n7,e A G,l G J]),
  ([N G J O,P D G K,N F G K,P M R S,P R S T,N L O Q,N O R S],[a1,a0,a2,a4,a3,f6,w8,b1,b4,d9,j5,g0,f0,c0,c Q G,i B R,b O F,h F J,e A G,h S I,f A F,d Q Q,h R L,j Q R]), ([P L O R,N J R S,N G M R,N Q S T,N D G J,P D E I,P D E L,N D M R],[a1,a0,a2,a4,a3,n M E,f5,b7,a7,n4,a6,h S K,a R J,i Q S,c G Q,c1,i R B,n7,e A L,l G Q,l R G,d K K]),
  ([P G J O,N D F I,P F G M,P R S T,N F G K,N G M R,N G M T],[a1,a0,a2,a4,a3,d2,f6,n O L,w8,o B D,b1,b7,a7,b G F,n4,i3,a6,d9,e9,g0,c L S,b S I,c3,y2,q5,c1,f3,y8,n Q M,m D J,f0,f M A,t3,j L T,i Q S,b O R,l O B,o B I,m8,j L S,a Q O,c O S,d J T,a Q R,i2,l R G,c L R,f A F,e A L,h R M,i J M]), ([N D F I,P F G M,P R S T,P D G M],[a1,a0,a2,a4,a3,d2,f6,w8,o B D,a7,b4,a6,q2,d9,j5,e9,g0,c L I,c3,y2,c0,o B F,f J D,f J E,f J F,f J I,n4,y8,i3,o B J,c1,n Q M,b Q E,m D J,i B R,f M A,o B G,e A G,h S M,o B I,d Q Q,l O B,j Q K])
]
private def rsT30 : List (List Lit × List Cid) := [
  ([P L O R,N L O Q,P R S T,N F G J,P F G M,N G M R,N D M R],[a2,a4,a3,d2,f6,w8,n M E,d9,j5,e9,g0,x8,h S I,o B I,f Q R,d Q Q,l O B,j Q K]), ([N G J L,P J R S,P G Q R,P R S T,P F G M,P D F I],[a1,a0,a8,a2,a4,a3,f6,w8,b8,a O I,a6,d9,j5,g0,x7,o5,h S L,e3,x8,d O M,f Q R,l O B,b M T,b O S,l Q D,i I A,e A J]),
  ([N G M T,P G J L,P R S T,P J R S],[a1,a0,a2,a4,l O B,b1,m5,i3,b O I,m D F,e J L]), ([P J R S,N G M R,P R S T,P F G M,P J L O,P G Q R,P D F I],[a1,a0,a8,a3,n O L,w8,o B M,f5,b8,a O I,a6,j5,b O F,n D L,o B O,a Q J,i G B,q5,f J I,f Q R,g E E,b A K,e6,d1,i G F,b K G,n L R,t3]),
  ([P G M T,N G M R,P R S T,P D F J,N D M R,N J O Q,P F G M,P D F G],[a1,a0,a2,a4,a3,f6,n O L,w8,f J I,b7,x3,j5,e9,f M M,f Q R,i F M,b A K,e6,d1,i G F,i R O,n L R,t3]), ([N O R S,N J O Q,P M R S,P R S T,N J R S,P F J M,P D F I,N L O R],[a1,a0,a2,a4,a3,d2,f6,n O L,w8,m8,f5,b7,b8,d9,j5,e9,g0,c L S,i G E,a Q J,i G B,e3,f M A,t3,w2,d O M,i Q S,i R O,l R G,d1,e A L,h B K,g9,i J M,f A F,h R M]),
  ([P I L Q,P J K O,N A B D,N G M R,N B D F,N B M O,N Q R S,N D M Q,N D M O,N E F I,N Q S T,N F J O,N J O Q,N J R S,N I J R],[a1,a0,j O T,l R G,b1,w2,e A L,c6,m L O,j2]), ([P M R S,P F G M,P R S T,P D G M],[a1,a0,a8,a2,a4,a3,c J M,g O M,d2,f6,n O L,w6,w8,o B K,b1,f5,b7,b8,a7,b5,b4,g S D,a6,x3,q2,d9,y3,j5,e9,c L A,g0,a O I,a Q J,b G L,o7,c1,o5,f M M,f M A,e3,z9,x7,f0,b A E,i Q S,n8,f2,i K D,e K E,i R A,b D O,t8,o B Q,l R I,d O R,i B S,q5,o B R,o B S,i3,f Q J,m D J,h Q F,y2,b M M,i G F,h Q I,e6,h Q M,o B T,d O M,o6,h S S,i7]),
  ([P O R S,N M R S,P M O R],[c I T,c J A]), ([P K M R,P F J M,P D E F,P D F J],[a0,a4,c B R,g D L,c B Q,e6,f R L]),
  ([P F G M,P D G M,P R S T],[a1,a0,a2,a4,a3,d2,f6,n O L,w6,w8,o B K,o D A,b1,f5,b8,b4,x3,d9,y3,j5,o D B,c6,a Q J,b G L,f M M,e3,o D D,n8,j2,n Q M,i G D,c3,n2,i G F,l1,e6,f M E,b A K]), ([N K M R,N J K Q,P E F J,N E F I,P K O R,N F G M,N G M Q,N A B D,N Q S T,N M R S],[a1,a0,a3,n Q M,b5,g0,c3,l T T,e A L,t5,i J K,j O A,f L E,w2,h B K]),
  ([P I L Q,P J K O,P K O R,N A B D,P E F J,N J K Q,N E F I,N Q S T,N F G M,N G M Q,N K O S],[a1,a3,a5,j O A,b S L,g0,w2,b S K,h B K,d O K,f L E,j M D,i J K,l R M,e A L]), ([P J K O,N D G K,N F G M,N G R S,N E F I,N Q S T,P K O R,N A B D,P E F J,N G M Q],[a1,a0,a2,a3,a5,b1,b5,l F M,l L K,e9,c6,c E L,j2,j M T,e L D,l L L,o D G,d O M,t5,h1,y0,n7,x2]),
  ([N I L Q,N J K Q,P K M R,N Q S T,N A B D,N K R S,N D G K,N F G M,N G R S,N E F I],[a1,a0,a2,a4,a3,a5,t5,d O M,d S I,a7,b5,l L J,e9,c L E,h1,y0,x2,c R K,n7,h B L,m A D,f L A,e A R,i J L]), ([N M R S,P K O R,P E F J,P R S T,P D G M],[a1,a0,a2,a4,a3,d2,f6,w6,w8,o D E,b1,b7,b8,b4,a6,d9,y3,j5,e9,g0,e D E,c6,a R T,c0,o7,f R I,e3,a S S,f K F,d G R,n8,j2,f K O,a J A,j M T,l L J,e L D,c F L,l L L,e E S,o D F,c B Q,f K A,f O D,f T A,o D I,o D J,d T K,j O A,w2,g8,h B K,l O S,f L A,c Q M,i E E,i J K,h7,e A L,m B E,l R A,f E D])
]
private def rsT31 : List (List Lit × List Cid) := [
  ([P I L Q,P M R S,P R S T,P D G K,N J O Q,P E F J,N I O R,N O R S,N F G M,N G M Q],[a1,a0,a2,a4,a3,a5,d2,f6,w8,l S F,j O A,b8,b4,d9,j5,g0,e A L,j M B,c0,e3,i J M,t3,w2,h B K,h D K,h R M,h F J,f A F]), ([N O R S,P E F J,P R S T,P D G M],[a1,a0,a2,a4,a3,a5,f6,w6,w8,o D E,b1,b8,a7,b4,c B G,a6,q2,d9,j5,e9,g0,c6,c0,o7,a I B,f R I,f R K,e3,b G T,f K F,a K D,j2,j M D,n2,o D K,c J M,f K I,f Q D,z9,l1,c1,n T B,e E Q,e E T,d T G,y8,i B O,i D A,q5,o D L,d O M,j L S,b E Q,m8,h S K,l I D]),
  ([P D G K,P O R S,N F G K,P R S T],[a2,a4,f6,w6,b4,f Q J,c0,h Q I,f K D,e B M,m D J]), ([N I L Q,N L O Q,P D E I,N D G K,N F G M,N G M R,N E F I,N Q R S],[a1,a0,a5,d O M,o6,b5,h1,i7,n7,x2]),
  ([P E F J,P D G M,P R S T],[a1,a0,a2,a4,a3,a5,f6,w6,w8,o D E,o D M,b1,b8,a7,b4,a6,d9,j5,e9,g0,c L E,f Q J,m E D,m E F,o D B,c6,j M B,h A S,c0,o5,f R I,e3,g A T,f K G,f K J,g T K,c G R,b G T,j2,b F R,o D O,j M T,o D Q,e L A,j O A,m L K,l I B,w2,e A J,h B K,b F F,i J K,i D B,h Q J,y8,e E Q]), ([P O R S,N D G K,P I L Q,P R S T,P F J K,N F G M],[a1,a0,a4,a3,a5,d2,w6,w8,n S L,b8,b K A,a6,o9,j M F,c K M,o D B,e9,g0,c L E,j M B,o5,y2,j L J,g Q J,g A T,h A G,m L K,b F Q,i D B,e A J,b F F]),
  ([N L Q R,N D G K,P D G M,P R S T,N O R S,P I L O,P F L O],[a1,a0,a3,a5,d2,f6,w8,o D E,q8,a6,c K M,q2,g0,e6,c G Q,e G D,j M F,c G R,e A G,c3,q0,i D B,n T O,l L T,a S S,f K O]), ([N D G K,P I L Q,P R S T,P D G M],[a1,a0,a2,a4,a3,a5,d2,f6,w6,w8,o D E,q8,b7,b8,a R O,a6,y3,g0,e6,b B A,a R S,o7,j M F,o D S,f K F,c3,j O A,j O B,b B F,b I S,g8,b B D,d Q E,l O S,j8,d Q Q,q0,o D T,l Q D,j R F,a S S,f K I,f K O,q1,l L J,l L T,c B Q,i D B,i D G,f M S,b F G,h7,c L R,e A L,m B E,l R A,f L J]),
  ([P I L Q,P D G M,P R S T],[a1,a0,a2,a4,a3,a5,d2,f6,o D E,q8,o E A,b8,a7,b4,a6,e6,j M B,c0,j M F,b G T,f K A,c3,o D O,c1,n Q M,t3,f K I,o B G,j R G,q5,d1]), ([P D G K,P D G M,P R S T],[a1,a0,a2,a4,a3,a5,d2,f6,w8,o D E,q8,o E B,b1,b7,a7,b5,b4,a6,d9,e9,t5,b B A,c0,d O M,b G T,f K A,h1,o D O,c1,l T T,m8,n7,f0,f K I,h S K,l I D]),
  ([P G M R,P D G M,P R S T],[a1,a0,a2,a4,a S S,g G R,d2,f6,w8,o D E,q8,o E B,o E D,b7,b5,e I K,f K O,t5,b B A,l L J,c E R,l T T,c F L,l L L,o D J]), ([P D G M,P R S T],[a1,a0,a2,a4,a3,w8,o D E,q8,o E B,o E D,o E E,b7,a7,a6,e9,n4,b B A,o5,c1,o D Q]),
  ([N G M R,P R S T],[a1,a0,a2,a4,a3,a5,f6,w8,o E F,f5,b7,b8,a7,b5,b4,n4,a6,d9,j5,e9,c L A,g0,d L I,c0,c1,o5,a R J,e3,i A D,i A G,i D M,g T K,a S F,m Q L,b F G,e A J,i7,w3,x2,d K K,o D Q,n7,o A G,o B D,l G Q,f3,d T L,e A G,g M J,m D J]), ([N K M R,P R S T],[a1,a0,a2,a4,a3,a5,d2,f6,w8,o E F,o E G,b1,b7,b8,a7,b5,b4,a6,d9,j5,e9,g0,c1,e3,i A D,i D M,f0,m L A,b F G,i E D,e A G,e A L,c L R,l T T,f Q B,g T K,h M J,l Q F,h T A,n7]),
  ([P G R S,P I K R,P R S T],[a1,a0,a2,a4,a3,a5,f6,w8,o E I,b1,b7,b8,d8,d9,f K O,j5,e9,g M G,c6,e3,i O L,f3,j2,d S K,g D D,j S Q]), ([N L O Q,P R S T],[a1,a0,a2,a4,a3,a5,d2,f6,w8,o E F,o E I,b1,b7,b8,u9,b4,a6,q0,d9,j5,e9,c L B,g0,d L D,c B R,g M G,g S D,c6,f0,b L M,e3,i A D,i D L,i D M,g S R,f3,i E D,g R O,j2,b F G,h7,o A G,c L R,d O Q,e A L,j M D,f L A,o A B,h T A,n7,h1,c O S,d J T,l R A,l R T,n R D,o E J,l L J,l R J,m B E,j S Q,l O M,f B K])
]
private def rsT32 : List (List Lit × List Cid) := [
  ([P R S T],[a1,a0,a2,a4,a3,a5,d2,w6,w8,o E F,o E I,o E K,b7,a7,b4,a6,e9,c L E,c Q K,c B R,c0,o7,g T R,i A D,g S R,a S F,g S B,m A J,x2,e M S,e A R,i O Q,f D S,l L R,l O T,c R K,d S T,h B L,m B Q,f L A,l L L,i J L]), ([N G R S,N E I L,N D G M,P L O Q,N M S T,P M Q S],[a1,a0,a2,a4,a7,b4,l L J,l L R,m B B,n S D,d S T]),
  ([P D E F,N I L O,P I L M,P L M R,P E F G,P G R S,N D G J],[a1,a0,f Q T,b8,j S S,e3,g8]), ([N I L O,P I L M,P L M R,P B D G,P G R S,N A G J,P E F G,N D G J],[a1,a0,a3,o E O,f5,j5,z3,h E F,i Q F,d D B]),
  ([N D G M,P E F G,P K Q R,N D G J,P D E I,P L O Q,N K M Q,P L M R,N A G J,N M S T,P M Q S],[a1,a0,b0,a2,a4,a3,a5,b1,b7,b8,a7,m5,b4,a6,j1,c6,c E K,c0,g T R,a S F,x2,d S O,o E M,o E Q,l Q A,l Q S,i O K,z3,j5,f Q T,f R F,j S Q,j2]), ([P I L O,P D G M,P M Q R,P L O Q,N I J M,N I J O],[a1,a2,l O T,f9,l O S,n F O,b M R,f K F,b O L]),
  ([P B D G,N I L O,P D E I,N G K L,P K M R],[a1,a0,b0,a2,a4,b9,b7,a7,b4,f G R,d9,g M G,g S D,g S E,c0,f3,e O J,c J L,f K A,g B E,x2,u0,d S O,d S T,o E Q,m B B,l L J]), ([P L O Q,P D E I,P K M R],[a1,a0,a2,a4,a3,a5,b9,f5,b7,b8,a7,b5,b L K,b4,c B G,c B R,f G R,g F B,g K Q,g M G,g S D,g S E,a6,a M K,c E L,c0,c B Q,l G B,d0,f3,e O J,c J L,g T R,h A Q,l T L,f T K,g R E,f T A,o7,f S F,g B E,f T T,c K O,i9,q6,g S B,u0,e M S,o E R,o E S,o E T,u5,t0,n F O,f D I,f1,d T R,j7,j A F,m B B,n8,l L J,l0,f M G,e6,j T B]),
  ([N I L O,P D E I,N M R S,N L O Q],[b0,b9,n7,e L I,e O J,m E A,f T G,e L F]), ([N B D G,P B E J,P K M R,P D F G,P I L O,N I J O,N E I L],[a1,a0,a2,a4,a3,a5,b9,m1,f5,b7,b8,c B R,f O O,x7,g F B,g S D,n4,e4,l G B,a J G,a R J,z5,t0,f4,o D B,d B B,d B D,j8,d F K,b M E,l M F,d G M,e T D,j J R,a K S,m S F,b G K,f B F,o D D,i5]),
  ([N E F G,P B D G,P G M R,P O Q S,N M R S,P K O R,P D F G,N E G J],[a0,a4,a5,b9,b A K,o9,e5,e6,f J F,o A G,g D L,w5,c L J]), ([P D G M,N L O Q,P K M R,N I J O,P I L O,P E F G,P B D G],[a1,a0,a2,a4,a3,a5,b9,b S Q,b8,c B R,d9,g S D,n4,a6,c6,l G B,w5,o7,j5,g0,f K F,f Q O,e3,t2,h1,j2,m E A,w2,j M D,h7,e K A,e K Q,j O D,g S G,i A S,i E E,g D L,f L A,e6,h B K]),
  ([P D E I,P K M R],[a1,a0,b0,a2,a4,a3,a5,b9,o F A,b1,f5,b7,b8,u9,b4,c B G,c B R,f G R,g F B,g K Q,g M G,g S D,g S E,n4,a6,d8,c6,a M K,b L M,c B Q,l G B,h E K,f3,f4,e O J,o F B,c J L,c F D,f T K,c E D,o7,c G K,f T T,i9,f T E,m E B,f T I,b F A,c K O,o F D,c O O,q0,o F E,o F F,d L D,i D L,o A G,g R O,m E A,h1,e A A,h7,e F S,g S G,i D M,j D L,g0,c O F,m O T,e3,d6,j2,d O Q,g D F,i O S,e K M,z3,l L J]), ([N G R S,P D E F,P K M R,N B D F,P L O Q,N E F L],[a1,a0,a2,a4,a3,a5,b9,o F G,b1,a7,b4,c B R,g S E,l I O,l L J,a6,a K Q,l G B,l L M,c J L,l M L,m A D,g Q K,d A I,o7,m B R,e F K,c K O,d A Q,g S B,e J G,u4,f B M,e M S,g Q I,l L R,c Q A,j O R,o D D]),
  ([P D E F,P E F G,P B D G,P K M R],[a1,a0,b0,a2,a4,a3,a5,b9,a K O,o F G,a7,g S D,l G K,n4,a6,a K L,a K Q,e9,e O J,f Q O,e R A,m O T,t2,d6,m E A,h1,e L I,g T R,h S M,d Q O,o F I,z3,f Q T,i Q B,j T F,d A R]), ([P E F G,P B D G,P K M R],[a1,a0,a2,a4,a3,a5,b9,o F G,o F J,a7,c B R,g S D,n4,g1,a6,e9,e4,c T G,a F G,g7,e0,l G B,w5,o7,d L D,i D J,g S B,m E B,m E A,u3,c K O,d A A,y4,j B T,j D B,j D F,j D J,d A I,e E J,e F S,c T Q,j G J,m J G,i O M,n S F,z3])
]
private def rsT33 : List (List Lit × List Cid) := [
  ([P B D G,P K M R],[a1,a0,a2,a4,a3,a5,b9,o F G,o F K,b1,a7,b4,g M G,g S D,g S E,n4,g1,a6,e9,e4,o9,c0,x8,c J L,a B F,w5,a B E,d L D,i D J,o A G,m E A,u3,a D R,a G D,d A A,a A S,y4,e T K,j D F,e L I,g S S,g T R,e J G,d G E,m B B,f G A,l D A,h D R,e Q M,d D J,i M T]), ([N E F G,P G R S,P K M R],[a1,a0,a8,a2,a4,a3,a5,b9,o F G,o F L,a7,b5,e I L,b4,g S D,a6,o9,e9,e4,h6,c0,b R G,i M T,b I K,b I O,e Q M,g4,g B E,u0,g T R,l F K,m E A,e L I,l M B,j A Q,g B R]),
  ([P D E F,P I L O,P K M R,P E F G],[a2,a4,a5,o F G,o F L,a K O,n4,a K Q,a K L,f Q O,m1,h1,d6]), ([P I L O,P G R S,P K M R],[a1,a0,b0,a2,a4,a3,a5,b9,o F G,o F L,o F M,b8,c A K,c B R,g F B,g K Q,g S D,n4,e4,h6,o F O,c B Q,t0,d0,e O J,j D F,f D T,g7,d3,b D J,f A J,g J R,h E B,g K A,x5,d G R,a B K,h D A,e T F,f T K,i9]),
  ([P E F I,N I L O,N M R S,N J M O,P F I L,N E G K,P J M R],[a1,a0,a3,a5,b9,j A F,a7,b5,a6,l F K,g T R,m E A,e L I]), ([P G R S,P K M R],[a1,a0,a2,a4,a3,a5,b9,o F L,o F M,o F Q,b8,a7,b4,c B R,g F B,g K Q,g S D,n4,a6,c0,c B Q,d B I,t0,d0,b O J,f1,a K L,f S F,m1,o F R,g7,f Q O,f Q T,t2,j T B,m E A,d A K,e6,e L I,a K T,l0,g T R,f T K,n8,u5,i9,f D I,j7]),
  ([P K M R],[a1,a0,a8,a2,a4,a3,a5,b9,o F G,o F L,o F S,b1,b8,a7,b5,e I L,b4,c B R,g F B,g K Q,g S D,g S E,l I L,l I O,a6,e9,e4,h6,l L J,c6,l M J,c0,l L M,j3,t0,d0,e G G,c J L,l M K,l M L,i M T,u5,m B R,v6,u2,f S F,e K M,c K I,c K O,a L T,e J G,e J K,g J O,g S S,l L O,q3,g7,q0,e L L,m E A,j B R,o F O,g G I,u0,e A A,g B E,g4,c8,e Q M,i B E,l D J]), ([N B D G,P B D F,P J L Q,P M O Q,N G R S,P E I O,P I L O,N D G I],[a4,a3,b9,c7,h6,m R Q,a G O,c L L,d B B,a6,e5,l M G,e R T,l M F,b R F,d D O,d D F,b R I,o0,m4,f I S,g Q T,h I E,i B I,i G S,e Q J,l B S]),
  ([P B D G,P M O Q,N G M R,P J L Q,P J K O,N E F G,P D G M,P D G O,P I J O],[a1,a0,a2,a3,b9,q2,b7,a6,f L M,i F M,e9,h G L,u8,f G K,f I S,u7,m4,x8,o0]), ([N G J L,N B D G,P E I O,P I L O,N E F G],[a8,a2,a4,m R Q,x8,g4,x7]),
  ([P M O Q,N G R S,P I L O,N E F G],[a1,a0,a8,a2,a4,a3,b9,c7,b1,u9,b5,e I L,b A J,h8,d M I,d M J,d M L,a6,d L L,d S E,e5,l M J,b A I,b D D,b R F,u0,z8,b R I,f S E,a S T,l G Q,b D Q,v7,l M I,b R S,l K F,c E I,b R T,b E T,d R M,a T E,b O Q,b Q A,e K I,b S M,b S O,b T K,b L T,l K E,c D F,b Q J,v6,e J K,o G B,o G D,o0,m4,g J D,i F T,i G I,g4,o G A]), ([N G R S,N E F G,P I L O],[a1,a0,a8,a2,a4,a3,a5,b9,c7,o G E,b1,u9,b5,b A J,h8,d M I,d M J,d M L,d8,d S E,e5,d L D,b A I,n6,c F B,b D D,b R F,z8,c F A,b R I,f S E,c3,l G Q,b D Q,v7,l M I,l K F,c E I,b E T,d R M,b Q A,e K I,b S M,l F S,l K E,v6,d T D,e J K,q3,x8,o G D,u7,d9,f G L,h S K,h G L,e9]),
  ([P D E I,P F M O,P A D F,N I L Q,P I J M,N D G J,N G J L],[a1,a0,a2,a4,a5,h S K,b7,b5,d8,d T A,h T M,h5,f B R]), ([N M O Q,N G J L,P B D G,P G I L,P F G J,P I L O,N E G J],[a1,a8,a2,a4,a3,a5,b9,c7,c R G,d R J,b4,d9,x7,g M E,g M F,d L D,d R T,n6,l F G,e5,l F J,c O Q,c F A,e I S,f F G,c D T,c3,l G Q,d K O,g M L,u7,v7,b O J,e J O,o G G,e9,h G L,f G L,l S S,n J I,e L O,l T R,m B L,f G O]),
  ([N D E I,P F G J,P M O Q,P B D G,P I L O,P D E K,P D E G],[a1,a2,a4,a3,a5,b G F,b4,e9,e4,a6,c0,j D F,n3,a M E,a M A,y4,j B R,h G L,g O I,f G K,c3,u7]), ([P A B D,N I L Q,P I L O,N G K O,N A F G,P B D G],[a8,a2,a4,h B J,b4,d D D,c0,i D F,n3])
]
private def rsT34 : List (List Lit × List Cid) := [
  ([N G M R,P E Q R,P F G J,N D J L,P I L O,N G K O,P B D G,P J L Q,P K O S,N E I L,P G I L,P L Q R],[a1,a0,a8,a2,a4,a3,b9,l G Q,l G R,b5,f F S,d9,f O F,g M I,v7,d T D,o G K,c M O,c G B,l T D,m B D,c L F,c L R,g M Q,i L E,i M F,l B J,h M G,e T R]), ([N J K O,P F G J,N G J L,P I L O,P B D G,P D E I,P F G M,P J L Q,P G I L,P F G K],[a1,a8,a2,a4,a3,a5,b9,c7,d I S,d S G,c3,e I Q,b4,f F S,d9,f O F,g M I,a6,e5,a R R,c Q F,h S K,c M O,g O I,m A G,g O B,a R Q,e A S,m4,o G L,b I I,v8,b I F,i A D,i E A,e T Q,l Q F,w3,v7,d D D,o G K,c G B,a I G,c L F,g M Q,h M G,i M F]),
  ([N A B D,N B F M,N J K R,P E Q R,N D J L],[a4,a3,c L R,c L F,h M G,i M F]), ([N G J L,P B D G,P I L O,P B D F,N E F G],[a1,a0,a8,a2,a4,a3,a5,b9,c7,x8,b M I,b7,b5,d M I,b4,d9,x3,g1,a6,o9,e5,b G F,f F S,f J D,f O F,a R R,d K M,f M M,h S J,g O B,c O Q,c M O,a R Q,o G I,b D R,c T Q,o G J,h S K,o G M,u7,e T M,f B Q,f G K,g Q T,h T M,e A S,m4,w3,d T D,v6,g M Q,o G O,h B J,h G L,d D D,i E A]),
  ([P F G J,P O R S,P A B D,P B D G,P G J L,P I L O,N I L Q],[a1,a0,a8,a2,a4,a3,a5,c A S,b1,b5,f F S,g M E,a6,f0,h B J,c J O,j M M,d D D,m M Q,i E A,t5,h G L,g M T,f G L,e J I,h5]), ([P L Q R,P K R S,P B D F,P A B D,P E I Q,N E G K,P D I L,P I L O,N E F G,P A F M,P O R S,N G M R,N K M S],[a1,a0,a2,a4,a5,b9,d O E,b5,d8,t1,i7,o2,h5,d J M,l6,f G L,j I Q,i B I,l B L,e Q J]),
  ([N J K R,N I L Q,N E F G,P B D G,P A B D,P B D F,P I L O],[a1,a0,a2,a4,a3,a5,b9,c7,a B F,o G Q,b S O,d S J,e J A,l Q B,b1,m5,b4,x3,g1,a6,o9,e5,e K I,v7,c0,a B Q,t1,o G R,n3,d J L,f3,l I Q,a F L,e4,c T I,d D D,j A Q,j D F,i D F,i E A,f F G,q2,w9,h G L,m6,l K I,i F K,o G S,c B E,e J I,o6,v9,q3,g O O,l K O,l K T,f I S,d J M,u8,h I R,i J G,h D R,d D M]), ([N L Q R,P J L R,P A B D,P G J L,P B D G,P I L O,N I L Q],[a5,b9,c B E,d L T,v9,i E A,l K O,w9]),
  ([P D G M,P J K R,P G J L,P L Q R,P B D G,P A B D],[a1,a0,a2,b9,w5,w9,b1,b5,o0,l K L,e J K,v6]), ([N I L Q,P A B D,P I L O,P B D G,N E F G,P B D F],[a1,a0,a8,a2,a4,a3,a5,o G Q,o G T,b7,o9,c B L,t1,o I A,o I B,i E A,d D D,a F L,h B J,f3,f F S]),
  ([P L Q R,N D F G,P G J L,P I L Q,P I L O,N D G R,P A E G,P G I L],[a1,a0,a3,a5,b9,c7,a Q G,g R J,l G R,f5,b7,e5,e M Q,f F G,i M S,j D F,b T A,e4,g M S,f3]), ([P A B D,P B D G,P I L O,N E F G,P B D F],[a1,a0,a8,a3,a5,b9,a B F,o G F,o G Q,o I D,b1,b7,d M I,x3,g1,a6,o9,z3,n6,a B Q,g R G,t1,f0,o I E,m4,f I S,g Q T,u8,j M M,f3,e4,j A Q,g O O,j F Q,a M G,a M I]),
  ([N L Q R,P D E I,P B D F,N E F G,P G J L],[a1,a0,a3,a5,b9,b1,b7,a6,o9,m4,e J I,c G Q,q3,e J E,f Q F,g Q T,j M M,f3,f J G,h Q E,l L D,d O F]), ([P D F G,P L Q R,N E F G,P B D F],[a1,a0,a2,a4,a5,b5,b4,o9,c0,f J F,f J E,i7,u0]),
  ([P B D G,P B D F,N E F G,P I L O],[a1,a0,a8,b0,a2,a4,a3,a5,b9,o G Q,o I F,b1,b7,b5,m5,d M I,c A K,a6,d8,e9,c L F,g R G,o I G,f0,c E Q,h5,o I I,c O Q,f3,f O F,g M I,g M O,g M S,j M M,c M O,o2,b S L,e J K,f B R,e T O,e A S,b T A,v6,h T O,g M Q,c R L,i M F,h B L,h M G]), ([P F G J,P G J L,P B D F,P I L M,N B D G,P D E G,P L Q R,P A B D],[a1,a0,a2,a4,a3,b9,c7,g M S,b1,b7,a7,b5,b G F,b4,g M E,g M I,a6,b T B,e J K,g O G,c0,h5,o2,c1,b T A,m A K,m B D,v6,u5,l6,f0,g M R,j M M,v7,b L B,e Q G,f G L,b L E,h T L,h T R,h G O,e Q Q,z5,a D K,i S O,d F G,j I Q,h T O,t9])
]
private def rsT35 : List (List Lit × List Cid) := [
  ([P F M O,P I Q R,P A B D,P B D F,P L Q T,P D G K,P F G K,P O R S,P E I Q,P M O R,P I L O,P E I L,P D E G],[a1,a0,a2,a4,b9,e Q G,b5,b4,v6,c0,h T L,j B R,j I Q,g G J,i S O,m B I,e Q Q,l E S]), ([P I Q R,P E I Q,P L Q R,P B D F,P I L O,N E F G,P D J L,P L Q T,P E I L],[a1,a0,a8,a3,a5,b9,c7,o I I,o I J,b1,b5,b A J,d M I,d M K,o9,j D F,e5,a O I,c O Q,a F S,a T I,v6,b A I,l F O,l G A,a O G,z8,b G S,c L L,f S M,e Q E,l G Q,i7,i B A,v7,u5,d G E,o I L,i B I,a E B,e Q J,h G K,f E G,l B K,l B R,o G S,l F R,i F K]),
  ([P G J L,P L Q R,P B D F,P I L O,N E F G],[a1,a0,a8,b0,a2,a4,a3,a5,b9,c7,o I I,o I J,b1,b7,b5,b A J,d M I,d M J,c A K,b4,a6,o9,d8,e5,a O I,a F S,h6,b A I,b M B,c0,h5,a O G,z8,b O D,b G S,a G O,c L L,e Q E,e R T,o I K,f3,e4,c T I,j D F,j D Q,f S M,l G Q,l G R,o0,i7,v7,d D D,d D L,e J K,u5,d G E,i B A,o I M,a L T,l6,g Q M,o2,c3,i S M,l B K,b M M,g I M,e Q Q,e Q J,m B I,i B G,l E S]), ([P L Q R,P B D F,P I L O,N E F G],[a1,a0,a8,a2,a4,a3,a5,b9,c7,o I I,o I J,o I O,b5,a6,d8,e5,a O I,c O Q,j3,d J K,h5,a O G,f D E,h T R,j L M,c L L,a E D,f B R,f B T,e Q E,u7,j T G,c3,l Q D,l A A,c Q L,i B A]),
  ([P D F M,N F M O,P B D F,N B D G,N E F G,N L Q R],[a1,a0,a8,a2,a4,a3,a5,b9,c7,a G K,a F S,m1,h6,b1,b7,a7,b A J,d E A,b4,c B G,a6,o9,m4,a G J,c M O,h J F,e J I,b A I,b O B,c1,b G L,a D D,a O G,z8,b I B,c L L,e Q D,e Q F,e Q J,e Q K,z4,d K D,d K E,l B S,l B Q,m A G,c3,i A Q,u7,g O O,d G B,f3,d B S,q3,e4,a M F,m3,f A B,f I S,n G I,h I E,h I Q,b J L,a L J,i G R,i G S,l B O,j F A,e I S,c Q R,c B B,e L O,v9,m B F,l K O,l D R]), ([N F M O,P B D F,N E F G,P I L O],[a1,a8,a2,a4,a3,a5,b9,o I J,o I Q,d J F,b4,a6,o9,h6,m4,o I R,c0,h T R,i B J,b G S,j3,c3,h T K,o I G,g Q M,e4,j A S]),
  ([P B D F,N E F G,P I L O],[a1,a0,a8,a3,a5,b9,o I J,o I Q,o I S,b1,d M I,a6,m4,e J I,g Q T,n6,q3,d T A,m R Q,b E O]), ([P J K O,P A B E,N A D F,P D E J,N D M O,P F J K],[a0,i F R,i G F,i9,i5]),
  ([P K O Q,P Q R S,P D F G,N E F G],[a2,a4,a3,b4,a6,c0,h A D,m A G,d O A,g B F]), ([N Q R T,N A D F,N B E I,N E F G,P D F G,N L Q R],[a1,a0,a8,a2,a4,a3,a5,b9,e L O,e M I,e I L,c Q S,d M I,x7,a6,m4,a D F,n6,b A L,o J B,g J D,e6,c3,l F B,i F T,u0,l M D,g B T,j E O,j E Q,j8,c O L,o J A]),
  ([N A B E,P M S T,P A B D,P D F G,P G R S,N D M O,N E F G,P I L R,N G O R,N B E I],[a2,a4,a K M,j8,f S E,j I E,j J F,c M F,i T I,h O B,e S J]), ([N A D F,P A B D,P D F G,P G R S,N E F G,N B E I,N L Q R],[a1,a0,a8,a2,a4,a3,a5,b9,o J D,b1,m5,d E A,x7,a6,o9,m4,e J I,b A L,x8,m E K,o J B,e6,q3,c3,l F D,f I S,g J D,m E G,i F T,i G F,g B Q,u0,d O B,l L D,l K T,l L B,d O F,v9,e I S,a Q F,g B S,g E R,o J E,i5,h I G,i9,j F B]),
  ([N L Q R,N E F G,P G R S,N B D F],[a1,a0,a8,a2,a4,a3,a5,b9,b1,b7,g4,a6,o9,m4,e J I,x7,o J B,b A L,x8,c3,e6,q3,f I S,g J D,i G F,c L J,h J J,o J F,f B G,h I M,l L D,d O F]), ([N D M O,N E F G,P I L O],[a1,a0,a8,a2,a4,a3,a5,b9,c7,o G F,o I T,b1,n5,b7,b5,b A J,c Q S,d M I,b4,a6,o9,e5,g4,h9,c0,g R G,x7,g B M,f0,b A L,x8,l G R,i7,o0,d O M,u0,d Q F,e J K,i G E,f B E,g B F,i G G,c L I,a D F,o2,m B D,q7,n0,l6,c O D,c R L,h O I,i F Q,e S J,t9,i T I,j I F]),
  ([N E F G,P I L O],[a1,a0,a8,a2,a4,a5,b9,c7,o G F,o I T,o J I,b1,b7,b5,b A J,d E A,d M I,b4,o9,d8,e5,g4,h9,b A I,c0,a Q D,x7,g B M,h5,x8,l G Q,l G R,i7,o0,v7,u0,e J K,f E G,f L O,g E K,g B F,v6,h G D,h L T,o2,g B K,h D T,h J Q,l6,c R L,j B D,h F O,c M E,c M K,h L L,j I Q]), ([N I L Q,P E F I,P I Q R,N B D M,N A B E,N B D G,P I L O,P E I Q,P M O R,P D E M,N G M R],[a1,a0,a8,a2,a4,b9,b8,b5,e B A,h M E,l G Q,h K A,v7,a B M,g A J,j E E,x5,c S A,e E E,t0,h B O,v6,h L R,g F J,j J M])
]
private def rsT36 : List (List Lit × List Cid) := [
  ([P F G M,N A B E,P L Q R,P I Q R,N B D M,N B D G,P I L O,P E I Q],[a1,a0,a8,a2,a4,a3,a5,b9,c7,o J J,b8,b5,b4,d8,e5,h L I,b G L,h5,g J J,a B M,n8,c M A,c M O,g K E,h K R,o J K,g J S,w3,x5,h M A]), ([N A B E,N B D M,P I Q R,P I L O,N B D G,P L Q R,P E I L,P D M O,N B E I],[a1,a0,a2,a4,a3,a5,b9,c7,h6,a B S,c M K,b8,b5,b4,h M E,a6,j D F,d8,e5,a T L,a B R,o J L,b D K,h5,t2,h1,b B D,b B F,a E K,a B K,x5,h J I,h M A,a M R,g A B,g A I,w3,c M M,c S A,o J K,a J J,h B T,f A A]),
  ([N I L Q,P M O Q,P D J M,P I L O,P E G I,N F I L],[a1,a0,a8,a3,d G J,b8,e B A,a6,h J I,j E I,a M R,g A I]), ([P G M R,N B D M,P D J M,P L Q R,P I L O,N B D F,P E G M,P D F G],[a1,a0,a2,a4,a3,a5,b9,c7,b E B,n5,b8,b4,e5,b E A,f S M,g B M,z8,d0,d G F,t2,h1,g L F,o J O,w3,h L A,h M A,f B B,x5,h B E]),
  ([P I L Q,N B D M,P L Q R,N G M R,N B D G,P E I L],[a1,a0,a8,a2,b9,c7,l G R,f T J,j K S,l Q D,b8,b L K,e I D,l Q L,d B B,y5,i6,b M T,a L K,h T I,b O M,f B B,w3,h B E,h M A,x5]), ([N F I L,N I L Q,P I L O,P D J M,N J M O,N B E G,N B D M],[a1,a0,a2,a4,a3,d G J,b8,h J O,h M A,f S E,e J O,z8,o J O]),
  ([N E M O,N G M R,P L Q R,N A E G,P E G K,P I Q R,N B E F,P I L O,P G I L,P F I L],[a1,a0,a2,a4,a3,b9,o J J,j E I,j E E,b1,b5,b4,z8,g7,d E E,c0,f S E,f Q L,c R G,j Q O,o0,f S K,e J K,v6]), ([P A B D,P E I L,P L Q R,P I Q R,P I L O,P D M O,P D F G,N B D F,N B E I,P G R S],[a1,a0,a2,a4,a3,a5,b9,o J J,n5,b5,b4,a S M,j D F,d8,c0,a S O,b A Q,h5,a R T,q4,q2,h M E,o J Q,o J M,a K A,l I F,i7,o J R,d I G,l G Q,v7,f E G,h F O,h F Q,d E T,o J S,h G B,h1,o J T,g A J,h K R,h T E,d G E]),
  ([P E I L,N B D F,P I L O,P L Q R,P D M O,N B E I,P D F G,P I Q R,P G R S],[a1,a0,a2,a4,a3,a5,b9,o K A,b5,a S M,d8,y3,e9,a S O,h5,f T I,v7,f L O,q2,o J M]), ([P F I L,P I L Q,P L Q R,P I L O],[a5,b9,c7,i6,o J J,h1,e5,l G R,g J J]),
  ([P G M R,P I L Q,P L Q R,P A B E,P I L O,N B D F,N B D M,P D F G,P D G M],[a1,a0,a2,a4,b9,c7,o J J,o K D,b1,b8,b4,e5,l Q L,c6,a R T,v8,o J Q,h B G,d E D,j A J,j A K,w3,c R T,g F S,h D L]), ([N B D F,P L Q R,P G R S,P I L O,P D F G,P D M O,P J Q R,N B E I,P I Q R],[a1,a0,a8,a2,a4,a3,a5,b9,c7,o J J,o K B,d F D,b1,b8,u9,b5,a S M,d8,j8,e4,d F G,c6,a S O,h5,y3,f T F,l Q D,l Q L,o K D,d F E,q4,b T A,b M T,f A O,q2,o K E,b O M,l G R,o0,w3,d B B,y5,j3,h M A,n1,g F J,x5,u2,h B G,e L E,h B E,d E D,f S B,j J Q,d E Q,e T D]),
  ([N Q R S,P G R S,N B E I,P D M O,P I L O,P D F G],[a1,a0,a2,a4,a3,a5,b9,c7,b5,a6,a S M,d8,l6,e M Q,e O D,m4,e5,a S O,c F I,h5,o K F,a O S,m1,a G K,f K I,f L M,f L O,c F A,e O B,c3,l1]), ([P L Q R,N F I L,P I J M,P D F M,P D M O,P Q R S],[a1,a0,a2,a4,a3,a5,b8,b5,a6,d8,o2,c J S,h5,c B T,c J R,c B S,f E G,g D E,a E B,c O S]),
  ([N B D M,N L Q R,N M O Q,P I J M,P Q R S,N F I L,P E F G,P D G M],[a1,a0,a8,a2,a4,a3,a5,e E B,q2,n5,b8,u9,b5,b4,t2,d8,l F G,n6,h L A,h M A,l F K,c0,h L I,e I S,y5,a J T,x5,u5,d E D,l T R,d I D,a B M,g G L,f R D,e0,j F G,j G M,e S S,f A T,d E Q,h B E,f S B]), ([N F I L,P Q R S,N B E I,P D M O,P E F G,P D F M],[a1,a2,a4,a3,a5,c7,b4,g J I,a6,a S M,d8,g J D,a S O,l F G,l F J,e I S,c D T,c F J,l T R,e B G,b O J,e J O,o K I,e E B,o K J,m6,f L S,y3,e9,j8,i K E])
]
private def rsT37 : List (List Lit × List Cid) := [
  ([P B D M,N G J L,P J K O,P E I L,P K Q R,P Q R T,P M O S,P D M O],[a2,a3,m6,f L R,e9,m B L,h S K,g F G]), ([N L Q R,P J K O,P I L O,P F I L,P M O S,P D M O,P D E M,P E I L,N M O Q],[a1,a0,a2,a5,o J J,i6,b1,d I M,d R T,t2,l F G,n6,e J I,e I S,e L O,q3,o K L,a G T,h L I,j3,g F G,m B L,f E J,g A L,j E E,j E J,n8,d E R,h F Q]),
  ([P Q R S,N B E I,P D M O,P I L O,P D F M],[a1,a0,a2,a4,a3,a5,o J J,b1,n5,b5,b L K,a6,d8,g J I,o K K,c6,g J D,a T S,j L R,h1,i6,b J E,e K J,l F G,g J A,b O J,n6,e I S,c3,e J O,d F G,l T R,h L A,o K M,o2,g J Q,l K D,g7,f Q Q]), ([P F I L,P I Q R,P L Q R,P I L O,N B E I,P D M O,N G R S],[a1,a0,a8,a2,a4,a3,a5,b9,c7,i6,o J J,o K D,n5,b5,e I L,j L O,b4,h1,d8,d I Q,e D G,e5,g J I,d F G,l M J,b M D,c0,h5,g J J,b G Q,j D F,l L G,a K E,l G Q,l M I,v7,c E I,f E G,f L O,e B J,a G T,h L I,b Q A,o J M,e K I,h F Q,b T G,d E T,h L A,h G B,g A J,o J T]),
  ([N B D M,N G J L,P E G M,P I J R,N B E I,N F I L,P L Q R,N G M R,P I L Q,P I J M,P E F G,P F G M,P D G M],[a1,a0,a8,a3,b9,l G R,h L I,q2,n5,b8,u9,e I D,y5,d E D,o J R,h L A,h R A,h M A,j K E,j8,x5,f B B,e T G,h B E,a J I,f S B,d E Q]), ([N B E I,P D M O,P I L O,P D F G],[a1,a0,a2,a4,a3,a5,b9,c7,o J J,b8,u9,b5,b L K,b4,x7,a S M,d8,e5,b L M,a S O,a O S,o K O,l6,m4,o K G,h5,b R F,d S E,e D G,l L G,o K Q,b R I,b G Q,b I S,b E D,b I J,l M I,c E I,e B J,b Q A,e K I,b S M,b T G,l K E,v6,e E E,e F D,o0,o K R,q4,y3,e9,j8,f T J]),
  ([P E I L,P M O R,P D M O,P B E I,P I L O],[b0,b9,f O B,c A K,v7,h L Q,f L O]), ([P B D M,N K M Q,P D M O,P M O R],[a1,a2,a3,a5,b9,c7,q4,f L O,a6,e5,c K S,e O B,f L M,c F A,d R T,c3,f S M,l1]),
  ([P L Q R,P D M O,P I L O,P B E I],[a1,a0,a2,a4,a3,a5,b9,c7,o J J,n5,b7,b8,b5,m5,b4,a6,a S M,d8,e5,a J L,c E Q,a S O,h5,c F I,a R T,o K T,o L A,q2,a I J,h L M,h L R,z5,g F D,g F R,g F S,o2,e J O,w3,e G J,f E F,d T D,a E I,v6,h E A,g F J,j J L,c M D,h J S,h L I,d O M,h1]), ([P D M O,P D F G,P I L O],[a1,a0,a2,a4,a3,a5,b9,o J J,o K S,b7,b8,u9,b4,a6,d8,o L B,c0,a T S,c G Q,m4,v7,g J A,g J D,c3,t2,l F E,l F G,l7,e I S,b O J,l T R,e J O,h L M,m6,f L O,f L R,j5,g0,l G F,f Q L,f Q Q,f R D,l K J,m B L,e A K,e K F,e L O,l G E,j M Q,i I A,w2,d9,h B D]),
  ([P A B D,N G K Q,P Q R S,N E F I,N D M O,N K O S,N F I L,P B D G,P F G M,P D F G],[a1,a0,t1,e I Q,b1,d6,n K Q,c6,e Q T,j2,i I F,i G D,d O S,l R Q]), ([N M O Q,N G M T,N L Q R,N D M O,N E F I,N F I L,P B D G,P F G M,P D F G,N G M S],[a1,a0,a2,a4,a3,a5,b9,d M B,b B F,d O O,b7,b4,d9,l K I,l F G,m4,b B D,l F J,e I S,m A G,e4,c D T,l L B,c3,i F M,d K O,l K J,o L E,g0,i J Q,b F J,e A K,e A M,m B L,l R E,l M T]),
  ([P K Q R,P D E L,N I J O,N G M T,N L Q R,N D G K,P I L R,N G M S],[a1,a2,a4,a3,b9,a R O,l K I,a6,m4,g S M,l L B,m A G,i I E,c D D,c3,b F J,e A K,d K O,l K J,e A M,m B L,l R E,l M T]), ([N A B D,N B M Q,P A E F,N G M S,P I L R,N I K Q,N F G O,N I J O,N G M T,N L Q R,N D G K],[a1,a0,a2,a4,a3,a5,b9,l K I,g0,a6,m4,o L G,l L D,m A G,c A J,e I S,c3,e L E,j O J,l F G,l K K,l K L,e6,a K I,l R S,h B K,e A M,h Q J,i M E]),
  ([P F G M,N E F I,N F I L,N D M O,P D F G,P B D M,N L Q R,P B E I,P E F G],[a1,a0,a2,a4,a3,b9,b B F,w2,q9,d O O,b1,b7,b L K,b4,a6,m4,b B D,f E O,x4,h F K,i F F,c6,c0,e4,l K I,l L D,j2,f E L,i F M,m A G,j O G,e B L,c3,u6,l K J,z5,o L F,c I M,f A B,f I S,o7,h Q I,w0,o L I,t1,u8,o L E,d6,b L S,i I T,l K G,d O S]), ([N K Q R,P A B D,N F I L,P Q R S,N E F I,P I L O,P D E M,N D M O,P B E F,N F G M,N D M Q],[a1,a0,a2,a4,a3,a5,c7,b B F,e I S,b1,j L L,a6,t2,i K L,c6,c F O,h A I,f I S,f Q F,j2,y2,d Q Q,j M D,h I T,j M F,n G I,c A G,o A I,z4,u8,c A I,w9,h E D,d O S,l L D,d6,i I T])
]
private def rsT38 : List (List Lit × List Cid) := [
  ([N G M S,N D G O,N F I L,N E F I,P A B D,P Q R S,N F G M],[a1,a0,a2,a4,a3,a5,d E D,g8,b1,b4,l K I,a6,a S M,t2,c6,c0,l L D,m A G,f I S,g L T,j2,a T D,b Q Q,d B S,c3,d A A,j M D,a S Q,n3,h I T,j M F,l K J,o L K,z4,l R Q,l L B,h E D,d O S,d6,i I F]), ([P J K O,N D G M,P I L O,N D G J,P A B D,P F L O,P D E M,N A M O],[a2,a4,c7,o J J,h I T,g J I,o A I]),
  ([P B D G,P A B D,P Q R S,P I L O,P D E M,P D F G,N F I L,N E F I,N F G M],[a1,a0,a2,a4,a3,a5,c7,b B F,b7,e Q R,a6,t2,b B D,h A I,f I S,b E I,d Q Q,u8,c T K,o L L,w9,i A G,m Q L,o L M,d6,d T K,e O T,m A G,f G S,l B E,h E D,z4]), ([N B D G,N B M O,N D M O,N F I L,P Q R S,P B E F,P F L O,P B E I],[a1,a0,a2,a4,a3,n G I,b7,a6,c3,z5,m A G,g F D]),
  ([P K O Q,P D E L,N L Q R,P M O Q,P B D G],[a1,a0,a2,a4,a3,b9,c7,a7,b4,a6,m4,c0,c1,h A D,m A G,f K B,g S F,i D B,m E G,b F G,e A K]), ([N Q R T,P D E L,N D J K,N L Q R,N I K Q],[a2,b9,e A K,e L B,m4,i J K,g S M]),
  ([N D G M,P I L R,N K M S,N L O R,P E I K,P D E I,P D E L],[a5,b9,i A E,i D M,l R K,b F I,e A M]), ([N E F I,N F I L,P I L O,P D F G,N L Q R,P B E I,P B D M],[a1,a0,a2,a4,a3,a5,b9,b B F,w2,d E D,d O O,o J J,o L D,b1,a F R,a6,m4,b B D,o L J,c6,c G Q,e4,t2,j2,d Q R,v7,f Q F,j M D,o L Q,d9,o L O,g0,o L R,c A E,d S L,c3,g S J,j M F,c A G,e6,e L E,h B K,h D K,h Q J,o L S,m E G,g S F,o L T,f D Q,l K J,l K L,l R O,i M E,e A M]),
  ([N I L R,N G O Q,P A B D,P I L Q,P J K O,P B D G,P Q R S],[a1,a0,a8,a2,a3,a5,f5,e B B,a6,n6,f I S,u8,h I T,i J F,h E F,d D E]), ([N A M O,N G M T,N G M S,P I L R,N I J O,N L Q R,P E F L,P A B D,P B D G],[a1,a0,a2,a4,a3,a5,b9,c B E,u8,b1,f5,l K I,g1,a6,m4,a S M,c6,c G Q,l L D,m A G,c B A,i I O,c3,o J I,b E F,l7,h I T,l K J,a K L,d A D,h E F,m F T,a M G,d D A,j O I,j F O,i J E,b K R,c S D,e G D,e G F,a E R,l R E,l R O,l M T,h I S,m B L,e D O]),
  ([P D G M,N I J O,N L Q R,P E F L,P A B D,P B D G,P I L Q,N D M O,P D E J],[a1,a2,a4,a3,a5,b9,w9,i4,a6,m4,l K I,l L D,m A G,c3,l7,i F R,l K J,o M B,o M D,f I S,l F G,d T M,j F S,b K R,e G D,e G F,m B L,l R E,l M T]), ([P B D G,N F I L,P I L O,P D E M,N D M O,P D E J,N L Q R,P E F I],[a1,a0,a2,a4,a3,a5,b9,e E B,b1,f5,b8,d9,a6,m4,c6,e3,c G Q,a F G,j5,e0,h4,d6,g K K,i G B,o M E,y4,d L D,i A G,i E A,j D B,j D F,f I S,b K L,b K Q,e4,e G D,e G F,m E G,g S F,m A G,d T K,h I T,h E F,d D A,d D E,i D T,l R K,d S L,i A E]),
  ([P D G J,P Q R S,N D M O],[a1,a2,a4,a3,u6,g F D,a6,c3,m A G]), ([N J K O,N L Q R,P D F G,P I L O,P B D M],[a1,a0,a2,a4,a3,b9,c7,o J J,o L D,e D J,c3,y2,a7,b4,a6,m4,c0,c F O,c1,h A D,m A G,o M G,c F I,f G S,g B F,g K R,g S F,c F A,j L S,d0,m E G,f S G,e G D,j B R,b K O,j B Q,e0,e3,d E D,o M A,j8,e S O,h E G,l B E,e6]),
  ([P D E F,N B D G,P J K O,N B M O,N D M O,P F L O,P I L O,P G M S,N D G J],[a1,a0,a5,o J I,b8,f Q Q,e3,h1,d E D,n G I]), ([N B D G,N A M O,P J K O,N E M O,P D E G,P G M S,N J O Q,P F L Q,P I L Q,N E M Q,N B M O,P I L O,N D G J,N I O Q,P D F G],[a1,a0,a3,a5,h6,c A Q,o L D,b8,h I Q,b K O,t0,o M J,d G O,g7,d3,e0,h E B,j B T,j E E,j G F,f A K,x5,a B K,m F K,h I J,i9])
]
private def rsT39 : List (List Lit × List Cid) := [
  ([N A B D,P G M S,P D F G,N L Q R,P B D M,P I L O],[a1,a0,a2,a3,a5,o J J,o L D,o M I,b8,y3,j5,e9,u6,f Q Q,i F Q,e3,h1,j8,o M A]), ([P G M S,P D G M,P D F G,N L Q R,P A B D,P B D M,P I L O],[a1,a0,a2,a3,a5,b9,a T B,w9,a B I,o L D,o M I,b1,f5,u9,a F O,a6,m4,a T A,l7,u6,e J I,a B T,e S J,b L O,g T L,a R J,j3,g R Q,d B B,q3,c I M,f A B,f F M,f I S,m E G,o7,j E I,e G D,e L O,f F Q,z8,o M K]),
  ([P I J Q,N E M Q,N D M O,N G O Q,P E F G],[a1,a0,a3,b8,j G T,j O F,g7,i F F]), ([N E F I,N B D G,N D G J,N D M O,N G M S,P J K O,N B D F,N G O R,N G O Q,P J L Q,P F L O,P E F G],[a1,a0,a2,a3,b9,b5,l K J,g7,i F F,i F J,j O K,j O L,o4,i G F,e6,l0,d E D,d E K,d E M,j R L,i F I,v9,l A O]),
  ([N B D G,N G M S,P I L O,P J K O,P J L Q,P O R S,P A B D,P B D M,P Q R S,P D F G],[a1,a0,a2,a3,a5,h6,o J J,n K Q,a B I,m1,o L D,f5,b7,b8,b L K,l7,a F O,a6,u6,b L Q,a B T,g T L,l L D,a R J,j3,d B J,t0,g R Q,d B S,d B B,d B E,q3,l K S,d G O,l K G,c I M,f F M,f I S,b J I,d G Q,o7,j E I,h I Q,f F Q,z8,o M O,e K F,m E G,e S J,i T O,o M Q,b B A,h E B,j E E,j F M,j G E,x5,h I L,a B K,m F K,h I J,i9]), ([N D G O,P E F I,P D E M,N D M O,P B D G,N L Q R,P I L O,N G O Q],[a1,a0,a3,b1,g1,e J I,i I O,b E F,d A D,a M G,j D S,j F R,o M F,c T K]),
  ([P E F I,P B D G,P D E M,N D M O,P I L O,N L Q R,P A B D,N G O Q],[a1,a0,a3,b9,o M S,b1,a6,m4,u8,h M K,e J I,f I S,a O D,j E E,j G Q,o M F,c T K]), ([N F I L,N E F I,P D F G,N L Q R,P I L O,P B D M,P A B D,P B D G],[a3,b9,b B F,d E D,o J J,o M A,a F R,m4,b B D,o L O,j8,e S L]),
  ([N D G O,N K O S,P Q R T,N D M O,P D E F,N G M T,P G J O,P L R S,N F J O,N B D F,N G O Q,P F L Q,P D F K],[i J B,i J A,d A T,l A I,l A O,l M T,i E Q,m B L,d Q M]), ([P D G M,P A B D,N L Q R,P D F G,P I L O,P B D M],[a1,a0,a2,a3,a5,b9,o J J,o L D,o M I,o M M,b1,u9,b5,a F R,a6,m4,l7,l K J,e J I,c G Q,l L D,b L O,v7,g R Q,o M R,i4,o M T,g7,d O R,o O A,i F F,b J I,h1,j O I,j O K,j O L,i F J,t1,c B E,e L O,d Q T,o4,d A Q,v9,i G F,e6,i F G,o O B,e R J,u8,l A F,f I S,d A T,i J S]),
  ([P A B D,N L Q R,P I L O,P D F G,P B D M],[a0,a3,a5,b9,o L D,o M I,o O D,a F R,m4,a I E,i E B,o A G,d D J,h1,a F M,o L O,o M F]), ([N L Q R,P B D M,P D F G,P I L O],[a1,a0,a2,a3,b9,o J J,o L D,o M I,o O E,b8,a6,m4,u6,y3,j5,e9,o M L,e3,i F F,i F Q,l L D,j8,d T A,o M A,j O I]),
  ([P Q R S,N A B D,P L Q R,P I L Q,P E F G,P A E F,P D E F,P F I K,P B E I,P J L Q],[a1,a0,a8,a2,a4,a3,a5,b9,c7,g I F,l S I,l S J,g I R,l T A,l Q D,b7,a7,b5,b4,g0,a6,e5,l Q L,c L Q,l A B,c L R,l G B,f M T,o2,c J S,h A O,b M F,w3,f K T,l B B,c J R,f E O,f L I,f E S,g T F,j M D,l O R,i E G,d L Q,h7,m A T]), ([N D G M,P B D I,P D E Q,P E Q R,P E F G,P B E F,P F I K,P O Q T,N I K O,P L Q R,P I L Q,P D E I],[a1,a0,a2,a4,a3,a5,b9,c7,i L I,b1,b7,a7,f M B,b4,a6,e5,l Q L,f M E,c6,i A D,f3,c1,i A E,i A K,w3,j0,c R J,d S L,f O T,h1,m A T,m B T,h B S,c O S,l O R,f A A,f B L,h M I,l B D,i M D]),
  ([P D G M,N F G M,P D E I,P I L Q,P L Q R,N E F L,P B D G,P F I K],[a1,a0,a2,a4,b9,c7,l Q D,f5,b7,d9,e5,b M T,c B L,a R J,f K I,a9,b O M,j R A,j R J,l G R,f T F,w3,e L E,d R B,c Q E,b T A,f T B,l K L,l T B,f D Q]), ([N F G M,P E Q R,P B E F,P F I K,P L Q R,P I L Q,P D E I,N A B D,P I L O,N E F L,P B D G],[a1,a0,a3,a5,c7,o J J,o O J,a7,g0,c L F,a6,j M D,i E A,i D M,c1,c L Q,h7,o O I])
]
private def rsT40 : List (List Lit × List Cid) := [
  ([N O Q T,N G M S,P O Q S,P D E L,N D G J,N I J O],[a1,a0,a2,a4,e K A,a7,l K I,l K Q,m A D,i B R,h7]), ([N A B D,N I J O,P D E F,P B E F,P F I K,P L Q R,P I L Q,P I L O,N E F L,P A E F,N E I L],[a1,a0,a2,a4,a3,b9,c7,l Q J,o J J,l Q D,b7,a7,m5,y3,e9,g0,a6,h B D,c E Q,j8,c E F,c1,d9,f O A,b T A,o O G,c K Q,e A S,c K O,o O K,q0,f E M,f E O,l I B,l K L,o O L,m B T,c D D,c3,d K O,l1,l K R,e O B]),
  ([P F G M,N D M R,P F I K,N F I L,P J K R,P A B D,P D F G,P E F G,P D E F],[a2,b9,t1,f Q Q,d6,l K L,i R J,e L E]), ([N G M S,N F G M,P F I K,P J K R],[a2,b9,c7,l K L,e5,e L E,b R I,j R A]),
  ([P I K R,P A B D,P L Q R,P I L Q,P D E I,P D F G,N F I L,N D M R,P F I K,N F G M],[a1,a0,a2,a4,a3,a5,b9,i R J,j R A,b7,b4,a6,t2,d M F,d6,a S R,g T E,e O T,a S S,i A D,w3,f I F,l B G,h E D,d K B]), ([P B D F,P J K R,P K R S,P A B D,P D F G],[a0,a2,e O T,f I D,l B F,h E D,z4]),
  ([N F I L,N E F I,P D F G,P B D M,P I L O],[a1,a0,a2,a3,b9,c7,b B F,w2,d E D,q9,d O M,o J J,o L D,o O F,d O I,b1,b7,e5,b B D,l Q D,l Q L,b I S,c6,e4,j2,i F M,o O M,e S G,i S A,o O O,o O Q,o O R,e L E,o O S,d6,o4,i A K,g D T,w9,e6,l0]), ([N B D F,P F G M,P L Q R,P E F G,P B D M,N D M O,P J K O,P D E F,N J O R,N D F I],[a1,a0,b0,a2,a4,b9,c7,f Q O,f Q Q,c L I,d A J,b1,b7,b5,l E T,e5,l1,l K I,i7,f Q M,e S G,o2,b G R,i Q K,l6,d A Q,j S I,j S L,i F G,i F I,e6,d E K,i G F,e S L,o4,h J J,j T E,c M K,e J K,j I I,m B D,v6,e S J,i T K]),
  ([N E F I,P B D M,P D F G,P I L O],[a1,a0,a2,a4,a3,a5,b9,o J J,o L D,o O F,o O T,b7,b5,b4,x7,g7,a6,d8,i G E,h1,i6,o K D,c0,j L R,h5,f Q O,f Q Q,f Q L,l G Q,l K I,j L S,v7,o2,y8,l K R,e A S,c3,o Q A,t1,e9,c L F,i F Q,c R L,d T D,a E L,h B L,v6,h F K,l K L,f A D,i M F,h Q J]), ([P B D F,P E F I,P D F G],[a1,a0,a2,a4,a3,m1,b8,a F G,d9,e3]),
  ([P D E F,P B D M,P E F I,P I L O,N D M O,P L Q R],[a1,a0,a2,a4,b9,c7,a K R,o J J,b7,b8,b4,e5,i F Q,a K O,f R D,e3,f S E,f D E,d9,g F S,o M G,b B T,w3,e G J,d F G,d R G,i G J,c L L,h B I,o3,e S G,c M D,i Q O]), ([N I L Q,P F Q R,P A B D,P B D M,P E F Q,P J R S,N B D G,P I L O,N E M O,N F I L],[a1,a0,a8,a2,a4,a3,d G J,e E E,b8,b5,e B A,t0,j E I,g F D,z8,m B D,f S E,e S J,j I L,i T L]),
  ([P G M R,P D G M,N D M R],[a S S,a S R]), ([P I L Q,N B D G,N D M R,P L Q R],[a1,a0,a2,a5,l Q D,f5,j1,i S A,o Q G,a R J,l G R,d B B]),
  ([N B D G,P A B D,N D M O,P B D M,P E F Q,P J R S,P I L O,N F I L,P L Q R],[a1,a0,a2,a4,a3,a5,b9,c7,b8,b5,a F R,d8,e5,h5,e S G,i R D,o Q I,d G J,o Q F,t0,e G J,o M G]), ([P K M S,N I L Q,P I L O,P B D G,P A B D],[a1,a0,a2,a4,a5,f5,f G S,l K I,h E F,w9,d D D,i E A])
]
private def rsT41 : List (List Lit × List Cid) := [
  ([N D G M,P K R S,P A B D,P E F Q,P F Q R,N I L Q,P D E J,P I L O],[a1,a0,a2,a4,a5,f5,i A G,i E A,j J L,d D D,f I D,h E F]), ([N I L Q,P E F Q,P I L O,N D M O,P B D G,P A B D,N D M R,P L Q R,N F I L],[a1,a0,a8,a2,a4,a3,b9,c A M,c A S,o Q K,d G J,e E E,b1,b8,b5,e B A,b4,a6,e B D,f0,h J I,o2,v6,c0,i F S,e G J,n3,b F A,o Q L,c T Q,w5,w9,a M A,l G Q,l K L,v7,j J L,l K F,i F R,j J K,c3,m M L,y8]),
  ([P G K O,N G M R,P J O R,N G M S],[a1,a2,a3,b9,b M L,a6,l K R,y8,e O B,c3,l1]), ([P D G M,N F G K,P J O R,P E F L,N D G R,N E G L,P L Q R,P I L Q,P B D G,P A B D,N D M R],[a1,a0,a2,a3,b9,c7,a S S,w9,l Q D,a7,g1,a6,o Q O,b M T,l K L,c1,e B L,b M S,m B T,i O J,e F S,j B Q]),
  ([P B D M,P D F G,P I L O],[a1,a0,a8,a2,a4,a3,a5,b9,c7,o L D,o O F,o Q B,b1,f5,b7,b8,a7,b5,b4,a F R,a6,d8,e5,o Q D,o Q E,c6,c0,c1,h5,j5,c S L,e0,c S R,e S G,g K F,i R D,d A Q,j E B,j E E,b F T,d6,e B R,i R I,e K I,o Q J,g1,n3,o Q M,i F L,a O Q,l Q D,l Q J,l Q L,b M T,b Q B,b Q A,z3,o Q Q,y4,i A J,j D B,j D F,w3,e F S,e4,f I F,i A E,h E F,d D A,i D T,d S L,m A T,m B T,l O R,e R R,i T A,i T D,l S G,j J I,e G J]), ([N L Q R,P D E M,P I L O,P D F G,P B D G,N F G M,P D E J],[a5,b9,o L D,o O F,h1,m4,c L S,o M F,o L O]),
  ([P B D F,P J M R,N J M O,P A B D,P D F G],[a2,a4,b9,c7,e O T,b4,e5,f I F,l B G,h E D,d K B]), ([P I L Q,P L Q R,P D E I,P A B D,N E G M,N B G J,N D G M,N F I L,N J M O,P D F G],[a1,a0,a3,a5,b9,c7,f8,b1,f5,b7,b8,a7,a6,j1,e5,l Q L,c6,i A D,c1,i A E,w3,d F E,f I F,o Q T,h E F,h E I,d6,d D A,m Q L,i D T,h K A,d S L,c M B,c M D,j D B,e F S,m A T,m B T,l O R,e R R,i T A,i T D,l S G,j J I,e G J]),
  ([N D G M,P D F G,P I L O],[a1,a0,a2,a4,a3,a5,b9,o A G,o L D,o Q R,n5,f5,b8,b5,b4,i A M,a6,j1,d L D,i E A,h1,c L S,h M E,h O I,h O F,x3,g T E,f9,h O B,u3,d A A,y4,j D F,j D I,e4,c T K,i A G,o Q S,o R A,d D D,d J A,d O M,o Q K,h E F,v6,e3,o2,f I D,c S R,e G J,j J L]), ([P A G J,N I L Q,N B D M,N D M O,P I L O,N B D G,P D J M,P E F I,P L Q R],[a1,a0,a8,a2,a4,a3,b9,d D S,h O I,a I J,n5,b8,b5,e B A,a E S,b4,f G S,h G J,a6,d J A,h J S,i G J,c0,f I E,o2,f F M,m B D,v6,e G J,j E E,f I I,f I D,d G J,o J S,l Q B,a J R,t0,h M A,h L L,v7,h M D,f D E,u6,l R D,e E Q,f I L,j B R,d F G,h B I,h O D,c M D,j J K]),
  ([N F I L,P F Q R,N B E F,N I L Q,P I L O,N D M O,N B D M,N A G J,N B D G,P D J M],[a1,a0,a8,a2,a4,a3,b9,c7,b J O,d G J,e E E,d D S,h6,n5,b8,b5,e B A,b4,a6,e5,b J M,a J R,h E J,t0,h M A,i G J,c0,g I S,h M D,c M T,a R L,f D E,g F D,g F S,u6,o J S,h O E,m B D,l Q F,e E Q,h L L,g G A,b K Q,g G I,e G F,j B R,l R B,d F G,j J J,h B I,c M D]), ([P F I L,P L Q R,P D F G,P I L O,P E F I],[a1,a0,a2,a4,a3,a5,b9,c7,o L D,o Q R,j E E,b5,b4,a6,h1,e5,d D S,c0,g B M,g A I,i7,h K R,h T E,d G E]),
  ([N B E G,N F I L,P L Q R,P I L O,P D F G],[a1,a0,a8,a2,a4,a3,a5,c7,o L D,o Q R,o R B,b1,n5,b8,b L K,b4,x3,a6,d F B,d D S,h M E,c6,a R T,m1,g T E,a J G,o J Q,o J S,a J L,l G R,l Q D,l Q L,o J R,d F E,d E Q,y5,b M T,e4,f S D,b O M,f A O,w3,h B E,h M A,x5]), ([P I J M,P J K R,P E F I,P B E G,N E I L,N B D M],[a1,a0,a2,b9,c7,b1,b7,b8,e5,c6,h L M,h M A,j A J,j8,u2,a J K,e T A,e T G,l K L,j K F,e L E]),
  ([P I L Q,N E I L,P I L O,P L Q R,P D F G,P E F I],[a1,a0,a2,a4,b9,c7,o K D,o Q R,o R B,o Q D,l Q D,b7,b4,e5,o R G,q2,b M T,o R I,w3,b O M,g F S,o K E,z5,j8]), ([N I L Q,N F I L,N B D G,N D M O,P I L O,N B D M,P D J M,P E F I,P L Q R],[a1,a0,b9,d G J,a I J,o R D,b8,t0,h J S,o M G,o R E,e G J])
]
private def rsT42 : List (List Lit × List Cid) := [
  ([P L Q R,P E F I,P D F G,P I L O],[a2,a4,a5,b9,c7,o L D,o Q R,o R B,o R F,b4,e5,q2,o R G,a R T,o R K,o R J,j D F,o J R,f M R]), ([P B E G,P Q R S,P E F L,P F L Q,P A B E,P E G M,N D M O,N B D M],[a3,e T A,h O B,a6,j F O,l L D]),
  ([N G M S,P A B F,P E F J,N E M O,P E J K,N D M O,P D E G,N A M O,P E F L,P F L Q,P Q R S],[a1,a2,a4,a3,l K I,a6,l L D,m A G,j F O,c3,h I L,m F K]), ([P E F I,P D F G,P I L O],[a1,a0,a2,a4,a3,a5,b9,c7,o L D,o Q R,o R B,o R L,n5,f5,b7,b8,a7,b4,a6,a I L,d D S,d D T,h M E,h O I,q2,m4,h O F,b B A,c0,c1,a I K,o7,h K A,d I T,f I S,g L T,o M G,f9,d A A,j E E,a R J,j3,d B I,t0,e3,g A M,d B D,j E K,g T L,a J S,x5,e0,g R Q,d0,d I A,d I D,a B M,j D B,j G F,o R M,h I J,i9,o R O,o M K,c3,h A D,m A G,d F A,f S G]),
  ([P F I L,P I L Q,P D E F,P Q R S,N F G O,P I L O],[a3,a5,j O I,o J J,a6,h1,l L D,f Q Q]), ([N F I L,P Q R S,N B D G,N D M O,N B M O,P F L O,N B D F,N E F I],[a1,a0,a4,a3,o M G,d6,d E D,d O I,a6,l0,n G I,a Q K,e6,c3,g D M,m A G]),
  ([P Q R S,N B I L,P I L O,N B D G,N D M O,N B M O,N B D F,N E F I],[a1,a0,a2,a4,a3,a5,o J J,o M G,d O I,b5,g7,a6,t0,i F F,h A I,a J S,d I A,o R S,h1,o R R,f Q Q,d I T,l K I,o2]), ([P F I L,P I Q R,N D M O,P I L O,P D E F,N B D M,P L Q R],[a1,a0,a2,a4,a5,b9,c7,i6,o J I,f R G,b5,b4,h1,e5,c0,b A S,f Q O,f Q Q,h L I,f Q L,f R T,l G Q,d E E,j L S,j T T,v7,d E K,l L A,i F I,j S L]),
  ([N D G J,P D F G,P I L O],[a1,a0,a3,b9,c7,o L D,o Q R,o R B,o R Q,f5,b7,b8,a7,a6,a I L,h O I,q2,g7,a R J,c1,a I K,m1,z5,t0,d B B,o R T,a J S,l6,m4,d I A,o S A,i F J,d G J,b B D,l G R,j8,o K E]), ([P D F G,P I L O],[a1,a0,a2,a4,a3,b9,c7,o J J,o L D,o Q R,o R Q,o S B,b7,b4,e5,g7,f D E,o M G,g F S,l6,m4,o S A,b B F,d E D,d O M,b B D,h B G,w3,j8,h L M]),
  ([P I L O],[a8,a3,o J J,o S D,a K L,g4,h J D,a F E]), ([P Q R S,P L Q R,P D F G,P B D F],[a1,a0,a2,a4,a3,f7,m1,a7,b5,b4,a6,g T S,o2,c0,h A O,f G S,f K B,n7,x2,e9,e O T,h E D,l B E,z4]),
  ([P A B D,P B D J,N J M R,P K Q R,P I Q R,P B D F,P D F J],[a1,a0,a2,a4,a3,c7,f7,e Q D,h E D,a7,e R T,a F G,a6,j S E,f I B,c1,i J I,n7,b B G,h T A,c T I]), ([N F J K,N J M R,P I Q R,P B D G,N B E I,P L Q R,P B D F],[a0,a2,a4,a3,a5,b9,f7,b J S,d G R,z4,e E M,e E O,d9,a F K,x0,d F F,a G F,c E Q,a G E,o S G,y3,e9,c M J,c M K,h S K,h T A,i D K,i G O,f K I,j R T,o0,f L G,e F D,v6]),
  ([N A B D,N D F I,P L Q R,P I Q R,N F G K,P B D G,N B E I],[a1,a0,a2,a4,a3,a5,b9,c7,f7,b1,b5,d9,y3,e9,e5,d F F,c M J,c M K,h S K,i D K,i G O,f K I,j Q O,o0,i7,e J K,x2,v6,f K E]), ([N B E I,P L Q R,P D F G,P B D F,N F G K],[a1,a0,a2,a4,a3,a5,b9,c7,f7,m1,o S F,b1,a7,b4,a F G,a F K,a6,d F F,e G J,l6,a G E,c1,o S J,f0,e L I,t1,e O S,e O T,t2,j M G,e D G,g T E,z3,o Q T,i O I,o S I,e Q B,j M F,h S E,h S F,c3,b B K,c T I,m B T,c T K,b B G,l B F,j R E,j J M,a S S,i A G])
]
private def rsT43 : List (List Lit × List Cid) := [
  ([P A B D,P K Q R,P I Q R,P B D F,P D F G,P B E I],[a1,a0,a2,a4,a3,a5,c7,f7,a A T,t1,b1,a7,b4,a6,t2,c1,g T E,n7,f0,o Q T,j M G,h K J,a G F,e T L,o S G,z4]), ([P D G M,P B D J,P D E Q,P E Q R,N E F I,P I Q R,N F J K,P B D G,P D E I,P L Q R],[a0,a2,a4,a3,a5,b9,c7,f7,q2,b J S,e6,e E L,e E M,e E O,b G E,d9,a F M,a6,d8,e5,c E Q,e B K,c1,h5,f K I,c F I,n7,e E T,i7,o L A,h S K,h T A,x2,i F S,l I D,o0,f L B,c B A,m8,d T S,v9,m B D,v6,f K K,f K E,l K O,j Q O,i M G,c R B,h Q K,h D K,f A D,h F J]),
  ([P D F J,N J M R,P I Q R,P L Q R,P D E I,P E Q R,P D E Q,N E F I,P B D G,P B D F],[a1,a0,a4,a3,b9,c7,f7,a K S,a G I,a7,b5,c B G,f J L,a6,x0,i M I,f J M,e6,o S M,c1,b J R,a S E,h T T,i L I,m Q L,n7,j S E,h S G,x2,h T A,c O T,f Q A,h M J,h E M,f A A]), ([N D F J,P L Q R,P E F G,P B D F],[a1,a0,a2,a4,a3,a5,b9,c7,f7,b1,a7,b5,m5,b4,g J I,a F E,a F G,a6,d8,b S R,c E Q,c0,a O L,a I O,h J D,c1,h5,c F I,f M D,a I M,a K L,n7,f0,a F S,o S F,c5,e A S,l6,o S L,e9,c L F,h S F,h S K,i K Q,j L T,j M G,f J F,f J G,h L G,i7,l K M,o Q O,o L A,x2,e L L,b T L,i F F,a S I,e K I,f K M,l A E]),
  ([P L Q R,P E F G,P B D F],[a1,a0,a2,a4,a3,b9,c7,f7,o S Q,a7,m5,g J I,a6,e5,a G I,f J L,c E Q,a O M,c1,b G D,m1,o Q D,o S F,n7,c5,e A S,l6,o S L,e9,c L F,h T A,o S O,a T L,f L I]), ([P D E I,P B D G,N L Q R],[a1,a0,a2,a4,a3,a5,b9,c7,f7,b1,a7,m5,d9,a6,m4,e J I,c G Q,c1,c B A,d L S,e7,j0,v9,a M L,h S K,h T A,e L O,q3,f Q F,m E G,o L R,c3,l F D,i E B,h Q I,f K K,x2,l K T]),
  ([P E F G,P B D F],[a1,a0,a2,a4,a3,a5,b9,c7,f7,o S R,a7,a F E,a6,m4,a I O,h J D,c1,a I M,a K L,j0,a F S,e L O,o S S,e9,t1,t2,f I S,m E G,g S F,m A G,c3,h I T,j M F,h E D,z4]), ([P D G M,P B D G,P J L Q,P A B D,P Q R S,P L R S,N E F G,N D F G],[a1,a0,a2,a4,a3,a5,f7,w9,h G L,a G D,a7,m5,b4,a6,d8,l K I,a A T,b T O,l K T,c0,l L D,l T O,m A G,d J M,n3,c3,e T J,d K S,l K J,e K T,f G O,u7,d G B,q3,l K O,f I S,u8,h I R,i J G,h D R,d D M]),
  ([P B D G,P L R S,N E F G,P A B D,P Q R S,P Q R T,P J L Q,N D F G],[a1,a0,a2,a4,a3,a5,o T A,m5,b4,a6,d J O,a O T,d L D,c0,f I S,g Q T,m E G,a S F,g S F,m A G,d K S,c3,i B J,u7,d D J,h D R,f G I,h I R,l K T,d J M]), ([N D G K,N B D G,P B D F,N L Q R],[a1,a0,a3,a5,b9,u5,d B O,h6,o S T,b5,a6,m4,l F K,h A D,g Q T,c3,o I R,i B J]),
  ([P M O Q,N B D G,P B D F,N L Q R],[a1,a0,a2,a4,a3,b9,c7,f7,o S T,o T D,b1,a7,b4,a6,m4,e J I,c0,c1,g J D,g Q T,j0,o M G,o I R,e L O,j3,i B G,m E G,l F D,g G G,m A G]), ([N L Q R,P A B D,P B D F],[a1,a0,a2,a4,a3,a5,b9,c7,f7,o S T,b1,a7,m5,b4,a6,d8,m4,o9,e J I,c G Q,c1,c J S,b G L,t1,c B A,j0,e Q D,v9,e L O,z4,l T O,o T B,c I Q,a F S,o T E,g Q F,q3,c F A,j3,d G B,c3,h T R,u7,e Q G]),
  ([P Q R S,N B D G,P A B D,P B D F],[a1,a0,a2,a4,a3,a5,f7,h6,a F S,o T F,b1,a7,b5,b4,a6,d8,g T S,o2,c0,c J S,h A O,h5,d G E,f E A,g F D,i S S,c J R,f0,l B K,j3,e Q Q,e Q J,g S T,g T B,e L K,j4,l E S,i B K]), ([N M O Q,P F M O,P A B D,P B D F,P G K R,N B D G],[a1,a0,a8,a2,a4,a3,a5,b9,c7,f7,e Q G,o S T,o T F,b1,a7,b5,b Q S,d R T,d8,e5,h T R,b A J,b T O,l F K,l F L,h5,j3,b A I,u5,c F A,q3,z8,c3,e J K,f S M,v6,l1,i S O,e K S,e Q Q,l E S]),
  ([P F M O,N B D G,P B D F,P A B D,P E I Q],[a1,a0,a8,a2,a4,a3,a5,b9,c7,f7,o S T,e Q G,o T F,o T G,b1,a7,b5,b4,a6,j1,e5,b A J,h T R,l6,c0,c1,b A I,j3,e L I,z8,h T L,j I Q,o T I,l E R,e Q Q,i S Q,o0,i7,e J K,u5,v6,i S O]), ([N J L Q,P I Q R,P E I Q,P A B D,P B D F,N F M O,N B D J],[a1,a0,a8,a2,a4,a3,a5,b9,c7,o S T,o T F,a G I,d D L,b1,d D J,a7,b5,a6,d8,b A J,j I F,o I I,e J K,h T D,c1,h5,b A I,v6,b J T,c D M,f0,z8,e Q E,i B K,f S E,i B B,a G K,c8,e Q J,d R L,q4,b I F,l A A,i7,c3,d J M,b M M,l B L,i F K,j I Q])
]
private def rsT44 : List (List Lit × List Cid) := [
  ([P D F M,P G J R,P J L Q,P F G R,P B D F,P A B D],[a1,a2,b9,e O S,c8,e Q J,o T F,b I F,o0,d J K,j T G,l B J,b S O,e K I]), ([N B D G,P A B D,P B D F,P E I Q],[a1,a0,a8,a2,a4,a3,a5,b9,c7,f7,h6,a F S,o S T,o T F,o T G,o T J,a7,a6,j1,e5,e R T,d G F,b A J,l6,c1,b A I,j I F,o T K,e L I,z8,f S E,j I M,o T L,h T R,i B J,j3,c3,o0,m A T,i S Q,l E Q,e Q Q]),
  ([P G J L,N E K O,P A B D,P E I Q,P B D F,N E J K,P J L Q,N F M O],[a0,a3,a5,b9,c7,f7,o S T,o T F,d T J,a6,e5,o9,g M S,g T B,l G I,o0,c1,l6,b I I,f G F,e L I,j J M,o T L,h D R,d D J,i B J,d T K,m A T,m B T,l E Q,i S T,e Q Q]), ([N F M O,N D F M,P A B D,P B D F,P J L Q,P E I Q],[a1,a0,a2,a4,a3,b9,c7,f7,o S T,o T F,a7,b5,a F G,a6,o I I,i B D,c1,b B R,b3,e L I,d A A,a L I,j B F,j B G,c T K,c T Q,h T Q,i B E,o T O,d J K,g M I,u7,o2,d T K,l6,m B T,j J M,g M Q]),
  ([N G J L,N D F M,P E I Q,P L Q R,N E F G],[a1,a0,a8,a2,a4,a3,b9,c7,f7,x8,a7,b5,b A J,h T R,a6,g M I,b T O,b A I,c1,o2,z8,e L I,l6,h S J,b D I,c T K,h T Q,j J M,g M Q,e L E,m B T,c A G,d T K,g5]), ([N D F M,P J L Q,P B D F,P A B D,P E I Q],[a1,a0,a4,a3,a5,b9,c7,f7,o S T,o T F,o T M,o T Q,a7,a6,e5,o9,o T R,x3,c1,g M S,g T B,q3,o0,b3,e L I,l6,w5,f G F,f M R,l E R,h D R,j D I,e Q Q,d D J,c T K,i E B,h T Q,c3,j J M,m B T,i S T]),
  ([P J L Q,P A B D,P B D F,P E I Q],[a1,a0,a2,a4,a3,a5,b9,c7,o S T,o T F,o T M,o T S,b5,b4,a F G,e5,o9,o I I,e Q R,c8,e Q J,c0,a Q A,a O K,j T S,j T T,l B M,n3,w9,h S E,o0,i7,l K I,b B M,d J K,d J M,o2,c T Q,j T G,l6,a M A,e J A,j I Q,l B L]), ([P D F M,P E I Q,P A B D,P B D F],[a1,a0,a2,a4,a3,a5,b9,c7,c8,e Q J,o S T,o T F,o T M,o T T,b1,b5,b4,a F G,e5,o9,o I I,e J K,j T T,c0,a Q A,l B M,v6,n3,w9,i7,l K I,d J M,h S M,o2,l B L,b B M,l6,c T Q,j I Q,a M A]),
  ([N B D J,P I Q R,P E I Q,P B D F,P A B D],[a1,a0,a2,a4,a3,a5,b9,c7,f7,o T F,o T M,o T T,b1,a7,b5,a6,d8,d D L,o T K,e J K,c1,h5,m A K,f0,l D K,i E D,e Q M,h G L,i O D,f G L,m8]), ([N Q R S,P E I Q,P A B D,P B D F],[a1,a0,a2,a4,a3,a5,b9,c7,o S T,o T F,o T M,o T T,q A A,b1,b5,c B G,l6,e5,o9,c B K,o T R,e J K,c D K,q A B,v6,a F M,e R T,h T Q,i J J,j J M,b F B,g M Q,o I B,d A B,h D R,y4,f G F,j J A]),
  ([N D E I,P B D F],[a1,a0,a2,a4,a3,a5,c7,o S T,b1,a7,b5,b4,e9,c T I,a6,o9,c0,o T F,o T M,o T T,q A D,c1,t1,g T S,o2,f0,d J M,g M I,l K I,f G B,w9,h D R,i E D,d D L]), ([P A B D,P B D F],[a1,a0,a2,a4,a3,a5,c7,f7,o S T,o T F,q A E,b1,f5,b7,a7,b5,b4,a6,d8,o9,o I I,a M K,c0,c1,h5,f3,b G S,n7,f0,b G F,g M I,g O A,e Q E,g O G,o2,h S G,x2,q A D,j T T,n3,c8,h T M,h T Q,h T R,e J O,i9,j3,z5,j M M,c M K,f G K,j7,h G O]),
  ([P B D F],[a1,a0,a8,a2,a4,a3,a5,c7,f7,o S T,q A E,q A F,b1,f5,b7,a7,b5,b4,a6,d8,c K S,c6,c0,c1,f S E,n7,f0,b A K,b E L,e6,f J L,a Q J,a O G,c L L,d9,o S S,h S K,h5,o I I,f3,h S B,f O F,j M M,g O G,c M O,x2,e T O,h M F]), ([P B D G,P L Q R,N A B D],[a1,a0,a2,a4,a3,a5,b9,c7,f7,q A G,b1,b8,a7,b5,m5,b4,d9,y3,x3,j5,e9,c L F,a6,d8,e5,c L I,c L J,c E Q,c0,f M M,e3,c1,h5,c F I,n8,g8,m Q L,n7,f0,h S L,q2,f K I,o L A,o0,i7,i G G,e J K,x2,d Q F,v6,f K B,b A K,f M K,f K E,o2,f M D,e A S,l6,j Q O,o S M,c R B,h B K]),
  ([P G J L,P I Q R,N A B D,N B D G,N G K L,P M O R,N K M Q],[a1,a0,a8,a2,a4,a3,a5,b9,c7,f7,q A G,c L M,b1,a7,b4,y3,c K S,a6,a B A,c0,f S E,c1,c M O,c M F,e D R,f0,g F K,i G L,c B A,o L A,v9,h L L,h L T,g F O,j A F,c R R,u0,h F B,h B D,j M G,c R B,j S B]), ([P L Q R,N A B D],[a1,a0,a2,a4,a3,a5,b9,c7,f7,q A G,q A I,a7,b5,y3,c K S,a6,d8,c L G,a B G,c L M,c L O,f S E,c1,h5,x7,g F A,g F D,g G D,e D R,e L I,o2,l6,q A J,b G J,c O A,x8,j A E,b G G,h M E,h B D,n8,o L A,c R B,c R D,u6,f M K,c3,j R T,m B T,f O S])
]
private def rsT45 : List (List Lit × List Cid) := [
  ([N A B D],[a1,a0,a2,a4,a3,a5,b9,f7,q A K,b1,a7,m5,e9,a6,d8,m4,c6,b T O,o S S,c G Q,c L M,c B A,c S G,g F D,o M G,v9,a F B,m A G,g J D,l T O,c3,e K J,g F G,h F E,e K T,f L R]), ([N L Q R,N G J L,P D G J],[a1,a0,a8,a2,a4,a3,a5,b9,f7,q A G,q A L,a7,m5,g E T,g F D,h T J,a6,m4,g4,b T O,c G Q,m A G,o M G,x7,c B A,e D S,c3,g J D,x8,v9,g F G,d R T,t2,l T O,e K T,m6,f E J,g A L,h L I,j E J,d E R,j A E,h F Q,n8]),
  ([P F J K,P J K O,P E F G,N F J L,N B D M,P D E F],[a5,f R J,j M F,d E G,h L I]), ([N F I Q,N E F I,P E F G,N A D G,N B E I],[b B I,d E E,b B G,h B G,c M K]),
  ([P B E F,N E J L,P I Q R,N B D M,P D G J,N B E I,P F J M,P E F G],[a1,a0,a2,a4,a3,a5,b9,c7,f7,h L J,h L I,a7,f M B,f D E,a6,e6,a O L,h B G,c1,j M F,c M K,c M L,e L I,c3,h L R,m B T,j J M,g D T]), ([N K R S,P D G J],[a1,a0,a2,a3,b9,c7,f7,a7,a6,e L E,b T O,c1,c A G,e L I,g F F,m B T,c3]),
  ([P J K O,N G J L,P D G J],[a1,a0,a8,a2,a4,b9,f7,q A G,q A L,q A M,q A S,c B I,b5,f D F,f J T,g F F,g F G,u6,g E T,h T J,g4,g F J,n F O,e O B,m A I,h5,x7,n7,e D R,l6,q4,f E G,g A J,b G J,x8,h M E,a D M,j E J,b G G,h K L,j A E,c O E,q A Q,q A O,j R T]), ([N F I Q,N A D E,N G J L,N A D G,N B E I,N B F I],[a8,a2,a4,f7,q A G,c M R,f1,g4,x7,d G B,x8,h B E,q A Q,f S E,j A E]),
  ([P D E F,P F J M,P D G J,N B E I,N B D M,P E F G,N F J L,P L Q R,P J L Q,P F J K],[a1,a0,a2,a4,b9,a K O,b5,f R I,g F D,a L L,d E G,o2,g A A,l6,q A R]), ([P F I Q,N B D M,P D G J,N G J L],[a1,a0,a8,a2,a4,a3,b9,c7,f7,q A G,q A S,q A M,a7,b5,b4,g F D,h M E,h T J,a6,e5,g4,g F J,o2,d I I,c1,g F S,a O J,x7,l6,n7,e D R,g E B,d G B,x8,j R T,j S E,h K L,h M D,q B B,c M S,g7,j A E,j K G,f S E,f B B,h B E]),
  ([N B D M,N G J L,P D G J],[a1,a0,a8,a2,a4,a3,b9,c7,f7,q A G,q A M,q B D,a7,f D E,h M E,h T J,a6,e5,g4,d I I,c1,x7,n7,e D R,x8,h K L,h K M,q A Q,q B A,j A G,f B B,f A Q,j L B,c T K]), ([N G J L,N B D G],[a1,a0,a8,a2,a4,a3,b9,c7,f7,q A G,q A L,j3,h6,a7,b5,a6,e5,g4,f D E,g F D,h T J,q A M,q A S,q A T,q B E,e R T,c1,x7,o2,g F J,c3,e S G,n7,e D R,e L I,x8,e B E,l6,b S O,m B E,i S K,e K I,e S J,h K G,h K I,i T F,i T L,j L B,j Q J,c T K,q A Q,q B A,j A G,f A Q]),
  ([N F I Q,N D M O,N B D G,N D M R,P D E M],[a1,a0,a2,a4,a3,a5,c7,f7,q A G,q B F,b1,f5,b8,a7,b5,b4,a6,j1,d A J,c0,c1,o Q G,a Q J,e D R,f0,n M E,i R K,i G G,i G L,m8,a R J,t0,d B E,c M R,d G Q,c B D,l G A,o0,i7,g A J,d G S,d Q F,j E K,l0,d0,a B M,d E E,j A F,j A G,f A I,e T E,h D A,d F O,i F S]), ([N J L Q,P E F I,P F I Q,P B D M,P G J L,N G M R],[a1,a0,a2,a4,a3,a5,b9,f7,q A L,j G D,n M E,b1,b5,b4,a F O,d8,e I D,a B I,c B A,e D S,m8,e J E,e J I,e J K,c0,e S G,a B T,b T D,i7,h5,e K I,j A F,t6,f F O,i F S,j E K,c T O,d0,j L G,f S G,b Q A,o2,m B D,l6,e S J,j J S,i T E]),
  ([P E F I,N G M R,P G J L,P F I Q,P B D M,P F I O],[a1,a0,a4,a3,a5,b9,f7,q A L,n M E,q B I,b1,m5,a F O,a6,j B T,b J K,c B A,q3,o0,e J E,c G R,j A G,v9,m3,f O E,m4,j0,j E K,e L O,d0,m E G,f S Q,g L M,l K T,m A G,j A F,l F D,i F K]), ([P D G K,P J L Q,N B D G,N D M O,N F G O,N E F I,N D M R],[a1,a0,a8,a2,a4,a3,a5,c7,f7,q A G,q B F,a7,b4,g7,a6,j1,g4,q3,c0,c1,o Q G,j0,b3,o0,i G L,o6,e L O,f I S,m E G,g G G,m A G,c3,l F D,a S I,h I O,g G S,a D Q,j O K,c Q A,a K T,i G F,i F R,e6,i9,l0,j7,n8])
]
private def rsT46 : List (List Lit × List Cid) := [
  ([P J L Q,N F G O,N B D G,P B D M],[a1,a0,a3,a5,b9,c7,f7,q A L,q B F,a I E,a7,m5,a F R,a6,e5,q3,c1,e S G,m3,j0,b3,o Q G,q B G,c A R,l I D,o0,b J Q,c B A,e L O,q B J,v9,m E G,q B K,e S J,u5,l K T,a T A,a T B]), ([P M S T,P F I Q,N F G K,P D G K,P K R S,P L Q R,P B D M],[a1,a0,a2,a4,b9,q A L,b5,g S F,e S J,o2,i T M,l6,j Q O]),
  ([P B D M,P E F G,N B D G],[a1,a0,a2,a4,a3,a5,b9,c7,f7,q A L,a I E,q B F,b1,a7,b5,m5,b4,a F R,a6,d8,e5,c6,c0,c1,e S G,j0,f0,o Q G,c A R,l I D,c B A,b T R,v9,e L E,l T O,m6,i G L,q B G,b J Q,q B J,g7,f Q L,i F F,q B L,e J I,e J K,i7,c R R,u5,q B M,m B D,f D J,l K I,a D O,f Q Q,j M G,c Q A,d Q F,a K T,l0,f T L,n8,i9,j7]), ([N J L Q,N E F I,P L Q R,N B D G,P E F G,N M S T],[a1,a0,a2,a4,a3,a5,b9,c7,q A G,b1,a7,b5,b4,g7,a6,j1,e5,e J K,c0,c1,m B D,f0,g F D,l K I,f Q Q,j M G,o4,d Q F,a K T,l0,f T L,n8,i9,j7,f D J,v8,u5,i7]),
  ([P K M S,N D G J,N B D G,N F K L,P D F J,P D E F,P F K M],[a0,a4,f R R,g D M,d E K,e6,l0]), ([N E F I,P L Q R,N M S T,P E F G,N B D G],[a1,a0,a8,a3,a5,b9,c7,f7,q A G,b A G,q B F,q B Q,b7,a7,g7,a6,j1,e5,g4,z8,g F M,g T B,o0,b T O,c1,z5,l6,v8,f Q O,f S M,b3,e L I,a D K,a D Q,q A Q,e D D,j M I,j D I,j M G,j S J,c J E,c O L,c Q A,e K T,q B R,m B E,c3,f T Q,g D R,i9,e6,j7,l0,n8]),
  ([N K M S,P L Q R,P G J L,P E F I,N M S T],[a1,a0,a3,b9,c7,f7,e K M,b1,e I F,a7,b5,e5,b T M,m B B,m B D,e E A,e J K,j A L,g L E,o0,d0,f S M]), ([P L Q R,N M S T,P E F G,N B D G],[a1,a0,a2,a4,a3,a5,b9,c7,f7,q B F,q B S,b8,a7,b5,b4,a6,e5,q B T,c0,c1,g F D,g K R,j0,e D R,t0,d0,c A R,f S G,d G O,j A F,j B T,i7,f S M]),
  ([N M S T,P E F G,N B D G],[a1,a0,a3,a5,c7,f7,q B F,q D A,b1,a7,a6,e J I,c1,q3,j0,m E G,e L O]), ([P E F I,P L R S,P M S T,P D E G,N E G K,P F I O],[a1,a0,a5,f7,m5,j B T,b J K,f S Q,j A F,l K T]),
  ([N G M S,N E F I,N B D G,P J L Q,N B D M,N D M O,N A M O,P G K O,N F G O,N E G K,P Q R S,P L R S],[a1,a0,a3,q B F,o M G,m5,a6,l K O,l K T,l L D,u5,d E T,j O K,h I O,h O B,d Q G,j F R,l0,d F Q,n8,j7]), ([N L Q R,P E F G,N B D G],[a1,a0,a2,a4,a3,a5,b9,f7,h6,q B F,q B O,q D B,b1,a6,j1,m4,g I K,e J I,c G Q,m A G,q3,c B A,e D S,l Q Q,c3,l F D,f I S,g J D,g L T,v9,h O J,u6,j E J,h K Q,d0,d G O,i F K,q D D,g7,i F F,q D E,f D Q,f Q Q,f S Q,j M F,j D G,e6,i9,l0,j7,n8]),
  ([N B E F,P K R S,P I Q R,P F I Q,P B E G,P G S T,N D G J,N A D G,N E F I,N F J L],[a0,a4,a3,n8,d E G,g7,j7,a L A,f R I,i9,j R T,f T S]), ([P K R S,N E J L,N B D G,N D G J,P E F G,N A D G,P B E G,P G S T,N E F I,N F J L],[a1,a0,a4,b9,q A G,h6,q B O,q D B,q D F,b7,b5,o4,g I K,z5,o2,q A Q,l6,q D G,h B G,l0,c M K,c M L,e6,h L R,g D T,j J M]),
  ([P J L Q,N E F I,N B D G,P E F G],[a1,a0,a8,a3,a5,b9,c7,f7,q A G,q B F,b A G,q D B,q D F,a7,g7,a6,j1,e5,g4,z8,c J L,g F M,o0,b T O,c1,b R K,v8,f Q O,f S M,b3,e L I,b R L,a D K,a D Q,d F B,j D I,j M G,c O L,c Q A,q D I,e L E,m B T,c A G,c3,f T O,g D Q,i9,e6,j7,l0,n8]), ([P E F J,P F I Q,P E F G,N D G J,N E F I,N B D G],[a1,a0,a2,a4,a3,a5,b9,l0,h6,q D B,q D F,q D J,b1,b5,g7,j1,n8,g I K,e J K,a L A,f R I,o2,v6,l6,j R T,f T S,l K L,i9,f D Q,j7])
]
private def rsT47 : List (List Lit × List Cid) := [
  ([N B E F,N D G J,P E F G,N E F I,N B D G],[a1,a0,a2,a4,a3,a5,b9,c7,f7,b A G,n8,d E E,j3,d B G,h6,q D B,q D F,q D J,b1,a7,b5,g7,a6,d8,e5,z8,q D K,c0,g I K,b T B,e J K,c1,h5,a J D,d E G,x1,d E J,f Q L,o2,v6,f0,d F O,e K E,j L T,j M G,j D I,j Q Q,b A S,f Q O,f S K,f R T,l I D,i7,y8,j T T,m8,d E T,c3,d E K,h F Q,b K B,f E G,i F I]), ([N D G J,N E F I,P E F G,N B D G],[a1,a0,a3,a5,c7,q B O,q D J,q D L,b1,a7,a6,l0,h L I,c1,d Q F,f0,j M G]),
  ([P F G M,P K R S,N G K L,P I Q R,N A D M,N E F I,N B D M,P E F G],[a2,a4,a3,b A G,b A S,h F T,h L I,b4,g7,z8,b A R,c R B,n8,c0,h F Q,f Q L,d E T,j Q O,f S K]), ([N E F I,P E F G,N B D G],[a1,a0,a2,a4,a3,a5,b9,c7,f7,h6,q B F,q B O,q D B,q D F,q D J,q D M,b1,a7,b5,b4,a6,d8,h M E,g I K,a R L,f D E,q A S,c0,c1,h5,o2,g G D,n7,f0,l6,g F K,i G L,c B A,m8,v9,f E G,g F O,q D O,j M G,d Q F,j S B,c R B,q A Q,h B R,h K O,h F S]),
  ([P D G J,P I Q R,P G J L,N B D M,P E F I,P L Q R],[a1,a0,a2,a4,a3,b9,c7,f7,g F M,b1,b7,b8,a7,b5,a R O,b4,g E T,h T J,a6,b B A,g G D,c0,h5,c1,e D R,f0,j A F,g F K,i G L,h L L,c B A,m8,v9,f E G,g A J,g F O,h G B,j E G,j E K,d G S,j S B,h J O,h D O,c M R]), ([N J L Q,P E G K,P A B F,P G J L,P M O R,P D G K,P D G M,N D G J,N F J L,N B E J],[a1,a0,a4,a3,b9,c7,f7,a S A,d G S,d F O,a7,a6,e5,c0,h D I,c1,a E F,v8,h G I,e E T,n M E,m8,f E G,f F O,i F S,j E K,h D A,d0,f A I]),
  ([P J L Q,P E G M,P G J L,P L Q R],[a3,b9,c7,g L E,o0,e5,d0,f S M]), ([N D E G,N F J L,N D G J,N J L Q,N B E J,N B D G,P I Q R,N F J K,P L Q R],[a1,a0,a2,a4,a3,a5,b9,a L M,d K M,e F D,b8,e E M,d0,c T A,j1,d8,h J I,v6,g L J,h5,g L B,u5,j R T,q D S,c M R]),
  ([N F J L,P E F I,N B D G,P M S T,P L Q R,N B D M],[a1,a0,a2,a4,a3,a5,b9,c7,f7,q B F,b8,a7,b5,g S F,a6,j1,d8,e5,o2,c1,h5,l6,j0,e D R,q D R,c A R,j A G,t0,h L R,d G O,j B T,q D T,d G S,e F D,h M D,v6,q E A,f S M,f S Q,i7,l K L,u5,j A F,j R T,q D S,c M R]), ([P E F G,N B D G],[a1,a0,a8,a2,a4,a3,a5,b9,c7,f7,q A G,q B O,q D B,q D F,q D Q,b1,b7,a7,b5,b4,a6,d8,e5,g4,q E B,b B A,c0,c1,h5,f0,g K D,j E G,j M G,m8,g B M,g A J,i7,h K R,h T E,d G E]),
  ([P E G K,N E F K,P O S T,P M O S,P J Q R,P G J Q,P B E F,P D F K,P O R T,N F M O,P D E G,N J L Q,N E G I,N B D M],[a1,a0,a8,a2,a4,a3,a5,b9,c7,b A M,b1,a7,b5,b D E,a6,l G E,c K K,l F Q,d M K,e J I,h L R,c1,f S G,h L L,d F O,f0,o2,c M E,j A T,j B F,l6,g E G,h F O,l F R,f E G,i F K]), ([P E J L,P A B E,P O R S,P M O R,P B E G,P D E J],[a1,a0,a3,a5,c7,b1,a7,a6,c1,f0,i F S,j D I,f E G,h F Q]),
  ([N E G K,N D G J,P M O S,P F J L,P D G M,N A D F,P O S T,N J L Q,P O R S,P M O R,N B E I,N G K L,N G K R,P J Q R,P I Q R],[a1,a0,a3,c7,d E T,d R O,j I R,j I Q,b1,a6,c T M,c M K,c1,q E F,f0,d F O,i5,j7,i G G,a E F,f E G]), ([P B E G,N B E I,P G R S,N E F G,P M S T,P E G K],[a1,a0,a8,a2,a4,b9,q A G,q A L,b5,b4,g S F,g4,h9,c0,o2,e S S,h L L,l6,c M K,e S J,j I F,i T I]),
  ([N D G J,N B D G],[a1,a0,a8,a2,a4,a3,a5,b9,c7,f7,q A G,q A L,a G S,j3,d B G,d B J,d B L,q E D,b1,b7,a7,b5,m5,a6,j1,d8,e5,g4,a G R,c0,b A J,d E A,d M K,o9,c6,z5,c1,a K M,a O S,b A I,l0,b G S,g B M,j0,f0,n M E,b2,c B A,m8,e L K,b T D,b T R,v9,e K I,e L E,l T O,b Q A,h9,o0,i7,h5,d Q F,e J K,u5,u0,g E K,a O O,f B E,g B F,g B K,o2,m B D,e K E,l6,g B Q,l K M,e L L,q E G,q E I,a J G,c M E,d F O,e S Q,j A T,q E E,g E G,q4,l F R,i F K]), ([N B D G],[a1,a0,a8,a2,a4,a3,a5,b9,c7,f7,q A G,q A L,h6,q B F,q E D,q E J,b1,b7,a7,b5,m5,b4,a6,d8,e5,g4,b A J,d E A,o9,a R L,g F D,h T R,q A S,c0,c1,a K M,x7,b A I,g B M,a O O,g F J,b G S,j0,f0,a L L,h0,d M R,d M S,n M E,b S O,b2,g F L,i G L,c B A,m8,e L K,e K I,e L L,v9,b Q A,l I Q,g F O,g G E,h9,m6,f E J,g E M,u0,c D R,h5,o2,h L K,g B K,h G D,h L T,e K E,l6,h J Q,q E E,d E T,j I Q,c M K,h D S,q E F,d F O])
]
private def rsT48 : List (List Lit × List Cid) := [
  ([P D M O],[a1,a0,a8,a2,a4,a5,b9,f7,q A L,q E K,m5,a S M,d8,d4,a S O,q2,q4,m6,l F T,l T O,v9]), ([N M O R],[a1,a0,a8,b0,a2,a4,a3,a5,b9,c7,f7,q A G,q A L,q E K,q E L,b1,a7,b5,c G M,e G O,b4,a6,d L E,d8,l G B,c F F,d4,g4,x3,e Q R,b T O,c G L,e R D,c0,c I M,w9,i4,h5,c D G,y2,l F T,f M M,e D S,d L B,n3,l F G,e J I,d K Q,l K J,v9,i G A,e I S,q3,e K T,l G F,b G G,j A E,l M T,o4,g7,i G F,h S I,e6,d Q T,i F G,g3,l A I,d A T]),
  ([P Q R S,P D F J,P D E F,P D F K,P O S T,N G M T,N G M S,N E F L],[a1,a0,a2,a4,a3,b9,f7,q A G,q A L,q E K,q E L,a7,b5,l K I,i3,a6,c K I,o2,h A O,l L D,m A G,m D A,d Q T,j0,c3,c B A,e L O,l7,g S L,i G F,v9,l M T,e6,i F G,l A I,o O B,d A T,u8,i J S,f I S]), ([P D F J,P O S T,P E I Q,P F I Q,P D F K,P D E F,N G M T,N G M S,N E F L,N D M S],[a1,a0,a2,a4,b9,f7,q E O,b1,a7,i3,c K I,l6,b S R,b T O,m D B,c K K,l S B,b T K,c A F,e K I,e L E,i T J,l K L,j I G,j R T,f R I]),
  ([P F J L,N F G O,N G M S,P J L Q,N F M R],[a3,b9,j O K,j T S,a6,m4,l L D]), ([P O S T,P E I Q,P B D M,P F I Q,P D F K,P D E F,N G M T,N G M S,N E F L,P D F J],[b9,q A L,q E M,q E Q,c K I,e S J,c J D,c J E]),
  ([N G K L,P J L Q,N G M S,N G M T,P B D M,N G M R,N E G K],[a1,a8,a2,a4,a3,b9,c7,f7,q A G,q A L,q E K,q E L,d R O,b L K,l K I,a6,e I D,d R Q,g4,b T O,c1,e S G,n3,n7,e D R,e L I,h S R,x2,h S S,j A F,b G R,c T I,d A J,g7,d A Q,h S M,a O Q,u0,i F F,i Q K,b I G,q E R,o4,q E S,e K T,l K J,c3,m A G,m B E,m B T,l6,e S J,l K E,l K L,b S M,j R T,e K I,f R I,i T J,j I G]), ([P G K L,N G M R,N G M S],[a1,a0,b9,f7,b M I,m5,n M E,l K T,c B A,v9]),
  ([P D G M],[a1,a0,a8,a2,a4,a3,b9,c7,f7,q A G,q A L,q E K,q E L,b1,a7,b5,b4,a6,g4,a B F,g1,q2,w5,w9,i4,c0,c1,e T T,l K I,q F A,n3,n7,e D R,f0,h S O,h S R,x2,h S S,b D R,b G R,c T I,d A J,c T Q,d A Q,a M A,a O Q,j A F,q E T,u0,g7,c D L,d I I,e J I,h S M,d I K,l I D,l K M,o2,m8,e L L,l6,l K R,q E S,j R E,o4,o Q A,j L T,c3,y8]), ([N G M S],[a1,a0,a8,a2,a4,a3,a5,b9,c7,f7,q A G,q E K,q F B,a7,b4,a6,e5,g4,g1,c0,c1,b R I,o A G,a S F,i A B,d L R,e D R,q F A,j9,j A F,v9,g7,l A D,h S M,d A T,d Q Q,i D R]),
  ([P O S T],[a1,a0,a8,a2,a4,a3,a5,b9,c7,f7,q A G,q A L,q E K,q F B,q F D,b1,a7,a6,c K I,g4,a B F,x3,e2,b R B,c6,c1,c J T,c K K,o A G,a B Q,c J E,b S B,j0,n7,e D R,f0,j M I,f F J,g S F,b R R,b S A,c A R,i E D,d A Q,j D I,m A E,e R M,e R R,i D Q,c T K,c B A,i A G,b T R,v9,j A G,e L E,g7,i T B,i D I,n R I,d Q Q,i D R,d A T,h K D,l A M,d7,i A A,i D K,d Q L,c T I,m A G,j I I,l6]), ([P I Q R,P K R S],[a1,a0,a8,a2,a4,a3,a5,b9,c7,f7,q A G,q A L,q E K,q E M,q F B,q F D,b1,a7,b4,a6,e5,g4,g1,o7,c1,o A G,i D J,c J F,n7,e D R,f0,e L I,j M I,u3,b R E,i E D,j M G,d A Q,d A A,e R L,o4,i D Q,y4,i A L,j D I,e6,c T K,i A G,j A G,g7,m Q L,h T T,i D I,d A J,n R I,j R T,j S E,j S J,d Q Q,f I D,i A A,i D R,d E K,d Q L,h K D,h E G,m A T,c M K,l O R,j I I,e R R,i T B]),
  ([P K O Q,P Q R S],[a1,a0,a8,a2,a4,a3,a5,c7,f7,q A G,q E K,q F B,b1,a7,b4,a6,g4,g1,d L D,c0,h A D,h A O,m A G,o J B,a S F,i A B,i A I,b Q E,j0,e D R,f0,e L I,c B T,g S F,j A F,j L T,m A T,c B S,m E G,g7,o4,e L O,h S M,g D M,d Q Q,e6,i D E,f R M,g2,j S G,l B I,l O R,f R B]), ([N I Q R],[a1,a0,a8,a2,a4,a3,a5,b9,c7,f7,q A G,q F B,q F E,a7,a6,l6,g4,d L D,e L L,c1,q F G,o A G,g L T,j0,e D R,c3,j M I,d A A,i E B,d A Q,y4,i D Q,j D G,d Q L,j A G,g7,h S T,i A A,d Q Q,i D R,l A K,g2,g S F,j S K,m E G,e L O]),
  ([],[a1,a0,a8,a3,a5,b9,c7,f7,q A G,q E K,q F B,q F I,b1,a7,a6,g4,g1,q F F,c6,c1,o A G,i D J,e F Q,e L E,e D R,e L I,j M I,u3,b K K,c A A,b J E,m B T,d A Q,d A A,i D Q,y4,d Q L,j A K,i A A,g7])
]

private def rupStepsT : StepTree := .node (.node (.node (.node (.node (.leaf rsT0) (.node (.leaf rsT1) (.leaf rsT2))) (.node (.leaf rsT3) (.node (.leaf rsT4) (.leaf rsT5)))) (.node (.node (.leaf rsT6) (.node (.leaf rsT7) (.leaf rsT8))) (.node (.leaf rsT9) (.node (.leaf rsT10) (.leaf rsT11))))) (.node (.node (.node (.leaf rsT12) (.node (.leaf rsT13) (.leaf rsT14))) (.node (.leaf rsT15) (.node (.leaf rsT16) (.leaf rsT17)))) (.node (.node (.leaf rsT18) (.node (.leaf rsT19) (.leaf rsT20))) (.node (.leaf rsT21) (.node (.leaf rsT22) (.leaf rsT23)))))) (.node (.node (.node (.node (.leaf rsT24) (.node (.leaf rsT25) (.leaf rsT26))) (.node (.leaf rsT27) (.node (.leaf rsT28) (.leaf rsT29)))) (.node (.node (.leaf rsT30) (.node (.leaf rsT31) (.leaf rsT32))) (.node (.leaf rsT33) (.node (.leaf rsT34) (.leaf rsT35))))) (.node (.node (.node (.leaf rsT36) (.node (.leaf rsT37) (.leaf rsT38))) (.node (.leaf rsT39) (.node (.leaf rsT40) (.leaf rsT41)))) (.node (.node (.leaf rsT42) (.node (.leaf rsT43) (.leaf rsT44))) (.node (.node (.leaf rsT45) (.leaf rsT46)) (.node (.leaf rsT47) (.leaf rsT48))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok_T : checkProof initClausesT origSpecsT rupStepsT = true := rfl

private def spF0 : List (OrigSpec) := [
  .m1T A B D E, .m3T A B D E, .m1T A B D F, .m3F A B D F, .m3T A B D F, .m1F A B D G, .m1T A B D G, .m2F A B D G,
  .m2T A B D G, .m3F A B D G, .m3T A B D G, .m2F A B D J, .m3F A B D J, .m3T A B D J, .m1T A B E F, .m2F A B E F,
  .m3T A B E F, .m3T A B E I, .m3T A B E J, .m1F A B F G, .m2F A B F G, .m3T A B F I, .m1F A B F J, .m3F A B F J,
  .m3T A B F J, .m1F A B G O, .m3F A B G O, .m3F A D E F, .m1F A D E G, .m3F A D E G, .m3F A D E O, .m1F A D F G
]
private def spF1 : List (OrigSpec) := [
  .m3F A D F G, .m3F A D F J, .m3F A D F M, .m3F A D F O, .m1T A D G J, .m3T A D G J, .m2T A D G O, .m3F A D G O,
  .m3F A D J O, .m2F A D M O, .m3F A D M O, .m1T A E F I, .m3T A E F I, .m3T A E F J, .m1T A E G J, .m3T A E I L,
  .m3T A F G J, .m2F A F G O, .m3F A F G O, .m3T A F I L, .m1F A F M O, .m3F A G J M, .m3F A G J O, .m3F A G K M,
  .m3F A G M O, .m1T B D E F, .m2T B D E F, .m3T B D E F, .m1T B D E G, .m3T B D E G, .m1T B D E I, .m2T B D E I
]
private def spF2 : List (OrigSpec) := [
  .m3T B D E I, .m1T B D E J, .m2T B D E J, .m3T B D E J, .m1F B D F G, .m1T B D F G, .m2F B D F G, .m2T B D F G,
  .m3F B D F G, .m3T B D F G, .m2T B D F I, .m1F B D F J, .m1T B D F J, .m2T B D F J, .m3F B D F J, .m3T B D F J,
  .m3F B D F M, .m3F B D F O, .m3F B D F Q, .m3F B D F R, .m3T B D G I, .m1T B D G J, .m2F B D G J, .m2T B D G J,
  .m3T B D G J, .m3F B D G O, .m3F B D G R, .m1F B D I J, .m1F B D J M, .m2F B D J M, .m3F B D J M, .m3F B D J O
]
private def spF3 : List (OrigSpec) := [
  .m3F B D J R, .m3F B D M O, .m3F B D O Q, .m3F B D O R, .m3F B D Q R, .m2T B E F I, .m3F B E F I, .m3T B E F I,
  .m1T B E F J, .m3T B E F K, .m3F B E F R, .m1T B E G J, .m3T B E G J, .m1F B E I J, .m3T B E I K, .m3T B E I L,
  .m3T B F G I, .m1T B F G J, .m3T B F G J, .m1F B F I J, .m3T B F I L, .m3F B F J L, .m1T B F J Q, .m3F B G J M,
  .m3F B G J O, .m3F B G M O, .m3T B I K L, .m3T B J K Q, .m3F B O Q R, .m1F D E F G, .m2F D E F G, .m3F D E F G
]
private def spF4 : List (OrigSpec) := [
  .m3T D E F G, .m1F D E F I, .m1T D E F I, .m2F D E F I, .m2T D E F I, .m3F D E F I, .m3T D E F I, .m1F D E F J,
  .m1T D E F J, .m2F D E F J, .m3F D E F J, .m3T D E F J, .m1F D E F K, .m2F D E F K, .m3T D E F K, .m1F D E F L,
  .m1F D E F M, .m2F D E F M, .m3F D E F M, .m2F D E F O, .m3T D E G I, .m1T D E G J, .m3T D E G J, .m1F D E G M,
  .m2F D E G M, .m3F D E G M, .m1F D E G O, .m2F D E G O, .m3F D E G O, .m2F D E G Q, .m2F D E G R, .m1F D E I J
]
private def spF5 : List (OrigSpec) := [
  .m3T D E I K, .m1F D E I L, .m3T D E I L, .m2F D E I M, .m1F D E I O, .m1F D E J K, .m2F D E J K, .m1F D E J M,
  .m2F D E J M, .m3F D E J M, .m1F D E J O, .m2F D E J O, .m3F D E J O, .m1T D E K L, .m1F D E K M, .m2F D E K M,
  .m3F D E K M, .m1F D E K O, .m1F D E M O, .m2F D E M O, .m3F D E M O, .m2T D F G I, .m3T D F G I, .m1F D F G J,
  .m1T D F G J, .m3T D F G J, .m3F D F G L, .m3T D F G L, .m1F D F G M, .m1T D F G M, .m2F D F G M, .m2T D F G M
]
private def spF6 : List (OrigSpec) := [
  .m3F D F G M, .m1F D F G O, .m2F D F G O, .m3F D F G O, .m1T D F G Q, .m2F D F G R, .m3F D F G R, .m2F D F G S,
  .m1F D F I J, .m3F D F I J, .m2T D F I K, .m3T D F I K, .m2T D F I L, .m3T D F I L, .m2T D F I O, .m3T D F I O,
  .m2F D F J K, .m2T D F J L, .m3F D F J L, .m3T D F J L, .m1F D F J M, .m1T D F J M, .m2F D F J M, .m1F D F J O,
  .m2F D F J O, .m2T D F K L, .m1F D F K M, .m3F D F K M, .m1F D F L M, .m3F D F L M, .m1F D F M O, .m3F D F M O
]
private def spF7 : List (OrigSpec) := [
  .m1T D F M R, .m3F D F O R, .m2F D F O S, .m1F D G I J, .m2F D G I O, .m2F D G J K, .m3F D G J K, .m1F D G J M,
  .m1T D G J M, .m2F D G J M, .m3F D G J M, .m2F D G J O, .m3F D G J O, .m1T D G J Q, .m3F D G J Q, .m2F D G J R,
  .m3F D G J R, .m1F D G K M, .m3F D G K M, .m1F D G M O, .m1T D G M O, .m2F D G M O, .m3F D G M O, .m3F D G M Q,
  .m2F D G M R, .m3F D G M R, .m3T D G M R, .m3F D G O Q, .m1F D G O R, .m1T D G O R, .m2F D G O R, .m2T D G O R
]
private def spF8 : List (OrigSpec) := [
  .m3F D G O R, .m1T D G O S, .m2F D G O S, .m3F D G Q R, .m2F D G R S, .m3F D G R S, .m1F D I J K, .m3T D I J K,
  .m2T D I J L, .m1F D I J M, .m2F D I K M, .m3F D I K M, .m2F D I K O, .m2T D J K L, .m3T D J K L, .m1F D J K M,
  .m2F D J K M, .m3F D J K M, .m3F D J K O, .m3T D J K R, .m3F D J M O, .m2T D J M R, .m2T D J O R, .m3T D J O R,
  .m2F D J Q R, .m3T D K M Q, .m2T D M O R, .m3T D M O T, .m1F D O Q R, .m3F D O Q R, .m3F D O Q S, .m2F D O R S
]
private def spF9 : List (OrigSpec) := [
  .m3F D O R S, .m3T D Q R T, .m2T E F G I, .m3T E F G I, .m1T E F G J, .m3T E F G J, .m1T E F G M, .m2F E F G M,
  .m2F E F G O, .m3F E F G O, .m1T E F G R, .m2F E F G R, .m3F E F G R, .m1F E F I J, .m1F E F I L, .m1T E F I L,
  .m2F E F I L, .m2T E F I L, .m3T E F I L, .m2T E F I Q, .m3T E F I Q, .m3T E F J K, .m2T E F J L, .m1F E F J M,
  .m3F E F J M, .m3F E F J O, .m2T E F K L, .m1F E F K M, .m1F E F L M, .m2T E F M O, .m1F E G I J, .m2T E G I L
]
private def spF10 : List (OrigSpec) := [
  .m2F E G J K, .m2F E G J M, .m1T E G J Q, .m1F E G K M, .m3T E G K R, .m2F E G M O, .m3F E G M O, .m3F E G M Q,
  .m3T E G M R, .m2T E G O Q, .m3F E G O R, .m3F E G Q R, .m2T E G R S, .m2T E I J K, .m3T E I J K, .m1F E I J L,
  .m2T E I J L, .m1F E I J M, .m2T E I J M, .m1T E I K L, .m2T E I K L, .m3T E I K L, .m1F E I K M, .m3T E I K R,
  .m1F E I L M, .m3T E I L M, .m1T E I L O, .m3T E I L O, .m2T E J K L, .m3T E J K L, .m1F E J K M, .m1T E J K M
]
private def spF11 : List (OrigSpec) := [
  .m2F E J K M, .m3F E J K M, .m1F E J K Q, .m3F E J L M, .m1F E J L Q, .m2F E J M O, .m3T E J M Q, .m2T E J O Q,
  .m2F E K L Q, .m2T E K M Q, .m3T E K M Q, .m3T E K O Q, .m2T E K O R, .m3T E L M O, .m1T E L O Q, .m3T E L O Q,
  .m3T E L Q R, .m2T E M O Q, .m1F E O Q R, .m3F E O Q R, .m1T F G I L, .m2T F G I L, .m1T F G I M, .m3T F G I M,
  .m3T F G I O, .m1T F G I S, .m2F F G J K, .m3F F G J K, .m2T F G J L, .m3F F G J L, .m3T F G J L, .m1F F G J M
]
private def spF12 : List (OrigSpec) := [
  .m1T F G J M, .m3F F G J M, .m1T F G J O, .m2F F G J O, .m3F F G J O, .m1T F G J Q, .m3F F G J Q, .m2F F G J R,
  .m1T F G J S, .m2T F G K L, .m1F F G K M, .m3F F G K M, .m1T F G K R, .m1F F G L M, .m3F F G L O, .m1F F G M O,
  .m2F F G M O, .m3F F G M O, .m1F F G M Q, .m2T F G M Q, .m3F F G M Q, .m1T F G M R, .m2F F G M R, .m3F F G M S,
  .m3F F G O R, .m3T F G O R, .m1F F G O S, .m2T F G O S, .m3F F G O S, .m2F F G O T, .m1F F G Q R, .m3F F G Q R
]
private def spF13 : List (OrigSpec) := [
  .m2F F G R S, .m3F F G R S, .m1F F I J K, .m2T F I J K, .m3T F I J K, .m1F F I J L, .m2T F I J L, .m1F F I J M,
  .m2F F I J M, .m3F F I J M, .m1F F I J Q, .m2T F I K L, .m3T F I K L, .m1F F I K M, .m2F F I K M, .m3F F I K M,
  .m2F F I K Q, .m3F F I K Q, .m1F F I L M, .m2F F I L M, .m3F F I L M, .m3F F I L O, .m3T F I L O, .m2F F I L Q,
  .m3F F I L Q, .m1T F I L S, .m2T F J K L, .m3T F J K L, .m1F F J K M, .m2F F J K M, .m3F F J K M, .m1T F J K O
]
private def spF14 : List (OrigSpec) := [
  .m3F F J K O, .m1F F J L M, .m2F F J L R, .m2F F J M O, .m2F F J M R, .m3F F J M R, .m3T F J M S, .m2T F J O Q,
  .m2F F J O S, .m1F F K L O, .m1T F K L Q, .m3T F K M Q, .m3T F K M R, .m3T F L Q R, .m3T F L Q S, .m3T F M O Q,
  .m2F F M O R, .m3F F M O R, .m2F F M O T, .m3F F M O T, .m2F F M R S, .m1F F O Q R, .m3F F O Q R, .m2F F O S T,
  .m3F F O S T, .m2T G I J K, .m2T G I J L, .m1F G I J M, .m1F G I J O, .m3F G I K M, .m2F G I K Q, .m3F G I K Q
]
private def spF15 : List (OrigSpec) := [
  .m1F G I M O, .m1F G I M Q, .m2F G J K M, .m3F G J K M, .m3F G J K O, .m1F G J K Q, .m2F G J K Q, .m3F G J K Q,
  .m3F G J K R, .m2F G J L M, .m1F G J M O, .m2F G J M Q, .m2F G J O R, .m1F G J Q R, .m2F G J Q R, .m3F G J Q R,
  .m2F G J R S, .m2T G K M O, .m1F G K M Q, .m2T G K M Q, .m1F G K M R, .m1F G K Q R, .m2F G K Q R, .m2F G K R S,
  .m2T G L M O, .m1F G L M Q, .m1F G M O Q, .m2F G M O Q, .m3F G M O Q, .m1F G M O R, .m2F G M O R, .m3F G M O R
]
private def spF16 : List (OrigSpec) := [
  .m2F G M O S, .m3F G M O S, .m2F G M O T, .m3F G M O T, .m1F G M Q R, .m2F G M Q R, .m3F G M Q R, .m1F G M Q S,
  .m3F G M Q S, .m2F G M Q T, .m3F G M Q T, .m2F G M R S, .m3F G M R S, .m2F G M R T, .m2F G M S T, .m1F G O Q R,
  .m3F G O Q R, .m2F G O Q S, .m3F G O Q S, .m1F G O Q T, .m3F G O Q T, .m1F G O R S, .m2F G O R S, .m3F G O R S,
  .m3F G O R T, .m2F G O S T, .m3F G O S T, .m2F G Q R S, .m3T G Q R T, .m2F G R S T, .m3F G R S T, .m2T I J K L
]
private def spF17 : List (OrigSpec) := [
  .m3T I J K L, .m1T I J K M, .m1T I J K O, .m1T I J K Q, .m2F I J K Q, .m2T I J K Q, .m3T I J K Q, .m1T I J K R,
  .m3T I J K R, .m1T I J L Q, .m2T I J L Q, .m1T I J L R, .m1T I J M O, .m3T I J M O, .m1T I J M Q, .m2T I J M Q,
  .m3T I J M Q, .m1T I J M R, .m2T I J O Q, .m2T I J Q R, .m1T I K L M, .m2F I K L M, .m1T I K L O, .m2F I K L O,
  .m1T I K L Q, .m2F I K L Q, .m1T I K L R, .m1T I K M O, .m2T I K M O, .m3T I K M O, .m1T I K M Q, .m2T I K M Q
]
private def spF18 : List (OrigSpec) := [
  .m3F I K M Q, .m3T I K M Q, .m1T I K M R, .m2T I K M R, .m3T I K M R, .m3T I K M S, .m1T I K O Q, .m1T I K Q R,
  .m3T I K Q R, .m2T I K Q S, .m2T I K R S, .m3T I K R S, .m1T I L M O, .m3T I L M O, .m1T I L M Q, .m1T I L M R,
  .m1T I L O Q, .m2T I L O Q, .m3T I L O Q, .m1T I L Q R, .m3T I L Q R, .m2T I M O Q, .m3F I M O Q, .m3F I O Q R,
  .m1T J K L M, .m1T J K L Q, .m3T J K L Q, .m1F J K M O, .m2F J K M O, .m2T J K M O, .m3F J K M O, .m1F J K M Q
]
private def spF19 : List (OrigSpec) := [
  .m3F J K M Q, .m1F J K M R, .m2F J K M R, .m2T J K M R, .m3F J K M R, .m2F J K M S, .m3F J K M S, .m1F J K O Q,
  .m1T J K O Q, .m3F J K O Q, .m3T J K O Q, .m1T J K O R, .m1F J K Q R, .m1T J K Q R, .m2T J K Q R, .m3F J K Q R,
  .m1F J L M T, .m1F J L Q R, .m3T J L Q R, .m3T J L S T, .m3F J M O Q, .m3T J M O Q, .m1F J M O R, .m1T J M O R,
  .m2F J M O R, .m3F J M O R, .m2F J M O S, .m3F J M O S, .m2F J M O T, .m3F J M O T, .m1F J M Q R, .m2T J M Q R
]
private def spF20 : List (OrigSpec) := [
  .m1F J O Q R, .m2F J O Q R, .m3F J O Q R, .m2F K L M Q, .m2F K L O Q, .m2F K L O R, .m2F K L Q R, .m2F K L Q S,
  .m2T K L Q S, .m2F K L R S, .m2T K M O Q, .m3F K M O Q, .m3T K M O Q, .m1T K M O R, .m2T K M O R, .m3T K M O R,
  .m1T K M O S, .m2T K M O T, .m3T K M O T, .m1T K M Q R, .m2T K M Q R, .m3F K M Q R, .m3T K M Q R, .m2F K M Q S,
  .m2T K M Q S, .m3T K M Q S, .m2T K M Q T, .m1T K M R S, .m2F K O Q R, .m2F K O Q S, .m2T K O Q S, .m3F K O Q S
]
private def spF21 : List (OrigSpec) := [
  .m3T K O Q S, .m2F K O R S, .m3F K O R S, .m3T K O R S, .m2T K Q R S, .m2T K Q R T, .m3T K Q R T, .m2T K R S T,
  .m3T K R S T, .m1T L M O Q, .m2F L M O Q, .m2T L M O Q, .m3T L M O Q, .m1T L M O R, .m3T L M O R, .m1T L M Q R,
  .m2T L M Q R, .m2F L O Q R, .m3F L O Q R, .m2T L O Q S, .m3T L O Q S, .m2T L O Q T, .m3T L O Q T, .m1T L Q R S,
  .m2F L Q R S, .m3F L Q R S, .m3T L Q R S, .m3T L Q R T, .m2T L Q S T, .m1F M O Q R, .m1T M O Q R, .m2F M O Q R
]
private def spF22 : List (OrigSpec) := [
  .m3F M O Q R, .m3T M O Q R, .m1T M O Q S, .m2F M O Q S, .m1F M O Q T, .m1T M O Q T, .m3T M O Q T, .m1F M O R S,
  .m1F M O R T, .m1T M O R T, .m3T M Q R S, .m3T M Q R T, .m3T M Q S T, .m2T M R S T, .m3F M R S T, .m1F O Q R S,
  .m2F O Q R S, .m2T O Q R S, .m3F O Q R S, .m1F O Q R T, .m2F O Q R T, .m3F O Q R T, .m2F O Q S T, .m2T O R S T,
  .m3F O R S T, .m3T O R S T, .m2F Q R S T, .m2T Q R S T, .m3F Q R S T, .m3T Q R S T, .k5 A B D E F, .k5 A B D E G
]
private def spF23 : List (OrigSpec) := [
  .k5 A B D E I, .k5 A B D E J, .k5 A B D E K, .k5 A B D E L, .k5 A B D E O, .k5 A B D E Q, .k5 A B D F I, .k5 A B D F J,
  .k5 A B D F L, .k5 A B D G I, .k5 A B D G J, .k5 A B D G K, .k5 A B D G M, .k5 A B D G O, .k5 A B D I L, .k5 A B D I O,
  .k5 A B D J K, .k5 A B D J L, .k5 A B D K L, .k5 A B E F I, .k5 A B E F L, .k5 A B E F O, .k5 A B E G I, .k5 A B E G J,
  .k5 A B E I K, .k5 A B E I L, .k5 A B E I Q, .k5 A B E K L, .k5 A B E L Q, .k5 A B F G I, .k5 A B F I L, .k5 A B F I Q
]
private def spF24 : List (OrigSpec) := [
  .k5 A B F J L, .k5 A B F K L, .k5 A B I K L, .k5 A B I L O, .k5 A B I L Q, .k5 A B J K L, .k5 A D E F I, .k5 A D E F J,
  .k5 A D E F K, .k5 A D E F L, .k5 A D E F O, .k5 A D E G I, .k5 A D E G J, .k5 A D E G M, .k5 A D E I L, .k5 A D E I Q,
  .k5 A D E J K, .k5 A D E J L, .k5 A D E K L, .k5 A D F G I, .k5 A D F I L, .k5 A D F I Q, .k5 A D F J L, .k5 A D F J O,
  .k5 A D F J Q, .k5 A D F K L, .k5 A D F L Q, .k5 A D G J L, .k5 A D G M Q, .k5 A D G R S, .k5 A D I L R, .k5 A D I L T
]
private def spF25 : List (OrigSpec) := [
  .k5 A D J K L, .k5 A D J L Q, .k5 A D J L R, .k5 A E F G I, .k5 A E F I K, .k5 A E F I L, .k5 A E F I Q, .k5 A E F K L,
  .k5 A E G K L, .k5 A E G M Q, .k5 A E I K L, .k5 A E I L O, .k5 A E I L Q, .k5 A E J K L, .k5 A E J L Q, .k5 A E L O Q,
  .k5 A F G J L, .k5 A F G K L, .k5 A F G O Q, .k5 A F I K L, .k5 A F I K Q, .k5 A F I L Q, .k5 A F J K L, .k5 A F L Q S,
  .k5 A I J K L, .k5 A I J K Q, .k5 A I K R S, .k5 A I L Q R, .k5 A J K R S, .k5 B D E F I, .k5 B D E F J, .k5 B D E F K
]
private def spF26 : List (OrigSpec) := [
  .k5 B D E F L, .k5 B D E F O, .k5 B D E F Q, .k5 B D E G I, .k5 B D E G J, .k5 B D E G K, .k5 B D E G M, .k5 B D E G O,
  .k5 B D E G R, .k5 B D E I K, .k5 B D E I L, .k5 B D E I M, .k5 B D E I O, .k5 B D E I Q, .k5 B D E J K, .k5 B D E J L,
  .k5 B D E J M, .k5 B D E J O, .k5 B D E J Q, .k5 B D E K L, .k5 B D E K O, .k5 B D E L Q, .k5 B D E M O, .k5 B D E M Q,
  .k5 B D E O Q, .k5 B D E O R, .k5 B D E R S, .k5 B D F G I, .k5 B D F G J, .k5 B D F G R, .k5 B D F I K, .k5 B D F I L
]
private def spF27 : List (OrigSpec) := [
  .k5 B D F I M, .k5 B D F I O, .k5 B D F I Q, .k5 B D F I R, .k5 B D F J K, .k5 B D F J L, .k5 B D F J M, .k5 B D F J O,
  .k5 B D F J Q, .k5 B D F K L, .k5 B D F L O, .k5 B D F L Q, .k5 B D F L R, .k5 B D F M O, .k5 B D F M Q, .k5 B D F O Q,
  .k5 B D F O R, .k5 B D G I L, .k5 B D G I Q, .k5 B D G J L, .k5 B D G J O, .k5 B D G J Q, .k5 B D G J R, .k5 B D G J S,
  .k5 B D G K L, .k5 B D G M Q, .k5 B D G M R, .k5 B D G M S, .k5 B D G M T, .k5 B D G O Q, .k5 B D G O R, .k5 B D G O T
]
private def spF28 : List (OrigSpec) := [
  .k5 B D G R S, .k5 B D I K L, .k5 B D I K Q, .k5 B D I L O, .k5 B D I L Q, .k5 B D I L R, .k5 B D I L T, .k5 B D I M O,
  .k5 B D I O Q, .k5 B D J K L, .k5 B D J L Q, .k5 B D J M O, .k5 B D J M Q, .k5 B D L O Q, .k5 B D L O S, .k5 B E F G I,
  .k5 B E F I L, .k5 B E F I Q, .k5 B E F K L, .k5 B E F O Q, .k5 B E G J L, .k5 B E G K L, .k5 B E G M Q, .k5 B E G M R,
  .k5 B E I J K, .k5 B E I K L, .k5 B E I K Q, .k5 B E I L O, .k5 B E I L Q, .k5 B E I L T, .k5 B E I O Q, .k5 B E I Q S
]
private def spF29 : List (OrigSpec) := [
  .k5 B E J K L, .k5 B E J K Q, .k5 B E J L Q, .k5 B E J M Q, .k5 B E J O Q, .k5 B E L O Q, .k5 B F G I L, .k5 B F G J L,
  .k5 B F G J M, .k5 B F G K L, .k5 B F G K S, .k5 B F G M Q, .k5 B F I J K, .k5 B F I K L, .k5 B F I K Q, .k5 B F I L O,
  .k5 B F I L Q, .k5 B F I M O, .k5 B F I O Q, .k5 B F I Q R, .k5 B F I Q S, .k5 B F I R S, .k5 B F J K L, .k5 B F J K Q,
  .k5 B F L O Q, .k5 B F L Q R, .k5 B F Q R S, .k5 B I J K L, .k5 B I J K Q, .k5 B I K O Q, .k5 B I K Q R, .k5 B I K R S
]
private def spF30 : List (OrigSpec) := [
  .k5 B I L O Q, .k5 B I L Q R, .k5 B I L Q S, .k5 B I L Q T, .k5 B I L R S, .k5 B I L R T, .k5 B J K O Q, .k5 B J L O Q,
  .k5 B J M O Q, .k5 D E F G I, .k5 D E F K L, .k5 D E I L Q, .k5 D E J K L, .k5 D F G I L, .k5 D F G I M, .k5 D F G J L,
  .k5 D F G K L, .k5 D F I J K, .k5 D F I K L, .k5 D F I K Q, .k5 D F I L Q, .k5 D F I L R, .k5 D F J K L, .k5 D F J K Q,
  .k5 D F J M O, .k5 D F J M Q, .k5 D F M O Q, .k5 D F Q R S, .k5 D G I L Q, .k5 D G J M O, .k5 D G K R S, .k5 D G M S T
]
private def spF31 : List (OrigSpec) := [
  .k5 D G R S T, .k5 D I J K L, .k5 D I J K Q, .k5 D I J K R, .k5 D I J M O, .k5 D I K M O, .k5 D I K O Q, .k5 D I K Q R,
  .k5 D I L O Q, .k5 D J L O Q, .k5 D J M O Q, .k5 D K M O Q, .k5 D K M O T, .k5 D K Q R S, .k5 D L M O T, .k5 D L M Q S,
  .k5 E F G I L, .k5 E F G J L, .k5 E F G K L, .k5 E F G M Q, .k5 E F G M R, .k5 E F G O Q, .k5 E F G O R, .k5 E F I J K,
  .k5 E F I K L, .k5 E F I K Q, .k5 E F I L O, .k5 E F I L Q, .k5 E F I L R, .k5 E F I M O, .k5 E F I M Q, .k5 E F I O Q
]
private def spF32 : List (OrigSpec) := [
  .k5 E F I Q R, .k5 E F I Q S, .k5 E F I R S, .k5 E F J K L, .k5 E F J K Q, .k5 E F J L Q, .k5 E F J M O, .k5 E F J M Q,
  .k5 E F J O Q, .k5 E F K M O, .k5 E F K M R, .k5 E F K O Q, .k5 E F K Q R, .k5 E F K Q S, .k5 E F K R S, .k5 E F L M O,
  .k5 E F L O Q, .k5 E F L O T, .k5 E F L Q R, .k5 E F L Q S, .k5 E F L Q T, .k5 E F L R S, .k5 E F M O Q, .k5 E F M O T,
  .k5 E F Q R S, .k5 E G K Q R, .k5 E G K S T, .k5 E G M Q R, .k5 E G Q S T, .k5 E G R S T, .k5 E I J K L, .k5 E I J K O
]
private def spF33 : List (OrigSpec) := [
  .k5 E I J K Q, .k5 E I J M O, .k5 E I K M O, .k5 E I K M Q, .k5 E I K M R, .k5 E I K O Q, .k5 E I K Q R, .k5 E I K Q S,
  .k5 E I K R S, .k5 E I L M O, .k5 E I L O Q, .k5 E I L O S, .k5 E I L O T, .k5 E I L Q R, .k5 E I L Q S, .k5 E I L Q T,
  .k5 E I L R S, .k5 E I M O Q, .k5 E I O Q S, .k5 E I O R S, .k5 E I Q R S, .k5 E I R S T, .k5 E J K L O, .k5 E J K L Q,
  .k5 E J K L S, .k5 E J K O Q, .k5 E J K Q R, .k5 E J K Q S, .k5 E J K Q T, .k5 E J K R S, .k5 E J K S T, .k5 E J L O Q
]
private def spF34 : List (OrigSpec) := [
  .k5 E J L Q S, .k5 E J M O Q, .k5 E J M R S, .k5 E K M O Q, .k5 E K M O T, .k5 E K O R S, .k5 E K Q R S, .k5 E K Q R T,
  .k5 E K Q S T, .k5 E K R S T, .k5 E L M O Q, .k5 E L M O T, .k5 E L O Q S, .k5 E L O Q T, .k5 E L O R S, .k5 E L O S T,
  .k5 E L Q R S, .k5 E L Q R T, .k5 E L Q S T, .k5 E L R S T, .k5 E O Q S T, .k5 E Q R S T, .k5 F G I L Q, .k5 F G Q R S,
  .k5 F G R S T, .k5 F I J K L, .k5 F I J K Q, .k5 F I J M O, .k5 F I K M O, .k5 F I K M Q, .k5 F I K M R, .k5 F I K O Q
]
private def spF35 : List (OrigSpec) := [
  .k5 F I K Q R, .k5 F I K Q S, .k5 F I K Q T, .k5 F I K R S, .k5 F I L M O, .k5 F I L O Q, .k5 F I L O S, .k5 F I L O T,
  .k5 F I L Q R, .k5 F I L Q S, .k5 F I L Q T, .k5 F I L R S, .k5 F I O Q S, .k5 F J K L R, .k5 F J K Q R, .k5 F J L Q R,
  .k5 F J M O Q, .k5 F J M O S, .k5 F J M O T, .k5 F J M Q R, .k5 F J M Q S, .k5 F J M R S, .k5 F K M O Q, .k5 F K M O T,
  .k5 F K M Q R, .k5 F K M Q S, .k5 F K M R S, .k5 F K Q R S, .k5 F K Q R T, .k5 F K Q S T, .k5 F L M O Q, .k5 F L M O R
]
private def spF36 : List (OrigSpec) := [
  .k5 F L M O S, .k5 F L M O T, .k5 F L O Q S, .k5 F L O Q T, .k5 F L O R S, .k5 F L O S T, .k5 F L Q R S, .k5 F L Q R T,
  .k5 F L Q S T, .k5 F L R S T, .k5 F M O Q S, .k5 F O Q S T, .k5 F Q R S T, .k5 G I J K L, .k5 G K Q R S, .k5 G L M O T,
  .k5 G M Q R S, .k5 I J K L M, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R, .k5 I J K L S, .k5 I J K L T, .k5 I J K O Q,
  .k5 I J K O R, .k5 I J K O S, .k5 I J K O T, .k5 I J K Q R, .k5 I J K Q S, .k5 I J K Q T, .k5 I J K R S, .k5 I J K R T
]
private def spF37 : List (OrigSpec) := [
  .k5 I J L O Q, .k5 I J L O S, .k5 I J L O T, .k5 I J L Q R, .k5 I J L Q S, .k5 I J L Q T, .k5 I J L R S, .k5 I J L R T,
  .k5 I J L S T, .k5 I J M O Q, .k5 I J M O R, .k5 I J M O S, .k5 I J M O T, .k5 I J M Q R, .k5 I J M Q S, .k5 I J M Q T,
  .k5 I J M R S, .k5 I J M S T, .k5 I J O Q S, .k5 I J O Q T, .k5 I J O R S, .k5 I J O S T, .k5 I J Q R S, .k5 I J Q R T,
  .k5 I J Q S T, .k5 I J R S T, .k5 I K M O Q, .k5 I K M O R, .k5 I K M O S, .k5 I K M O T, .k5 I K M Q R, .k5 I K M Q S
]
private def spF38 : List (OrigSpec) := [
  .k5 I K M R S, .k5 I K M R T, .k5 I K M S T, .k5 I K O Q S, .k5 I K O Q T, .k5 I K O R S, .k5 I K Q R S, .k5 I K Q R T,
  .k5 I K Q S T, .k5 I K R S T, .k5 I L M O Q, .k5 I L M O R, .k5 I L M O S, .k5 I L M O T, .k5 I L O Q R, .k5 I L O Q S,
  .k5 I L O Q T, .k5 I L O R S, .k5 I L O R T, .k5 I L O S T, .k5 I L Q R S, .k5 I L Q R T, .k5 I L Q S T, .k5 I L R S T,
  .k5 I M O Q T, .k5 I M O R S, .k5 I M Q R T, .k5 I M R S T, .k5 I O Q S T, .k5 I Q R S T, .k5 J L M O Q, .k5 J L R S T
]
private def spF39 : List (OrigSpec) := [
  .k5 J M O Q S, .k5 J M O Q T, .k5 J M O R S, .k5 J M Q R S, .k5 J M Q R T, .k5 J M Q S T, .k5 J M R S T, .k5 J O R S T,
  .k5 J Q R S T, .k5 K M O Q S, .k5 K M O Q T, .k5 K M O R S, .k5 K M O S T, .k5 K M Q R S, .k5 K M Q R T, .k5 K M Q S T,
  .k5 K M R S T, .k5 K O Q S T, .k5 K O R S T, .k5 K Q R S T, .k5 L M O Q R, .k5 L M O Q S, .k5 L M O Q T, .k5 L M O R S,
  .k5 L M O R T, .k5 L M O S T, .k5 L M Q R S, .k5 L M Q R T, .k5 L M Q S T, .k5 L M R S T, .k5 L O Q S T, .k5 L O R S T
]
private def spF40 : List (OrigSpec) := [
  .k5 L Q R S T, .k5 M O Q R S, .k5 M Q R S T, .k6 A B D F G O, .k6 A B D F G R, .k6 A B D F G S, .k6 A B D F G T, .k6 A B D F I J,
  .k6 A B D F J M, .k6 A B D F K M, .k6 A B D F K R, .k6 A B D F M O, .k6 A B D F M Q, .k6 A B D F M R, .k6 A B D F O R, .k6 A B D F O S,
  .k6 A B D F O T, .k6 A B D F R S, .k6 A B D F R T, .k6 A B D F S T, .k6 A B D G J K, .k6 A B D G K T, .k6 A B D G M O, .k6 A B D G M Q,
  .k6 A B D G O Q, .k6 A B D G O R, .k6 A B D G O S, .k6 A B D G O T, .k6 A B D G Q R, .k6 A B D G R S, .k6 A B D G R T, .k6 A B D G S T
]
private def spF41 : List (OrigSpec) := [
  .k6 A B D I J M, .k6 A B D I J O, .k6 A B D J K M, .k6 A B D J K R, .k6 A B D J M O, .k6 A B D J M R, .k6 A B D J O R, .k6 A B D J O T,
  .k6 A B D M O R, .k6 A B D M O S, .k6 A B D M O T, .k6 A B D M Q R, .k6 A B D M R S, .k6 A B D O Q R, .k6 A B D O R S, .k6 A B D O S T,
  .k6 A B D R S T, .k6 A B E F G R, .k6 A B E F M O, .k6 A B E G M O, .k6 A B E G R S, .k6 A B E G R T, .k6 A B E J M O, .k6 A B E J O S,
  .k6 A B E M O T, .k6 A B E R S T, .k6 A B F G M O, .k6 A B F G O T, .k6 A B F G R S, .k6 A B F G S T, .k6 A B F J M O, .k6 A B F M O R
]
private def spF42 : List (OrigSpec) := [
  .k6 A B F O Q R, .k6 A B G J K M, .k6 A B G M O R, .k6 A B G M O S, .k6 A B G M O T, .k6 A B G O Q R, .k6 A B G O S T, .k6 A B G R S T,
  .k6 A B I J M S, .k6 A B J M S T, .k6 A B O Q R S, .k6 A B O R S T, .k6 A D E F G O, .k6 A D E F G R, .k6 A D E F G S, .k6 A D E F G T,
  .k6 A D E G K M, .k6 A D E G M O, .k6 A D E G O Q, .k6 A D E G O T, .k6 A D E G R S, .k6 A D E G R T, .k6 A D E G S T, .k6 A D E I J M,
  .k6 A D E I J Q, .k6 A D E I L M, .k6 A D E M O R, .k6 A D E M O S, .k6 A D E M O T, .k6 A D E M Q R, .k6 A D F G M O, .k6 A D F G O R
]
private def spF43 : List (OrigSpec) := [
  .k6 A D F G O S, .k6 A D F G O T, .k6 A D F G R S, .k6 A D F G R T, .k6 A D F G S T, .k6 A D F J K O, .k6 A D F J O S, .k6 A D F K M O,
  .k6 A D F K M S, .k6 A D F M O R, .k6 A D F M O S, .k6 A D F M O T, .k6 A D F M R S, .k6 A D F O S T, .k6 A D G J K M, .k6 A D G K M O,
  .k6 A D G M O R, .k6 A D G M O S, .k6 A D G M O T, .k6 A D G M Q R, .k6 A D G M Q S, .k6 A D G M R S, .k6 A D G O Q R, .k6 A D G O S T,
  .k6 A D G R S T, .k6 A D I J M R, .k6 A D I K M O, .k6 A D J K M O, .k6 A D J K M R, .k6 A D J M R S, .k6 A D J M S T, .k6 A D M Q R T
]
private def spF44 : List (OrigSpec) := [
  .k6 A D O Q R S, .k6 A D O Q R T, .k6 A D O R S T, .k6 A E F G M O, .k6 A E F G O T, .k6 A E F G R S, .k6 A E F G R T, .k6 A E F J M O,
  .k6 A E F M O T, .k6 A E F O R S, .k6 A E F R S T, .k6 A E G R S T, .k6 A E I J M O, .k6 A E I J M Q, .k6 A E J M O T, .k6 A E J M Q R,
  .k6 A E O Q R S, .k6 A E O R S T, .k6 A F G J K M, .k6 A F G K M O, .k6 A F G K M R, .k6 A F G M O R, .k6 A F G M O S, .k6 A F G M O T,
  .k6 A F G M R S, .k6 A F G O Q R, .k6 A F G O R S, .k6 A F G O S T, .k6 A F G R S T, .k6 A F J M Q R, .k6 A F O Q R S, .k6 A F O R S T
]
private def spF45 : List (OrigSpec) := [
  .k6 A G J K M O, .k6 A G J K M R, .k6 A G J K O R, .k6 A G J K O S, .k6 A G J K Q R, .k6 A G J K R S, .k6 A G J M O R, .k6 A G J M O S,
  .k6 A G J M O T, .k6 A G J M Q R, .k6 A G J M R S, .k6 A G J Q R T, .k6 A G M O Q R, .k6 A G M O Q S, .k6 A G M O R S, .k6 A G M O R T,
  .k6 A G M O S T, .k6 A G M Q R S, .k6 A G M Q R T, .k6 A G M R S T, .k6 A G O Q R S, .k6 A G O Q R T, .k6 A G O R S T, .k6 A I J M O R,
  .k6 A I J M O T, .k6 A I J M Q R, .k6 B D F G J K, .k6 B D F G M O, .k6 B D F G O Q, .k6 B D F G O R, .k6 B D F G O S, .k6 B D F G O T
]
private def spF46 : List (OrigSpec) := [
  .k6 B D F G R S, .k6 B D F G R T, .k6 B D F G S T, .k6 B D F I K M, .k6 B D F I L M, .k6 B D F J K M, .k6 B D F J K Q, .k6 B D F J M O,
  .k6 B D F J M R, .k6 B D F J O R, .k6 B D F J O T, .k6 B D F O S T, .k6 B D G J K M, .k6 B D G J K Q, .k6 B D G K M O, .k6 B D G M O R,
  .k6 B D G M O S, .k6 B D G M O T, .k6 B D G M Q R, .k6 B D G M Q S, .k6 B D G M R S, .k6 B D G M S T, .k6 B D G O Q R, .k6 B D G O R S,
  .k6 B D G O S T, .k6 B D G Q R T, .k6 B D G Q S T, .k6 B D G R S T, .k6 B D I J M O, .k6 B D I K M O, .k6 B D J K M O, .k6 B D J K M R
]
private def spF47 : List (OrigSpec) := [
  .k6 B D J K Q R, .k6 B D J K R S, .k6 B D J M O R, .k6 B D J M O T, .k6 B D J M Q R, .k6 B D J Q R T, .k6 B D M O S T, .k6 B D M Q R T,
  .k6 B D O Q R S, .k6 B D O Q R T, .k6 B D O R S T, .k6 B E F G O R, .k6 B E F G R S, .k6 B E F G R T, .k6 B E F I J M, .k6 B E F I K Q,
  .k6 B E F J K M, .k6 B E F J O R, .k6 B E F M O R, .k6 B E F M O T, .k6 B E F R S T, .k6 B E G J K M, .k6 B E G K M O, .k6 B E G M O R,
  .k6 B E G M O S, .k6 B E G M O T, .k6 B E G O S T, .k6 B E I J M O, .k6 B E I K M O, .k6 B E I K O R, .k6 B E J M O T, .k6 B F G J K M
]
private def spF48 : List (OrigSpec) := [
  .k6 B F G K M O, .k6 B F G M O R, .k6 B F G M O S, .k6 B F G O Q R, .k6 B F G O S T, .k6 B F G R S T, .k6 B F I K M O, .k6 B F J K M O,
  .k6 B F J K M R, .k6 B F J K Q R, .k6 B F J M R S, .k6 B F K M O R, .k6 B F K M O S, .k6 B F K M Q R, .k6 B F O R S T, .k6 B G J K M O,
  .k6 B G J K M R, .k6 B G J K Q R, .k6 B G J M O R, .k6 B G J M O S, .k6 B G J M O T, .k6 B G K O Q R, .k6 B G M O Q R, .k6 B G M O Q S,
  .k6 B G M Q R S, .k6 B G O Q R S, .k6 B G O Q R T, .k6 B G O R S T, .k6 D E F G M O, .k6 D E F G O R, .k6 D E F G O S, .k6 D E F G O T
]
private def spF49 : List (OrigSpec) := [
  .k6 D E F G Q R, .k6 D E F G R S, .k6 D E F G R T, .k6 D E F G S T, .k6 D E F I J M, .k6 D E F I J Q, .k6 D E F I K M, .k6 D E F I K Q,
  .k6 D E F I L M, .k6 D E F I M R, .k6 D E F J K M, .k6 D E F J M O, .k6 D E F J M R, .k6 D E F J M S, .k6 D E F J O R, .k6 D E F J R S,
  .k6 D E F K M O, .k6 D E F K M R, .k6 D E F M O R, .k6 D E F M O S, .k6 D E F M O T, .k6 D E F M Q R, .k6 D E F O R S, .k6 D E F O S T,
  .k6 D E F R S T, .k6 D E G J K M, .k6 D E G J L S, .k6 D E G K M O, .k6 D E G K M R, .k6 D E G M O Q, .k6 D E G M O R, .k6 D E G M O S
]
private def spF50 : List (OrigSpec) := [
  .k6 D E G M O T, .k6 D E G M Q R, .k6 D E G M R S, .k6 D E G M S T, .k6 D E G O Q R, .k6 D E G O S T, .k6 D E G Q R T, .k6 D E G R S T,
  .k6 D E I J M O, .k6 D E I J M R, .k6 D E I K M O, .k6 D E I K O R, .k6 D E I L O R, .k6 D E I L Q S, .k6 D E I M O T, .k6 D E J K M O,
  .k6 D E J K M R, .k6 D E J K O R, .k6 D E J K O S, .k6 D E J K Q R, .k6 D E J K Q S, .k6 D E J M O R, .k6 D E J M O S, .k6 D E J M O T,
  .k6 D E J M Q R, .k6 D E J M R S, .k6 D E J Q R T, .k6 D E K L Q R, .k6 D E K Q R S, .k6 D E L O Q R, .k6 D E L Q R S, .k6 D E M O Q R
]
private def spF51 : List (OrigSpec) := [
  .k6 D E M O R T, .k6 D E M O S T, .k6 D E M Q R S, .k6 D E M Q R T, .k6 D E O Q R S, .k6 D E O R S T, .k6 D F G J K M, .k6 D F G J K Q,
  .k6 D F G K M O, .k6 D F G M O Q, .k6 D F G M O R, .k6 D F G M O S, .k6 D F G M O T, .k6 D F G M Q R, .k6 D F G M R S, .k6 D F G O Q R,
  .k6 D F G O R S, .k6 D F G O S T, .k6 D F G Q R T, .k6 D F G R S T, .k6 D F I J M O, .k6 D F I K M O, .k6 D F I K M R, .k6 D F I L Q R,
  .k6 D F I M O T, .k6 D F J K M O, .k6 D F J K M R, .k6 D F J K M S, .k6 D F J K O R, .k6 D F J K O S, .k6 D F J K Q R, .k6 D F J K Q S
]
private def spF52 : List (OrigSpec) := [
  .k6 D F J M O R, .k6 D F J M O T, .k6 D F J M R S, .k6 D F K O Q R, .k6 D F K O R S, .k6 D F M O Q R, .k6 D F M O R T, .k6 D F M Q R S,
  .k6 D F M Q R T, .k6 D F M R S T, .k6 D F O Q R S, .k6 D F O Q R T, .k6 D F O R S T, .k6 D G J K M O, .k6 D G J K M Q, .k6 D G J K M R,
  .k6 D G J K O R, .k6 D G J K O S, .k6 D G J K Q R, .k6 D G J K Q S, .k6 D G J M O R, .k6 D G J M O S, .k6 D G J M O T, .k6 D G J M Q R,
  .k6 D G J M R S, .k6 D G J Q R T, .k6 D G K O Q R, .k6 D G K R S T, .k6 D G M O Q R, .k6 D G M O Q S, .k6 D G M O R S, .k6 D G M O R T
]
private def spF53 : List (OrigSpec) := [
  .k6 D G M O S T, .k6 D G M Q R S, .k6 D G M Q R T, .k6 D G M Q S T, .k6 D G M R S T, .k6 D G O Q R S, .k6 D G O Q R T, .k6 D G O Q S T,
  .k6 D G O R S T, .k6 D I L O Q R, .k6 D I M Q R T, .k6 D J K M O R, .k6 D J K M O S, .k6 D J K M O T, .k6 D J K M Q R, .k6 D J K O Q R,
  .k6 D J K Q R T, .k6 D J K R S T, .k6 D J M O Q R, .k6 D J M Q R S, .k6 D J M Q R T, .k6 D J M R S T, .k6 D M O R S T, .k6 E F G J K M,
  .k6 E F G M O R, .k6 E F G M O T, .k6 E F G R S T, .k6 E F I J M O, .k6 E F I J M R, .k6 E F I K M O, .k6 E F I K M S, .k6 E F I L M R
]
private def spF54 : List (OrigSpec) := [
  .k6 E F I M O T, .k6 E F J K M O, .k6 E F J K M R, .k6 E F J K Q R, .k6 E F J M O T, .k6 E F J Q R T, .k6 E F K L Q R, .k6 E F O R S T,
  .k6 E G I M Q R, .k6 E G J K M O, .k6 E G J K M Q, .k6 E G J K M R, .k6 E G J K O R, .k6 E G J K Q R, .k6 E G J M O R, .k6 E G J M O S,
  .k6 E G J M O T, .k6 E G J Q R T, .k6 E G K L Q R, .k6 E G M O Q R, .k6 E G M O Q S, .k6 E G M O R S, .k6 E G M O R T, .k6 E G M Q R T,
  .k6 E G M R S T, .k6 E G O Q R S, .k6 E G O R S T, .k6 E I K M O R, .k6 E I L O Q R, .k6 E I M O Q R, .k6 E J K M O T, .k6 E J M O Q R
]
private def spF55 : List (OrigSpec) := [
  .k6 E K L O Q R, .k6 E M O Q R T, .k6 F G J K M O, .k6 F G J K M R, .k6 F G J K O R, .k6 F G J K O S, .k6 F G J K Q R, .k6 F G J K Q S,
  .k6 F G J K R S, .k6 F G J M O R, .k6 F G J M O S, .k6 F G J M O T, .k6 F G J M R S, .k6 F G J Q R T, .k6 F G K O Q R, .k6 F G M O Q R,
  .k6 F G M O Q S, .k6 F G M O R S, .k6 F G M O R T, .k6 F G M O S T, .k6 F G M Q R S, .k6 F G M Q R T, .k6 F G M R S T, .k6 F G O Q R S,
  .k6 F G O R S T, .k6 F I J M O R, .k6 F I K M O R, .k6 F I K M O S, .k6 F I K M Q R, .k6 F I K M R S, .k6 F I K Q R S, .k6 F I L O Q R
]
private def spF56 : List (OrigSpec) := [
  .k6 F J K M O R, .k6 F J K M O S, .k6 F J K M O T, .k6 F J K M Q R, .k6 F J L O Q R, .k6 F J L Q R S, .k6 F J L Q R T, .k6 F J M O Q R,
  .k6 F J M R S T, .k6 F K L O Q R, .k6 F K L Q R S, .k6 F M O R S T, .k6 G I K M Q R, .k6 G I K M R S, .k6 G I K Q R S, .k6 G I K Q R T,
  .k6 G I L Q R S, .k6 G I M O Q R, .k6 G I M Q R T, .k6 G I O Q R S, .k6 G I O R S T, .k6 G J K M O Q, .k6 G J K M O R, .k6 G J K M O S,
  .k6 G J K M O T, .k6 G J K M Q R, .k6 G J K M Q S, .k6 G J K M Q T, .k6 G J K M R S, .k6 G J K M R T, .k6 G J K O Q R, .k6 G J K O R S
]
private def spF57 : List (OrigSpec) := [
  .k6 G J K O R T, .k6 G J K O S T, .k6 G J K Q R S, .k6 G J K Q R T, .k6 G J K Q S T, .k6 G J K R S T, .k6 G J L O Q R, .k6 G J M O Q R,
  .k6 G J M O Q S, .k6 G J M O R S, .k6 G J M O R T, .k6 G J M O S T, .k6 G J M Q R S, .k6 G J M Q R T, .k6 G J M Q S T, .k6 G J M R S T,
  .k6 G J O Q R S, .k6 G J O Q R T, .k6 G J O R S T, .k6 G K L O Q R, .k6 G K L Q R S, .k6 G K L Q S T, .k6 G K O Q R S, .k6 G K O Q R T,
  .k6 G K O Q S T, .k6 G K O R S T, .k6 G M O Q R S, .k6 G M O Q R T, .k6 G M O Q S T, .k6 G M O R S T, .k6 J K Q R S T, .k6 J M O R S T
]
private def spF58 : List (OrigSpec) := [
  .k6 K L O Q R S, .k6 K M O R S T, .j44 A G B D E F, .j44 A G D E B F, .j35 A G B B D F, .j35 A G D B E F, .j44 A I F G B D, .j44 A J B D E F,
  .j44 A J B D E I, .j44 A J B D F I, .j44 A J B E F I, .j44 A J B F E I, .j44 A J B G B D, .j44 A J B G E F, .j44 A J B G E I, .j44 A J B G F I,
  .j44 A J D E B F, .j44 A J D E B I, .j44 A J D E F I, .j44 A J D F B E, .j44 A J D F B I, .j44 A J D F E I, .j44 A J D G B E, .j44 A J D G B F,
  .j44 A J D G B I, .j44 A J D G E F, .j44 A J D G E I, .j44 A J D G F I, .j44 A J E F B I, .j44 A J E G B F, .j44 A J F G B D, .j44 A J F G B E
]
private def spF59 : List (OrigSpec) := [
  .j44 A J F G B I, .j44 A J F G E I, .j35 A J D B E F, .j35 A J D B E I, .j35 A J D E F I, .j35 A J F B D I, .j35 A J G B D F, .j35 A J G B D I,
  .j35 A J G B E F, .j35 A J G B E I, .j35 A J G B F I, .j35 A J G D E F, .j35 A J G D E I, .j35 A J G D F I, .j35 A J G E F I, .j44 A K B D E I,
  .j35 A K G B D F, .j44 A L D J B E, .j44 A L F J B D, .j44 A M B D E I, .j44 A M B D I J, .j44 A M B D I K, .j44 A M B D I L, .j44 A M B D J K,
  .j44 A M B E I J, .j44 A M B F I J, .j44 A M B G D J, .j44 A M D G E J, .j44 A M D G I J, .j44 A M D G I L, .j44 A M E F I J, .j44 A M F G I J
]
private def spF60 : List (OrigSpec) := [
  .j35 A M D B E J, .j35 A M D E I J, .j35 A M D F I J, .j35 A M D G J K, .j35 A M F B I J, .j35 A M G B D F, .j35 A M G B D J, .j35 A M G B D K,
  .j35 A M G B D L, .j35 A M G B E F, .j35 A M G B E J, .j35 A M G B F J, .j35 A M G B F K, .j35 A M G B J K, .j35 A M G D E F, .j35 A M G D E K,
  .j35 A M G D F K, .j35 A M G D J K, .j35 A M G E F J, .j35 A M G F I J, .j35 A M G F I L, .j35 A M G F J K, .j35 A M G F J L, .j35 A M G G J K,
  .j35 A O B B D G, .j35 A O B B F J, .j35 A O B D F G, .j35 A O B D G M, .j35 A O B E F G, .j35 A O B I J M, .j35 A O D B D G, .j35 A O D B D J
]
private def spF61 : List (OrigSpec) := [
  .j35 A O D B D M, .j35 A O D B E F, .j35 A O D B E G, .j35 A O D B E M, .j35 A O D B F G, .j35 A O D B F J, .j35 A O D B G M, .j35 A O D D E F,
  .j35 A O D D G M, .j35 A O D E F G, .j35 A O D E F J, .j35 A O D E G M, .j35 A O D E J M, .j35 A O D F G M, .j35 A O D G J K, .j35 A O E D F G,
  .j35 A O E D G M, .j35 A O F B D G, .j35 A O F D E G, .j35 A O F G J K, .j35 A O G B D F, .j35 A O G B D J, .j35 A O G B F J, .j35 A O G B F M,
  .j35 A O G D E F, .j35 A O G D E M, .j35 A O G E J M, .j44 A Q D O F J, .j35 A Q G G J K, .j44 A R D O B D, .j44 A R D O G Q, .j44 B G D E D F
]
private def spF62 : List (OrigSpec) := [
  .j44 B I D E D F, .j44 B I D E E F, .j44 B J D E E F, .j44 B J D E F I, .j44 B J D F E I, .j44 B J D G D F, .j44 B J D G E F, .j44 B J D G E I,
  .j44 B J D G F I, .j44 B J E G F I, .j44 B J F G D I, .j44 B J F G E I, .j35 B J D D F I, .j35 B J D E F I, .j35 B J G D F I, .j35 B J G E F I,
  .j44 B K D E F I, .j44 B L D J E F, .j44 B L D K E I, .j44 B L G K D I, .j44 B M D E E J, .j44 B M D E F J, .j44 B M D E F K, .j44 B M D E I J,
  .j44 B M D E I K, .j44 B M D E J K, .j44 B M D F E J, .j44 B M D F F L, .j44 B M D F I J, .j44 B M D F I K, .j44 B M D F I L, .j44 B M D G E I
]
private def spF63 : List (OrigSpec) := [
  .j44 B M D G E J, .j44 B M D G E K, .j44 B M D G F J, .j44 B M D G F K, .j44 B M D G F L, .j44 B M D G G J, .j44 B M D G I J, .j44 B M D G I K,
  .j44 B M D G I L, .j44 B M D G J K, .j44 B M D G J L, .j44 B M D J E K, .j44 B M D J F K, .j44 B M E F I J, .j44 B M E F I K, .j44 B M E G F J,
  .j44 B M E G I J, .j44 B M E G I K, .j44 B M F G I J, .j44 B M F J E K, .j44 B M F J I L, .j35 B M D E F J, .j35 B M D E F L, .j35 B M D E I J,
  .j35 B M D E I K, .j35 B M D E J K, .j35 B M D F I J, .j35 B M D F I K, .j35 B M D G J K, .j35 B M F D I J, .j35 B M F E J K, .j35 B M G D F I
]
private def spF64 : List (OrigSpec) := [
  .j35 B M G D F K, .j35 B M G D F L, .j35 B M G D I K, .j35 B M G D J K, .j35 B M G D J L, .j35 B M G E F J, .j35 B M G E F K, .j35 B M G E I J,
  .j35 B M G E I K, .j35 B M G E J K, .j35 B M G F I K, .j35 B M G F I L, .j35 B M G F J K, .j35 B M G G J K, .j44 B O D E D G, .j44 B O D E F G,
  .j44 B O D E I K, .j44 B O D F E J, .j44 B O D F I K, .j44 B O D G F J, .j44 B O D G I J, .j44 B O D G I K, .j44 B O D J E K, .j44 B O D K E I,
  .j44 B O F K E I, .j35 B O D D G M, .j35 B O D E F G, .j35 B O D E F J, .j35 B O D E F M, .j35 B O D E G M, .j35 B O D E J K, .j35 B O D E J M
]
private def spF65 : List (OrigSpec) := [
  .j35 B O D F G M, .j35 B O D F J K, .j35 B O D G J K, .j35 B O D J K M, .j35 B O F D G M, .j35 B O F D J K, .j35 B O F D J M, .j35 B O G D F G,
  .j35 B O G D F J, .j35 B O G D J K, .j35 B O G D J M, .j35 B O G D K M, .j35 B O G E F J, .j35 B O G F I K, .j35 B O G F K M, .j44 B Q D E I K,
  .j44 B Q D G I K, .j44 B Q E G I K, .j44 B Q E M F K, .j44 B Q E M I J, .j35 B Q D F J K, .j35 B Q O D G M, .j35 B Q O D J K, .j35 B Q O D J M,
  .j35 B Q O E F J, .j35 B Q O E G M, .j35 B Q O E J M, .j35 B Q O F G M, .j35 B Q O F I K, .j44 B R D E E G, .j35 B R D E F G, .j35 B R D E G O
]
private def spF66 : List (OrigSpec) := [
  .j35 B R D E M O, .j35 B R D F G Q, .j35 B R D F M O, .j35 B R D F M Q, .j35 B R D G J K, .j35 B R D I J M, .j35 B R D I K M, .j35 B R D I K Q,
  .j35 B R D I L Q, .j35 B R G D I K, .j35 B R G D J M, .j35 B R G D J O, .j35 B R G D K O, .j35 B R G D M O, .j35 B R G E K M, .j35 B R G F I K,
  .j35 B R G F J Q, .j35 B R O D F G, .j35 B R O D J K, .j35 B R O D J M, .j35 B R O E J M, .j35 B R O F G M, .j44 B S D F F G, .j44 B T F G D F,
  .j44 D I F G E F, .j44 D J F G E I, .j35 D J F E F I, .j35 D J F E G I, .j35 D J G E F I, .j44 D L F I E F, .j44 D L F J E I, .j44 D L F K E I
]
private def spF67 : List (OrigSpec) := [
  .j44 D L G K E F, .j44 D L G K E I, .j44 D L G K F I, .j44 D L J K E F, .j44 D L J K E I, .j44 D L J K E J, .j44 D L J K F I, .j44 D L J K F J,
  .j44 D M F G E K, .j44 D M F G E L, .j44 D M F G I J, .j44 D M F G I K, .j44 D M F G I L, .j44 D M F G J K, .j44 D M F G J L, .j44 D M F I J K,
  .j44 D M F J E K, .j44 D M F J I K, .j44 D M F J J K, .j35 D M E F I K, .j35 D M E F J K, .j35 D M E G J K, .j35 D M F E F K, .j35 D M F E G K,
  .j35 D M F E I J, .j35 D M F E I K, .j35 D M F E J K, .j35 D M F G J K, .j35 D M G E F I, .j35 D M G E F J, .j35 D M G E F K, .j35 D M G E F L
]
private def spF68 : List (OrigSpec) := [
  .j35 D M G E G L, .j35 D M G E I J, .j35 D M G E I K, .j35 D M G E I L, .j35 D M G E J K, .j35 D M G E J L, .j35 D M G F G K, .j35 D M G F G L,
  .j35 D M G F I J, .j35 D M G F I K, .j35 D M G F I L, .j35 D M G F J K, .j35 D M G F J L, .j35 D M G F K L, .j35 D M G G I K, .j35 D M G G J K,
  .j35 D M J G J K, .j44 D O F G E L, .j44 D O F G E M, .j44 D O F G G M, .j44 D O F G I K, .j44 D O F G J K, .j44 D O F J E I, .j44 D O F J E L,
  .j44 D O F K E I, .j44 D O F K E L, .j44 D O F K I L, .j44 D O F M E F, .j44 D O F M E I, .j44 D O F M E K, .j44 D O F M E L, .j44 D O F M G M
]
private def spF69 : List (OrigSpec) := [
  .j44 D O F M I K, .j44 D O F M I L, .j44 D O F M J L, .j44 D O J K E L, .j44 D O J M E I, .j44 D O J M E L, .j44 D O J M F I, .j44 D O J M F K,
  .j44 D O J M F L, .j44 D O J M I K, .j44 D O J M I L, .j44 D O K M F I, .j35 D O E F G M, .j35 D O E G J K, .j35 D O E G J M, .j35 D O E J K M,
  .j35 D O F E G M, .j35 D O F E I L, .j35 D O F E J M, .j35 D O F E K M, .j35 D O F G J K, .j35 D O F G J M, .j35 D O F G K M, .j35 D O F J K M,
  .j35 D O G E F G, .j35 D O G E F J, .j35 D O G E F K, .j35 D O G E F M, .j35 D O G E I J, .j35 D O G E I K, .j35 D O G E I L, .j35 D O G E J M
]
private def spF70 : List (OrigSpec) := [
  .j35 D O G E K M, .j35 D O G F I J, .j35 D O G F I K, .j35 D O G F I M, .j35 D O G F J M, .j35 D O G F K M, .j35 D O G I K M, .j35 D O G J K M,
  .j35 D O J G J K, .j35 D O M E I L, .j35 D O M E J K, .j44 D Q F G E K, .j44 D Q F J E K, .j44 D Q F J E L, .j44 D Q F K E L, .j44 D Q F M I L,
  .j44 D Q F M J L, .j44 D Q F O G K, .j44 D Q F O G M, .j44 D Q F O I K, .j44 D Q F O J K, .j44 D Q G J E F, .j44 D Q G J E I, .j44 D Q G J E L,
  .j44 D Q G M E I, .j44 D Q G M E K, .j44 D Q G M E L, .j44 D Q G M F G, .j44 D Q G M F I, .j44 D Q G M F K, .j44 D Q G M F L, .j44 D Q G M I J
]
private def spF71 : List (OrigSpec) := [
  .j44 D Q G M I K, .j44 D Q G M I L, .j44 D Q G M J L, .j44 D Q G O E K, .j44 D Q G O E L, .j44 D Q G O F I, .j44 D Q G O F K, .j44 D Q G O F L,
  .j44 D Q G O I K, .j44 D Q G O I L, .j44 D Q G O J K, .j44 D Q I K E L, .j44 D Q I L E O, .j44 D Q J K E L, .j44 D Q J K E O, .j44 D Q J K F I,
  .j44 D Q J M E I, .j44 D Q J M E K, .j44 D Q J M E L, .j44 D Q J M F I, .j44 D Q J M F K, .j44 D Q J M F L, .j44 D Q J M I K, .j44 D Q J M I L,
  .j44 D Q J O E K, .j44 D Q J O E L, .j44 D Q J O F I, .j44 D Q J O F K, .j44 D Q J O F L, .j44 D Q J O I K, .j44 D Q J O I L, .j44 D Q K M E L
]
private def spF72 : List (OrigSpec) := [
  .j44 D Q K O E L, .j44 D Q M O E L, .j44 D Q M O G J, .j44 D Q M O I K, .j44 D Q M O J K, .j35 D Q F G J K, .j35 D Q G E F K, .j35 D Q G E I J,
  .j35 D Q G E I K, .j35 D Q G E J L, .j35 D Q G F I K, .j35 D Q G F J K, .j35 D Q G F J L, .j35 D Q G G M O, .j35 D Q M E I J, .j35 D Q M E I L,
  .j35 D Q M F I L, .j35 D Q M G I L, .j35 D Q M G J K, .j35 D Q O E F G, .j35 D Q O E F J, .j35 D Q O E F M, .j35 D Q O E G M, .j35 D Q O E I J,
  .j35 D Q O E I K, .j35 D Q O E I L, .j35 D Q O E J K, .j35 D Q O E J M, .j35 D Q O F G K, .j35 D Q O F G M, .j35 D Q O F I K, .j35 D Q O F I L
]
private def spF73 : List (OrigSpec) := [
  .j35 D Q O F J K, .j35 D Q O F J M, .j35 D Q O G J K, .j44 D R F G E K, .j44 D R F G J K, .j44 D R F G L O, .j44 D R F I E Q, .j44 D R F J E L,
  .j44 D R F M E K, .j44 D R F M I O, .j44 D R F M J K, .j44 D R F M J L, .j44 D R F M L O, .j44 D R F O I K, .j44 D R F O J K, .j44 D R G J E Q,
  .j44 D R G M F I, .j44 D R G M F L, .j44 D R G M I L, .j44 D R G M J K, .j44 D R G M J L, .j44 D R G O E G, .j44 D R G O F I, .j44 D R G O F L,
  .j44 D R G O I K, .j44 D R G O I L, .j44 D R G O J K, .j44 D R I K E L, .j44 D R I K E Q, .j44 D R J K E L, .j44 D R J K E Q, .j44 D R J M E L
]
private def spF74 : List (OrigSpec) := [
  .j44 D R J M I K, .j44 D R J O E K, .j44 D R J O F I, .j44 D R J O F K, .j44 D R J O F L, .j44 D R J O G J, .j44 D R J O I K, .j44 D R J O I L,
  .j44 D R K M E L, .j44 D R K M E Q, .j44 D R K M F L, .j35 D R F E G Q, .j35 D R F E M O, .j35 D R F G M O, .j35 D R F G M Q, .j35 D R F G O Q,
  .j35 D R F I J M, .j35 D R F I L Q, .j35 D R F J K O, .j35 D R F J K Q, .j35 D R F J M O, .j35 D R G E F J, .j35 D R G E F K, .j35 D R G E F M,
  .j35 D R G E F O, .j35 D R G E F Q, .j35 D R G E G Q, .j35 D R G E I J, .j35 D R G E I K, .j35 D R G E I Q, .j35 D R G E J M, .j35 D R G E J O
]
private def spF75 : List (OrigSpec) := [
  .j35 D R G E J Q, .j35 D R G E K M, .j35 D R G E K Q, .j35 D R G E L O, .j35 D R G E M O, .j35 D R G E M Q, .j35 D R G E O Q, .j35 D R G F G Q,
  .j35 D R G F I M, .j35 D R G F I O, .j35 D R G F J K, .j35 D R G F J O, .j35 D R G F K M, .j35 D R G F K O, .j35 D R G F K Q, .j35 D R G F L M,
  .j35 D R G F L Q, .j35 D R G F M O, .j35 D R G F M Q, .j35 D R G F O Q, .j35 D R G G M O, .j35 D R G G O Q, .j35 D R G I J M, .j35 D R G I K M,
  .j35 D R G I K O, .j35 D R G I K Q, .j35 D R G I L M, .j35 D R G I L O, .j35 D R G I L Q, .j35 D R G J K M, .j35 D R G J K O, .j35 D R G J K Q
]
private def spF76 : List (OrigSpec) := [
  .j35 D R G J L O, .j35 D R G J M O, .j35 D R G J M Q, .j35 D R G J O Q, .j35 D R G K L Q, .j35 D R G K M Q, .j35 D R G K O Q, .j35 D R G L O Q,
  .j35 D R G M O Q, .j35 D R O E F G, .j35 D R O E F L, .j35 D R O E F M, .j35 D R O E G M, .j35 D R O E G Q, .j35 D R O E J K, .j35 D R O E J L,
  .j35 D R O E J M, .j35 D R O E M Q, .j35 D R O E O Q, .j35 D R O F G M, .j35 D R O F G Q, .j35 D R O F J K, .j35 D R O F J M, .j35 D R O F J Q,
  .j35 D R O F M Q, .j35 D R O G I L, .j35 D R O G J K, .j35 D R O G J Q, .j35 D R O G M Q, .j35 D R O G O Q, .j35 D R O J K M, .j44 D S F G G R
]
private def spF77 : List (OrigSpec) := [
  .j44 D S F M G K, .j44 D S F M M R, .j44 D S G M F G, .j44 D S G M O R, .j44 D S G O O R, .j44 D S G R E G, .j35 D S F E G O, .j35 D S F G M O,
  .j35 D S F G M R, .j35 D S F I K M, .j35 D S F J K O, .j35 D S F O Q R, .j35 D S G E J O, .j35 D S G F G R, .j35 D S G F K O, .j35 D S G F K Q,
  .j35 D S G F K R, .j35 D S G F M O, .j35 D S G F M Q, .j35 D S G F M R, .j35 D S G I K O, .j35 D S G I K Q, .j35 D S G I K R, .j35 D S G J K Q,
  .j35 D S G J K R, .j35 D S G J M Q, .j35 D S G J M R, .j35 D S O E F G, .j35 D S O F G M, .j35 D S O F G R, .j35 D S O F K R, .j35 D S O F M Q
]
private def spF78 : List (OrigSpec) := [
  .j35 D S O F M R, .j35 D S O F O R, .j35 D S O G M R, .j35 D S O J K Q, .j35 D S R E F G, .j35 D S R E O Q, .j35 D S R F K Q, .j35 D S R F M Q,
  .j35 D S R G M O, .j35 D S R G M Q, .j35 D S R G O Q, .j44 D T G O O S, .j44 D T M O O R, .j44 D T Q R G M, .j35 D T F E G M, .j35 D T M G R S,
  .j35 D T M O R S, .j35 D T Q G R S, .j44 E L G K F I, .j44 E L J K F I, .j44 E L J K I K, .j44 E M F G I J, .j44 E M F G I K, .j44 E M F G I L,
  .j44 E M F G J K, .j44 E M F G K L, .j44 E M F I I L, .j44 E M F J I K, .j44 E M G K J K, .j35 E M G F I J, .j35 E M G F I K, .j35 E M G F I L
]
private def spF79 : List (OrigSpec) := [
  .j35 E M G F J K, .j35 E M G F K L, .j35 E M J G J K, .j44 E O F G I K, .j44 E O F G I L, .j44 E O F K I L, .j44 E O F K J L, .j44 E O F M I K,
  .j44 E O F M I L, .j44 E O F M J L, .j44 E O J K F L, .j44 E O J K I L, .j44 E O J M F L, .j44 E O J M I K, .j44 E O J M I L, .j44 E O K M F I,
  .j44 E O K M F L, .j44 E O K M I L, .j35 E O F I K M, .j35 E O F J K M, .j35 E O G F I J, .j35 E O G F I L, .j35 E O G F J K, .j35 E O G F K L,
  .j35 E O G I K M, .j35 E O G J K M, .j35 E O M F I L, .j44 E Q F G I J, .j44 E Q F G I K, .j44 E Q F G I L, .j44 E Q F G J L, .j44 E Q F G K L
]
private def spF80 : List (OrigSpec) := [
  .j44 E Q F J I L, .j44 E Q F K I L, .j44 E Q F K I O, .j44 E Q F K J L, .j44 E Q F M I J, .j44 E Q F M I K, .j44 E Q F M I L, .j44 E Q F M J K,
  .j44 E Q F O G M, .j44 E Q F O I K, .j44 E Q F O I L, .j44 E Q F O J K, .j44 E Q G J I L, .j44 E Q G K I L, .j44 E Q G M F I, .j44 E Q G M F K,
  .j44 E Q G M F L, .j44 E Q G M I J, .j44 E Q G M I K, .j44 E Q G M I L, .j44 E Q G M J K, .j44 E Q G M J L, .j44 E Q G M K L, .j44 E Q G O F K,
  .j44 E Q G O F L, .j44 E Q G O I K, .j44 E Q G O I L, .j44 E Q G O J K, .j44 E Q I K F L, .j44 E Q I O F L, .j44 E Q J K F L, .j44 E Q J K F O
]
private def spF81 : List (OrigSpec) := [
  .j44 E Q J K I L, .j44 E Q J K I O, .j44 E Q J K K L, .j44 E Q J M F I, .j44 E Q J M F K, .j44 E Q J M F L, .j44 E Q J M I K, .j44 E Q J M I L,
  .j44 E Q J O F K, .j44 E Q J O F L, .j44 E Q J O I K, .j44 E Q J O I L, .j44 E Q K M I L, .j44 E Q K M I O, .j44 E Q M O F K, .j44 E Q M O F L,
  .j44 E Q M O I K, .j44 E Q M O I L, .j44 E Q M O J L, .j35 E Q F J M O, .j35 E Q G F I K, .j35 E Q G F I L, .j35 E Q M F I J, .j35 E Q M F I K,
  .j35 E Q M F I L, .j35 E Q M G I L, .j35 E Q M G J K, .j35 E Q O F I K, .j35 E Q O F I L, .j35 E Q O F J K, .j35 E Q O F J L, .j35 E Q O G I K
]
private def spF82 : List (OrigSpec) := [
  .j35 E Q O G J K, .j35 E Q O G J L, .j44 E R F G I L, .j44 E R F G I Q, .j44 E R F G J L, .j44 E R F J J L, .j44 E R F K I Q, .j44 E R F K J L,
  .j44 E R F M I L, .j44 E R F M J L, .j44 E R F O I K, .j44 E R F O I Q, .j44 E R F O J K, .j44 E R G K I L, .j44 E R G K I Q, .j44 E R G K J L,
  .j44 E R G M I L, .j44 E R G M I Q, .j44 E R G M J L, .j44 E R G O F L, .j44 E R G O I K, .j44 E R G O J K, .j44 E R I K F Q, .j44 E R I Q F L,
  .j44 E R J K F Q, .j44 E R J K I Q, .j44 E R J M F L, .j44 E R J M F Q, .j44 E R J M I L, .j44 E R J M I Q, .j44 E R J M L O, .j44 E R J O F I
]
private def spF83 : List (OrigSpec) := [
  .j44 E R J O I L, .j44 E R K M F L, .j44 E R K M F Q, .j44 E R K M I L, .j44 E R K M I Q, .j44 E R K O I Q, .j44 E R K Q F L, .j44 E R K Q I L,
  .j44 E R M Q I L, .j35 E R F G M Q, .j35 E R F I L M, .j35 E R F I L O, .j35 E R F J M O, .j35 E R G F I K, .j35 E R G F I Q, .j35 E R G F O Q,
  .j35 E R G I L M, .j35 E R G I L O, .j35 E R G I L Q, .j35 E R G J K M, .j35 E R G J K Q, .j35 E R G J L O, .j35 E R G J L Q, .j35 E R G J M O,
  .j35 E R G J M Q, .j35 E R G J O Q, .j35 E R G K L Q, .j35 E R G K O Q, .j35 E R O F J K, .j35 E R O G J K, .j35 E R O G J Q, .j35 E R O G M Q
]
private def spF84 : List (OrigSpec) := [
  .j35 E R O J L Q, .j35 E R O K L Q, .j44 E S G R K L, .j44 E S K R J Q, .j35 E S G K L R, .j35 E S R G M Q, .j44 E T K R M O, .j44 E T M O K L,
  .j44 E T Q R M O, .j44 F L J K I K, .j44 F M G I J K, .j35 F M G G J K, .j44 F O J K I L, .j44 F O J M I K, .j44 F O J M I L, .j44 F O K M I L,
  .j44 F O L M G M, .j35 F O G I K M, .j35 F O G J K M, .j35 F O J I K M, .j35 F O M I J M, .j35 F O M J K M, .j44 F Q G J I L, .j44 F Q G K I L,
  .j44 F Q G K J L, .j44 F Q G M I J, .j44 F Q G M I K, .j44 F Q G M I L, .j44 F Q G M J K, .j44 F Q G M J L, .j44 F Q G M K L, .j44 F Q G O I K
]
private def spF85 : List (OrigSpec) := [
  .j44 F Q G O I L, .j44 F Q G O J K, .j44 F Q G O J L, .j44 F Q G O K L, .j44 F Q J K I L, .j44 F Q J K I O, .j44 F Q J K K L, .j44 F Q J K L O,
  .j44 F Q J M I K, .j44 F Q J M I L, .j44 F Q J M L O, .j44 F Q J O I K, .j44 F Q J O I L, .j44 F Q K M I L, .j44 F Q M O I J, .j44 F Q M O I K,
  .j44 F Q M O I L, .j44 F Q M O J K, .j44 F Q M O J L, .j44 F Q M O K L, .j35 F Q G J K M, .j35 F Q M G J K, .j35 F Q O G J K, .j44 F R G K J L,
  .j44 F R G M I J, .j44 F R G M I L, .j44 F R G M I Q, .j44 F R G M J K, .j44 F R G M J L, .j44 F R G M J Q, .j44 F R G M L Q, .j44 F R G O I K
]
private def spF86 : List (OrigSpec) := [
  .j44 F R G O I L, .j44 F R G O I Q, .j44 F R G O J K, .j44 F R G O J L, .j44 F R G O K L, .j44 F R G O L Q, .j44 F R J K I L, .j44 F R J K I Q,
  .j44 F R J M I K, .j44 F R J M I L, .j44 F R J M I Q, .j44 F R J M L O, .j44 F R J O I K, .j44 F R J O I L, .j44 F R J O L Q, .j44 F R J Q I K,
  .j44 F R J Q I L, .j44 F R K M I Q, .j44 F R M O I K, .j44 F R M O J K, .j44 F R M Q I L, .j44 F R M Q J L, .j35 F R G G M Q, .j35 F R G I J M,
  .j35 F R G I J O, .j35 F R G I K M, .j35 F R G I K O, .j35 F R G I K Q, .j35 F R G I L M, .j35 F R G I L O, .j35 F R G I L Q, .j35 F R G I M O
]
private def spF87 : List (OrigSpec) := [
  .j35 F R G I M Q, .j35 F R G I O Q, .j35 F R G J K M, .j35 F R G J K O, .j35 F R G J K Q, .j35 F R G J L O, .j35 F R G J L Q, .j35 F R G J M O,
  .j35 F R G J M Q, .j35 F R G J O Q, .j35 F R G K L O, .j35 F R G K L Q, .j35 F R G K O Q, .j35 F R G L O Q, .j35 F R G M O Q, .j35 F R J L O Q,
  .j35 F R O G J K, .j35 F R O G K M, .j35 F R O G M O, .j35 F R O G M Q, .j35 F R O J K Q, .j35 F R O J M O, .j35 F R O K L Q, .j44 F S G O J K,
  .j44 F S G O K L, .j44 F S G O L R, .j44 F S G Q J R, .j44 F S G R J L, .j44 F S G R K Q, .j44 F S G R M Q, .j44 F S G R O Q, .j44 F S J M I R
]
private def spF88 : List (OrigSpec) := [
  .j44 F S J M L R, .j44 F S K O L R, .j44 F S K R L Q, .j44 F S M Q J L, .j44 F S M Q K L, .j44 F S M R J L, .j44 F S O R J L, .j44 F S O R J Q,
  .j44 F S O R K Q, .j35 F S G I K M, .j35 F S G I K O, .j35 F S G I K R, .j35 F S G I L R, .j35 F S G I M Q, .j35 F S G I Q R, .j35 F S G J K O,
  .j35 F S G J K R, .j35 F S G J M O, .j35 F S G J M R, .j35 F S G K L R, .j35 F S G K Q R, .j35 F S G M O R, .j35 F S G M Q R, .j35 F S G O Q R,
  .j35 F S O G K R, .j35 F S O G M O, .j35 F S O G M Q, .j35 F S O G M R, .j35 F S O G Q R, .j35 F S O J K M, .j35 F S O J K Q, .j35 F S O J K R
]
private def spF89 : List (OrigSpec) := [
  .j35 F S O K Q R, .j35 F S O M Q R, .j35 F S R G J L, .j35 F S R G M O, .j35 F S R G M Q, .j35 F S R G O Q, .j35 F S R J K Q, .j35 F S R K L Q,
  .j44 F T G M M O, .j44 F T G O Q R, .j44 F T G R M O, .j44 F T G S M O, .j44 F T M O O Q, .j44 F T R S O Q, .j35 F T G I K M, .j35 F T G I M O,
  .j35 F T G J M O, .j35 F T G J M R, .j35 F T G J Q R, .j35 F T G K R S, .j35 F T G L Q R, .j35 F T G M O R, .j35 F T G M O S, .j35 F T G M Q R,
  .j35 F T G M R S, .j35 F T G O R S, .j35 F T O G O S, .j35 F T O G Q R, .j35 F T O G R S, .j35 F T O M Q R, .j35 F T O M Q S, .j35 F T O M R S
]
private def spF90 : List (OrigSpec) := [
  .j35 F T O O Q R, .j35 F T R G M O, .j35 F T R G M Q, .j35 F T R O Q S, .j35 F T S G M O, .j35 F T S M Q R, .j35 F T S O Q R, .j44 G O L M J K,
  .j35 G O J J K M, .j35 G Q O I K M, .j35 G Q O J K M, .j44 G R M Q I L, .j44 G R M Q J K, .j44 G R M Q J L, .j44 G R M Q K L, .j35 G R J M O Q,
  .j35 G R M I L Q, .j35 G R M J K M, .j35 G R M J L Q, .j35 G R M K L Q, .j35 G R M M O Q, .j35 G R O I K M, .j35 G R O I K Q, .j35 G R O I L Q,
  .j35 G R O I M Q, .j35 G R O I O Q, .j35 G R O J K M, .j35 G R O J K Q, .j35 G R O J L Q, .j35 G R O J M O, .j35 G R O J M Q, .j35 G R O J O Q
]
private def spF91 : List (OrigSpec) := [
  .j35 G R O K L Q, .j35 G R Q J K M, .j35 G R Q M O Q, .j44 G S M R J L, .j44 G S M R K Q, .j44 G S Q R J L, .j44 G S Q R K L, .j35 G S M J K R,
  .j35 G S M K L R, .j35 G S O I K M, .j35 G S O I K R, .j35 G S O I M R, .j35 G S O I Q R, .j35 G S O J K M, .j35 G S O J K Q, .j35 G S O J K R,
  .j35 G S O J L Q, .j35 G S O J L R, .j35 G S O J M Q, .j35 G S O J M R, .j35 G S O J Q R, .j35 G S O K L Q, .j35 G S O K L R, .j35 G S O K Q R,
  .j35 G S O M Q R, .j35 G S O O Q R, .j35 G S Q O Q R, .j35 G S R I L Q, .j35 G S R I M O, .j35 G S R J K M, .j35 G S R J K O, .j35 G S R J K Q
]
private def spF92 : List (OrigSpec) := [
  .j35 G S R J K R, .j35 G S R J L Q, .j35 G S R J M O, .j35 G S R J M Q, .j35 G S R J M R, .j35 G S R J O Q, .j35 G S R K L Q, .j35 G S R K O Q,
  .j35 G S R M O Q, .j44 G T Q R M O, .j44 G T Q R R S, .j44 G T R S I L, .j44 G T R S K L, .j44 G T R S K O, .j44 G T R S K Q, .j44 G T R S K R,
  .j44 G T R S M O, .j44 G T R S M R, .j44 G T R S O Q, .j44 G T R S O R, .j44 G T R S O S, .j35 G T K L Q S, .j35 G T M J Q R, .j35 G T O J K M,
  .j35 G T O J M O, .j35 G T O J M R, .j35 G T O J M S, .j35 G T O J Q R, .j35 G T O K Q S, .j35 G T O K R S, .j35 G T O M Q R, .j35 G T O M Q S
]
private def spF93 : List (OrigSpec) := [
  .j35 G T O M R S, .j35 G T Q O R S, .j35 G T R J K M, .j35 G T R J M O, .j35 G T R K Q S, .j35 G T R L Q S, .j35 G T R M O Q, .j35 G T R M O S,
  .j35 G T R M Q S, .j35 G T R O Q S, .j35 G T R O R S, .j35 G T S I L O, .j35 G T S J M O, .j35 G T S J M R, .j35 G T S J M S, .j35 G T S K L R,
  .j35 G T S K O Q, .j35 G T S K Q R, .j35 G T S M O Q, .j35 G T S M O R, .j35 G T S M Q R, .j35 G T S O Q R, .j44 I O J K K M, .j44 I O L M K M,
  .j44 I Q J K L O, .j44 I Q J K M O, .j44 I Q J M L O, .j44 I Q K M L O, .j44 I R J K L O, .j44 I R J K L Q, .j44 I R J M L O, .j44 I R J M L Q
]
private def spF94 : List (OrigSpec) := [
  .j44 I R J M O Q, .j44 I R J O K Q, .j44 I R J O L Q, .j44 I R K M L Q, .j44 I R K M M Q, .j44 I R K M O Q, .j44 I S J M L R, .j44 I S J O L Q,
  .j44 I S K M L R, .j44 I S K M Q R, .j44 I S K O L R, .j44 I S K O Q R, .j44 I S K R L Q, .j44 I S K R O Q, .j44 I S L Q K L, .j44 I S M R O Q,
  .j44 I T K M Q R, .j44 I T K M R S, .j44 I T M O Q R, .j44 I T M O R S, .j44 I T M R Q S, .j44 J Q M O K M, .j44 J R M O K Q, .j44 J R M O L Q,
  .j44 J S M O L Q, .j44 J S M R K Q, .j44 J S M R L Q, .j44 J T M O K M, .j44 J T M O K Q, .j44 J T M O Q R, .j44 J T Q R M O, .j44 K R M O L Q
]
private def spF95 : List (OrigSpec) := [
  .j35 K R M L O Q, .j44 K S M O L Q, .j44 K S M O L R, .j44 K S M O Q R, .j44 K S M Q L O, .j44 K S M Q L R, .j44 K S M R L Q, .j44 K S M R O Q,
  .j44 K S O Q L Q, .j44 K S O R L Q, .j35 K S M L Q R, .j35 K S M O Q R, .j35 K S O L Q R, .j35 K S R L O Q, .j44 K T M O L Q, .j44 K T M O L S,
  .j44 K T M O O R, .j44 K T M O Q R, .j44 K T M O Q S, .j44 K T M O R S, .j44 K T M R Q S, .j44 K T M S L Q, .j44 K T M S Q R, .j44 K T O Q L S,
  .j44 K T O R L Q, .j44 K T O R Q S, .j44 K T O S L Q, .j44 K T O S Q R, .j44 K T Q R L S, .j44 K T Q R O Q, .j44 K T Q R R S, .j44 K T Q S L O
]
private def spF96 : List (OrigSpec) := [
  .j44 K T Q S L R, .j44 K T R S L O, .j44 K T R S L Q, .j44 K T R S O Q, .j35 K T M L Q S, .j35 K T M L R S, .j44 L S M O Q R, .j44 L S M R O Q,
  .j44 L T M O Q R, .j44 L T M O Q S, .j44 L T M O R S, .j44 L T M R Q S, .j44 L T Q R R S, .j44 L T R S O R, .j44 M T R S O Q, .j44 O T R S Q R
]

private def origSpecsF : SpecTree := .node (.node (.node (.node (.node (.node (.leaf spF0) (.node (.leaf spF1) (.leaf spF2))) (.node (.leaf spF3) (.node (.leaf spF4) (.leaf spF5)))) (.node (.node (.leaf spF6) (.node (.leaf spF7) (.leaf spF8))) (.node (.leaf spF9) (.node (.leaf spF10) (.leaf spF11))))) (.node (.node (.node (.leaf spF12) (.node (.leaf spF13) (.leaf spF14))) (.node (.leaf spF15) (.node (.leaf spF16) (.leaf spF17)))) (.node (.node (.leaf spF18) (.node (.leaf spF19) (.leaf spF20))) (.node (.leaf spF21) (.node (.leaf spF22) (.leaf spF23)))))) (.node (.node (.node (.node (.leaf spF24) (.node (.leaf spF25) (.leaf spF26))) (.node (.leaf spF27) (.node (.leaf spF28) (.leaf spF29)))) (.node (.node (.leaf spF30) (.node (.leaf spF31) (.leaf spF32))) (.node (.leaf spF33) (.node (.leaf spF34) (.leaf spF35))))) (.node (.node (.node (.leaf spF36) (.node (.leaf spF37) (.leaf spF38))) (.node (.leaf spF39) (.node (.leaf spF40) (.leaf spF41)))) (.node (.node (.leaf spF42) (.node (.leaf spF43) (.leaf spF44))) (.node (.leaf spF45) (.node (.leaf spF46) (.leaf spF47))))))) (.node (.node (.node (.node (.node (.leaf spF48) (.node (.leaf spF49) (.leaf spF50))) (.node (.leaf spF51) (.node (.leaf spF52) (.leaf spF53)))) (.node (.node (.leaf spF54) (.node (.leaf spF55) (.leaf spF56))) (.node (.leaf spF57) (.node (.leaf spF58) (.leaf spF59))))) (.node (.node (.node (.leaf spF60) (.node (.leaf spF61) (.leaf spF62))) (.node (.leaf spF63) (.node (.leaf spF64) (.leaf spF65)))) (.node (.node (.leaf spF66) (.node (.leaf spF67) (.leaf spF68))) (.node (.leaf spF69) (.node (.leaf spF70) (.leaf spF71)))))) (.node (.node (.node (.node (.leaf spF72) (.node (.leaf spF73) (.leaf spF74))) (.node (.leaf spF75) (.node (.leaf spF76) (.leaf spF77)))) (.node (.node (.leaf spF78) (.node (.leaf spF79) (.leaf spF80))) (.node (.leaf spF81) (.node (.leaf spF82) (.leaf spF83))))) (.node (.node (.node (.leaf spF84) (.node (.leaf spF85) (.leaf spF86))) (.node (.leaf spF87) (.node (.leaf spF88) (.leaf spF89)))) (.node (.node (.leaf spF90) (.node (.leaf spF91) (.leaf spF92))) (.node (.node (.leaf spF93) (.leaf spF94)) (.node (.leaf spF95) (.leaf spF96)))))))

private def rsF0 : List (List Lit × List Cid) := [
  ([P M O S,P I L Q,N M O Q,P O S T],[a1,a0,a2,a4,a3,a5,d1,b6,b2,g M Q,h E J,d5,h S E,l2,g I R,f1,l E R]), ([P A B E,N E F I,N A D G,N G M Q,P I L Q,P I J M,P M O T,P D F M,P D M O,N A D E],[a8,a5,a A Q,f E I,a G Q,f8,g J K,d T T,l M J,h G B,d L Q]),
  ([P I J M,N E I L,P M Q R,P Q R T,P M O T,P I L Q,N E G M],[a1,a0,a8,a3,a5,b6,a7,f1,j S L,f I E,i K F,l2,i0,d9,f R R,g M S,t6,n B R,d6,i A E,f E I,f T E,c T G,a Q B,j B R,j B Q,d T Q,d E B,h F S]), ([N A B D,P A E I,P M O T,P E L Q,N J M Q,P J M O],[a1,a0,a3,b6,d0,h G F,i T S,f S T]),
  ([P D F M,N D J M,N A G J,P A B D,P I L Q,N J M Q,N D F I],[a S B,a S D,h J D,l O G,l9]), ([P B D F,P A B D,P M O T,N J M Q,P D F G,P J M O],[a2,a4,f B D,b2,m E Q,f O F,d S G,h J D]),
  ([P B E I,P J M O,N J M Q,P I L Q,P M O T,P E L Q,P F I K,P I K M,P D E I],[a1,a0,a2,a4,a5,a9,b6,b2,b3,g M D,g T J,l3,g3,f R R,i8,i L G,x1,n B T,n D B,l9,h R A,l O G,g K R]), ([N E M O,P M O T,P I L Q,P E L Q,P M Q R,P Q R T,P J L Q,P F L Q],[a1,a0,a2,a4,a3,a5,a9,a7,b2,n0,a6,b G B,b3,m2,h E L,h F J,b G D,h E R,c8,l E O,l E R,d F Q,f1,n B S,d5,b J B,g M D,d O A,e8,h7,n D D,d6,h8,h I D,i8,d9]),
  ([P D G M,N B E I,P M O T,P J M O,P J L Q,P I L Q,P E M O,P M Q R,P Q R T],[a2,a4,a3,a5,g M S,b2,d9,g M D,g R Q,h E L,j6,a D L,g F Q,z2,l D B,d6,d B R,h I D,g I E,u0]), ([N B E I,P A B D,P Q R T,P I L Q,P M O T,P J M O,P M Q R,P J L Q,P E M O],[a1,a0,a2,a4,a3,a5,n D F,a9,d1,a7,b2,n0,a F M,a6,b3,g R Q,h E L,g S R,m0,h8,j6,c8,g F Q,i8,f1,z2,l E E,h A B,g I E,i J J,o1,h Q T,n D B,g8,i L G,u1,l9,d7,l O G,l O Q,m E Q,g F A,f G O,l B D,t7,g L F,g2,h S L]),
  ([P A B D,P J M O,P I L Q,P M O T,P E L Q,P F L Q,P Q R T,P M Q R,P J L Q],[a1,a0,a2,a4,a3,n D E,a9,d1,e7,b6,a7,b2,n0,a6,n D G,b3,f O F,g D A,h E L,g S R,a J L,o3,h J G,c8,g A M,a F O,l E B,n D D,d A A,h7,h R O]), ([P J M O,P M O T,P E L Q,P I L Q,P F L Q,P Q R T,P M Q R,P J L Q],[a1,a0,a2,a4,a3,a5,n D E,d2,a9,b2,n0,a6,h4,b3,g M D,h E L,g S R,c T I,n B T,c8,f R R,x1,i8]),
  ([N A B D,P I L Q,P M Q R,P Q R T,P M O T,P I J M],[a1,a0,a3,a5,d F F,c S O,h4,h K A,g F Q,f T E,n B S,j B O]), ([P D E I,P I L Q,P M Q R,P Q R T,P M O T,P I J M,N A D E,N B D M],[a1,a0,a8,a5,b6,a7,i K F,l2,i A I,a G Q,g M S,f8,g J K,j2,l M J,y1,h F T,g F Q,z2,n B S]),
  ([N D E G,N A D E,N B F I,N E M Q,P I L Q],[a8,d B J,u3,l F G,n6,o9,y1,h F T]), ([P M O T,N M O R,N Q R S,P Q R T],[a1,a0,b0,a2,a4,a3,a5,a9,d1,e7,a7,c2,e K O,n0,a6,h3,j4,e G Q,e L D,e5,m3,c L K,e T L,n D E,n D J,d5,h S E,v2,a Q A,f I K,g I T,a O T,f E I,i A I,n D L,n D M,u5,g F Q,j S L,z2,d B D,g M S,h A B,i K O,i J I,b E R,l O Q,g F A,l B D,g L F,m F E,h S K,f B D])
]
private def rsF1 : List (List Lit × List Cid) := [
  ([N D G M,P I K M,P A B D,P M Q R,P Q R T,P E I L,P I L Q,P D I K,P I J M,P I J Q],[a1,a0,a3,a5,b B E,d1,b6,a7,a6,i S O,h T D,h F J,g S E,h A B,m M M,l O M,j S L,i J I,f D J,d7,i Q J,l B A,g L F,m F E,h S K,f B D]), ([N J M O,P D E G,P Q R T,N Q R S,P A B D,P E I L,P D I K,N M O T],[a1,a0,a8,b0,a2,a4,a3,a5,e O K,m S L,a9,d1,b6,a7,u4,n B F,m S J,a6,c D R,e Q D,h S E,m3,c L R,h F J,c E D,e M I,c K B,c I K,e S T,m T O,g I T,n D Q,e O F,l F D,g M S,d7,l B R,l M G,i O Q,g D K,g L J,l A J,l Q D,d T R,m J B,g J S,m F J,f8,f B Q]),
  ([P B D F,P F M O,P I L Q,P M Q R,P Q R T,P D E M,P D F O,P A B D,P E I L],[f B J,f B Q,a L R,m F L,l B D]), ([P I J M,P D E M,N Q R S,P Q R T,N M O T,P D F O,P A B D,P E I L,N G M Q,P J M O],[a1,a0,a8,b0,a2,a4,a3,a5,t5,a9,a7,u4,n B F,b2,g K A,g Q J,l M A,m3,f9,d7,n D S,f8,l9,g J D,l M J,g D K,d T R,l A L,g J S,m J B,m J D,e O F,d T S,m T O,g J F]),
  ([P F G M,N B D F,N M O T,P Q R T,P J M O,N B F I,N Q R S,P J Q R,N E G Q,N A D E,P E F G,N F G J],[a1,a0,b0,a4,a5,b K Q,d I K,a9,n B F,g D K,f I M,b3,m3,d B D,d B E,g8,l F B,g R B,d8,y1,d D F,e R D,f F M,m T R,n9,g K G]), ([N B D F,N A D E,P E I L,P Q R T,N M O T,N B F I,N Q R S,N G M Q,P J M O,P J Q R,N E G Q,N F G J,P G Q R],[a1,a0,b0,a2,a4,d I K,a9,n B F,g J S,b3,e L D,e5,m3,g8,l A L,n E A,l M I,l M J,l M L,e R D,b E R,y1,d J B,h D T,m T R,l D M,g K G,g G O,n9,h G Q]),
  ([P D G M,P J M O,P A B D,P E I L,N M O T,N Q R S,P Q R T,P D E G],[a1,a0,b0,a2,a4,a3,a5,a M E,a7,e G J,n B F,g F G,a6,n1,b I F,m3,g5,a M T,l B K,t9,f A I,g M S,g O I,z2,f G R,i O Q,n D T,c E M,e Q D,b T O,g M G,g T L,m M D,m M J,b T M,m9,j R M,g G D,n E B,a G A,f B Q,i I E,b M L]), ([P E G M,P D E G,N D G M],[a M G,a M F]),
  ([P B D F,P G O T,P I L Q,P M Q R,P Q R T,P A B D,P E I L,P D F G,N A G M],[a3,f B D,h L B,g1,m F E,l B D,a L R,a L S]), ([P D E F,N D E J,P E F G,P A B E,P M Q R,P Q R T,N B D F,N D E M,P G O T],[a1,a0,a4,a3,a L E,a L Q,g D O,a9,d1,d I D,a6,d J A,d J M,b3,g S R,y0,m F E,c8,f G O,h S F,t7,g2]),
  ([N D E M,P D E G,P G O T,N E G M,P E F G,P M Q R,P Q R T,N B D F,P E J M],[a1,a0,b0,a4,a3,a O G,a9,a7,d I D,h S A,h S G,a6,d G M,b3,h Q T,d B B,g S R,g8,a B S,t4,n E G,d7,i9,u1,j S O,j S Q,c8,y1,n9,l A G,h G Q,f G T]), ([P A D E,P E F L,P F L Q,P Q R T,P D E M,P E M O,P D E G,P G O T],[a3,h Q G,f G T,a6,l D F,f Q B]),
  ([N F I K,N A D E,P G O T,P E J M,P J M O,N D G J,P A B D],[a1,a0,a9,a7,b3,d E T,g8,h G S,m9,i Q O,f D J]), ([N D E F,N D G J,P I L Q,P E I L,P A B D,P Q R T,N Q R S,N E G M,P J M O,P F L Q,P D E G],[a1,a0,b0,a2,a4,a3,z2,a K Q,a7,b2,g1,d7,i9,d F Q,a6,j S Q,z7,n9,t9,t4,l E O,f A I,j S O,c B D,g M S,h E L,m M M,l9,c B B,l E B,g G D,n E I,a O F,n E J,f E A,n E K,e2,i L G,d8,c8,e R D,i R E,g O Q,f D J,l D M,m9,g G O,y1,h G Q]),
  ([P D E G,N D E I,P Q R T,N Q R S,N M O T],[a1,a0,b0,a2,a4,a3,a5,a9,d1,n2,e R L,n B F,b2,a F Q,h4,f1,a6,b3,e L D,m3,h F J,m0,t9,l E R,n D R,f A I,n E D,h E L,a T I,n E E,l E E,z2,n E L,f O S,h A B,m M M,i K O,j S E,b E R,a K M,g D O,l O G,l O Q,n E F,z6,g E J,n E I,f Q B,g O D,d4,h Q G,i Q J,i Q O,y0,l B D,t7,c8,g L F,g2,h S L]), ([N D E G,N M O T,P Q R T,N Q R S],[a1,a0,a2,a4,a3,d1,e L L,b2,y5,j6,b S J,g R G,g R I,m T R,e T L,o6,w7,g R F,b T B,q3,g R R,g I T,e Q D,h S E,c E M])
]
private def rsF2 : List (List Lit × List Cid) := [
  ([N D E F,P A B D,P G O T,N A D E,P G J Q,P Q R T,N Q R S,P F K Q,N E G M,P I K M,P D E I],[a1,a0,b0,a2,a4,a3,a5,d B D,j3,a7,b2,a6,u1,l B O,j S L,h F J,t9,d5,f A I,g M S,h E L,a T I,l E A,n E K]), ([P E I K,N E G M,P Q R T,P I K Q,P M Q R,P D E I,P I K M],[l B S,i8,g M S]),
  ([P J M O,P A B D,P Q R T,P B E I,P J K Q,P I K Q,P G O T,P D E I,P D E F,P G J Q,N Q R S,P D J M],[a1,a0,b0,a2,a3,f E A,a9,e7,b6,a7,h D T,a6,e2,b3,a M O,b B G,g A J,e G D,g O S,a O B,t9,f A I,g O I,g Q A,c E M,e Q D,g M G,g T L,l3,e8,g3,f D J,h7,l O F,i R A,h R A,i R K,f B D,m E S]), ([N J M O,P A E I,N Q R S,P Q R T,N M O T],[a1,a0,e O K,m S L,n E O,b6,e Q D,n E M,f L L,h K R,j B M,e S T,f K O]),
  ([P A B D,P J M O,P J K Q,P I K Q,P G O T,P D E I,P Q R T,P G J Q,N Q R S,P D J M,N A D E,P F K Q,N E G M,P I K M],[a1,a0,b0,a3,n E Q,a9,a6,n E S,b3,g O S,h8,t9,n E R,f A I]), ([N E G M,P G O T,P I K Q,P Q R T,P J K Q,P G J Q,N Q R S,N A D E,P F K Q,P I K M,N M O T,P E K Q],[a1,a0,b0,a2,a4,a3,a5,d B L,a9,b6,a7,q6,b2,a6,n E M,b3,b S L,h F J,t9,f A I,h B S,h E L,n E R,b I B,x1,b I A,n E T,d B S,f L K,i T R,c E M,n F A,e Q D,e0,h G F,g M G,g T L,f T B,i E I,e8,g3,a T L,g D I,h7,j B I,i3,c T D,f Q O]),
  ([P J M O,P D F G,N G M Q,P I K Q,P Q R T,P D G M,P D E I,P E J M,P E K Q,P E L Q,P G J Q,N Q R S],[a1,a0,a3,a5,b T J,a9,e7,b6,a7,a6,b3,a M O,g G F,c E Q,e Q D,b T O,g I I,g M G,b T M,b I S,b J A,d E L,h0,b I K,h O K,f F D,f K R,d A J,j D F,a J M,l3,n1,f S G,e0,e8,h7,j B I,l M I,c T D,f Q J]), ([P E G M,P I K Q,N Q R S,N M O T,P Q R T,P E K Q,P G J Q,P J K Q],[a1,a0,b0,a2,a4,a3,a5,n E O,c I I,d1,b6,a7,b2,a6,b G D,a M G,g F L,i O Q,n E E,n E M,b J F,b F R,b G B,t9,g L J,f A I,l Q D,g F R,g I T,g3,a Q K,n F D,g L F,m S L,e Q D,i E T,j D E,l B A,l F D,l O M,f K R,f T G,h M T,i D K,z0]),
  ([N K M O,N A D E,P Q R T,N Q R S,N M O T],[a1,a0,a2,a3,a5,e Q L,m T R,b6,a6,e G D,e K J,o6,w7,e R D,h F J,b T B,c L K,n F E,e T L,n F B,m M J,m M M,e Q D,l B R]), ([P I K Q,N A D E,N Q R S,P Q R T,N M O T],[a1,a0,b0,a2,a4,n E O,n F F,b6,e L L,q6,b2,n E M,c I M,h D B,b S O,h B O,b S J,c I K,t9,b S M,e G D,e K J,w7,g G F,f A I,b T B,h B S,n F E,c E M,c F M,e Q D,n F B,m M J]),
  ([P I K M,P G O T,P K M O,P F I K,P D E I],[a1,a0,a2,a4,g K B,l L R,g G I,a9,b6,l5,g S S,b3,g3,h8,a Q T,f Q O,l3,a Q S,c T D,f D J]), ([P F G O,P A B E,P B E J,P K M O,N E G J,P D F G,P G O T,P D E F],[a0,a4,f I R,g D O,h G T,b E A,g K G,d4]),
  ([P A B D,N F I L,P Q R T,N Q R S,N J K Q,N M O T,P K M O,P D F J,P G O T],[a1,a0,b0,a2,a4,n E O,c E D,d S S,e D Q,b5,n B F,l4,f M Q,g K G,l5,n E M,e L D,c E O,h J D,d4,a M O,l0,l9,g G O,l D M,d B G,e8,d L Q,e A M,v3,f D J,i Q T,i R E,m R S,i T O,e A Q]), ([N F J K,P G O T,N J K Q,P Q R T,N Q R S,N M O T,P K M O],[a1,b0,a2,a4,a3,d S E,e B A,b5,n B F,l5,e G Q,m3,l O A,n F K,e0,d0,e8,i T L,d E B,f S M,h G E]),
  ([P G O T,P K M O,N J K Q,P Q R T,N Q R S,N M O T],[a1,a0,b0,a2,a4,n E O,n F L,d S S,e D Q,n B F,g S S,n E M,g K G,y0,m3,a M O,g3,g G O,f I R,f Q O,h0,l D Q,h R A,h G T,d6]), ([N A D E,N M O T,P R S T,P Q R T],[a1,a0,b0,a2,a4,a3,a9,e7,b6,a7,n B F,a6,b3,o5,e G Q,e L D,m3,n E O,n F F,n F G,n E M,l5,g S S,c D T,e R D,a M O,g3,e Q D,h D T,g G O,n F M,l D M,m M E,m M J,d B G,i S D,i S E,l M D,e8,i S B,e F A,d0,h7,e D F,m R Q,m E G,g K B,f A T,l9])
]
private def rsF3 : List (List Lit × List Cid) := [
  ([N M O T,P Q R T,P R S T],[a1,a0,a2,a4,a3,n F O,b6,b2,a6,f9,o5,n E O,f G Q,n E M,f I F,l0,e Q D,f M Q,f O J,m T R,b T B,e D G]), ([P Q R T,P R S T],[a1,a0,b0,a2,a4,a3,a5,n F Q,a9,d1,e7,b6,a7,c2,b2,a6,n0,c S B,h F J,o5,b T R,c S A,e K M,n D O,h F E,g M O,g S D,g T S,h E I,g9,e M E,e J Q,d5,h D Q,h S E,i J I,l2,j S L,m T G,g I Q,h4,f1,d7,e O A,l E R,i K L,i K O,m3,d4,t2,h B D,j9,m F A,d J B,f B D]),
  ([P L Q S,P D G M,P R S T,P I K M,P B I K,P A B D,N M R S,N K M O],[a1,a0,a5,c2,m S R,z1,j R F,i G D,x4]), ([P D G M,P B I K,N F G O,N I L Q,P R S T,P I K M,P F J L,P A B D,N K M O,P G M R],[a1,a0,a3,a5,g O A,a9,a6,i0,n F S,g5,e O A,m6,e T G,l M S,g O E]),
  ([N L Q S,P B E F,P E F G,P K Q S,P F J L,P L Q R,N F G K,N I L Q],[a1,a0,m6,a9,e O A,l M F,l T D,m O A,f T L]), ([P J L Q,P L Q S,P R S T,P A F G,P G J L,P F J L,P L Q R],[m K R,l T D,f M K]),
  ([P F G R,N E F K,P E I O,P K Q S,P A B D,P B D G,N B D F,P G M T,P L Q T,P L Q S,N F G L,P M O S,P I K M,P E F G,P B E F,P A F G,P R S T],[a1,a0,a2,a4,a5,b E K,f T K,f T L,i F M,c2,q7,g A A,m M S,m O E,x4,b T R,m E E,n B A,n A I,q9,m K M,j R D,e M E,l A S,m L E,e S K]), ([N A B E,P E F G,P F J L,P R S T,P F J K,P F I K,P E I O,P K Q S,P A B D,N B D F,P G M T,N F G L,P E I L,P A F G,N K M O,N F G K,N I L Q,P D E F,P F K M,P I J M,N F G O,P G M R,N B E I,N E F I],[a1,a0,a3,a5,c4,b K K,a B R,z0,c D R,a9,d1,f4,c2,a6,q4,d B A,b3,h3,n G A,a K I,g9,m S R,n G B,n F T,m T G,e O B,h T D,i K M,n G D,l S G,l S T,x9,e M E,e M Q,l T K,l T B,j T B,e R R]),
  ([N F G R,P L Q S,P E I L,P D E F,P F K M,P F J L,P D F M,P R S T,P G M R,N O R S,P F J K,P I K M,P F I K],[a1,a0,a3,l S G,a9,f4,c2,a6,z1,m T G,x9,g O A,l S T,e M Q,i K M,e M E,l T B,l T K,e R R,j T B]), ([P L Q S,P D F M,P D E F,P F K M,P R S T,P E F G,P A B E,P A F G,N F G M,P E I L,P F J L,P G M R,N O R S,P F J K,P I K M,P F I K],[a1,a0,n G F,c2,b E K,b M B,f E R,g F F,g L G,m E E,z1,d L S,g E R]),
  ([P I J M,N F G O,P K Q S,P F J L,N I L Q,P F K M,P R S T,N F G M,P E I L,P G M R,P F J K,P F I K,P E I O,P A B D,N B D F,P G M T,N K M O,P D E F,N B E I,N E F I],[a1,a0,b0,a5,c4,b L I,c D R,d M F,a9,d F F,d1,c2,c A F,q4,j S B,h K O,h S K,b L M,h3,n G E,g9,n G G,e O A,m6,l M F,l T D,m O A,g D S]), ([N L Q S,N F G O,P E I L,N F G M,P D E F,P D F G,P R S T,P K Q S,P F J L,N I L Q],[a1,a0,a2,a4,a3,a5,c4,c L F,m6,b Q J,a9,f4,b2,a6,q4,m R M,y0,e O A,f9,b I B,l M L,l T D,b L J,b T S,m O A,g D S,d T S,o1,j T A,h E T,c8,z3,h F K]),
  ([P F G R,P M Q S,P E I O,P A B D,P R S T,P K Q S,N B D F,P D E F,P F K M,N I J M,N F G L,N F G K,P L Q S,P M O S,P D F G],[a1,a0,a2,a4,a5,g J T,c2,b2,c A R,m L D,m K S,c B J,b L G,d T S,d5,z1,q9,g D S,c A K,i6,g E R,m O F,d L S,e S K,i F M,l A S,x4,j R D]), ([N F G O,N I L Q,P D E F,P F K M,P F J L,P G M R,P R S T,N B D F,P F J K,P E I O,P A B D,P K Q S,P D F G,N K M O,N F G M,P E I L,N J M Q,P F I K,P G M T,N B E I,N E F I],[a1,a0,b0,a4,a3,a5,c4,b L I,n G J,n G I,a9,f4,c2,a6,c A F,q4,v7,m S R,b L M,h3,n G K,g9,l S S,c1,m T G,x9,z1,q9,l S T,e M Q,g O A,e M E,l T B,i K M,g K T,e R R,j T B]),
  ([N I L Q,P F K M,P E I L,P D E F,P D F G,N F G M,P F J L,P G M R,P R S T,N B D F,P F J K,P E I O,P A B D,P K Q S,N K M O,N J M Q,P F I K,P G M T,N B E I,N E F I],[a1,a0,a3,c4,n G L,a9,c2,a6,q4,b3,g J O,h3,b I B,c A M,g D L,d T T,o1,c A J,c8]), ([P L Q S,P I L Q,P R S T,P F I L,P D F G,P G I L,N L R S],[m K J,c Q E,g J T,l S M])
]
private def rsF4 : List (List Lit × List Cid) := [
  ([N M O Q,P M Q S,P R S T,P A B D,P E F G,P F G R,P E I L,P I L Q,P M O T,P D E F,N B D F,P F J L,P J L Q],[a1,a0,a2,a4,g D S,l O S,d1,b2,g F A,m M T,l B D,d5,h S K,h T L,j R E,i F M,x4]), ([P F G R,P E F G,P R S T,P A B D,P K Q S,N B D F,P E I L,P I L Q,P D E F,P F K M,P M O T,P F J L,P J L Q,P D F G],[a1,a0,a2,a4,a3,a5,g Q I,f G L,g D S,d1,f4,a6,g D K,m K L,z9,l M L,c M F,l D Q,m O F,n G Q,g5,i6,i K M,i1,f A M,l A R,t7,c O S,g S K,h B G,c O R,d A T,q9,i G F,j R D,x4]),
  ([P M O Q,P I L Q,P E I L,P D E F,P A B D,N B D F,P F J K,N F G R,P K Q T,P K Q S,P I L O,P E J K,P F K M,P R S T,P M Q R],[a1,a0,a8,a4,a3,a5,c Q L,a9,d1,l L I,a6,g9,b3,o8,g5,h B R,l T M,i K M,i1,j T F,j T B,l A R,h L M,l T K,m A K,m B F,t7,e M E,g2,l S T,e R B,c F J,i B S,h T E,v4,j I F,j J T,l B I]), ([P I J M,N D G M,P G R T,P F M Q,P M Q R,P A B D,N B D F],[a1,a0,d1,h S K,h T D,j J S,v8]),
  ([N D G M,P G R T,P A B D,P F M Q,P M Q R,N B D F,P E F G,P D E F,P M O T,P F J M,P E M O,N M O Q,P E J M,N E G R,P E J K],[a1,a0,a4,n G T,g D S,l K F,a9,d1,g S M,i1,d5,v7,b3,c8,m E Q,m A L,f G O,t7,g2,h S L,h T E,j J S,v4]), ([N D F J,P D E F,P R S T,P M O T,N B D F,P A B D,P E I L,P F I O,P D F G,N J K Q,P E I O,P F I K,N B E I,N E F I],[a1,a0,a2,a4,a3,a5,c4,d J A,d J B,d J D,d J F,a K L,a Q E,b O A,c E D,d F G,d Q K,v5,e M L,a9,l4,c I Q,n0,a6,j0,g J K,b Q L,g F Q,b O B,e Q E,b3,c E O,e T A,c A S,l Q L,n G M,c E I,c G M,z2,l D Q,l E E,l E K,c J R,j S E,g D O,n G R,l Q T,l S R,c G Q,n G S,c8,l E R,l O Q,g F A,m E I,b F J,l B D,c D L,l A R,g D T,m A K,m B G,g G E,c M F,n I A,i0,d9,j R G,y6,u8,x4,e T J,g2,i F Q,l K E,h T M,d5,h G B,h K F]),
  ([P I L Q,P M O R,P E F G,P I J M,P A B D,P R S T,P M O T,P D E F,P D G M,P M Q S,P F I L,N M O Q,P E I L,N E G M],[a1,a0,a5,l O Q,l E R,z2,d F F,d1,f J Q,g E S,j R G,h T L,x4,h G B,i F Q,h K F]), ([P K O R,N A D G,N E F I,N B D G,P D E J,P J K O,P D F J],[a0,a2,g G R,g K K,g L Q,h0,d4,h I D,v3,z0]),
  ([P M O R,P I J M,P E F G,P A B D,P R S T,P M O T,P D E F,P D G M,P F I L,N M O Q,P E I L,N E G M,N L M Q,P K Q S,N K O R],[a1,a0,a5,c R B,c2,g M M,g M O,m T G,n A G,c R K,m6,n I D]), ([N M O R,P D G O,P F I L,P G Q R,N F G O,P R S T,N K M O],[a1,a0,c4,e T J,c2,d3,y6,h3,c B O,m3,z6]),
  ([P D G M,N M O Q,N J M Q,P E I L,P K Q S,P E F G,P A B D,P R S T,P M O T,P D E F,P F I L,N E G M,N L M Q,N E F I,P J K O,P D F J],[a1,a0,a2,a4,a5,c4,a L E,c2,n0,i0,j0,n1,d9,m L G,c A S,n I E,g D O,n I G,g M M,g M O,n I F,m T G,n A G,d5,m6,g I B,l E E]), ([N M O Q,P D E F,P A B D,P M O T,N B D F,P R S T,N J K Q,P E I L,P D F J,P F I L,N E G M,N E F I,N F G M],[a1,a0,b0,a2,a4,a3,c4,a L E,v5,c2,t9,t4,b2,l4,c I Q,n0,d3,j S E,c L I,e F T,e K D,e M E,n I I,a T I,i K M,i1,j9,e B J,l D Q,l D S,d4,l O D,m3,v1,i K L,q9,d L S,h3,e J Q,v3,c K G,h E I,m M T,h E O,v8,j I R,j J L,z1,n A G,m6]),
  ([N L Q S,P B D G,N B D F,P D E F,N F J M,N I L O,P A B D,N J K Q,P M O Q,N I L Q],[a1,a0,a2,a4,a3,a5,m6,f4,b Q M,b2,l4,a6,c A K,n1,h F K,f9,e K A,i2,z3,a T S,m O F,m3,h E T,l O E,v8,i I Q,d J I,t2,j J Q]), ([P Q S T,P L Q S,N B D F,N J M Q,N F J M,N I L O,P D E F,P A B D,P B D G,P M O Q,P G L Q],[a1,a0,b0,a2,a4,a3,a5,m M B,m O B,f4,c2,a6,h F K,f D B,v8,h F B,z3,i I Q,l O I,x9,e B O,d J I,h D L,j J O,n B J]),
  ([P K M R,P L Q S,N J M O,N B D F,P D E F,N D G R,N B G R,P O Q S,N K M O,P R S T,P D F K],[a1,a0,a2,a4,j J K,f4,c J A,j K L,e B G,c I S,h E B,e2,i I T,j I D,m T L,i G I,m A S,e B Q,d J J,i O F]), ([P B D G,N E F I,P D E F,N B D F,N F J M,P R S T,N K M O,P D F K,P M O Q,N I O Q,N I L O,P A B D,N J K Q,N I L Q],[a1,a0,a2,a4,a3,a5,d J D,a B G,n I K,f4,c2,b2,c I F,l4,a6,c A K,n1,a L E,b T G,c K A,j4,o8,i L B,c A G,g9,n I L,e R R,e S K,i6,v4,f G E,n I M,x9,z1,e F O,h E O,j K Q,l R J,d J I,e B Q,a L O,i I T,j I T,f D S,h L R,d O B,f3,h J R,z0])
]
private def rsF5 : List (List Lit × List Cid) := [
  ([P D E F,N B D F,P R S T,N J K Q,P M O T,P D F G,N D E I],[a1,a0,a2,a4,a3,a5,c4,a K L,a K R,a L B,f4,c2,b2,c I F,l4,n0,a F Q,h4,f1,d G K,a6,g J K,g F Q,d I M,l9,n5,f9,e T A,a F O,n I B,a L E,n I J,c K A,c Q L,o8,g D D,g5,g9,a K E,a T I,a T S,i1,j9,h0,l D Q,l D R,d4,l O D,i K L,q9,l L M,e R R,n I O,a I B,d K F,v3,x2,h T I,e2,d L J,h E T,z0,d L S,h L R,d R E,z3,h I D,i K M,i6,f K F,j K L,j K Q,e K I,h J R,g Q B,d O B,l I M]), ([N B D G,N E G R,P J L O,N D G M,N O R S,P E F I,N J M O,N I L Q,P B F J],[a1,a0,a2,a4,a3,d K I,e S S,a7,h2,c A M,m9,b G I,d O Q,j R T,l A B,i1,e R R,d G O,l K B]),
  ([N I L O,N D G M,N E G R,P E F I,N O R S,N L O Q],[a1,a0,a4,a3,e R R,e J B,a9,j R T,e M Q,i1,l K B,d G O]), ([P L Q S,N K M R,P A B D,P E F I,N K M O,P R S T,N B D I,P E F J,P E I L],[a1,a0,a2,a4,a3,a5,c4,b E M,a9,a7,f4,c2,b2,a6,d3,m S R,z1,x9,c Q I,c A R,h E O,e M Q,h3,c B J,c A O,c K G,g9,c A M,f O T,g O A,g S F,m T G,d G D,j S L,j S Q,g G E,m Q O,n9,b G I,l K I,n I S,d L A,n I R,v1,j T R,l A B,l J R,i O I,v4,h L O,d F B,e L A,h L D,h G S,e2,i1,j K M,j T I]),
  ([P B D G,P E K M,P R S T,N K M R,P E F I,N J K Q,P E I L,N B D F,N L Q S,P I L M,P E F J,P M O T,P A B D],[a1,a0,a2,a4,a3,a5,a B G,b5,a9,l4,n0,a F K,a6,j0,n1,f F R,f G A,b3,g A G,c A S,h R O,j S L,j S O,j S Q,f D J,v7,l9,e J G,d F D,n9,z2,l D Q,c B F,i B G,i1,a F R,h Q T,e2,y1,g8,a B Q,a D D,h G Q,i L G,i Q S,c8,e Q J,e Q Q,o8,g9,c B J,h L L,h L O,e R B,v4,f F A,d I A,j K M,l K J,d R D]), ([N F I L,P E J K,P R S T,P E K M,P G M S,N K M R,N K M O,N D G M,N B D F,N B F I],[a1,a0,a2,a4,a3,a5,l9,y1,d O K,a9,i1,h2,a6,a R G,b3,a F T,j9,g8,e2,d F D,n9,i L G,a D D,h G Q,h I E,c F L,c8,e Q J,e Q Q,o8,g R T,g9,c B J,h L L,h L O,d G D,e R B,f K F,d I A,f I A,j K M,l K J,d R D]),
  ([N D G M,P I L M,P E F J,P E F I,P M O T,P R S T,P E K M,N K M R,N B D F,N J K Q,P E I L,N L Q S,N B D G],[a1,a2,a4,a3,a5,d K J,h T F,d Q K,b5,l4,n0,h2,a6,d Q S,h T D,m9,l D Q,n J B,j S O,l O G,g R T,g R A,d5]), ([P I L Q,P B F M,P A B D,P R S T,P D E O,P D G M,P M Q S,P E G J,P J Q R,P F I L,N F G M,N F G J],[a2,a4,a3,a5,l M J,l M D,g R G,a6,j R G,l K M,g5,x4,g J B,l O Q,e T J,i F S]),
  ([P F I L,P D G M,N L Q S,P A B D,P R S T,P K Q S,P J Q R,N F G M,N F G J,P M O T,P J K O,P E F I,P I L O],[a1,a0,b0,a2,a4,a3,a5,c4,l A I,a9,d F F,d1,c G L,b2,n0,a6,i0,d3,b3,e O A,j S O,g5,t6,b O K,g F Q,c8,j6,g Q M,g R K,g R Q,c M F,d5,h S E,h T S,a O S,f I K,h F T,h K G,n J E,m3,m6,m S E,n A G,g I Q]), ([N D E G,N F I L,P M O T,P E M O,N B D M,N F G M,N M O Q],[a1,a0,a2,a4,a3,d1,a7,b2,j6,g R Q,d5,h S E,h T S,i A I,f I K,y1,h F T]),
  ([P I L O,N L Q S,P M O T,P E F I,N F G M,P E I L,P A B D,P R S T,N F G J,P E F J,N K M R,N B D F,N J K Q],[a1,b0,a2,a4,a3,a5,c4,c E D,b5,v5,c G L,b2,l4,c I Q,n0,a6,j0,e Q E,j T R,c A S,n J A,n J D,i0,d9,g5,t6,c L I,c8,f E I,e M E,n J F,e J G,l E E,l E R,n J G,a D L,g F Q,j S L,u1,d5,g M D,n E K]), ([N K M R,P E F I,P M O T,P R S T,N F G M,P E I L,P A B D,N F G J,P E F J,N B D F,N J K Q,N B D I],[a1,a0,a2,a4,a3,a5,c4,a9,f4,c2,n0,a6,d3,b3,b T R,n I T,x9,n J I,c F D,c G S,e J B,z3,m3,m6,b O K,h3,h F F,h F K,g9,e M E,c8,e R B,u1,g R K,g F M,j6]),
  ([P F I L,P K M R,P R S T,P E F I,N E G K,N E G M],[a1,a0,b0,a4,a3,a5,j R S,j S O,f4,j R T,d G B,a6,c G L,t4,l J T,h E T,g G E,z3,i6]), ([P E J K,P M O Q,N J K Q,P B F J,P M Q S,N F I L,P R S T,P K M R],[a1,a2,a4,a3,a5,d S S,b5,v5,c I Q,g G Q,g R J,l J T,a6,c A K,a M O,h Q T,j6,b T T,f1,y1,d O O,g G E,h G Q,g S K,i6,f I B,f A M,m O A]),
  ([P I L O,P M O Q,P L Q S,P A D G,P R S T,P K M R,P D E K,N E J K,P E I L,N K M O],[a0,a2,a3,a5,j T J,j T R,e F E,a6,j I R,h D M,f K F,m T F,i6]), ([P M O Q,N F I L,P R S T,P K M R,P E I L,N K M O,N J K Q,P E I O,P B F J,P M Q S],[a1,a0,a2,a4,a3,n J L,b5,f4,c2,c J A,g L O,l D Q,l D R,l D S,h E B,d F B,e J G,v1,h I J,n J M,b Q D,e J B,e J K,m T L])
]
private def rsF6 : List (List Lit × List Cid) := [
  ([N B D F,P D F G,P R S T,N J K Q,P M O T,N D E I],[a1,a0,a2,a4,a3,a5,n I Q,b5,a9,c2,b2,l4,g J D,n0,a F Q,h4,f1,d G K,g J K,d7,i9,b3,f9,n J J,c J A,c L O,g L O,g Q S,g R J,c I S,n9,l O D,j6,g Q K,q9,g F K,g F M,v7,n J K,l9,n J O,e K D,d5,c8,j J K,m M T,g K D,v8,g8,m9]), ([N F I L,N E F I,P E I L],[b E S,b E R]),
  ([N E J K,N K O R,P A B D,N F G T,P B D F,P R S T,N K M O,N J K Q,P E I L],[a0,a5,c4,e F J,l D Q,e F E,q4,h3,g9,c M T,m T G,c M M,m6,h F K,n A G,f O O,m F B,h L B,d S I]), ([P J L Q,P D J K,P J K R,N F G T,P R S T,P B D F,P A B D,P M O T,N D G M,P E J M,N M O Q,P D E G,N F G R,P K Q T,P K Q S,P E J L],[a1,a0,b0,a4,a3,f D T,j E A,l E S,d1,a7,e K M,g O L,g1,a G M,a G F,f B E,e K D,i K O,i J S,i J O,i K M,b F D,m E Q,m E O,l A T,l O S,d5,m A K,b R T,h S E,v4,b R S,j J A,f B Q,e S G,j E M,m F G]),
  ([N M O Q,N F G T,P R S T,P B D F,P A B D,P M O T,N D G M,P D E G,N F G R,N B G M,N J K Q,P E I L,P F I K,N J M O],[a1,a0,a2,a4,a3,a5,e F R,e J Q,d5,v5,e M L,a9,c2,g6,c I Q,n0,a F G,b Q L,f B F,c D R,c L I,i B D,t8,m E M,e M E,n B B,l S T,e O D,n J S,i B G,i1,a F R,d G O,e2,l G E,m E T,x0,n J T,c J S,e O A,h3,m T G,g9]), ([P D F G,N D E I,P M O T,N J K Q,P R S T],[a1,a0,a2,a4,a3,a5,c4,n J Q,c E D,a9,f4,b2,l4,a F Q,h4,f1,a6,g1,a G F,h Q O,h Q Q,c E B,e T A,f B A,f B D,h G A,n D B,n1,d K S,d R T,f G A,n K A,c Q L,o8,l T M,g9,a F B,h L B,h J D,i M J,i M Q,t8,b F L,e R B,h M B,l S S,d I D,l S T,x9,a L R,e M E,e M Q,j T F,z3,e R R,m T E,l T B,m F F,h J S,j E K,d L L]),
  ([P M O Q,P A B D,N D F G,P R S T,P E I L,N E F G,P F J K,P M Q R],[a1,a0,a8,a4,a3,a5,c Q L,f4,d R M,b Q M,c I F,a6,g9,b Q L,o8,g T O,h B R,h M B,b K O,b L I,i J L,i J M,j S E,d R Q,e2,c G K,h E T,h I M,e R R,d T G,z3,i6,f M K,j E B,l T B,d L L,h J S]), ([P K O R,P A B D,N A F G,P J K O,N D F R],[a0,a2,j G S,g T A,e2,h I M]),
  ([P M O R,N M O Q,P D E F,P R S T,N D F R,P F G M,P M Q S,P E I L,N E G M,N J M Q,P K Q S,N K O R],[a1,a0,a8,a3,a5,d1,c2,g D K,g T R,g T S,d D T,m T G,n A G,m6,z2,l E E,l E R,m E A,j G K,f L I,h S E,l J K,d5]), ([N D E I,N J K Q,P R S T,P M O T],[a1,a0,a8,a2,a4,a3,a5,c4,n K B,c E D,d Q K,v5,a9,c2,l4,c I Q,n0,a F Q,h4,f1,j0,d3,m L G,f8,c E B,b3,e T A,a F O,c A S,a F G,g1,d K S,a J D,u3,y5,a K M,g F G,g F Q,b E A,b E D,d4,n K D,c L I,e D D,c8,e M E,f B J,i J J,b L O,f M E,m F R,m G A,f B S,f B T,j G J,n K E,j O G,c M F,n K F,e T J,h3,h A F,m3,c B O,z2,l D Q,b G G,l D I,j G M,i K I,d I F,f G T,a M J,t7,f D J,g2,h T E]),
  ([P D E F,N G O Q,P I L Q,P E I L,P G O T,P E F G,P I K M,P F I K],[g D O,g E D,z6,n J R]), ([P E I L,P I L Q,P R S T,N K M R,N J K Q,P M O T,N M O Q,P O R S,P I L O],[a1,a0,a8,b0,a2,a4,a5,c4,l D Q,n K G,d F G,d S S,e D Q,b5,a9,f A A,n0,j0,m L G,b I R,g G L,i O R,i Q M,i R G,j D G,a M O,b3,c8,c A S,y6,b D L,g I E,c B O,f K S,f T I,d5,a D T,a E I,a G R,a I R,d B T,h K S,h K A,g J D,g J K,d E T,j S B,n K I,a L D,a L J,n J I]),
  ([N D E F,P F L Q,N M O Q,P D E J,P J K O,P M O T,N J K Q,N E I L],[a1,a8,a4,a3,a5,b5,d R G,l4,e0,d7,d F Q,g Q G,b E Q,l D M,l E B,l E O,i R I,g I E,f E I,d5,n J G,j S L,g F Q]), ([P E F I,P D E F,N M O Q,P M O T],[a1,a0,a2,a4,a7,b2,g E A,e8,d5,g M D]),
  ([P J M O,N E I L,P D E I,P I K M,P M O T,N J M Q,P I L Q,P E L Q,P F I K],[a1,a0,a2,a4,a5,n D D,a9,e7,b2,d6,b3,a M O,g M D,h8,g I E,i8,u0,d9,h I D]), ([N B D M,N E F I,N M O R,P D G O,P R S T,N A D G,P D E F,P I K M,P M O T,N E I L,P D F M,P I J M],[a1,a0,a8,b0,a5,c4,a G Q,b6,w0,j0,m L G,f8,i A E,y6,c A S,g J K,d6,d M K,c B O,j S B,g D O,h G B,z6,d L Q])
]
private def rsF7 : List (List Lit × List Cid) := [
  ([N M O R,N M O Q,P M O T,P R S T,P J K O,N J K Q,N K M R,N I O Q],[a1,a0,a8,b0,a2,a4,a5,c4,n K G,d S S,e D Q,a9,c2,w0,l4,n0,j0,d3,a M O,b3,c8,h3,e G Q,e L D,m3,n B K,c G Q,n K J,e E Q,n K K,n K L,h7,n K M,d5,i K F,l2,i0,d9,f R R,j R L,t6,n K O,a I R,f E I,f T I,c T G,b D K,a Q B,j M G,j D O,d T Q,d E B,h F S]), ([N A B D,P A E F,P I J M,N B D G,P M O T],[a1,a0,a8,a5,c T G,h F S,b6,a Q B,j S B,a Q D,g J K]),
  ([N F I L,N E I L,P M O T,N A D G,P I J M,P D F M,P D M O,N B D G,N E F I],[a1,a0,a8,a5,d E B,d L Q,b6,n K R,f E I,a G Q,i A E,f8,d6,g J K,h G B,j S B]), ([N E I L,N A D G,P I J M,P M O T,P D M O,N B D G,P D F M,P I L Q,N M O Q,N E F I],[a1,a0,a8,a3,a5,n K S,d F F,d1,b6,d7,l O Q,f J J,g F A,d B T,h K M,h T L,g J K,n K R,j S B,f E I,h G B,i A E,d6]),
  ([P I J M,N E F I,P R S T,P M O T,N M O Q,N L M Q,P K Q S,N K O R,P M O R,P D E I],[a1,a0,a8,a2,a4,a5,a L D,d F F,b6,c2,u3,i5,g9,i K F,l2,a M A,c M T,m T G,i0,f J Q,f R O,g M O,g F M,c L Q,t6,n A G,c M F,m6,n K T,n J R,l O Q,f J G,g E S,d B T,h K M,g J I,n K R,j S B,n I D]), ([N E F I,N M O Q,N J K Q,N K O R,P M O T,P R S T],[a1,a0,b0,a2,a4,a5,n K G,c E D,d S S,e M F,v5,c2,t9,b2,l4,n0,c E B,a M O,c J E,c L L,e F T,c8,e A G,c E S,n K Q,g9,n L A,m T G,d5,g I B,h E I,b I M,n A G,e G S,m6,l D Q,n K M]),
  ([N M O Q,N K O R,P M O T,N J K Q,P R S T],[a1,a0,a8,a2,a4,a3,a5,n K G,n L B,c E D,d S S,e D Q,b5,e M F,v5,c2,g6,b2,n0,b D T,n K L,a M O,b E L,c J E,c L B,c L L,g Q E,g Q G,g1,e0,d F Q,c E S,n K Q,g9,e R R,m T G,n J I,b E Q,n K K,d F E,e L F,a E T,n A G,f O O,h E I,h L T,d5]), ([N K O R,N J K Q,P R S T,P M O T],[a1,a0,a2,a4,a3,a5,n K G,n L D,c E D,d S S,e D Q,b5,v5,a9,c2,b2,l4,a6,m Q G,c E B,a M O,b3,c K A,j4,o8,g D D,g5,g T O,g9,a F B,a T I,i1,b K R,c M T,e G B,e R B,m T G,l0,l D S,g3,c M M,c F J,d B S,h F K,i6,i8,e G S,e L F,g J T,x1,h8,l D K,l T M,d B G,i M L,e8,a E K,h7,l L L,h L S,d4,j9,h R A,h L B,d0,h G F,i T L,i A T]),
  ([N F I L,N B D J,N D G M,N A B D,N E F I],[a1,a0,a4,c T R,d E B,e A E,h G E,b O B,d4,a R R,j9,a R T]), ([N Q S T,N L Q S,N K M O,N E F I,P D E I,P K O R,P R S T,P M O Q,N J K Q,N E I L,N A B D],[a1,b0,a4,a3,a5,e G S,m6,d Q K,e D Q,e E G,c I Q,c S R,d0,a6,i T L,g D D,g5,g T O,i A T,i1,i J L,a I J,h G F,n L F,c T M,d E J,i L I,l O A,l O L,g O G,c T D,b J O,f A M,i A Q,i6,i M G,f Q Q,l S T,l T K,e F G]),
  ([P F I L,N O Q S,P J O Q,P G R T,P D F G,N D G M,N A B D,P I L Q,N J K Q,P I L M],[a4,a3,l O A,i L I,d0,a6,j9,c T D,c R O,f Q R,l S M,h5,c O R,i M E,e G M]), ([N L Q S,P M O Q,N A B D,N E F I,N J K Q,N K M O,P D E I,P K O R,P R S T,N E I L],[a1,b0,a2,a4,a3,a5,e E M,n L G,e D Q,v5,m Q G,e E G,b2,c I Q,y3,d0,a6,c A K,h F K,d6,g D D,g5,g T O,b T T,c M M,i B E,b K R,m O A,x5,c E K,g3,c J G,e O S,n L I,e A I,n L F,m Q F,i A T,u9,i M T]),
  ([N O Q S,N L O Q,P L Q S],[c Q A,c O T]), ([N F I L,P B D G,P D E I,P R S T,P M O Q,P L Q S,N J K Q,N I J M,N E F I],[a1,a0,a2,a4,a3,a5,c4,e A I,e A J,c E D,e D Q,c2,b2,h D B,a6,d3,m Q F,c E B,g T O,c Q I,n L K,e A G,b K R,m Q L,m Q O,i6,g3,h E B,h E O,f S J,g J T,m R K,z1,j I K,l S G,e D S]),
  ([P I L O,N F G R,P K O R,N D J K,P D E L,N O R S,P D E F,N D G M,P F I L,N J M O],[a0,l S L,l L M,e G M,i K L,i M T,d4,l S T]), ([P O Q S,P F I L,N E I L,P K O R,P R S T,N A B D,P L Q R,P D F G,P M O Q],[a1,a0,b0,a2,a4,a3,a5,b6,f4,e E G,b2,h D B,e0,d0,a6,g D E,g M L,i6,h E F,b T R,g J T,h F G,l S K,l S M,d E K,h G F,i A T,n L M,e E I,x9,n B E,h D K])
]
private def rsF8 : List (List Lit × List Cid) := [
  ([P M O Q,N E I L,N A B D,N J K Q,P K O R,P R S T,P D E I,N E F I,N K M O],[a1,a0,b0,a2,a4,a3,a5,c4,n L J,e D Q,v5,f4,e E G,b2,c I Q,y3,c T A,a6,c A K,d3,f9,d6,o8,g D D,g5,g T O,b T T,c Q I,i B E,c T K,b K R,b L J,n L L,g3,h M A,n L O,n L K,h A O,h E T,x9,d E J,d T S,h D L,a E J,h G F,f S O,i T M,e I A,m O A,n B J,f L D,l S K]), ([N M O Q,P F I K,P K O R,P M O T,N A B D,P D E I,N K M Q],[a1,a0,a2,a4,a5,c L I,b6,b2,n0,e M E,c8,g L Q,g T A,c T I,g3,f R R,l2,i8,i L G,d5,e E B,c T D,m M T,l S I,f Q R]),
  ([N E F I,N A B D,P R S T,N J K Q,P M O T],[a1,a0,a2,a4,a3,a5,n K G,n L E,c E D,f4,b2,c I F,l4,c I Q,n0,c S R,a6,c E B,f9,c E O,b T R,e A G,h F G,n L R,c I D,g D D,g5,n L Q,a T S,c T K,i L B,i J A,i K T,i I R,i A T,c G K,h E T,c T R,e R R,e F O,z3,j K Q,i6,f S J]), ([N A B D,N J K Q,P R S T,P M O T],[a1,a2,a4,a3,a5,n L S,b5,b2,e0,a6,e8,n K L,a T I,g5]),
  ([P D J K,N D G R,N I J M,P R S T,P E F L,N E J K,P L Q S,P K O R,P I L O],[a0,a4,a5,j K M,e F E,b B R,j K L,j T I,c L M,z1,g9,g Q B,e L A,m Q M]), ([N D G R,N L O Q,P L Q S,P R S T,N F I L,N I J R,N I J M,P L Q R,N K M O,N J M O,P D F L,P I L O,P A B D,N A G M,P E F L,N E J K,P K O R],[a1,a0,a2,a4,a5,n L K,d T A,d5,e O I,n M A,a9,e F E,b2,h M E,g D E,i6,g9,e2,b3,o3,a K E,h L D,m0,h G K,i O F,i O I,f G E,d Q F,e L A,d L A,a K A,m Q K,m Q M,h E B,h E O,m R K,z1,i G O,j K E,e I K]),
  ([P D G R,N E I L,N D G J,P B E J,P G R S,P R S T,P A B D],[a1,a0,f K F,f S J,b6,h I D,l3,d6]), ([P I L O,P L Q S,P R S T,N F I L,N I J R,N I J M,N K M O,N J M O,P D F L,N D G R,P A B D,N A G M,P E F L,N E J K,P K O R,N J K Q],[a1,c4,l D M,m Q F,e L E,n M B]),
  ([P L O Q,P O Q S,P R S T],[a1,a0,a2,a4,a3,f4,a6,m T L,x9,h E B,c J A]), ([N I L O,N D G R,N K M O,P M O Q,P A B D,N J K Q,N L O Q,P R S T,P D E I,N F G R,N E G R,N O R S],[a1,a0,a2,a4,a5,c G S,d T F,e E I,e R M,e R R,a9,f4,b2,c G R,a M R,i J A,o8,g D D,g5,e M Q,l T I,f9,j I T,h L R,a T I,n I S,j K Q,l T B,i I O,a F E,d O B,a L D,i I M,h J Q,h J R,j9,z0,d4,v3,i B B,n I O]),
  ([P F I L,P A B E,P B E J,N D G M,N A G M,P D F K,P I L O,N J K O,N K M O],[a4,l L K,l L O,j9,h L Q,h G T]), ([P A B E,P B E F,N F M O,P A B D,N A G M,N F J L,N F G R,N D G M,P D E I],[a1,a0,a2,a4,a3,a9,b6,h M E,a6,b3,h J F,h J G,d4,h8,j9,l S S,i8,d J B,m R B,h L B,x8,i M K]),
  ([P F J K,P B E I,P R S T,N I J M,N F G R,P O Q S,P A B D,P D F G,N A G M,N F J L,P K O R,N B G M,N D G M],[a1,a0,a4,a3,a5,l S T,e7,b Q M,h M B,i B K,j9,l S S,a6,e M E,b Q L,h J B,d A Q,d J B,c L M,l T K,m T E,h L K,f B D,h L B,g9,h B F,i D F,m F F,m Q Q,e E T,d L F,j E G]), ([N K M R,P B E I,N D G R,P K O R,P A B D,N A G M,P D F I,N J M O,N K M O,N F J M,P R S T,N E F I,N I K M],[a0,a4,a3,a5,c L M,e B D,a J E,a6,g9,j K A,h Q S,m R B,i1,e A O,i O D,i O J,j J G,h L D,h L E,e E T,e2,i D E,j K M,j L D,e F G]),
  ([N E F I,N F I L,P A B D,N A G M,P O Q S,N D G R,P R S T,P K O R,N K M O,N D G M,N J M O,N F G R,P D F G,N B G M,N E I L,N F M O,P D E I,N I M Q],[a1,a0,a2,a4,d E B,d L Q,e A M,e A E,a9,b6,h M E,b O B,b3,l2,n M J,h7,d6,n M K,t8,d4,h J D,h L S,l9,i L G,j J F,n M L,c J A,h D K,j K L,c I S,m R O,e2,e A O,f E B,i O D]), ([N F I L,P I L O,P R S T,N K M O,N J M O,N D G R,P A B D,N A G M,P K O R,N Q S T,N J K Q,P D E I,P O Q S,N D G M,N F G R,P D F G,N B G M,N F M O],[a1,b0,a2,a4,c E D,d S S,e D Q,b5,c G L,l4,h M E,h2,a M O,l2,j I J,i K T,c E O,l0,i1,n M M,a K T,e8,z5,d B G,l D M,d D I,e L F,n M E])
]
private def rsF9 : List (List Lit × List Cid) := [
  ([N B D F,N E I L,P B E J,N D G M,N A G M,P F I L,P I L O,N J K O,N K M O,N D F J,N F K L],[a1,q9,e D O,n M I,h R A,d6]), ([N D G R,P O Q S,P D E I,P A B D,N K M O,P R S T,P K O R,N J K Q,P M O Q],[a1,a0,a2,a4,a3,a5,n M F,d S S,e D Q,b2,a6,b T R,f O L,g D E,g M L,g S A,g T Q,h F K,i6,a M O,h E F,j L F,h F G,a F B,d G D,b K R,i1,b A A,o3,l0,g G E,g3,h0,g J T,l T M,n M G,i Q M,n M O,b E Q,b Q B,l L M,l L O,d B G,e B Q,l S R,i K L,d L F,d4,j9,l S S,l S T,e F G,l T K,m T E,b R G,n M Q,f B D,f B G,h L B,m F F,i M F,j E G,e E T]),
  ([P O Q S,P M O Q,P A B D,P D E I,N K M O,P K O R,N J K Q,P R S T],[a1,a0,a2,a4,a3,a5,n M F,n M R,d S S,e D Q,a9,b2,b T R,g M L,g S A,g T Q,i6,a M O,e M Q,h E F,h F G,a T I,d G D,b K R,v4,f K F,i1,g G E,g3,d E L,h0,a D Q,g J T,h K J,h I D,n M D,j T M,e R R,n I S,l T B,z0,d D D,v3,j9,d4]), ([P E I L,N O Q S,N E J K,N J K O,P D E I,N D G K],[a0,a3,j T J,i I R,e F D,a6,z3,h E T]),
  ([P D F J,N B D F,P Q S T,P K O R,P A B D,N K M O,P R S T,P D E I,N J K Q,P D E F,P M O Q,P I L Q],[a1,a0,a2,a4,a3,a5,c E D,b5,v5,m Q G,a9,b2,l4,c I Q,a6,c A K,b3,c E O,c K A,o8,g5,b T T,c G M,a F B,a T I,j9,m O A,i K T,e8,d4,l O A,h7,e A L,i K L,l9,d L Q,i L G,h J F,v3,d6,v8,j J F,n M L,h D L,j K L,m S A,i T O,e A R]), ([N B D F,P Q S T,P K O R,P A B D,N K M O,P R S T,P D E I,N J K Q,P D E F,P M O Q,P I L Q],[a1,a0,a8,a4,a3,a5,n M S,n O A,c E D,d S S,e D Q,v5,m Q G,f8,l4,c I Q,a6,c A K,d J E,a M O,h R A,c E O,g5,b T T,c G M,l2,i1,m O A,i K T,c E K,h0,d6,e O S,h G T,h5,f I T]),
  ([N L O Q,P M O Q,P D E I,P A B D,P K O R,N K M O,P R S T,N J K Q],[a1,a0,a2,a4,a3,a5,n M S,d S S,e D Q,v5,m Q G,b2,l4,a6,e K S,z3,f A M,n L K,a M O,c M M,c K A,o8,g5,g T O,c G K,x5,a F B,l2,i1,b K R,i K T,c J G,l0,c E K,g3,e E M,j T I,e O S,d B G,n O B,f B A,f B D,h J D,h5,t8,b7,i M D,l S S,e E S,n A A,m Q Q,m E R]), ([P B D F,P K M R,P A B D,P D F G,N A G J],[a0,a4,f B A,h J D,l S S,t8]),
  ([P M O Q,P A B D,N J K Q,P D E I,P K O R,N K M O,P R S T],[a1,a0,b0,a2,a4,a3,a5,n M S,n O D,d S S,e D Q,b5,v5,f4,c2,b2,c I Q,a6,b T R,c A K,m Q F,a M O,c L A,c O S,o8,g D D,g5,h E T,x9,b T T,g M I,g T M,c O R,a F B,a K E,i1,h D L,d K F,i I R,d R Q,o3,b I J,d M J,e E G,n O E,d K T,e E S,h J G,h R A,g K I,l O B,n5,i I S,e A I,h R O,d A B,l D O,m8,m O A,v8,j K I,j K K,n B J,e E M]), ([P B D G,P A B D,P K O R,P M O T,N K O Q,N M O Q,P D E I],[a1,a0,a2,a4,a5,e M E,a9,e7,b6,b2,n0,n1,f M S,b3,c8,l2,o3,i8,d5,m0,e E B,m M T,j K F,v8]),
  ([N J K Q,P M O T,P R S T],[a1,a0,a2,a4,a5,n K G,n L E,n L T,c E D,d S S,e D Q,b5,a9,l4,c I Q,n0,a M O,b3,c E O,b T R,f6,h F G,c I B,c L I,c8,e T J,e M E,n O G,g G R,g L Q,g T A,h0,a M B,l3,m9,g3,g F M,h8,x8,g8,d O S,a G F,i8,u1,f J Q,a L D,h I D,n I E,d6,n I B]), ([N B D F,N M O Q,P A B D,P R S T,P M O T,P D E I,N D F J],[a1,a0,a8,b0,a2,a4,a5,c4,c R B,n O I,a G O,d J A,d J B,d J D,a9,d1,e7,b6,f8,f A B,n0,j0,m L G,e2,l O R,b O D,b3,a M O,h R A,a Q E,g J K,c8,c A S,j B A,a L F,h8,a M B,l M K,g F A,i K G,i8,o1,g F Q,c B A,f J J,a T T,d9,g D O,h I A,l M R,n I G,g2,g O E,j R I,h T M,n F T,c R K,x4,h G B,i F M,d6,l T E,n I D,d5]),
  ([N M O Q,N D F J,P D E I,P M O T,P R S T,P A B D],[a1,a0,a2,a4,n O I,n O J,t8,b6,b2,b Q M,l O R,f B J,i K F,d5,g T J,m E Q,g3,f B D]), ([P B D F,N O R S,P M O Q,P J K Q,P F J K,P A B D,P D F G],[a1,a0,a2,a4,a3,a5,f B A,a9,e7,b2,a6,l T A,b3,o8,l T M,c M K,a F B,h L B,e R B,o3,i M Q,m0]),
  ([N D F J,P D E I,P R S T,P A B D,P M O T],[a1,a0,a8,a2,a4,a3,a5,c4,n O I,n O K,a9,t8,e7,b6,b2,a6,d3,c A K,b3,b Q M,l L I,a M O,f9,j4,g D D,g5,g T O,h B R,c Q O,g9,i B K,a T S,i1,b K O,h A T,h0,g3,n O L,a G K,h R A,e2,h8,i8,c F J,c F R,e Q O,e R D,l T A,g J T,z9,i6,w9,e Q T,m O F,g O O,f I T,n M T,h G T,d6]), ([N B E I,N O Q S,P G M Q,N K M Q,P B E G,P E G R,P D E I,N D G M,N E I L],[a1,a0,d6,d M J,a9,f F B,b3,h8,i8,e Q O,m Q J,m O F,f A M])
]
private def rsF10 : List (List Lit × List Cid) := [
  ([N I K M,N G R T,P G M Q,N K Q S,N K M Q],[c F R,e Q O,w9,m O F]), ([N M Q S,N D G Q,N D G J,P I K Q,N B D F,N J M O,N O S T,N E I L,P A F J,P M Q R,P A E J,N I J M],[a1,a0,a2,a4,a3,a5,d S L,e D R,m5,d5,v7,a9,f4,j7,f1,j B L,f L O,f M L,f O G,b3,c F R,m T A,l0,e E J,e L B,l L M,j T K,l9,d B G,i L G,e8,h7]),
  ([P F G R,N E I L,N B D F,P A F J,P J K Q,P A B D,P G Q R,P D E I,P M O Q,P E F G,P R S T],[a1,a0,a8,a2,a4,a3,a5,b E K,g Q I,e7,b6,f4,f8,b2,a6,c A K,b E J,z9,i6,a M O,a R D,j4,g D D,g5,z7,a R B,c Q O,a K E,a T I,l2,i1,j7,e O J,d E L,h0,a J J,n O O,l3,f D K,v8,m O E,n O Q,i B F,e E E,n O R,m K T,m O F,f A M,n A O,m Q I,e E K]), ([N G R S,N Q S T,N I J M,N E I L,P M Q S,P J K Q,P M O Q],[a1,a0,a2,a4,a5,f4,z9,b2,i6,n A O,m K T,f A M,e E K,m Q I]),
  ([N K Q S,N J M Q,N E J O,N F J O,N D G R,P B E K,P A B D,N A G M,P O Q S,N D G J,N Q S T,N E I K],[a1,a0,a2,a4,a3,c M L,e G F,e K L,w9,a9,e7,a7,h M E,a6,c M O,b3,o3,b J J,m0,j A D,h L D,i D D,j K T,l E F,l O J,a J G,h7,h R L]), ([N D J M,P O Q S,N K M R,P R S T,N E I K,P D I K,P I K R,N J M O],[a2,a4,j F Q,i O G,b2,e E B,h E O,m T E]),
  ([N Q S T,N E I K,P A B D,P J K Q,P R S T,P I K M,P D E J,P E F J,N E I L,N I J M,P M Q S,P M O Q],[a1,a0,a2,a4,a3,a5,c S I,a L G,n O T,b G L,a9,e7,b6,f4,b2,h D I,a6,c D M,b I L,h0,b3,e T M,j4,o8,g5,z7,c D L,b I K,h8,g9,a F B,a T I,c E L,o3,h J G,l3,n M D,e Q A,m0,d A J,f D O,j5,j I O,j J J,j K E,c J K,x9,h E B,f A M,e E F,n Q B,h L D,j K S,e2,n Q A,j Q E]), ([P I K M,P M Q S,P A B D,P J K Q,P M O Q,P R S T,P E F J,N E I L,P D E I],[a1,a0,a2,a4,a3,a5,a9,e7,b6,q6,b2,a6,c A K,b G Q,b3,a M O,b S L,j4,o8,g5,b I K,h B R,g9,a F B,a T I,l2,i8,o3,c E K,h8,n Q D,m0,h J G,l3,h E A,h E M,h F K,m O F,d A J,e E E,e O S,v8,j A D,j K G,j K T,h L D,c M K,i D D,e G B]),
  ([N B D G,N J M Q,N J M O,N I Q S,N E I L,P E F J,N D G M,P B E J,P B F J],[a1,a0,a2,a4,x2,h S S,b6,a7,h2,v3,l3,m9,d M J,d Q A,l L M,l D T,d L Q]), ([N K Q S,P K Q R,P D F M,N O R S,P D E I,P J K Q,P A B D,N E I L,P E F J,P B F J,N I K O,P M Q S,P M O Q,N I K M],[a1,a0,a2,a4,a3,a5,c M E,c D R,e7,b6,a7,u4,f O A,g B R,b2,h D I,a6,c A K,c G B,a M O,c L E,o3,c F R,o8,g5,z7,n O Q,c G G,g G T,e E M,w9,h0,h E M,h F K,n Q F,e Q T,v8,h D M,j K O,e2,h L D,i T Q,j A E,n D A,d M O,d K T,i T T,h J G,m Q I,e A R,e K S,h R O,j T I,d A A]),
  ([P O Q S,N Q S T,N K R S,N I K R,P A B D,N A G M,P K O R,N D G R,P R S T,N K M O,N D G M,N J M O,N F G R,P D F G,N B G M,N E I L,N F M O,P D E I,N I M Q,N F J M,N D J M],[a1,a0,a2,a4,m R L,n M F,i O A,e7,b6,a7,h M E,i B L,e E I,x8,o3,i O I,l L M,h J G,d L A,n M M,m R K,h R O,e L F,d A A,l D L]), ([P M Q S,N F G R,N B D F,P A B D,P R S T,N K M O,N E I L,P D E I,P J K Q,P E F J,P B F J,P M O Q],[a1,a0,a2,a4,a3,a5,d I L,c4,n Q E,e7,b6,a7,f4,b2,h D I,a6,d3,c F L,e D S,e Q J,a M O,f9,c F R,o8,g D D,g5,z7,l T M,g9,c F O,e R D,a F B,a T I,a T S,i1,d J L,e R B,c J O,l0,d E L,h0,n Q G,h E B,a E M,h E A,z9,f L J,n M D,j I K,j K O,e2,h L D,a S D,i O A,n Q I,e E S,m8,f A M,l S R,l J O,h E T,m Q J,n5,d B I,i I S,e8,e A I]),
  ([N E I L,P A F J,N B D F,P A B D,P G Q R,P D E I,P R S T,N K M O,P J K Q,P E F J,P B F J,P M O Q],[a1,a0,a8,a2,a4,a3,a5,a9,c I I,e7,b6,a7,f4,f8,b2,c I F,a6,b3,a M O,g J D,j4,o8,g D D,g5,z7,b E B,c Q O,a F B,h M D,a K E,a T I,l2,i1,n O S,j7,b Q I,e O J,d E L,n Q J,e9,q9,c M G,c Q T,e K G,v7,e Q O,m T A,d T O,c M F,h L Q,f L O,f M L,i8,e E J,h L F,h8,e E E,l L M,f5,h J G,l3,d D A,f D K,i L G,n O R,h7,m O E,h R O,v8,d A A,j L E,j T K,e K S]), ([P M O Q,N B D F,P J K Q,P D E I,P R S T,P A B D,P G Q R,N K M O,P D F J],[a1,a0,b0,a2,a4,a3,a5,c4,e7,e L L,f4,b2,c I F,a6,d3,a M O,b S J,f9,j4,g5,h B R,c Q O,a T I,a T S,i1,i L B,j9,j7,h0,b I K,d F D,n9,d4,n Q K,b G T,i I R,i J A,i K T,i8,h E T,c G K,e J A,c F R,z3,j R T,e R D,i6,j K O,v4,f K F,v3,h I D,z0]),
  ([N D G M,N D G J,P D G R,P A B D,P M O T,N M O Q,P D E F,P D F J,P D E I],[a1,a0,b0,a2,a4,b6,e S M,b2,n0,j9,l2,i L K,e K D,d4,d5,b Q I,i K M,m M T,d L S,v8,v3]), ([P J M O,N D G J,N E F I,N B D G,N A D G,P I K M,P M O T,P D F J,P D E J],[a0,a4,g K R,g I E,b Q M,b I R,d4,h0,v3,h I D,z0])
]
private def rsF11 : List (List Lit × List Cid) := [
  ([P E F J,N D G J,P D E J,N Q R S,N M O Q,P J K Q,N A D G,P M O T,N E F I,P E J M,N B D G],[a0,a3,h I G,b F E,v3,d7,d E A,z0,g F A,h I D,l O O,h0,e R D,g G T]), ([N D G J,P D G R,P A B D,P R S T,P M O T,N M O Q,P D F G,N E F I,P D E I],[a1,a0,b0,a2,a4,a5,c4,n O I,c R B,a L D,n O K,a9,b6,g6,e G I,f A B,n0,j0,g J K,d3,m L G,a K L,a L E,n Q M,b3,e F T,c8,c A S,g F Q,a Q K,i0,n1,d9,t6,l3,n Q O,h8,e F R,d5,b I D,o1,n Q Q,g G M,g D O,d4,g K M,l M R,l O R,g0,c B O,g O E,g F A,m3,y6,c R K,b F K,n K T,e S G,b E R,n I D]),
  ([P D G J,N E F I,P R S T,P M O T,N M O Q,P A B D,N F G M],[a1,a0,a8,b0,a2,a4,a3,a5,c4,n O I,c R B,a9,b6,g6,u3,f A B,f D A,b2,f J M,l5,i K J,h2,d7,j0,d3,m L G,b T E,g L S,b3,y5,g M D,c8,i0,c A S,j A S,g0,h7,g F Q,d5,m3,j S B,n K T,g D O,n J R,n K I,n I G,g O E,n I D,c R K]), ([P E I L,N F G O,P G Q R,P R S T,N K M O,N D G R,N E F I,P D E I,P I L M],[a5,n J R,i K T,i0,j K A,n I G]),
  ([P F I L,N D G R,N M O Q,P D F M,N E I L,N K M R,P R S T,P I L R,P D E F,P E F J,N F G O,N F G M],[a1,a0,b0,a2,a4,a5,l Q Q,w3,c2,b2,b A Q,b A G,m2,i Q G,i K L,l R L,l R G,h E S,h E O,w0,z1,j J R,e E M,l O Q]), ([N E F I,N B D F,P M O T,P R S T,P D E I,P A B D],[a1,a0,a8,b0,a2,a4,a3,a5,c4,n O I,a L D,w6,a9,b6,u4,u3,f8,n0,j0,d3,m L G,c I G,a L E,b3,a M A,g J K,c A S,n Q L,h7,g F G,d T J,e F T,c8,t4,n Q S,n Q R,b A T,j B E,j B G,j B J,j B K,e Q D,b I K,d4,b Q I,c J K,v1,b E A,q9,h E B,j I R,g D O,a S I,c L G,n Q T,e E Q,n R A,d E B,l9,h I G,i L G,d9]),
  ([N D G J,N A D G,P E F I,P M O T,P I K M,P D E J],[a1,a0,a5,a M B,a9,a7,g F Q,b3,h I J,u1,d E T]), ([P D G M,N F I L,P M O T,N F G M,N M O Q,P E F I,N Q R S,P J K Q,P D E J,P A B D],[a1,a0,a2,a4,a3,a5,n K L,a7,b2,n0,i0,d9,d F O,c8,t6,n R D,f E I,g L S,g M D,e K J,d5,l E M,j S L,n J G,g F Q]),
  ([N K Q R,P D E K,P R S T,P A B D,P J O T,P B E K,P M O T,N D G R,N M O Q,P E F K,N E J M],[a2,a4,a5,c4,c R B,b2,n0,c O D,e K K,c R J,m2,d T J,e F T,c O B,l E A,l E M,a O M,j K S,l L D,j J A,h T J,e T J,f E E,h E S,j F R]), ([N D G M,P E F L,P R S T,P A B D,P M O T,N M O Q,P E F K,P D E I,P D F I],[a1,a0,b0,a2,a4,a3,c4,n O I,c R B,a9,e7,b6,c2,t4,b2,n0,h2,d3,h D J,b3,a M O,l2,i K T,c8,c L I,d5,b I A,i8,y9,f O F,g I E,m M T,v1,h8,c K K,o3,h J G,l3,m0,d A J,v8,n O G,n R F,j K G,e E E,l D K,h E A,e L D,e L F,h3,m T G,h E G]),
  ([N B D F,P D E I,P R S T,P M O T,P A B D],[a1,a0,a8,b0,a2,a4,a3,a5,c4,n O I,w6,n R B,a9,d F F,d1,e7,e L L,f8,b2,n0,d3,m L G,b T E,a K T,b3,a M O,g J K,b S J,n Q L,b T D,b S Q,e K M,c8,t4,e T G,n K L,c A B,d F O,d F Q,n R G,i0,d9,n R E,a T A,n R D,b E Q,b O K,b O S,j S O,a O A,a T D,g L S,g M D,f I G,g K F,g F Q,g M J,e R D,d5,y4,x0,l F J,l O O,h T S,l K L,j R B,h F T,g J B,x4,h K G,e S G,i F S]), ([P D E I,P A B D,P M O T,P R S T],[a2,a4,a3,a5,w6,n R I,b2,a6,f B F,h J D,a F B,f O F,o8,e J Q]),
  ([P D G J,N M O Q,P R S T,P M O T,P A B D],[a1,a0,a8,b0,a2,a4,a3,a5,c4,c R B,n O I,n R J,a9,d F F,d1,a7,f A B,b2,i K B,i K J,d3,c R J,b T E,g L S,j B S,u2,b3,g M D,j A S,e R D,f E J,e J Q,d5,a O S,l E Q,a G Q,b O E,i A I,f I K,f8,g8,g J K,l O O,h T S,l M I,n Q S,g Q Q,j S L,l F J,g F Q,l K O,j R B,h F T,g J B,x4,h K G,e S G,i F S]), ([P E F I,P M O R,P F M O,P I J M,P A B D,P R S T,N A D E,P O Q S,P D E O,P M O T,P I K Q,P F I K],[a1,a0,a8,a5,l F J,b O A,d F F,d1,b D T,j R B,j S L,g Q F,x4,g F M,h T S,i F S,h F T,h K G]),
  ([N B D R,P E F G,P B E F,P M O T,P I J M,P M O R,P E M O],[a1,a0,a3,a5,i F Q,d F F,d1,h K F,h S E,h G B,j J A,f J Q,a I I,h T D]), ([N F G M,P F M Q,P I J M,N L M Q,P A B D,P O Q S,P F M O,P M O T,P D M O,P D E F,P R S T,P M O R,P E M O,P I L Q,P I K M,P I L M],[a1,a0,a3,m E F,g F A,n R J,a9,d1,e7,b6,a6,c A S,a K R,f1,b3,h S E,h T L,i J I,j S B,d R S,g I O,j J A,n R M,n K I,c R B,x4,j R A,j R I,m E J,a T T,h T D,v8,f D O,m E I,m O G,f B A,c R K,h S K,j O S])
]
private def rsF12 : List (List Lit × List Cid) := [
  ([P M O R,P F M O,P M O T,P I J M,N L M Q,P O Q S,P A B D,P D M O,P R S T,P E M O,P I L Q,P I K M,P I L M,P I K Q],[a1,a0,a8,a3,a5,f E F,n R J,a9,d1,a7,u2,b3,h S E,i A I,a O S,f I I,j G K,g8,n R L,d B D,g E S,l B B,n R O,g J I,m F R,f8,f B S]), ([N D O R,P D J K,P J K O,P A B D,P O R S,P R S T,P J K R,P G O T,P F O T,P I J M,P G M Q,P M Q R,P F M Q],[a1,a0,j M K,j M F,d1,h S K,h T D,f B Q,f D J,j E M,j F I,m F G,h A F,f B D,i M B]),
  ([P B D F,P O R S,P R S T,P D J K,P J K R,P J K O,P G O T,P A B D,P I J M,P G M Q,P M Q R,N B D R,P F O T],[a1,a0,a G T,f B Q,d1,j G M,j E M,h T D,m F G,f D J,f B D,j F I,i M B,h A F]), ([N K Q R,P I J M,P M O T,P R S T,P A B D,N M O Q,P D J M],[a1,a0,a8,b0,a2,a4,a3,a5,c4,n O I,n R J,c R B,c R D,c D R,a9,d F F,d1,a7,c2,t9,t4,f A B,n0,j0,w5,m L G,n A M,a F Q,u2,f1,c R J,n A L,b3,f Q F,h S E,c A S,c F G,x0,l E Q,c J I,m0,d R F,a Q A,f I K,l L F,j A T,f E I,a I K,i A I,e2,g8,l O O,b R T,n R Q,b R S,c R G,e S S,c B L,g J B,b J S,l K L,l F J,d B K,d B D,n J R,g F Q,g F A,l B S,l B B,n R R,b D Q,b D O,x4,i F T,n R S,h K G,f8,n G T,g J K,a T T,h T S,n I G,f F J]),
  ([N B D R,N F G O,N Q R S,P E J M,P J K Q,P M O T,N D G J,N A D G,N B D G,N M O Q,P D G O,N M R S,P I J M,P K Q R],[a1,a0,b0,a2,a3,a5,a9,d1,a7,f A B,g R L,m I J,b3,u8,i G B,j6,g2,m S G,a D L,g F Q,i G E,h T Q,j S L,w9,i F O,g O E,l D J,l M R,j1,d4,n Q Q]), ([N F J K,N A D G,N Q R S,P E J M,P J K Q,N E F I,P M O T,N D G J,N M O Q,N B D G],[a0,a3,t8,d4,d7,n Q Q,a L E]),
  ([N F G O,P D G O,P A B D,P R S T,P E J M,P M O T,N A D G,N B D G,N M O Q,N M R S,P I J M,P K Q R],[a1,a0,b0,a2,a3,a5,c4,n O I,n R K,a7,f A B,d3,g R L,n S A,j6,x4,g F Q,j R I,j S L,l M R,n S B]), ([P D G M,P E J M,P M O T,P R S T,P A B D,N M O Q,P I J M,P K Q R,P M O R],[a1,a0,a8,a2,a3,a5,n O I,b6,a7,i0,c A O,n1,f J Q,j G L,g R L,m I J,g O A,j6,n S D,a D L,g F M,j S L,d B D,g D L,j S B,g J I,m F R,f8,f B S]),
  ([P F G O,P K Q R,P J K Q,P A B D,P I J M,P M O T,P F M O,P E I L,P I L M,N D G O],[a1,a0,a8,a2,a5,a Q S,e7,g T D,a Q T,f8,i J I,f M E,m F R,h I M,f B S,e2,j G T]), ([N J M O,N M O Q,P A B D,P R S T,P M O T],[a1,a0,b0,a2,a3,a5,d T I,e F R,e J Q,d5,e S Q,c R B,n O I,n R J,d F F,d1,e7,b6,a7,u4,t4,n R T,c I G,f1,g R L,m I J,m S D,j6,n S E,g F M,h T D,j S L,f D G,d7,i K L,d4,g K M,l O R,l T A,g E S,n S F,h K M,b L O,l M R,h K O,i J I,j S B,f M K,f B A,f L D,z9,d J B,m O G,c L E,c R K,m6,n G Q]),
  ([N E F K,P D F K,P J K Q,N D J O,P R S T,N D G R,N F K Q,P E I L,N K R S,N K O Q],[a0,a2,e B L,l A R,e B M,c J I,e B J,c I I,h E A,j F T,b T A,j J L,m6,h E S,m T G]), ([N B D F,N D G R,P D E M,P R S T,P E I L,N M O Q,N D J O,N K R S,N E J K,N E G M,P A B D,N K M O,N B D I,P J K Q,P K Q R,P E I K,N D G O,P J M O],[a0,a2,a3,a5,c4,c L K,e K D,c8,j K O,o7,e F F,j S A,i0,c L I,e T M,e2,b T A,c L G,m0,j J B,a G K,a G O,j K E,b J R,g B G,i J E,d I F,d4,b Q I,a O J,q9,j J M,n S I,i K M,d7,j R T,n I T,e J J,e J G,l I Q,l E R,h E S,j J A,e T J]),
  ([P B D F,P D F G,P I K M,P M Q R,P A B D,P D I K,P M O T,P J M O],[a2,a4,f B D,b2,m E Q,f O F,i J R,h J D]), ([P F J K,P K Q R,P E F G,P J K Q,P G R T,N E G M],[a3,g Q T,l T A,i9,g D S]),
  ([P D E F,P K Q R,P J O T,N B D F,P R S T,P E I L,N M O Q,N K R S,N E G M,N K M O,N B D I,P J K Q,P A B D,P E I K,N D G O,P J M O,P G R T,N D G J,N F J K],[a0,a5,d T J,e K D,d J A,b Q J,d4,i0,a L E,b Q I,i K M,g G T,q9,d L S,a L K,v3,a O M,v8,j K O,n S J,e2,f E E]), ([P K Q R,N D G O,P J O T,N B D F,P R S T,P E I L,N M O Q,N K R S,N E G M,N K M O,N B D I,P J K Q,P E I K,P A B D,P J M O,P G R T,N D G J,N A G J,P E F G],[a1,a0,a3,e K D,c8,n S L,a9,a7,b Q J,n S M,b3,b Q I,d7,u1,g8,h J I,h Q T,m9,d A R,g G T,v8,h S D,j K O,n S J,e2,f E E])
]
private def rsF13 : List (List Lit × List Cid) := [
  ([N D E F,N F K L,P R S T,P A B D,N K Q R,N M O Q,P M O T,N D G O],[a1,a0,b0,a2,a4,a3,a5,d R I,c4,c R B,n R K,n S G,a9,a7,e S M,b2,n0,d7,i0,e K K,c R J,y9,b3,f O F,g R Q,m M T,e K D,c8,l E M,c K K,j6,g F Q,u1,g8,h J I,h Q T,m9,d A R,g I E,i L B,v8,h S D,b I K,j J B,v1,i E S,n R F,f F F,d A J]), ([N F J K,N K Q R,P M O T,N M O Q,P R S T,P A B D,N D G O,N B D F],[a0,a2,a4,a3,a5,c R B,c4,n R J,n R K,n S G,b Q J,d4,b2,n0,i0,c R J,w5,u2,b Q I,m M T,d T J,e K D,q9,n S Q,a S I,a K R,i K M,a R J,d E E,d L S,l O O,v3,f L F,v8,l B B,j J S]),
  ([N D G O,P E F G,P A B D,N B D F,P M O T,N M O Q,P R S T],[a1,a0,b0,a2,a4,a3,a5,c R B,c4,n O I,n R I,n R K,n S G,u4,e S M,b2,n0,i0,c R J,d3,a F Q,u2,f1,y9,m S M,f O F,g R Q,m M T,e K D,c J Q,c K K,c J K,j6,h E B,g F Q,n S O,e R D,n A K,n S R,l E Q,c J T,b Q K,j9,j S Q,l O R,d J B,i9,g D S,g F A,l T F,m A J,l B B,l E D,g G E,f L M,n I A,d E L]), ([N F G O,N M O Q,P R S T,P A B D,P M O T],[a1,a0,b0,a2,a4,a3,a5,c4,c R B,n R J,n R K,n S G,a9,a7,e K M,t4,b2,n0,b L R,m L G,c R J,a F Q,u2,f1,b3,g R Q,m M F,m M T,e K D,c8,j S E,m0,j6,i J J,g F Q,n S K,n S S,f D J,m9,g8,u1,d7,n J R,g D S,n I G,l T E,b Q R,d J D,j S J,b Q I,a L E,v3,n Q O,d L S,f J Q,i K M]),
  ([P F G M,P I K M,P A B D,P F G O,P R S T,P J M O,P M Q R,P M O T],[a1,a0,a8,a2,a4,a3,a5,c4,n O I,n R J,a9,d1,b2,n0,a6,f M E,g J K,m F R,d3,m S M,u2,b3,g R Q,g T J,m M F,g T O,f8,c J K,j6,h I M,h I Q,d T J,f B S,g F Q,e2,g2,b B O,j G T,j I A,e R D,e T J,l B S,h A F,j G M,j F I,h T E,f D J]), ([N M O Q,P A B D,P M O T,P R S T],[a1,a0,a2,a4,a3,a5,c R B,c4,n R J,n R K,n S G,n S T,a9,a7,b2,n0,c R J,a F Q,u2,b3,g R Q,m M F,c8,m0,j6,n T A,g F Q,i J J,o1,a Q T,g D O,a Q S,d7,f D J,u1,m9,g8]),
  ([N D E F,N L O Q,P A B D,N K M O,P R S T,N B D I,P E I L,P M O Q,N B F I,N A D G],[a1,a0,a2,a4,a3,a5,c4,c O I,a9,d F F,b2,d7,i9,a6,c A K,d3,f A J,b3,g5,g R T,z7,c A J,j7,g8,a T I,h K K,d G D,j S Q,u1,e O K,g G A,n9,c F R,n O I,h I E,e R D,y1,j R T,l A B,l K A,z3,g G E,i6]), ([P E F J,N A D G,N D G M,N E F I,P D E F,N B D G],[a0,a2,a4,a L I,h2,i1,v3,h0,z0,h I D]),
  ([P D G O,P D F G,P M O Q,P J K Q,P R S T,N D E I,P A B D,N K M O,P G O T],[a1,a0,a2,a4,a3,a5,c4,f D J,a9,d1,a7,f4,b2,a F Q,f1,a6,c A K,d3,b3,f9,j4,g5,c A J,c Q O,a T I,a T S,f K D,g J O,j7,m9,d K F,u8,h E T,g2,n T D,h T E,a L B,c F R,n T E,e R D,d4,l T A,g J T,z9,i6,n O Q,z3,g D S,j T A]), ([P K Q R,P G R T,P M O Q,P E I L,P D F G,P R S T,N L O Q,P J K Q,P F J K],[a3,a5,g Q T,l T A,a6,c A K,i9,g J T,c A J,g D S,i6,g J O,z3,j T A]),
  ([P G R T,N B D G,P E I K,P M O Q,P D E F,N D G O,P E I L,P D F G,P R S T,P J K Q,P F J K],[a1,a0,a2,a4,a3,a5,d K L,a9,d1,f4,b Q M,b2,a6,i0,b3,f9,j4,o8,g J O,h B E,a T S,g9,d K F,h E T,n T G,c M K,e R B,i D B,j S T,j T L,g2,g D S,x2,l T M,h0,j T E,i1,h L M,t7]), ([N B D G,P D E F,P E I L,P F J O,P J K Q,P M O Q,P R S T,P E I K,N D G O,P D F G,P F J K],[a1,a0,a2,a4,a3,a5,i B T,a G F,n T I,a9,d1,f4,b Q M,b2,a6,i0,c A K,g J G,a G K,c D M,m O D,b3,i D A,f9,j4,h B E,h T D,e2,z9,i6,e O T,a T S,c Q O,h5,d K F,g O M,h E T,n O Q,z3,f A M,h T E,o1,j T M,m O F,g2,f G L,v7,t7,g I F]),
  ([N D F M,P E J M,N A D E,P M Q R,N M Q S,P I K M,N B D F],[a1,a0,a4,h S I,h S L,a9,d1,h0,b3,i K I,g2,t7]), ([N L O Q,N A D E,P F J L,P D E F,P E I L,P M O Q,N B D F,P I K M,N G R T,N E F K,N O Q S],[a1,a0,a2,a4,a3,a5,z3,f A M,a9,u4,b2,a6,c A K,m O D,j T B,j4,z7,m O F,c Q O,j T M,n T K,g L B,j T F,g F B,m A T,m B A,e O F,q9,n A E,g K T]),
  ([N J L O,N G R T,P G M Q,N K Q S,N K M Q],[a1,a0,a9,f4,e M R,e M S,m T A,n A O,m O F]), ([N G R T,P E F G,P E I L,P M O T,P D E F,P F J L,P M O Q,N B D F,N E F K,P R S T],[a0,a2,a4,a3,a5,c D M,c4,n O I,b Q J,a6,c A K,i6,m L G,z9,o8,g D Q,l Q A,n O Q,n T M,h B A,z3,n T L,f G L,h L M,l T M,j T F])
]
private def rsF14 : List (List Lit × List Cid) := [
  ([P E F G,P D E F,N B D F,P A B D,P F J K,P M O T,P R S T],[a1,a0,a8,a4,a3,a5,a K O,c4,n O I,n R I,n T B,a9,d1,u4,f8,b Q M,h A S,a6,j0,g F Q,d3,u2,f1,b3,b Q L,j4,o8,g5,c A S,g9,i K M,j9,n T F,d J B,d J E,n T O,n T J,g D S,n S L,v8,h5,l T M,c M K,e R D,n A K,e R B,l E I,e O F,j T E,m B D,h L M,j I F,l B G,j J T,i B R,i B S,h0,g2,i1,t7]), ([N E F J,N B D F,P R S T,P A B D,P M O T],[a1,a0,a8,a2,a4,a3,a5,n O I,n R I,n T B,d4,f4,f8,b2,i9,a6,u2,f1,d G J,g J G,f9,n T Q,j4,g S L,b L J,o1,j S E,g9,d T S,c F J,c G K,h E T,e R B,e R Q,c M K,m O D,n T G]),
  ([P D E F,N L Q S,N G R S,P G M Q,N G R T,N K M Q,N J M O,N B D F,N D G M,P E F J,N D E I],[a1,a0,a8,a2,a4,a5,i K L,a K R,f4,f8,b2,e J R,e J S,d I M,l9,m O E,m L Q,l L M,n I Q,e R T,z9,m T A,m K T,m O F,l O F,w9]), ([N I L O,N G R T,P G M Q,N K Q S,N K M Q,N F I L],[a1,a0,f0,e J E,f4,m T A,n A O,m O F]),
  ([N G R T,N B D F,P E F J,N D E I,P J K Q,P M O Q,P R S T],[a1,a0,a2,a4,a3,a5,c D M,a9,a7,u4,b2,f1,a6,c A K,z9,i6,b3,j4,g5,g R T,z7,c L E,c Q O,j7,n O Q,n T S,c F A,d7,j S L,u1,j S O,g8,n T T,h Q T,g S K,j T M,f A M,g I F,m O F,v7]), ([P I K M,P E F I,P A B D,P E I L,N K M O,P R S T,N B D I,P E F J,N A G M,P J O R,P E J M,P I L O,P G R T,N D G M,N E G M,P D I M],[a1,a0,b0,a2,a4,a3,u1,a9,a7,c G L,h2,a6,b3,j S O,m0,g8,h Q T,m9,a O G,i1,v8,a O F,j T J,j I O,j K E,h L D,n I T,e2,e J G,b B S,l E J,j K T]),
  ([P D E J,P K Q R,P J K Q,P A B D,P G R T,N A G M,P E J M,N D G M],[a0,g G T,a O G,h0,a O F,x2,h L D,v8,e2,j K O]), ([P E F I,P E J M,P J K Q,P A B D,N A G M,P G R T,N D G M,N K M Q,P E I L,N K M O,P R S T,N B D I,P E F J,P I L O,N E G M,P D I M,N O R S,N E G O],[a1,a0,a4,a3,c4,l A B,a7,j S Q,d G D,d3,l A A,n9,e Q A,o A B,c F R,e R D,o A D,d G M,h Q T,l K A,y1,f I B,h G Q]),
  ([P I L O,P E F J,N D G M,N J M O,P E I L,P J K Q,P A B D,N A G M,P G R T,N K M Q,N K M O,P R S T,N B D I,N E G M,P D I M,N O R S,N E G O],[a3,j T M,o A E,d7,n J R,i K L,l L M]), ([N D E J,P F I L,P M O Q,P R S T,N I L O,P J K Q,P D F J],[a1,a0,a4,a3,a5,a L E,a9,d R K,a7,f4,d G Q,a6,d7,b3,c F E,b I Q,j4,g R T,g S O,b O K,g9,b F T,d G D,j S L,u1,e R B,n J K,e O J,c M K,e Q Q,c A R,l K A,c B J,g G E]),
  ([N K M R,N E F I,P E F J,P R S T,P A B D,P G R T,P J K Q,N I L Q,P M O Q,N I L O],[a1,a0,a2,a4,a3,a5,c4,c I I,f4,g6,b2,d7,a6,q4,j4,g5,x9,g0,g9,i K L,z3,e R R,h F K,i6,m6,z1,h E O,l R J,e B Q,i I T,j K O,v4,f K F,n T E]), ([N B D G,P G R S,P K Q R,P J K Q,P R S T,N D G M,P E F J,N E F I],[a0,a2,a3,g B R,d7,a I B,n T E,e2,f K F,j K O]),
  ([P O Q S,P K M R,N B D F,N K M O,P R S T,P A B D,P G R T,P K Q R,P J K Q,P E F J,N E F I,N I L Q,P M O Q],[a0,a2,a4,a3,a5,g Q T,b2,d7,g M L,h F K,i6,b Q J,h E F,m6,o A J,b Q I,a B G,v4,q9,f G E,n I M]), ([P F I L,N B D F,P A B D,P J K Q,N K M O,P R S T,P E F J,P M O Q,N D E I],[a1,a0,a8,a2,a4,a3,a5,o A A,a9,f4,u4,f8,b2,a F Q,f1,d G J,a6,c A K,b3,g J D,f9,j4,o8,g5,g R T,g S L,z7,c A J,b E B,c Q O,g9,a T S,d G D,j S Q,d L E,j7,g G A,d J A,o A F,c F D,e R R,o A G,e R B,c O R,i1,c M K,j R T,a L A,d7,n5,g D S,l S M,l S R,o A I,o A K,z3,e S K,h E T,l T L,h E A,d K F,i I Q,d J I,c L E,v8,t2,j J Q]),
  ([N B D F,P A B D,P R S T,P M O T],[a1,a0,a2,a4,a3,a5,n O I,n R I,n T B,n T R,a7,f4,b2,n0,a6,a F Q,f1,d G J,d G K,c A K,o A A,w8,j4,o8,g5,g R T,z7,g S L,c A J,c Q O,g9,a T I,d G D,d L E,j7,g G A,o A F,b Q D,d O O,e J B,m9,g S Q,x9,n M F,v8,v1,e J K,j I R,l E L]), ([P A B D,P M O T,P R S T],[a0,a2,a4,a3,a5,n O I,n R J,n T B,o A M,b2,a6,f1,j4,o8,g R T,c Q O,g9,a F B,d G D,h J D,t8,n O L,a K M,n K D])
]
private def rsF15 : List (List Lit × List Cid) := [
  ([N F G R,N D F J,P D E L,N O Q S,P J O Q,P F J K],[a1,a0,a4,a3,f4,l S S,a6,h5,x9,i M E,u9]), ([N L O Q,P B D J,P M Q R,N I J M,N J M O,P D E L,P G M Q,N G R T,N O Q S],[u9,f A M,i O B,m O F,f T A,v7]),
  ([P F J K,N O Q S,P M O Q,P J K Q,N A B D,P R S T],[a1,a0,a8,a2,a4,a3,a5,a9,b6,f4,b Q M,l L I,h4,d0,a6,c A K,b3,j4,g5,g T O,h B E,h B R,c Q O,l2,j9,b K O,h A T,c E K,e O J,c T E,g3,e O S,o A Q,f Q Q,f Q R,z9,m O E,n O Q,c F A,i8,i K T,x1,h G F,o A R,g I L,e G O,m T A,m O F,n O T]), ([N G R T,N E L O,N E I L,P J K Q,P M O Q,N I J M,P R S T],[a1,a0,a2,a4,a3,a5,c D M,f4,b2,a6,c A K,j4,z7,c Q O,e O J,j7,m O E,e G O,m T A,m O F,n O T]),
  ([P L O Q,N O Q S,P R S T,P D E O,P J K Q,N E I L,N E F I,P B E F,P E F G,P M O Q,N I J M,P D E L],[a1,a0,b0,a2,a4,a3,a5,a M S,a9,c I I,f4,e E G,b2,h D B,a6,b3,c L A,b T R,c O S,j4,g I L,z7,h E T,x9,h7,g D B,g M I,c O R,c Q O,b I I,o A T,e O K,h D L,j7,e E S,f T L,n R J,l S G,l S R,m Q J,e A I,i I S,l S K,l S M,a R O,e E M,a R M,n B J,c T O,e I A,e3,i T K]), ([N O Q S,P M O Q,P R S T,P J K Q,N A B D],[a1,a0,a2,a4,a3,a5,o A S,a9,b6,a7,b2,y3,e0,c S O,h4,c S R,d0,c T A,a6,d4,b3,f9,g F G,c R O,g5,z7,b E A,a T I,a T S,i K L,l2,i1,e8,z0,h7,l L L,e Q T,e R B,h D M,c M K,n M T,o B A,e E I,u9,l L K,i M T,n L F,f S Q]),
  ([P E L Q,P J K O,P D E F,N J M O,N D G M,N O R S,N F G R,P B D K,N B G R,N D J O,P D E L],[a1,a0,a2,a3,j A G,a9,a7,i R F,a6,b3,e8,h D M,h5,h7,j A Q,b Q Q,u6,d4,e R B,i K L,l L L]), ([P B D J,P E L O,P O Q S,P R S T,N E I L,P M O Q,N A B D],[a1,a0,b0,a2,a4,a3,a5,c4,n M F,b6,a7,c2,b J L,b2,c I F,e0,h4,d0,a6,g D E,g M L,g T Q,h F K,i6,d3,e E I,h E F,j4,i A T,i B A,a T I,l2,i J G,i O B,g9,d D Q,i M T,b B L,e8,c E L,g J T,h K I,c T S,e Q A,f G E,i G I,i G J,o B D,e G Q,e G S,m Q O,m T G,e A J,n L M]),
  ([N B D J,N D G Q,N Q R S,P J K Q,N D G R,N A B D],[a1,a0,a3,c T Q,a9,b6,h4,j K O,b3,h G F,e R D,x1,j B F]), ([P M O Q,N A B D,P R S T,P J K Q,P G Q R],[a1,a0,a2,a4,a3,a5,c4,o B B,a9,c I I,b6,a7,b2,h D B,e0,h4,c T A,a6,d3,g D E,g M L,g T Q,h F K,i6,n M F,b3,h E F,j4,a K E,a T I,c T K,l2,b K R,g9,e8,f S J,c E L,g3,h7,b A T,j J D,e Q A,g J T,o B F,j5,i A T,c J K,i J A,h E B,e E I,o B E,b J M,d E O,e G M,e G S,a E O,j K J,l S L,m Q M,h G M,c T M,e A J,h E O,f G E,m R K,z1,i G G,l S G,d T B]),
  ([N E L Q,P M O T,P R S T],[a1,a0,a2,a4,a3,a5,c4,n O I,o A O,a9,b6,c2,g6,b2,n0,e G R,m L G,e0,h4,b3,g0,h3,o B G,g L S,g T D,g9,c L K,c8,n K L,c T I,g3,h7,f R O,n L R,l2,i8,i L G,m T G,d5,c T D,e G S,m M T,h E A,f Q R,e E E,l S J]), ([N D G M,P M O R,P R S T,P M O T],[a1,a0,a2,a4,a3,a5,c4,n O I,o A O,o B I,a9,b6,a7,b2,i5,h2,m L G,e0,h4,z8,d0,b3,m2,o B G,e8,l2,e F T,e K D,c8,e T G,j A R,h7,d5,i8,b O L,i L G,c K G,g B S,g T G,m M T,x1,c T D,c K F,g3,h G M,f Q R,f F S,l S O,l T E,i A Q,e E R,i J Q,i R M,h J T,f R G,i G L,f G E,m A K,m L B,e E E,l O J]),
  ([N B D G,P M O T,N M O Q,N A B D,N Q R S,P J K Q],[a1,a0,a2,a4,a3,c T I,a9,d F F,b2,y3,e0,g L S,b3,g M D,n K L,e R D,d5,z0,h7,n K R,l O O,h K M,f T T]), ([P M O T,P R S T],[a1,a0,a2,a4,a3,a5,c4,n O I,o A O,o B I,a9,b6,b2,n0,d3,m L G,e0,h4,z8,b3,m2,o B G,c L K,e F T,c8,n K L,o B K,e T L,h7,f R R,l2,i8,i L G,o B J,d5,x1,c T D,e T J,y9,g T J,m M T,m S M,n B T,h E S,c K K,g3,c J K,f Q R,h E B,l T F,e E F,i J Q,l R K,f R I]),
  ([P J M Q,P E K M,P F J O,P B D F,P D E K,P O R S,P R S T,N F G R,P M Q R],[a2,a4,l T F,b2,i J Q,m I M,i E F,g D J]), ([P I K Q,P B D J,N I J M,P O R S,P R S T,P G M R,P D F G,P J Q R,P E L Q,P D E L,P A E I,P J M O,P B D F,P F I K,P F J O,P D E K,N F G R,P M Q R],[a1,a0,a2,a4,a3,c4,l S J,b6,j7,a F G,c J M,e G E,f T O,b J I,a E K,o B M,i T R,l O F,i E I,f L E,f R E,g D J,d4,h I B,l Q S,f I R,h M I,m M Q,f G J,t1,i G T])
]
private def rsF16 : List (List Lit × List Cid) := [
  ([P I K M,P E L Q,P R S T,P J K Q,N F G R,P O R S,P J M O,P F I K,P M Q R,N A B D,N D G M],[a1,a0,b0,a2,a4,a3,a5,c4,f2,b O O,i L G,a9,b6,b2,h4,z8,d0,d3,e G J,l S Q,c T D,b3,m2,g G F,i8,i S I,h E S,c E M,x1,c B D,l S D,e Q D,h G F,i J G,c J K,h E B,e E F,l R K,o B O,c G F,l T A,m I J,t8,g D J,i E F]), ([P E L Q,P O R S,N A B D,P R S T,P J K Q,N M O Q,N F G R,P J M O,P F I K,N D G M],[a0,b0,a2,a4,a3,c4,c T K,t9,d0,d3,f A J,j7,o B Q,j A O,c F R,c8,e R D,m I J,f S E,g D J,i R E,i E J,b B M,c T S,b B L]),
  ([P O R S,N F G R,P J K Q,P R S T,N A B D,N M O Q,P J M O,P F I K,N D G M],[a1,a0,b0,a2,a4,a3,a5,c4,f2,c T K,o B R,b O A,b6,g6,t4,b2,h2,e0,h4,n B I,e G R,m2,e8,i K T,g0,h E S,e E Q,l T A,m I J,d4,f S E,i Q G,i Q K,l R L,m Q S,e A J]), ([N E L Q,N E I K,N F G R,P F I K,P J K Q,N Q R S,N L Q S],[a1,a0,a2,e G Q,e G S,g6,h E A,g0,e E E,l S J]),
  ([N F G R,N D G M,P J K Q,P R S T,N M O Q,N A B D,P F I K,P J M O],[a1,a0,b0,a2,a4,a3,a5,c4,o B S,b O A,a9,c I I,b6,f A B,b2,h2,y3,e0,h4,d0,d3,w0,b3,m2,e8,c K G,g B S,i5,l T E,z0,c K F,h E O,e K D,c8,b Q M,b O L,i8,i L G,l S G,d4,l S O,x1,c T D,z1,f T R,e E R,h G M,o B T,h J T,f F S,j A R,i A Q,i G L,i R M,f G E,m A K,m L B,e E E,l O J]), ([P M O R,P I K Q,N K M Q,P F I K,P O Q S,P B D F,P F G R,P R S T,P E L Q,P D E L,P D E I,P J M O,P B D J,P G M R],[a1,a0,a2,a4,f S S,c A M,b6,b2,i T S,g T G,g3,f Q L,f Q Q,f Q R,i3,m K T,m O G,e T O]),
  ([P G O R,P B D F,P F G R,P D E L,P E L O,P O R S,P R S T],[h A F,m O I,i L R,f Q R]), ([P I K Q,P E L Q,P F G R,P J M O,P R S T,P M Q R,P E L O,P J K Q,N D G M,P F I K,P O Q S,N A B D],[a1,a0,b0,a2,a4,a3,c4,a9,b6,q6,b2,j7,h4,c S R,d0,b3,c F R,i1,i S I,i8,i L G,c B D,x1,c T D,h G F,o D B,w0,o D D,b M G,m I D,m I M,n A M,i T S,l O F,e F L,i E D,f R E,g B M,h I B,l T Q,g3,h M I,i G R,f G J]),
  ([P E L Q,N D G M,N A B D,N M O Q,P R S T,P J K Q,P J M O,P F I K],[a1,a0,b0,a2,a4,a3,c4,o D A,b6,t9,t4,f A B,y3,h4,d3,c O J,f A J,i K T,b J O,d6,o D E,e R D,g T D,m I J,h R J,g B B,z9,e E E,i8,c8,i5,w0,c D D,c D E]), ([P O R S,N G R S,P G O R],[c D D,c D E]),
  ([N D G M,P F I K,N A B D,P J M O,P J K Q,P R S T,N M O Q],[a1,a0,b0,a2,a4,a3,c4,o D A,o D F,c I I,b6,g6,t4,f A B,y3,h4,e G R,b J F,d A K,i K T,g0,a J O,g T D,m I J,h R J,g3,g B B,z9,o D G,e G F,w0,i5,c8,i8,i L G,e E E,c T D,f Q L,f Q R,i3,m O G]), ([P M O R,P D G M,N A B D,P J M O],[a2,a4,a5,b2,f R O,g M A,c T I]),
  ([P B D F,P O R S,P R S T,P J K Q,P F J K,P D G M,P M Q R,N A B D,P F I K],[a1,a0,a8,a2,a3,a5,c4,f R D,b O A,b6,h4,i0,d3,a R G,y6,a Q B,m I J,c T G,e R D,n A M,f R S,i E A,x0,l M I,g B M,f Q J,l T Q,g3]), ([P F I K,P J M O,P R S T,P J K Q,N A B D,N M O Q],[a1,a0,a8,b0,a2,a4,a3,a5,c4,o D I,a9,b6,e L L,t9,f A A,b2,y3,e0,d3,i0,o D J,b3,f A J,a T G,b S J,w0,b D A,y6,c B Q,m I F,m I J,m I M,e R D,n A M,c F M,g E E,i3,l O F,x0,z0,g E J,d4,o D K,a B A,c T E,o4,j M B,f T I,a I O,i D I,i D Q,h G F,o1,x1]),
  ([P J M O,N M O Q,P J K Q,N A B D,P R S T],[a1,a0,a2,a4,a3,c4,o D L,a9,a7,b T E,b2,c I J,e0,d3,b3,d E T,h7,h G G,g E B,e8,e Q D,q2,l5,g M A,j M J,i D S,e T J,f T I]), ([P O R S,P F I K,N A B D,P D G M,P M Q R,P J K R,P J K Q,N J M O,P B D O,P R S T,P D F O],[a1,a0,a2,a3,a5,f T I,c4,g L K,b6,h4,a6,g M M,j M K,d3,l T Q,b D L,m S D,g3,e R D,j D M,l M I,c T D,f Q J])
]
private def rsF17 : List (List Lit × List Cid) := [
  ([N M O Q,N A B D,P J K Q,P R S T],[a1,a0,a8,b0,a2,a3,a5,c4,f2,o D M,a9,d F F,b6,a7,t9,y3,e0,h4,d3,d5,m S K,b3,f A J,g E A,h K A,i K F,l2,c O B,z0,h7,i0,e M O,t6,a I R,a S M,o D O,e S S,f R O,c T G,c T I,a Q B,g L S,a Q D,e R D,g J I,l O O,j S B,f T S,h F S,h K M]), ([N A B D,P J K Q,P R S T],[a3,a5,o D Q,a6,o B G,m I S]),
  ([P M O Q,P I J M,P R S T,P J K Q,N O R S,P F J M],[a1,a0,b0,a2,a4,a3,a5,f2,q8,c D R,a9,c I I,d1,e7,b6,a7,u4,l6,w0,b Q L,h D B,a6,h S E,c R F,c L S,e G A,m T O,o8,g5,g R T,g T O,g I O,c R M,c L R,e O F,h T D,l2,j S L,i J I,l L E,e M I,f1,d7,v1,h D M,i K L,i K M,h L O,c L A,d4,j9,n O L,d J B,h S K,m B B,g L B,e D E,j I E,v4,v8,i6,n T L]), ([N D G M,N B D F,P M O R,P R S T,P J K Q,N M O Q,P F J M,P I J M],[a1,a0,a8,b0,a2,a3,a5,q8,c Q M,d F F,d1,b6,a7,f8,f A B,c A O,f Q G,h S E,h S K,h T D,l2,g J I,c A M,a M F,u2,j S B,j S L,d7,g D L,i K L,d4,l M R,l O R,g E S,j J R,a I I,v4,v8,x4,z9,m O G,w9,e T B,l B B,j R E]),
  ([P F J K,P D E F,P E I L,P M O R,P I J M,P E F G,N A D G,P R S T,P D G O,N M O Q,P J K Q],[a1,a0,b0,a4,a5,f2,l O R,o D Q,c D R,a9,d F F,d1,b6,f A B,h A Q,t6,c A O,c R F,g E S,b3,h K K,f E F,c A M,c R M,h T L,i A E,g D L,h G B,l M R,a B R,h K F,g O E,j R I,g2,x4,n F S,i F Q,m6,l E R]), ([P D E F,P E I L,P J K Q,N M O Q,P F I K,P M O R,P F J M,N A D G,P I J M,P E F G,P R S T,P D G O],[a1,a0,a2,a5,c Q R,o D Q,o E A,b O A,t6,o5,t8,d4,g E A,f E F,a L E,b F F,i A B,g E S,z0,l O O,e R D,g G T,g L S,h0,h I D]),
  ([P E G M,P D E O,N M O Q,P F I K,P R S T,P I J M,P M O R,P B F G,P J K Q],[a1,a0,b0,a2,a3,a5,c4,o D Q,d F F,d1,f A B,b G D,g F M,d3,h S E,b G B,j6,f I I,g R L,l F Q,h F T,e R D,j R B,h K G,l O O,x4,i F S]), ([N B D F,N M O Q,P M O R,P I J M,P J K Q,P F I K,P F J M,P R S T],[a1,a0,a8,a3,a5,o D Q,o D T,b O A,d1,b6,f8,i0,f J Q,h S E,g J I,t6,h T S,j S B,a O S,f E F,o E D,i A E,j S L,d7,o E B,d6,d M K,h G B,d L Q,h T L,l O Q,g E S]),
  ([N B D G,P E I L,P R S T,P O Q S,P J K Q,N D F O,P B D F,N D G J,P M O R,P I J M],[a1,a0,a8,a3,a5,q8,a I F,h R B,a9,d F F,d1,a7,a F G,a6,e2,t8,b3,h T D,f T M,c Q O,i S A,b I B,j G L,u3,f Q G,a G T,f B R,f B S,y5,x4,m E D,m F T,g F M,w9,e T B,l B S,j R G]), ([P I L Q,P D E M,P A B D,P B D F,P E I L,N D F O,P B D G,P M O R,N M O Q],[b0,a5,l E R,f A B,c A O,a Q A,j G K,j J A,c A M,a L T,f B R,v4,f D G,l B I,a M J,m A M,l D I,f B A,m E B,i L S]),
  ([N J M O,P F I K,P J K Q,P R S T,N O R S],[a1,a0,a2,a4,a3,a5,c4,f2,q8,e S S,a9,d1,e7,b6,d3,e J S,e O K,c A O,b3,h S E,o D S,c A M,e S Q,o E E,f B F,t8,l O R,b R R,f B J,b R Q,i K F,i K J,f B M,f1,o E F,f D G,o E G,c F F,e R D,g T D,l T A,f B A,i J I,b L O,f M B,h I M,e2,i T I,j G T,m E B,f B R]), ([P B D F,N I K Q,P O Q S,P J K Q,P R S T,N F G J,P M O R,N A G J],[a1,a0,a2,a4,a5,c4,f2,q8,a9,e7,i5,w5,h J D,b3,o3,e Q L,t8,m0,l T A,q1,f B A,f B M,i J J,f M B,h I M,e2,i S A,j G T,f B R,f B S,m E D,m F T,w9]),
  ([N D F O,N B D F,P O Q T,N M O T,P D F M],[d J O,a S O,m E K]), ([P F G R,N D G O,P D F K,P O Q S,N E F K,N I K Q,P J K Q,P D E F,P E F G,P D F G,P R S T],[a2,g D R,g D S,z9,e B L,w9,i T D,m O G]),
  ([N D G O,P D F K,P O Q S,P J K Q,N I L Q,N M R S,P I K M,P F I K,P D E F,P E F G,P D F G,P R S T,P B I K,P F K M],[a1,a0,a2,a5,c4,q8,c I I,g6,i0,q4,c F G,h T E,i K M,g0,b9,l S G,z1,m6,h E A,e B L,i T D,j J M,m O G,v8]), ([N F M O,N I L Q,P M O R,N E F I,P J K Q,N D G J,P F I K,P R S T,N B D F,N M O Q],[a0,a8,a2,a4,a3,a5,c4,f2,q8,b R O,e L I,l O O,l O R,c I I,f8,i5,d7,c A O,c R F,l Q B,w5,d J A,d4,l L G,l O T,e K D,c8,m T M,c A M,c R M,a L E,b E B,q9,d Q T,g G T,a K I,h0,o E M,f D G,v3,h T E,z0,f J Q,h I D])
]
private def rsF18 : List (List Lit × List Cid) := [
  ([N B D G,N B D F,P J K Q,N I L Q,P R S T,N F G O,N K M O,P G M R,P B E F,N D G J],[a1,a0,b0,c4,f2,q8,v3,a9,c I I,g6,q4,e Q L,e R L,d4,b3,m T M,g0,d Q T,g K M,a K I,h T F,d J B,n F T]), ([N I L Q,P F I K,P J K Q,P R S T,N D G J,P M O R,N E F I,N M O Q,N F G J,N A G J],[a1,a0,a8,b0,a2,a4,a3,a5,f2,q8,a9,c I I,t4,f A B,i5,d7,c A O,c R F,b3,c F G,e K D,c8,m T M,c A M,c R M,o E J,d Q T,e E O,f8,o E O,a K I,h S M,b I B,g J I,g E S,f J G,j J R,o1,h T M,g D L,o E Q,f D G,v4,v8,o E M,z9,d D G,w9,l M T,m O G]),
  ([P D F M,P B D G,N B D F,P D E F,P I L Q,P F I L,P J M O,P J K Q,P R S T,P M O R],[a1,a0,a2,a4,a3,a5,f2,q8,c K G,a9,b6,q6,b2,i5,a6,f R O,c K F,b3,m2,m I L,e Q L,c Q O,z7,f D G,h B K,e T G,e T I,l O Q,o E K,f J G,g E S,j J R,a Q S,a I I,v4,v8,z6,x4,z9,m L B,m O G,l O K,w9,e T O,g E M,j R E,d4,l B B,j9,x1,h I B]), ([P B D G,N B D F,P M O R,P R S T,P J M O,P J K Q,P F I K],[a1,a0,b0,a2,a4,a3,a5,m1,f2,a9,d1,b6,f R L,b2,i5,a F K,a6,f R O,g A O,g A R,d T M,n2,b3,f O D,d T K,e Q L,g A E,z7,i L G,u1,l9,d7,o E R,o E S,a S I,a S K,h S J,h S L,q9,g2,b Q I,a K B,a R S,b Q R,h R A,l T E,a B R,h8,o1,f E R,f G L,a J F,t7,h0,i K I]),
  ([N G R S,N Q S T,N B D F,P J M O,P M O R,P F I K,P R S T,P J K Q],[a1,a0,a8,a2,a4,a3,a5,f2,q8,o E T,a9,d1,b6,f8,z9,b2,i5,a6,b3,g J I,w9,g M A,g R M,e Q L,c Q O,z7,l3,j6,h A K,l O O,h8,g F M,e T O,o1,u1,m K T,d7,l E D,l O F,g E S,g I B,l T E,l B B,f G L,t7,g2,h S L,h T M,j R E,i F M,x4]), ([P G R S,N B D G,N E F I,P J M O,P M O R,P R S T,P D F G],[a0,a8,a2,a4,a3,f2,g J T,u3,b2,i5,l T E,y5,g B S,g M A,d T K,e G A,b Q M,g G E,a I B,d4,l K E,e2,v3,b I M,b B O,z0,h0,j K R,h I D,f K F]),
  ([P E F J,N J O Q,P I L Q,N E F I,N B D G,N D G J,P J O R],[a3,v3,d7,d L Q,g E M,l O K]), ([N B D F,P J M O,P M O R,P J K Q,P F I K,P R S T],[a1,a0,a8,a2,a4,a3,a5,c K G,f2,o E T,a9,b6,f8,b2,i5,a6,c K F,b3,g J D,g J I,m2,f O D,g M A,g R M,m I L,e Q L,z7,l3,j6,e T G,h8,g F M,o1,u1,d7,o E R,o F B,g D L,m L B,o F A,o F D,d4,j S J,l M R,l T E,m O G,g D S]),
  ([P F I K,N O R S,P J K Q,P R S T],[a1,a0,b0,a2,a4,a3,a5,f2,q8,o E I,a9,e7,b6,w0,b2,a6,b3,i5,o F E,f O D,g R M,g T G,c Q O,z7,d T K,e K E,e Q L,h J D,o3,j6,j7,e T G,t8,m0,g F M,o E J,b Q K,l T E,m A B,f B A,f B M,g3,i J J,i R T,u2,f M B,l B S,h I M,e2,b B O,j I A,f B R,f B S,m E A,m F T,e T O]), ([N J M O,N O R S,P J K Q,P R S T],[a1,a0,e S S,f2,q8,o E I,a9,e7,a7,e J S,e O K,m S K,b3,f D Q,o D S,e I S,g8,m0,i A I,j A T,f E F]),
  ([N G R S,P I K Q,P E F K,P A B D,P B D G,P J M O,P M O R,P B F K,P F K M,N E J M,P J K Q],[a1,a0,a2,a4,a3,a5,c K G,g B J,a9,e7,z9,b2,a6,c K F,b3,m2,f O D,m I L,m K S,c Q O,z7,o3,f D G,e T K,g B L,e T G,e T I,m0,m L B,i T F,j A L,c D A,f E D,c D G,h T K,f D O,j K R,v8,m O G,e K L,e T O,l E A,j Q G]), ([P I K Q,P E F K,P M O R,P B D G,P R S T,P J M O,P B F K,N E J M,P J K Q],[a1,a0,a2,a4,a3,c4,f2,q8,a9,e7,b2,i5,a6,d3,b3,f O D,e K E,z7,o3,h S D,o F I,m0,v4,j J A,j K G,l E M,e K J]),
  ([N O R S,P J K Q,P R S T],[a1,a0,b0,a2,a4,a3,a5,f2,q8,o F F,o F G,a9,c I I,a7,w0,b2,c I F,a6,b M T,b3,c K G,i5,f O D,g M A,z7,b Q J,d E T,g8,h7,h E O,e G A,e K E,b Q I,h I J,h J I,h Q T,m9,t0,e8,f J Q,d A R,g I B,d E E,d F Q,i L B,h S D,o F J,b I K,e I R,v1,h E A,z9,v4,j I R,j J A,z1,l E O,e L F]), ([P B F I,N D J O,N K M Q,N K O R,N B D I,N D G J,N Q R S,P D E K,N J O R,N I R S,N M O Q,N L R S,P F I K,N B G O,P I L M],[a1,a3,a5,a G I,j F R,f A R,i E L,b O A,a K G,j F S,b J K,c K S,c D S,i B J,e A S,d I G,e J J,e8,a O J,j G E,d F Q,d L A,l E G,m Q S,e L D]),
  ([N D G R,P J Q R,P J K Q,P K Q R,P R S T],[a1,a0,b0,a2,a4,a3,a5,c J K,j K O,h F M,f2,q8,o F K,a9,e7,f4,f O A,g B R,g L S,g T D,m I J,b2,a6,h E B,e2,e R L,n B I,c R R,g9,b3,o3,f Q D,g D J,o D G,m2,c M R,a F T,h G K,h I M,m T L,j4,m0,h Q B,h E S,c M S,i J B,j I Q,f G E,f M K,c O G,c K Q,j G D,b I K,l T A,f A I,b J E,c G J,y7,v1,n9,t8,j7,d I F,c G I,i G Q,h J D,a O J,o F L,b R E,e6,d J O,j F S,l I O,a S F,l9,d7,l O K,i I T,m3,e D B,l R M,j G A,d J J]), ([N I K Q,P J K Q,P R S T],[a1,a0,a2,a4,a3,a5,c E A,c4,q8,o F K,a9,d1,a6,e Q E,w5,g9,b3,g B R,g L S,m I J,o F M,j4,y6,m O I,o D G,i0,v8,f K F,a I B,u8,e2,g2,i R E,h T E,c8])
]
private def rsF19 : List (List Lit × List Cid) := [
  ([P D O R,P F G O,N B D R,P D G M,N E F I,N B E I,P I K Q,P E I K,P E G O,P B E G,P O R S,P R S T],[a8,b0,a2,a4,a3,a5,a I T,i F O,f K S,c4,f2,a6,i D L,h M S,d3,e R L,c B Q,l B S,z0,d6,v0,i D I,e T L,j S E,j G M,g J L,a G T,f8]), ([N D G J,N B D R,P G R S,P R S T,P I K Q,P A B D,P O R S,N B D G,N A D G],[a1,a0,a8,b0,a2,a4,a3,a5,c4,a I F,z4,a9,d1,b6,a7,e L L,a6,g9,d3,m L I,e2,b3,u8,h I I,l3,h I J,b S K,j4,g2,x1,d E T,h D A,t9,i G E,c I E,f A I,n A M,c G D,g O M,x0,i B Q,i D B,c F R,g J B,y6,h T E,b J T,l K L,c B O,l F J,j6,l D G,i3,d7,g G E,b G J,i E R,o F Q,j M K,l B S,l M I,i O Q,g D K,l A K,l7,j M A,m F K,f8,f B Q]),
  ([P B E F,P F G O,N A D O,N F G J,N B D Q,P J K Q,P I K Q,N F G Q,N B D O,P F J O],[a1,a0,i D I,i D J,a9,b6,l A K,d4,b3,i F A,x1,h8,h G J,h R J,h O A]), ([N E F I,N E O R,P M Q R,N E G Q,P I K Q,N A D O,N F O Q,N F G J,N B D Q,P J K Q,N F G Q,N B D O,N G O Q,N J M Q,N J O Q],[a1,a0,a8,a4,a3,a5,a9,d1,d7,b3,h7,i3,l O F,l O J,o F S,z0,d L O,d L T,g D K,h O G,b E F,l M I,h M S,b G E,i E R,h T O,g2,n9,h I K,g E I]),
  ([P D G R,P G R S,P J K Q,P R S T],[a1,a0,a8,b0,a2,a4,a3,a5,b B B,f K F,f S J,j R O,j R R,c4,f2,q8,o F K,o F O,a9,c I I,a7,b T E,b2,a6,b B A,b D R,d3,m L I,b D J,g9,b3,c F G,b T D,m2,x4,b T L,j4,c A B,h E S,a J A,o F R,t9,c K S,a T D,a T K,g L S,i K B,i K J,j B B,j D S,j G B,f A I,g M J,y6,e K J,a O S,a S M,a G S,a I S,b D K,g M E,x0,c B O,g J B,g L K,f8,f K S,l K L,c6,l T Q,g J T,a E F,a E I,j6,l7,g G E,b G J,c7,h J A,d8,l F B,d E T,g8,b O J,h K S,h R G,d E E,d5,l D E,l E A,h M S,i D O,h G I]), ([N G O R,N A D O,P R S T,P I K Q,P A B D,P O R S,N D G J,P G R S,N D G R],[a1,a0,a2,a3,c4,b A O,a9,e7,q6,a6,m L I,h Q L,b3,m I D,c B Q,h Q M,w7,h Q K,o3,m0,i T F,a E E,h M M,o F R]),
  ([N A D O,P E F I,P O R S,P R S T,P I K Q,P A B D,N D G J,P G R S,N D G R],[a1,a0,b0,a2,a4,a3,a5,c4,o G B,a9,e7,a7,v9,b2,a6,g9,d3,m L I,b A Q,f Q D,g S I,b3,e8,m2,j4,b G D,d G E,l A A,d F O,a F D,h E S,t9,j S L,j I I,j S R,o3,c K S,m Q R,f A I,d5,d8,m0,e K J,j7,g8,j A L,b R J,h J I,h Q T,h M O,d A R,i Q O,h T K,l E A,j K S]), ([P G O R,N D G O,P E F K,P A B D,N D O R,N B D F,P I K Q,P E F I,P O R S,P R S T],[a1,a0,b0,a2,a4,a3,a5,b A L,f Q D,g S I,m M R,c4,a9,e7,a7,f4,b2,a6,g9,a F F,b G D,d G E,c D K,d3,b3,l A A,l A E,m2,j4,a F B,j S L,j I I,h E S,t9,o3,d5,d8,c K S,m Q R,f A I,m0,g8,e K J,j7,j A L,h J I,h Q T,b R J,h Q B,d A R,i Q O,h T K,l E A,j K S]),
  ([N D G O,N B D F,P J K Q,P E F K,N D O R,P E F I,P R S T,P D F O],[a1,a0,a2,a3,c4,q8,o F K,o F O,a Q S,g6,q6,a6,d3,o G E,c B Q,l R A,m I D,q9,e K J,i T D]), ([N F I K,P F K Q,P M Q R,P R S T,P A B D,P D G O,N D G R,P E J M,N B D F,N D G J],[a1,a0,a3,a5,d I M,b M T,a9,a7,b Q J,b3,b Q I,g8,q9,h Q T,m9,j I M,n1,f D J,i L F,i S L,t1,c B D,m M Q]),
  ([P E F I,P G R S,P J K Q,P R S T],[a1,a0,a8,b0,a2,a4,a3,a5,c4,q8,o F K,o F O,o G A,a9,d1,a7,q6,b T E,b2,a6,d3,m L I,g9,b3,b A T,j4,a T M,t9,e8,o G D,f A I,g1,d F O,d F R,f K S,f8,g R E,d J Q,o G F,b A J,b A Q,m I D,m I M,e K J,l E A,o G G,d8,l F E,l F J,i3,l O F,a M L,j J B,b J T,i E O,h S B,f L R,g2,n9,h O O,i K A,h I A]), ([P F J K,N F M Q,P R S T,P J K R,N D G R,P D E F,P F G O,P I K Q,P J L S,N F G Q,N B D F],[a1,a0,a5,j J I,a9,b6,d J B,b3,h R A,h8,l A K,l B B,g D K,g D O,j I E,l Q J,m B B,m M Q]),
  ([N F K L,N F G Q,N D G J,P D E F,P F J M,P R S T,P J K R,N D G R,P F G O,P I K Q,P J L S,P A B D,N B D F,P M Q R,P D K M,N E F K],[a0,a5,q9,d L S,a S I,j J S,o G J,d4,v3,i K L,n1]), ([N B D F,P J K R,N D G R,P D E F,P F G O,P I K Q,N J M Q,N D O R,P M Q R,P R S T,P J L S,N D O Q,P J L Q,N D G J,P F J M,P A B D,P D K M,N E F K,P G Q R],[a1,a0,a8,a4,j L B,b A T,a9,d1,b6,f8,c F R,b3,j J E,o G K,b Q I,b Q J,j B K,o G J,h R A,b L S,j J S,h8,h S L,o1,l E D,g2,f G K,h S I,t7,h0,i K I]),
  ([N F G Q,N E F G,P E K Q,N D F G],[a1,a0,a3,i R J,c2,v1,l A O]), ([P D G O,P G R S,P R S T,P J K Q],[a1,a0,a8,a2,a4,a3,a5,c4,q8,o F K,o F O,o G A,o G I,a9,c I G,d1,b6,u4,q6,b T E,b2,a6,t6,d3,m L I,y6,b A K,u3,d7,b3,j K B,j L F,b A T,m I D,b D L,y5,h7,v0,a T M,d T L,e G D,e K J,n A K,n A M,i3,e T L,o G B,b D G,j B D,e O F,x0,m I M,a E G,l O F,o G L,f A T,a K M,a R A,o G M,d S J,l7,f M K,m F K,h G D,f B Q,m0,i R T,b S B,f M O,a F A,h O R,l3,i E Q,h8,g2,l D G,l E D,h L A,h O S,d5,t7,i O S])
]
private def rsF20 : List (List Lit × List Cid) := [
  ([P F G Q,N D G O,P R S T,P I K Q,P O R S,P A B D,P G R S,N D G R],[a1,a0,a8,a2,a4,a3,a5,c4,a9,e L L,b2,a6,m L I,b3,b S J,l7,j J E,b S Q,f M K,h D A,h G D,c I E,m0,c G D,i T F,i M A,c B O,h A F]), ([P F G O,N F G J,P I K Q,N F G Q,N D G O,P D E F],[a1,a0,a3,a Q S,i Q F,b6,a Q T,l A K,g3,u2]),
  ([P B D F,P D J K,P R S T,P O R S,P J K R,P A B D,P D F G,N A G O],[f B D,h Q A,m F G,j E M]), ([P G R S,P J K Q,P R S T],[a1,a0,b0,a2,a4,a3,a5,c D M,c4,f2,q8,o F K,o F O,o G A,o G I,o G O,a9,d1,e7,b6,b T E,b2,a6,d3,m L I,g9,d7,i0,o G Q,b3,m2,j4,b L D,h7,h E S,t9,o G R,b O R,l O O,c K S,f A I,b L R,i3,b O Q,i Q J,l O J,j7,c B O,i Q G,b R J,c F R,f Q D,d4,l L R,a F D,b Q K,j9,m T T,o3,x0,m0,i J J,j A L,g J T,h Q B,l T F,e2,o G S,h R A,h8,o1,l B B,l E D,j J S,n G T,h S L,d5,g2,d Q O,i Q O,t7,f G O,h Q F,m F G,l G I]),
  ([N D G R,N F I K,N J M Q,P M Q R,P R S T,P A B D,P F K Q,P D G O,P G J R],[a1,a0,a3,a T Q,a9,a7,b3,d R S,h7,f B E,e8,o G G,d F O,l E A]), ([N D G J,N I J M,P E J M,P R S T,P D G R,P O R S,P A B D,P D G O,P B F I,P A F I],[a1,a0,a3,a5,a7,h I J,h Q T,m9,a E E,n1,f D J,f K S,b A I,j L Q,m M Q,t1]),
  ([N I J M,P E G O,P B E G,P A F I,P E J M,P R S T,P J K Q,P D G R,P D G O,P B F I],[a1,a0,a2,a3,f2,q8,o F K,a7,a6,e O K,o I B,j D S,b D L,f E L,f K S,i D O,h M S,h G I]), ([P I J M,P B F I,P J K Q,P A B D,P M Q R,P D F I],[a1,a0,a2,a5,a7,i A I,i L F,f E J,n1,j B S,m9]),
  ([N F G O,P J K Q,P R S T],[a1,a0,b0,a2,a4,a3,a5,c4,q8,o F K,o F O,o G T,a9,a7,u4,q6,b2,a6,d3,g9,c D D,z9,o D G,b3,m2,j4,o2,c O A,c B Q,m I D,m I O,t9,x0,i3,e K J,f A I,b T F,d E T,g8,d R S,h7,m I M,h Q T,f B E,o I E,q9,d5,i T D,j A A,j A J,o I A,f E A,a O I,h R L,g J B,d L S,l K L,l D E,l E A,h R G,o I D]), ([P D G J,P B F I,N I J M,P R S T,P J K Q,P D G R,P D G O,P E J M],[a1,a0,a8,a2,a4,a3,c4,f2,q8,o F K,o I F,a9,a7,a J Q,g L S,j B S,j D S,l5,g L M,a6,e O K,b3,i B O,n A M,e Q L,e T M,f E L,g A T,g J B,x0,f E J,i D O,l K L,i A J,h0,h R G,d E T,l D J,o I D]),
  ([P B F I,P E J M,P R S T,P D G R,P D G O,N I J M,P J K Q],[a1,a0,a3,q8,o F K,o F O,o I G,a9,a7,a6,o I B,b3,m9,d E T,h M F,i F K,f G J,a K K]), ([P B D G,N D G M,P E J M,N I J M,P R S T,P J K Q,P D G O,P D G R],[a1,a0,b0,a2,a4,a3,c4,f2,q8,o F K,o F O,o G T,a I G,b A I,o I I,a9,d1,u4,q6,a F L,i B M,a6,d3,n2,f D F,f D G,f D J,h M F,h O R,f E M,b3,n E E,v0,m I D,m M Q,f G J,f M O,j L S,g8,c F R,e T L,n A K,t1,l F J,e O F,i I A,j L Q,d7,a J L,h0,d G O,i K O,h8,l D A,b F D,l T T,m A J,o1,j L G]),
  ([N E G M,P E I K,P I K M,P G M Q,P F G O,P A D E,P O R S,P R S T,P E G O,P F I K],[a1,a2,a3,c4,u1,q6,d G D,d3,d7,f G S,h O S,f G K,m G G,f M O,o1,e T L,l T T]), ([N D G M,N D G J,P E J M,P R S T,N I J M,P J K Q,P D G O,P D G R],[a1,a0,a8,b0,a2,a4,a3,c4,f2,b G S,o F K,o F O,o G T,o I F,o I I,o I J,a9,d1,b2,a6,d3,e O K,y6,d K G,d K J,h S O,x2,h T G,b3,g S O,c B Q,m I I,c B J,h0,d B B,h8,g8,t9,e Q Q,i1,l D J,a B S,f A I,h T E,m I M,g2,v7,l O F,t7,h S S,o I K,n9,l J G,l K O,l L B,j9,f L R,f F G,h I A,a J I,h O O,a F G,f8]),
  ([N D E G,P D G M,P F J M,P J M O,P I K O,P O R S,P R S T,P J K R,N D G J],[a1,a0,a2,a3,a5,a9,d1,j6,b3,l K L,f L R,g J B,h O Q,i B Q,u8,g2]), ([P D O R,P B E F,N E G J,P E F O,P E G M,P O R S,P R S T],[a5,f K S,f T I,h M R,i D L,d A E])
]
private def rsF21 : List (List Lit × List Cid) := [
  ([P E G M,P D J K,P J K R,P R S T,P A B D,P F M O,P G J L,P J L S,P G Q R,P D E G,P O R S,P I K Q,P E I K,P D E F,P F I K],[a8,b0,a3,a5,c4,g F I,a6,g F L,i O Q,d3,t9,g L K,f A I,c6,g F R,l B G,l M I,g D K,d L O,l A K,o I O,j L K,j M A,m I T,f8,f B J,f B Q,j E I,m F O]), ([N D G J,P E J M,P D G O,P R S T,N I J M,P J K Q,P D G R],[a1,a0,a8,b0,a2,a4,a3,a5,c4,f2,q8,o F K,o F O,o G O,o I F,o I I,o I L,a9,d1,b6,u4,q6,b2,a6,d3,e O K,y6,z9,b K F,b L Q,a T F,n1,b3,g5,c B Q,m I D,c O A,m I G,f E A,d J T,l3,g8,t9,v0,n A K,x0,c G D,e2,h8,f A I,c F R,e O F,l D G,m I M,m J B,v7,l O F,o I M,a M I,g J B,b J T,l F J,d7,o I Q,l B S,f J T,j M K,j R G,u8,x4,g2,o F Q,h T R]),
  ([P E J M,P D G R,P J K Q,P D G O,N I J M,P R S T],[a1,a0,a8,a2,a4,a3,a5,c4,f2,q8,o F K,o F O,o G A,o I F,o I I,o I R,a9,d1,u4,q6,b2,a6,d3,e O K,y6,g9,z9,b L Q,a T D,l5,g L M,h2,j D S,b3,c R O,i O M,i Q B,c B Q,c O A,a T B,e Q J,m T O,e T L,b D L,f E L,g8,b D M,g J B,g L K,x0,e O F,g M E,f K S,i D O,b D O,b J T,c6,b T F,l K L,c E Q,l O F,a D M,a J L,h0,x4,l F J,l F O,j6,e Q D,h8,l B J,l D J,d B D,b T M,o F Q,g E J,d A D,d M A,h M R,o I Q,d L O,h T R,h O G,g2,h I K]), ([P D O R,P B E I,P G Q R,N E G Q,N E O R,P J K Q,P R S T,P D Q R,N E F L,P D G O],[a1,a0,a2,a4,a3,a5,c4,q8,o F K,o F O,o G T,o I F,b6,b2,a6,t6,d3,b D Q,f E M,f K S,y6,z9,m2,b D O,a I G,a E I,c O A,b K T,m I O,x4,l3,h K T,x0,c J F,a J A,h J G,i Q A,d A A,g L K,l T Q,h R J,o F S,i F R]),
  ([P D G R,P D G O,P R S T,P J K Q,N I J M],[a1,a0,b0,a2,a4,a3,a5,c4,f2,q8,o F K,o F O,o G A,o I F,o I S,a9,b6,a7,e L L,g6,q6,b2,c I F,a6,d3,e O K,y6,z9,b I R,d G Q,j S S,b3,b S J,b I T,z7,m I D,c O A,y4,b I K,t9,g0,e K J,e F L,a M I,v1,f A I,e L D,b T F,g J B,m I F,m I M,a T O,c E M,b J D,l E A,l E B,l E D,e Q D,b F S,a L M,a M Q,h8,b D F,b T M,o I T,j M I,l3,e8,n1,f D J,h O R,h7,b A I,f M O,l O F,m M Q,l T Q,e F S,g3,j M D,f A T,h R A]), ([P D G O,N I J M,P J K Q,P R S T],[a1,a0,a2,a4,a3,a5,c4,q8,o F K,o F O,o G O,o I F,o J A,a9,c I G,e L L,u4,q6,b2,a6,d3,y6,z9,b A K,d D L,d K Q,b S J,j K B,m I D,c O A,b D L,f J M,a F L,n1,h O R,v0,d T L,e G D,e K J,n A K,x0,j O B,n E E,f M O,c F R,e T L,b D G,b J I,b R J,e O F,b T F,b G K,m I F,m I M,d I I,c E M,o I A,a M M,e Q D,u1,l O F,l K S,b T M,d7,v1,i K M,i S G,o G L,l T T,f A T,i J F]),
  ([N D G O,N G R S,N G O R,N L S T,P E K Q,P I L Q],[a1,a0,a3,d K M,u4,a6,a F L,c B Q,j F B,i S T,l K S,v1]), ([P B D G,P J K R,N G R S,P J L S,P A B D,P F G O,P I J M,P O R S,P R S T,P I K Q,P D G O],[a1,a0,a2,a4,a3,a5,c4,a I G,f D F,h O R,a9,e7,b6,a7,a F L,n1,d3,f E M,v0,f M O,b3,f D Q,b O G,n E E,e T L,m0,b O F,j S L,i S Q,d7,l T T,i K L,i J I,j S B,d4,f A T,j L G,j9,m A J,d J B]),
  ([N D O R,P J K R,P R S T,P A B D,P F M O,P J L S,P D E G,P O R S,P I K Q,N E O Q,N B D G,P D G M],[a1,a0,b0,a2,a3,c4,h B J,a9,b6,a7,j M I,a6,d3,b3,a I F,d J T,l3,m9,j4,e2,m J B,h8,g8,t9,l F J,f A I,d7,j M K,o I Q,l B S]), ([P J K Q,P R S T],[a1,a0,a2,a4,a3,a5,c4,q8,o F K,o F O,o G T,o I F,a9,c I I,d1,b6,a7,u4,q6,b2,a6,d3,z9,o D G,b L Q,b3,c F G,m2,c O A,c B Q,m I D,x0,e G D,n A K,e O F,o J D,a T J,t6,o J B,h S E,o J E,a O S,h T D,g J B,b J T,l K L,j6,o J F,b D Q,f E M,f K S,b D O,a I O,a I R,a D M,x4,e2,i A E,i A I,h8,g8,l D G,l F J,d B D,o F Q,d M A,h T Q,m J B,o I Q]),
  ([P E G M,N G O R,N E F I,P D O R,P O R S,P R S T,P J K R],[a1,a0,a8,a2,a4,a3,a5,f K S,f T I,j R Q,c4,f2,h9,c2,u3,b2,d7,g S B,h O J,i D L,d3,b D J,l4,y5,b F R,f9,d A D,a E I,e S T,i O Q,h K Q,g F R,g L K,h0,l G K,h M R,d L O,d L Q,g D K,l M J,m3,m I Q,h3,d E F,g F J]), ([N B E F,N F O Q,N M O R,P D G O,P R S T,N G O R,P J K R,N A D O,P B E G,N E F I,N A D G],[a0,a2,a4,d L T,h9,z0,d L Q,b T F,c J L,h M S,b T M,b E F,l I B,n I G,h0,l5,h I D]),
  ([N F G O,P B E F,P E I K,N B D M,N M O R,P D G O,P R S T,N E F I,N B D G,N A D G,N G O R,P J K R],[a0,b0,a2,a4,a3,o I F,e A D,l Q S,e K O,b T F,a6,c J L,h G B,d4,i A D,j4,b T M,v3,l5,c8,n I G,i A F,b E R,d6]), ([P A B E,N A F G,P J K R,N A D O,P B E G,N G O R,N F G J],[a0,h M S,h I O,l I B,h0]),
  ([N F O R,P E I K,N M O R,N E G M,N G M Q,P J K R,N A D O,N B D O,N G O R,N B D M,P D G O,P R S T,N E F I,N B D G,N A D G,P D J K],[a1,a0,a8,a2,a4,a3,a5,d M D,c4,j E M,b G M,c2,l T Q,b2,a6,d3,a D T,f9,c6,d B T,o J J,o J K,i D I,d T T,h O L,i D Q,o J L,h R J,d6,z2,m3,m I Q,h3,d E R,g J F]), ([P E I K,N G M Q,N E G M,P O R S,P R S T,P J K R,N A D O,N B D O,N B D M,P D G O,N E F I,N B D G,N A D G],[a1,a0,a2,a4,a5,d E G,c4,y6,c2,i A K,t6,c A K,g9,a D K,d3,a I B,e2,o J M,g L K,a S M,i Q E,c8,h3,i K G,m3,u5,z2])
]
private def rsF22 : List (List Lit × List Cid) := [
  ([N G M Q,N A D G,N B D O,P O R S,P R S T,N A D O,P J K R,N E F I,N E G M,N B D M,P D G O,N B D G],[a1,a0,a2,a5,y6,o J O,a9,b6,b T F,h E B,b3,b T K,e E F,x1,h7,c J J,a E K,h I I,l Q O,i Q A,h O G,g L K,d T T,l T Q,h O L,h I R]), ([N E I K,N G O R,P J K O,N A D O,N J O R,N B D O,N F G J,N E F I,N K R S],[a1,a0,a2,a4,a5,e E F,a9,b6,i D S,b3,x1,h8,h7,a E K,h G M,h R J,l Q O,l R K,h O D,h O A,h O I,h G J,d4,i B K]),
  ([P F G O,N E O R,P J K R,N E G M,P I K M,P I L Q,N M O R,P D G O,P R S T,N G O R,N A D O,N F O Q,N E F I,N A D G,P E F G,N B D O],[a1,a0,a4,a3,h9,h O G,i D I,a9,d1,d7,d E B,o J J,b3,l O A,h T R,g E I,g2,h I K]), ([P D G M,N E F I,P R S T,N B D G,P J K R,P O R S,N B D R,P D O R],[a1,a0,a8,a2,a4,a3,a5,c4,f2,h9,c S F,a I T,f K S,c2,u3,b T F,h E B,b2,a6,i0,g M M,d3,l4,c J L,v5,j R K,h O F,y5,c M R,m2,y6,e S T,b T M,a I R,a M I,e M G,h E S,c B Q,m I I,o J I,g J B,c M J,o J Q,c M F,c B A,j G M,g M T,g O A,a G T,e Q Q,z1,f8,m6,a Q R,g J D,g J L,g L K,o J R,c6,o1,o J S,z6,o J K,d L Q]),
  ([N G O R,N F G O,P E I K,N B D M,N M O R,N E F I,P R S T,N B D G,P J K R,N A D O,P I L R],[d K M,l Q Q,a E E,d L Q,o J K]), ([N F G O,N D G M,P R S T,P D J K,P J K R,N A D O,P O R S,N B D G,N B D M,N E F I,P D J M],[a1,a0,b0,a4,a3,a5,f2,o I F,g O R,a T E,a9,d1,b6,c2,d7,a6,b L R,g9,e R L,n B I,b3,l3,j4,h T F,h8,d R A,o K A,y6,i R E,c8,h3,h T E,i8,o1,c I A,g2,d Q O,f1,l D Q,i1,t7,f G O,h O E,m F G,l G I]),
  ([N E F I,P J K R,P R S T,N B D G,P D O R,P O R S,P A B D],[a1,a0,b0,a2,a4,a3,f2,h9,b D Q,c S F,f K S,f T I,a9,d1,b2,d7,e R L,l4,b D O,j R K,b3,x4,a I R,i G A,o J T,a I B,a T I,d K I,d K J,e2,d L K,o K B,h A F,b A O,d K M,m I I,a E E,u8,g2,h T E,e Q Q,c B J,h A D,m M Q,g D O,j S E,j S F,n M D,h0]), ([P K M O,N G O R,P E F I,P F J O,N A D O,P O R S,P R S T,N B D G,P D J K],[a1,a0,a2,a4,a3,c4,d K M,b6,a7,c2,b2,l5,g R G,i O O,a6,d3,a E E,b E L,f9,m9,j6,g J B,g Q R,g F J,b J T,n9,h I E,y1,j R S,l F K,m I Q,m3]),
  ([N D E O,N A D G,P I K M,P J K O,P D M O],[a1,a0,a2,a3,a O S,a9,d1,i O L,h S F,b3,u8,g2]), ([P F G O,P E F I,N A D O,N B D O,P J K R,P O R S,P R S T,P D M O,N B D G],[a1,a0,a8,a2,a4,a3,h A F,c4,h9,a I R,g Q D,a9,b6,a7,c2,b D T,b T F,a6,d K M,d3,i A K,b3,b E L,b E G,g Q E,i D I,b T K,j4,a E E,a I B,b E F,b K S,c J J,e2,o K E,c8,h3,o K F,e L D,m3,g J B,b J T,l K K,l K L,l F K,n9,h O B,y1,h R G,i A J,h M S,d E T,d A A,h G I,l D M,i A G]),
  ([P B E J,P F L Q,N A D O,N A G J,N K R S,N B E F,P E F I,P I K M,N J K Q,N G O R,N B D O,N B D M,N E G J],[a1,a0,a4,a5,a J K,e D Q,a9,i A G,i D L,b3,l D M,u1,d A A,y7,h J G,h M S,h8,l1]), ([N F I K,P E G O,N A D O,N E G J,N B E J],[a1,a0,a9,a7,b3,d E T,g8,h G I,h R G,h M S]),
  ([P F I K,N F I L,N E G J,N A D O,P B F J,P E F I,P I K M,N B D M],[a5,u1,i A J,h O J,y1,h I L]), ([N F I K,P I K M,P J K R,N A D O,N E G J,N A G J,N K R S,N B E F,P E F I,N G O R,N J K Q,N B D O,N B D M,N Q R S,N M O R,N A D G],[a1,a0,a2,a4,c E D,b5,c2,c E B,d F A,h I J,l5,h3,e L D,o K I,h0,o K J,l I B]),
  ([P I K M,N E G J,N F G O,P R S T,P D G O,N M O R,N A D O,P E F I,N B D M,P J K R,N A G J,N B E F,N G O R,N B D O],[a0,a2,c4,o I F,a E E,l Q S,b T F,h E B,d3,c J L,n9,o K L,b T M,g Q L,o K K,n I G]), ([N E O R,N G O R,P E F I,N B D G,N F G O,P R S T,N M O R,N A D O,N B D M,P J K R,N A G J,N B E F,N B D O],[a1,a0,a2,a4,a3,d K M,c4,l Q S,a7,c2,l K L,b2,a6,a E E,d3,n9,j6,o K M,f9,b J T,e Q J,g F J,l5,h I E,m9,y1,j R S,l F K,m I Q,m3])
]
private def rsF23 : List (List Lit × List Cid) := [
  ([N G O R,P E F I,P O R S,P R S T,P D M O,N B D G,N A D O,P J K R,N B D O],[a1,a0,a2,a4,a3,g Q D,d K M,a E I,a I R,o K G,a7,b T F,a6,a E E,h K T,i A K,b T K,j4,a E A,h R O,c J J,d D Q,o K O,g J B,i O O,o K F,c8]), ([P J K R,P A B D,P O R S,P R S T,P D O R,N B D G],[a1,a0,a2,a4,a3,a5,c S F,o A O,f E M,f K S,o K D,a9,a7,b2,a6,g9,j R K,b3,m2,j4,a I R,o K Q,i A K,y6,g S I,a I B,a T K,b G D,e2,m9,i R E,g8,c8,u1]),
  ([P E F I,P K M O,N A D O,P O R S,P R S T,N B D G,P D J K],[a1,a0,a2,a4,a3,c4,b6,a7,c2,b2,l5,g R G,i O O,i R E,a6,d3,b E L,f9,m9,j6,g J B,a E E,y6,g Q R,g F J,b J T,n9,h I E,y1,j R S,l F K,m I Q,m3]), ([P B F J,N A D G,N E F I,P K M O,N B D G,N B D J,N B D M],[a0,a2,a4,a3,a G L,g B E,l5,d7,d4,a L E,v3,g G O,z0,h0,h I D]),
  ([P A B D,P D O R,N B D G,P O R S,P R S T],[a1,a0,a8,b0,a2,a4,a3,a5,b D Q,f E M,f K S,j R Q,c4,o A O,h9,o K R,a9,c2,b2,g9,b D O,d3,b D J,n B I,c I R,x0,f9,b D I,x4,a I R,e O D,m T T,b D B,l5,i D T,a I Q,b B T,a K J,d B B,i O O,i Q E,i R E,o K S,a D M,a D T,a E E,b A K,y6,d7,d B T,o K T,g J F,a D F,a K D,n9,d Q I,g K G,y0,d D D,h O A,l Q E,d O G,d O I,m M L,m I Q,c A E,g D O,m3,g J T,b M M,l G A,l A L,d B R,n M D,g G O,h0]), ([P D O R,N B D G,P O R S,P R S T],[a1,a0,a8,b0,a2,a4,a3,a5,f K S,f T I,j R Q,f2,o L A,a9,b6,a7,c2,a6,g9,b D J,e R L,y3,a B I,c S O,c T A,c T I,c T L,b3,j4,a E I,a I R,a B F,g F G,g J B,l5,i K J,y6,h K D,h K E,i A K,d A E,c8,h3,m T T,a D S,a S M,h G M,h G O,i D L,h K B,d F J,d F K,a A S,g L K,x1,d E T,d F I,o K Q,o4,c6,l Q O,i D Q,o J S,o1]),
  ([N F J K,N D G J,N E F I,N B D G,N J K Q,P I L Q],[e B A,l O A,v3,d L Q]), ([N D G O,P I L Q,P R S T,P D E F,P O R S,N K R S,P I K M,N B D G],[a1,a0,a2,a4,a3,a5,h9,d K M,o L B,x0,a9,d1,b6,i0,f Q D,h A F,j M I,b3,h T E,b L R,l3,g2,d Q O,h8,i8,o1,f1,l D Q,i1,t7,f G O,h Q F,m F G,l G I]),
  ([N D G M,P I K M,P F G O,P O R S,P R S T,P F I K,P I L Q,N G O R,N K R S,N B D G,P D E G],[a1,a0,a2,a4,a3,h9,d K G,h T E,n E E,a9,d1,b6,h2,d Q O,b3,l3,g2,h8,i8,l1,f1,o I K,l D Q,t7,i1]), ([N E G M,N G M Q,P J L Q,N D F J,P A B D,P F M O,N D O R,P J K R,P I K M,N B E I,P I L Q],[a1,a0,a8,a3,a5,l D B,z2,a9,e7,d G O,d6,f1,b3,a R F,j L M,h8,h0,i K G,h G T,f B J,f8,l9,f I M,l M J]),
  ([N E J K,P E G M,N B E I,N E G J,N J K Q,P I L Q],[a5,d M R,l D Q,a J K,d6,f E T]), ([N K M O,N E F I,P O R S,N B D G,P R S T],[a1,a0,a8,a2,a4,a3,a5,c4,f2,h9,o L B,a9,b6,c2,u4,u3,d7,g9,d3,e Q L,m T T,c E D,l4,b3,m T M,m T O,y5,h3,x0,e Q D,e S T,h7,e O B,e O F,g F G,m3,b T F,j M I,o L E,b T M,a I F,c T I,d J T,l3,o L D,y6,e2,j M B,l R T,l Q S,o L F,j M K,o L G,f G R,i O Q,j L K,o L I,l Q J,m I T,j L M,g D K,d B R,l A M,j M A,f8,f B J,f B Q,j E I,m F O]),
  ([P I L Q,P E J L,P R S T,P D E M,P A B D,P D F O,P F M O,N D O R,P G Q R,N G M R,P E I L,N E F G,N E G K],[a1,a0,a8,b0,f2,h9,l A L,l B L,a9,n B I,v5,j M A,e O D,m J A,f8,f B J,f B Q,a L R,m F O,l G G]), ([N D E J,P D E M,P K M O,N B D G,N G O R,N E O R,P R S T,N D O R,N G M R,N E G K,P D E F,P J M O],[a1,a0,a8,b0,a2,a4,a3,a5,c4,f2,h9,a L E,a L I,a9,d R K,b6,c2,l5,m G R,c S R,d G B,d G O,d G S,d I G,d3,n B I,c E D,t8,j S K,j T T,d K D,b G O,e O D,e Q D,l M B,a L T,l G B,l G O,l G S,b T M,b Q S,f G R,j L I,b F D,l Q K,g D K,o L K,m3,l K Q,l K R,m G T,e O A,d B S,d K F,d T S,z1,n B G,g M J,g J F,e Q F,f8,l K T,f B J,f B Q,j E F,m F O]),
  ([P E G M,P K M O,P R S T,N M O R,N B D G,N G O R,N E F I,P J M O,N E O R,N D O R],[a1,a0,a8,b0,a2,a4,a3,a5,c4,f2,h9,a9,b6,c2,u3,b2,g B O,l5,g R G,m I I,d7,d3,n B I,y5,b F R,f9,a I B,c T I,d J T,l3,e O D,a M G,i O Q,j L K,g F J,e2,o L L,f K J,g G O,j L O,d E L,h0,o L I,f F D,m3,z0,m G S,m G T,v3,d D R,e F Q,a E L,d4,e B B,z1,l M B,l Q K,f K T,d T S,g J F,f8,f B J,f B Q,j E J,m F O]), ([P L Q R,P K M O,P R S T,N B D G,N E F I,N E G M,N K M R,N G O R],[a1,a0,a8,b0,a2,a4,a5,f2,a9,c2,b2,g B O,l5,n B I,m I Q,f9,a I B,c T I,d J T,e O D,d K F,m I K,a T S,f J O,i Q D,d L I,e O A,z1,g O A,l G S,d E M,d M S,h I D,z0,v3,a E L,d4,e B B,l M B,l Q K,f K T,d T S,g J F,f8,f B J,f B Q,j E J,m F O])
]
private def rsF24 : List (List Lit × List Cid) := [
  ([N D F G,N E G M,P I L Q,N F O R,P M Q R,N F G J,P D J K],[a1,a0,a4,a3,b6,i J L,g3,l T T,f1,z2]), ([P F G M,N D F J,P K M O,N B D G,N G O R,N E O R,P R S T,N D O R,N E G K,P D E F,P J M O,P I L Q,P D F G],[a1,a0,a2,a4,a3,a5,a G F,a Q Q,j L T,b6,a7,i5,a6,f I M,a L Q,h R A,i I I,b D L,o L L,o L M,j D L,g G O,z2,h0,d6,h G T]),
  ([N E F G,P K M O,N E G J,P D F G,P I L Q,P D E F,P G M R,P R S T,N B E I,N K M R,N F G M],[a1,a0,a4,b E A,h9,a9,j S F,d4,b3,h0,l D Q,y0,h8,d6,o1,n F J,e Q Q,m M Q]), ([N E F I,N B D G,P R S T,P O R S],[a1,a0,a8,b0,a2,a4,a3,a5,c4,f2,h9,o L B,o L J,a9,b6,u3,b2,d7,g9,d3,n B I,l4,c I M,g B O,l5,g R G,g S S,b3,y5,f9,e O D,e S T,c I K,a I B,l3,h7,g F J,e2,i O O,i Q E,i R E,j M M,g J B,g L K,y6,o L M,o L O,c J S,m3,o L D,o L Q,g K G,y0,a G F,g J F,o L R,d J B,l M L,l Q E,l Q K,j M K,o L S,g D O,m M L,m M Q,o L F,e Q Q]),
  ([P D G J,P G K R,P R S T,N D O R],[a1,a2,a T D,j M I,g M J,x0]), ([N K M O,P F I K,P I L Q,N B D F,P D F G,P O R S,P R S T,N D O R,P G I L,P G M R,P D J K,P E F I],[a1,a0,a2,a4,a3,a5,c4,f2,h9,a9,d1,d3,e Q L,m T T,l4,b3,u1,x0,e S T,b G D,j L K,g S I,y5,j6,l F G,l K L,j L R,f L R,h S F,i J T,g2,d Q O,l9,l Q O,l O A,h O O,i K A,h I A]),
  ([P G M R,P I L Q,P R S T,P D F G,P O R S,N B D G],[a1,a0,a2,a4,a3,c4,h9,a G F,o L B,o L T,a9,e7,b6,a7,b2,a6,d3,b3,b E L,f9,c A A,o M A,a I F,a S T,m9,e8,e2,d J R,g8,d F Q,j M M,o M B,g Q L,g Q R,g R G,i R E,e Q Q,m Q T,n9,l O A,j6,u7,m M Q,e L D,y1,l D F,l D M,f G T,g G O,h G Q]), ([P K M O,N B F I,P E G M,N J K Q,P I L Q,P E J K,P E F J],[a0,a2,a4,a3,a5,g G O,g Q R,g R G,n9,l O A,j6,y1,f G R,h G Q]),
  ([N F J K,P G I L,P I L Q,P E G M,N D O R,P M Q R,N D E J,P I K M,N B F I,N B D F,N J K Q],[a1,a3,a5,d Q E,l O A,c E D,y1,l9,c E B,h G Q,d O M,f G R,i J T,y5,f I L,l F G]), ([N D G J,P I L Q,P O R S,P R S T,P D F G,N B D G],[a1,a0,a4,a3,a5,c4,f2,h9,a G F,d J T,o L B,o L T,o M D,a9,b6,a7,a6,d3,l4,b S I,b E L,m9,e8,m I A,e S T,m G Q,d F Q,c B D,e L D,l B Q,l D M,o M E,c8,m T T,x0,j L M,o M F,l K K,l Q J,g J B,i O K]),
  ([P D G J,N D O R,P R S T],[a1,a2,a4,f2,j M I,l5,x0,m T T]), ([N B D G,P O R S,P R S T],[a1,a0,a8,b0,a2,a4,a3,a5,c4,f2,o L B,o L T,a7,c2,b2,g9,d3,e R L,o M I,f9,m9,e8,g1,f8,o M G,d O Q,m3,j S O,h3,b G D,g R G,g S I,j6,m I Q,g F J,j R S]),
  ([N D E F,P F I L,P I L M,P B D G],[a3,a5,a F L,e0,d7,n1,j S O,n E E]), ([P D G M,P F I L,N D G K,P L Q R,N B D F,P O R S,P R S T],[a1,a0,a5,o M J,c2,i0,n1,f S E,c T D,m I Q,i I S]),
  ([N G M R,N F G M,P L Q R,N B D F,N D G M,P F L R],[l Q M,j E R,d J J]), ([N G O T,N K M R,P J M O,N D O R,N B D F,P D E F,N F G R,N E F L,N I L Q,P R S T,P G M R],[a1,a0,a2,a4,c4,f2,h9,m M Q,a9,c2,b2,q4,v5,e K I,z1,c1,e O A,m6,l T D,m T S,n A A,d J B,g E Q,m M G,g K G,d E E,t3,d4,f L E])
]
private def rsF25 : List (List Lit × List Cid) := [
  ([N G O R,P E F G,P D E F,N B D F,P B D G,P A B D,P J M O,N D O R,N E F L,N I L Q,P R S T,P G M R],[b0,a2,a4,j L G,c4,o A M,m I I,q4,n B I,o M O,e D B,f D J,g D O,j F E,l R B,d J J]), ([N G K L,P D E F,N B D F,P A B D,P K M O,P O R S,P R S T,N D O R,N I L Q,N D G M],[a0,b0,a2,a4,a5,h F R,c4,o A M,o M J,b2,c I M,m G F,e K O,q4,n B I,m1,f9,c I K,h E S,i K O,g A Q,e D B,d T S,g D K,j L G,o M M,o M Q,b M F,f D G,f Q D,y0,i R E,d4,e2,i Q G,h Q B,l R M,j G A,d J J]),
  ([P F I L,N B D F,P K M O,P O R S,P R S T,N D O R,N I L Q],[a1,a0,b0,a2,a4,h F R,c4,f2,o M J,c2,b2,m G F,e K O,e R J,q4,n B I,m1,f9,h E S,o M K,f R M,o M L,i K O,i L I,e D B,c T D,a B G,o M R,a D A,m I Q,f D G,f M I,f Q D,i R E,y0,e2,d4,h Q B,i Q G,j G A,l R M,d J J]), ([P G O R,P A B D,P D J O,P K M O,P O R S,P R S T],[a0,a4,f Q D,y6,h Q B,i R E,e2]),
  ([N F I L,N I L Q,P K M O,P O R S,P R S T],[a1,a0,b0,a2,a4,a3,a5,e A J,e J G,f2,o M J,e7,a7,c2,f M Q,l5,m G F,n B I,e8,h E S,e J J,e0,n1,o3,d L A,j E S,j G E,o M T,j F G,m I I,f D J,z1,m M Q]), ([P A B D,P B D F,P K M O,P R S T,P O R S,N I L Q],[a1,a0,b0,a2,a4,a5,c4,o A O,o M J,a9,e7,c2,b2,f M Q,g S S,q4,e R L,n B I,n1,f9,h J D,o3,e O D,t8,d L A,y0,f A T,h A F,d R O,i J K,m I I,m I Q,m I K,d R Q,e O A,f L T,z1,h I M,h A D,d L I,j F A]),
  ([N G O R,P B D F,P R S T,P D F G,P F I L,N I L Q,N D G K,P D E I],[a1,a0,b0,a2,a4,a3,a5,c4,f2,a7,c2,a T D,b2,m I I,g1,f Q J,q4,n B I,f9,e8,m I Q,b L J,i I R,d T S,d E K,e E M,e E Q,a E K,z1,w3,l Q Q,m M Q,f L A]), ([N I L Q,N D O R,P O R S,P R S T,P K M O],[a1,a0,b0,a2,a4,a3,a5,f2,o M J,o O A,b6,b2,g S S,m G F,e R L,n B I,o M S,f9,h E S,o O B,f R M,h4,g3,o O D,b A M,c A L,f Q L,g D J,b A G,y0,i K T,t8,e E Q,i E F,l R L]),
  ([P G O R,P I L Q,P R S T,P K M O,P O R S],[a1,a0,a2,a4,a3,c4,f2,h9,f Q D,y6,g S I,h A F,b6,a7,f M Q,l5,m G F,d3,c E D,l4,i R E,l A G,y0,h E S,c E O,e2,l D Q,t8,l O A,f1,l0,i Q K,m Q S,e G Q,e L D,i T L,l D M,d0,d B G,h J D,h Q B,e8,l9,e A M,j F S,i Q T,e A S,m R T]), ([N D G O,P D F I,P R S T,N D G J,P K M O,P I L Q,N G O R,P D I K,P D E O],[a1,a0,a2,a4,a3,c4,f2,h9,j F D,i R D,a M J,a7,m I I,a6,d3,c E D,l4,m Q T,c B Q,c E O,e L D,l D F,d F Q,e8,e A M,e A S,i Q T,m R T]),
  ([N E F I,P D F I,N D G M,N G O T,P R S T,N K M R,P K M O],[a1,a0,a2,a4,a9,m M E,b3,h7,g K B,e Q Q,m R R,m M Q,e A S,j E Q]), ([P F L Q,P E F I,N E G M,N K M R,N G O T,P R S T,P K M O,P E F L],[a1,a0,b0,a2,a4,a3,c4,f2,h9,l B Q,a9,a7,g B O,d3,e R L,l4,l D M,b3,h R O,j S O,e S T,g G O,a F G,c B D,h Q T,l9,m M Q,g8,e Q Q,g K B]),
  ([N F I L,P A B D,P I L Q,P K M O,P B D G,P R S T,N G O R,N D O R,P J M O,N B D F],[a1,a0,a2,a4,a3,a5,c4,h9,o M I,l9,a9,e7,a7,c2,b2,f M Q,g S S,m I I,a F L,a6,n1,d3,c E D,v5,b3,a R F,g K A,o3,c B Q,n E E,e Q D,m0,h1,b L B,e I E,j L L,b G G,d I F,o O G,f D J,o O I,e8,d F Q,o O J,e L D,m Q O,h E O,m M G,z1,n A A,e L F]), ([P A B D,N B D F,P K M O,P I L Q,P B D G,P R S T,N D O R,N G O R,P J M O],[a1,a0,b0,a2,a4,a5,a B G,m1,a G G,c4,o A M,h9,o O K,a9,d1,b6,b2,g R G,i5,m I I,n1,a D A,d3,e L O,e R L,n B I,l4,v5,l O A,b3,f9,w0,i L E,o M K,e O D,e S T,g B E,g K G,y0,f L T,b K B,a G K,d J B,h R A,a E S,a Q T,l M E,m I E,e2,l Q E,h8,a E R,a Q S,c Q J,a D G,f D J,f G J,m M K,m M L,c Q K,x0,e O F,j E T,i I B,m M Q,o L S,e Q Q,m B B,f G K,j L G,g G I,j L J,m A J,u5,v4,l B D,l D Q,j J S,g G O,h S L,t7,g2]),
  ([N B D F,P I L Q,P K M O,P B D G,P R S T,N D O R,N G O R,P J M O],[a1,a0,a2,a4,a3,c4,h9,o M I,o O L,a9,a7,m I I,a6,d3,e0,d0,c T D,c T E,b3,b D L,e8,g K G,j D O,h7,d4,d E B,g K B,h G E,m Q T,f S M,e G Q,i T L]), ([N E L Q,P D E I,P K M O,P F I K,N K M R,P R S T,P I L Q,N I J M],[a1,a0,a2,a4,c4,h9,c2,b2,e G R,v5,m Q O,m Q T,h E O,n F I,z1,m M G,e G S,n A A])
]
private def rsF26 : List (List Lit × List Cid) := [
  ([N A B D,N K M R,P R S T,P B D F,P K M O,P I L Q,P J M O],[a1,a0,a2,a4,a3,a5,c4,q8,a9,b6,a7,g B O,g S S,y3,h4,c S R,d0,d3,c E D,b3,h R M,g G F,g3,g G O,e Q D,d R S,f Q J,l D Q,o O O,d6,i T L,f S M,a G J,a G M,h G F,n9,i R L,x1,y0,l Q L,g A K,f Q O,e Q Q,m M Q]), ([N D O R,P K M O,P R S T,P O R S],[a1,a0,b0,a2,a4,a3,a5,c4,f2,h9,o M J,o O E,b6,c I M,f M Q,g S S,d3,e R L,l4,a F L,o O F,c I K,e S T,m I I,o O M,a F G,o O Q,a A T,n1,h J D,a B O,n E E,t8,y0,f A T,a K M,g3,f1,j S E,z2,l D Q,l T T,j T T,f L G]),
  ([P K M O,P O R S,P R S T],[a0,a2,a4,o M J,o O R,m G F,f K S,f T I,h E S,a I G,b D D,i R E,b D E,d D Q,a E F]), ([N A B D,N D G M,P I K M,N B D J],[a1,a0,a3,a9,b6,h4,b3,h G F,i8,x1]),
  ([N E I K,N D G M,P I K M,N B D F,N J K Q,P I L Q,N D G J,P F L Q],[a1,a0,a4,a3,b G L,c E D,e D Q,b5,a9,l D M,c E B,b3,d F Q,d M I,e8,h R A,h7,j9,i L G,l O A,l9]), ([P D O R,P O R S,P R S T],[a1,a0,b0,a2,a4,a3,a5,c S F,f K S,f T I,c4,f2,h9,o L B,o O S,a9,d1,a7,c2,b2,a6,g9,d3,e R L,l4,a I G,f R K,i D G,e G A,e Q L,m T Q,m T T,b3,m2,c L O,j4,h3,e S T,a E D,j O A,j M T,e M F,x0,h E S,e L D,m3,c D D,b D D,f S J,b D E,b A O,a E F,a I O,h A F,d D Q,o O T,b L R,i M B,o G S,o Q A,i8,o1,f1,l D Q,i1,h Q T,n J B,l O Q,o M K,i Q J,l B D,j J S,h S L,g2,d Q O,t7,f G O,h O E,m F G,l G I]),
  ([P G O R,P E I L,P R S T,P O R S,P D E F,N B D F,P F M O],[a1,a0,b0,a4,a5,c4,f2,h9,f Q D,y6,h A F,o D G,o M J,o O S,h B J,a9,d1,c2,d3,e R L,l4,i0,i Q J,b L O,f S J,e Q L,m T T,b3,h3,e S T,j S E,b I B,m3,l B D,l D Q,j J S,i1,h S L,g2,d Q O,t7,f G O,h Q F,m F G,l G I]), ([N B D F,N D G M,P O R S,P R S T],[a1,a0,a8,b0,a2,a4,a3,a5,c4,f2,h9,o M J,o O S,o Q B,a9,d1,a7,c2,u4,f8,h2,a6,g9,d3,e R L,l4,w7,v5,a F L,d T K,e G A,e Q L,m T T,b3,m T O,c L O,j4,h3,e S T,m T S,n E E,a T R,x0,e O F,e L D,m3,d S M,o Q A,c A D,i8,j L L,j M A,h4,f1,e D K,l A L,z2,l D Q,c B A,c B E,i1,h Q T,g8,n J B,l O A,l O Q,o M K,j9,j L G,o Q D,d J B,c B O,l Q S,m A J,n K I,f G K,v4,m M Q,t7,m B B,g2,j I E,h S L,l B D,j J S]),
  ([P E F G,P F G O,P O R S,P R S T,N D G M],[a1,a0,a2,a4,a3,a5,c4,f2,h9,o M J,o O S,o Q E,a9,a7,c2,h2,g9,d3,a F L,e Q L,m T T,g1,b3,h3,a K M,x0,e8,e G Q,f A T,h4,d0,o O T,i8,i T L,x1,i G S,a E K,f G J,h M K]), ([P D F G,P B D J,P O R S,P R S T,P A D F,P F G O,P B D F],[a1,a0,a3,a5,c4,f2,h9,o O S,h M I,f A T,c2,g9,d3,m T T,f G J,d0,h3,x0,e G Q,i G S,i T L]),
  ([P B D J,P I K R,N G O R,P J M O,P O R S,P R S T,P D E I,P A D F,P F G O,P B D F],[a1,a0,a8,a2,a4,a3,h F O,c4,f2,h9,o M J,o O S,o Q G,a9,b6,c2,c I J,d3,m T T,b3,g3,h3,x0,f L S,e G Q,l T Q,f M O,g B M,i E B,i T L,d0,h G D,h O R,m0,j F F]), ([P D E I,P F G O,P R S T,P O R S,N G O R,N D G M,N D F J],[a1,a0,a2,a5,f2,o M J,o O S,o Q E,a9,b6,g9,e Q L,m T T,b3,l2,i8,x0,e O I,x1,e E F,h I B,o Q I,e2,h G F,j F I,f A T,h O R,g3,f M O,l T Q]),
  ([N G O R,P F J K,P R S T,N D G M,P O R S],[a1,a0,a4,a3,a5,c4,f2,h9,o M J,o O S,o Q B,c2,j9,a6,g9,d3,l4,w7,a F L,d T K,e Q L,m T T,c B Q,h3,e S T,n E E,a T R,x0,m3,d S M,l Q S,c A D,o Q F,o Q J,j L L,h4,u2,f1,b G G,o1,z2,l D I,d I F,l T T,a M J,f M O,h O R]), ([P A B D,N A G O,P O R S,P R S T,N D G M,N F G M,P F M O],[a1,a0,a2,a4,a3,a5,c4,o A O,h9,o O S,o Q E,h B J,a9,e7,c2,b2,a F F,d3,e Q L,m T T,a A T,f B J,h Q A,b3,h3,a F B,x0,h Q E,m3,o3,m0,i J J,f B D,o G S,m F G,e2,j E L,a F R,e E F,i A M,i K G,l D Q,f1]),
  ([P F I L,N D G M,P O R S,P R S T],[a1,a0,a4,a3,a5,c4,f2,h9,o O S,c2,a6,g9,d3,e Q L,j4,h3,e G Q,m3,l O A,l O Q,o Q K,f Q D,g D J,h A F,a K G,b L O,o Q L,d0,o O T,i T L,i A T]), ([N G O R,P B D J,P J M O,P O R S,P R S T,P D E I,P A D F,P I K R,P B D F],[a1,a0,a2,a4,a3,o M J,o Q I,a9,a7,g1,f R K,l Q O,b3,e8,h7])
]
private def rsF27 : List (List Lit × List Cid) := [
  ([P B D J,N D G M,P R S T,P O R S],[a1,a0,a2,a4,a3,a5,c4,f2,h9,c S F,o O S,o Q E,o Q M,a9,b6,a7,c2,h2,a6,g9,d3,e Q L,m T Q,m T T,g1,b3,j4,h3,e M F,e8,e G Q,h7,n J R,f Q T,f1,d D A,l2,i8,d5,e E F,l R S,o Q O,f Q D,g D J,h A F,i E G,b L O,i T L,o Q L,d0]), ([N D G M,P O R S,P R S T],[a1,a0,a5,f2,o O S,o Q E,o Q Q,g9,e Q L,m T T,a G J,o O T,x0,n9,l R T,o Q K,f Q D,h A F,o Q L,b L O]),
  ([P B D F,P D I L,P J L Q,N G M Q,P I L Q,N B D J,P D F G],[a1,a0,a5,a G M,e7,f Q J,a R F,l M J,a R K,a R L]), ([N B D J,N A B D,N E F I,N D O R,P J K R,P I L Q,P J L Q,N G M Q,P D F G],[a1,a0,a3,c T R,a9,a6,b B F,b D L,o Q S,c T D,c T E,j D O,j M B,d E B,d4,h G E]),
  ([N B D F,N A D G,N D G J,N D O R,P J K R,P I L Q,N A B D],[a1,a0,a3,c T D,c T E,a7,e0,a6,j M B,e8,b D L,d4,j D O,h I G,d E B]), ([P O R S,P R S T],[a1,a0,a2,a4,a3,a5,c4,f2,h9,o M J,o O S,o Q B,o Q R,a9,b6,a7,c2,g9,d3,l4,f R K,e Q L,m T T,n1,i E A,b3,m T M,h3,e S T,x0,e0,h4,d0,g B M,e O B,e G Q,m3,f R S,e8,l T Q,i T L,h7,g3,o Q T,i G S,f G J,h M J,a D Q,o R A,f Q J,f Q T,l M J,d D A]),
  ([P F I L,P B D J,P R S T,N A B D,P B D F],[a1,a0,a8,b0,a2,a4,a3,a5,f2,h9,o R B,b6,c2,b2,g1,h4,d0,n2,e R L,n B I,l4,v5,e M L,w0,f R A,i5,a Q B,c L S,m T M,m T S,c T G,j8,f R O,w2,i K O,l2,i K T,e D A,d5,e E O,f S S,g T G,i T S,j A B,g3,e G S,a Q I,n G O,b K B]), ([P D F G,N F I L,P R S T,P D E L,P B D J,P D E I,P B D F],[a1,a0,b0,a2,a4,a3,a5,f2,h9,o R B,a G F,a9,b6,c2,b2,g1,n2,l4,v5,w0,b O D,b3,c R F,f R O,i5,b Q I,c R M,i K O,l2,e G A,e Q L,m T S,b F I,e O K,i8,f O D,f S S,g B S,x1,h8,i T S,h G M,h J G,e G S,d A J,m S R,z1,m K S,i G M,f G E]),
  ([P B D J,N A B D,P R S T,P B D F],[a1,a0,a8,b0,a2,a4,a3,a5,f2,o R B,o R D,e7,b6,b2,c S O,h4,d0,w0,b K A,o R E,g F M,a K M,a Q J,g3,b E D,a R K,g A O,g T G,e D E,c T M,o4,e O K,f F O,i A L]), ([N A B D,P B D F,P R S T],[a1,a0,a8,b0,a2,a4,a3,a5,f2,o R B,o R F,a9,b6,a7,h4,w0,b3,h G F,h R K,i5,x1,a Q B,e Q L,c T G,i8,f R O]),
  ([P D G M,P D J K,P B D F,P R S T],[a1,a0,a8,b0,a2,a4,a3,a5,f2,h9,o R B,o R G,a9,b6,a7,c2,u4,a F G,i0,v5,e M L,w0,n1,f D S,t6,f J Q,g O J,j G L,a G F,h R L,f E F,c L S,m T O,m T S,f B R,f B S,i J L,u3,a G Q,j8,e O F,m D T,y5,i K J,m F S,m S R,a D L,g F M,d D J,m6,m D S,z2,g3,u5]), ([N B D G,P D J M,P B D F,P M O R,P A B D,P M Q T,N M O T,P D J K,N D G M],[a1,a0,a4,a G F,w2,d K G,d1,i J L,h T D,m F S,d5,f B S,j I A]),
  ([P J M O,P F G M,P B D F,P A D G,P R S T,N D F G,P D J M],[a1,a0,b0,a2,a4,a3,a5,f2,h9,o R B,o R G,a9,d F F,b6,c2,b2,l4,v5,w0,f M B,f Q E,g R M,g T G,i5,j I A,j K R,v7,j6,d E Q,g3,m T M,m T S,f B R,f K F,g F M,f1,e O B,m E A,m K R,z2,m6]), ([N D F G,P D J M,P B D F,P R S T,P D J K],[a1,a0,b0,a4,a3,a5,f2,h9,o R B,o R G,o R I,a9,d1,e7,b6,c2,i J L,a6,v5,e M L,w0,a Q L,g T O,c A O,g O J,l T S,h A D,c L S,m T M,m T S,f B M,j8,e O B,o R J,a B G,a B E,o R K,d5,h S E,i K F,f1,o E G,m6,m S F,m S I,m D T,j G Q,f B R]),
  ([N B D J,P B D F,P R S T],[a1,a0,b0,a4,a3,a G J,a G M,f2,h9,o R B,o R G,e2,d1,b6,a7,c2,a F G,n9,c E D,v5,e M L,w0,b B R,i J S,o R I,b M S,f T Q,c R F,g O J,o R L,c R M,c L S,e Q L,m T S,a G F,f B A,j8,e Q F,l S G,l T E,w2,z1,e O K,m6,h S E,l2,f1,l A Q,o E G,m B E,f B M]), ([N F G R,P B D F,P A B D,P M O R,N M O T,N D G M,N J K Q,N E J K,N M R S],[a1,a0,a2,a4,a3,e F J,e F K,c E D,e D Q,b5,e F E,b2,l4,i5,c E B,f B E,c L S,e Q L,m T S,d R T,j8,l S G,w2,z1,m6,l D Q,f1,l2,d5,f O D,l T E,h J D,d S G])
]
private def rsF28 : List (List Lit × List Cid) := [
  ([P B D F,P R S T],[a1,a0,b0,a2,a4,a3,a5,f2,h9,o R B,o R G,o R M,b6,c2,b2,v5,e M L,w0,a B K,a F T,f D S,c A O,c R F,i5,a B J,a T B,i J B,c R M,c L S,e G A,m T S,a T D,b I K,j8,a E B,v1,w2,f J Q,a O D,o R O,b M D,f B A,f B L,i J F,f M B,h I M,g S T,g T G,z1,d5,m6,i K F,l D Q,f1]), ([N J M O,N D G M,P R S T,P A B D],[a1,a0,a8,b0,a2,a4,a3,a5,f2,h9,o Q R,o R Q,a9,d1,e7,b6,a7,c2,e J S,e O K,e R L,m S J,v5,e M L,e S S,f8,b Q L,f D Q,h S E,h S K,h T D,l2,i L F,j8,c A O,i5,g J I,a M F,a F O,f1,d G K,d I M,l9,w2,c A M,m T M,m T S,j S B,j S L,o M K,e O B,c R K,g D L,i K L,d4,j9,d J B,l M L,l O S,c B I,g E S,j J R,n G I,a I I,l B D,x4,j R E]),
  ([N D E I,P I L Q,N D G M,P A B D,P R S T],[a1,a0,a8,b0,a2,a4,a3,a5,o A O,h9,o Q R,o R Q,o R R,a9,d F F,d1,a7,b2,f1,a6,e R L,l4,w0,f8,b3,l D Q,z7,l E E,f Q E,g R M,i5,m I L,g J I,i1,l K E,v7,m4,j6,c8,j S E,h Q T,g F M,g G E,g8,z2,m K S,i L G,u1,c B I,e T K,l9,d7,c B G,l O G,l O Q,g D L,l T E,g E S,z6,f G L,l B D,c B T,t7,c D G,g2,h S L,h T E,j O S,f D O]), ([P I L Q,N D G M,P R S T,P A B D],[a1,a0,b0,a2,a4,a3,f2,h9,o Q R,o R Q,o R R,o R S,a9,b6,c2,b2,h2,a6,e R L,v5,w0,b3,z7,i K T,c K G,i5,b I A,h E O,e F T,c8,m T S,v1,i8,h8,o Q A,l3,e L F,m S R,z1,m K S,j I R,v4]),
  ([N D G M,P A B D,P R S T],[a1,a0,a8,b0,a2,a4,a3,o A O,h9,o Q R,o R Q,o R R,o R T,a9,d F F,c2,b2,a6,e L O,e R L,l4,v5,w0,f8,b3,f9,z7,c K G,f Q E,i5,i L E,i L D,h E O,v7,e K D,c8,m T M,m T S,d Q T,e E O,e J I,m6,h T F,i K T,b O K,m S R,z1,o M K,d G K,l S G,n G K]), ([N I L Q,P A B D,P R S T],[a1,a0,b0,a2,a4,a3,a5,o A O,h9,o R B,o S A,a9,c2,a6,v5,w0,b3,g5,c A O,i5,g O A,c8,m T M,m T S,d Q T,m6,a K I,n F S]),
  ([P J M O,P A B D,P R S T],[a1,a0,a8,b0,a2,a4,a3,a5,h9,o R B,o R Q,o S A,o S B,a9,d F F,d1,b6,a7,b2,c I J,a6,c E D,l4,w0,f8,n1,b3,c J E,g5,c E I,c K G,f J Q,f Q E,g M A,g R M,i5,g J I,c K F,a D Q,v7,u8,h I I,h I J,j6,c8,g2,x1,d E T,a D L,g F M,o1,u1,d B D,o F D,e B E,e B F,g K Q,l T E,b Q T,d D D,g E S,l M L,h T M,j R G,i F M,x4]), ([P E I L,P D E F,P A B D,P R S T],[a1,a0,a8,b0,a2,a4,a3,a5,o A O,h9,o R B,o R Q,o S A,o S B,o S D,d F F,d1,b6,a7,a6,v5,e M L,w0,f8,e O K,m S J,g5,f J Q,i5,a K L,g J I,g E A,j8,l E R,m T S,g F M,j S B,n J R,c R K,z2,l O Q,j R G,g E S,x4,h T L,i F Q,h G B,h K F]),
  ([P D E F,P A B D,P R S T],[a1,a0,a8,b0,a3,a5,o A O,o R B,o R Q,o S A,o S B,o S D,f7,d1,b6,a7,a6,w0,f8,i0,e O K,g5,f J Q,g J I,t6,g E A,j S B,f E F,i A E,d6,h G B,d L Q,h T L,l O Q,g E S]), ([P A B D,P R S T],[a1,a0,a8,b0,a2,a4,a3,a5,c4,o A O,h9,o R B,o R Q,o S A,o S B,o S D,o S F,d F F,d1,a7,d3,c E D,v5,e M L,w0,f8,i0,e O K,m S J,d7,e Q D,i5,g J D,g J I,t6,h S E,j8,j S L,m T S,h T S,f E F,a O S,b G D,g F M,c R K,i A I,b G B,j6,f I I,h F T,y1,h K G,n J E]),
  ([P D G M,P I L Q,N M O Q,P M O R,N A B D,N F G M,N M O T],[a1,a0,a3,a5,o D J,d F F,b6,a7,y3,e0,f R O,d5,g E A,j S B,z0,h F S,d E B,h K M,l O Q,f T S]), ([N D G M,P D E F,P I K M,P D F I],[a1,a0,a2,a4,i L G,a9,a7,h2,b3,e8,h7]),
  ([P R S T],[a1,a0,a8,b0,a2,a4,a3,a5,f2,h9,o R B,o R Q,o S G,a9,b6,c2,v5,e M L,w0,f8,e0,h4,c T D,c R F,i5,g J I,c R M,c L S,e Q L,m T M,m T S,j8,o S J,e O B,w2,o D J,o S I,d5,m6,g G G,m S I]), ([P M O R,N A B D,P D G M],[a1,a2,a4,a3,a5,c5,i5,a6,f R O,g M M,b T R,c T I,c T J,e T S,g M I,g L Q,e M E]),
  ([P D G J,N A B D,P D G M,N I L Q],[a1,a0,b0,a2,a4,a3,a5,c5,o S L,c2,g6,l5,g L O,a6,i0,e R J,h3,c L M,t6,c I A,d F J,m3,q4,e M F,w4,h K D,g L R,m S S,a I R,f T D,f T F,n A J,j D S,w7]), ([N K M O,N M O S,N I L Q,N M O R],[a1,a0,c5,c2,g6,h3,m S S,c I A,w4])
]
private def rsF29 : List (List Lit × List Cid) := [
  ([P I L R,N F G K,P D E F,N G M R,P F I L,N I L Q],[a1,a0,a5,w3,c I A,c2,g D K,m G T,d T S]), ([N A B D,N I L Q,P D E F,P D G M],[a1,a0,b0,a2,a4,a3,a5,c5,o S L,o S M,a9,b6,a7,c2,g6,b2,h4,c T B,i0,c O M,c T I,b3,e8,f9,m7,f R Q,e A J,f S A,l8,o S O,f S F,f R M,g S S,m J L,g3,g J F,o S Q,c F I,w4,i4,m K D,m J O,i I R,d E K,e E L,h G F,m T I,f S M,e I B,j F M]),
  ([N G M R,N F G K,P I Q R,P J Q R,P D E F,P K M O,N B D G,P L Q R],[a1,a0,a2,a4,a5,b6,a7,c2,b2,l5,m G T,f9,l3,e8,d K F,d T S,f J O,g D K,l Q I,b F A,d L R,b E T,h G B,d A I]), ([P G M R,P G R S,P K M O,P D E F,P L Q R,N K M Q,P M R S,N I L Q,P D G M],[a1,a0,a8,b0,a2,a4,c L J,b A G,f K B,f S A,j Q S,o S R,d1,b6,a7,c2,f M Q,g B O,l5,i5,q7,e K M,t4,b A F,a E A,a I B,u8,h I I,e8,w0,l8,f E K,d D Q,d B A,d E K,f E O,o K T,i Q E,n9,i A A,a G R,y0,b Q L,f8,g E Q,g J M,g J Q,b L L,j S E,m I Q,i D I,b L G,d L S]),
  ([N I L R,P I Q R,P K M O,P D E F,P L Q R,N K M Q,P M R S,N I L Q,P D G M],[a1,a0,a8,b0,a2,a4,a3,a5,c5,o S R,a9,b6,u4,b2,g B O,l5,g R G,g S S,q7,w4,n1,c E J,f9,j6,l8,c L G,a I B,d K E,c E T,e Q G,g F J,e2,b T Q,i Q E,o S T,o S S,g J F,d B T,g3,f J L,d G L,m D F,l G M]), ([N G M R,P I L R,P E I L,P K M O,P I Q R,P J Q R,P D E F,N B D G,P L Q R],[a1,a0,a8,b0,a2,a4,a3,a5,c5,l G Q,o S S,a9,c2,b2,l5,g R G,q7,f9,d J T,j6,l8,g J F,m G S,g F J,i O Q,d B T,e O B,l G L,f J L,n A S,m D F]),
  ([P L Q R,P K M O,P D E F,N I L Q,P D G M,N K O S,N L M R],[a1,a0,a2,a4,a5,c5,o S R,c O Q,a9,b6,c2,l5,m7,n1,j7,c E G,m T K,l3,e Q D,e S L,d M K,o T A,o T B,c B K,o S T,c B J]), ([P D F G,P F J K,P D E F,P D G M,P Q R S,N I L Q,P J L Q,P L R S,P K M O],[a1,a0,b0,a2,a4,a3,a5,o S R,g6,b2,g K G,l5,h A R,y0,a6,n1,f9,l8,f A T,g J O,d J T,g J F,g J R,d J B,v0,m J Q,m K D,m T B,m6,d T S,g M T,g D K,l M L]),
  ([P F J K,P J L Q,N I L Q,P L R S,P D E F,P D G M,P Q R S,P K M O],[a1,a0,a8,b0,a2,a4,a3,a5,o S R,o T E,g6,g B O,g S S,h A R,y0,l M B,a6,n1,f8,d R O,l8,h A E,a I B,f B J,v0,e2,m T B,f K J,i Q E,f B Q,m F I,m J Q,m J R,m6,d D S,m F M,i R Q]), ([P K M O,N L M R,N I L Q,P D G M,P D E F,P J K O],[a1,a0,b0,a2,a4,a5,c5,o S R,a9,a7,g6,b2,l5,q7,i0,n1,f9,e8,l8,h D R,o T D,c I A,e5,m3,w4,o T F,t8,d4,a L E,v3,g G O,z0,h0,h I D,f J O,f K E,d K F,m K D]),
  ([P E J K,P D E J,N O S T,P Q R T,P J K O,P K Q S],[a1,g G S,g I A,n A J,w7]), ([N D G J,P B E J,N A D G,N E F I,N B D G,P E F J],[h I D,v3,z0]),
  ([P D G J,P Q R T,N O S T,P K Q S,P J K O],[a1,a2,g L R,g L T,n A J,w7]), ([N F J K,N O S T,P Q R T,P J K O,P K Q S,N A D G,N E F I,N B D G,P D E F],[a0,o T K,t8,d4,a L E,o T J,o T I,h0]),
  ([P D F J,P Q R T,N O S T,P F J K,P J K O,P K Q S],[a1,g K L,g K O,n A J,w7]), ([P J K Q,P Q R T,P D J K,P D F S,P A B D,P M O S,P I K M,P E I K,P D E F,P K Q S,P F J K,N G O Q],[a8,a2,a3,a5,m D M,l M R,m J M,a6,g D M,o1,g J J,f8,f B O,f B T,i S A,m G D])
]
private def rsF30 : List (List Lit × List Cid) := [
  ([N D F G,P M O T,P D F S,P A B D,P D E K,P E K M],[a8,a5,i J F,f8,m G A,f B T]), ([N M O R,N I L Q,P D E F,P D G M],[a1,a0,a8,b0,a2,a4,a3,a5,c5,o S R,a9,c2,c O M,e R J,f A F,b2,a6,i0,n1,b3,c F G,m7,a T G,j4,c R T,t6,h D K,c L M,e M F,o T G,e F T,c8,h3,o S O,e E L,e J F,e5,m3,q4,f E G,f J R,g M Q,j O E,b I B,g E F,g O B,a I M,c S D,u3,e2,w9,y5,o T L,a D L,g F O,o T M,o T O,w7,c M A,m T R,g M R,l D D,d B S,o T Q,a D Q,g J J,d D D,l M L]),
  ([N G R S,N K M O,P L Q S,P G J L],[a1,a0,a5,c5,m K R,a9,c2,m L Q,e O B,m T M]), ([P D F J,P K O R,P J K O,N B D G,N A D G,P D E F],[a1,a0,a2,a L E,a7,g L Q,n I E,e8]),
  ([N I L Q,P D E F,P D G M],[a1,a0,a8,a2,a4,a3,a5,c5,o S R,o T R,a9,b6,a6,n1,f J Q,g M M,i5,j G L,b3,c Q O,g5,e T S,n B O,j7,c8,g7,c L I,m6,e M E,g L Q,o T T,d D J,h I I,t8,o T S,x1,l S T,b M R,g D R,b M Q,o1,f B R,g J I,f8]), ([P K O R,P G R S,N D F G,P A B D,P J K O,P D J K],[a8,j G S,j K M,f8,j M O,f B R,b M Q]),
  ([P D F R,P M R S,N D F M,P G R S,P B D F,P A B D,N B D G],[a S Q,f B R,j M R,b S A]), ([P M O S,P Q R T,P D G M,P B D F,P A B D,P I L Q,P E I L,P F G M,P D E G],[a3,a5,a6,g F O,j O E,m D G,z2,f B T,f B O,m G D,i R S]),
  ([N F S T,P I L R,P E I L,P D E G,P Q R S,P F G M,P M R S,P A D F,P O S T,P J K Q,P D J K,P G J L,P J L R,P Q R T,P F M Q],[a3,b1,m G B,a6,b S F,m G L,m F Q,m D J,i S A,l G Q,a D T,j D D,f K Q]), ([P Q R T,P E I L,P I L Q,P B D F,P A B D,P F M O,P G J L,P D E G,P M R S,P D G M,P Q R S,P A D F,P D J K,N K M O],[a1,a0,a3,a5,c5,f B J,a M E,a9,g6,a6,a Q O,a L R,b S I,q A E,l B D,e T K,m S S,m S T,e O D,w4,w7,q A F,f B T,j O F,j O J,l G Q,i O Q,j D D,n D S,m G J]),
  ([N K M O,P M R S,P B D F,P A B D,P I L Q,P D G M,P F M O,P G J L,P D E G,P A D F,P D J K,P E I K,N M O R],[a1,a0,a3,a5,c5,f B J,a M E,e Q J,c2,a6,a L R,i K G,h3,j4,f1,f A Q,c L K,l B D,q A G,e T M,g M R,m D R,z2,f B O,i O Q]), ([N J L R,P F M Q,N F O T,N K Q S,N K M Q],[a1,a0,c5,a9,g6,e S O,e O E,m T B,n A Q,m F M]),
  ([P G R S,N E F K,P F J K,P I L Q,P D E G,P A B D,N D F G,P D G M,N B D G,P J K O],[a1,a0,a8,b0,a2,a4,a3,a5,c5,a M E,a9,b6,g6,d B T,f8,d R L,a6,i0,i L T,b3,b L Q,f B J,a L R,a Q O,i K J,a I F,d J T,l3,e2,h8,q A B,c L B,e T S,c O L,g M M,m7,q A D,q A I,j G O,g O K,g S S,i Q E,v0,l8,g3,a G R,f B O,f B Q,f1,f E L,f E O,m D J,m F I,l A R,l B D,m G Q,f A Q,m D Q,m D R,w7,j Q T,q A J,m G L,m J R,j D D,w4,l G Q]), ([N M Q R,P A B D,P B D F,P D E G,P E I L,P F G M,P A D F,P J K Q,P D J K,P G J L,P F M Q,N G R S,P D G M,P I L Q,P I J R],[a1,a0,a8,b0,a2,a4,a3,a5,c5,f B K,c E F,a9,d F F,l6,b K E,b2,m K L,a6,e D L,f A S,i M O,m G K,b3,m L K,f9,c Q O,c D J,c R S,m T J,b I B,i K E,c O M,c B R,c J I,d M B,m7,c B J,m J J,q A I,c B K,c E R,c I K,b G F,h M L,i F G,f G I]),
  ([N D F R,P A B D,P B D F,P D E G,P M Q R,P F M Q,P I L Q,P E I L,P D G M,P D I L],[a5,c5,j G M,j G R,z2,f A Q,i O Q,m D R,f B O]), ([N B D G,N D F G,P D G M,P F J K,P D E G,P J K O,P D E F,N D G I],[a1,a0,a8,b0,a2,a4,a3,a5,c5,a G E,q A A,a I A,c T G,d J R,b6,l6,d B T,f8,b Q M,b2,a6,i L T,b Q L,f9,g5,b L Q,f A D,f B J,a Q O,i K D,i K E,i K J,q A K,a I F,d J T,d K E,l3,e D L,m L J,m L K,e2,b T Q,b G A,d L D,d M L,d K F,d O G,e Q G,m L O,i R O,l B L,c O E,m L M,b8,e M L,j M Q,q A L,q A M,f B R,b S A,m E L,e T Q,i R R,l T R,f B M])
]
private def rsF31 : List (List Lit × List Cid) := [
  ([N D F G,P J K O,P F J K,P D E G,P D G M,P D E F,N D G I],[a1,a0,a8,b0,a2,a4,a3,a5,c5,q A A,q A O,b6,d R L,a6,i0,n1,f R O,f R Q,i E A,h4,w0,g3,f S E,g A O,g S S,m I E,o4,f A Q,f F Q,m S T,l Q D,w7]), ([N G M Q,N K M S,P D J M,N J K R,P J K O,N A B D,N M O S,N D F I,N F G M,P F J K,P I L Q],[a1,a0,a4,a3,c5,l M K,l M J,d R R,d S T,m Q L,d0,w7,a R L,d S B,b O B,f A Q,a R K,a R R,m S T,c T M,c T R,c I K,f S M,f S K,d D Q,i T L,j F L,e G R,e G T,n A D,m R D,f K M]),
  ([N A B D,P J K O,P D G M,N D F J,P D E F],[a1,a0,a8,b0,a2,a4,a3,a5,c5,o S L,c T E,o S R,t8,e7,a7,g6,b2,c S O,d0,a6,i0,c O M,a R F,a T G,m7,a Q B,c T G,q A Q,a I G,f R Q,f S A,f S D,a Q R,f Q J,l8,v0,e A A,l Q F,l Q J,f R J,e Q G,m Q L,m D L,f A Q,q A R,f T F,b A E,f R T,j B T,e T O,m T B,f S I,e G T,m A I,j E E]), ([P J L R,N F G M,P D E F,N E F I,P F G O,P A B D,P O S T,N D G J,P M R S,P D G M,P F J L,N M Q R,P Q R S],[a1,a0,a8,a2,a4,a3,a5,l Q K,l S B,a9,d1,b6,u3,a6,n1,f K B,j Q S,b3,y5,h A E,l3,u8,f E O,g F S,v0,h8,g2,e Q M,h T R,o1,b E G,i D I,b E F,z0,h T M,h M S,j D B,f K Q]),
  ([N J L R,N K Q S,P G M Q,P D G M,N K M Q],[a1,a0,c5,a9,g6,e S O,e O E,m T B,n A Q,g M T]), ([N E G M,N A D O,N G O Q,P J K Q,N A D G,N D G J,N B E I,N G M R,P I L R],[a0,d M E,l G Q,d6,h I D,h M S,h0,l D J]),
  ([P O S T,P G M Q,N D G J,P A B D,P Q R S,P D F G,P M R S,P D E F,N E F I,P F G O,P D G M,P F J L],[a1,a0,a8,a2,a4,a3,a5,c5,a Q T,g J R,f D E,g M R,b6,u3,h D K,a6,i0,d J T,l3,c M A,g J O,g L I,w7,v0,m J M,q B A,m J R,q A T,w4,g D K,g J M,j D L,d L O,f E L,f K Q,a E E,q B B,i D L,l B F,d A D,h M R]), ([P G M Q,P F G O,P D E F,P D F G,N D G J,P A B D,P Q R S,P M R S,N E F I,P D G M,P F J L],[a1,a0,b0,a4,a3,a5,f D E,q B D,b Q J,a9,b6,a6,l8,b3,l3,g5,c A R,g J J,h A R,h8,c A Q,c8,g D M,o1]),
  ([N E G M,N M O S,P Q R S,N G M Q,N A D F,N D F J,N B E I,P J L Q,P I L Q],[a1,a0,a8,a4,a3,e D J,d D D,l D B,z2,d B T,l M L,d G O,d6,a Q Q,b E E,h G T,g L E,h0,g G O,l B E,m S T,w7]), ([P K Q R,P J L Q,P F J L,P D F G,N M O S,P Q R S,N G O S],[a2,a4,m S T,m K E,b2,l M F,f9,g J F]),
  ([P A B E,N F M Q,P J K Q,P B E F,P F M O,N A D F,N D F J],[a0,f E S,h G T,l B E,h0]), ([P G K L,P O S T,P A B D,P D F G,N E F G,P E G M,N B E I,N E G J,P J K Q,P F M O,N A D F,N D F J,P D F M,P Q R S,N G M Q,N G O S],[a1,a0,a8,a5,c5,d M F,g6,l6,d L O,b F M,m G M,m K D,m L K,g L E,w4,q B I,d A D,d6,i D L,l F S,f E O,j Q L]),
  ([P Q R S,P D F G,P A B D,N D F J,P D E F,P D G M],[a1,a0,a8,b0,a2,a4,a3,a5,c5,a Q E,a K L,a Q K,q A A,a9,e7,b6,a7,e L L,g6,b2,a6,i0,n1,g F G,a R F,a S T,i I I,i I J,f9,g5,g O B,a G F,d J T,d K B,l3,d J R,t9,l9,d J B,h B Q,z6,l O Q,c O O,e5,m7,q B E,l M J,f I M,g D K,g J J,d L O,l8,q B F,g J R,q B G,w7,b T D,q B J,d T S,g J F,j D K,m S S,f E L,e O D,i D L,m G L,d A D,g L E,q B I]), ([N G M Q,P D F G,P G O R,P I L Q,P F I L],[b0,a5,l M J,b L R,g J I,g J Q,w0]),
  ([N G O S,P G O R,P G M S],[b0,c5,c D B,c A Q,m L T,l8,c S E]), ([P O S T,P L Q R,P F J K,P F M O,P D F M,P D F G,P G O S],[a1,a0,a4,c5,g J R,c2,c S E,y0,g L D,h3])
]
private def rsF32 : List (List Lit × List Cid) := [
  ([P J K O,N D F J,P D E F,P D G M],[a1,a0,a8,b0,a4,a3,a5,c5,q A A,q A S,a9,d1,t8,e7,b6,a7,a6,n1,b3,a R F,i I I,g5,a Q B,u3,t9,f A D,d J R,y5,q A O,a G F,a Q E,a Q K,q B K,a G O,l9,h R A,c S L,f A I,f A Q,e2,l O Q,h8,g7,l S M,m I E,f A K,q B L,c B F,f J T,g J L,q B M,u8,q B O,g2,l8,g E T,g O K,c8,h T M,o1,f T J,f T K,z6,m L S]), ([N J K O,N M O Q],[a1,a4,e M E,c I J,c L I,m S B]),
  ([P K O R,P M O S,P D G M],[a1,a0,a2,a4,a3,a5,a9,a7,q7,a6,f J R,f R Q,b3,g5,c8,q B R,g L Q,g R K,h I J,j6,d E T,a D L,g F O,u1,d B D,o T T,q B Q]), ([N D G J,P Q R T,N O S T,P J K O,N Q S T,N A D G,N B D G,N G O Q,P J K Q,P G O S,P I K M,N F G M,N E G M],[a1,a0,a3,a9,b6,a7,d G D,b3,h I I,h I J,a D L,x1,d E T,o1,u1,d B D,g D M,i3,l M R,w9,o T L]),
  ([N M Q R,P D F J,P G O S,N Q S T,P M Q S,N O S T,P J K O,N A D G,N B D G,P I K M,N G O Q,N F O Q,N E O Q,N K M R],[a1,a0,b0,a2,a4,a3,a5,c R I,c M A,a9,b6,a7,l8,b2,h D I,a6,w7,b3,e T M,i2,l F Q,l Q D,j6,a Q G,a D L,g F O,g J J,q B T,g L T,g M B,w9,d5,j S B,j S L,d B D,h7,g D M,i3]), ([N F G O,N E I L,P D M O,P M O S,P I J M,N B D G,N A D G,N E F I,N G O Q,P I L Q],[a1,a0,e A B,z6,b6,d E B,d L Q,h F S,h G B,f E G,d6,i A E]),
  ([P D E F,P I J M,N G M Q,P D F M,P G O S,P M O S,P D G M],[a1,a0,a8,a3,a5,q A A,a7,i0,c A I,f J R,f R Q,g E A,t6,u3,y5,g F O,z2,q D B,b L Q,g D M,f J I,d T T,d B T,g J J]), ([P D G J,P D F M,N O S T,P G O S,P D G M,P M Q R],[a1,a0,b0,a2,a4,a3,a5,c5,a9,a7,c2,l8,b2,l5,i K B,a6,i0,b3,q B S,g M B,g5,t6,e M F,e T S,d5,e S R,g M M,c S D,h3,f A Q,g I S,g M R,q D D,e0,d7,f E G,j S L,i A I,b G D,g F O,g8,b G B,l F E,f I J,w9,n D M,o T K,q4]),
  ([P D F J,N O S T,P D G M,P G O S],[a1,a0,b0,a2,a4,a3,a5,c5,a9,b6,a7,c2,l8,b2,a6,i0,b3,f J R,f R Q,q7,q B S,a T G,g5,t6,c L L,e M F,e T S,a S A,c Q S,c8,e T I,g M M,a S M,o K F,c S D,h3,e5,f A Q,g J A,g L I,g O B,q D A,g M R,q D E,a Q F,d D J,h I J,l3,g J J,l F R,d E T,d T T,j6,a D L,g F O,u1,d B D,o T R,z2,l M J,d6,d L Q,h G B]), ([N O S T,P G O S,P D G M],[a1,a0,b0,a2,a4,a3,a5,c5,q D F,a9,c2,l8,a6,i0,f J R,q7,q B S,g5,t6,e M F,e T S,c8,q B Q,g M M,o K F,g1,i9,h3,d J B,e5,f A Q,l F M,g J A]),
  ([P E G J,N M O S,N A D G,P D M O,N M O R,N M O Q],[a1,a0,b0,a2,a4,c5,q B R,c2,f A A,g R G,c8,h3,o K F,f A Q,g J A,m S T,l F Q,w7]), ([P Q R S,N F I L,N B D G,N M O S,N E G O,P E F L,P D G O],[a1,a0,b0,a2,a4,a3,c5,a7,g6,n B D,a6,g O B,l D F,b R L,d Q G,x6,a K A,m S S,m9,l5]),
  ([N D E F,N A D G,N B D G,N M O R,N M O S,N E G O,P D G O,P J K O,P I L M],[a1,a0,a2,a4,a3,a5,c5,a7,c2,d7,i9,d F Q,b G D,l A D,j S O,n9,q D J,f A Q,h3,l5,h I E,m9,y1]), ([P L Q R,N A D G,N E G O,P I L Q,N M O R],[a1,a0,b0,a2,a4,c5,a9,b6,c2,c O M,b3,h3,m7,l5,h D K,h I I,m Q T,x1,l A F]),
  ([P K M O,N A D G,N B D G,P D E F,N E G O,P D F J],[a1,a0,a2,a4,a7,g K G,l5,l A G,d4,e8,h0,o T J]), ([N D G J,N A D G,P B E J,N B D G,P E F J,P D E F],[a1,a0,o T J,a7,e8])
]
private def rsF33 : List (List Lit × List Cid) := [
  ([N E F I,P I K M,N B D M,N E I L,N K Q R,N A D G,N F G O,N G O Q,N F I L],[a1,a0,e A B,d L Q,a9,h G B,b3,d6,h7,i A F,i3,e E D]), ([P G O S,P D G M],[a1,a0,b0,a2,a4,a3,a5,c5,q D G,a9,b6,a7,g6,b2,a6,i0,c S E,g M Q,b3,m2,g5,t6,f K E,f S F,g M O,e R K,a T J,q B R,q D I,j6,g G B,q D K,o T R,q B Q,q D L,a S E,q D M,f A Q,c8,m S S,g L I,g O B,m S T,x6,l D I,w7,b R L,l D J,l Q D,l D F,h0,a Q G,g J R,z6,l M R,d4,q D O,j D S,f K Q,f T F,a E F,a I O,a I R,q D Q,g E D,h R L,e I Q,d A A,l D G,h I T,h8]),
  ([N E G O,N A G J,N B E F,P I K Q,N G O Q,N G O R,P F L R],[a1,a0,l D G,n4,a9,b6,d A A,b3,h J G,h8]), ([P D E F,P Q R S,P E F I,P D G J,N G O S,N M O Q],[a1,a0,a8,b0,a2,a4,c5,q B R,a9,b6,a7,g6,b D T,f A A,f A B,b2,l5,g L O,i R F,b3,b E L,g E A,a K O,m K G,c R Q,c8,e T Q,g E I,d5,g F G,c D E,g E D,g M F,g M B,g8,m S S,m S T,h R G,x6,e I Q,e J M,j D S,f K Q,f T F,h O M,a I O,h R L,q D S,h M S,o K J,d A A,i D O,i7]),
  ([P I K Q,P B E J,N M O Q,N G O S,P D M O,P Q R S,P D G J,P E F I],[a1,a0,b0,a2,a4,a3,c5,q B R,q D T,a9,a7,g6,f A A,q6,b2,l5,g L O,i O L,e0,d F Q,b3,h B M,e T Q,g J A,w7,g M F,l F J,j D S,g8,f E L,f K Q,a I R,i D M,i A I,d E L,d5,g M B,h O K,m S S,i7,x6]), ([N M O S,N I K Q,P D G J,P E F I,P B E J,N A D G,P D M O,N M O R,N M O Q],[a1,a0,b0,a2,a4,a3,a5,c5,q D I,c2,f A A,l5,h2,a J K,c8,h3,q D R,f A Q,m S T,q D T,e I Q,w7,e0,u1,j D S,i D L,f E L]),
  ([P M O S,N G O S],[a5,c A Q,c A R]), ([P D G J,P B E J,N G O S,P D M O,N M O Q,P E F I,N M O R],[a1,a0,a2,a4,c5,q E D,c2,f J M,l5,q E B,h3,q E A,f A Q]),
  ([N K M O,N E O Q,N B F I,P B E G,P E F I,N B E F,N M O S,N M O R,N M O Q],[a1,a0,a5,e Q K,o S O,a9,l F K,b3,y1,g8,a B Q,u1,f E T]), ([P Q R S,N B F I,N G O S,P E F I,P E F L,P D E J,P B E G,N B E F,N M O R,N M O Q,P G I Q,P D E O],[a1,a0,b0,a2,a4,a5,q E D,m J K,d O K,a9,f A A,d O T,b3,g J A,m K G,g8,q E F,v0,f M Q,g G O,g Q L,t0,j R T,e Q M,y1,m K F,a B M,l B M,f E T]),
  ([P B E J,P E F I,P D G M],[a1,a0,b0,a2,a4,a3,a5,c5,q D R,e7,a7,c2,b2,a6,i0,q E D,f9,m2,g5,t6,l8,a T J,c S E,c S G,g M O,c D E,q E E,a S T,e8,g1,e0,d F Q,x3,n1,a I F,d J R,d J S,m9,a F S,a I E,a O I,a J J,q E G,f A Q,m I E,m I Q,h3,d O Q,g A D,j R S]), ([P L Q R,N B F I,N E G K,P E F I,N G O R,P G I L],[a1,a0,m I E,c2,d O Q,m I Q,j R S]),
  ([P K M O,P E F I,P D G M],[a1,a0,b0,a2,a4,a3,a5,c5,q D R,q E I,a9,e7,b6,a7,e L L,g6,b2,l5,g R G,h D B,i5,m J L,h0,b3,b E L,b S J,f9,a S T,e8,j6,f A B,c O M,w0,g G O,g Q R,e0,g F J,c B S,m7,c D E,d G O,h Q T,b Q J,n9,n1,v0,m J J,g8,d J R,g Q L,q E J,c F S,e Q M,n3,e J O,f A Q,i4,g M R,m J O,l D B,f G R,g F T,h G Q,y1,j R S,l R D,m J F,w4]), ([P E O Q,P I K M,P D G M,P Q R S],[a3,a5,a6,i0,f L Q,g J A,g5,t6,h O Q,q B R,o K F]),
  ([N B F I,P E J K,P J K Q,P Q R S,P B F J,N E G J,P E F I,P I K M,N F I L],[a1,a0,a3,a5,y1,a9,j6,a6,h I L,b3,g8,u1,f G R,h O J,h G Q,f K Q,j D I]), ([P E F I,P D G M],[a1,a0,a2,a3,a5,c5,q D R,q E I,q E K,b6,a7,c2,a6,i0,q E D,h0,b E L,g5,t6,e Q K,e T K,e T G,c S E,c B S,g M O,h3,o S O,f A Q,m S T,q E L,w7,l F K,l D J,l F L,l F Q,n9,q E M,h Q T,j D I,f K Q,f T F,o K J,a I R,i A J])
]
private def rsF34 : List (List Lit × List Cid) := [
  ([P I K M,P B F I,P D G M,P A E F,P Q R S],[a1,a0,a2,a3,a5,c5,q D R,q E O,a9,b6,g6,a6,i0,q E D,a J B,d7,b3,g5,t6,h7,q B R,g B D,i A J,q B Q,m S S,m S T,a I R,e G T,w7,f T F,b T E,j D Q,j D S,m K A,d4,l3,h I G,j D A,n1,h M J,l R O,d0,h G E,f G I,i4,i F D,m J O,j F L]), ([P B F I,P A E F,P D G M,P I L R,P Q R S],[a1,a0,a2,a4,a3,a5,c5,q D R,q E O,q E Q,d1,b6,a6,m J L,q E D,a J B,a J T,m K G,n3,m R F,m R G,e Q K,v0,e G T,g B E,l5,c F R,d4,l3,c G E,n1,f S B,i4,d0,h G E,m J E,f S M,j F L]),
  ([N I K M,P A E F,P D G M,P B E F,P I L R],[a0,a2,a4,a3,a5,c5,q D R,q E O,a6,m J L,q E D,d7,g5,n3,m R F,e Q K,q B R,c R L,e G T,l5,q B Q,h D L,g K G,c G A,d4,i4,v3,m J O,n1,d0,h G E,j F L,f S M]), ([P K M O,N F I L,P Q R S,P D G M],[a1,a0,b0,a2,a4,a3,a5,c5,q D R,q E K,a9,b6,b2,c I M,l5,i5,q7,a6,m J L,d E B,d7,d L Q,e A K,n J R,b3,a T G,c I K,c O M,n B D,q B Q,q E R,q E S,f1,h7,m7,a Q F,a S A,g K G,y1,g G F,g K B,l L R,l L T,m J T,d F D,n9,d4,a R L,d D A,l9,a D D,f F M,h M G,v3,a R K,f I M,a G Q,f A T,l R F,f G I,a I L,d0,c T M,i F B,f S L,l M I,j F J,d T E,i T J,e G T,e G R,m R D,n A D,f G G]),
  ([N D G J,P E F J,P J K Q,P A E F,P E L R,P Q R S,P D G M,P B E F,P A B F,P B F J],[a1,a0,a2,a3,a5,c5,h I G,q D R,q E O,v3,a D E,a9,b T E,a6,h M J,n1,b3,m K A,f G I,a B L,d0,h7,i F F,i F D,l R O,j F L,i4,m J O]), ([N F J K,N F I L,P Q R S,P D G M],[a0,a2,a4,a3,a5,c5,q D R,q E O,q E T,d F D,n9,d4,e J L,b K I,a6,i0,q E D,d E B,d L Q,e A K,n J R,b K J,m K G,t6,e Q K,m S S,m S T,q E R,a E Q,a J S,e G T,e J M,y1,a B T,q F A,f J M,j D S,a B D,f K Q,h M Q,h O A,q D Q]),
  ([N F I L,P Q R S,P D G M],[a1,a0,a2,a4,a3,a5,q D R,q E O,q E T,q F B,a9,b6,b2,a6,i0,q E D,d E B,d7,d L Q,e A K,n J R,b3,m2,g5,m K G,e Q K,m S T,q E R,a T J,q B R,w7,y1,q B Q,l M R,a S E,j D Q,g L I,f K Q,l Q D,h O A,h O G,h R J,d6,h8,h M R,o1,l B J,h O L,h0,h I O]), ([P A B E,N A F G,N F O Q,N F G J,P J K Q,P B E F,N A D O],[a0,h I O,h M R,h0,l B J]),
  ([N B E I,N E F G,P I L R,N E G J,N F O Q,P J K Q,N A D O,P M R S,P D F G,P I K M,N B D O],[a1,a0,a8,a2,a5,d M F,a9,d L O,g J E,b F M,b3,h8,o1,g J M,h O L,q F E,d A D,d6,i D L,l G Q]), ([P B E I,N B F J,N A D O,P F G O,P I K M,N B D M,N F G J],[a1,a0,i A F,a9,b6,b3,h R J,x1,h O A,h G J]),
  ([P F J K,P I K M,P M R S,P F G O,N E F I,P F I L,N F O Q,P J K O,P D M O,P Q R S,P D F J,N M O S],[a1,a0,a8,a2,a4,a3,a5,c5,f J B,a9,d1,g6,u3,g K G,d7,a6,d B T,b3,y5,m S S,m S T,g E I,g J D,g F G,w4,w7,j D Q,f K Q,f T F,a I R,i D R,q F G,q F F,b E G,g D K,h O G,i D I,b E F,w3,h I K,z0,g F S,g2,h M S,h T R]), ([N A D O,P E G O,N E F I,P E F J,P F J O,P I K M,P Q R S,P M R S,P F I L,N K Q R,N M O S,P F K M,N F K L,P B F J,P I L O],[a1,a0,a8,b0,a2,a4,a3,a5,c5,h O I,c R E,w7,g6,u3,l8,b2,d7,a6,d D T,d E E,b T E,y5,g E I,g S G,g D K,g E Q,g G B,d F D,m S S,o S O,m J T,m K A,w4,z6,w3,l R G,l R Q,g F S,h Q J,h T O,f T F,h M S,i D I,z0]),
  ([P I K M,P Q R S,P D G M],[a1,a0,a8,b0,a2,a4,a3,a5,c5,q D R,q E O,q F D,v9,f4,c2,g6,q6,b2,a6,i0,m J L,q E D,u3,d7,c F B,m2,g5,h F Q,m K G,t6,m T I,y5,q A A,b Q A,a T J,h E Q,t9,q B R,m G G,g F G,c G S,z6,b O M,l O K,c O O,q B Q,m7,a S E,g L I,q F I,b Q J,n9,d4,l O A,b Q I,b E A,b F G,b T E,h D S,m J M,g D K,b E F,m K A,l M J,q F J,q B A,f K Q,j D A,j D S,l R Q,w4,m J R,m T B,d D J,f K A]), ([P Q R S,P D G M],[a1,a0,a2,a4,a3,a5,q D R,q E O,q F D,q F K,b2,a6,q E D,d7,c D R,a T G,g5,m K G,e Q K,q A A,e O J,q B R,v0,q B Q,e Q M,g K G,g O T,d4,l O G,g E J]),
  ([P D G M],[a1,a0,b0,a2,a4,a3,a5,c5,q D R,q E O,q F L,a9,c2,b2,a6,q E D,d7,f A Q,b3,g5,l8,q A A,h7,q B R,c S E,m Q L,q B Q,g M O,m J O,c O M,h3,i4,m7,c I K,g K G,m J T,d4,l R F,g E J]), ([N F I L,P K M O,P F I K,P L Q R,P I K M,N E F I],[a1,a0,b0,a2,a4,a3,c5,c9,g K B,h A I,l L R,e A J,n J R,b6,b2,g S S,d D A,c O M,f1,m7,g3,l2,f I Q,m Q O,m J T])
]
private def rsF35 : List (List Lit × List Cid) := [
  ([N F J M,P D F G,P F G O,P E Q R,N D F I,N J M S,P I R S,N J M R,P I Q R],[a3,m A O,d I T,j E D,f A T,c T B]), ([N E I L,P K M O,P E Q R,P D E F,P I Q R,P L Q R,P I K M],[a1,a0,b0,a2,a4,a3,c5,c9,m Q D,a9,b6,a7,c2,q6,b2,l5,g S S,i5,q7,f1,o S J,c I K,m G E,b3,e8,c O M,w0,l8,g G I,g3,d R S,m7,x1,h8,i L E,l L R,n F I,q F O,a E K,g J Q,g J R,b K B,m J G,m J T,m I E,e E O,n A B,n A S,m M I,m J I,m J O,b I E,e F B,q F Q,f L E,d4,g K G,h R A,f A T,c T B,h G F,j F M,f S M]),
  ([P K M O,P D E F,P I Q R,P I K M,N Q S T,P L Q R,P E Q R],[a1,a0,b0,a2,a4,a3,c5,c9,q F R,m Q D,a9,a7,c2,m Q E,b2,l5,g R G,i5,q7,o S J,c I K,b3,i K T,e8,j6,c O M,w0,l8,b I B,d R S,a F Q,h4,d G L,j S I,n E E,m7,j T S,l A F,l L R,m0,b O M,l G R,g F D,g F E,g G B,g E Q,c B K,m A D,m D J,m J T,l G D,c B J,d E E,d L S,i J J,o1,f A T,f L B,i D I,d I S,q9,f E O,l R I,f J E,j Q M,f L E,n A S,d4,e O B,g K G,l T D,d D D]), ([P F G O,P A B D,P M O R,P M O S,P G R S,P I K M,P E I K,P D E F],[a8,a3,a5,c5,q E D,a6,b4,g D M,b M Q,o1,f M B,g J I,g T O,g T R,f8,q B R,e T S,f B R,n K E]),
  ([N K O R,P B D F,P A B D,P D E K,P M O R,N F G S,P I Q R,P E I Q],[a5,c5,l J B,e T S,f O M,m D B,h L B,i M L]), ([P B D F,P E I Q,P I Q R,N E F K,P E I L,P O Q S,N F G R,P A B D,P D E K,P M O R,P D E F,N J M R,P F Q R,P D F G],[a1,a0,a2,a4,a3,a5,c5,c9,l G D,a G F,f B B,a9,a7,f4,a6,e I F,e T D,h2,f B I,q G A,v4,h D K,e8,j I G,j I L,x9,n J R,b E T,a F Q,e M Q,l R I,m B M,f B F,f A Q,t8,l S M,l S T,d L A,e M E,q B R,l T K,o8,i M I,j T D,h L B,e R Q,d G O,n A T,i K I,m B Q,q5]),
  ([P E I L,N J M R,P I K M,P L Q R,P D E F,P M O R,P I Q R,P O Q S,P F Q R],[a1,a0,a2,a4,a3,a5,c5,c9,a9,d1,a7,v9,f4,c2,q6,a6,c A O,e T D,h2,o S J,b3,c F B,c B K,c R E,h B L,e8,b I B,i K T,c B J,x9,j S I,a F Q,h4,d G L,e M Q,b O M,b O T,m0,q F T,i K M,i K O,b L R,l G D,i J J,o1,g D R,c1,b F I,v1,q G B,d I S,q9,l R I,i K L,d4,j9,d J B,l T B,l T D,f A O,e O B,f O M,n A S,h L Q,j O Q,h I A,g2,h T E,f D O,m O T,e R S,n A F,j T B,g L A]), ([P A B D,P I L O,N F M O,N I L Q,N A G M,P B D F],[a1,a0,a2,a4,h L B,e7,h M E,i M R,o3,d L A]),
  ([N J M R,P D E F,P E Q R,P L Q R,P I K M,P I Q R,P F Q R,N Q S T],[a1,a0,a2,a4,a3,a5,c5,c9,q F S,a9,b6,a7,f4,c2,q6,b2,a6,e T D,h2,o S J,b3,h3,i L M,h B L,e8,c A O,c K G,x9,c B K,f A M,c B J,q G D,f1,e E I,l2,i8,d5,m Q O,x1,h8,o8,g D D,g T O,d S A,d S K,e E O,a E K,b K R,l L M,n A S,h R J,h L S,d4,i B K,j9,h G J,h R A,f F K,l T M,q G E,c T B,h G F,i A T,j F M,m B Q,f F L,m O J,m O S,c Q B]), ([P K R S,P A D F,P J M R,P B D J,N I J M,P M O R,P I K M,P F I K,P D F G,P D E L,P B D F,P F J K],[a1,a0,a2,a4,a3,a5,c5,f4,b Q M,c I R,a6,f S R,m B Q,m K Q,d D Q,f J A,f I S,l S G,l T E,e T Q,x9,d5,f K L,m O S,i O B,e G L]),
  ([N F G R,P A D F,P D F G,P D E L,P J M R,P B D J,P F J M,N I J M,P F L O,P M O R,P I K M,P F I K],[a3,a5,c5,b R B,l T E,l S G,a6,b R A,d5,e T Q,l T L,l T M,f J K,v6,i M M,f J A,e G L,m O S]), ([P F J K,P D F G,P B D F,N I J M,P D E L,P J M R,P B D J,P M O R,P I K M,P F I K,N E F L,P A E I],[a1,a0,a2,a4,a3,a5,c5,c9,h A I,b6,f4,b Q M,b2,f R B,a F T,c A O,h I B,i1,c A M,q G G,f I O,c O F,n A R,c O E,e B R,e F M,q G I,m A E,f I S,m L Q,m M A,e O K,e T K,m K S]),
  ([N G R S,N I J M,P G O R],[b0,a2,a4,a5,c5,b2,m L Q,m L T,e O K,c S E,m K S,l8]), ([P J M O,P B D F,P F I K,N E I K,P D E I,P M O R,N K M O],[a1,a0,a2,a4,a3,c5,o7,b O A,b6,b2,a6,h A G,g T G,h E G,m I L,h D M,g3,e T S,q G K,e E B,f Q Q,l S I]),
  ([N A B D,P D E F,P E Q R,P I K M,P J M R,P M O R,N K M O],[a1,a0,a2,a4,a3,a5,c5,c9,a9,b6,a7,v9,f4,b2,y3,h4,d0,c T B,a6,b T R,c A O,h2,o O T,o S J,b3,c F B,g G G,i8,c A M,e8,c T D,d R S,i K T,g4,x1,q G K,q G L,b E O,d5,g D D,g T O,i A T,i B I,b K R,d D Q,h R J,g3,f Q Q,q G J,l S G,t8,e T Q,x9,f R F,f K L,e E I,l L L,i O B,i O I,l L M,e E B,e G L,c T M,y1,m O Q,n A T,i A S,f F L,j F K,m B J]), ([P B D F,P D F G,P A B D,P J M R,P I K M,P F I K,N J M O],[a2,a4,c5,f B A,f B B,b2,l S G,e T Q,f O I,v6,h J D,b7])
]
private def rsF36 : List (List Lit × List Cid) := [
  ([N F J M,P D F K,N J M O,N E F K,P J M R,P M R S,P I Q R,P A B D,P M O Q,P I L M,N L O Q,P B E F,P F I L],[a2,a4,a3,a5,c5,c9,e B D,l L M,h2,e E I,e R Q,v3,i K T,m O S,d G L,f D O,l G D,j Q I,j O Q,i O E,n A T,e B J]), ([N F G R,N F G M,P I K M,P D E F,N B D F,P J M R,N J M O,P I Q R,P A B D,P J O R,P L Q R],[a1,a0,a3,a5,c5,c9,a9,d1,a7,v9,f4,c2,a6,o S J,b3,l S E,l S F,c F B,c1,d I M,l9,d I Q,d5,q9,l S G,b O M,o8,e T Q,x9,a S J,i K M,h L Q,d L S,q G Q,a S D,g K S,j Q I,d D E,h I A,h5,g2,e O T,h T E,m O S,f D O]),
  ([P D F G,N J M O,P A B D,P G R S,P D E F,P J M R,P I K M,P I Q R,P L Q R,P M O R],[a1,a0,a2,a4,a5,c9,c K E,a9,b6,g J I,h2,o S J,b3,d R S,q G O,q G R,a R D,g D R,a R B,o1,v4,h8,l3]), ([P M O Q,N D F G,P I K M,P A B D],[a1,a0,a2,a4,a3,a5,a9,e7,b2,a6,b3,o8,g T O,a F B,i J J,o3,m0]),
  ([P I J M,P G R S,P A B D,P J M R],[a1,a0,c9,d1,e7,h T D,j K D,v4]), ([N J M O,P G R S,P A B D,P I K M,P D E F,P J M R,P I Q R,P L Q R,P M O R],[q I A,q G S,d5,q G T]),
  ([P E I K,P F K O,P A B D,P G R S,P I K M,P L Q R,P M O R,P J M O,P D E F],[a1,a0,a2,a4,a3,a5,c5,c9,g S J,a9,f4,b2,c I J,a6,o S J,b3,f O D,h E G,h E I,h D M,d R S,e T S,f A O,c S E,e T K,q F T,b L R,o1,g D R,l S I,l S T,l T I,d Q L,t8,h T E,h J D,v4,q9,j J L]), ([P G R S,P A B D,P I K M,P L Q R,P D E F,N K M O,P J M R,P I Q R],[a1,a0,a2,a4,a3,c5,c9,a9,e7,b6,c2,b2,a6,h2,o S J,b3,h3,d R S,q I B,b O O,c I J,f O D,h E G,b O M,h D M,o3,e T S,i K M,m0,e B J,q I D,h8,e E B,l3,j K F,v4]),
  ([P D E F,P I K M,N Q S T,P L Q R,P I Q R,P E Q R,P F Q R],[a1,a0,a8,a2,a4,a3,a5,c5,c9,q F S,q G F,a9,e7,b6,a7,c2,l6,q6,b2,c I F,a6,h2,o S J,b T R,c I R,b3,h3,b S L,f9,b T G,e8,d R S,c A O,q G M,a T S,u3,b O O,c A M,q I E,y5,e I F,m K Q,m L A,m L K,m L L,m L T,q G K,i K Q,n A S,e T Q,d K F,e M I,c S E,b O F,f K G,g G G,e O B,g S T,f D G,h D M,e T K,g E K,f1,e T R,m K K,d4,b F O,i6,g K I,m L J,e S F,d D O,m L S,i T G,m6,m K R,b K M,d R O,b K K,f B A,d J B]), ([N G R S,P E F I],[a1,a0,a2,a4,a3,c5,c9,a7,l6,q6,b2,m K L,n7,m L K,f9,b A I,a T S,m L R,d K F,c R L,a F L,d S O,n3,n E E,c B J,j S L,e T Q,q G K,m I B]),
  ([N M O R,N F I L,P L Q R,N I J M,P J K R,P B D G,P D E K,P F Q R,P E F Q],[a1,a0,b0,a2,a4,c5,c2,c O M,b2,h3,m7,q7,h D K,l8,l I S,i Q Q,f S F,m J O,m J T,n A S,m Q O,e J I]), ([N J M R,P B D G,P A B D,P J K R,N F I L,P D E M,N I J M,P E F Q,P F Q R,P L Q R,P M O R],[a1,a0,a8,a3,a5,c5,c I S,y8,m Q O,c K G,f4,c2,a6,a O F,e I D,e J I,d5,x9,n A S,o8,e J B,h L D,e2,j Q F,f D O,m O J,m O S,c Q B]),
  ([N J M O,P M R S,P J M R,N F I K,P A B D,P B D G,P F Q R,P E F Q,P I K M,N L O Q,P E F L,N E J M,P I L O],[a1,a0,a2,a4,a3,a5,c5,c9,e F R,j T K,j T M,a9,e7,b2,e K T,f1,b3,f O I,m O S,i8,o3,f D O,l I D,m0,j Q I,j Q D,i O G,n A T,e E B]), ([N K M R,N D G R,N F I K,P M O R,P J M R,P A B D,P B D G,P F Q R,P E F Q,P I K M,P E F L,N F I L],[a1,a0,a2,a4,a3,c5,a9,e7,a7,f4,b2,a6,e T Q,b3,x9,f O I,g8,e J B,o3,h Q T,m0,g I G,q I K,c I J,h E G,h D M,e T S,y2,j K F]),
  ([P B D G,N I J M,P F Q R,P I K M,P L Q R,N K M Q,P K Q R,N D E F],[a1,a0,a2,a4,a3,c9,a9,e7,a7,v9,c I F,a F L,e0,d7,d F Q,d F S,b3,c F B,n E E,q I G,o M K,u1,v4,g8,h Q T,i1,i L B,l I F,b I K,v1,j I S,q I I,b J G,d I E,q I J,q I L,f M R,j K E,o3,m0]), ([N B D G,P E F I,P I K M,P L Q R],[a1,a0,a2,a4,a3,c9,a9,a7,c2,b2,h2,b3,f9,m9,a T S,g8,d K F,u1,g R S,n E E,d G B])
]
private def rsF37 : List (List Lit × List Cid) := [
  ([P I K M,P F Q R,P L Q R,N K M Q,P K Q R,N Q S T,P I Q R,P E Q R],[a1,a0,a3,c9,q I F,a7,v9,g1,d7,c F B,q I O,o M K,q I M,l9,i L F]), ([P E G R,N D G R,P B E G],[a3,a M M,i F L]),
  ([N K M R,N J M O,P A B D,P B D G,P J M R,N B D I,N F I L,N I K M,P L Q R],[a1,a0,a2,a4,a3,e Q Q,e Q R,m Q T,f4,b2,a6,d L A,m O L,x9,f D O,e J B,j Q I,i O I]), ([P E F I,P A B D,P B D G,P J M R,N F I L,N I K M,P L Q R,P F I K,P F Q R],[a1,a0,b0,a2,a4,a3,c5,q I G,b O A,c D R,e7,c2,e J A,f D A,b2,c I R,a F K,a6,v4,e8,q I R,d F Q,d F S,l J L,l K I,i4,v1,f O B,q I I,o3,c Q O,i5,j7,c8,z7,q I S,h D K,j I R,m7,n B M,j T Q,j K I,e K T,d K T,m Q J]),
  ([P A B D,P J M R,P B D G,P L Q R,N I K M,N I M Q,N F I L,P F I K,P F Q R],[a1,a0,a2,a4,a3,c5,q I T,c D R,b6,e A J,e A M,n J R,m Q T,f1,f M R,g S T,h D K,m I I,g3,e S J,q G K,n O E,v4,l9,j J F]), ([N A B D,N F I L,P L Q R,N K M Q,N I K M],[a1,a0,b0,a2,a4,a3,c5,c9,e D T,a7,g6,e J A,y3,e0,h4,d0,a6,h2,i K T,e8,d6,e A I,e A J,n L F,m Q J,m Q T,f S O,h D K,m7,c O L,c O M,c L B,i5,g A L,c8,n B M,e G L,e R A,i M T,h D M]),
  ([N F I L,P B D G,P F Q R,P L Q R,N I K M,N K M Q],[a1,a0,a2,a4,a3,c9,c F R,e I L,q J B,c D R,a7,f R K,c F O,q J A,m Q O,d O Q,e A J,h Q T,h R Q,e8,i1,d F S,l I F,y8,q I I,a O G,q I J]), ([P E F I,P A B D,P L Q R,P B D G,P I Q R,P F I L],[a1,a0,b0,a2,a4,a3,a5,c9,q I G,b6,a7,c2,j R T,f D A,a F K,a F L,a6,v4,b E L,b I R,i1,e8,n E E,q I R,b I Q,h Q T,o M K,j S Q,l J M,l K I,t4,n9,d A O,v1,o8,h G Q,h L O]),
  ([P E J K,P M O Q,P J Q R,P A B D,P B D G,P D E F,P K R S,N K M R,N I J O,P D E M,N E F Q,P L Q R,P G R S],[a1,a0,a4,a3,a5,c5,c9,v4,a9,e7,f4,c2,b I R,a F K,a6,i1,l E T,q I R,o8,g T O,i2,x9,a F T,a L E,a M O,d G O,d G R,j S F,e S L,e M Q,b7,d G L,l K D,l K G,g D R,b Q L,d L I,e O T,c1,l T M,i K M,m O S,i M S,l G D,f D O,h L B,j O Q,q9]), ([P E J M,N D G S,P F I L,N B D F,N D K L,N E J K,P I Q R,P K R S,N A G M,P A B D,P D E M],[a1,a0,a4,c9,b I O,a O F,h0,b6,a O O,h L D,h L I,b G R,h L E,e2,h L R,j Q F,q5,d A I,h R A,h R S,a D R,j9,b I G,l R E,i L I,d D B]),
  ([P I L M,P D E I,N B D F,N J M R,P I Q R,N I L Q,P D E F,P F I L],[a1,a0,a4,c9,b6,i K T,i L I,d M K,d I S,h R A,l R I,j9,i K L,d4]), ([P F I Q,P A B E,P B E J,P D F K,N A G M,P I Q R,N J K R,N K M R],[a4,c9,l R E,l R R,j9,h L Q,h G T]),
  ([N D G S,N B D F,P A B D,N E F I,P I Q R,N D K L,P K R S,N J M R,N I L Q,P F I L,N E J K,P D E M,P M O Q,P L Q R,P G R S],[a1,a0,a8,b0,a2,a4,a3,a5,c5,c9,e A E,h0,e F E,f8,c I F,d7,a6,e T D,j O L,o8,h D K,c1,l T M,q J G,q9,l I L,d G L,q J I,e E G,i J A,b B R,j Q F,b B Q,h L E,h R S,d A I,q J J,b O I,d L R,d J F,n M J,i L K]), ([N O Q T,N E J K,N I L Q,N L O Q,N I K O],[a2,a3,c Q D,e R Q,e R A,a6,c Q B,h D M,e E O,j T J]),
  ([N E I L,P M O Q,P G R S,N D G S,P A B D,N I L Q,P B D F,N L O Q],[a1,a0,a2,a4,a3,a5,d R J,e E I,b6,b2,a6,o8,g T O,q G E,b K R,l T M,g3,f B A]), ([N D F G,N F G M,N K M R,P D E K,P I Q R],[a1,a0,a2,a4,a3,i J F,b6,l L J,l J A,g3,d G L])
]
private def rsF38 : List (List Lit × List Cid) := [
  ([P M O Q,P O Q S,P I Q R,P A B D,N J M R,P F Q R,P L Q S,P G R S,N I L Q,P F I L,P D E M,P L Q R,P B D G,P J Q R,N I K M],[a1,a0,a2,a4,a3,a5,c5,v4,q J E,c K M,c K O,c D R,f4,c2,b2,h D B,a F K,a6,f O L,g T Q,e T D,d7,c K A,c Q L,j L A,f9,c F L,q I R,h D K,j I G,c E L,a F E,l K I,c G A,x9,v1,i4,q J O,q J F,q J L,m O S,f D O,j O L,q J K,c1,h J Q,q J M,a L L,i I O,q G B,d G L]), ([P E I Q,P K R S,P A B D,P D E F,P L Q R,P K M O,P O R S,P I Q R,P B D G,N K M R,P D E K,N E F Q],[a1,a0,b0,a2,a4,a3,l J A,b E T,c2,b2,q7,a F K,i O T,i Q Q,l R R,f9,l8,a I G,f D G,g E Q,g A D,f E O,l Q R,m I Q,l G D,l G M,j Q R,j Q M,l G J,m A D,g F E,q9,m D F,f A T,d R Q]),
  ([N J M R,N I L Q,P I Q R,P A B D,P F I L,P L Q R,P B D G,N I K M,P F Q R,P G R S,P D E M,P J Q R,N Q S T],[a1,a0,b0,a2,a4,a3,c5,q J E,v4,m6,c D R,b6,c2,a F K,a6,e T D,d7,q I R,m Q Q,h D K,j I G,l K I,e S K,c G A,v1,q J Q,i4,d5,c8,t4,c K D,f M Q,g S S,e T E,q J R,d G L,g3,q J I,f A T,h J D,y0,t8]), ([P K R S,N F G S,P B D F,P J K R,P A B D],[a0,a2,m B Q,f O B,t8,h J D]),
  ([P D F G,P B D F,P A B D,N I K M,P J K R],[a2,a4,c5,f B B,q J T,i4,c G A,f M R,n O E]), ([N K R S,P A B F,P G R S,N E G R,N I L Q,N I K M,N D F G,P D E K],[a1,a0,b0,a2,a4,a3,c5,a9,f4,c2,d G F,a6,e G G,i4,n A R,n A S,a K M,j D T,c G A,e M S,e E O,b E I,f F K,g S T,h D K,d O E,m7,h E D,c O L,l J I,l J J,t4,e R Q,n B M]),
  ([P K M R,N B F G,N E G R,P E I L,P A B D,N F G J,N D G R],[a1,a0,b0,a2,a4,a3,c5,d O F,f4,h D K,j K L,a6,f9,m7,e2,c O L,l J Q,h I M,l J R,t4,f M A,n B M,d O G,e R Q,h E T]), ([P B D F,P J K R,P D E K,P I Q R,P A B D,P G R S,P B D G,N I K M,N I L Q],[a1,a0,a2,a3,a5,a A T,v4,q K A,b6,f D A,a F K,a F L,a6,a Q F,q I R,a K M,t8,q K B,g T F,m D O,g3,f B O,f1,d G L,l F T,f F K,q K D,l J A,q J O,i O T,g T O,c8]),
  ([N K M R,P J M R,P I Q R,P A B D,P F I L,N I K M,N B D F,P L Q R,P G R S,P B D G],[a1,a0,b0,a2,a4,a3,c5,c9,c I T,c G A,e Q Q,e Q R,a G G,q J E,f4,c2,b2,a6,i4,d7,f O I,m J T,m O L,x9,f D I,f D O,j O L,j Q F,c1,e2,i J D,q9,a G K,d I S,a R Q,j O Q,g B I,l R R,d4,i K M,i R B,h J J,d L S,l G D,c8,d B O,z7,i J A,q G Q,e E G]), ([N I L Q,P G R S,P A B D,P I Q R,P F I L,P L Q R,N I K M,P B D G,P F Q R,P D E M,P J Q R,N Q S T],[a1,a0,b0,a2,a4,a3,c5,v4,q J E,q J S,e7,c2,a F K,a6,d7,c I R,q I R,l K I,v1,q K E,q K F,f M R,h D K,j K L,o3,m7,e2,i I T,d L A,c O L,a G K,e B O,j K I,j K J,g B F,j J O,t4,d4,d J I,n B M,j I B,e R Q,l T O]),
  ([P G R S,P A B D,N I K M,P L Q R,P I Q R,P B D G,P F Q R,P J Q R,N Q S T,N K M Q,P K Q R],[a1,a0,a2,a4,a3,v4,q J D,b6,c2,a F K,q I R,l K I,v1,j I S,b J G,d I E,q K G,l J S,l S M,m Q T,f1,a R B,g S T,a R D,g3]), ([N G R S,N I K M],[a2,a4,c5,c9,m K L,n7,n3,b A I,c R L,m L R]),
  ([N D F G,N B D G,P M Q R,P M R S,N I K M,P A B D],[a0,a8,a2,a4,a3,a5,c9,q K J,f8,a6,a Q L,d K G,h2,q A D,a I F,e2,i J L,g T O,l T T,c8,a S R,i Q E]), ([N M O Q,P G O S,N I L Q,N B D G,N I K M],[a1,a0,b0,a2,a4,c9,c8,d1,t4,h2,q7,h T F,a I F,l8,d B A,e2,u8,i R E,f K E]),
  ([P I L M,P M O Q,P L Q R,N K M R,P I Q R,P G R S,N I L Q,N B D F,N B D G,N F G M],[a1,a0,a2,a4,a3,a5,c9,d1,b6,a7,f4,b2,a6,h T F,h2,o8,g R T,z7,x9,d B A,l3,m9,d Q Q,a B R,d M K,d O Q,j S E,j T M,j S O,h L I,d7,h0,g D R,i1,l T M,t7,j T F,h L M]), ([P A D E,P E K M,N A G M,P L R S,P D E G,P G S T],[a1,a0,a3,h L O,f I D,g6,v1,l L A])
]
private def rsF39 : List (List Lit × List Cid) := [
  ([N A B F,N F K L,N K M R,P I Q R,N B D G],[a1,a0,a2,a4,c9,d A R,a7,h2,h S T,m9,l R R,d A O]), ([N D E F,P A B F,N A G M,P L R S,P D E G,P G S T,P F I O,N K M O,P F I L],[a0,a4,a3,c9,d7,i9,n E E,j R T,j T O,j S Q,i1,q K O,n9,h G Q]),
  ([N A B E,N E K L,N K M R,N B D G,P I Q R],[a1,a0,a2,a4,c9,d A J,b6,h2,h S R,l3,l J A,d A I]), ([N F K M,N E F I,N B D G,N K M R,P I Q R,N K M Q],[a2,a4,c9,e B I,l R R,b Q L,h2,d L R,b Q M,v3,b F B]),
  ([N F G R,N B D G,N K M R,P I Q R,N K M Q,P L Q R,P L R S,P G S T,P F I O,P F I L,N B D F,P M O Q],[a1,a0,a2,a4,a3,a5,c9,c L J,a7,f4,c2,c I F,a6,h2,c1,h T I,o8,g R T,l T M,x9,a I F,q9,q K Q,d G D,d R E,e2,q K R,h L R,a L K,e8,g I J,q K T,q K S,h L Q,i K M,a D J,d L S,h I S,h L G,d4,j T G,j9,d B R,h G T,i1,h0]), ([P D E F,N A D F,N K M R,N B D G,P I Q R,N F G M,P J R S,P G R S,P F G R],[a1,a0,a2,a4,c9,g D R,v9,l L J,j S F,j S G,b E B,h0,q K S,d4,h G T,j9]),
  ([P A B D,N K M R,P L Q R,P I Q R,N I K M,P M Q R,P F Q R,P J Q R,N Q S T,P K Q R],[a1,a0,a2,a4,a3,a5,c5,c9,c G A,e Q Q,m Q T,q K J,c M B,m R A,a7,f4,c2,b2,a6,h2,c E E,c F T,m6,q K I,f9,m R B,x9,e Q G,d K G,m9,q K K,a T S,d O Q,d O S,a G F,g J L,i L D,d K F,g R S,m K B,d G B,q K L,c I D,c L J,o8,q K M,c G K,c G O,e R Q,w4,m O S,q L A,b L K,f I S,b R K,q L B,h S T,d F O,q K R,g R D,d A R]), ([P F G R,P D F G,P J R S,N A B D,P G R S,P G J R],[a0,a4,a3,c9,f Q Q,b L E,e0,c T E,g E O,j9,d4]),
  ([P D F I,P B D J,P F I L],[a0,b0,a4,a3,a5,c9,i J D,a6,i L I,i A T,t4,g D D]), ([P M O Q,P B D J,N L O Q,P D E I,P F I L,N F J M],[a0,a2,a4,a3,a5,b2,a6,g D D,z7,i A T,l L M,i J A,e E I]),
  ([P E F J,P A E F,P E Q R,P K R S,P B F K,P F K M,N I K M,N L O Q,P F I L,N A B D],[b0,a2,a4,a3,c9,h G E,e0,h4,c T B,i K L,q L G,c8,f S M,g B K,g B O,i E M,j F M,l8,h G L,m J O,f G D]), ([N M O Q,N A B F,N I L Q,P F J K,P D E I,N I K M],[a1,a0,b0,a4,c9,c8,b6,t4,g B E,i K T,h G J,d E K]),
  ([N A B F,P F K M,N I L Q,N I K M,N A B D,P E Q R,P K R S,N L O Q,P F I L,P L Q R,P J R S],[a1,a0,a8,a2,a4,a3,a5,c9,q K J,b6,c2,o4,e0,h4,c T B,a6,h2,g A O,i K M,j E O,g3,q L E,c1,d A R,d E E,q L I,d4,j9,q L J,c T E,g D D,i A Q,i B K,i I O,h G J,d E K]), ([P M O Q,P F K M,N A B D,P F I L,P L Q R,N K M R,P I Q R,P E Q R,N I K M],[a1,a0,a2,a4,a3,a5,c5,c9,c G A,m Q T,q K J,b6,f4,c2,b2,h D B,h4,c S R,z8,c T B,a6,c T K,c E E,i4,c F L,i1,o8,g D D,g T O,z7,m G O,x9,e Q G,q J O,q J L,q L K,a G D,q L E,m O S,a A S,c1,f F L,h L Q,i I O,d E K,e E I,h G F,l L M,i A T,h L J,j F M,n9,m B Q]),
  ([N M O Q,P K R S,P E Q R,P D K M,P M R S,N A B D,P E I K,N I L Q,N I K M],[a1,b0,a2,a4,a3,c9,c8,b G M,t4,h4,c T B,g B O,q7,i K T,l8,d E K,h G F,h G M,h J O,f S M,i E J,j F M,f G D,m J O]), ([N K M R,P I Q R,P L Q R,P E Q R,P M Q R,P F Q R,P J Q R,N Q S T,P K Q R],[a1,a0,a2,a4,a3,c5,c9,c M B,a7,f4,b2,a6,e T Q,h2,q I Q,x9,c G A,e D T,m Q T,q L D,i4,e0,h4,c T B,q J B,e8,j G G,q L M,z7,q L L,b Q L,l R R,e B D,q L G,d E D,h G E])
]
private def rsF40 : List (List Lit × List Cid) := [
  ([N I L Q,N A E I,P D E I,N I K O,N O Q T],[a1,a0,b0,a2,a4,a3,c9,d E K,f4,b2,a6,i K T,f9,c G L,a T S,e R Q,i I R,h E T]), ([N A B D,P D E I,P L Q R,P D F G,N I K O,N O Q T,N B D J,N K M Q,N I K M],[a1,a0,q J B,q K J,b6,h G F,q L Q,g K E,l S M,c T D,f Q Q]),
  ([P F I L,P B E J,P A B E,P D J K,P G R S,P D F G,P I L O,N A G M,N J K O,N K M O,P L O R],[a4,c9,l L K,l S L,j9,f I S,h G T]), ([P D E I,N B D J,N I K M,P L Q R,P I Q R,P F Q R,P J Q R,N Q S T,N K M Q,P K Q R,P K M R],[a1,a0,b0,a2,a4,a3,a5,c5,c9,q K J,e D T,e2,e7,b6,a7,f4,g6,b2,f M R,g L O,g S T,h D K,a6,f K K,j K L,a M O,f9,l0,g3,e S J,m7,g G Q,a T S,c O L,c O M,h0,c L B,g O J,g G J,c8,c F K,o8,n B M,e R A,q L R,g O O,v4,n O E,d K F,l3,m9,h E T,d O R,e K T,e R Q,j T I,g G K,d B G,d6,g E G,q L S,b O B,d L Q,d J B,h I S,g K I,d4]),
  ([N F I L,N D E J,N A D E,N B D F,N B F I],[a1,a0,a4,c9,l9,y1,d O K,h G Q,a R G,n9,j9]), ([N B D J,P K M R,N I K M,P L Q R,P I Q R,P F Q R,P J Q R,N Q S T,N K M Q,P K Q R],[a1,a0,b0,a2,a4,a3,a5,c5,c9,q K J,q L T,e2,a7,f4,b2,g L O,g R J,h D K,a6,h4,f1,f9,j6,m7,q K I,a T S,c O L,c O M,d K G,m9,d K F,g O J,h E T,c F L,c8,c F K,c A J,g T O,n B M,i J L,e R A,e R Q,a G F,g J O,g O O,c G K,l J R,j T A,j T J,f I A,g G Q,q M A,g Q O,l S K,d B D,g D R]),
  ([N Q R S],[a1,a0,b0,a2,a4,a3,c5,b6,c S L,e I B,e L K,e S L,e T F,e T T,f A Q,f A S,g7,j7,q L O,q I Q,g B Q,g S T,h D K,q K J,q M B,m7,a I B,f S O,q J D,q K I,i J D,h4,c T D,g3,i J A,f Q Q,e E G,l S K]), ([P M Q R,P K M O,P B D F,P F I L,P I L Q,P D F G],[a0,a2,a4,a5,e1,b2,c I M,f Q J,h E K,c I K,l M J,l O G,m K F,f R E,f Q M,t8,y0]),
  ([N I K M,P D F G,P F I L,P B D F,N E I L],[a0,b0,a2,a4,a3,a5,e1,b2,a6,m2,i2,h E Q,c8,q7,n B D,e E L,l O K,q M E,e Q M,v0,f Q K,g D G,y0,i E F,t8]), ([P K M O,P D F G,N I J M,P B D F,P F I L,P B D J,N E I L,P A E I],[a1,a0,b0,a2,a4,a3,c5,e1,q M F,a9,b6,g6,q6,f Q I,b2,g B O,i5,q7,a6,b3,h I R,h G M,c O M,l8,n B D,b O K,m7,e E L,l L R,q M E,f A T,f M G,f M J,i E E,q0,d0,m G G,m J T,a D I,m J S,f G I,m T B,i F E,e G T,j F O]),
  ([P F G O,P J M Q,P A E I,P B D J,P D F G,P B D F,P J M O,P F I L,N E I L,N K M O],[a1,a0,a2,a4,a3,c5,e1,f A T,f Q L,f Q M,b6,g6,b2,a6,d0,m I I,q E D,e T Q,m S S,m J T,e E Q,e G T,l R G,j F O,f R E,i F E,h I B,f G I,h M I]), ([N M Q R,P D F G,P B D J,P B D F,P F I L,N E I L,N E I K,N I J M],[a1,a0,b0,a2,a4,a3,a5,c5,c9,e1,q0,b G L,a9,e7,b6,g6,b2,g1,a6,h2,l4,b I L,b3,m2,c Q O,i2,h D S,b I K,b O K,x1,h E Q,c O M,e O I,t9,e E D,v1,h I I,q M G,m7,f A J,l O J,e F T,q M I,i3,f K D,f Q A,g D G,m Q B,i Q G,a F F,i E F,i E I,f Q S,d4,i J Q,m D E,h M B,m B R,v6,m S S,e G T,j F O,d0,h J B,h Q A,m0,i R T]),
  ([N M O S,N A G J,N J M Q,N D J M,N L Q R,N E I K,N K M O],[a1,a0,a3,c5,e1,a9,e7,g6,m S T,b3,m S S,e E D,e G T,j A D,b J Q,m0,i T S,o3,d0]), ([P D F G,P B D J,P F I L,P B D F,P D E I],[a1,a0,b0,a2,a4,a3,a5,c9,e1,q L F,a G F,a9,b6,c2,b2,a6,f Q J,a K T,a G D,b3,l2,c R S,i2,c R Q,d5,t4,h E G,i K T,q M F,i8,x1,q M J,a E K,q M G,h E K,h3,e E L,l M J,l O G,f O R,g D F,m K F,f L E,a F B,a K E,f Q M,d4,h G M,z6,i B K,f G B,h G J,i E I,q M K,m B R,f B B,f F L,d0,m Q A,i T S,e G R]),
  ([P B D J,P D E I,P F I L,P B D F],[a1,a0,a8,a2,a4,a3,a5,c5,c9,e1,q M L,a9,b6,g6,b2,a F T,a6,h2,a Q L,b3,g3,l2,m2,i1,i2,a I F,f L S,g A O,g S S,g S T,b L A,d5,o4,c8,e T Q,h A E,g T I,i K G,g T K,m S S,m S T,e G T,e E D,e F I,l Q D,f F Q,f M M,i E D,j F O,d0,h G D,h O R,m0,i T F]), ([N D F G,P A B D,P B D G,P D J K,P J K Q,P D E I],[a1,a0,a2,a4,a3,a5,e1,b6,i J L,a6,g3,b L R,l Q D,h A E,f M M,i T I,h O R])
]
private def rsF41 : List (List Lit × List Cid) := [
  ([N K M O,N M O S,P F I L,P D E I,P B D F],[a1,a0,a2,a4,a3,c9,e1,e Q K,q M M,a9,e7,b6,a6,h2,m S T,i8,e2,o O T,b3,w7,e E D,b B D,b O K,h8,l3,q M O,f A T,f B B,i3,m D E,f Q A,i R T,h Q A]), ([P K M O,P D E I,P F I L,P B D F],[a1,a0,b0,a2,a4,c9,q M M,b6,g S S,h D B,a G J,g3,t4,n9,i K T,y0,q M F,f A T,o O T]),
  ([P D E I,P F I L,P B D F],[a1,a0,a2,a4,a3,a5,c9,e1,q M M,q M R,b6,b2,a6,a G M,e2,q M Q,l2,i2,i J S,d5,c8,g T I,m B R,o O T,g3,f B B]), ([P O S T,P M O S,P A B D,P B D F,N F G T],[a3,a5,e1,m F D,a6,f O Q,i2,h L B,d S I]),
  ([N G O Q,N O S T,N K O S,N L Q R,N F G O,P F J K,P F I L],[a1,l M R,z6,w7,q4,n A J]), ([N O S T,P D J K,N E F K,N F G S,N L Q R,P B D F,N F G O,P F J K,P F I L],[a1,a3,a5,e1,q M S,a6,h4,f1,i2,m D E,q B R,m B O,q O A,f Q A,h Q A,i S A,w7,m D A,n A J,l A R,q4]),
  ([P D J K,N K M O,P F I L,N F G O,P B D F,N F G T,N F G S],[a1,a0,a4,a3,a5,c5,c9,e1,q M S,a9,c2,g1,a6,b L R,h4,b3,i2,m D E,i J L,f D S,b O K,e K D,c8,f B A,a G J,i K M,m B G,l S G,n9,m T I,e T Q,q O B,q M T,c R E,m S T,o S O,w7,z6,i S A,f Q A,h Q A]), ([P I L Q,P B D J,P A B D,P F I L,N F G O,P E I L],[a2,a4,a3,a5,e1,z6,b2,a F T,a6,m2,f Q A,h E Q,h Q B,l E J,a O J,a O K]),
  ([N A G O,P M O S,N F G S,P D I K,P I K M,P B D J,P A B D,P B D F],[a2,a4,a3,a5,e1,b2,a6,a F F,i2,a F B,h L D,h J D,d T I,i J R,m B R]), ([P K O S,N F G S,P A B D,P B D F],[a0,a2,a3,a5,e1,a6,i2,q B R,f M T,m B O,h J D,t8]),
  ([N F J K,N F G O,P F I L,P B D F],[a0,a2,a4,a3,a5,c9,e1,q M S,n9,t8,d4,b2,g1,a6,h4,f1,a G J,i K L,i2,h J D,q O E,e J Q,f M Q,f O D,f O E,o S O]), ([P D F G,P F I L,P B D F],[a1,a0,a4,a3,a5,c5,e1,q M S,a9,c2,g6,a6,a F Q,h4,f1,b3,i2,f A T,f B B,f B D,m0,q O I,q O G,y0,m T K,c8,q O D,e2,q O E,c I A,w4,m S S,q M T,q O F,q O A,f Q A]),
  ([P F G J,N O S T,P Q R T,P K Q S],[a1,a2,a4,a3,a5,g T E,l L J,a6,w7,g T O,n A J,q B R,g T B]), ([P M O S,N I L Q,N D F G,P D E G,P A B D,P F G M],[a1,a0,a8,b0,a2,a4,a3,a5,c9,e1,q E D,c2,f8,q7,a6,b L R,f M D,g T T,c F G,c R S,g T O,h A E,c R Q,t4,e T I,q B R,g T R,c S D,h3,w9,d Q R,q4,h T F,q O K,f D I,h I M,e2,i T I,w7,m T R,n A J,m G A,j O I,f B T]),
  ([N B D J,P J L Q,P F G M,P L R S,P G J L,P O S T,P B D F,P B D G,P K M O],[a1,a0,a2,a4,a3,a5,c9,e1,e2,g6,a6,b L R,f K J,i Q E,i R E,h A E,f R J,f S F,v0,m J R,m T B,d D S,m D I,i S S]), ([N I L Q,N D F G,P A B D,P F G M,P B D F],[a1,a0,a8,b0,a2,a4,a3,a5,c5,c9,e1,a A T,a9,g6,b2,g1,a6,b L R,f F I,f9,i I F,c R S,g T O,u3,c R Q,t4,y5,g T R,q O L,l8,n B D,o S O,c I A,d Q R,e5,g S S,w4,h T F,d O E,q O M,h I M,f L T,f M J,d O G,m K D])
]
private def rsF42 : List (List Lit × List Cid) := [
  ([N F O S,P E I L,N E G M,P F G M,P G M Q],[a1,a0,a2,a4,a3,a5,c5,e1,b M A,m D I,g6,a6,b L R,m D K,h A E,m I R,v0,e T Q,m T B,m D J,w4,l G Q]), ([P F I L,P B D F],[a1,a0,a8,b0,a2,a4,a3,a5,c5,c9,e1,q M S,q O J,a9,d1,g6,b2,a F G,a6,h4,f1,a Q L,b3,f9,h Q R,c R S,i2,a T S,u3,c R Q,d S I,t4,q B R,y5,h D O,a K M,n E E,c L B,j S E,c O L,b L O,q O O,m7,h A E,z2,l D I,v0,h A A,q O Q,a M K,e Q M,e T M,f B O,a M J,a L T,l B I,f M M,m G D,h O R,h O S,f B T,d K F,h T D,h T E,h T F,j O D,d5,g2,m J T,m K D,t7,d R A,i O S,l I K]),
  ([P A B D,P I K Q,N G O Q,P B D G,N A F O],[a1,a0,a2,a3,a5,e1,h O R,a9,e7,a6,i T F,b3,i2,m0,q B R,o3,h O T]), ([P F G M,P B D F],[a1,a0,a8,b0,a2,a4,a3,a5,c5,c9,e1,q O R,a9,b6,g6,b K D,b2,g1,a6,b L R,f Q J,l L Q,a Q M,h2,b K A,b O D,i K K,g T O,h A E,d R L,i K O,a S L,e A J,n J R,t9,b F D,a R R,h B Q,f1,d G O,c O O,g3,i K F,i K I,m7,b K L,g A O,g S S,d5,g T K,d J T,o4,c8,g T I,i K G,m S S,m S T,e G T,e E D,e F I,l Q D,f F Q,f M M,q O S,d0,c T R,j F O,i E D]),
  ([P F G O,P A D F,P D E L,P E L R,P G M Q,P B D J,P B D F],[a1,a0,b0,a2,a4,a3,a5,c5,c9,e1,q O R,q O T,b6,a7,b2,g1,a6,h2,i2,e8,e G I,n J R,i J G,a M S,f I O,f I Q,h M I,l2,m I I,m K F,f G I,e T Q,q0,m J T,i F E,j F O]), ([P I K M,P E L Q,N G O Q,P E L R,P B D F,N A B D],[a1,a0,a2,a4,a3,c5,c9,e1,q O R,a9,c2,v0,g1,h4,d0,o O T,b3,e9,o S J,i8,g I M,i S I,a R L,d D A,d R S,c O O,a R K,q Q A,m7,c T M,i3,h A L,e E D,i T J,c M A,i A S,g D F]),
  ([N L R S,N G O Q,P B D F,N A B D],[b0,a2,a4,a3,a5,c5,c9,e1,v0,d0,a6,e G T,c T K,c Q F,i2,c Q G,b J Q,i S I,i T A,q Q B,c8,e Q M,q7,m K F,l8,f S F]), ([N I K M,P E L R,P D E L,N G O Q,P B D G,P G M Q,P I L Q],[b0,a2,a4,e1,c A J,v0,c8,e Q M,q7,m K F,l8,n B D,f S F,b J Q,i T A]),
  ([N G O S,P G M Q,P M Q S,N I J M],[a2,a4,e1,b2,m K F,m J S,q0]), ([N M Q R,N I K Q,P D E I,N K M Q],[c9,c M D,e Q M,c M A,i8,e E D]),
  ([P I K M,P G M Q,P B D F,P M Q R,N I K Q,P D E L,P L R S,P B D I,N F G O],[a1,a0,a2,a4,a3,a5,c9,e1,q O R,q O T,c F Q,a9,e7,b6,c2,g6,b2,g1,a F Q,a6,g D F,l L J,b T T,b3,o S J,l2,i8,c R S,i2,i A S,h R I,d R S,e E D,c R Q,c L I,d5,i T J,i B I,l L R,d T D,h E G,y1,m S S,h3,h E J,e G R,m O R,n A J,f F L,m B I]), ([P G M Q,N G O Q,N A B D,P B D F],[a1,a0,b0,a2,a4,a3,c9,e1,c A J,q O R,q O T,q Q D,a9,b6,a7,g6,v0,g1,h4,d0,h2,e G I,e K M,q B R,b3,m T B,l2,e8,i J G,q Q F,h7,e A K,f Q M,d E S,i3,c F O,q Q G,e A M,g D F,i A O,i A R,d D A,a R K,a D O,c T M,q Q I,e D T,c8,q7,l8,f K E,h D R,i Q L,m R I]),
  ([N I K M,P L R S,P I L R,P D E I,P A D G],[a1,b0,a2,a4,a3,a5,c5,e1,m R F,c D R,b2,a6,m J L,c R S,i2,c R Q,d5,c8,q B R,h E G,q7,c O M,l8,m7,f K E,h D R,h D K,m R I,e E A,i Q L]), ([P O S T,P K Q R,P B D F,P I K M,N E L Q,P L R S],[a1,a0,b0,a2,a4,a3,a5,c9,e1,q O R,q O T,a9,b6,a7,g6,q6,b2,g1,d I B,a6,h2,b3,o S J,i2,e8,d D A,d R S,d S A,d S B,e G I,n J R,n B Q,i J G,a M S,m S S,n B D,l2,l L R,n F I,e G R,m R D,f I Q,m M I,m J G,n A D]),
  ([N G O Q,N A B D,P B D F],[a1,a0,b0,a2,a4,a3,a5,c9,e1,q O R,q O T,q Q D,q Q J,a9,b6,a7,c2,b2,v0,g1,h4,d0,a6,h2,c A K,d D K,j2,b3,l2,i S I,c R S,e8,c L I,d5,c R Q,h7,e A K,h E G,l M I,q Q K,i8,x1,e E B,e E D,q Q L,l8,g B T,h A J,h G M,h3,f F T,e G R,i B I,m T R,n A J,y1,m O K,m B I,f F L]), ([N Q R T,N L Q R,P D E L,N D J M],[b0,a2,a4,a3,a5,e1,e G R,b2,a6,i T S,i2,h E K,t9,f A J])
]
private def rsF43 : List (List Lit × List Cid) := [
  ([N O S T,P E K M,P F I K,P A D F,P D E K,N E I K,P J M O,N F G S,P Q R T,N I J O],[b0,a2,a4,a3,a5,e1,e Q B,l8,b2,c I J,a6,m B R,m2,h D M,i J Q,h E Q,e E B,f J D,m B I,l O J,n A J,e E D]), ([P I K M,P D E L,P B D F,N D J M,P G O Q],[a1,a0,b0,a2,a4,a3,a5,c5,c9,e1,q O R,q O T,a9,b6,a7,c2,g6,b B R,b2,i L Q,g1,a6,b O D,b3,b B M,e2,m2,e8,i I T,o S J,c R S,f Q A,g D G,g O B,h A E,i2,b Q I,b B L,a I F,h E Q,h7,n J R,d D A,c R Q,a F D,a K G,d T I,e G I,b F I,a O L,l L R,a M S,i B I,h E G,i J G,e F T,i8,i Q K,y1,c L O,h3,a G D,h8,e T Q,q Q O,h J G,m Q B,d A J,f F L,q Q Q,h E J,m S S,m S T,e G T,e E D,j F O,l O J,v6,h Q D,h T T]),
  ([N A B D,P B D F],[a1,a0,b0,a2,a4,a3,a5,c5,c9,e1,q O R,q O T,q Q M,a9,b6,a7,b2,g1,h4,d0,a6,h2,l L J,b O D,m2,l2,c R S,g D G,i2,e8,g3,b Q I,c R Q,a K F,a K G,e K M,d5,e A K,n L F,h R M,i A R,h E G,i E I,d D A,a S G,c O M,q Q R,a D Q,c T S,m7,c8,q Q K,h D K,i E J,e G T,j G F]), ([P K M O,P B D F],[a1,a0,a2,a4,a3,q O R,q Q S,b6,a7,f M Q,g B O,g S S,a F G,h J D,h R O,t8,n J R,y0,f1,f A T,g3]),
  ([P M O S,P B D F],[a1,a0,a2,a4,a3,a5,c9,e1,q O R,q O T,q Q S,q Q T,a9,b6,a7,b2,g1,a6,h2,l L J,b O D,f B E,i2,e8,b Q I,i I L,e F T,n J R,b F I,f1,v1,g3,l2,f B B,d5,f O E,m B R,h J D,i J Q]), ([P B D F],[a1,a0,a2,a4,a3,a5,c9,e1,q O R,q O T,q Q S,q Q T,q R A,a9,e7,b6,a7,b2,g1,a6,h2,l L J,e Q K,m S T,b3,f B E,m2,e8,d R S,n J R,f1,g3,i8,f A T,f B B,e E D,m D E,i3,f Q A,a F D,h Q A,o3,i R T,m0]),
  ([P F I K,P B D G,P O S T,P I L R,P E F J,P D E I,P I K Q,P I K M],[a1,a0,b0,a2,a4,a3,a5,c5,c9,e1,w1,a9,g6,b2,a6,i8,i L G,h A M,b3,m2,i2,a K S,a K T,c T D,l9,g0,h8,h E Q,t9,i K L,a B G,a J E,l O J,c O O,l R G,i E K,m7,f G D,m J T]), ([N G O Q,P B E J,N I J M,P E F L,P F L R,P B D G,P A B D,P D E G,P O S T,P D E K,P E K Q,P F L Q],[a2,a4,a3,c5,c9,e1,i S T,b2,v0,a6,i S G,g I K,f D I,h M F,n8,m K F,f G I,e T Q,q0,m J T,i F I,i7]),
  ([N E I K,P F L R,P A B D,P O S T,P F L Q,N K Q R,P I K M,P I L R],[a1,a0,b0,a2,a4,a3,a5,c5,c9,e1,w1,e E D,b G L,a9,b6,g6,q6,b2,u2,a6,c S E,h2,b F Q,b I L,d G M,h0,b3,g0,m2,l2,i2,c R T,d G B,b I K,h8,c O R,h E Q,d5,v1,h R A,l3,c O L,j9,m7,d4,h B L,q R D,d I M,o S J,d F Q,l I R,l J D,a O Q,j A F,q R E,a O O,c D A,f D F,f Q A,c D G,i Q O,h Q B,f D O,i7,e2,j Q I,b B O]), ([N F I K,P I L R,P A B D,P E I L,P O S T,P F L R,P F L Q,P D I K,N K Q R],[a1,a0,b0,a2,a4,a3,a5,c5,c9,e1,w1,e I Q,l J E,a9,a7,g6,b2,c I F,a6,c S E,h2,d I M,b3,g0,m2,i2,c R T,i L F,b O K,g8,c O R,h E Q,d5,b E R,h Q T,m9,c O L,j A L,a M B,i1,i L B,m7,h0,b I K,h D K,v1,c3,q R E,b B J,c D A,f D F,f Q A,b B I,c D G,i Q O,h Q B,f D O,i7,e2,j Q I,b B O]),
  ([P B D G,P D E M,P E J M,P I K M,P E M Q,N A D E,P F M R,P G S T,P A B D,P G Q S],[a1,a0,b0,a4,a3,c5,e1,w1,f D O,a9,d1,a6,g I S,b3,c Q O,c O M,m7,j O T,h S I,h S L,h0,g2,i K I,t7]), ([N B D G,N A D E,N D G O,P E J M,P I K M],[a1,a0,a4,c9,a9,d1,x2,h T E,b3,h0,g2,i1,t7]),
  ([P G O Q,P I K M,P A B D,P I L R,P E I L,N F G S,P I L Q,P F I L,P O S T],[a1,a0,b0,a2,a4,a3,a5,c5,e1,m B K,a9,d1,b2,a6,c S E,b3,m2,c B Q,f Q A,g O B,g S G,h A E,i2,m D E,m K I,n B L,b I B,b O K,h E Q,c D F,b G D,q O E,l O Q,l B I,c O L,l O K,c D G,u1,e2,m7,d7,b B R,h Q F,i Q G,i Q J,j S J,l B D,l G F,v6,m D D,l I K,l J F,q R J,q R I,a O E,h S F,t7,g2]), ([P B D G,P I K M,P I L R,P F G O,P F I L,P E I K,N F O S,P I L Q,P A B D,P O S T,P D G O],[a1,a0,a2,a4,a3,c5,c9,e1,w1,a I G,f D G,f D I,h M F,a9,d1,v9,b2,a F L,a6,i8,m1,f E O,m I I,b3,c F B,n E E,f E L,f G I,f1,e T Q,o M K,z2,m J T,i F J,m K F,l I K,o1,l S A,f G K,j D B,l G F,j Q Q,h S I,h S L,h0,g2,i K I,t7]),
  ([N K M O,P A B D,N F G S,N M O S],[a1,a0,a8,b0,a2,a4,a3,c5,c9,e1,w1,e Q K,e T K,a9,d1,g6,b2,a6,m S T,n B D,f8,b3,m S S,m D E,c M K,x6,w4,d J O,c L L,b R L,c I A,e T Q,q R F,i8,a F Q,f1,m0,q R G,i L G,l9,q R K,z6,a Q S,b M I,b4,q R L,m J T,d K I,h T E,l I K,l R G,g J M,g2,d Q M,x2,h S S,o1,h0,n9,i1,j9,t7,h I A,f G K,h O O,d7,f L Q,l F J]), ([P E J K,N B D G,P K M O,P O S T,N F G M],[a1,a0,a2,a4,a3,c9,e1,a9,d1,a7,g G O,g R G,j S F,l A G,a6,d K G,b3,h Q T,j6,g S G,g8,g G B,v0,m K F,e Q M,g Q L,h T E,l L R,d7,g2,f G K,t7])
]
private def rsF44 : List (List Lit × List Cid) := [
  ([P I K M,N E J M,P G K L,P O S T,P E I K,P K M O,P F I K],[a1,a0,a8,b0,a2,a4,a3,c5,w1,g G I,g S J,l L R,g6,b2,f8,f1,c O M,g J R,m7,m K D,m J T,w4,l I K]), ([N B D G,P K M O,P O S T,N L Q R,N F G S],[a1,a0,b0,a2,a4,a3,c9,e1,a9,b6,a7,b2,g B O,l5,h D B,a6,d K G,d K J,b3,f9,a I B,l3,m9,t4,b M E,a T S,e2,h8,g8,h T F,q R O,d K F,b B R,i R E,d Q R,h0,g O B,x2,v0,q R Q,e Q M,g O T,m K F,l E E,f K E,d6,h I D]),
  ([P D E F,P I L Q,P B D J,N D G O,P A B D,N I Q R,P E F K],[a1,a0,a2,a4,a3,a5,c9,e1,w1,i Q I,a7,b2,a6,h2,a G O,m2,e8,j9,h E Q,e A Q,b Q O,l O K,l9,i T B,j A I,f Q A,h Q B]), ([N E I L,P B D J,P A B D,N D G O,N B D I,N I K M,P A D G,N E K M,P E F K,N K O S,N L Q R],[a1,a0,b0,a2,a4,a3,a5,c5,e1,e E L,e M G,b6,f1,a6,b T A,c O R,i2,h E Q,c O L,e F T,m7,f M Q,h D K,l0,e E A,i Q L,m R J,q R S,d B G,l I R,x6,m R I,d L B,i T G,j A M,f Q A,h Q B]),
  ([P I L Q,P B D J,P A B D,P D I L,N E G O,P E I L],[a2,a4,a3,a5,e1,l D I,b2,a6,m2,f Q A,h E Q,h Q B,j A M]), ([P G O S,P D E K,N L Q R,P B D G,N I K M,P K M O,P A B D,P O S T],[a1,a0,b0,a2,a4,a3,c5,e1,w1,a B G,f D I,e7,c I M,f M Q,h D B,i5,m G F,a F K,a6,m1,a B E,i Q Q,i R E,h D R,o3,t4,c O M,g A I,h E Q,x7,e2,m7,y0,h D K,b Q J,b Q I,q9,i R B,e B I,q R T,l I T,d L B,w4,q S A,e J F,o M K,i I T,i Q I,e B S,m A R,d J K,i T E,j A K,f Q A,h Q B]),
  ([N I L Q,P M S T,P E F G,N G O S,N G M Q,N L Q R,P E F J,P B D G],[b0,a2,a4,c5,c9,w1,q E D,c I A,e J F,b2,e K Q,e R K,w4,o M K,i K L,i K O,e B S,i S M,d J K,m A G,m A Q,g D O,m M I]), ([N E J M,N I K M,N L Q R,N F G S,P K M O,P A B D,P O S T],[a1,a0,b0,a2,a4,a3,c5,c9,e1,w1,q R R,a9,e7,b6,a7,b I R,b2,f M Q,l5,h D B,e5,b I L,b F R,o3,f A B,b I K,v1,q S B,c B S,m J L,v0,n3,m R G,e Q M,m D D,m K F,d J M,a Q M,d T T,l M L,d J B,g K G,d4,q S D,i S R,z2,l M J,d L B,f1,l9,m R F,l0,i S F,i S K,x6,e A Q,o0,e8,d B G]),
  ([N G O Q,P F L Q,P O S T,N I K M,P D E G,P E F L],[a2,a4,c9,e1,l D F,v0,n E E,g G B,e Q M,l B Q,m K F]), ([P G O Q,P E J M,P K M O],[a0,a4,a3,e1,c I M,a6,c I K,f Q A,g S G,h Q I,l A G,d E L]),
  ([N D E F,P I L Q,N I K M,N L Q R,P B D G,P K M O,P A B D,P O S T,N G O Q],[a1,a0,b0,a2,a4,a3,c5,c9,e1,e7,f M Q,h D B,v0,a F L,d F Q,o3,t4,e I L,e Q M,q S F,o M K,b R L,d Q G,x6,a K A,h R Q,q S B,m J L,m K F,m R F,i S R,d L B]), ([P I L Q,N I K M,P O S T,P B D G,P K M O,P A B D,P E J M,P D F M,N L Q R],[a1,a0,a2,a4,c9,e1,w1,q S G,a7,f D A,c I M,a Q M,v0,q S I,c I K,e Q M,a L Q,e8,a O F,f E A,e2,i R E,f D I,m J L,m K F,m R G,l M J,e A Q,l9,i S K]),
  ([N I K M,P K M O,N L Q R,P A B D,P O S T,N F G S],[a1,a0,b0,a2,a4,c5,c9,e1,w1,q R R,q S E,a9,g6,h D B,q S G,e5,t4,v0,e Q M,m D D,d J M,a Q M,q S J,c I A,e E L,e J F,w4,j S E,o M K,m B T,q9,a L K,q S B,m J L,m K F,n3,l M L,q S D,d J B,d4,g K G]), ([P D E F,N G M Q,P K M O,N L Q R,N G O S,P B D G,P I K M],[a1,a0,a2,a4,c9,w1,a9,c2,m J L,o S J,a G G,e5,l9,d I Q,i S J,b O M,b L T,g E Q,d J M,a Q M,d T T,l M J,l M L,l M M,q4,d J B,q9,g K G,i S L,d4,e B K,q S D,n A D]),
  ([N G M Q,N G O T,N B D I,N L Q R,P I K M,P B D G,P K M O,N G O S],[a1,a0,b0,a2,a4,a3,c5,c9,q S L,m Q D,a9,a7,m Q E,b2,m J L,a F L,d7,d F Q,c I K,b3,o M K,n E E,g Q L,g Q J,m0,e J F,l B Q,f K I,i S Q,i S R,b R L,e L E,e I Q,d D M,x6,n A D,m R D,m M I]), ([P D F I,N D O Q,N K M Q,N G O S,P G M Q,P I K M],[a1,a0,a2,a4,a3,c5,c9,e1,a9,a7,g6,b2,i L G,o S J,m K F,b3,i L F,d F Q,c M D,g8,q0,q Q F,e T Q,h Q T,m T B,m J T,j D J,x6,i7])
]
private def rsF45 : List (List Lit × List Cid) := [
  ([N L R S,P I L Q,P I K M,P F I L,P F G O,N F O S,P B D G,P A B D,P O S T,P D G O,P F L Q,N K Q R],[c5,x6,w4,q R F,q R L]), ([P L R S,P D E F,N D O S,P D K M,N G O T,P G M Q,N G O S,N K M Q,N F G S],[a1,a0,a2,a4,e1,w1,q E D,b T T,a9,g6,b2,m K F,m K E,m B T,m S S,m T B,e K F,w7,q9,c I M,m J S,m M O,m J M,a S I,f J E,c I K,e J T,n A Q,j Q O,g E J,e O E,d4,l S B,g K G,d D D]),
  ([P A B D,N M O S,N F G S],[a1,a0,b0,a2,a4,a3,c5,c9,e1,w1,q R M,a9,e7,e L L,e K Q,e R K,l8,q6,b2,a6,n B D,f M Q,b3,b S J,f9,q R R,q S K,o3,a B G,m0,a B E,b B J,i R D,b B I,a E E,a I G,f D F,f D I,f D J,f K Q,f E O,m G G,c0,q S M,b S R,b T S,q S O,m J K,m K E,d I M,l9,l L R,o M K,i K O,q S R,e B S,w4,q S Q,c G T]), ([N M O S,N F G S],[a1,a0,b0,a2,a4,a3,a5,c5,c9,e1,w1,q S S,a7,e K Q,e R K,a6,h2,n B D,e0,h4,d0,c T D,c T E,e4,c T K,i2,c O R,e8,i K O,i K T,i L I,o S J,j9,c O L,e B S,e E L,d E B,e A K,n L F,c8,d4,m7,i S M,f S M,g B O,h I G,h D K,b B M,h G L,q Q K,b B L,e D B,e G T,c T S,j G I,q Q E,i E J,f G B]),
  ([P D E F,P I L Q,N F G S],[a1,a0,a2,a4,a3,a5,c9,e1,w1,q S T,a9,d1,b6,a7,b2,a6,h2,q7,q E D,b3,m2,c R S,i2,e8,b4,h E Q,c Q T,e K D,c8,h7,o S J,b O L,c T D,l9,m B L,z6,l O K,l O Q,g O B,g E T,i Q G,d4,b Q K,m B R,d5,h S K,h T D,l2,j O R,f1,f D O,l B D,m Q B,g L E,e S I]), ([P F I L,P I L Q,N F G O,P E F I,P I L O],[a3,e1,z6,l A B,a6,g S G]),
  ([N L R S,N F G S],[a1,a0,a2,a4,a3,a5,c5,c9,e1,w1,q S T,a9,a7,f4,b2,a6,x6,w4,h2,c Q F,q7,q E D,b3,m2,i2,h F Q,c Q G,b4,h E Q,c L K,c8,b R L,c I A,c G S,q T A,e0,d7,d F Q,q T B,l E G,l9,i L F,i L G,d5,g8,c K J,h Q T,m9,c K I,a O K,g I D,f D I,j O K,l E B,a M J,f D O,h E K,l D F,e T M,m Q B]), ([P F L Q,P G O Q,P B D G,P A B D,P J O S,P D E J,N E J M,P E F L],[b0,a2,a4,a3,a5,e1,l E B,b2,a6,m2,h E K,i2,h E Q,t9,l E G,f A J,j O K,m Q B,f D O]),
  ([P G O Q,N F I K,N O S T,P D I K,P A B D,N L Q R,P J O S,N E J M,P E F L],[a1,a0,b0,a2,a4,a3,a5,c9,e1,a R I,a9,a7,v9,l8,d G Q,a6,h2,b3,i L L,q7,i2,g8,b T R,e T I,m9,h F D,c S D,q T E,y2,b R I,e L E,e K L,m Q B,f D O,j Q A,j Q B,n A J,e I Q]), ([P I L Q,N F G S],[a1,a0,a2,a4,a3,a5,c9,e1,w1,q S T,q T A,a9,e7,a7,e L L,f4,c2,b2,c I F,a6,h2,q7,q E D,e0,d7,d F Q,b3,b S J,c R S,i2,h F Q,b T R,b4,b S Q,c R Q,c8,n B Q,c G S,h F D,h B T,q T B,l9,i L F,i L G,d5,g8,y2,c K J,f O E,h E G,h Q T,m9,c K I,o3,h3,g I D,i L B,f D I,m0,d L F,b I K,q T F,b B K,v1,i T F,a O R,e I Q,a M J,l D F,e L E,m T R,n A J,m O K,j Q A,f D O]),
  ([N D E F,N E G M,N I L Q,N K M O,P B D G],[a1,a0,b0,a2,a4,a3,a5,e1,a7,c2,b2,d7,a6,j S L,c R S,i2,c R Q,d5,t4,h E G,j S O,h3,e J F]), ([P B D G,N G O Q,N F G S],[a1,a0,a2,a4,a3,a5,c9,e1,w1,q S T,q T D,q T G,a9,a7,c2,g6,b2,f R K,v0,a F K,a6,q7,q E D,b3,m B T,g A F,i2,b4,q9,q T I,c L I,e K D,c8,e8,i K M,o S J,h7,d L S,e B J,c T D,m B G,a B G,f D I,m T I,f F T,i T D,e5,q4,e B K,l M S,m T R,n A D,d J B,j0,j9,c B M,d4,f D O,i B B,j O M,e J Q,n A J,h E J]),
  ([N B D G,N I L Q],[a1,a0,b0,a2,a4,a3,a5,c9,e1,c2,b2,a6,f9,i2,a T S,t4,d K F,h T F,h F A,d Q R]), ([N F G S],[a1,a0,a2,a4,a3,a5,c9,e1,w1,q S T,q T D,q T G,a9,a7,c2,g6,b2,a6,h2,q7,q T K,b3,c F G,m B T,i2,b T R,a F K,q T J,q9,d T J,e K D,c8,e T I,h F D,g A F,f Q A,a S I,q T I,a F F,e8,i K M,o S J,h L Q,h7,d E E,e B J,c T D,m B G,m T I,e5,q4,m Q B,f D O,j O M,j O R,l O S,d D D,j9,d4,h L S,e J Q,h E J,c S D,n A J,w9,e B K,j O O]),
  ([N K M O,N M O T,P D E F,P A B D,P B D G,P E F G,P Q R T,P L R S],[a1,a0,a3,c9,w1,q T L,e K E,m T R,c2,g6,a6,g D T,i K M,m S S,m Q B,e B K,q E D,f D I,g D M,i T D,l M T,q9]), ([P O S T,P D O S,P B D G,P A B D],[w1,q T L,f E O,m1,a I G,i I D,j R J,a R E,c D G,f D O])
]
private def rsF46 : List (List Lit × List Cid) := [
  ([N L Q R,N I L Q,P B D G],[a1,a0,b0,a2,a4,a3,a5,c5,c9,e1,w1,q T L,c I A,d F J,d Q R,e E L,e J F,q4,a9,c2,b2,a6,m1,a G G,w4,e5,i2,i I D,j M S,t4,a R E,h K L,h S M,i K T,o M K,a Q M,h4,j S E,a B B,f D O,j Q J,m Q B,q T O,l8,c A Q,f F T,q7,g D M,e K D,q T M,l M S,l M T,i K M,m O K,d J B,d L S,e J Q,j9,i B B,d4]), ([N I L Q],[a1,a0,a8,b0,a2,a4,a3,a5,c9,e1,w1,q T L,q T K,a9,c2,b2,a6,f8,a F L,q T Q,f9,c R S,i2,n E E,h B I,h F A,m T I,n B D,i L D,c R Q,q B R,q9,c J D,q7,d T S,h D O,c J B,e K D,h3,q T I,f J F,h E G,g D T,e J Q,m O T,g E L,n A F,d4,e O B,g K J,h B B,d D D]),
  ([P M O S,P I K M,N G S T,P F I L,P D E F,P A B D,P B D G],[a1,a0,a2,a4,a3,a5,c9,e1,w1,q T L,q T R,q E D,a B G,a9,d1,b6,b2,q7,a6,m1,f D I,f F T,b3,m2,i2,g A S,h E Q,c L K,d T J,l O Q,l O K,g E T,i Q G,d4,i B K,j9,a G K,h R A,e2,h8,b B O,i8,o1,f1,f G M,g D M,l B D,z6,m Q B,e T M,g L E,g O T,h S K,h S L,l E E,d5,g2,g I D,t7]), ([N K M O,P F I L,P B D G,P A B D,P D E F,N G S T],[a1,a0,a3,a5,e1,w1,q T L,q T R,g6,a6,m1,b Q F,i2,i I D,b Q E,c8,e T I,a R E,q T S,e T K,m S S,m S T,c D G,q T O,c D A,a S S,b A R,z6,q S Q]),
  ([N D F I,N G S T,P B D G,P D E F],[a1,a0,b0,a2,a4,a3,a5,c9,e1,w1,q T L,q T R,g6,b2,a6,m1,a G G,c T D,l9,d I S,f9,i2,i I D,j M S,q T T,b Q E,i L D,f A D,a R E,q7,l M E,l8,c D G,q T O,c D A,c D I,a S S,b A R,j Q J,j Q K,z6,v0,m K E,d T S,d T T,m K D,m K F,q S Q,e Q M]), ([N G S T,P D E F,P B D G],[a1,a0,b0,a2,a4,a3,a5,c9,e1,w1,q T L,w A A,e7,a7,b2,a6,m1,o S J,a R F,i L F,i2,g A O,j9,d5,c8,b L F,d4,q7,g E J,l8,b R D,c D G,m O M,c D I,n3,m J L]),
  ([P D E F,P B D G],[a0,a2,a4,a3,c9,w1,q T L,w A B,a F K,m1,g D T,g A B,i I D,b E A,a R E,d4,f D O,j9,c T E]), ([N I K M,P B D G],[b0,a2,a4,a3,a5,e1,w1,q T L,q T R,w A D,a6,m1,e0,i2,i I D,c8,f A D,a R E,q7,f D O,l8,n B D,c D G,q S I,c D A]),
  ([N M O S,P B D G],[a1,a0,a8,b0,a2,a4,a3,c9,e1,w1,q T L,q T R,w A D,w A E,e7,c2,e R K,l8,q6,a F L,a6,n B D,m1,b K G,e0,d F Q,o M K,n E E,c R S,g A O,i I D,q T O,b Q G,l9,b L F,a R E,a S S,b D M,b A R,b A S,b R F,f D F,f D J,m G G,q S O,l B Q,b R M,h6,m S R,f D R,q S M]), ([P B D G],[a1,a0,a2,a4,a3,a5,c9,e1,w1,q T L,q T R,w A D,w A E,w A F,a9,e7,a7,v9,c2,q6,b2,c I F,a F K,a6,m1,e0,d7,d F Q,q7,q E D,b3,c F B,b S L,g A F,c R S,i2,i I D,b T R,f D I,o M K,b S Q,j S L,u1,c R Q,n B Q,a R E,h F D,l9,h B T,d5,g8,f D O,y2,i Q R,f O E,h E G,h Q T,m O K,e Q B,o3,h3,g I D,i L B,m0,d L F,b I K,q T F,b B K,v1,i T F,a O R,e I Q,a M J,m T R,l D F,e L E]),
  ([P M O S,P E F G,P A B I,P E J O,P F J O,P J M S],[a1,a0,a2,a4,a3,a5,c9,e1,q T L,w A G,c K I,a9,d1,b6,a7,b2,q7,a6,h2,b3,f G F,i2,l3,m9,d5,c8,a B R,g8,g R O,f F E,j6,h0,g F O,i1,u1,t7,d7,f G M]), ([P I K M,N G S T],[a1,a0,a8,b0,a2,a4,a3,a5,c5,c9,e1,w1,q T R,w A G,a9,d1,b6,a7,g6,q6,b2,a6,h2,f8,d K G,d K I,d K K,h T E,b3,h T D,i L M,f9,m2,i2,l3,m9,g J D,c B M,a K I,g2,d J R,a T S,b T S,h E Q,t9,f A D,h8,g8,e O R,u8,h I Q,h B Q,d K F,i8,i L G,c O O,m O O,f1,l9,m7,d R B,l E J,l O K,f M F,o1,w A I,l8,c D G,c D A,c D I,d K O,z6,m J T,m K E,m K F,a E E,l I K,l R G,d Q M,q0,f K Q,j D J,j D R,t7,h I A,f G K,h O O,d7,f L Q,l F J]),
  ([N G S T],[b0,a2,a4,a3,a5,c9,e1,w A G,w A J,a6,d K K,i2,c B M,c8,n3,q7,m J L,l8,c D G,c D I]), ([N I K M,P O S T],[a0,a8,b0,a2,a4,a3,a5,c9,e1,w1,q T L,q T R,w A G,w A K,a6,h2,f8,d K G,i2,a I F,e K M,c8,n B Q,e2,h T A,g R G,n B D,i R E,j6,d Q G,g O B,v0,q S F,e Q M,d F Q,m K F,g D T,g J R,e A B]),
  ([P A B I],[a1,a0,a8,a2,a4,c9,w1,q T L,w A G,w A K,d1,a7,b2,h2,f8,h T B,m9,f J A,a D B,h I A,f F L,j9,a J R,n9]), ([],[a1,a0,b0,a2,a4,a3,a5,c9,e1,w A G,w A M,a9,a6,h2,b3,i2,a I F,g2,e2,h T E,c8,w A L,g O K,l8])
]

private def rupStepsF : StepTree := .node (.node (.node (.node (.node (.leaf rsF0) (.leaf rsF1)) (.node (.leaf rsF2) (.node (.leaf rsF3) (.leaf rsF4)))) (.node (.node (.leaf rsF5) (.node (.leaf rsF6) (.leaf rsF7))) (.node (.leaf rsF8) (.node (.leaf rsF9) (.leaf rsF10))))) (.node (.node (.node (.leaf rsF11) (.node (.leaf rsF12) (.leaf rsF13))) (.node (.leaf rsF14) (.node (.leaf rsF15) (.leaf rsF16)))) (.node (.node (.leaf rsF17) (.node (.leaf rsF18) (.leaf rsF19))) (.node (.leaf rsF20) (.node (.leaf rsF21) (.leaf rsF22)))))) (.node (.node (.node (.node (.leaf rsF23) (.node (.leaf rsF24) (.leaf rsF25))) (.node (.leaf rsF26) (.node (.leaf rsF27) (.leaf rsF28)))) (.node (.node (.leaf rsF29) (.node (.leaf rsF30) (.leaf rsF31))) (.node (.leaf rsF32) (.node (.leaf rsF33) (.leaf rsF34))))) (.node (.node (.node (.leaf rsF35) (.node (.leaf rsF36) (.leaf rsF37))) (.node (.leaf rsF38) (.node (.leaf rsF39) (.leaf rsF40)))) (.node (.node (.leaf rsF41) (.node (.leaf rsF42) (.leaf rsF43))) (.node (.leaf rsF44) (.node (.leaf rsF45) (.leaf rsF46))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok_F : checkProof initClausesF origSpecsF rupStepsF = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  by_contra hnc
  have he0 : EvalCl fn [P I J K] := ⟨P I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [P J K L] := ⟨P J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P A B D,P B D E,P D E F] := by by_contra hne; exact p2 ⟨(by cases hv : fn 0 1 2 <;> first | rfl | exact absurd ⟨P A B D, by simp, hv⟩ hne), (by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨P B D E, by simp, hv⟩ hne), (by cases hv : fn 2 3 4 <;> first | rfl | exact absurd ⟨P D E F, by simp, hv⟩ hne)⟩
  have he3 : EvalCl fn [P O Q R,P Q R S,P R S T] := by by_contra hne; exact p3 ⟨(by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨P O Q R, by simp, hv⟩ hne), (by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨P Q R S, by simp, hv⟩ hne), (by cases hv : fn 13 14 15 <;> first | rfl | exact absurd ⟨P R S T, by simp, hv⟩ hne)⟩
  have he4 : EvalCl fn [P F G I,P L M O] := by by_contra hne; exact p4 ⟨(by cases hv : fn 4 5 6 <;> first | rfl | exact absurd ⟨P F G I, by simp, hv⟩ hne), (by cases hv : fn 9 10 11 <;> first | rfl | exact absurd ⟨P L M O, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [P F G I] := ⟨P F G I, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 4 5 6 <;> first | rfl | exact absurd hv p5⟩
  have he6 : EvalCl fn [P L M O] := ⟨P L M O, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 9 10 11 <;> first | rfl | exact absurd hv p6⟩
  have he7 : EvalCl fn [N G J K] := ⟨N G J K, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 5 7 8 <;> first | rfl | exact absurd hv p7⟩
  have he8 : EvalCl fn [N J K M] := ⟨N J K M, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 7 8 10 <;> first | rfl | exact absurd hv p8⟩
  have he9 : EvalCl fn [N B D E,N O Q R] := by by_contra hne; exact p9 ⟨(by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨N B D E, by simp, hv⟩ hne), (by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨N O Q R, by simp, hv⟩ hne)⟩
  have he10 : EvalCl fn [P B D E] := ⟨P B D E, List.Mem.head _, p10⟩
  cases hsp : fn 5 10 11 with
  | true =>
    have hspE : EvalCl fn [P G M O] := ⟨P G M O, List.Mem.head _, hsp⟩
    have hinitT : ∀ cl ∈ initClausesT, EvalCl fn cl := by
      intro cl hcl; simp only [initClausesT, List.mem_cons, List.not_mem_nil, or_false] at hcl
      rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · exact hspE
    exact checkProof_sound (mono_of_packet hp) hnc hinitT cert_ok_T
  | false =>
    have hspE : EvalCl fn [N G M O] := ⟨N G M O, List.Mem.head _, hsp⟩
    have hinitF : ∀ cl ∈ initClausesF, EvalCl fn cl := by
      intro cl hcl; simp only [initClausesF, List.mem_cons, List.not_mem_nil, or_false] at hcl
      rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · exact hspE
    exact checkProof_sound (mono_of_packet hp) hnc hinitF cert_ok_F

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2.main
