import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H2.R1.H1`

Verified kernel-checked V16 Trie-LRAT refutation (2347 original clauses, 561
learned clauses, 17975 unit-propagation hints, max 81 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `joined 4 4 ∨ joined 5 3`.
Uses pure zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`,
zero `sorry`, standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1_H1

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

private def MonoSet (fn : C) (t : Bool) (n : Nat) : Prop :=
  ∃ S : Finset (Fin 16), S.card = n ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → fn a b c = t

private def ChainSet (fn : C) (S : Finset (Fin 16)) (t : Bool) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
    (∀ x ∈ S, a < x → x < c → x = b) → fn a b c = t

private def JoinedSet (fn : C) (n m : Nat) : Prop :=
  ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
    lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
    (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
    ChainSet fn A false ∧ ChainSet fn B true ∧ A.card = n ∧ B.card = m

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

private lemma mono5_of_chain {fn : C} (hm : Mono fn) {t : Bool} {a b c d e : Fin 16}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (h1 : fn a b c = t) (h2 : fn b c d = t) (h3 : fn c d e = t) : MonoSet fn t 5 := by
  have h_abd : fn a b d = t := by have := (hm a b c d hab hbc hcd).2.2 (h1.trans h2.symm); rw [h1] at this; exact this
  have h_acd : fn a c d = t := by have := (hm a b c d hab hbc hcd).2.1 (h_abd.trans h2.symm); rw [h_abd] at this; exact this
  have h_bce : fn b c e = t := by have := (hm b c d e hbc hcd hde).2.2 (h2.trans h3.symm); rw [h2] at this; exact this
  have h_bde : fn b d e = t := by have := (hm b c d e hbc hcd hde).2.1 (h_bce.trans h3.symm); rw [h_bce] at this; exact this
  have h_abe : fn a b e = t := by have := (hm a b d e hab (lt_trans hbc hcd) hde).2.2 (h_abd.trans h_bde.symm); rw [h_abd] at this; exact this
  have h_ade : fn a d e = t := by have := (hm a b d e hab (lt_trans hbc hcd) hde).2.1 (h_abe.trans h_bde.symm); rw [h_abe] at this; exact this
  have h_ace : fn a c e = t := by have := (hm a c d e (lt_trans hab hbc) hcd hde).2.2 (h_acd.trans h3.symm); rw [h_acd] at this; exact this
  refine ⟨{a, b, c, d, e}, ?_, ?_⟩
  · have hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e :=
      ⟨ne_of_lt hab, ne_of_lt (lt_trans hab hbc), ne_of_lt (lt_trans (lt_trans hab hbc) hcd),
       ne_of_lt (lt_trans (lt_trans (lt_trans hab hbc) hcd) hde),
       ne_of_lt hbc, ne_of_lt (lt_trans hbc hcd), ne_of_lt (lt_trans (lt_trans hbc hcd) hde),
       ne_of_lt hcd, ne_of_lt (lt_trans hcd hde), ne_of_lt hde⟩
    simp [Finset.card_insert_of_notMem, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1,
      hne.2.2.2.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.1,
      hne.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2]
  · intro x hx y hy z hz hxy hyz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl | rfl <;>
    first | exact h1 | exact h2 | exact h3 | exact h_abd | exact h_acd | exact h_bce | exact h_bde | exact h_abe | exact h_ade | exact h_ace | omega

private lemma mono6_of_chain {fn : C} (hm : Mono fn) {t : Bool} {a b c d e f : Fin 16}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (hef : e < f)
    (h1 : fn a b c = t) (h2 : fn b c d = t) (h3 : fn c d e = t) (h4 : fn d e f = t) : MonoSet fn t 6 := by
  have h5a := mono5_of_chain hm hab hbc hcd hde h1 h2 h3
  have h5b := mono5_of_chain hm hbc hcd hde hef h2 h3 h4
  have get5a : ∀ x ∈ ({a, b, c, d, e} : Finset (Fin 16)), ∀ y ∈ ({a, b, c, d, e} : Finset (Fin 16)), ∀ z ∈ ({a, b, c, d, e} : Finset (Fin 16)), x < y → y < z → fn x y z = t := by
    have h_abd : fn a b d = t := by have := (hm a b c d hab hbc hcd).2.2 (h1.trans h2.symm); rw [h1] at this; exact this
    have h_acd : fn a c d = t := by have := (hm a b c d hab hbc hcd).2.1 (h_abd.trans h2.symm); rw [h_abd] at this; exact this
    have h_bce : fn b c e = t := by have := (hm b c d e hbc hcd hde).2.2 (h2.trans h3.symm); rw [h2] at this; exact this
    have h_bde : fn b d e = t := by have := (hm b c d e hbc hcd hde).2.1 (h_bce.trans h3.symm); rw [h_bce] at this; exact this
    have h_abe : fn a b e = t := by have := (hm a b d e hab (lt_trans hbc hcd) hde).2.2 (h_abd.trans h_bde.symm); rw [h_abd] at this; exact this
    have h_ade : fn a d e = t := by have := (hm a b d e hab (lt_trans hbc hcd) hde).2.1 (h_abe.trans h_bde.symm); rw [h_abe] at this; exact this
    have h_ace : fn a c e = t := by have := (hm a c d e (lt_trans hab hbc) hcd hde).2.2 (h_acd.trans h3.symm); rw [h_acd] at this; exact this
    intro x hx y hy z hz hxy hyz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl | rfl <;>
    first | exact h1 | exact h2 | exact h3 | exact h_abd | exact h_acd | exact h_bce | exact h_bde | exact h_abe | exact h_ade | exact h_ace | omega
  have get5b : ∀ x ∈ ({b, c, d, e, f} : Finset (Fin 16)), ∀ y ∈ ({b, c, d, e, f} : Finset (Fin 16)), ∀ z ∈ ({b, c, d, e, f} : Finset (Fin 16)), x < y → y < z → fn x y z = t := by
    have h_bce : fn b c e = t := by have := (hm b c d e hbc hcd hde).2.2 (h2.trans h3.symm); rw [h2] at this; exact this
    have h_bde : fn b d e = t := by have := (hm b c d e hbc hcd hde).2.1 (h_bce.trans h3.symm); rw [h_bce] at this; exact this
    have h_cdf : fn c d f = t := by have := (hm c d e f hcd hde hef).2.2 (h3.trans h4.symm); rw [h3] at this; exact this
    have h_cef : fn c e f = t := by have := (hm c d e f hcd hde hef).2.1 (h_cdf.trans h4.symm); rw [h_cdf] at this; exact this
    have h_bcf : fn b c f = t := by have := (hm b c e f hbc (lt_trans hcd hde) hef).2.2 (h_bce.trans h_cef.symm); rw [h_bce] at this; exact this
    have h_bef : fn b e f = t := by have := (hm b c e f hbc (lt_trans hcd hde) hef).2.1 (h_bcf.trans h_cef.symm); rw [h_bcf] at this; exact this
    have h_bdf : fn b d f = t := by have := (hm b d e f (lt_trans hbc hcd) hde hef).2.2 (h_bde.trans h4.symm); rw [h_bde] at this; exact this
    intro x hx y hy z hz hxy hyz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl | rfl <;>
    first | exact h2 | exact h3 | exact h4 | exact h_bce | exact h_bde | exact h_cdf | exact h_cef | exact h_bcf | exact h_bef | exact h_bdf | omega
  have h_bcf : fn b c f = t := get5b b (by simp) c (by simp) f (by simp) hbc (lt_trans (lt_trans hcd hde) hef)
  have h_abf : fn a b f = t := by have := (hm a b c f hab hbc (lt_trans (lt_trans hcd hde) hef)).2.2 (h1.trans h_bcf.symm); rw [h1] at this; exact this
  have h_acf : fn a c f = t := by have := (hm a b c f hab hbc (lt_trans (lt_trans hcd hde) hef)).2.1 (h_abf.trans h_bcf.symm); rw [h_abf] at this; exact this
  have h_cdf : fn c d f = t := get5b c (by simp) d (by simp) f (by simp) hcd (lt_trans hde hef)
  have h_adf : fn a d f = t := by have := (hm a c d f (lt_trans hab hbc) hcd (lt_trans hde hef)).2.1 (h_acf.trans h_cdf.symm); rw [h_acf] at this; exact this
  have h_aef : fn a e f = t := by have := (hm a d e f (lt_trans (lt_trans hab hbc) hcd) hde hef).2.1 (h_adf.trans h4.symm); rw [h_adf] at this; exact this
  refine ⟨{a, b, c, d, e, f}, ?_, ?_⟩
  · have hca : a ∉ ({b, c, d, e, f} : Finset (Fin 16)) := by simp; omega
    have hcb : b ∉ ({c, d, e, f} : Finset (Fin 16)) := by simp; omega
    have hcc : c ∉ ({d, e, f} : Finset (Fin 16)) := by simp; omega
    have hcd' : d ∉ ({e, f} : Finset (Fin 16)) := by simp; omega
    have hce : e ≠ f := ne_of_lt hef
    simp [Finset.card_insert_of_notMem, hca, hcb, hcc, hcd', hce]
  · intro x hx y hy z hz hxy hyz
    have hle_f : ∀ u ∈ ({a, b, c, d, e, f} : Finset (Fin 16)), u ≤ f := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hge_a : ∀ u ∈ ({a, b, c, d, e, f} : Finset (Fin 16)), a ≤ u := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hmem5a : ∀ u ∈ ({a, b, c, d, e, f} : Finset (Fin 16)), u ≠ f → u ∈ ({a, b, c, d, e} : Finset (Fin 16)) := by
      intro u hu huf; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · exact absurd rfl huf
    have hmem5b : ∀ u ∈ ({a, b, c, d, e, f} : Finset (Fin 16)), u ≠ a → u ∈ ({b, c, d, e, f} : Finset (Fin 16)) := by
      intro u hu hua; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with rfl | h
      · exact absurd rfl hua
      · exact h
    by_cases hzf : z = f
    · by_cases hxa : x = a
      · rw [hxa, hzf]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
        · omega
        · exact h_abf
        · exact h_acf
        · exact h_adf
        · exact h_aef
        · omega
      · have hya : y ≠ a := by have := hge_a x hx; omega
        have hza : z ≠ a := by have := hge_a x hx; omega
        exact get5b x (hmem5b x hx hxa) y (hmem5b y hy hya) z (hmem5b z hz hza) hxy hyz
    · have hxf : x ≠ f := by have := hle_f z hz; omega
      have hyf : y ≠ f := by have := hle_f z hz; omega
      exact get5a x (hmem5a x hx hxf) y (hmem5a y hy hyf) z (hmem5a z hz hzf) hxy hyz

private lemma chain4_of_triples {fn : C} {t : Bool} {a u v b : Fin 16}
    (hau : a < u) (huv : u < v) (hvb : v < b)
    (h1 : fn a u v = t) (h2 : fn u v b = t) : ChainSet fn {a, u, v, b} t := by
  intro x hx y hy z hz hxy hyz hcon
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl
  all_goals first
    | exact h1
    | exact h2
    | omega
    | (have := hcon u (by simp) hau (lt_trans huv hvb); omega)
    | (have := hcon v (by simp) (lt_trans hau huv) hvb; omega)

private lemma chain5_of_triples {fn : C} {t : Bool} {a u v w b : Fin 16}
    (hau : a < u) (huv : u < v) (hvw : v < w) (hwb : w < b)
    (h1 : fn a u v = t) (h2 : fn u v w = t) (h3 : fn v w b = t) : ChainSet fn {a, u, v, w, b} t := by
  intro x hx y hy z hz hxy hyz hcon
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact h1
    | exact h2
    | exact h3
    | omega
    | (have := hcon u (by simp) hau (lt_trans huv (lt_trans hvw hwb)); omega)
    | (have := hcon v (by simp) (lt_trans hau huv) (lt_trans hvw hwb); omega)
    | (have := hcon u (by simp) hau (lt_trans huv hvw); omega)
    | (have := hcon v (by simp) (lt_trans hau huv) hvw; omega)
    | (have := hcon v (by simp) huv (lt_trans hvw hwb); omega)
    | (have := hcon w (by simp) (lt_trans huv hvw) hwb; omega)

private lemma chain3_of_triple {fn : C} {t : Bool} {a x b : Fin 16}
    (hax : a < x) (hxb : x < b) (h1 : fn a x b = t) : ChainSet fn {a, x, b} t := by
  intro p hp q hq r hr hpq hqr _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq hr
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl <;>
  first | exact h1 | omega

private lemma not_cupCap6_of_hyps {fn : C} (hm : Mono fn)
    (hm5 : ¬ MonoSet fn true 5) (hm6 : ¬ MonoSet fn false 6)
    (hj : ¬ (JoinedSet fn 4 4 ∨ JoinedSet fn 5 3)) : ¬ CupCap6 fn := by
  intro hc
  rcases hc with ⟨a, b, c, d, e, hab, hbc, hcd, hde, h1, h2, h3⟩
    | ⟨a, b, c, d, e, f, hab, hbc, hcd, hde, hef, h1, h2, h3, h4⟩
    | ⟨a, b, x, y, u, v, hax, hxy, hyb, hau, huv, hvb, h1, h2, h3, h4⟩
    | ⟨a, b, x, u, v, w, hax, hxb, hau, huv, hvw, hwb, h1, h2, h3, h4⟩
  · exact hm5 (mono5_of_chain hm hab hbc hcd hde h1 h2 h3)
  · exact hm6 (mono6_of_chain hm hab hbc hcd hde hef h1 h2 h3 h4)
  · apply hj; left
    refine ⟨a, b, {a, u, v, b}, {a, x, y, b}, lt_trans hax (lt_trans hxy hyb), by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> omega
    · exact chain4_of_triples hau huv hvb h3 h4
    · exact chain4_of_triples hax hxy hyb h1 h2
    · have h1' : a ∉ ({u, v, b} : Finset (Fin 16)) := by simp; omega
      have h2' : u ∉ ({v, b} : Finset (Fin 16)) := by simp; omega
      have h3' : v ≠ b := ne_of_lt hvb
      simp [Finset.card_insert_of_notMem, h1', h2', h3']
    · have h1' : a ∉ ({x, y, b} : Finset (Fin 16)) := by simp; omega
      have h2' : x ∉ ({y, b} : Finset (Fin 16)) := by simp; omega
      have h3' : y ≠ b := ne_of_lt hyb
      simp [Finset.card_insert_of_notMem, h1', h2', h3']
  · apply hj; right
    refine ⟨a, b, {a, u, v, w, b}, {a, x, b}, lt_trans hax hxb, by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> omega
    · exact chain5_of_triples hau huv hvw hwb h2 h3 h4
    · exact chain3_of_triple hax hxb h1
    · have h1' : a ∉ ({u, v, w, b} : Finset (Fin 16)) := by simp; omega
      have h2' : u ∉ ({v, w, b} : Finset (Fin 16)) := by simp; omega
      have h3' : v ∉ ({w, b} : Finset (Fin 16)) := by simp; omega
      have h4' : w ≠ b := ne_of_lt hwb
      simp [Finset.card_insert_of_notMem, h1', h2', h3', h4']
    · have h1' : a ∉ ({x, b} : Finset (Fin 16)) := by simp; omega
      have h2' : x ≠ b := ne_of_lt hxb
      simp [Finset.card_insert_of_notMem, h1', h2']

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

private def initClauses : List (List Lit) := [[P I J K], [P I J L], [N I K L], [N J K L], [N F G I], [P L M O], [N G I K]]

private def sp0 : List (OrigSpec) := [
  .m3F A B D E, .m3T A B D E, .m1F A B D F, .m3F A B D F, .m1F A B D G, .m3F A B D G, .m1F A B D I, .m1T A B D I,
  .m3F A B D J, .m3T A B D M, .m1F A B E F, .m2F A B E F, .m3F A B E F, .m1F A B E G, .m2F A B E G, .m3F A B E G,
  .m3T A B E I, .m3F A B E L, .m3F A B E M, .m1T A B F G, .m2F A B F J, .m2F A B F L, .m1F A B F M, .m2F A B F M,
  .m2T A B F M, .m3F A B F M, .m3T A B F M, .m1F A B L M, .m3F A B L M, .m2F A D E F, .m3F A D E F, .m2F A D E G
]
private def sp1 : List (OrigSpec) := [
  .m2T A D E G, .m3T A D E G, .m3F A D E M, .m1T A D F G, .m2F A D F M, .m3F A D F M, .m1T A D G I, .m3T A D G I,
  .m3F A D I J, .m3F A D L M, .m1T A E F G, .m2F A E F M, .m3F A E F M, .m3T A E G I, .m3F A E G J, .m3F A E L M,
  .m2F A F J M, .m3F A F J M, .m2F A F L M, .m3F A F L M, .m3T A F M Q, .m1T A G J K, .m3T A G J K, .m1F B D E F,
  .m1T B D E F, .m2F B D E F, .m3F B D E F, .m1F B D E G, .m1T B D E G, .m2F B D E G, .m2T B D E G, .m3F B D E G
]
private def sp2 : List (OrigSpec) := [
  .m3T B D E G, .m1F B D E I, .m2T B D E I, .m3T B D E I, .m1F B D E J, .m1T B D E J, .m2F B D E J, .m3F B D E J,
  .m1T B D F G, .m1T B D F I, .m1T B D F J, .m3F B D F J, .m3T B D F J, .m1F B D F M, .m2F B D F M, .m3T B D G I,
  .m1F B D G J, .m2T B D G J, .m3F B D G J, .m3T B D G J, .m2F B D G K, .m3F B D G K, .m3T B D G K, .m3T B D G L,
  .m3F B D I J, .m3T B D J K, .m3F B D K L, .m3F B D K M, .m3F B D L M, .m1T B E F G, .m1T B E F J, .m2T B E F J
]
private def sp3 : List (OrigSpec) := [
  .m3T B E F J, .m2F B E F M, .m3F B E F M, .m3T B E G I, .m1F B E G J, .m3F B E G J, .m1F B E G K, .m3T B E G K,
  .m3T B E G L, .m1F B E I L, .m2T B E J L, .m3T B E J L, .m1F B E L M, .m3F B E L M, .m3F B F I J, .m1T B F J L,
  .m3T B F J L, .m1T B F J M, .m2F B F J M, .m3F B F J M, .m3T B F J M, .m1F B F L M, .m2F B F L M, .m3F B F L M,
  .m1F B F L O, .m3F B F L Q, .m3T B F M O, .m1F B F M Q, .m3F B F M Q, .m3F B F M R, .m1T B I J L, .m3T B I J L
]
private def sp4 : List (OrigSpec) := [
  .m3T B I K O, .m2F B J L M, .m2F B J L O, .m3F B J L O, .m1T D E F G, .m3T D E F J, .m1F D E F K, .m2F D E F L,
  .m3F D E F L, .m3T D E F L, .m1F D E G I, .m1T D E G I, .m2F D E G I, .m2T D E G I, .m3T D E G I, .m1F D E G J,
  .m1T D E G J, .m3F D E G J, .m3T D E G J, .m1F D E G K, .m1T D E G K, .m1F D E G L, .m1T D E G L, .m2F D E G L,
  .m3F D E G L, .m3T D E G L, .m1F D E G M, .m2F D E G M, .m1F D E I J, .m1F D E I K, .m2T D E I K, .m1F D E I L
]
private def sp5 : List (OrigSpec) := [
  .m1T D E I O, .m2T D E I O, .m3T D E I O, .m2T D E I Q, .m3T D E I Q, .m1T D E J K, .m2T D E J K, .m1T D E J L,
  .m2T D E J L, .m3T D E J L, .m1F D E L M, .m3F D E L M, .m1T D F G J, .m1T D F G L, .m2T D F J K, .m3T D F J K,
  .m2F D F J L, .m3F D F J L, .m3F D F J M, .m1F D F J Q, .m3F D F J Q, .m1F D F K L, .m1F D F L M, .m2F D F L M,
  .m3F D F L M, .m3F D F L Q, .m2F D F L R, .m3F D F L R, .m3F D F M Q, .m3F D F M R, .m1T D G I J, .m2F D G I J
]
private def sp6 : List (OrigSpec) := [
  .m1F D G I K, .m2F D G I K, .m3F D G I K, .m1T D G I O, .m2T D G I O, .m3T D G I O, .m2T D G I Q, .m3T D G I Q,
  .m1F D G J K, .m1T D G J K, .m2T D G J K, .m3T D G J K, .m1T D G J L, .m2F D G J L, .m2T D G J L, .m3F D G J L,
  .m3T D G J L, .m2F D G J M, .m3F D G J M, .m3T D G J O, .m2F D G J Q, .m3F D G K L, .m3T D G K L, .m1T D G K O,
  .m2T D G K O, .m3T D G K O, .m2F D G L M, .m3F D G L M, .m2T D G L O, .m3F D G L O, .m2F D G L Q, .m2T D I J K
]
private def sp7 : List (OrigSpec) := [
  .m3T D I J K, .m1T D I J L, .m2T D I J L, .m3T D I J L, .m1F D I J O, .m2F D I K L, .m3F D I K L, .m1T D I K O,
  .m2T D I K O, .m3T D I K O, .m2T D I K Q, .m3T D I K Q, .m2F D I L M, .m2T D I L O, .m1F D J K L, .m3F D J K L,
  .m2F D J K O, .m2T D J K O, .m3F D J K O, .m3F D J K Q, .m2F D J L M, .m3F D J L M, .m3F D J L O, .m3T D J L O,
  .m3F D J O Q, .m3F D M Q R, .m2F E F G I, .m1T E F G L, .m1T E F G M, .m3F E F I J, .m1T E F J K, .m1T E F J L
]
private def sp8 : List (OrigSpec) := [
  .m2F E F J L, .m2T E F J L, .m3F E F J L, .m3T E F J L, .m2F E F J M, .m3F E F J R, .m1F E F K L, .m3F E F K L,
  .m1F E F L M, .m2F E F L M, .m2T E F L M, .m3F E F L M, .m2F E F M Q, .m3F E F M Q, .m2F E F M R, .m3F E F M R,
  .m3F E F M S, .m3F E F Q R, .m2F E F Q S, .m2F E G I J, .m3F E G I J, .m2F E G I K, .m3F E G I K, .m3T E G I L,
  .m2T E G I O, .m3T E G I O, .m2T E G I Q, .m3T E G I Q, .m1T E G J K, .m2T E G J K, .m3T E G J K, .m1T E G J L
]
private def sp9 : List (OrigSpec) := [
  .m2F E G J L, .m2T E G J L, .m3F E G J L, .m3T E G J L, .m2F E G J M, .m3F E G J M, .m3T E G J O, .m3F E G K L,
  .m2T E G K O, .m3T E G K O, .m2T E G K Q, .m2F E G L M, .m3F E G L M, .m2T E G M O, .m1T E I J K, .m3T E I J K,
  .m1T E I J L, .m3T E I J L, .m3T E I J O, .m1T E I K O, .m2T E I K O, .m3T E I K O, .m2T E I K Q, .m3T E I K Q,
  .m1F E J K L, .m2F E J K L, .m3F E J K L, .m2F E J L M, .m3F E J L M, .m2F E J M Q, .m2T E K L M, .m2T E L M O
]
private def sp10 : List (OrigSpec) := [
  .m2F E L M R, .m2T E L M R, .m3F E L M R, .m3F E M O Q, .m3F E M O R, .m3F E M Q R, .m1F F G I J, .m3F F G I J,
  .m3F F G I K, .m1T F G J K, .m1F F G J M, .m3F F G J M, .m1F F G K O, .m1F F G L M, .m2F F G L M, .m3F F G L M,
  .m2F F G L O, .m3F F G L O, .m1F F G M Q, .m2T F I J K, .m3F F J K L, .m1F F J L M, .m2F F J L M, .m3F F J L M,
  .m1F F J L O, .m2F F J L O, .m3F F J L O, .m2F F J L Q, .m3F F J L Q, .m2F F J L R, .m3F F J L R, .m1F F J M Q
]
private def sp11 : List (OrigSpec) := [
  .m2F F J Q R, .m3F F J Q R, .m2F F J R S, .m3F F J R S, .m2T F L M O, .m2T F L M Q, .m3F F L M Q, .m3T F L M Q,
  .m2T F L M R, .m3T F L M R, .m1F F L Q R, .m3F F L Q R, .m3F F M O Q, .m3F F M O R, .m3F F M O T, .m1F F M Q R,
  .m2F F M Q R, .m3F F M Q R, .m3F F M Q S, .m3F F M Q T, .m2F F M R S, .m3F F M R S, .m3F F M R T, .m2F F M S T,
  .m1F F Q R S, .m3F F R S T, .m1T G I J K, .m3T G I J K, .m2T G I J L, .m1F G I J O, .m1F G I J Q, .m2F G I K L
]
private def sp12 : List (OrigSpec) := [
  .m3F G I K L, .m1F G I K O, .m2T G I K O, .m3F G I K O, .m1F G I K Q, .m1F G I K R, .m1T G I L O, .m3T G I M O,
  .m1F G J K L, .m2F G J K L, .m3F G J K L, .m1T G J K M, .m2F G J K M, .m2F G J K O, .m2T G J K O, .m3F G J K Q,
  .m3T G J K Q, .m1F G J L M, .m1T G J L M, .m2F G J L M, .m3F G J L M, .m3T G J L M, .m2T G J L Q, .m2T G J L R,
  .m3T G J L R, .m2T G J M R, .m2T G K L M, .m2T G K L O, .m1F G K L R, .m2T G K M O, .m3F G K M O, .m2F G K O Q
]
private def sp13 : List (OrigSpec) := [
  .m3T G K O Q, .m3F G K O R, .m1F G L M O, .m2T G L M O, .m3T G L M O, .m2T G L O Q, .m3F G L O Q, .m3F G L Q R,
  .m3F G M O Q, .m3F G M Q R, .m1T I J K O, .m2T I J K O, .m3T I J K O, .m1T I J L M, .m1T I J L O, .m1T I J L Q,
  .m1T I J L R, .m3T I J L R, .m1F I K L O, .m3F I K L O, .m3F I K L Q, .m2T I K M O, .m3T I K M O, .m1T I K O Q,
  .m2T I K O Q, .m3T I K O Q, .m1T I K O R, .m2T I K O R, .m3T I K O R, .m2T I K Q R, .m3T I K Q R, .m2T I L M O
]
private def sp14 : List (OrigSpec) := [
  .m1T I O Q R, .m2F I O Q R, .m3T I O Q R, .m1F J K L M, .m1F J K L O, .m1F J K L Q, .m1F J K M Q, .m3F J K O Q,
  .m1F J K O R, .m1F J K Q R, .m2T J L M O, .m3T J L M O, .m2F J L M Q, .m3F J L M Q, .m2F J L M R, .m2T J L M R,
  .m3F J L M R, .m2F J L M S, .m3F J L M S, .m2F J L M T, .m3F J L M T, .m2F J L O Q, .m3F J L O R, .m3F J L Q R,
  .m1F J M Q R, .m3F J M Q R, .m3T J O Q R, .m2T K L M O, .m2T K L M Q, .m2T K L O Q, .m2T K L O R, .m2T K L O S
]
private def sp15 : List (OrigSpec) := [
  .m2T K L O T, .m2T K L Q R, .m2T K L R S, .m2T K L R T, .m1F K O Q R, .m1T K O Q R, .m2F K O Q R, .m3F K O Q R,
  .m3T K O Q R, .m3F K O Q S, .m2T K O R S, .m3T K O R S, .m2F K Q R S, .m3F K Q R S, .m2F K Q R T, .m1T L M O Q,
  .m2T L M O Q, .m1T L M O R, .m2T L M O R, .m1T L M O S, .m1F L M Q R, .m2T L M Q R, .m1F L M Q S, .m3T L M Q T,
  .m1F L M R S, .m3F L M R S, .m3T L M R S, .m3F L M R T, .m1F L O Q R, .m2F L O Q R, .m3F L O Q R, .m3T L O Q R
]
private def sp16 : List (OrigSpec) := [
  .m2F L O R S, .m2F L O R T, .m2F M O Q R, .m2T M O Q R, .m2F M O R S, .m2F M O S T, .m2T M Q R S, .m2F M Q S T,
  .m2T M R S T, .m2F O Q R S, .m2T O Q R S, .m3F O Q R S, .m3T O Q R S, .m2T O Q S T, .m2F O R S T, .m3F O R S T,
  .m2T Q R S T, .m3F Q R S T, .m3T Q R S T, .k5 A B D E F, .k5 A B D E G, .k5 A B D E I, .k5 A B D E J, .k5 A B D E K,
  .k5 A B D E O, .k5 A B D E Q, .k5 A B D F G, .k5 A B D F L, .k5 A B D F M, .k5 A B D F Q, .k5 A B D G I, .k5 A B D G J
]
private def sp17 : List (OrigSpec) := [
  .k5 A B D G K, .k5 A B D G L, .k5 A B D G O, .k5 A B D I K, .k5 A B D I O, .k5 A B D I Q, .k5 A B D J K, .k5 A B D J O,
  .k5 A B D K O, .k5 A B D K Q, .k5 A B D L O, .k5 A B E F G, .k5 A B E F I, .k5 A B E F J, .k5 A B E G I, .k5 A B E G K,
  .k5 A B E I K, .k5 A B E I O, .k5 A B E I Q, .k5 A B E J K, .k5 A B E J O, .k5 A B E K O, .k5 A B E K Q, .k5 A B F J K,
  .k5 A B F M O, .k5 A B G I O, .k5 A B G I Q, .k5 A B G J K, .k5 A B G J O, .k5 A B G K Q, .k5 A B I K O, .k5 A B I K Q
]
private def sp18 : List (OrigSpec) := [
  .k5 A D E F G, .k5 A D E G I, .k5 A D E I K, .k5 A D E I O, .k5 A D E I Q, .k5 A D E J K, .k5 A D E K O, .k5 A D E K Q,
  .k5 A D F J K, .k5 A D G I O, .k5 A D G I Q, .k5 A D G J K, .k5 A D G K O, .k5 A D G K Q, .k5 A D G L O, .k5 A D I K O,
  .k5 A D I K Q, .k5 A D I K R, .k5 A D J K O, .k5 A D J K Q, .k5 A D J K R, .k5 A D J O Q, .k5 A E F J K, .k5 A E F M O,
  .k5 A E G I O, .k5 A E G I Q, .k5 A E G J K, .k5 A E G J L, .k5 A E G K O, .k5 A E G K Q, .k5 A E I K O, .k5 A E I K Q
]
private def sp19 : List (OrigSpec) := [
  .k5 A E I O Q, .k5 A E J K Q, .k5 A F J L O, .k5 A F L M R, .k5 A F Q R S, .k5 A G J K O, .k5 A G J K Q, .k5 A G J K R,
  .k5 A G K O Q, .k5 A G K O R, .k5 A I K O Q, .k5 A I K O R, .k5 A I K Q R, .k5 A I K R S, .k5 B D E F G, .k5 B D E F J,
  .k5 B D E F K, .k5 B D E G I, .k5 B D E G J, .k5 B D E G K, .k5 B D E G O, .k5 B D E G Q, .k5 B D E I K, .k5 B D E I O,
  .k5 B D E I Q, .k5 B D E J K, .k5 B D E K O, .k5 B D E K Q, .k5 B D E M O, .k5 B D F G M, .k5 B D F J K, .k5 B D F J L
]
private def sp20 : List (OrigSpec) := [
  .k5 B D F J M, .k5 B D F J Q, .k5 B D F M O, .k5 B D F M Q, .k5 B D G I L, .k5 B D G I O, .k5 B D G I Q, .k5 B D G I R,
  .k5 B D G I S, .k5 B D G J K, .k5 B D G J L, .k5 B D G J Q, .k5 B D G K O, .k5 B D G K Q, .k5 B D G K R, .k5 B D G L O,
  .k5 B D G L R, .k5 B D G M O, .k5 B D G M Q, .k5 B D G Q R, .k5 B D I J K, .k5 B D I K M, .k5 B D I K O, .k5 B D I K Q,
  .k5 B D I K R, .k5 B D I L R, .k5 B D I M O, .k5 B D I O Q, .k5 B D I O R, .k5 B D J K O, .k5 B D J K Q, .k5 B D J K R
]
private def sp21 : List (OrigSpec) := [
  .k5 B D J L O, .k5 B D J L R, .k5 B D J M Q, .k5 B D J O R, .k5 B D K O Q, .k5 B D K O R, .k5 B D L M O, .k5 B D L O Q,
  .k5 B D L O R, .k5 B E F J K, .k5 B E F J L, .k5 B E F J Q, .k5 B E G I O, .k5 B E G I Q, .k5 B E G I R, .k5 B E G J K,
  .k5 B E G J L, .k5 B E G J M, .k5 B E G J O, .k5 B E G J R, .k5 B E G K O, .k5 B E G K Q, .k5 B E G K R, .k5 B E G L O,
  .k5 B E G L Q, .k5 B E G L R, .k5 B E G M O, .k5 B E G M R, .k5 B E G O Q, .k5 B E I J K, .k5 B E I K O, .k5 B E I K Q
]
private def sp22 : List (OrigSpec) := [
  .k5 B E J K O, .k5 B E J K Q, .k5 B E J L O, .k5 B E J L Q, .k5 B E J L R, .k5 B E K O Q, .k5 B E K O R, .k5 B E L M O,
  .k5 B E L O Q, .k5 B E L O R, .k5 B F J K O, .k5 B F M O R, .k5 B F M R S, .k5 B G I O R, .k5 B G J K O, .k5 B G J K Q,
  .k5 B G J K R, .k5 B G J L O, .k5 B G J L Q, .k5 B G J L R, .k5 B G J M O, .k5 B G J M R, .k5 B G K M O, .k5 B G K Q R,
  .k5 B G L O R, .k5 B I J L Q, .k5 B I J L R, .k5 B I K M O, .k5 B I K O Q, .k5 B I K O R, .k5 B I K Q R, .k5 B I K R S
]
private def sp23 : List (OrigSpec) := [
  .k5 B I L M O, .k5 B I L O Q, .k5 B I L O R, .k5 B I O R S, .k5 D E F G M, .k5 D E F J K, .k5 D E F J M, .k5 D E F M O,
  .k5 D E G I J, .k5 D E G I L, .k5 D E G I O, .k5 D E G I Q, .k5 D E G I T, .k5 D E G J K, .k5 D E G J L, .k5 D E G J O,
  .k5 D E G J R, .k5 D E G K O, .k5 D E G K Q, .k5 D E G K R, .k5 D E G L O, .k5 D E G M O, .k5 D E G M Q, .k5 D E G M R,
  .k5 D E G O Q, .k5 D E I J K, .k5 D E I K O, .k5 D E I K Q, .k5 D E I K R, .k5 D E I O Q, .k5 D E I O R, .k5 D E J K O
]
private def sp24 : List (OrigSpec) := [
  .k5 D E J K Q, .k5 D E J K R, .k5 D E J L O, .k5 D E J L Q, .k5 D E J L R, .k5 D E J M O, .k5 D E J M R, .k5 D E J Q R,
  .k5 D E K L M, .k5 D E K O Q, .k5 D E K O R, .k5 D E L M O, .k5 D E L O Q, .k5 D E L O R, .k5 D E M R T, .k5 D E O Q S,
  .k5 D F J K O, .k5 D F J K Q, .k5 D F K O Q, .k5 D F K O R, .k5 D F L M O, .k5 D F L O Q, .k5 D F M Q R, .k5 D F Q R S,
  .k5 D G I J K, .k5 D G I M O, .k5 D G I O Q, .k5 D G I O R, .k5 D G I Q R, .k5 D G J K O, .k5 D G J K Q, .k5 D G J L M
]
private def sp25 : List (OrigSpec) := [
  .k5 D G J L O, .k5 D G J L Q, .k5 D G J L R, .k5 D G J M Q, .k5 D G J M R, .k5 D G J Q R, .k5 D G K M O, .k5 D G K O Q,
  .k5 D G K O R, .k5 D G K Q R, .k5 D G K Q S, .k5 D G K R S, .k5 D G L M O, .k5 D G L O Q, .k5 D G L O R, .k5 D G L O T,
  .k5 D I J K O, .k5 D I J K Q, .k5 D I J L O, .k5 D I J L Q, .k5 D I J L R, .k5 D I K M O, .k5 D I K M R, .k5 D I K O Q,
  .k5 D I K O R, .k5 D I K O S, .k5 D I K Q R, .k5 D I K Q S, .k5 D I K R S, .k5 D I L M O, .k5 D I L O Q, .k5 D I L O R
]
private def sp26 : List (OrigSpec) := [
  .k5 D I O Q R, .k5 D I O Q S, .k5 D I O R S, .k5 D I O R T, .k5 D I O S T, .k5 D I Q R S, .k5 D I Q R T, .k5 D J K O Q,
  .k5 D J K O R, .k5 D J K R S, .k5 D J L M O, .k5 D J L M Q, .k5 D J L M S, .k5 D J L O Q, .k5 D J L O R, .k5 D J O Q S,
  .k5 D K L M O, .k5 D K O Q S, .k5 D K O R S, .k5 D L O R S, .k5 E F J K O, .k5 E F J K Q, .k5 E F K O Q, .k5 E F K O R,
  .k5 E F K Q R, .k5 E F L M O, .k5 E F L M S, .k5 E F L O Q, .k5 E F L O R, .k5 E F M O Q, .k5 E G I J K, .k5 E G I O Q
]
private def sp27 : List (OrigSpec) := [
  .k5 E G I O R, .k5 E G J K O, .k5 E G J K Q, .k5 E G J L M, .k5 E G J L O, .k5 E G J L Q, .k5 E G J L R, .k5 E G J M O,
  .k5 E G J M Q, .k5 E G J M R, .k5 E G J Q R, .k5 E G K M O, .k5 E G K O Q, .k5 E G K O R, .k5 E G K O T, .k5 E G K Q R,
  .k5 E G K Q S, .k5 E G K Q T, .k5 E G K R S, .k5 E G L M O, .k5 E G L O Q, .k5 E G L O R, .k5 E G O Q S, .k5 E I J K O,
  .k5 E I J L O, .k5 E I J L Q, .k5 E I J L R, .k5 E I J M O, .k5 E I K M O, .k5 E I K O Q, .k5 E I K O R, .k5 E I K O S
]
private def sp28 : List (OrigSpec) := [
  .k5 E I K O T, .k5 E I K Q R, .k5 E I K Q S, .k5 E I K R S, .k5 E I L M O, .k5 E I L O Q, .k5 E I L O R, .k5 E I O Q R,
  .k5 E I O Q S, .k5 E I O R S, .k5 E I O S T, .k5 E J K O R, .k5 E J L M O, .k5 E J L M S, .k5 E J L O Q, .k5 E J L O R,
  .k5 E K L M O, .k5 E K O Q R, .k5 E K O R S, .k5 E O Q R S, .k5 E O Q R T, .k5 E O Q S T, .k5 E O R S T, .k5 E Q R S T,
  .k5 F I J K Q, .k5 F I J L O, .k5 F I J L R, .k5 G I J K R, .k5 G I J L R, .k5 G J K O Q, .k5 G J K O R, .k5 G J K Q R
]
private def sp29 : List (OrigSpec) := [
  .k5 G J K Q S, .k5 G J K R S, .k5 G J L M O, .k5 G J L M Q, .k5 G J L M R, .k5 G J L M S, .k5 G J L O Q, .k5 G J L O R,
  .k5 G J L O S, .k5 G K L M O, .k5 G K O Q R, .k5 G K O Q S, .k5 G K O R S, .k5 G K Q R S, .k5 G L M O Q, .k5 G L M O R,
  .k5 G L M Q R, .k5 G L M R S, .k5 G L O Q S, .k5 G M Q R S, .k5 G O Q R S, .k5 G O R S T, .k5 G Q R S T, .k5 I J K O Q,
  .k5 I J K O R, .k5 I J K Q R, .k5 I J K R S, .k5 I J L M O, .k5 I J L M Q, .k5 I J L M R, .k5 I J L M S, .k5 I J L M T
]
private def sp30 : List (OrigSpec) := [
  .k5 I J L O Q, .k5 I J L O R, .k5 I J L O S, .k5 I J L Q R, .k5 I J L R S, .k5 I J L S T, .k5 I J M Q T, .k5 I J O Q R,
  .k5 I J O Q S, .k5 I J O R S, .k5 I J Q R S, .k5 I J R S T, .k5 I K O Q R, .k5 I K O Q S, .k5 I K O Q T, .k5 I K O R S,
  .k5 I K O R T, .k5 I K O S T, .k5 I K Q R S, .k5 I K Q R T, .k5 I K Q S T, .k5 I K R S T, .k5 I L M Q R, .k5 I L M Q T,
  .k5 I L M R S, .k5 I L M S T, .k5 I L O Q R, .k5 I L O Q S, .k5 I L O Q T, .k5 I L O R S, .k5 I L Q S T, .k5 I M R S T
]
private def sp31 : List (OrigSpec) := [
  .k5 I O Q R S, .k5 I O Q R T, .k5 I O Q S T, .k5 I O R S T, .k5 I Q R S T, .k5 J K O Q R, .k5 J O Q R S, .k5 J Q R S T,
  .k5 K L M O Q, .k5 K L M O R, .k5 K L M O S, .k5 K L M O T, .k5 K L M Q R, .k5 K L M Q S, .k5 K L M Q T, .k5 K L M R S,
  .k5 K L M R T, .k5 K L M S T, .k5 K L O Q R, .k5 K L O Q S, .k5 K L O R S, .k5 K L Q R S, .k5 K L Q R T, .k5 K L Q S T,
  .k5 K L R S T, .k5 K M Q R S, .k5 K M Q S T, .k5 K M R S T, .k5 K O Q R S, .k5 K O Q S T, .k5 K O R S T, .k5 K Q R S T
]
private def sp32 : List (OrigSpec) := [
  .k5 L M O Q R, .k5 L M Q R S, .k5 L M R S T, .k5 L O Q R S, .k5 L Q R S T, .k5 M Q R S T, .k5 O Q R S T, .k6 A B D E F L,
  .k6 A B D E F M, .k6 A B D E F Q, .k6 A B D E F R, .k6 A B D E F S, .k6 A B D E F T, .k6 A B D E J M, .k6 A B D E K L, .k6 A B D E L M,
  .k6 A B D E L R, .k6 A B D E M Q, .k6 A B D E M R, .k6 A B D E M S, .k6 A B D E M T, .k6 A B D E Q R, .k6 A B D E Q S, .k6 A B D E Q T,
  .k6 A B D E R S, .k6 A B D E R T, .k6 A B D E S T, .k6 A B D F K L, .k6 A B D F L M, .k6 A B D F L R, .k6 A B D F L T, .k6 A B D F M Q
]
private def sp33 : List (OrigSpec) := [
  .k6 A B D F M R, .k6 A B D F M S, .k6 A B D F M T, .k6 A B D F Q R, .k6 A B D F Q S, .k6 A B D F Q T, .k6 A B D F R S, .k6 A B D F R T,
  .k6 A B D F S T, .k6 A B D G I K, .k6 A B D G J L, .k6 A B D G J M, .k6 A B D G K L, .k6 A B D G L M, .k6 A B D J L M, .k6 A B D L Q R,
  .k6 A B D L R S, .k6 A B D M O Q, .k6 A B D M Q R, .k6 A B D M R S, .k6 A B D M S T, .k6 A B E F J L, .k6 A B E F L M, .k6 A B E F M Q,
  .k6 A B E F M T, .k6 A B E F Q R, .k6 A B E F R S, .k6 A B E F S T, .k6 A B E G J M, .k6 A B E G L M, .k6 A B E J L M, .k6 A B E J M S
]
private def sp34 : List (OrigSpec) := [
  .k6 A B E K O R, .k6 A B E L M S, .k6 A B E L R S, .k6 A B E M O Q, .k6 A B E M Q R, .k6 A B E M R S, .k6 A B E M S T, .k6 A B F J K L,
  .k6 A B F J L M, .k6 A B F L M Q, .k6 A B F L M R, .k6 A B F L M S, .k6 A B F L M T, .k6 A B F L O Q, .k6 A B F L O R, .k6 A B F L R S,
  .k6 A B F M O Q, .k6 A B F M Q R, .k6 A B F M R S, .k6 A B F M R T, .k6 A B F M S T, .k6 A B F Q R S, .k6 A B F Q S T, .k6 A B F R S T,
  .k6 A B G J K L, .k6 A B G J L M, .k6 A B M O Q R, .k6 A B M O R S, .k6 A B M Q R S, .k6 A B M R S T, .k6 A D E F L M, .k6 A D E F M Q
]
private def sp35 : List (OrigSpec) := [
  .k6 A D E F M R, .k6 A D E F M S, .k6 A D E F M T, .k6 A D E F Q R, .k6 A D E F Q S, .k6 A D E F Q T, .k6 A D E F R S, .k6 A D E F R T,
  .k6 A D E F S T, .k6 A D E G L M, .k6 A D E J L M, .k6 A D E J M S, .k6 A D E M O Q, .k6 A D E M Q R, .k6 A D F J L M, .k6 A D F L M Q,
  .k6 A D F L M R, .k6 A D F L M S, .k6 A D F L M T, .k6 A D F L R S, .k6 A D F M R S, .k6 A D F Q R S, .k6 A D F Q S T, .k6 A D F R S T,
  .k6 A D G J K L, .k6 A D G J L M, .k6 A D G J M R, .k6 A D G J M T, .k6 A D G L M Q, .k6 A D G L M S, .k6 A D J L M Q, .k6 A D J L M R
]
private def sp36 : List (OrigSpec) := [
  .k6 A D J L M T, .k6 A D M O Q R, .k6 A D M Q R S, .k6 A D M R S T, .k6 A E F J L M, .k6 A E F L M Q, .k6 A E F L M R, .k6 A E F L M S,
  .k6 A E F L M T, .k6 A E F L R S, .k6 A E F M O Q, .k6 A E F M Q R, .k6 A E F M R S, .k6 A E F Q R S, .k6 A E F Q S T, .k6 A E F R S T,
  .k6 A E G J L M, .k6 A E J L M S, .k6 A E M Q R S, .k6 A E M R S T, .k6 A F G I K L, .k6 A F J L M Q, .k6 A F J L M R, .k6 A F J L M S,
  .k6 A F J L M T, .k6 A F J L O Q, .k6 A F J L O R, .k6 A F J L Q R, .k6 A F J L R S, .k6 A F J M R S, .k6 A F M O Q R, .k6 A F M O R S
]
private def sp37 : List (OrigSpec) := [
  .k6 A F M Q R S, .k6 A F M Q S T, .k6 A F M R S T, .k6 A F Q R S T, .k6 A J M R S T, .k6 A M O Q R S, .k6 A M O R S T, .k6 A M Q R S T,
  .k6 B D E F L M, .k6 B D E F L S, .k6 B D E F M O, .k6 B D E F M Q, .k6 B D E F M R, .k6 B D E F M S, .k6 B D E F M T, .k6 B D E F Q R,
  .k6 B D E F Q S, .k6 B D E F Q T, .k6 B D E F R S, .k6 B D E F S T, .k6 B D E G J M, .k6 B D E G K L, .k6 B D E G L M, .k6 B D E I K L,
  .k6 B D E J K L, .k6 B D E J L M, .k6 B D F J L M, .k6 B D F L M Q, .k6 B D F L M R, .k6 B D F L M S, .k6 B D F L M T, .k6 B D F L O Q
]
private def sp38 : List (OrigSpec) := [
  .k6 B D F L O R, .k6 B D F L Q R, .k6 B D F L R S, .k6 B D F M O Q, .k6 B D F M Q R, .k6 B D F M S T, .k6 B D F Q R S, .k6 B D F R S T,
  .k6 B D G I K L, .k6 B D G J K L, .k6 B D G J L M, .k6 B D G J M R, .k6 B D G J M S, .k6 B D G J O Q, .k6 B D G K O Q, .k6 B D G L M Q,
  .k6 B D G L M R, .k6 B D G L M S, .k6 B D G L M T, .k6 B D G L O R, .k6 B D G L Q R, .k6 B D G O Q R, .k6 B D I K L M, .k6 B D I K L R,
  .k6 B D I L M Q, .k6 B D J K O Q, .k6 B D J L M Q, .k6 B D J L M R, .k6 B D J L M T, .k6 B D J L Q R, .k6 B D J L R S, .k6 B D M Q R S
]
private def sp39 : List (OrigSpec) := [
  .k6 B D M R S T, .k6 B E F J L M, .k6 B E F L M Q, .k6 B E F L M R, .k6 B E F L M S, .k6 B E F L M T, .k6 B E F L O R, .k6 B E F L R S,
  .k6 B E F M R S, .k6 B E F M S T, .k6 B E F Q R S, .k6 B E F Q S T, .k6 B E F R S T, .k6 B E G I K L, .k6 B E G I Q R, .k6 B E G J K L,
  .k6 B E G J L M, .k6 B E G J M R, .k6 B E G J M S, .k6 B E G L M S, .k6 B E G L O Q, .k6 B E J K O Q, .k6 B E J K O R, .k6 B E J L M Q,
  .k6 B E J L M R, .k6 B E J L M S, .k6 B E J L R S, .k6 B E L Q R S, .k6 B E M Q R S, .k6 B E M R S T, .k6 B F G I K L, .k6 B F J K L M
]
private def sp40 : List (OrigSpec) := [
  .k6 B F J K Q R, .k6 B F J L M Q, .k6 B F J L M R, .k6 B F J L M S, .k6 B F J L M T, .k6 B F J L O Q, .k6 B F J L O R, .k6 B F J L Q R,
  .k6 B F J L R S, .k6 B F J M R S, .k6 B F J M S T, .k6 B F L O Q R, .k6 B F L R S T, .k6 B F M O Q R, .k6 B F M O R S, .k6 B F M Q R S,
  .k6 B F M Q S T, .k6 B F M R S T, .k6 B F O R S T, .k6 B F Q R S T, .k6 B G J L M Q, .k6 B J M R S T, .k6 B L M R S T, .k6 B M O Q R S,
  .k6 B M O R S T, .k6 B M Q R S T, .k6 D E F J L M, .k6 D E F L M Q, .k6 D E F L M R, .k6 D E F L M S, .k6 D E F L M T, .k6 D E F L Q R
]
private def sp41 : List (OrigSpec) := [
  .k6 D E F L R S, .k6 D E F L S T, .k6 D E F M O Q, .k6 D E F M Q R, .k6 D E F M R S, .k6 D E F M S T, .k6 D E F Q S T, .k6 D E G I K L,
  .k6 D E G J L M, .k6 D E G J M R, .k6 D E G J M S, .k6 D E G K O Q, .k6 D E G L M R, .k6 D E G L M S, .k6 D E J K L M, .k6 D E J K O Q,
  .k6 D E J L M Q, .k6 D E J L M R, .k6 D E J L M S, .k6 D E J L M T, .k6 D E J L O R, .k6 D E J L R S, .k6 D E L Q R S, .k6 D E M O Q R,
  .k6 D E M R S T, .k6 D F G I K L, .k6 D F J K O Q, .k6 D F J L M Q, .k6 D F J L M R, .k6 D F J L M S, .k6 D F J L M T, .k6 D F J L O Q
]
private def sp42 : List (OrigSpec) := [
  .k6 D F J L R S, .k6 D F L M S T, .k6 D F L O Q R, .k6 D F L Q R S, .k6 D F L R S T, .k6 D F M O Q R, .k6 D F M O R S, .k6 D F M Q R S,
  .k6 D F M R S T, .k6 D F Q R S T, .k6 D G J L M Q, .k6 D G J L M S, .k6 D G J L M T, .k6 D G J M S T, .k6 D G M Q R S, .k6 D I K L M Q,
  .k6 D I K L M R, .k6 D I K L M T, .k6 D M O Q R S, .k6 D M O R S T, .k6 D M Q R S T, .k6 E F G I K L, .k6 E F G I O R, .k6 E F J K O Q,
  .k6 E F J L M Q, .k6 E F J L M R, .k6 E F J L M S, .k6 E F J L M T, .k6 E F J L O R, .k6 E F J L R S, .k6 E F L M Q T, .k6 E F L O Q R
]
private def sp43 : List (OrigSpec) := [
  .k6 E F L Q R S, .k6 E F M O Q R, .k6 E F M O R S, .k6 E F M Q R S, .k6 E F M Q R T, .k6 E F M R S T, .k6 E F Q R S T, .k6 E G I K L M,
  .k6 E G I K L R, .k6 E G I L R S, .k6 E G J L M Q, .k6 E G J L M R, .k6 E G J L M T, .k6 E G J L R S, .k6 E G L M S T, .k6 E G L O Q R,
  .k6 E J M O R S, .k6 E J M Q R S, .k6 E L O Q R S, .k6 E M O Q R S, .k6 E M O R S T, .k6 E M Q R S T, .k6 F G I J O Q, .k6 F G I K L M,
  .k6 F G I K L O, .k6 F G I K L Q, .k6 F G I K L R, .k6 F G I K L S, .k6 F G I K L T, .k6 F G I K M Q, .k6 F G I K M R, .k6 F G I K M S
]
private def sp44 : List (OrigSpec) := [
  .k6 F G I K O Q, .k6 F G I K O R, .k6 F G I K Q R, .k6 F G I L M Q, .k6 F G I L M R, .k6 F G I L M S, .k6 F G I L M T, .k6 F G I L O Q,
  .k6 F G I L O R, .k6 F G I L O S, .k6 F G I L Q R, .k6 F G I L R S, .k6 F G I O Q R, .k6 F G I O Q S, .k6 F G I O Q T, .k6 F G I O R S,
  .k6 F G I Q R S, .k6 F G J K O Q, .k6 F G J K O R, .k6 F G J K Q R, .k6 F G J K R S, .k6 F G J L M Q, .k6 F G J L M R, .k6 F G J L M S,
  .k6 F G J L M T, .k6 F G J L O Q, .k6 F G J L O R, .k6 F G J L Q R, .k6 F G J L R S, .k6 F G J M S T, .k6 F G J O Q R, .k6 F G J O R S
]
private def sp45 : List (OrigSpec) := [
  .k6 F G K O Q R, .k6 F G K O Q S, .k6 F G K O R S, .k6 F G K Q R S, .k6 F G K R S T, .k6 F G L O Q R, .k6 F G L O Q S, .k6 F G L O R S,
  .k6 F G L Q R S, .k6 F G L R S T, .k6 F G M O Q R, .k6 F G M O R S, .k6 F G M Q R S, .k6 F G M R S T, .k6 F G O Q R S, .k6 F G Q R S T,
  .k6 F J K L M Q, .k6 F J K O Q R, .k6 F J K O R S, .k6 F J K Q R S, .k6 F J K R S T, .k6 F J L M Q R, .k6 F J L M Q S, .k6 F J L M Q T,
  .k6 F J L M R S, .k6 F J L M R T, .k6 F J L M S T, .k6 F J L O Q R, .k6 F J L O Q S, .k6 F J L O R S, .k6 F J L Q R S, .k6 F J L Q R T
]
private def sp46 : List (OrigSpec) := [
  .k6 F J L Q S T, .k6 F J L R S T, .k6 F J M O Q R, .k6 F J M O R S, .k6 F J M Q R S, .k6 F J M R S T, .k6 F J O Q R S, .k6 F J O R S T,
  .k6 F J Q R S T, .k6 F L O R S T, .k6 F L Q R S T, .k6 F M O Q R S, .k6 F M O Q S T, .k6 F M O R S T, .k6 F M Q R S T, .k6 G J L O Q S,
  .k6 J L M R S T, .k6 J L O R S T, .k6 J M O Q R S, .k6 K O Q R S T, .k6 M O Q R S T, .j35 A F D B D E, .j44 A G B F D E, .j44 A G D F B E,
  .j44 A G E F B D, .j35 A G F B D E, .j44 A I B G D E, .j44 A I D G B E, .j44 A I E F B D, .j44 A I E G B D, .j44 A J B D E G, .j44 A J B D E I
]
private def sp47 : List (OrigSpec) := [
  .j44 A J B E D G, .j44 A J B E D I, .j44 A J B F D E, .j44 A J B F D G, .j44 A J B F D I, .j44 A J B F E G, .j44 A J B F E I, .j44 A J B G D E,
  .j44 A J D E B G, .j44 A J D E B I, .j44 A J D F B E, .j44 A J D F B I, .j44 A J D F E G, .j44 A J D G B E, .j44 A J D G B I, .j44 A J D G E I,
  .j44 A J E F B D, .j44 A J E F B G, .j44 A J E F B I, .j44 A J E F D G, .j44 A J E F D I, .j44 A J E G B D, .j44 A J E G D I, .j35 A J F B D E,
  .j35 A J F B D G, .j35 A J F B D I, .j35 A J F B E G, .j35 A J F B E I, .j35 A J F D E G, .j44 A K B F D E, .j44 A K D F B E, .j44 A K E F B D
]
private def sp48 : List (OrigSpec) := [
  .j44 A K F J B D, .j44 A K F J B E, .j44 A K F J D E, .j44 A K F J G I, .j44 A K G J B D, .j44 A L B D E I, .j44 A L B D I K, .j44 A L B E D I,
  .j44 A L B F D I, .j44 A L B F E I, .j44 A L B F I K, .j44 A L B G D E, .j44 A L B G D I, .j44 A L D E B I, .j44 A L D E I K, .j44 A L D F B I,
  .j44 A L D F I K, .j44 A L D G B E, .j44 A L D G B I, .j44 A L D G E I, .j44 A L E G B D, .j44 A L E G B I, .j44 A L G J I K, .j35 A L B D E K,
  .j35 A L D B E K, .j35 A L E B D K, .j35 A L F B D K, .j35 A L F B E K, .j35 A L F B I K, .j35 A L F D E K, .j35 A L F D I K, .j35 A L F E G K
]
private def sp49 : List (OrigSpec) := [
  .j35 A L F E I K, .j35 A L J D E K, .j44 A M D F E G, .j35 A M B D E F, .j35 A M B D E K, .j35 A M B D F L, .j35 A M B D G J, .j35 A M B E F L,
  .j35 A M B G J L, .j35 A M D B E F, .j35 A M D E F L, .j35 A M D F J L, .j35 A M D G J L, .j35 A M E B D F, .j35 A M E B E G, .j35 A M E D J L,
  .j35 A M E F J L, .j35 A M F B D E, .j35 A M F B D G, .j35 A M F B D J, .j35 A M F B D L, .j35 A M F B E G, .j35 A M F B E J, .j35 A M F B F L,
  .j35 A M F B G J, .j35 A M F B G L, .j35 A M F D E F, .j35 A M F D E G, .j35 A M F D E J, .j35 A M F D F L, .j35 A M F D G J, .j35 A M F D G K
]
private def sp50 : List (OrigSpec) := [
  .j35 A M F D G L, .j35 A M F D I L, .j35 A M F D J L, .j35 A M F E G J, .j35 A M F E G L, .j35 A M F E J L, .j35 A M F F J L, .j35 A M F G J L,
  .j44 A O F M E G, .j44 A O F M G J, .j44 A O F M J L, .j44 A O G J J K, .j35 A O M B D E, .j35 A O M B D F, .j35 A O M B F L, .j35 A O M D E F,
  .j35 A O M D E J, .j35 A O M D F L, .j35 A O M E F L, .j35 A O M F J L, .j35 A Q F B D E, .j35 A Q F B D G, .j35 A Q F B D J, .j35 A Q F B D L,
  .j35 A Q F B E J, .j35 A Q F B G J, .j35 A Q F D E J, .j35 A Q F D G J, .j35 A Q F E G J, .j35 A Q M B D E, .j35 A Q M B D F, .j35 A Q M B F L
]
private def sp51 : List (OrigSpec) := [
  .j35 A Q M D F L, .j35 A Q M E F L, .j35 A Q M F J K, .j35 A Q M F J L, .j44 B G E F D E, .j44 B J D E G I, .j44 B J D F E G, .j44 B J D F E I,
  .j44 B J D F G I, .j44 B J D G E I, .j44 B J E F D G, .j44 B J E F D I, .j44 B J E F G I, .j44 B J E G D I, .j35 B J F D E G, .j35 B J F D E I,
  .j44 B K D F E G, .j44 B K D J E G, .j44 B K D J E I, .j44 B K E J D G, .j44 B K E J D I, .j44 B K F J D G, .j44 B K F J D I, .j44 B K F J E G,
  .j44 B K G J D I, .j44 B L D E I K, .j44 B L D F E K, .j44 B L D F G K, .j44 B L D F I K, .j44 B L D G E I, .j44 B L D G E K, .j44 B L D G I K
]
private def sp52 : List (OrigSpec) := [
  .j44 B L D J E I, .j44 B L D J E K, .j44 B L D J I K, .j44 B L E F D I, .j44 B L E F D K, .j44 B L E F F J, .j44 B L E F G K, .j44 B L E F I K,
  .j44 B L E G D I, .j44 B L E G D K, .j44 B L E G I K, .j44 B L E J D K, .j44 B L E J E K, .j44 B L E J G K, .j44 B L E J I K, .j44 B L G J D I,
  .j44 B L G J D K, .j44 B L G J E K, .j44 B L G J I K, .j35 B L D E G K, .j35 B L D E I K, .j35 B L D G I K, .j35 B L E D G K, .j35 B L E D I K,
  .j35 B L E G I K, .j35 B L F D E K, .j35 B L F D G K, .j35 B L F D I K, .j35 B L F E G K, .j35 B L J D G K, .j44 B M D F E G, .j44 B M E F D K
]
private def sp53 : List (OrigSpec) := [
  .j35 B M D D F L, .j35 B M D E F L, .j35 B M D E G L, .j35 B M D E J L, .j35 B M D F J L, .j35 B M E D F L, .j35 B M E D J L, .j35 B M E F J L,
  .j35 B M E G J L, .j35 B M F D E F, .j35 B M F D E G, .j35 B M F D E J, .j35 B M F D F L, .j35 B M F D G J, .j35 B M F D G K, .j35 B M F D G L,
  .j35 B M F D I J, .j35 B M F D I L, .j35 B M F D J L, .j35 B M F E F L, .j35 B M F E G J, .j35 B M F E G L, .j35 B M F E J K, .j35 B M F E J L,
  .j35 B M F F J L, .j35 B M F G I K, .j35 B M F G J L, .j44 B O E J D I, .j44 B O F M D L, .j44 B O G L D I, .j44 B O L M J L, .j35 B O F D G K
]
private def sp54 : List (OrigSpec) := [
  .j35 B O M D E F, .j35 B O M D F L, .j35 B O M D G K, .j35 B O M D J K, .j35 B O M E F L, .j35 B O M E G K, .j35 B O M E J K, .j35 B O M E J L,
  .j35 B O M F J K, .j35 B O M F J L, .j44 B Q D F E G, .j35 B Q F D E G, .j35 B Q F D G J, .j35 B Q F D G L, .j35 B Q F D G O, .j35 B Q F D L M,
  .j35 B Q F E G J, .j35 B Q F E G K, .j35 B Q F E L M, .j35 B Q F E L O, .j35 B Q F G J M, .j35 B Q F G L M, .j35 B Q F G L O, .j35 B Q M D E F,
  .j35 B Q M D F L, .j35 B Q M D J K, .j35 B Q M E F L, .j35 B Q M E J K, .j35 B Q M E K O, .j35 B Q M F J K, .j35 B Q M F J L, .j35 B Q M F K O
]
private def sp55 : List (OrigSpec) := [
  .j35 B Q M J L M, .j35 B R F D G L, .j35 B R F D L M, .j35 B R F E G L, .j35 B R F E L M, .j35 B R F E L O, .j35 B R F G L O, .j35 B R M D J K,
  .j35 B R M E J K, .j35 B R M E K O, .j35 B R M F J K, .j35 B R M F K O, .j44 D J E F G I, .j44 D K F J E G, .j44 D K F J E I, .j44 D K F J G I,
  .j44 D K G J E I, .j44 D L E F G J, .j44 D L E F G K, .j44 D L E F I K, .j44 D L E G G J, .j44 D L E G I K, .j44 D L E J G K, .j44 D L E J I K,
  .j44 D L F J I K, .j44 D L G J E I, .j44 D L G J E K, .j44 D L G J G K, .j44 D L G J I K, .j44 D L I J E K, .j35 D L E G I K, .j35 D L F E G K
]
private def sp56 : List (OrigSpec) := [
  .j35 D L F E I K, .j35 D L F G I K, .j35 D L J E G K, .j35 D L J E I K, .j35 D L J G I K, .j44 D M E F G J, .j44 D M E F G L, .j44 D M E F J K,
  .j44 D M E F J L, .j44 D M E G G J, .j44 D M E J J L, .j44 D M G J I L, .j35 D M E E F L, .j35 D M E F J L, .j35 D M E G J L, .j35 D M F E F L,
  .j35 D M F E G J, .j35 D M F E G K, .j35 D M F E G L, .j35 D M F E J L, .j35 D M F G I K, .j35 D M F G J K, .j35 D M F G J L, .j35 D M F I K L,
  .j35 D M G E J L, .j35 D M L E F L, .j35 D M L F J L, .j35 D M L G J L, .j44 D O E M I K, .j44 D O E M J K, .j44 D O E M J L, .j44 D O F M E G
]
private def sp57 : List (OrigSpec) := [
  .j44 D O F M G K, .j44 D O F M G L, .j44 D O G K E G, .j44 D O G K E I, .j44 D O G L E K, .j44 D O G L I K, .j44 D O G L J K, .j44 D O G M E G,
  .j44 D O G M E I, .j44 D O G M I K, .j44 D O I K E I, .j44 D O J L E I, .j44 D O L M G K, .j35 D O M E F L, .j35 D O M E G K, .j35 D O M E J K,
  .j35 D O M E J L, .j35 D O M F J K, .j35 D O M F J L, .j44 D Q E F G J, .j44 D Q E F L O, .j44 D Q E L K O, .j44 D Q E M I K, .j44 D Q E M J K,
  .j44 D Q E M J O, .j44 D Q E M K O, .j44 D Q E M L O, .j44 D Q E O J K, .j44 D Q F J I O, .j44 D Q F M G K, .j44 D Q F M I O, .j44 D Q F M J K
]
private def sp58 : List (OrigSpec) := [
  .j44 D Q F M K O, .j44 D Q F O G K, .j44 D Q G J I O, .j44 D Q G K E O, .j44 D Q G L I O, .j44 D Q G M I K, .j44 D Q G M I O, .j44 D Q G M J K,
  .j44 D Q G M K O, .j44 D Q I K E O, .j44 D Q I L K O, .j44 D Q J K E O, .j44 D Q J L E O, .j44 D Q J L I O, .j44 D Q J M I K, .j44 D Q K M I O,
  .j44 D Q L M E O, .j44 D Q L M G O, .j44 D Q L M I O, .j35 D Q E G L M, .j35 D Q E J L M, .j35 D Q F E G J, .j35 D Q F E G L, .j35 D Q F E G M,
  .j35 D Q F E I O, .j35 D Q F E J L, .j35 D Q F E K O, .j35 D Q F E L M, .j35 D Q F E L O, .j35 D Q F F L O, .j35 D Q F G J M, .j35 D Q F G K M
]
private def sp59 : List (OrigSpec) := [
  .j35 D Q F G K O, .j35 D Q F G L M, .j35 D Q F G L O, .j35 D Q F J L M, .j35 D Q F J L O, .j35 D Q L J K O, .j35 D Q M E F L, .j35 D Q M E G O,
  .j35 D Q M E J K, .j35 D Q M E K O, .j35 D Q M F J K, .j35 D Q M F J L, .j35 D Q M F K O, .j35 D Q M I K L, .j44 D R E F L O, .j44 D R E L J K,
  .j44 D R E L K O, .j44 D R E M J K, .j44 D R E M J O, .j44 D R E M K O, .j44 D R E M L O, .j44 D R E O J K, .j44 D R E Q J K, .j44 D R E Q L M,
  .j44 D R F J E Q, .j44 D R F J I Q, .j44 D R F M G K, .j44 D R F M I O, .j44 D R F M K O, .j44 D R F O G K, .j44 D R F Q G K, .j44 D R G J I Q
]
private def sp60 : List (OrigSpec) := [
  .j44 D R G L I O, .j44 D R G L I Q, .j44 D R G M I K, .j44 D R G M I O, .j44 D R G M J K, .j44 D R G M K O, .j44 D R G Q L M, .j44 D R J K E O,
  .j44 D R J K E Q, .j44 D R J L E O, .j44 D R J L E Q, .j44 D R J L I O, .j44 D R J L I Q, .j44 D R J M I K, .j44 D R J Q G K, .j44 D R L M E O,
  .j44 D R L M E Q, .j35 D R E F L M, .j35 D R E J L M, .j35 D R E J L Q, .j35 D R F E G L, .j35 D R F E G Q, .j35 D R F E L M, .j35 D R F E L O,
  .j35 D R F F M Q, .j35 D R F G K M, .j35 D R F G K O, .j35 D R F G K Q, .j35 D R F G L M, .j35 D R F G L O, .j35 D R F G L Q, .j35 D R F J K O
]
private def sp61 : List (OrigSpec) := [
  .j35 D R F J L M, .j35 D R F J L Q, .j35 D R L J K O, .j35 D R L J K Q, .j35 D R M E G Q, .j35 D R M E J K, .j35 D R M E K O, .j35 D R M F J K,
  .j35 D R M F K O, .j35 D R M G J K, .j35 D R M G L Q, .j35 D R M J K O, .j35 D R M J K Q, .j35 D S E J L M, .j35 D S E J L R, .j35 D S F G K M,
  .j35 D S F G K Q, .j35 D S F G L R, .j35 D S F J L R, .j35 D S M F L R, .j35 D S M J K R, .j44 E K F J G I, .j44 E L G J I K, .j35 E L F G I K,
  .j35 E L F G J K, .j35 E L J G I K, .j44 E M F G J L, .j35 E M F F J L, .j35 E M F G I K, .j35 E M F G J K, .j35 E M F G J L, .j35 E M G I K L
]
private def sp62 : List (OrigSpec) := [
  .j35 E M L F J L, .j35 E M L G J L, .j44 E O F L G K, .j44 E O F L J K, .j44 E O F M G I, .j44 E O F M G K, .j44 E O F M G L, .j44 E O F M J K,
  .j44 E O F M J L, .j44 E O G L I K, .j44 E O G L J K, .j44 E O G M I K, .j44 E O G M J K, .j44 E O G M J L, .j44 E O J M G K, .j44 E O J M G L,
  .j44 E O J M I K, .j35 E O M F J K, .j35 E O M F J L, .j35 E O M G J K, .j44 E Q F L I O, .j44 E Q F M G K, .j44 E Q F M J K, .j44 E Q F M J L,
  .j44 E Q F M J O, .j44 E Q F M K O, .j44 E Q F O G K, .j44 E Q G J I O, .j44 E Q G K I O, .j44 E Q G L I O, .j44 E Q G M I K, .j44 E Q G M I O
]
private def sp63 : List (OrigSpec) := [
  .j44 E Q G M J K, .j44 E Q G M J O, .j44 E Q G M K O, .j44 E Q J K G O, .j44 E Q J L I O, .j44 E Q J M G K, .j44 E Q J M I K, .j44 E Q J M K O,
  .j44 E Q J O G K, .j44 E Q L M I K, .j44 E Q L M I O, .j35 E Q F G J M, .j35 E Q F G K M, .j35 E Q F G K O, .j35 E Q F G L M, .j35 E Q F G L O,
  .j35 E Q F J K M, .j35 E Q F J L M, .j35 E Q F J L O, .j35 E Q F J M O, .j35 E Q L G J K, .j35 E Q L J K O, .j35 E Q M F J K, .j35 E Q M F J L,
  .j35 E Q M F K O, .j35 E Q M G I O, .j35 E Q M G L O, .j35 E Q M J K O, .j44 E R F J I Q, .j44 E R F L I Q, .j44 E R F M G K, .j44 E R F M K O
]
private def sp64 : List (OrigSpec) := [
  .j44 E R F O G K, .j44 E R F O J K, .j44 E R F Q G K, .j44 E R F Q J K, .j44 E R G K I O, .j44 E R G K I Q, .j44 E R G L I O, .j44 E R G L I Q,
  .j44 E R G M I K, .j44 E R G M I O, .j44 E R G M J O, .j44 E R G M K O, .j44 E R G Q L M, .j44 E R I J K O, .j44 E R J K G O, .j44 E R J K G Q,
  .j44 E R J K I O, .j44 E R J L I O, .j44 E R J L I Q, .j44 E R J M I O, .j44 E R J M K O, .j44 E R J Q G K, .j44 E R L M I O, .j44 E R L M K O,
  .j35 E R F G J M, .j35 E R F G K M, .j35 E R F G K O, .j35 E R F G K Q, .j35 E R F G L M, .j35 E R F G L O, .j35 E R F G L Q, .j35 E R F J K M
]
private def sp65 : List (OrigSpec) := [
  .j35 E R F J L M, .j35 E R F J L O, .j35 E R F J L Q, .j35 E R F J M Q, .j35 E R F M O Q, .j35 E R L J K O, .j35 E R L J K Q, .j35 E R L J L M,
  .j35 E R M F J K, .j35 E R M F J L, .j35 E R M F J Q, .j35 E R M F K O, .j35 E R M F L Q, .j35 E R M G K O, .j35 E R M J K Q, .j35 E R M J L Q,
  .j35 E R Q J L M, .j35 E S F G K M, .j35 E S F G L M, .j35 E S F G L R, .j35 E S F J L M, .j35 E S F J L R, .j35 E S F M Q R, .j35 E S M F J R,
  .j35 E S M F L M, .j35 E S M F L R, .j35 E S M L Q R, .j35 E S M O Q R, .j35 E S Q F L R, .j35 E S Q J L M, .j35 E S Q M O R, .j35 E S R F L M
]
private def sp66 : List (OrigSpec) := [
  .j35 E S R F L R, .j35 E S R F M Q, .j35 E S R M O Q, .j35 E T F J L M, .j35 E T F M R S, .j35 E T F Q R S, .j35 E T M F M S, .j35 E T M J L M,
  .j35 E T M L R S, .j35 E T M O R S, .j35 E T M Q R S, .j35 E T Q F L M, .j35 E T Q F M S, .j35 E T Q M R S, .j35 E T R F M S, .j35 E T R J L M,
  .j35 E T R M Q S, .j35 E T S F L M, .j35 E T S F M R, .j35 E T S M Q R, .j44 F K G J G I, .j44 F K I J G I, .j44 F L I J J K, .j35 F L G G I K,
  .j35 F L J G I K, .j35 F L K G I K, .j35 F M G G J L, .j35 F M J G I K, .j35 F M L G I K, .j35 F M L G J L, .j44 F O L M G I, .j44 F O L M G K
]
private def sp67 : List (OrigSpec) := [
  .j44 F O L M I K, .j44 F O L M J L, .j35 F O L G I K, .j35 F O M G I K, .j35 F O M G J K, .j35 F O M G J L, .j44 F Q K O G I, .j44 F Q L O G I,
  .j35 F Q G J L M, .j35 F Q J G I O, .j35 F Q J J L M, .j35 F Q L G I K, .j35 F Q L G I O, .j35 F Q L G J K, .j35 F Q L G J O, .j35 F Q L J K O,
  .j35 F Q L J L M, .j35 F Q L J L O, .j35 F Q M G I J, .j35 F Q M G I K, .j35 F Q M G I O, .j35 F Q M G J K, .j35 F Q M G J L, .j35 F Q M G J O,
  .j35 F Q M G K O, .j35 F Q M G L O, .j35 F Q M J K O, .j35 F Q M J L M, .j35 F Q M J L O, .j44 F R K O G I, .j44 F R L M G I, .j44 F R L M J L
]
private def sp68 : List (OrigSpec) := [
  .j44 F R L O G I, .j44 F R M Q G I, .j44 F R M Q G K, .j44 F R M Q J K, .j35 F R J G K O, .j35 F R L G I J, .j35 F R L G I K, .j35 F R L G I O,
  .j35 F R L G I Q, .j35 F R L G K O, .j35 F R L J K O, .j35 F R L J K Q, .j35 F R L J L M, .j35 F R M G I J, .j35 F R M G I K, .j35 F R M G I O,
  .j35 F R M G I Q, .j35 F R M G J K, .j35 F R M G J L, .j35 F R M G J O, .j35 F R M G J Q, .j35 F R M G K O, .j35 F R M G K Q, .j35 F R M G L O,
  .j35 F R M G L Q, .j35 F R M J K O, .j35 F R M J K Q, .j35 F R M J L M, .j35 F R M J L O, .j35 F R M J L Q, .j35 F R Q G I K, .j35 F R Q G I O
]
private def sp69 : List (OrigSpec) := [
  .j35 F R Q G K O, .j35 F R Q J K O, .j35 F R Q J L M, .j35 F R Q J L O, .j35 F R Q J L Q, .j44 F S Q R G I, .j35 F S L J K R, .j35 F S L J L M,
  .j35 F S M G J L, .j35 F S M G J R, .j35 F S M G K R, .j35 F S M G L M, .j35 F S M G L R, .j35 F S M J K Q, .j35 F S M J K R, .j35 F S M J L M,
  .j35 F S M J L R, .j35 F S M L O Q, .j35 F S M O Q R, .j35 F S Q G K R, .j35 F S Q J L M, .j35 F S Q J L R, .j35 F S Q M O R, .j35 F S R G I O,
  .j35 F S R G K O, .j35 F S R G K Q, .j35 F S R G L O, .j35 F S R J L M, .j35 F S R J L O, .j35 F S R J L Q, .j35 F S R J L R, .j35 F S R J M Q
]
private def sp70 : List (OrigSpec) := [
  .j35 F S R L O Q, .j35 F S R M O Q, .j44 F T R S G I, .j44 F T R S M O, .j35 F T L J L M, .j35 F T M J L M, .j35 F T M O R S, .j35 F T M Q R S,
  .j35 F T Q J L M, .j35 F T Q M R S, .j35 F T R J L M, .j35 F T R J L O, .j35 F T R M O Q, .j35 F T R M Q S, .j35 F T S G L M, .j35 F T S J L M,
  .j35 F T S J L O, .j35 F T S J L R, .j35 F T S J M R, .j35 F T S J M S, .j35 F T S M Q R, .j44 G L I J J K, .j44 G O J L I K, .j44 G O J M I K,
  .j44 G O L M I K, .j44 G Q J K I O, .j44 G Q J K K O, .j44 G Q J K M O, .j44 G Q J L I K, .j44 G Q J L I O, .j44 G Q J L K O, .j44 G Q J M I K
]
private def sp71 : List (OrigSpec) := [
  .j44 G Q J M I O, .j44 G Q J M K O, .j44 G Q L M I K, .j44 G Q L M I O, .j44 G Q L M K O, .j44 G Q L O I K, .j44 G R J L I K, .j44 G R J L I O,
  .j44 G R J L I Q, .j44 G R J L K O, .j44 G R J L K Q, .j44 G R J M I K, .j44 G R J M I O, .j44 G R J M I Q, .j44 G R J M K O, .j44 G R J M K Q,
  .j44 G R J M L Q, .j44 G R J O K Q, .j44 G R J Q I K, .j44 G R J Q I O, .j44 G R J Q K O, .j44 G R J Q L O, .j44 G R L M I K, .j44 G R L M I O,
  .j44 G R L M I Q, .j44 G R L M K O, .j44 G R L M K Q, .j44 G R L O I K, .j44 G R L Q I K, .j44 G R L Q I M, .j44 G S J M K R, .j44 G S L M K R
]
private def sp72 : List (OrigSpec) := [
  .j44 G S L Q K O, .j44 G S L Q K R, .j44 G S L R K O, .j44 G S L R K Q, .j44 G S M Q K O, .j44 I O J K K L, .j44 I R J L O Q, .j44 I R K O K L,
  .j44 I S K R O Q, .j44 J R M Q L O, .j35 J R L K O Q, .j35 J R M K O Q, .j44 J S M R L Q, .j35 J S M K O R, .j44 K R L M M O, .j44 K R L M O Q,
  .j44 K R L O O Q, .j44 K S L M O Q, .j44 K S L M O R, .j44 K S L M Q R, .j44 K S L R O Q, .j44 K S M Q O R, .j44 K S M R O Q, .j44 K T L M O S,
  .j44 K T L M Q R, .j44 K T L M Q S, .j44 K T L M R S, .j44 K T M Q R S, .j44 K T M R O S, .j44 K T M R Q S, .j44 K T M S O R, .j44 K T M S Q R
]
private def sp73 : List (OrigSpec) := [
  .j35 K T L O R S, .j35 K T L Q R S, .j35 L S M O Q R, .j35 L T M O R S, .j35 L T M Q R S, .j44 M T Q R O S, .j44 M T Q S O R, .j44 M T R S O Q,
  .j35 M T Q O R S, .j35 M T R O Q S, .j35 M T S O Q R
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.leaf sp3))) (.node (.node (.leaf sp4) (.leaf sp5)) (.node (.leaf sp6) (.node (.leaf sp7) (.leaf sp8))))) (.node (.node (.node (.leaf sp9) (.leaf sp10)) (.node (.leaf sp11) (.leaf sp12))) (.node (.node (.leaf sp13) (.leaf sp14)) (.node (.leaf sp15) (.node (.leaf sp16) (.leaf sp17)))))) (.node (.node (.node (.node (.leaf sp18) (.leaf sp19)) (.node (.leaf sp20) (.leaf sp21))) (.node (.node (.leaf sp22) (.leaf sp23)) (.node (.leaf sp24) (.node (.leaf sp25) (.leaf sp26))))) (.node (.node (.node (.leaf sp27) (.leaf sp28)) (.node (.leaf sp29) (.node (.leaf sp30) (.leaf sp31)))) (.node (.node (.leaf sp32) (.leaf sp33)) (.node (.leaf sp34) (.node (.leaf sp35) (.leaf sp36))))))) (.node (.node (.node (.node (.node (.leaf sp37) (.leaf sp38)) (.node (.leaf sp39) (.leaf sp40))) (.node (.node (.leaf sp41) (.leaf sp42)) (.node (.leaf sp43) (.node (.leaf sp44) (.leaf sp45))))) (.node (.node (.node (.leaf sp46) (.leaf sp47)) (.node (.leaf sp48) (.leaf sp49))) (.node (.node (.leaf sp50) (.leaf sp51)) (.node (.leaf sp52) (.node (.leaf sp53) (.leaf sp54)))))) (.node (.node (.node (.node (.leaf sp55) (.leaf sp56)) (.node (.leaf sp57) (.leaf sp58))) (.node (.node (.leaf sp59) (.leaf sp60)) (.node (.leaf sp61) (.node (.leaf sp62) (.leaf sp63))))) (.node (.node (.node (.leaf sp64) (.leaf sp65)) (.node (.leaf sp66) (.node (.leaf sp67) (.leaf sp68)))) (.node (.node (.leaf sp69) (.leaf sp70)) (.node (.leaf sp71) (.node (.leaf sp72) (.leaf sp73)))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P O R S,P Q R S,P R S T],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k E Q D,k B F T,k G J S,k G J T,k G K E,k K G T,k E S T,k E T A,k L D J,k G R O,k G R F,k L D T,k E O T,k E T L,k K I M,k G O S,k E R E,k E T E,k G R G,k K J T,k K K B,k K K E,k E D T,k E Q K,k L D M,k F L T,k G A O,k G F G,k K Q Q,k I J Q,k D K G,k I T I,k D D G,k F D L,k I A J,k J F J,k D M Q]), ([P L M T,N D E G,N A F J,P A B D,N J L O,N F J K],[k A A B,k A A G,k A A I,k D I L,k E Q D,k G I D,k D S Q,k J O Q,k D J K,k F B E,k G T S,k K F M,k E A L]),
  ([P E G K,N D F J,N A F J,P A B D,P F M T,N F J K,P Q R S,P R S T,N F M Q,N B F J],[k A A B,k A A D,k A A F,k A A I,k D K G,k I T F,k L E D,k I J S,k G J T,k K G T,k F D L,k D B A,k E B R,k E T M,k G J Q,k K K E,k L E E,k L D O,k E Q M,k J T S,k D O A,k J O Q,k D E G,k D J K,k F E T,k G T S,k J R S,k E A L]), ([N E G K,P A B D,P R S T,P B D F,P Q R S,P D G K,N F M Q,N K R S],[k A A F,k A A I,k B T E,k E J L,k B F T,k E J J,k K K L,k J F F,k F M S,k F D L,k I I G,k K Q S,k J K G]),
  ([P A B D,N F J K,P J L Q,N F M Q,P R S T,P Q R S,N K R S,N G K O],[k A A B,k A A D,k A A F,k A A G,k A A I,k L E D,k B T E,k E Q D,k B F T,k G J S,k G J T,k K G T,k K J M,k D B A,k B G A,k K K D,k E F D,k E T M,k K J R,k E T E,k K K E,k J A E,k F M S,k G G O,k G J Q,k I I M,k J J D,k J T S,k G T T,k D K G,k D S Q,k J O Q,k D L E,k L E G,k I T F,k D J K,k F A T,k G T S,k J R S,k E A L]), ([N F J K,N K R S,P R S T,N F M Q,P Q R S,N G K O,P J L Q],[k A A B,k A A D,k A A F,k A A G,k A A I,k B T E,k L E I,k E Q D,k B F T,k G F A,k G J S,k K G T,k K J M,k B T F,k B G A,k D D B,k K K D,k E K L,k K J R,k F Q B,k E T E,k J O R,k I T G,k I T I,k G D A,k G J Q,k D B Q,k D D G,k I S G,k J T S,k I J G,k I J Q,k D S Q,k J O Q,k D T K,k E E A,k E E D,k I R S,k D F K,k J R Q,k K A L,k F I L,k K Q S]),
  ([N D G K,P B E F,P R S T,P Q R S,N E G I,P E G K,N E F Q,N F M Q,N K R S],[k B T E,k E E D,k E E B,k K A L,k J R Q,k G B M,k K Q S,k I R K,k F E T,k D E G]), ([N A B D,N J K O,N B F J,P Q R S,P R S T,P F L Q,N F M Q,N K R S,N G K O,P D G J,N E F J,P E G J],[k A A A,k A A D,k A A F,k A A I,k D R B,k B T E,k E Q B,k B K J,k G F A,k K J M,k K K M,k B K I,k D D B,k E F D,k E K L,k F M S,k G D A,k I R T,k J A J,k J A K,k D B Q,k D D G,k I J G,k I J B,k D T K,k I S B,k I T M,k J O S,k I R S,k D F K,k L E K,k I M B,k A K A,k I I I,k G B M,k G S L,k K A M,k E A I]),
  ([P B D E,P A B D,P R S T,P Q R S,P J K R,N J K O,N E F J,P F L Q,P D G K,N F M Q,N A F J],[k A A B,k A A D,k A A E,k A A I,k E G O,k G R B,k G T S,k B Q O,k B K J,k K K M,k E Q M,k E A L,k B K I,k F M S,k G J Q,k B Q Q,k J R S,k I I F,k F A T,k I T L,k I I K,k G T J,k D M F,k J E S,k J J R,k F B O,k K G B]), ([P D F L,N E G I,N D F J,P E G J,P B E J,N B M Q,P F L Q,N A M Q],[k I R T,k I I J,k I I R,k G T B,k D E G]),
  ([N L M T,N F M Q,P Q R S,P R S T,P K O Q],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A I,k D B K,k L D O,k E Q I,k B F T,k B K D,k B K J,k G G Q,k G J S,k K G T,k K J M,k E Q M,k K J T,k B F S,k B K I,k L B T,k L D B,k K K D,k B I E,k B Q Q,k K J R,k D S G,k E F B,k E K K,k E Q B,k L E J,k E T E,k B I D,k J A E,k J O R,k K K B,k F M S,k G D A,k G G O,k G J Q,k I I L,k I S F,k J J B,k J T R,k L E L,k G T T,k D L E,k L E M,k D J G,k J I R,k J O S,k D J K,k A L I,k J I T,k D Q J,k L E O,k I K E,k J A I,k L E G]), ([N D F L,P A B D,N F M Q,N E G I,P K O Q,P Q R S,P R S T,P D G K],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k L E Q,k E B O,k E Q D,k B K J,k G K E,k K G T,k K J M,k B K I,k L D K,k A O K,k F L T,k G A O,k G I D,k K Q Q,k D J E,k D S G,k E Q A,k I B J,k I K E,k A A L,k F D L,k F G E,k J F F,k J F I,k D R S,k E J I,k I M E,k J A I,k L E F,k D E G,k D J K,k K K B,k G T S,k D M F,k E A I,k G T J,k J R R,k F K T,k F E T,k I K R]),
  ([P A B D,N E G I,P K O R,P R S T,N F M Q,P K O Q,P Q R S,P D G K],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k G R M,k L E Q,k L E R,k E I G,k E Q D,k B K J,k G F A,k G J T,k G K E,k K G T,k B F S,k G K R,k A O F,k E T L,k L D K,k A O J,k B G S,k G F G,k K K D,k K Q O,k G L T,k K K E,k E Q A,k F K J,k B G R,k E R R,k F D G,k A R J,k E I O,k F J L,k G G O,k G J Q,k D K G,k I I R,k K K B,k D E G,k D G L,k G T B,k J E S,k D Q J,k D Q L,k J I T,k K F S,k A L I,k F B O,k D J K]), ([N E G I,P D G K,P K O Q,N F M Q,P K O R,P R S T,P Q R S],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k G R M,k L E Q,k L E S,k E I G,k E Q D,k B K J,k G F A,k G J T,k G K E,k K G T,k K J M,k B F S,k B K I,k D D B,k E T L,k L D K,k B G S,k G A O,k G I D,k K Q Q,k G L T,k K K E,k E K K,k E Q A,k B G R,k J A D,k E I O,k F Q G,k J A J,k J A K,k D B Q,k D D G,k I J G,k I J B,k I J Q,k I M B,k D F K,k F S Q,k K K B,k F G E,k I T L,k G S L,k F I L,k E A I,k J R R]),
  ([P E G I,N E M Q,P J K Q,P D G J,P L M T,N F M Q,P K O Q],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k E Q D,k B K D,k G G Q,k J O S,k J Q A,k K G T,k K F S,k B G S,k G I D,k B G R,k J O Q,k F K T,k F S Q,k G D G,k K K B,k I J B,k D J G,k I T E,k D D G,k F B O,k G T J,k J E S,k D M F]), ([N F M Q,P K O Q,P K O R,P R S T,P Q R S],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k G R M,k L E Q,k E Q D,k B F T,k B K D,k B K J,k F L O,k G J T,k G K E,k K G T,k K J M,k K J T,k B F S,k G K R,k E T L,k L D K,k B G S,k F L T,k G A O,k G I D,k K K D,k K Q Q,k G L T,k K K E,k E F B,k E K K,k E Q A,k B G R,k E R R,k E D J,k E I O,k G J Q,k L F A,k L E T,k D G E,k D L E,k E E A,k A D M,k G T M,k G T T,k F J L,k F K T,k J A J,k I T M,k D B Q,k F O G,k I J G,k J R Q,k D T K])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N J K O,P B E J,P R S T,P Q R S,N J Q R,N E F Q,N E G I,N D G K,N M Q T,P L M T,N B F J,N D E G,N E J K,N G J O],[k A A A,k A A D,k A A F,k A A G,k B T S,k D F K,k D T A,k D T B,k E A I,k B L G,k L A Q,k B K I,k K I G,k G S L,k D T K,k B S D,k F G A,k E D R,k I M E,k J T E,k D E G,k L D D,k E E D,k K A L,k K B Q,k F M M,k I G T]), ([N E F Q,P F J K,N D E G,P K O R,P D G J,P B D G,N D G K,P Q R S,P R S T,N J Q R,N E G I,P L M T,P B D K,P L M Q],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A I,k A L O,k L E D,k D F K,k B G O,k G O J,k B T I,k E Q D,k G K K,k E A T,k E G J,k B R F,k G A K,k G O S,k J T K,k B O B,k B R Q,k B E T,k I L D,k E R A,k F R F,k L F D,k B Q T,k K M K,k G O O,k F M M,k G B M,k E E D,k I R E,k K T L,k K T O,k E F E,k D T K,k I T S,k K B Q,k I I B]),
  ([P E F Q,N E F L,N O R S,N D K O,P G I O,P A D E,P F Q T,P B E F,P Q R S],[k A A D,k A A F,k F I Q,k F T B,k I T M,k K M I,k A S S,k E F L]), ([N D I K,P D G J,P R S T,P Q R S,P G I O,N A G I,N D K O],[k A A F,k A A I,k L E D,k A S S,k D B A,k E G L,k E F L,k E F K,k G K K,k K M I,k K J A,k D G I,k F M M,k G Q T,k A D R,k K T M,k I I D]),
  ([P F Q R,N E F Q,N M Q T,P R S T,N J Q R,N D G K,N D E G,P K O R,P D G J,P B D G,P A D E,P D E J,P Q R S],[k A A D,k A A F,k A A G,k A A I,k F M M,k G B M,k G J T,k I I B,k I R E,k B S D,k K T O,k E D R,k D T K,k J T E,k K B Q,k L D D,k E E D]), ([P D G J,N D G K,P R S T,N D E G,P B D G,P Q R S,N D K O,N E G I,P L M T,P B D K],[k A A B,k A A D,k A A F,k A A G,k A A I,k L E D,k D F K,k D T A,k D T B,k E Q D,k B F T,k G J T,k K G T,k D B A,k E G L,k G K R,k K I G,k B S D,k B G S,k F L T,k G I D,k K Q T,k E G K,k E D R,k I J B,k L F B,k F S Q,k B I I,k G R G,k L F F,k G Q T,k E R R,k G O S,k J T K,k L F E,k I A M,k L F G,k I T S,k L F I,k K M J,k D T K,k J T E,k K A L,k L D D,k E E D]),
  ([N D G J,P B G J,P L M Q,P Q R S,P R S T,N I K O,N J Q R],[k A A B,k A A D,k A A F,k A A G,k A A I,k A G K,k L E D,k E D Q,k B O L,k E Q D,k B K J,k K G T,k E S F,k F S B,k G B O,k G K M,k A R E,k E D J,k J A E,k E F F,k E E E,k K M M,k D G I,k F M M,k G B M,k I I A,k I R Q,k I B E]), ([N D I K,N I K R,P R S T,N M Q T],[k A A D,k A A F,k A A G,k A A I,k E F E,k G J T,k L D D,k B S D,k G K F,k E E Q]),
  ([P F Q R,N A B D,P Q R S,P R S T,N D K O],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k G B M,k G G A,k G I R,k L E D,k D D T,k E Q D,k B K D,k B K J,k G J S,k K G T,k D D F,k D B A,k E G L,k B F S,k B K I,k E G J,k B G S,k E G K,k G K K,k B G R,k L F B,k A K E,k B I I,k G R G,k A J M,k A J S,k I O E,k G Q T,k E T E,k J A K,k G L Q,k G O S,k J T K,k D D G,k I L J,k I M B,k L F K,k A R S,k I R E,k E J B,k K T L,k K T O,k L F L,k D G E,k I M D,k I T S,k D D O,k A Q O,k K T M,k E L A,k J D M,k D B Q,k I J G,k A D K,k L F I]), ([N D G K,N E F Q,P R S T,P Q R S,N D K O,N E G I,N A B D],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k L E D,k A R S,k D D J,k D D T,k L F M,k E I G,k E Q D,k B F T,k G J S,k G J T,k K G T,k D B A,k E G L,k K M G,k B F S,k E T O,k B G S,k E G K,k K M J,k K M M,k B G R,k L F B,k D G E,k G R G,k E T E,k G A K,k G L Q,k G O S,k E D J,k E I O,k L F L,k G S M,k F G A,k I M D,k D D O,k A Q O,k K M I,k E L A,k J D M,k D B Q,k I J G,k D T K,k L F J,k K A L,k L D B,k E E D]),
  ([N E F Q,N A B D,P R S T,P Q R S,N D K O,N E G I],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k L E D,k L F M,k L F O,k E I G,k E Q D,k B F T,k B K J,k G F A,k G J S,k G J T,k K G T,k D B A,k E G L,k B F S,k B K I,k D D B,k E T O,k B G S,k E G K,k K M J,k K M M,k B G R,k L E T,k G R G,k E T E,k F Q D,k G A K,k G L Q,k J T K,k J A K,k E I O,k E A L,k D D G,k I M B,k F G A,k G S L,k G S Q,k D F K,k D I E,k J A I]), ([N A B F,N J L O,N E G I,P L M Q,N D F L,P B G J,N G K O,P B E F],[k A A B,k A A D,k A A F,k A A G,k A A I,k A B E,k E Q D,k B K J,k K G T,k D E G,k G B O,k B K I,k G A K,k A I O,k E I O,k F T S,k G S Q,k E A L,k D I E,k G S L,k J A I,k D F K]),
  ([N A B D,N E G I,P Q R S,N D K O,P R S T],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k L E D,k L F M,k L F Q,k E I G,k E Q D,k B F T,k B K J,k G F A,k G J S,k G J T,k K G T,k D B A,k E G L,k K M G,k B F S,k B K I,k D D B,k E T O,k B G S,k K M L,k E G K,k K M J,k K M M,k B G R,k E T I,k L F B,k G R G,k E T E,k F Q D,k G A K,k G G T,k G L Q,k G O S,k J A K,k D R K,k E D J,k E I O,k L F L,k D D G,k I J B,k F S L,k L F R,k I T M,k F G A,k I M B,k I M D,k A R S,k D D O,k A Q O,k K M I,k E L A,k J D M,k D B Q,k F O D,k F O K,k I J G,k K Q T,k K R A,k D T K,k L D B,k K A G,k E E D]), ([P B D E,P A B D,P R S T,P L M Q,P K O R,P D I K,P Q R S,N J Q R],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k L E D,k G G I,k E Q D,k B K D,k B K J,k G J T,k K G T,k E O A,k B R F,k B F S,k G K M,k E T O,k B G S,k F L Q,k G G T,k B R E,k G L Q,k B G R,k G T S,k B K T,k E A S,k I T S,k B F F,k J T K,k F B K,k F B A,k G I R,k D S Q,k I T M,k K M L,k K M M,k K M K,k F K Q,k E R T,k G T J,k D M F,k D M J,k J G O,k F B S,k K G D,k K G F,k L D B,k J J K,k E M K]),
  ([N E G K,P D G K,P R S T,P M R S,P A B D,P D F Q,P F M Q,N D F J,P E G J,N G K O],[k A A B,k A A D,k A A F,k A A G,k A A I,k D O O,k E Q D,k G J S,k K G T,k I I R,k F D I,k F D Q,k K Q T,k K R A,k L D B,k J K B,k E J L]), ([P E G K,N E J L,N E G I,N I K O,P L M Q,P D E G],[k A A B,k A A D,k A A E,k A A F,k A A G,k A A I,k B F B,k E L E,k B K J,k K G T,k B D E,k B K I,k G K M,k B A J,k G F D,k J A I,k D S J,k E I A,k A K I,k F J I,k F Q D,k G T D,k I I R,k D F G,k D E G,k I L G,k G T B])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P G K O,P E G J,P R S T,P Q R S,P D E G,P K O R,N J Q R],[k A A F,k A A I,k K T O,k B F T,k J G Q,k K M J,k G G A]), ([P F Q R,P D G K,N J Q R,N E G K,P A B D,P R S T,P B E K,P L M Q,P Q R S],[k A A B,k A A D,k A A F,k A A G,k A A I,k F M M,k G G A,k E Q D,k G J S,k G J T,k K G T,k J I M,k E L J,k B S D,k G O S,k I K K,k E J D,k I G R,k J I I,k J L G,k L D D,k E J L]),
  ([P E G J,N E G K,P R S T,P A B D,P F M Q,P Q R S,N B D G,P D E G,P K O R],[k A A B,k A A D,k A A F,k A A G,k A A I,k G R G,k E Q D,k B K J,k G J S,k G J T,k K G T,k E T E,k B S D,k F L Q,k G F D,k G K M,k G O S,k K J B,k E J D,k G Q T,k L G D,k B E A,k D L E,k D O O,k B D T,k I A B,k D E Q,k L G E,k K M L,k E R T,k L G A,k J I I,k J K G,k L D D,k E J L]), ([N E G I,N D K O,P R S T,P Q R S],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k L E D,k L F S,k E I G,k E Q D,k B K J,k G J S,k G J T,k K G T,k D B A,k E G L,k B F S,k B K I,k E T O,k B G S,k E G K,k G K K,k B G B,k L F B,k B G L,k B I I,k G R G,k G O I,k G Q T,k E T E,k F L Q,k G K M,k G L Q,k E F F,k E K O,k B K T,k A S M,k I A A,k D L R,k J A E,k L F T,k G T T,k D J K,k D L M,k A L I,k G E J,k L G B,k L G F,k E I K,k E I O,k E J B,k J O R,k A T J,k K M M,k A R O,k D Q G,k A T R,k F M M,k I K J,k I G R]),
  ([N D K O,P Q R S,P R S T],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k L E D,k L G G,k E Q D,k B K D,k G G Q,k G J S,k G J T,k K G T,k D B A,k E G L,k J O S,k B B O,k E T O,k B G S,k E G K,k B G R,k L F B,k B B D,k B I I,k G R G,k B B F,k G Q T,k E T E,k G I R,k F S L,k G D D,k G G T,k G I G,k G J B,k K M G,k K M M,k D J G,k I T E,k L F L,k E D J,k L F T,k I J B,k D D G]), ([N F Q R,P K O R,P L M Q,N D F L,P D K O,P L O R,P B D G],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k E Q D,k B F T,k B K D,k K G T,k K M J,k B F S,k G A K,k K M M,k A R T,k G L Q,k A S A,k D R K,k I J Q,k A G J,k K M K,k F S B,k A T K,k A T S]),
  ([P K O R,P B D G,P E G K,P Q R S,P R S T,P L M Q,N D F L],[k A A D,k A A F,k A A G,k A A I,k L E D,k L G I,k E B O,k B K J,k G J T,k G K K,k D B A,k B I R,k B K I,k E T O,k E R F,k L G J,k G B M,k G I R,k A K A,k J T F,k I M B,k A R T,k A S A]), ([P I K O,P E G L,P R S T,P L M Q,P Q R S],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k L E D,k E Q D,k B K D,k G J T,k K G T,k K R T,k B F S,k E T O,k J T G,k G L Q,k G I R,k K R R,k K M M]),
  ([P F Q R,P E G K,P Q R S,P R S T,P L M Q],[k A A B,k A A D,k A A F,k A A G,k A A I,k G G A,k G I R,k L E D,k L G I,k E Q D,k B K J,k K G T,k J I M,k J T K,k B K I,k K J B,k A O J,k J A O,k J Q A,k B D S,k J A L,k G Q T,k L G L,k D J K,k A S T,k E R I,k A T A,k L G K,k L F T,k D D G]), ([N E G I,N D E G,P R S T,P L M Q,P K O R,P D I K,P Q R S,N B D G],[k A A B,k A A D,k A A F,k A A G,k A A I,k A L G,k D J K,k E Q D,k K G T,k A L F,k K J B,k D D G,k G Q T,k L F T]),
  ([N D E F,N B D G,P R S T,P L M Q,P K O R,P D I K,P Q R S],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k E Q D,k B K D,k G G Q,k K G T,k D J G,k G G T,k K J B,k I T E,k G Q T,k D D G,k L F T]), ([N B D G,P E G K,P L M Q,P R S T,P Q R S],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k L E D,k L G M,k E Q D,k B K D,k B K J,k K G T,k K M G,k B F S,k B K I,k B G S,k G O S,k G L Q,k B D S,k B G R,k L F L,k D L B,k L G L,k E R I,k L G Q,k G D D,k J O S,k L G O,k A L I,k L G B,k G E J]),
  ([P E G K,P L M Q,P Q R S,P R S T],[k A A B,k A A D,k A A F,k A A G,k A A I,k L E D,k L G I,k L G M,k L G R,k E Q D,k B K J,k G A G,k G J T,k K G T,k B K I,k A F T,k E T O,k B G S,k B D S,k B G R,k L G L,k F Q D,k E R I,k L G J]), ([P K O R,P B D G,P Q R S,P R S T,P L M Q],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k L E D,k L G I,k L G S,k E Q D,k B K D,k G A G,k G J T,k G K E,k G K K,k K G T,k D B A,k B F S,k A F T,k E T O,k L D K,k A S T,k B G S,k K J B,k E R F,k G L Q,k E J I,k A T A,k B G R,k G Q T,k B M I,k J A E,k F Q D,k L G J,k G B M,k I R E,k I R G,k K T O,k A R T]),
  ([P D I K,P B D G,P L O R,N J Q R,N B F Q,P I K O,N D G L,N G J L],[k A A D,k J D Q,k J A E,k K T Q,k I R E]), ([N A B D,N B G L,N G Q R,N D E I,N B F Q,P R S T,N G J L,N D G J,P G J Q,N A F Q,P J M Q,P D I L,N E G L,N D I K],[k A A D,k A A E,k A A F,k A A G,k A A I,k D B Q,k E D I,k D D M,k B L B,k K G T,k I K T,k I L I,k B G S,k I R J,k I I A,k I R O,k D T F,k J O R,k E D O,k J B D,k I R D,k D F L,k G Q Q,k I B D,k E R T,k E B D,k K B E])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P D E G,N D E I,N G J L,P A B D,N D F Q,P G J Q],[k A A D,k A A F,k A A I,k J G Q,k F L O,k J O R,k G S A,k D J R]), ([P B D G,P L M Q,P R S T,P Q R S],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k L E D,k L G T,k E Q D,k B K D,k B K J,k G A G,k G J T,k K G T,k B T D,k E R I,k B R F,k B F S,k B K I,k G K M,k A F T,k E T O,k B G S,k K I T,k K J B,k B T B,k K R T,k L G L,k B R E,k G L Q,k E F F,k E K O,k G O I,k G Q T,k F R I,k B K T,k K R R,k K M M,k F M M,k F Q R,k G B M,k G I R,k I R Q,k L I A,k E F E,k K T L,k I R E,k D G D,k J A A,k L I B,k A A O,k I G Q,k L I D,k I I A,k D T F,k I I E,k J T D,k I B O,k D R Q,k D M R,k G Q Q,k J K R,k E R T]),
  ([N D I K,N D E G,P R S T,P Q R S,P L M Q],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k L G S,k L I E,k E Q D,k A Q K,k B K D,k B K J,k K G T,k D J M,k B R F,k D D J,k B F S,k G K M,k B G S,k G O S,k K I T,k K J B,k B R E,k G Q G,k G L Q,k L F L,k G O I,k G Q T,k D L B,k K M G,k L A E,k D L M,k K T L,k F M M,k G G A,k G I R,k A S G,k I G O,k J I G,k J E M,k I G S,k K T D,k F B E,k D M R,k G Q Q,k K F Q,k E R T,k J J S]), ([N D E G,P L M Q,P R S T,P Q R S],[k A A D,k A A I,k L E D,k L G S,k L I E,k L I F,k B B R,k I T Q,k L G O,k L G L,k E R I]),
  ([N A B D,P L M Q,N B D G],[k A A B,k A A D,k A A F,k A A G,k A A I,k D D G,k E Q D,k G F A,k K G T,k J A K,k D D B,k B G S,k F Q D,k B G R]), ([N I K O,P L M Q,P Q R S,P R S T],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k L E D,k L G S,k L I E,k L I G,k B O L,k E Q D,k B K D,k B K J,k K G T,k E R I,k L I I,k E S F,k B F S,k G K M,k K K D,k G L Q,k E K O,k L G F,k B D M,k E I O,k J O R,k E J M,k K M M,k D Q G,k G G A,k I K F,k J I K]),
  ([P L M Q,P Q R S,P R S T],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k L E D,k L I E,k L I G,k L I J,k E Q D,k B K D,k B K J,k G J T,k K G T,k L I I,k K R T,k B F S,k G K M,k E T O,k K J B,k G L Q,k E F F,k E K O,k G Q T,k D L B,k K R R,k K M M,k F M M,k G G A,k J I K,k D L I,k I K F,k K T Q,k I I D,k J G Q,k L I D,k J O R,k A M I,k D E J,k J I D,k I B K,k D Q S]), ([P Q R S,P R S T],[k A A D,k A A F,k A A G,k A A I,k L E D,k L I K,k G J S,k D B A,k E S T,k E T E,k D B D,k G R G,k B J E,k K I M,k E R E,k E R I,k L F B]),
  ([P B E K,P D I K,P A B D,P I K R,P F M R,P R S T,P G L M,P F R T,N D J L,N B D G,N D F L],[k A A D,k A A F,k A A G,k A A I,k E B O,k G J S,k K G T,k E L J,k B G Q,k I K B,k I K G,k I K K,k F D S,k J M E,k E T I,k F M L,k G Q Q,k I E M,k J L F]), ([N E G J,N D F Q,P A B D,N B D G,P R S T,N I K O,P L O R,N G J L],[k A A A,k A A D,k A A F,k A A G,k A A I,k B D M,k D L B,k E I M,k E I O,k E I R,k J O R,k B K D,k B K J,k G J S,k G K A,k G K D,k G K E,k K G T,k B D K,k E J M,k B E Q,k D Q G,k E K F,k E K J,k A Q I,k B G S,k B I B,k F M B,k G Q K,k K M E,k B E O,k B S F,k B S J,k B I A,k I A A,k B S L,k J I O,k K R D,k J I F,k D L R,k E K M,k J A O,k L I M,k D E Q,k G S D,k I A D,k B E J,k E K O,k G K O,k E T I,k F M L,k G Q Q,k I F G,k E J A]),
  ([N D F L,N B E K,P E G J,P R S T,N O R S,N I K O,N B D G,P D E I],[k A A B,k A A D,k A A F,k A A G,k A A I,k J A J,k E B O,k E Q D,k G J S,k J A K,k K G T,k B E Q,k D Q G,k A L E,k D K Q,k B G Q,k B E O,k E L A,k A I M,k D E Q,k F F E,k I A B,k K T E,k F L R,k F M F,k E T I]), ([P L M R,N J L O,P A B E,P D E J,P D F L],[k A A B,k A A D,k A A F,k A A G,k A A I,k E Q D,k K G T,k G E K,k B G S,k G F E,k D Q L,k B G R,k G T B,k F J J]),
  ([P B E G,P A B E,P E G J,N B D F],[k A A B,k A A D,k A A F,k A A G,k A A I,k I I R,k E Q D,k G F A,k K G T,k G R S,k F J G]), ([P D F J,P A B E,P R S T,P D E K,P K O R,N B E K,P D F M,N E F J,P O Q R,N D F Q],[k A A B,k A A D,k A A F,k A A G,k A A I,k A O O,k E Q D,k G J S,k K G T,k D O D,k G F E,k E T I,k L B I,k G F T,k D Q Q,k J M R,k K A I,k F K M,k I E A]),
  ([N L M R,P F J K,P K O R,P D F M,P R S T,P O Q R],[k A A A,k A A D,k A A F,k A A I,k G J S,k E T I,k L B I,k G F T,k E O S,k K M A]), ([P A B E,P D F L,P D E J,P K O R,P R S T,N B D F,P D E K,N B E K,N E F J,N D F Q,N E G I,P E G J],[k A A B,k A A F,k A A G,k L I L,k A Q A,k L I S,k E Q D,k D O E,k K I G,k K J E,k A O T,k E S J,k L I T,k D K G,k D K K,k L J A,k B I D,k F J J,k G E K,k G T B,k D Q M])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N B E K,P E G J,P K O R,P R S T,N E G I,P D E J,N E F J,N D F Q,P D E I,P D I J,P A B D,N I K O,N B D G],[k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k E Q D,k B F T,k G J S,k G K E,k K G T,k L D J,k B G S,k L I Q,k B G R,k A O J,k A Q A,k A O T,k F D E,k F E G,k K J D,k A G T,k E R L,k D L R,k A M F,k L J B,k D E G,k D E R,k I I R,k I R B,k G F E,k B E B,k E T I,k K L R,k G F T]), ([N K O Q,N D J Q,N E F J,N B D J,P B E G,P K O R,N L M R,P R S T,P D F M],[k A A D,k A A F,k A A I,k B S T,k B F T,k G J S,k L J A,k E T I,k E G Q,k G F T,k A T M,k K L Q,k I J K,k E J E]),
  ([P D F L,N L M R,N E F J,P A B D,N A B E,N D F Q,P D E I,P R S T,P B E G,P K O R,P E G J],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A I,k L I L,k E Q F,k F T I,k G J S,k G K E,k G K K,k K G T,k E T I,k L D J,k B O B,k A O J,k B G S,k E R A,k A T Q,k F E G,k B G R,k A T O,k A O T,k F D E,k G F T,k I I R,k K L G,k A O M,k G F G,k L J E,k L D B,k L B I,k E K M,k E M K,k B S B,k E S J,k A T T,k J G T,k D E K,k I J L,k I L O,k A T L,k A I E,k E G O,k F E M,k J M S]), ([N L M R,N A B E,P D E G,P R S T,N I K O,N B D G,P D E I,P A B D,P E G J,N D F Q,P K O R],[k A A B,k A A D,k A A F,k A A I,k E Q F,k G D S,k G F A,k G J S,k G K E,k K G T,k D E G,k A K O,k E T I,k L D J,k B G S,k G D B,k G Q Q,k L J F,k J A J,k J A K,k B E Q,k D I G,k D K Q,k E L A,k A E F,k K L I,k K T E,k F M L,k I F M]),
  ([N A B E,P D G L,P R S T,N L M Q,N I K O,N B D G,P D E I,P A B D,P E G J,P D E G,N D F Q,P K O R],[k A A B,k A A D,k A A F,k A A G,k A A I,k L J G,k E Q E,k B O M,k G D S,k G K B,k K G T,k B R J,k B S D,k D E G,k B G S,k G F E,k G Q A,k G Q K,k B G R,k I I R,k F D E,k J A J,k J A K,k B E Q,k E K E,k E K F,k E K I,k D K Q,k G K G,k L B O,k L D E,k E K T,k E L B,k K S M,k K O S,k J M E,k F D R]), ([P L M R,P A B E,P D E G,P B E K,P E G J,P D E J],[k A A B,k A A D,k A A F,k A A G,k A A I,k E Q D,k B K J,k G J S,k K G T,k G E K,k B K I,k E L J,k B G S,k F L R,k G F E,k I L E,k B G R,k I A B,k G T B,k A I S,k F J J,k J A I]),
  ([P D F L,P B E K,P A B E,P K O R,N L M R,P R S T,N F M Q,N E G I,P E G J,P A B D],[k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k E Q F,k G J S,k K G T,k E L J,k E T I,k A O J,k B G S,k I B T,k A T Q,k B G R,k A T O,k A O T,k F D E,k A E A,k L I S,k F K M,k D O E,k D O F,k K J O,k E S J,k L B I,k L J A,k K I R,k D K G,k J M T,k F J G,k I A G]), ([N D F Q,P D E I,N B D G,N I K O,P K O R,P R S T,P A B D,P D E G,N L M Q,N G J L],[k A A A,k A A D,k A A F,k A A G,k A A I,k L I L,k D L B,k E M M,k B K D,k G D S,k G F A,k G J S,k G K B,k G K E,k K G T,k E B S,k A L I,k A Q I,k A K O,k E L J,k B S G,k L D J,k B G S,k G D B,k L I O,k B G R,k L J D,k I K G,k L J I,k F F J,k I D D,k L J J,k A E M,k E T I,k F M L,k B J I,k L J K,k J A J,k J A K,k B E M,k D K Q,k E L A,k K L I]),
  ([N D F L,P M R S,P D G J,P R S T,P D F Q,P A B D,N O R S,N I K O,N B D G,P D E I],[k A A D,k A A F,k A A G,k A A I,k L I L,k J A J,k E B O,k G J S,k J A K,k K G T,k B E Q,k D Q G,k E L J,k D K Q,k D K T,k B G Q,k B E O,k E L A,k K M Q,k G Q Q,k K L I,k F D M,k K T E,k F M L,k I K B,k I F G,k D E Q,k G S D]), ([P A B E,P D E K,P K O R,P R S T,N E F J,N L M R,N F M Q,N E G I,P D F L,P E G J,P A B D],[k A A B,k A A D,k A A F,k A A I,k L I L,k L J K,k E Q F,k G J S,k K G T,k E T I,k B G S,k B G R,k A O T,k F D E,k G F T,k L I S,k D O E,k K J O,k E S J,k L B I,k L J A,k D Q Q,k D O A,k J M R,k K A I,k F K M,k I E A]),
  ([N K O Q,P M R S,P R S T,P K O R,P A B D,P D L M,N B D J,P B E G,N G K O],[k A A A,k A A D,k A A I,k E J E,k E O S,k B K J,k I J K,k B K I,k J O D,k I L M,k F E M,k A I E]), ([N L M R,P D E I,P R S T,P A B D,N E G I,P K O R,N E F J,N G J L,N I K O,P M Q R,P D F Q,N B D G],[k A A A,k A A D,k A A E,k A A F,k A A I,k L I L,k E M O,k D L B,k E I G,k B L B,k B F T,k G J S,k G K A,k G K B,k G K E,k K G T,k A Q I,k E T I,k E T Q,k B S G,k L D J,k B G S,k L J M,k B G R,k A O J,k A O T,k F D E,k F E G,k A O S,k G F T,k A G T,k B J K,k K L G,k K L Q,k K M E,k D L R,k E I O,k A M F,k L J O,k D E G,k I I R,k L J Q,k G F G,k L B I,k L D B,k E S J,k E K M,k E M K,k K J O,k B D A,k B B T,k D E K,k I J L,k I L O,k A I E,k F E I,k F E M,k J I Q,k J M S,k E G O]),
  ([P D E I,N G J L,N I K O,P A B D,P R S T,P K O R,N B D G,P D E G,N L M Q],[k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k D L B,k E M M,k L J L,k B K J,k G D S,k G F A,k K G T,k F A K,k A L I,k A K O,k B G S,k G D B,k B G R,k L J R,k G E K,k G F E,k G K O,k K M L,k D S J,k E K O,k F D M,k A K I,k B E J,k I I S,k D Q G,k J A J,k J O R,k F J J,k I I R,k G T D,k D E G,k D F G,k G T B,k I L G]), ([P L M R,P D F L,P A B E,N I K O,P D E J],[k A A B,k A A D,k A A F,k A A G,k A A I,k L I R,k B T K,k E Q D,k B K J,k K G T,k G E O,k G K O,k G F E,k K I K,k D S J,k F J J,k A K I,k G T B,k G T D,k I L G,k D F G]),
  ([P D F L,P A B E,N B D G,P K O R,P R S T,P D E G,P E G J,P A B D,P M Q R,N I K O,P D E J],[k A A B,k A A D,k A A F,k A A G,k A A I,k L J T,k E Q D,k B F T,k G D S,k G F A,k G J S,k K G T,k A K O,k E T I,k B G S,k G D B,k B G R,k A O T,k G F T,k B J K,k K L Q,k L J O,k D L E,k A L M]), ([P G K O,P M R S,P D E G,P E G J,P R S T,P K O R],[k A A B,k A A D,k A A F,k A A G,k A A I,k E Q D,k B F T,k K G T,k K L Q,k B G S,k G F T,k G Q Q,k J B J,k K T G])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N L M R,P A B E,P E G J,P G I O,N E G K,P D E G,P R S T,P K O R],[k A A D,k A A F,k A A G,k A A I,k L I L,k K I G,k G J S,k G K A,k K G T,k E T I,k E T Q,k B G Q,k L K B,k B T Q,k G Q Q,k D O O,k E J E,k B S A,k F F E,k L B I,k K S J,k E S J]), ([P K O Q,P L M R,P R S T,N D F J,N A D E,N I K O,N B E G,N L M Q,P E I O,P D E G,P G K O,N G J M],[k A A B,k A A D,k A A F,k A A G,k A A I,k G E D,k K S O,k D O K,k K S K,k E Q E,k B K J,k G J S,k K G T,k D E I,k G E E,k A L K,k G K O,k E T F,k B G S,k A I T,k I L B,k L J T,k D S J,k K Q I,k D Q S,k D F G,k I B F,k I B I,k J L R,k F J S]),
  ([P A B E,P E I O,P R S T,N I K O,P K O R,N L M Q,P D E G,P E G J,P G I O,N B D G,P A B D,P D E J],[k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k E Q E,k B F T,k B K J,k G J S,k K G T,k F A K,k B K I,k E S T,k L K A,k A O K,k J A I,k L K D,k B R J,k F L R,k G Q A,k B R G,k G Q K,k I A B,k I A E,k G E A,k D O O,k D O Q,k L K E,k B Q A,k D S E,k E R F,k I K E,k I L B,k L E A,k E R O,k K Q A,k L A M,k F D R,k J L O]), ([N D F R,P K Q S,N L R S,P D E G,N B D G,P G K O,P K O R,P D G L,P L M R],[k A A G,k J M B,k J M E,k D L F,k E J M,k L A M,k J L O]),
  ([N K O Q,N D F M,N B D G,P B D F,P R S T,P D E G,P K O R,P D G L,P L M R,N E G K,N I K O],[k A A B,k A A D,k A A F,k A A G,k A A I,k A F I,k E J E,k B Q A,k E K F,k E R F,k E Q D,k B F T,k G J S,k K G T,k B R J,k K I I,k E S T,k G Q A,k G Q K,k A O T,k L E A,k J A J,k E R O,k D B Q,k L K G,k F D R,k K Q A,k K Q K,k D L F,k J D J]), ([P G K O,P B D F,P R S T,P D G L,P L M R,N L M Q,P K O Q,N G J M],[k A A B,k A A D,k A A F,k A A I,k K S O,k K S K,k E Q E,k G J S,k K G T,k J M E,k E T F,k B G S,k F Q S,k K Q I]),
  ([P D F R,N D F M,P D G K,N E G K,P M Q S,N O Q S,N G J M,P G I O,P A B D,P B D F,P R S T],[k A A B,k A A D,k A A F,k A A G,k A A I,k F D R,k F D S,k E Q D,k K I G,k G J S,k K G T,k B G Q,k K R B,k K Q I,k K S J,k E S L,k K R F,k L D A,k J F F,k E J J]), ([P L M R,P G I O,N L M Q,P D G L,P A B D,P R S T,N B D G,P D E G,P K O R,N I K O,P E G J,P B E G],[k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k A F I,k A L Q,k E Q E,k B O M,k K I G,k B K J,k G J S,k G K B,k K G T,k B R J,k F T J,k B S D,k B K I,k E T F,k G F E,k G Q A,k K M D,k B R G,k G Q K,k L J S,k I I R,k F T K,k D J R,k D J S,k F D E,k F D J,k J A I,k E J D,k L K I,k L B O,k L K J,k D L E,k L K K,k J L R,k J M A,k J T A,k J T B,k E R L,k E S L,k J M D,k L D F,k E J J]),
  ([P I O Q,N D F R,P D E G,P E I O,N G L Q,N L M Q,P G I O],[k A A D,k A A F,k A A I,k J S F,k K S M,k K J O,k G J S,k J B L,k E T E,k J L T]), ([N D F R,P B E G,P A B D,P D E G,P K O R,N G K O,N L M R,N Q R S,P E I O,N L M Q,P G I O,P D G L],[k A A A,k A A B,k A A D,k A A F,k A A I,k E Q E,k B K J,k G J S,k G K A,k B K I,k E T Q,k J M G,k L K M,k E S J,k L B I,k E J E,k E O S,k J A L,k J M I,k F E G,k I J K]),
  ([N K O Q,P B E G,P K O R,P A B D,P R S T,P M R S,N G K O,P D E G],[k A A B,k A A D,k A A G,k A A I,k E J E,k E Q D,k B K J,k B K I,k J A L,k A T Q,k F E G,k A T O,k L J Q]), ([N G J L,P K O R,P D E G,P R S T,P A B D,N L M Q,N B D G,N I K O],[k A A B,k A A D,k A A F,k A A I,k L I L,k E M M,k A F I,k D L B,k L J S,k B K J,k G D S,k G J S,k G K A,k K G T,k A L I,k A F M,k A L B,k D J R,k D J S,k E T Q,k B G S,k A F L,k D K Q,k D K T,k J O R,k G L B,k K M Q,k L K F,k B O I,k A B J,k D E G,k E R B,k D F G,k I K I,k L K L,k E T I,k G Q Q,k L K B,k B R T,k L K Q,k L B I,k E S J,k K J O,k K S J,k B J I,k I O O,k G B K]),
  ([N F M R,P I O Q,P R S T,N B D J,N B D G,N E G J,P K O R,P G J L,P M Q R],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k B J K,k E Q D,k B K D,k G F A,k G J S,k G K A,k K G T,k K L G,k K J M,k K J O,k B B O,k B F S,k E T Q,k B O T,k D K Q,k B D A,k D O E,k G L T,k K L L,k A L F,k J A K,k B B T,k L D B,k E Q O,k E K M,k E Q B,k G F O,k K L K,k B J D,k E I K,k K J I,k I T G,k A G D,k F J G,k D D B,k G R S,k D E K,k I J L,k I L O,k J I Q,k F E I]), ([P F M R,N G K O,P D E G,P K O R,P A B D,N L M Q,P R S T,N I K O,N B D G],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A I,k L I L,k D L E,k L K R,k E Q E,k B K D,k G J S,k G K A,k A L M,k B L A,k B L O,k B Q M,k B F S,k E L J,k E T Q,k A R Q,k B L M,k B L E,k G L R,k K I F,k G M D,k A S D,k E T I,k D S A,k E K A,k A S B,k B J Q,k F M L,k G F T,k B J O,k A E M,k I F I,k A O R,k J B K,k J B R,k I D F,k J A K,k D O O,k G T G,k G T I,k D G A,k D F G,k D I G,k I K E,k J A J,k F D R,k D F M,k L K O]),
  ([N G K O,P K O R,N B D G,P R S T,P D E G,P A B D,N L M Q,N I K O],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A I,k D L E,k L I L,k L K R,k L K T,k B O B,k E Q E,k B K D,k G J S,k G K E,k K G T,k F A K,k B L A,k B L O,k G D T,k B F S,k L D J,k K M D,k A R Q,k B L M,k E R A,k E T I,k A R F,k A S D,k K L M,k F E G,k A S B,k D O L,k L K S,k L J Q,k E S J,k L B I]), ([P K O R,N B D G,P R S T,N I K O,P D E G,P A B D,N L M Q],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k A F I,k L K R,k L L A,k E Q E,k B F T,k B K D,k G J S,k G K A,k K G S,k F A K,k B L O,k K I I,k K L Q,k B F S,k E T Q,k B L M,k B G F,k G L R,k G M D,k E T I,k D S A,k E K A,k B J Q,k F M L,k G F T,k G O F,k B J O,k A O T,k J B L,k J B R,k B O A,k D L A,k I J A,k G L L,k D Q G,k E O S,k J A J,k G M J,k D J S,k E S J,k J S F,k J S I,k J S O,k I F D,k J B M,k G T A,k D F G,k I K E,k I K I,k F D R,k J M G])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N D F M,P G K O,P K Q R,P D E G,N B D G,P E I K,N F M O,N J M R,P D G J],[k A A B,k A A D,k A A G,k J D J,k E Q D,k D L F,k J B R,k K T I,k J O R,k J B J]), ([P B D F,N E G K,P D G K,P R S T,P O R S,P A B D,P D F M],[k A A B,k A A D,k A A F,k A A G,k A A I,k F D L,k E Q D,k G J S,k K G T,k K Q R,k E T A,k K Q Q,k F M R,k L D B,k I G F,k E J L,k J K F]),
  ([P D F J,P O R S,P R S T],[k A A B,k A A D,k A A F,k A A G,k A A I,k E Q D,k G J S,k K G T,k E T A,k G F G,k G G M,k L D M,k J E L,k E Q K]), ([P G K O,P K Q R,N G J K,P R S T,P O R S,P A B D,N B D G,P D E G,P E I K],[k A A B,k A A D,k A A F,k A A G,k A A I,k L L F,k D L A,k E Q D,k B F T,k G J S,k K G T,k E T A,k E T B,k B G S,k G G M,k G R F,k D A O,k J E G,k G Q Q,k L L D,k G F T,k K L R,k D L F,k D O Q,k L L E,k D K G,k I I R,k K M B,k E I L]),
  ([N B D G,P D E G,P A B D,P R S T,N I K O,N L M Q],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k L L B,k E Q E,k B K D,k B K J,k G D S,k G J S,k K G T,k B Q E,k E K G,k E O T,k E R I,k B F S,k B K I,k E T A,k E T B,k B G S,k B Q D,k D B B,k L L F,k F M R,k G B T,k G G M,k G R F,k D A O,k B G R,k E I J,k D B E,k K I O,k G L F,k B S S,k D L A,k B O S,k A L I,k E R L,k J E I,k L L G,k E J E,k B D E,k I T F,k J A I,k I Q T,k A O T,k F D E,k G F T,k I I R,k K M B,k D E G,k D Q K,k A I G,k G T B,k F E R,k F J L,k I G K,k L D M,k E I E]), ([P K R S,P B D G,P A B D,P R S T],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k E Q D,k B K D,k G J S,k G K D,k K G T,k B F S,k L D B,k B S L,k F L T,k G L T,k G Q K,k G T T,k E D L]),
  ([P L M T,P B D G,P A B D,N I K O],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k E Q D,k B K D,k B K J,k K G T,k B F S,k G K R,k F L T,k G L T,k E F F,k G T T,k A S M,k J A E,k I A A,k D L R]), ([N G J L,N D G J,N B D E,N I K O],[k A A D,k A A F,k A A G,k A A I,k J A E,k G J S,k D L R,k E L J,k A F M,k J A B,k J E B,k D K B,k B E O]),
  ([P E I O,P D E M,P B D G,P M R S,P R S T,P A B D,P I O Q,N G M Q,N E G J],[k A A A,k A A B,k A A D,k A A F,k A A I,k L I L,k J S I,k J S D,k B K D,k B K J,k G K A,k A M D,k B F S,k E T Q,k I E L,k G L B,k F M L,k B O I,k K L O,k E R B]), ([P I K R,P D I J,P A B D,N I K O,P B D G,P M R S,P R S T],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k E Q D,k B K D,k K G T,k K L G,k B F S,k B G S,k F M L,k B G B,k A E K,k I E L,k G O F,k I A A,k J K L,k D L R]),
  ([P O R S,P G J L,N L M T,P R S T],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k L D M,k B K D,k G J S,k E Q K,k B F S,k E T A,k K I Q,k G R F]), ([P F M R,P E I O,P R S T,P A B D,P B D G,N E G J,N L M R,N B D E,P K O R,P L O Q,P D E L,P M Q R],[k A A D,k A A F,k A A G,k A A I,k L I L,k B I T,k B J J,k G A G,k G J S,k K G S,k B J A,k A F T,k E G J,k E T I,k B G F,k F D M,k F M L,k G O F,k J I E,k A E M,k I E L,k B O A,k B F I,k I D B,k J K Q,k D K E,k D M O,k L L M,k L B I,k E S J]),
  ([N D G J,P B D G,P A B D,P R S T,P M Q R,N I K O,P D E G],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k A A Q,k L I L,k L L J,k L L K,k A F F,k B O L,k E Q D,k B F T,k B K D,k B K J,k F L O,k G A G,k G J S,k G K A,k K G T,k E Q B,k A B G,k B F S,k B K I,k G S A,k A F T,k E T Q,k B G S,k F E E,k L L L,k G L B,k B G R,k F I A,k F L J,k G L R,k G M D,k L L Q,k B O I,k F D E,k E T I,k E E M,k E R I,k E S F,k E R B,k L L O,k G M B,k D S I,k E K M,k E Q J,k I K A,k J A J,k D J S,k L L R,k K L K,k K L L,k K L O,k K L Q,k D R G,k J S D,k E D S,k E S J,k L B B]), ([P D E G,N I K O,P R S T,P A B D,N L M Q],[k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k L L I,k E Q E,k B F T,k B K J,k F L O,k G A G,k G J S,k G K A,k K G T,k F A K,k F E A,k L L J,k L L K,k B K I,k G S A,k A F T,k E T A,k E T Q,k B G S,k L L S,k F E E,k B G R,k A G L,k A Q G,k F E B,k G T T,k F D E,k F E G,k A E K,k F L R,k F M D,k J A I,k E T I,k K S E,k F M L,k L L O,k E R L,k E K M,k K L R,k J A J,k D J S,k J S E,k E S J,k L B I,k E D S,k K L Q,k E R I,k F M R,k L D M,k I G M,k E G G]),
  ([N F M R,P B D G,P A B D,N D E G,N Q R S,N K R S,P M Q R],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k A F J,k B J K,k E Q B,k E Q D,k B F T,k B K D,k B K J,k G G Q,k K G T,k K L G,k A A J,k K J M,k B F S,k B K I,k G R T,k B G S,k E F E,k E R L,k K L K,k F E E,k F K O,k B G R,k K L R,k E E D,k D T L,k K A G,k F A T,k D S Q,k I T M,k K M B,k F E R,k E D G,k I J B]), ([P A F J,P F M R,P R S T],[k A A B,k A A D,k A A F,k A A G,k A A I,k E Q D,k G J S,k K G T,k F L R,k I F R,k E T I,k F M L])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P L M R,N A F J,P A B D,N I K O,N D G J],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k E Q D,k B K D,k B K J,k B F S,k G K O,k G L R,k E F F,k J A E,k A S M,k D L R,k I A A]), ([N G J L,N E G I,P A B D,N I K O,N A F M,P G J M,N D G J,N D E G],[k A A D,k D T G,k J A E,k I F M,k D L R,k G S F]),
  ([P B D G,N L M T,N D E G,N I K O,P A B D,P R S T,P M Q R],[k A A A,k A A B,k A A D,k A A F,k A A I,k A F J,k L I L,k L L J,k E Q I,k B K D,k G G Q,k G J S,k G K A,k K G T,k A A J,k E Q B,k L M A,k B F S,k G R T,k E T Q,k B G S,k L M B,k B G B,k B G R,k G T T,k L M D,k E T I,k F L E,k F M L,k G O F,k G Q Q,k B B D,k I E L,k D T S,k E D O,k J O S,k J K O,k I E Q,k B L M,k L M E,k G M D,k J Q G,k L L Q,k E E M,k D O I,k E R I,k I A A,k G L L,k D L R,k D M F,k I T Q,k G T Q,k I F O]), ([N D G J,P G J L,P J K R,P A B D,N D E G,P R S T,N J L O,P K O R,P J O R,N B D G],[k A A B,k A A D,k A A E,k A A F,k A A G,k A A I,k A G M,k D L A,k E M A,k E Q D,k G J S,k B F R,k B Q M,k G L L,k G L R,k K L K,k D M F,k E T I,k F M L,k G I Q,k J A S,k J Q F,k D J L,k F B E,k I E K,k K F O,k J J K]),
  ([N B D E,N E M Q,P R S T,P G J L,P A B D,N G J K,P K O R,P D F M,P K Q R,P B I K,N D E G],[k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k D J K,k D J L,k D J O,k E Q D,k B K B,k G G Q,k G J S,k K G T,k G J D,k G J E,k J Q G,k D J G,k E T I,k L D B,k G D B,k G D O,k E M K,k J O Q,k K M A,k K M B,k L J A,k D I Q,k D R G,k E O O,k E S J,k I E E,k F I A,k J S M,k K A A,k F K M,k D F A,k J M Q,k I I Q]), ([P G J L,N L M T,P A B D,N D E G,P M Q R,N I K O,P R S T],[k A A A,k A A B,k A A D,k A A F,k A A I,k L I L,k L L Q,k L M F,k B O B,k E Q I,k B O L,k B K D,k G J S,k G K A,k E R I,k E R A,k B L O,k E S F,k B F S,k L D B,k E T Q,k B L M,k G L R,k G M B,k E Q B,k E T I,k L M G,k A R I,k F K A,k J B A,k J B G,k J B R,k A R F,k A D J,k B E D,k G E T,k G F T,k F E G,k B F Q,k B J K,k K L G,k K L K,k K L L,k K J M,k D S I,k D I B,k E Q O,k E R L,k J Q G,k L M I,k F A T,k F B I,k F B O,k I T K,k J A G,k K F T,k K E E,k D G A,k J J I,k J J J,k K J E,k A I A,k D M F,k E S J,k D M O,k L B B]),
  ([P D E M,N D E L,P K O R,N K O Q,P R S T,P A B D,P F K O,P E F J,P B D E,P M R S],[k A A B,k A A D,k A A F,k A A G,k A A I,k F B L,k F B O,k E Q D,k K G T,k K E D,k F K O,k K E A,k I A I,k E Q O,k D M O,k K F T,k J J J]), ([N E M R,N K O Q,N A E F,P A B D,N D E M,P K O R,P F K O],[k J J M,k K E D,k D M O,k I A I]),
  ([N K O Q,P K O R,N F M R,P A B D,P R S T,P B D E,N B D G],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k E O S,k E Q D,k G J S,k K G T,k K M A,k E G J,k E L J,k K M D,k F B G,k E T I,k E B A,k K A I,k K B S,k F A T,k F B I,k D S Q,k J A G,k F K O,k D K R,k K I R,k L M K,k J B F,k L M L,k D K G,k F L M,k A E I,k I E F,k I D A,k J K E,k D M O]), ([N G I O,P B D E,P A B D,N B E G,N B D G],[k A A B,k A A D,k A A G,k A A I,k D O E,k D K Q,k E Q D,k J Q A,k J A G,k B F E,k F B I,k B F D]),
  ([P D E L,P E M R,P A B D,P B D E],[k A A B,k A A D,k A A F,k A A G,k A A I,k F B J,k E Q D,k K G T,k B F K,k F L R,k K D S,k G T S,k A O A]), ([P K O Q,N E R T,P M Q S,N D E M,N L M T,N B D J,N I O Q,P F J K,P O Q R,N L M S],[k A A B,k A A D,k A A E,k A A F,k A A I,k G O K,k E Q G,k K G R,k B K J,k G J S,k D M F,k B F R,k B K I,k L B I,k L B K,k G L R,k E S L,k B K T,k K G J,k L D A,k J E S,k E M J]),
  ([P L M R,N D E M,N I K O,P M Q S,N L M T,P G I O,P R S T,P A B D,P B D E,P D I K],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k D A D,k L I L,k E Q I,k G G J,k K I G,k B K D,k B K J,k K G T,k E B G,k E O A,k E S T,k B F S,k G K O,k F L R,k G I A,k L M Q,k G L R,k D S J,k G T S,k E B D,k B K T,k A K I,k I T S,k K D J,k F B B,k D S Q,k I T M,k B A T,k F K R,k G T J,k G T L,k D F G,k I K L,k F K I,k J L L,k F B T,k F D A,k K F I,k K F K,k E S A,k K J M,k K J O,k K G G,k E S J,k L M R,k E M F,k E R F,k K F L,k L E A,k J D F,k E R O,k D G M,k K O F]), ([P E M R,P K O R,P G I O,P A B D,P R S T,P B D E,N B D G,P M Q R,N I K O,P M Q S,N L M T],[k A A D,k A A F,k A A G,k A A I,k L I L,k F B L,k L M Q,k G J S,k E B D,k J A G,k A G I,k D K T,k D L R,k K M Q,k L M S,k E T I,k K F O,k F B E,k I T M,k B A T,k G I Q,k B J I,k L M M,k K J O,k L B I,k E S J]),
  ([P J L Q,P D I K,P B D E,P A B D,P L Q R,N E M R],[k A A D,k A A F,k A A I,k K E I,k K G T,k I T S,k F M D,k G T S]), ([N D E L,P K O Q,N E M R,N Q R S,N G J L,P G I O,P B D E,P A B D,N I K O,N B D G],[k A A D,k A A F,k A A G,k A A I,k E B D,k G J S,k G K A,k J A G,k E T Q,k A G I,k D L R,k L O A,k K S F,k E S J,k L B I,k B F J,k B F L])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P K O Q,N E M R,N L M Q,P B D E,P A B D,N D E G,N Q R S,N G J L,N I K O,N B D G],[k A A D,k A A F,k A A G,k A A I,k F A K,k E M M,k A F D,k G J S,k G K A,k K G T,k B F Q,k L M O,k B S F,k L O B,k A M A,k F B I,k K A B,k B F D,k B M M,k B F E,k D Q B,k A O A,k B E D,k G T S,k K S M,k F L R,k E S J,k L B I]), ([P K O R,P B D E,P A B D,P R S T,N I K O,N L M Q,N L M T],[k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k L L T,k E Q E,k G J S,k G K A,k K G T,k F A K,k E G J,k E T F,k E T Q,k B G S,k L M F,k L M J,k B G R,k A F D,k L M O,k L M T,k L O D,k E E S,k L M M,k L O A,k B B G,k L M B,k G T S,k E A M,k K D J,k E T I,k F M L,k A E M,k I E K,k I D B,k J J M,k D M O]),
  ([P B D E,N L M T,P A B D,N I K O,P R S T,N L M Q],[k A A A,k A A D,k A A F,k A A G,k A A I,k L I L,k L L T,k L O E,k G J S,k K G T,k F A K,k B Q E,k E E T,k E O T,k E R I,k E T A,k E T B,k L D B,k L M J,k D B B,k L D M,k F M R,k G J O,k G R F,k D A O,k E Q B,k L A T,k E M S,k I G E,k B O S,k B I B,k I G M,k J R L,k E R L,k B I A,k G T S,k I T S,k J Q T,k F A T,k G I Q,k D S Q,k I T M,k K M B,k I G L,k G T J,k D M G,k J D F,k J J Q,k F B O,k K G A]), ([P O R S,P F J K,P D E F,P E F L,N L M T,P R S T],[k A A B,k A A D,k A A E,k A A F,k A A G,k A A I,k L D M,k B G O,k G J S,k E Q K,k E T A,k B I B,k G G M,k B I A,k J E F]),
  ([N D E J,N G I O,N A D E,P B G J,N B D E],[k A A A,k A A I,k G S T,k B K D,k D F A,k I I Q]), ([N L M T,N I K O,P R S T,P A B D,N L M Q],[k A A A,k A A B,k A A D,k A A F,k A A I,k L I L,k L L T,k L O F,k E Q E,k B K J,k G G Q,k G J S,k G K A,k K G T,k F A K,k D J K,k D J O,k B K I,k D J G,k L D B,k E T Q,k B G S,k L M J,k J O S,k G D B,k E Q B,k B G R,k B K T,k G D I,k J O Q,k B B D,k F I G,k G D E,k J B E,k J B I,k J D A,k K J D,k L O G,k E T I,k E R L,k E R I,k G D O,k G E T,k L J A,k K M A,k K M B,k B F Q,k E O O,k E S J,k D R G,k J S M,k K A A,k L O I,k J M Q,k F E M,k F K M,k A I E,k I E B,k I L Q,k G T K,k D F A]),
  ([P D E J,N D E G,P L M T,P A B D],[k A A B,k A A D,k A A F,k A A G,k A A I,k E Q D,k K G T,k G E M,k F L T,k J Q A,k G T S,k D J K]), ([N B D E,P L M T,N D E G],[k A A B,k A A D,k A A F,k A A G,k A A I,k D J K,k E Q D,k G G Q,k K G T,k J O S,k D J G,k B G S,k G D G,k B G R]),
  ([N I K O,P A B D,P R S T,N L M Q],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k L L T,k L O J,k E Q E,k B K D,k B K J,k G J S,k G K A,k K G T,k L L K,k L O K,k L O L,k B F S,k B K I,k G K R,k E T A,k E T Q,k B G S,k F L T,k G I D,k A F G,k G L T,k D S J,k E F F,k B G R,k L M O,k B K T,k A K I,k A S M,k I A A,k D L R,k I T S,k B F E,k K F M,k K F S,k K G I,k B F D,k F B E,k F B O,k F D A,k D S Q,k I T M,k B A T,k F K T,k G T J,k G T L,k D F G,k I K L,k F K J,k J L L,k J L M,k E R T,k K S E,k K S F,k G I Q,k E R L,k E S J,k K M B,k L B I,k D G M,k E M F,k L M M,k J D F,k E R I,k G J O]), ([N G J L,P A E F,N D E F,P A B D,P R S T,P I K O,N D E G],[k A A D,k A A F,k A A G,k A A I,k L I L,k D T G,k E M L,k G J S,k G J T,k G K J,k K G T,k K I M,k K R R,k K R T,k E S T,k E T A,k F A E,k B G S,k F L B,k G R F,k F M G,k G Q D,k G Q L,k J A R,k E T O,k E T M,k K R S,k E E F,k K Q K,k I F M,k F L I,k J J G,k K D F,k D M S,k I B O]),
  ([P G J L,N D J L,P G L M,N A F M,P O Q R,P A B D,N D E G,P L O R,N E F M,P L Q R],[k A A A,k A A D,k A A F,k A A G,k A A I,k E G B,k B K D,k K G S,k J Q G,k B F S,k G M B,k D M J,k E G F,k G T Q,k G M Q,k I F O,k D T O]), ([N D E F,N D E G,P R S T,P I K O,P A B D],[k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k E Q D,k G G Q,k G J S,k G J T,k G K A,k G K J,k K G T,k K I M,k K R T,k E S T,k E T A,k E T Q,k F A E,k B G S,k G R F,k F M G,k G I K,k G Q L,k E T O,k J A T,k K R S,k L O Q,k J A Q,k L O O,k D L B,k G R T]),
  ([N G J L,N D E M,P A B D,N E F R,N E F T,P R S T,N E G I,P I K O,N D E G],[k A A D,k A A F,k A A G,k A A I,k L I L,k D J K,k D T A,k D T G,k E M L,k G J S,k G J T,k G K A,k G K J,k K G T,k K I M,k K R R,k E S T,k E T A,k E T Q,k F A E,k B G S,k B J F,k G R F,k G L B,k F M G,k G Q D,k K D O,k G Q L,k L M B,k E T O,k E T M,k J D E,k K R S,k G T S,k K D K,k G R E,k I F M,k K B T,k E A M,k E S G,k G S F,k L B E,k D L S,k K F O,k K S Q,k J J O,k K D F,k D M S,k I B O]), ([P B D E,P A B D,P R S T,N E G I,P I K O],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k A A J,k L I L,k E I G,k E Q D,k B K J,k F L O,k G J S,k G J T,k G K A,k G K J,k K G S,k K I M,k K R T,k B F S,k G S A,k E S T,k E T A,k E T Q,k F A E,k B G I,k L O R,k G R F,k F M G,k G I K,k G O B,k F B B,k F B E,k E T O,k I E K,k D T Q,k G K T,k L O S,k I E Q,k B O G,k G L R,k J Q G,k L O Q,k E R A,k E T I,k D O L,k I F L,k K F O,k G M G,k J J L,k D G Q]),
  ([P B D G,N G M R,N O R S,P D I O,P D E I,N G L O,P A B D,N A F M,P G L M],[k I E L,k B M L,k J K M,k J D T,k E L A]), ([P G J L,P A B D,N B D E,N E G L,P I K O,P R S T],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k E J M,k E Q D,k B K D,k B K M,k G J S,k G J T,k G K A,k G K J,k K G S,k K I M,k B F S,k E S T,k E T A,k E T Q,k E O S,k F A E,k B G I,k G L R,k B J F,k G R F,k G M D,k F M G,k G F Q,k G L E,k E T I,k L M B,k E T O,k E E M,k E K A,k J B R,k G O F,k G M B,k I A A,k E Q J,k D M D,k G M Q,k J R A,k J R B,k D J R,k D K A,k L Q A,k J B M,k D L I,k I J A,k D Q L,k I F J,k D E J,k G T F])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P D F R,N E I K,P B E G,N D F J,P E I J,P F R S,P R S T,P A B D,P F R T],[k A A D,k A A F,k A A I,k F J S,k F Q S,k G F A,k I I S,k G R S,k D E J]), ([P A B D,N L M Q,P R S T],[k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k L O M,k E Q E,k B K J,k G J S,k G J T,k K G T,k G K J,k K I M,k K R T,k E S T,k E T A,k B S D,k B G S,k F A E,k G R F,k B O R,k F M G,k G F Q,k G I K,k G Q L,k E T O,k A O L,k J Q E,k K R S,k G K T,k L O T,k D J K,k J B J,k J B L,k L Q B,k B D K,k D O J,k E I O,k J O R,k G Q D,k D J R,k E F G,k E J O,k E K Q,k E S D,k E S E,k A M I,k B E J,k J A A,k K Q K,k K R E,k F E D,k I F G,k L Q D,k J L S,k J M F,k D Q T,k I K F,k I B K,k D E J]),
  ([P I K O,P L O R,P R S T,N G J L,N A F M,N A B D,P O Q R],[k A A B,k A A D,k A A E,k A A F,k A A G,k A A I,k B L B,k E M L,k B K J,k G A G,k G F A,k G J S,k K G T,k K I L,k K I M,k K R R,k K R T,k G K T,k D D B,k E S T,k B G S,k G I E,k G Q D,k F Q J,k G B F,k G Q L,k D S K,k E F G,k E K Q,k E S D,k J A K,k K R S,k A S M,k K Q K,k D D G,k I O F,k I O I,k J A A,k J A E,k E E F,k D D M,k I J D,k I L I,k F T E,k I E T,k K D F,k I K T,k A B I,k I O O,k D T F,k J O R,k D E J,k D F L,k A J A,k G R R,k F G S,k I S Q,k I S R,k E B E,k I B D]), ([P G L O,P L O R,N A B D,N G J L,N I K O,P O Q R],[k A A D,k A A F,k A A G,k A A I,k B O L,k B O M,k B F T,k G F A,k G J S,k K G S,k K G T,k B M D,k D D B,k E S T,k B G K,k G M Q,k K L S,k G M J,k B G J,k E M R,k E S D,k D J B,k E E S,k E K F,k F Q J,k G A R,k G I E,k J A E,k J O R,k J A J,k J A K,k D B Q,k D D G,k I J G,k F R M,k I J B,k I T Q,k A L R,k F S R,k K D F,k I B G,k I T M,k F I J,k F I R,k J Q R,k K Q K]),
  ([P G L M,P F M R,P R S T,P D G L,P B D G],[k A A D,k A A F,k A A I,k F R J,k I O I,k G J S,k G B K,k E T I]), ([N F M O,P D G L,P B D G,P R S T,N I K Q,N D E G,P O Q S,N E F M,N K O Q,P L O R,P K O R,P A D E,N A F M,P D I K,P J L O],[k A A D,k A A F,k A A G,k A A I,k E I F,k B S T,k B R R,k I G B,k J Q T,k B R D,k B F T,k B K J,k G J S,k K G T,k D A F,k I T S,k B K I,k E L J,k B G S,k B I B,k G A R,k G Q D,k G Q K,k K M E,k F R O,k I F E,k I D K,k B I A,k G S L,k L Q I,k B M Q,k E B A,k F G G,k D T T,k K B O,k I M B,k I F T,k G Q Q,k E D S,k E O K,k J Q Q,k G Q A,k D I F,k L E A,k E R O,k K Q A,k L A M,k F G S,k I S K]),
  ([P J L O,P B D G,N D E G,P R S T,P O Q R,P L O R,N A F M,P B D E,N G J L,N I K O,N G L O],[k A A D,k A A F,k A A G,k A A I,k B R R,k G R K,k B K J,k G J S,k G K A,k K G T,k E R I,k B K I,k E S T,k B I B,k G I E,k G Q D,k G Q K,k K I K,k K M E,k B I A,k B S F,k E E F,k E O L,k K S Q,k D J B,k E E S,k A R J,k I J B,k F S R,k I T M,k J O S,k F O E,k D F K,k L Q J,k G B F,k G R E,k K Q K,k A J S,k E R O,k F I R,k I B B,k I M B,k F G S,k E D S,k I S K,k K D B,k L A M,k D T L]), ([N K O Q,P F R S,P D G L,P R S T,N D E G,P B D G,N I K Q,N G J L,N E F R,N B F L,P F M O,N I K O],[k A A D,k A A F,k A A G,k A A I,k D J B,k E R F,k B K J,k G J S,k K G T,k I B B,k B K I,k E S T,k E T A,k F G S,k I M B,k G R E,k G R F,k I S K,k E D S,k E R O,k E R I,k K D B,k K T A,k D T L,k G Q K,k L A M]),
  ([P F R S,P D G L,P R S T,N D E G,P O Q R,N I O Q,P B D G,N G J L,N B F L,P F M O,N I K O,P B E F],[k A A D,k A A F,k A A G,k A A I,k L I L,k B O S,k F T E,k B O M,k E M L,k B F T,k B K J,k G J S,k G K B,k K G T,k E R L,k L Q L,k B S D,k B K I,k G M J,k L B I,k I M B,k D T K,k B R J,k G Q A,k E D R,k K D D,k G Q K,k K D A,k E E B,k L B O,k L D F,k E S L]), ([N F R S,N D G K,P K Q R,P B D E,N E F L,N D E G,N I K O,P M Q S,P O Q R,P F M O],[k A A B,k A A D,k A A F,k A A G,k A A I,k B O M,k E Q D,k B F T,k G J S,k J O S,k K G T,k B S D,k E S T,k D F K,k D T B,k E D R,k B J E,k K Q K,k G L E,k E R F,k E F K,k E S L,k G M J,k L B I,k A T A,k K R F,k D T K,k G Q A,k I T M,k F I S,k K D A,k K D D,k L D F,k E E B]),
  ([P F M O,P B D G,P O Q R,P E G L,N D E G,P R S T,N G J L,N I K O,P B D E,P M Q S,P D G J,P L O Q],[k A A D,k A A F,k A A G,k A A I,k D A G,k B I O,k E M L,k B K J,k G J S,k K G T,k G B D,k G I I,k G R A,k B K I,k E S T,k B G S,k B A L,k J O S,k E R I,k I M B,k G B F,k I J B,k D T B,k B S R,k I O F,k G L E,k L Q O,k F T E,k L Q M,k E E E,k K D E,k E T I,k L B I,k G Q Q,k E D S,k K T G]), ([N J M R,P G K O,P A D G,P D G J,P L O R,P R S T,N D E G,N I K O,N G J M,P K Q R],[k A A B,k A A D,k A A F,k A A G,k A A I,k B K L,k K T G,k K T I,k E Q D,k K G T,k K I G,k E R I,k D T L,k G R A,k L D M,k J Q L,k G I D,k F K T,k G T M]),
  ([P L M R,P A D G,P R S T,P D G J,P F R S,P G L M,P E G L],[k A A B,k A A D,k A A F,k A A G,k A A I,k K D E,k E Q D,k K G T,k F L I,k G I A,k G T M]), ([N D G L,P F R S,P L O R,P R S T,N D E G,N I K O,P O Q R,P D G J,N A F M,N G L O],[k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k D G G,k D T O,k E E E,k E Q D,k B K J,k G J S,k K G T,k I F G,k L Q S,k B K I,k B G S,k E T I,k L B I,k A R Q,k G Q Q,k B Q A,k E D S,k E R L,k L Q R]),
  ([P E F R,P G K O,P L O R,P R S T,N I K O,P M R S,P B D G,P D G J,N F M O,P F R S,P B D E],[k A A B,k A A D,k A A F,k A A G,k A A I,k F L I,k F T E,k E Q D,k B F T,k K G T,k D G S,k I J B,k G I Q,k G I D,k K L Q,k L D M,k E R I]), ([P E F J,P G K O,N I K O,N G J L,P L O R,P R S T,N E F R],[k A A D,k A A F,k A A G,k A A I,k B A Q,k E M L,k B F T,k K G T,k K K O,k G I D,k E R I,k L D M])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P O R S,P G K O,N D E G,N L M R,P K Q R,P B E F,P D G L,P B D G,P L O R,P R S T],[k A A F,k A A G,k A A I,k G R A,k L D M,k B F T,k F R L,k K I I,k L A B,k F S Q,k D T L,k J Q L]), ([P G K O,N L M R,P D G L,P B D G,P R S T,N I K O,N D E G,P K Q R,P L O R,P D G J,N G J L,N F M O,P F R S,P B D E],[k A A D,k A A F,k A A I,k B F T,k G J S,k E T I,k L R A,k L R B,k I J B,k L R D,k E R I,k K L Q,k L A A,k L Q I]),
  ([P K O R,N K O Q,N F M R,N A F M,N D E G,N E F J],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k E O S,k E Q D,k K G T,k K M A,k I F R,k D S Q,k J O Q,k D F K,k I A L,k I F B,k E B A,k K A I]), ([N L M R,P D G L,P B D G,P L O R,P R S T,N I K O,N A F M,P L O Q,P O Q R,N D E G,P D G J,N G J L,N F M O,P F R S,P B D E],[k A A D,k A A E,k A A F,k A A I,k F R M,k L I L,k E M O,k B L B,k B K J,k G G Q,k G J S,k K G T,k L Q K,k B K I,k E T I,k L B I,k B G S,k E M T,k B Q A,k E M F,k B G R,k E R L,k A E M,k L R E,k E D S,k I L R,k I M B,k A B Q,k A J S,k G B D,k I E S,k A B K,k G B K,k D E D,k F S K,k L R F,k E O E,k D A J,k L D M,k G B E,k F S Q,k G A O,k J O S,k J Q M,k D E S,k D F K,k K L D,k G S L,k E A J]),
  ([N G K O,N I O Q,N M R T,N D G K,N M R S,N E F R,P K Q R,N D E G],[k A A D,k A A F,k A A G,k A A I,k E D S,k D T K,k G J T,k K D D,k B S D,k E E B,k E D R,k K D A,k L B R,k L D F,k E S L]), ([P F R S,P B D G,N L M Q,N D E G,P R S T,N A F M,P O Q R,P L O R,N G J L],[k A A D,k A A F,k A A G,k A A I,k A F J,k L I L,k L Q E,k E M M,k B F T,k B K J,k G J S,k K G T,k L Q F,k B K I,k E S T,k E T F,k B G S,k L Q G,k B G R,k D T O,k L Q K,k E D J,k E M R,k L Q T,k L Q Q,k L R G,k B R J,k F R J,k G A L,k G I A,k G O T,k G Q A,k K M D,k G Q K,k K S L,k I J B,k E R L,k F S M,k F T E,k J O S,k B B I,k K D J,k D F K,k D T B,k E A L,k G L E,k G S L,k F G B,k F G S,k I M B,k I S K,k L R I,k G M J,k J Q Q,k E R F,k D T L,k L E A,k L A M,k E R O]),
  ([P L M R,P G K O,N D E G,N F L O,N F R S,N I K Q,P B D G,P D G J,P O Q S],[k A A B,k A A D,k A A F,k A A G,k A A I,k E Q D,k B F T,k G J S,k K G T,k K I I,k E S T,k G I A,k G Q A,k I J B,k L E A,k F S M,k E R O,k J Q L,k K Q A,k D T L]), ([P G K O,P D G J,P B D G,P L O R,P R S T,N I K O,N D E G,N F R S,P L O Q,P O Q R],[k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k B K L,k E Q D,k B F T,k G J S,k K G T,k G L E,k K I G,k G M J,k B O S,k E R F,k E R L,k K Q J,k L R K,k E T I,k B J O,k B J Q,k K L Q,k K L R,k E R I,k D T L,k L D M,k J Q L,k G I D,k F S Q,k I J B]),
  ([N L M R,P B D G,N D E G,N F R S,P L O R,P R S T,N I K O,N A F M,P L O Q,N G K O,P O Q R],[k A A A,k A A B,k A A D,k A A F,k A A I,k L I L,k E Q F,k B K J,k G G Q,k G J S,k K G T,k B K I,k E T I,k L B I,k B G S,k G Q D,k B J O,k B M J,k E D S,k E O D,k E O S,k B G R,k E Q L,k B J Q,k E O F,k I L R,k I M B,k K O K,k A E M,k I E S,k A B Q,k A B K,k D E D,k F S K,k L R F,k E O E,k D A J,k L D M,k G B E,k F S Q,k G A O,k J O S,k J Q M,k D E S,k D F K,k K L D,k G S L,k E A J]), ([N K O Q,P A D E,N F R S,P L M R,N I K Q,N E F L,P B D G,P L O Q,N G K O,N I K O],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k E D S,k E O B,k E O D,k E O S,k E I A,k E Q D,k B K J,k K G T,k K Q J,k B K I,k G A L,k G Q D,k J Q M,k I M B,k I J M,k F G B,k F T T,k G S L,k E A L]),
  ([P B F L,P L M R,N J L O,N E F M,P J O Q,P A D E,P B E F,P M Q S,P Q S T],[k A A B,k A A D,k A A F,k A A G,k A A I,k E Q D,k K G T,k B G S,k G A L,k B G R,k A J S,k F G B,k G B J,k A B E,k G S L,k J R T,k E A L,k D E O,k F T T]), ([P B D G,N D E G,N A F M,P O Q R,P R S T,P L O R,N L M Q,N G J L],[k A A D,k A A F,k A A I,k A F J,k L Q E,k E M M,k L R J,k B K J,k G J S,k K G T,k L Q F,k B K I,k E T F,k B G S,k K Q D,k L Q G,k B G R,k K Q I,k L Q K,k A E M,k D R K,k E D J,k E M R,k E M T,k A G J,k L R L,k D T K,k L R M,k I D I,k B R J,k B T T,k D A A,k F S D,k G I A,k G Q A,k K M D,k B R G,k D A J,k A T S,k I J B,k F R D,k E O E,k F S M,k K S I,k B S R,k J O S,k D F K,k D G T,k L R O,k G L E,k L B K,k E F K,k E G I,k E S L,k A T A,k I T M,k F I J,k L R Q,k I M B,k L R I,k F I S,k K R B,k K R F,k L D A,k J R Q,k E E B]),
  ([P D G I,N I K O,P L O R,P R S T,P O Q R,P B D F],[k A A B,k A A D,k A A F,k A A G,k A A I,k E Q D,k J A K,k J A O,k K G T,k A T Q,k B G S,k F Q B,k A T O,k B G R,k I T I,k A O R,k F Q E,k F Q G,k L J A,k L D M,k E R I]), ([P O R S,P E G J,P D E G,N A B D,P E I O,P B D J,P L O R,P R S T],[k A A B,k A A D,k A A F,k A A G,k A A I,k G R K,k L D M,k E Q D,k K G T,k F S E,k G A O,k J E D,k I J G,k D B Q]),
  ([N L M R,P D E G,P O Q R,P R S T,N I K O,N A B D,P L O R,N G J L,N A F L],[k A A D,k A A F,k A A I,k E M O,k D I M,k B K J,k G F A,k G J S,k K G T,k B K I,k D D B,k E T I,k L B I,k F Q B,k L R S,k B Q A,k D S E,k E K F,k D D G,k B O T,k I L L,k I D J,k J O R,k A G J,k D I J,k L R T,k E R I,k L K B,k E J E,k I T F,k J A I,k L J A,k A O T]), ([N G K O,N I K Q,N A B D,P O Q R,N A F M,P L M R,P D E G,P B D G,N G J L,N L R S],[k A A D,k A A F,k A A G,k A A I,k B O O,k E M L,k B K J,k G A G,k G J T,k G K B,k K G T,k B K I,k A F T,k B S D,k B G S,k G A L,k G Q A,k B G R,k F Q E,k J A I,k B E A,k D I E,k E J E,k B S F,k L B O,k G Q D,k E J R,k D R K,k E I O,k F R Q,k A G J,k G S Q,k I J G,k F S D,k F G B,k D B Q,k D B T,k J A J,k J E D,k E K E,k E K L,k E K T,k G K G,k G L E,k L D F,k A Q O,k E L Q,k D D O,k J G A,k I M D])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P L O R,N G J L,P O Q R,N A F M,P R S T,N L M Q],[k A A D,k A A F,k A A G,k A A I,k E M M,k L Q E,k B F T,k G F A,k G J S,k K G T,k L Q F,k D D B,k E T B,k B G S,k L R S,k B G R,k D D G,k A E M,k L R R,k L S A,k B R J,k F Q E,k G A L,k G O T,k G Q K,k D A O,k E R I,k B S R,k G K L,k L S B,k G M J,k E K F,k J A J,k J O R,k D B Q,k I J G]), ([N G J L,P O Q R,P R S T,N A F M,N L M Q],[k A A D,k A A F,k A A G,k A A I,k L I L,k L Q E,k L S D,k B K J,k G F A,k G J S,k G J T,k K G T,k E M S,k B K I,k D D B,k E T A,k E T O,k L B J,k B I B,k K I K,k G B T,k G J O,k G R F,k B I A,k G Q S,k I R A,k J R L,k K I M,k I Q K,k B Q A,k D J B,k E E S,k E K F,k J A K,k E R L,k I B R,k J A E,k J A J,k J O R,k D D G,k I G A,k D B Q,k I J B,k K T K,k I J G,k I Q O,k D T L,k I T M,k J O S,k D F K,k I F B,k J Q Q,k J Q T,k E D S,k I T S,k I M B,k G S L,k I E S]),
  ([N G K O,N A G J,N K O Q],[k A A A,k D I T,k E O S,k A E Q,k B L F,k I G D]), ([P K O R,N D E G,P R S T,P G J L,P G K O,P J K O],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k E Q D,k B F T,k B K D,k G J S,k K L Q,k B F S,k G L L,k G L R,k D T F,k E T I,k J Q G,k G I Q]),
  ([N D E G,P G J L,P R S T,N A B D,P O Q R,P G K O],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k E Q D,k B F T,k B K D,k G F A,k G J S,k G J T,k G K A,k K G S,k B L O,k G M J,k B F S,k D D B,k E S T,k E T Q,k B L M,k E O S,k G L T,k G M D,k L S G,k L L Q,k E E M,k E R I,k E T O,k K I L,k K I M,k G M B,k F Q J,k G B F,k G I K,k E Q J,k J A K,k J Q G,k G M Q,k D D G,k D T O,k I O I,k I O Q,k J D Q,k I J F,k D D M]), ([N K O R,P G J L,N A B D,P R S T,N A F M,P O Q R],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k B S S,k B K E,k E Q D,k B K D,k G F A,k G J S,k G J T,k G K A,k K G S,k K G T,k B L O,k I F S,k B F S,k D D B,k E S T,k E T Q,k B G S,k B L M,k L S F,k B G D,k G L R,k G L T,k G M D,k B K K,k L S I,k E T I,k L L Q,k E K A,k G L E,k G O F,k E L L,k E R I,k E T O,k K I L,k K I M,k G K T,k G M B,k F Q J,k F Q M,k G B F,k B O G,k E Q J,k J A K,k J B L,k A J M,k I Q B,k E R A,k G M Q,k D D G,k J R A,k I O I,k J D O,k J D Q,k D B S,k D D M,k I J I,k I O B,k D F L,k E A F,k K B B,k K B A,k E F L,k I Q D,k I Q F,k I O S,k I F A,k E A L,k G S S]),
  ([P O Q R,N A F M,P R S T,N L M Q],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k L Q E,k L S E,k E Q E,k B F T,k B K D,k G F A,k G J S,k G K B,k L S J,k B L O,k I F S,k B F S,k D D B,k E L J,k B S G,k G K K,k B G D,k G L R,k K I F,k L R S,k E T I,k L B I,k D D G,k G O F,k E K F,k E O S,k L S F,k F R B,k G L L,k K L Q,k L S G,k I T J,k G B K,k D B Q,k A J S,k I O B,k I M A,k K B D,k E B A]), ([P B D E,N G M R,N A B D,N K R S,N I K O,P I O Q,N G M Q,P E I J,P D E G,N B F M],[k A A B,k A A D,k A A F,k A A G,k A A I,k I O B,k E Q D,k K G T,k J S I,k B G S,k I O T,k B G R,k I J I,k A J S,k A M L,k E A B,k A M K,k K A T,k D D O,k E F E,k I M D]),
  ([P G J L,P D E G,N I K O,P E O Q,N D F L,N K R S,P I O Q,N A B D,P M Q R,P F M R,P R S T],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k E B O,k E Q D,k B K D,k G J S,k G K A,k K G S,k B F S,k E T Q,k B G F,k G L R,k G M D,k E T I,k E K A,k G B K,k G O F,k B O A,k L S L,k D B Q,k D B T,k J A J,k J G E,k D I G,k I O L,k G S I]), ([N B F M,P F R S,P R S T,P D L M,P A E I,N A B D,P K O R,P G K O,P B D G,P D G J],[k A A B,k A A D,k A A F,k A A G,k A A I,k I O F,k E Q D,k B F T,k B K J,k G J S,k K G T,k K T G,k K I I,k B G S,k A J S,k G Q Q,k E T I,k G K O,k E K O,k I A Q,k I B A,k I S L,k F G S]),
  ([N B D E,N B F J,N D G L,P R S T,P F M Q,P K O R,P G K O,N I K O,P E O Q,N L M Q,N D F L,N G J L],[k A A D,k A A F,k A A G,k A A I,k L I L,k L O M,k L L L,k B F T,k B K J,k G J S,k F A K,k D B Q,k D B T,k D D K,k K L Q,k J A J,k J G J,k D I G,k E K I,k K O T,k L S O,k F G K,k G B K,k G S M,k E T I,k I B M,k G K O,k E K O]), ([P D E G,P G K O,N A F M,P R S T,N L M Q],[k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k L Q E,k L S K,k E Q E,k B F T,k B K J,k B K K,k G F A,k G J S,k G J T,k G K A,k K G T,k F A K,k D B E,k E L M,k E S J,k F A E,k K I I,k D D B,k E G J,k E L J,k B S D,k E T Q,k B G S,k D B B,k K J E,k K J O,k K S M,k G K J,k G L B,k F Q K,k B J K,k F Q O,k E R I,k J A K,k J B L,k B M K,k D D G,k G M O,k L Q I,k L S M,k B D K,k K S F,k G A S,k L S Q,k I J G,k J O R,k B E Q,k D Q G,k E A B,k E K E,k B E O,k A F K,k I J I,k B E J,k E K O,k G K O,k E T I,k G B K,k G Q Q,k A J S,k I O K,k I Q A,k E J A,k I M A,k J G B,k D F R,k D D T,k G S B,k I L J,k I E T]),
  ([N G J L,P F R S,P L O R,P R S T,N E F L,N A B D,N A F M,P E J M,N I K O,P G J M,N B F M,N D G J,N D E G],[k A A D,k A A F,k A A G,k A A I,k E D J,k D T G,k J A E,k G J S,k G K A,k J O S,k K G T,k I O O,k A T A,k E E S,k E G J,k K M M,k D E G,k A S T,k B S F,k I E R,k D D T,k I K O,k I L D,k F F A,k J T L]), ([N D I K,P E G M,N A F M,N B E J,P D I J,N E G J,N I K O],[k D G I,k D L R,k G S K,k I J F,k I E Q]),
  ([P M R S,N B F M,N D G L,N A B D,N D E G,N A F M,N I K O,P I O Q,P L O R,P R S T,P B D G,P K O R,P G K O,P F M S],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k A L R,k D B O,k L I L,k B K L,k B J O,k E E E,k E Q D,k B F T,k B K D,k G K A,k K G S,k K G T,k E B D,k G L E,k K I G,k K L Q,k B F S,k E T Q,k B G I,k B G S,k D A I,k A J S,k G I Q,k G O F,k G Q Q,k B A T,k D T S,k K T G,k J O S,k B D O,k I O F,k D F K,k I O D,k L S S,k G M A,k J Q G,k E A L,k E E L,k I O S,k L S T,k I M D,k I T M,k I T Q,k D D O,k F I R,k J F O,k K D G]), ([P D I K,P L M R,P R S T,P I O Q,P G I O,P G L M,P M Q S,P B D G,N B F M,N D E G],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k I T Q,k E Q D,k K I G,k B K D,k K G T,k K D E,k B R J,k B F S,k B G Q,k G I A,k B R G,k G L R,k J A E,k F R D,k I J B,k K S J,k F T E,k K Q I])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N B F M,P G L M,P R S T,P G K O,N I K O,P I O Q,P M Q S,P B D G,N D E G,N A B D,N A F M,P L O R,P K O R,P F M S],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k B K L,k I O I,k E Q D,k B F T,k B K D,k B K J,k G J S,k K G T,k K I G,k A L R,k L T A,k B F S,k I F R,k A J S,k E B D,k E T I,k G I A,k G K O,k G L R,k L T B,k E F F,k D T G,k D D M,k D G I,k E F A,k A S M,k I A T,k K O T,k G T O,k F G S,k F L I,k I S O,k K D E,k I A S,k I K T,k I A B]), ([P G K O,N A F M,P R S T,N L M Q],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k L Q E,k L S K,k L S R,k E Q E,k B F T,k B K D,k B K J,k B K K,k G F A,k G J S,k G K A,k K G T,k F A K,k D B E,k E S J,k F A E,k F A M,k B F S,k D D B,k E T F,k E T Q,k D B B,k G L G,k K J E,k K J O,k K S M,k G K J,k D A E,k F Q K,k B J K,k B J L,k E R I,k J A K,k D D G,k L T D,k F G K,k G B J,k G B K,k D B F,k E T I,k E R K,k G A L,k G I A,k G K O,k G L R,k K O T,k E F F,k A S M,k G S O,k D G I,k I T Q,k J A E,k K D E,k I J B,k F T E]),
  ([P L M R,P B D G,P I O Q,P R S T,N L M Q,N G L O,N A B F,P D G J],[k A A B,k A A D,k A A F,k A A I,k E Q E,k F Q T,k K G T,k G A L,k G S M,k D G A,k D G G,k K S M,k F R J]), ([P B D G,N D E G,N A F M,P D G J,P B F M,P R S T,N L M Q],[k A A B,k A A D,k A A F,k A A I,k A B S,k L I L,k L S K,k L T E,k E Q E,k B K J,k F L O,k F Q T,k G G Q,k G J S,k G J T,k K G T,k A D A,k F A K,k E S J,k D T K,k B K I,k B M D,k B G S,k A B M,k L T F,k A J L,k B G R,k E T I,k A K K,k A E M,k G B K,k A D E,k I D I,k B J K,k K J O,k D F A,k D G A,k D G T,k I L T,k J O S,k A B K,k I D S,k D E D,k G T M,k F S K]),
  ([N D E G,P D G J,N A F M,P B F M,P R S T,N L M Q],[k A A B,k A A D,k A A F,k A A I,k L I L,k L Q E,k L S K,k L T E,k L T G,k E Q E,k G G Q,k K G T,k D B O,k E O O,k D T K,k D D G,k D D L,k B G S,k B B Q,k J A G,k J A K,k J G K,k B G R,k F O S,k A O B,k A O R,k A L F,k A D O,k J O S,k A D L,k F M T,k D F J]), ([P D F L,N E G I,N G J L,P I O Q,P L O Q,N A F M,P L Q R,P B D F],[k A A D,k A A F,k A A G,k A A I,k F Q K,k E M L,k K G T,k K J E,k B G S,k F Q B,k K J K,k D G T,k B G R,k E I O,k I F F,k G T E]),
  ([N G J L,P B F M,P R S T,N L M Q,N A F M,P D I K],[k A A D,k A A F,k A A I,k L I L,k E M M,k L Q E,k A B S,k L S E,k L T E,k J A E,k B K J,k G A G,k G F A,k G J S,k G J T,k G K A,k K G T,k F A K,k A D A,k E S J,k F A M,k L T I,k B K I,k D D B,k B M D,k E T Q,k G D S,k G R R,k D A E,k L T J,k J A I,k J A K,k B E A,k D I E,k D D G,k L T F,k E T I,k G B K,k B J K,k K L G,k K M E,k K J O,k E I O,k B B T,k G S Q,k D F M,k G A O,k J A J,k L D B,k E K M]), ([P B F M,P D I K,N A F M,N L M Q,P R S T],[k A A A,k A A B,k A A D,k A A F,k A A I,k A B S,k L I L,k L Q E,k L S K,k L T K,k E Q E,k B K D,k F L O,k G A G,k G F A,k G G Q,k G J S,k K G T,k A D A,k F A K,k D B E,k E S J,k E S R,k F A E,k I D T,k B F S,k D D B,k A B M,k D B B,k G J R,k G L R,k G L T,k K I F,k F Q B,k E R A,k E T I,k L D B,k G B K,k E Q B,k B J K,k K L G,k K L L,k K L M,k K L K,k A E O,k K J O,k D J F,k E K M,k E Q O,k D F E,k D I Q,k D I O,k I B B,k I M T,k K K B,k G B E,k A B L,k I T G,k B J B,k D E D,k F S K,k D G R,k J O Q,k I D S,k D T B,k J R O,k G R R,k D F M]),
  ([P M R S,P F M R,P E O Q,N I K O,P I O Q,N A B D,P M Q R,P R S T,P D I K,P G L Q,N B F M,P B D K,P D K M,P F M S],[k A A B,k A A D,k A A F,k A A G,k A A I,k G F T,k G I Q,k L I L,k A I D,k B J O,k A S R,k E Q D,k B F T,k B K J,k G K A,k K G T,k D D E,k I M I,k F S J,k A S Q,k G R J,k B K I,k E T Q,k B G S,k F Q S,k F T E,k A I B,k B I T,k B M S,k J O B,k G Q Q,k K D G,k A Q D,k B M E,k A G S,k K T J,k I T Q,k G M O,k I O F,k L S M,k J A E]), ([P D I K,N A F M,N L M Q,P R S T],[k A A A,k A A B,k A A D,k A A F,k A A I,k L I L,k L Q E,k L S K,k L T E,k L T L,k E Q E,k B K D,k B K J,k G F A,k G J S,k G J T,k G K A,k K G S,k K G T,k F A K,k E L M,k E S J,k F A E,k B F S,k B K I,k D D B,k E T F,k B M D,k B S E,k E T Q,k B G S,k I O T,k G K J,k F Q B,k G L B,k B G R,k B O I,k A J S,k I O E,k E R B,k I M D,k J A K,k D D O,k D D G,k J F E,k J G I,k J G L,k I M B,k B I K,k A S A,k D G E,k B I J,k A Q O,k A R T,k A S E,k K J O,k K S M,k D D T,k D E B,k B J I,k B J L,k I F J,k J F O,k B M S,k L T M,k G O A,k E T I,k E Q O,k G L R,k I S L,k B R G,k J A E,k F K B,k G S M,k K S J,k F G S,k K Q I]),
  ([P G I O,P D G J,N G J L,N B F J,P E O Q,N L M Q,P B D L,P L M R,N G L O,P A B F,P R S T,N I K O,P A D G,P I O S,P I O Q],[k A A B,k A A D,k A A F,k A A G,k B K R,k L Q E,k K S M,k K O S,k G K O,k F G S,k L Q S,k E K O,k I S L,k D T O,k B E K,k J G J,k D B T,k I J G,k I J I,k J O R,k E A B]), ([P B D E,P D E G,N G J L,N B F J,P E I J,N I K O],[k A A D,k I J G,k I J I,k J O R,k E A B]),
  ([P D G J,P A B F,P R S T,P B D L,P L M R,P E O Q,N D I K,N L M Q,N G J L,N B F J,N I K O,N E G I,N G L O,P A D G,P I O Q],[k A A B,k A A D,k A A F,k A A G,k A A I,k L Q E,k E M M,k A T A,k E F A,k B O M,k B K J,k G J S,k K G T,k B R J,k B S D,k G K O,k E T F,k B G S,k G Q A,k B R G,k E E Q,k E K O,k F K B,k G K G,k B E K,k L D E,k E F O,k L T Q,k D T B,k L T R,k D B T,k J G A,k J G J,k K S I,k I S L,k K Q I,k F G S]), ([P L M R,N G J L,N G L O,P R S T,N I K O,P B D L,P E O Q,N D I K,N L M Q,P A D G,P I O Q,N B F M],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k D G I,k E F A,k E M M,k L O M,k A S I,k B K J,k G K D,k K G T,k D D R,k G K O,k B S I,k B G S,k G A L,k G I A,k F S D,k E F F,k E K O,k B G R,k A S K,k B E K,k G S O,k G T O,k F K R,k J O S,k L T S,k A R E,k E D J,k L L L,k E E E,k K Q E,k L T R,k F L I,k D T O,k K D E]),
  ([N D G J,N D E G,P R S T,N G J L,N A B D,N A F M,N I K O,N B F M,P L O R,P M R S,P E G M,P L O S],[k A A D,k A A F,k A A G,k A A I,k A L J,k A R J,k E D I,k E D J,k K G T,k A L R,k B G S,k K M E,k K Q E,k E B D,k G Q Q,k G I Q,k E A R,k E D O,k B A T,k L S S]), ([N D E G,N G J L,P R S T,N D I K,P I O R,N A F M,P A D G,N A B D,N I K O,N B F M,P L O R,P M R S,N G M O],[k A A D,k A A F,k A A G,k A A I,k A T A,k E F A,k D T Q,k B O M,k E M L,k G J S,k G K D,k K G T,k A S T,k B S D,k E G J,k B S I,k B G S,k D D T,k E E Q,k M A A,k B G R,k G Q Q,k I L J,k I Q A,k I F G,k K T D,k K T E,k E F E,k D F A,k D T B,k L D B,k J O S,k G I D,k F K T,k G T K])
]
private def rs13 : List (List Lit × List Cid) := [
  ([N G J M,P D E G,P E O Q,N D I K,N B F J,N A B D,N J M Q,N J M R],[k A A I,k E I T,k K S I,k I J G,k J G A,k D B T]), ([N G J L,N B F M,N A F M,P R S T,N L M Q],[k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k E M M,k L Q E,k L S E,k L T E,k L T O,k B K J,k G J S,k G J T,k G K A,k K G T,k D B E,k E L M,k E S J,k F A E,k F A M,k A Q K,k E G J,k E L J,k B M D,k B S D,k E T Q,k B G S,k I O T,k D B B,k G K J,k A S A,k D G E,k B M M,k E E Q,k D A E,k G L B,k A T A,k A R T,k A S E,k I Q A,k B O I,k E F L,k D D T,k D E B,k E R B,k I L J,k L T T,k E T I,k G Q Q,k M A B,k B R T,k A D I,k J D L,k M A D,k B D T,k I E T,k I F G,k I F M,k J A B,k J O R,k D F R,k E A B,k G S B]),
  ([N B F M,N A F M,P R S T,N L M Q],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A I,k L I L,k L Q E,k L S K,k L T E,k L T O,k M A E,k E Q E,k B K D,k G J S,k G K A,k F A K,k E L M,k E S J,k F A E,k F A M,k A S I,k B L A,k B L O,k B F S,k E T Q,k G K J,k D D R,k B G D,k G L R,k G L T,k G M A,k K I F,k G M D,k D G I,k I O L,k E T I,k L D B,k E E L,k E J T,k A E M,k J G E,k G O F,k E F E,k D B T,k B O A,k K L G,k L S L,k G I Q,k D T K,k J Q G,k I D I,k G T R]), ([P G J L,N D I K,P B F M,P R S T],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k E Q D,k B K D,k G J S,k B F S,k G L R,k G L T,k E T I,k L D B,k G B K,k E F E,k K L G]),
  ([P J L Q,P A D I,N A B F,P B F M,P R S T,P B D J],[k A A D,k A A F,k A A G,k A A I,k L I L,k B K J,k G J S,k G K A,k K G T,k E T Q,k F S F,k G A S,k K M F,k G S O,k G B K,k A S K,k E T I,k E F F,k G K O]), ([N A F M,N L M Q,P R S T],[k A A A,k A A B,k A A D,k A A F,k A A I,k L I L,k L Q E,k L S K,k L T E,k L T O,k M A F,k E Q E,k G J S,k G J T,k K G T,k E S J,k F A E,k A Q K,k A S I,k A B S,k M A G,k B M D,k B G S,k G K J,k D D J,k D G E,k D D R,k A D A,k D G I,k M A I,k E D K,k G S M,k I D R,k L T F,k G A O,k E T I,k L D B,k G B A,k E F E,k K T D]),
  ([N D I K,P D G J,N J M R,N A B D,N F M R,P R S T,N L M R],[k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k E Q F,k A Q K,k G J S,k G K A,k K G T,k K L G,k A Q L,k D D J,k E T A,k E T Q,k B G S,k D G K,k E F E,k F R B,k B J F,k B T Q,k K M F,k B G R,k A D S,k L D B,k K I M,k B S A,k K S E,k B R O,k G A O,k G I D,k E E S,k A T D,k B R M,k G T M,k L B I,k E F Q,k F K D,k F K T,k E L M,k K L J,k J O S,k M A D,k D T D]), ([P L M T,N B F J,N F M R,N L M R,N Q R S,N F M Q,N D E G,P D I K,P D G J,N A B D],[k A A B,k A A D,k A A F,k A A G,k A A I,k L O L,k E Q F,k A S R,k G G K,k B F T,k G F A,k G K A,k K G T,k K J M,k G G E,k A S Q,k E O A,k E S T,k D D B,k E T Q,k B G S,k G I D,k K Q Q,k E R L,k B J E,k K M F,k B G R,k K L R,k D R L,k F Q G,k D T L,k J A K,k D D G,k A G J,k I J B,k F S E,k F S Q,k A T G,k I T M,k J O S,k F O G,k D F K,k D T B,k J Q Q,k K J O,k E S J,k L B I,k E D S,k E F S,k I J Q,k I M B,k J Q S,k K M B,k F G E,k E A J,k G S L]),
  ([P O R S,P D G K,N B F J,P B G J,N D E G,P B E F,P B F L,P F J K,N L M T,P R S T],[k A A B,k A A D,k A A E,k A A F,k A A G,k A A I,k A J I,k A J J,k D B I,k L D M,k L E D,k L L Q,k B K J,k G J S,k G K A,k D B G,k B T K,k E Q K,k D B B,k B L B,k B K I,k E T A,k L D B,k E T Q,k L B S,k E T I,k A K M,k B I B,k I Q G,k F M R,k G B T,k G R F,k E M K,k B T O,k B T A,k A K L,k B I A,k A J Q,k K I M,k L Q E,k A J T,k I G G,k I Q O,k G B K,k B Q A,k D B O,k G B L,k I T L,k J O S,k E R L,k I Q J,k D F K,k K M B,k K A K,k G S L,k E A J]), ([P D G K,P B D G,P M R S,P R S T,P B D E,P B L M,N D E G,N F M Q,N F M R,N B F J,P B G J,N L M T,P D G J,N G J K],[k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k G B R,k I J Q,k E Q I,k A Q K,k B K J,k F Q T,k G J S,k K G T,k B K I,k E S T,k L D B,k B G S,k K K D,k I L R,k I M B,k B J E,k E M K,k B G R,k L T O,k A J E,k K I M,k G A F,k K D T,k I J B,k M A M,k E R I,k K M A,k E M F,k L B I,k E S J,k K J O,k D G A,k D T B,k A D K,k G S M,k J O S,k J Q A,k A B R,k F E R,k F J B,k F I F,k G S J,k E A I,k I S T]),
  ([P I O Q,P B D G,P D G J,N B M R,P M R S,P R S T,N F M R,N B F J,N A B D,N D E G,N D G K,N F M Q],[k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k A F J,k A Q T,k K J O,k E Q D,k A Q L,k G J S,k K G T,k K J M,k D T B,k G R J,k A Q Q,k D G A,k B G S,k B O T,k J O S,k J Q A,k A Q O,k B G R,k G Q Q,k B F E,k F Q A,k D D O,k M A K,k B F D,k I J R,k I L S,k M A L,k K K B,k A J F,k L D B,k E A I,k G A F,k E G A,k I S T,k K D T,k G S J,k I J B,k F E R]), ([P B D G,N B F J,P D G J,P M R S,P R S T,N A B D,N D E G,N F M Q,P B F M,P B G J,N G J K],[k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k A F J,k A J K,k G B K,k E Q D,k B F T,k G J S,k K G T,k K J M,k G B Q,k A K K,k F R B,k G R J,k E S T,k E T A,k K K D,k E R L,k M A K,k B J E,k L T G,k K L R,k M A L,k K I M,k D T L,k L D B,k M A O,k D G F,k E E D,k A D K,k G S M,k B K Q,k K A G,k A B R,k F I F,k M A Q,k E S J,k L B I,k E D S,k K L Q,k E R I,k F M R,k G J O,k L D M,k E M S,k K K J,k J R L,k G T M,k I G L,k I T M,k F I L,k I G I,k K Q R,k K A J]),
  ([N B F J,N D E G,P R S T,N A B D,P D G J,P M R S,N F M Q,P B F M,P B G J,N G J K],[k A A B,k A A D,k A A F,k A A G,k A A I,k D B O,k A J O,k D T F,k M A R,k E Q D,k B K B,k G F A,k G J S,k K G T,k D D G,k B G R,k B B M,k D D B,k J A K,k I J I,k F Q B,k F Q G,k I M Q,k A L F,k I T I,k L D B,k G A F,k J O S,k E M K,k F M T,k K D T,k I T E]), ([P D G I,N D E F,P J K R,N E M R,N D F J],[k A A A,k A A I,k B K D,k I T I,k I T E,k K D T]),
  ([P E F J,P B D G,N F M Q,N A B G,N F M R,N L M R,N E M R,N L M T,P R S T,P E J L,N D F J],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k A A Q,k L I L,k E Q F,k B F T,k B K D,k F L O,k G G Q,k G J S,k K G T,k K J M,k K L G,k K J L,k E S T,k E T A,k L D B,k F K O,k F S K,k K E A,k E R L,k E R B,k B J E,k B F O,k E F E,k E Q B,k A E B,k D E D,k K L R,k K E B,k K I M,k J R L,k K D T,k F F G,k D I F,k E Q K,k E B J,k E B K,k L D M,k K E G,k E R I,k I J M,k I J O,k K E F,k D D O,k E D S,k J F E,k L B B,k E S J]), ([P E F L,P B F J,P R S T,N F M Q,P D G J,P M R S,N F M R,N A B D,P B D E],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k E Q D,k F L O,k G F A,k G J S,k G K A,k K G T,k K J M,k G R J,k D D B,k E S T,k E T A,k E T Q,k B A J,k B G S,k F F T,k G A O,k I M O,k I M S,k E R L,k F Q B,k B J E,k F Q A,k B G R,k A B M,k L D B,k F S J,k G A F,k K I M,k F M T,k E Q B,k K E E,k J O A,k M A T,k D D G,k M B A,k A I I,k D S Q,k G A J,k I T B,k E A J,k F I F,k I D S,k G T M,k D G A,k K J E,k E S J,k L B I,k E M F,k F T R,k I Q R,k E R I,k G B T])
]
private def rs14 : List (List Lit × List Cid) := [
  ([P O R S,P B F J,P R S T],[k A A B,k A A D,k A A F,k A A G,k A A I,k E Q D,k G J S,k K G T,k E T A,k G A O,k G B T,k L D M,k I R A,k E Q K]), ([P E K O,P D E F,P R S T,P M R S,P A D E,P B E K,P K O R,N F M R],[k I T A,k K A I,k F I F,k I D M]),
  ([N D E G,P D G J,P R S T,N F M Q,P M R S,N A B D,P B F M,P B G J,N G J K],[k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k D B O,k G B K,k M A S,k E Q D,k B F T,k F L O,k G J S,k K G T,k K I A,k K J M,k M B B,k M B D,k G R J,k E L J,k E S T,k B G S,k F F T,k G A K,k E R L,k B A S,k E I A,k I K Q,k J O S,k B J E,k G B A,k A B M,k L T I,k K L R,k A B E,k D F K,k D T B,k K I M,k M A K,k A E L,k D F F,k D E G,k K J O,k E R I,k I T M,k A I R,k E S J,k M B E,k L B I,k E B A,k E G R,k I A F,k I B S,k I T D,k A D D,k F I F]), ([N F J K,N G K O,P R S T,P D E G,P D I K,N A B D,N G K Q,N F M Q,N L M R,N I K R],[k A A B,k A A D,k A A F,k A A I,k L I L,k E Q F,k G A G,k G F A,k G J S,k K G T,k A K O,k D D B,k E T I,k B G S,k G D B,k F Q B,k G Q Q,k E G O,k I T F,k I T I,k E J E,k L B D,k E S J,k J S E,k K J O,k A Q Q,k A Q O,k D D O,k I J R,k F F T,k G A O,k G R R,k L D B,k D F M,k E K M,k I T G]),
  ([P B F J,P A D F,P R S T,P M R S,P F J K,N I K R,N E I O,P D E G],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A I,k B G O,k F F S,k G A I,k E Q D,k G A G,k B G S,k G A O,k G R R,k B G R,k L D B,k D F M,k E K M,k E Q B,k J A J,k I T B,k I D Q,k F I F]), ([P K O R,N G J K,P R S T,P M R S,N A B D,P B F M,P E G J,P D E G,N F M Q,N D M Q,P D I K],[k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k G B K,k L K B,k J J F,k E Q D,k B F T,k G D S,k G F A,k G J S,k K G T,k K J M,k K L G,k E T Q,k G D T,k G R J,k D D B,k K K D,k E R L,k K M F,k F Q B,k L T K,k K L R,k M B G,k K M A,k K M B,k E M F,k L B I,k E L M,k E O O,k E S J,k J I S,k K J O,k B B T,k D G T,k G S G,k G T E,k M B I,k G S Q,k I J G,k A B R,k D B T,k F I F,k J G D,k J G E,k I S S,k F S E,k E M K,k L D B]),
  ([N G J L,P M R S,N A B D,P R S T,P B F M,N F M Q,N D M Q],[k A A D,k A A E,k A A F,k A A G,k A A I,k L I L,k G B K,k B L B,k E M L,k G F A,k G J S,k G K A,k K G T,k G R J,k D D B,k E S T,k E T A,k E T Q,k B G S,k F Q B,k B J E,k K M F,k B G R,k G Q Q,k K I M,k D R L,k E D K,k E I Q,k M A K,k M B F,k A K O,k M B J,k E K G,k E R I,k G B T,k M B D,k I J G,k D B Q,k I T G,k J A J,k F Q G,k I Q K,k L D M,k L O G,k E I E]), ([N J K Q,P G J L,P R S T,N F M Q,P M R S,N A B D,P B F M],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k G B K,k E L T,k E Q D,k G J S,k B F R,k G L T,k L D B,k E Q B,k K L K,k D R I,k E D G,k E I L,k M B F,k G D T]),
  ([P M R S,P B F M,N A B D,P R S T,P M Q R],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k G B K,k L I L,k E Q D,k B F T,k B K D,k G F A,k G J S,k G K A,k K G S,k K G T,k B J K,k K L G,k G R J,k B F S,k D D B,k E S T,k E T Q,k K J L,k K J M,k A G F,k F Q B,k B J E,k K L T,k E R B,k E R L,k F S J,k K I M,k K L O,k K L R,k B A A,k M B K,k G L T,k K I Q,k K L L,k M A G,k M B L,k L L Q,k E Q J,k B L I,k J O E,k K M B,k E R I,k B M R,k E B J,k I T I,k K L Q,k D D G,k M B G,k F R B,k D T F,k D T O,k A R A,k F L J,k B D J,k E D S,k L B B,k E S J,k J F L,k K J O,k D D O,k D G T,k I J R,k I J T,k J O Q,k I M S,k F I A,k G A F,k M B A]), ([P K O Q,N L M T,N F M Q,N E F M,N D G K,N D E G,N I O Q,N L M S],[k A A D,k A A F,k A A I,k B F T,k G J S,k K J T,k L B K,k D T K,k E S L,k J R Q,k L D A,k E E B]),
  ([N K O Q,N F R S,N D E G,N I K Q,N F M O,N E F M,N M R T,N D G K],[k A A F,k A A I,k E I F,k E D S,k B F T,k K I M,k J Q Q,k E R F,k D T L,k L E A,k K Q A,k E R O]), ([N F J K,P B D E,N M R S,N D E G,P R S T,P B F M,P M Q R,P B D G],[k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k E Q D,k B F T,k G J S,k K G T,k E S T,k E T I,k G A L,k G I A,k G Q A,k K M D,k D E S,k I J Q,k D S Q,k J O Q,k A K F,k F G J,k F G K,k F O E,k D F K,k D T B,k F G S,k K J M,k K J O,k K Q D,k E R L,k M B Q,k K J T,k M B O,k L R I,k K R B,k F I S]),
  ([N F M Q,P F R T,N M R S,N D E G,P M Q S,P B D G,P B D E,N O Q S,N Q R S,P K O Q,P F J K],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A I,k K K B,k B G O,k K G R,k E Q D,k B F T,k B K J,k G J S,k K J M,k B O E,k B Q O,k B F R,k B G S,k K J T,k B K I,k E T I,k E R L,k E Q T,k B G R,k G I A,k G L R,k G Q A,k K M D,k D R K,k E D J,k A G J,k I J B,k F S D,k F S M,k A T S,k J O S,k A T K,k D F K,k D T B,k K J O,k E F K,k E S L,k A S S,k I T M,k F I J,k F I S,k L R Q,k L R I,k I M B]), ([P F M Q,N I K O,N L M Q,N D E G,P R S T,N O Q S,P B F M],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k B I Q,k L I L,k L O M,k M A J,k E Q E,k B O L,k B K D,k B K J,k G F A,k G J S,k G K A,k K G T,k B I S,k F A K,k E S D,k B F S,k D D B,k E T F,k E T Q,k F G K,k M B M,k F M K,k F Q K,k E T I,k E S L,k J A K,k G A L,k G I A,k G K O,k G L R,k D D G,k E F F,k A S M,k G S O,k D G I,k I T Q,k J A E,k I J B,k L T F,k A B E,k F S M,k F T O,k J O S,k D E G]),
  ([P K O Q,N D E G,P R S T,N L M Q,P B F M],[k A A A,k A A B,k A A D,k A A F,k A A I,k L I L,k L Q E,k E Q E,k B K D,k B K J,k G F A,k G J S,k G K A,k G K B,k G K J,k K G T,k F A K,k D B O,k B F S,k B K I,k D D B,k E T F,k B S F,k B O B,k B G S,k M B M,k B G R,k E T I,k B R J,k F Q E,k G I A,k G L R,k K M D,k G Q K,k J A K,k L B O,k D D G,k E Q T,k M B T,k M B R,k K K E,k K K B,k M B S,k D R K,k E D J,k B K A,k K R B,k A G J,k I J B,k K Q D,k F S D,k F S M,k A T S,k J O S,k A T K,k D F K,k D T B,k K J O,k E F K,k E S L,k A S S,k I T M,k F I J,k L R Q,k M B O,k I M B]), ([P D G K,P A D E,P D I K,P L M R,P B D G,N E J K],[k A A B,k A A D,k A A F,k A A G,k A A I,k I J M,k G G J,k E Q D,k K G T,k E O A,k F T T,k B G S,k G A L,k I M B,k I T R,k B G R,k G S L,k F G B])
]
private def rs15 : List (List Lit × List Cid) := [
  ([N D E G,P B F M,P R S T,N L M Q],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k L Q E,k M A J,k M D A,k E Q E,k B K D,k G F A,k G J S,k G J T,k K G T,k F A K,k D B O,k E O S,k F A E,k B F S,k D D B,k E S T,k E T B,k B G S,k M B M,k F M G,k B G R,k D A O,k E T I,k K I M,k E T O,k G A L,k G I A,k G L R,k G Q A,k K M D,k B Q A,k E E S,k L R S,k A K F,k J A E,k D D G,k I J B,k F S M,k I T M,k J O S,k F O E,k D F K,k J Q S,k M D B,k M B Q,k F G S,k F I R,k G S L,k K D J,k I T S]), ([N K O Q,N G J M,N D F L,N B F J,N G J L,P E I J,P D E G,N A B D,N Q R S],[k A A D,k A A F,k A A G,k A A I,k F A E,k E B O,k G J S,k K G T,k E S T,k B G Q,k G Q L,k E I S,k K R S,k I J G,k E K F,k D B Q,k J A J]),
  ([P D I K,N D G K,N A B D,P L M R,P M Q R,P B F M,P D E G,N L R S,N Q R S],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k A Q J,k D D J,k E Q O,k E Q D,k B K D,k B K J,k G A G,k G K B,k K G T,k B R G,k B F S,k G K O,k A F T,k B G S,k G A L,k G L R,k E K O,k B G R,k J A E,k B E K,k F Q E,k F R D,k M D E,k G K J,k L B O,k L T R,k D B Q,k J A J,k B E Q,k D I G,k E K T,k G S R,k F G B,k F G K,k I M D,k K J O,k D D O,k A Q Q,k A Q O]), ([N B D E,N D I K,N M R T,P M Q R,P B F M,N B F J,P D I J,N L R S,N D F L,N G J L,P D E G,N A B D,N Q R S,P J M R,P E I L],[k A A B,k A A D,k A A F,k A A G,k A A I,k D B Q,k D B T,k B E K,k A Q K,k G J T,k G K B,k J A A,k D D J,k B S D,k F R D,k E E Q,k M D E,k G K G,k G K J,k L B O,k D G I,k G S O,k F G K,k K J M,k E F D,k J G A,k L D F,k E L Q]),
  ([P I K O,P B F M,N Q R S],[k A A D,k A A F,k A A G,k A A I,k G J S,k G K J,k K I M,k E S T,k F A E,k G B F]), ([P B F M,N L M Q,P R S T],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k L Q E,k M D D,k E Q E,k B K D,k B K J,k G F A,k G J S,k K G T,k F A K,k M D I,k B F S,k B K I,k D D B,k B G S,k M B M,k B G R,k E T I,k B R J,k F Q E,k G A L,k G K O,k G L R,k G Q A,k B R G,k G Q K,k J A K,k E F F,k E K O,k D D G,k A S M,k B E K,k L T R,k D B Q,k M D G,k J A J,k M D F,k D I G,k I M B,k G S R,k F G B]),
  ([P D I O,P A E I,P R S T,N L M Q,P D E I,N E I O,P K O Q,P I O R],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k L Q E,k M A J,k M D J,k E Q E,k B K D,k B K J,k G F A,k G J S,k G J T,k G K A,k G K J,k K G T,k A B T,k B F S,k D D B,k E L J,k E T F,k B S D,k E T Q,k A T A,k B E O,k B G S,k A B A,k A D B,k G L B,k A M F,k B G R,k A G G,k A J S,k I O E,k J K D,k I M A,k J A J,k J A K,k F M L,k A A K,k E K E,k D D G,k E T I,k D E Q,k G K G,k G K O,k G L R,k L B R,k E K O,k I L K,k E K T,k I A Q,k A G J,k J F G,k J G L,k F S D,k F M K,k I S L,k J G F,k E S G,k F G S,k K Q F]), ([N Q S T,P L M R,P B D L,P R S T,P D E O,N L M Q,N D J L,N O Q S],[k A A D,k A A F,k A A I,k M A J,k M D J,k E L Q,k G K A,k K G T,k A B T,k J G E,k J G J,k E T S,k A D B,k I S L,k K Q F,k F G S]),
  ([P L M R,N G J M,N D I K,N K M R,P B D L,P R S T,P D E O,N L M Q,N D J L,P K O Q],[k A A D,k A A F,k A A I,k M A J,k E G D,k G J S,k K G T,k G R J,k E T F,k G Q A,k L B R,k M D L,k F M K,k L D F,k K J M,k E F D]), ([P D G J,N D I K,P R S T,N K M R,P B D L,P D E O,N L M Q,N D J L,P K O Q],[k A A D,k A A F,k A A I,k E E R,k L Q E,k M A J,k M D J,k A Q K,k G J S,k K I D,k D D J,k A E J,k I O F,k M D M,k E T I,k F M L,k F M O,k M A K]),
  ([N I K O,N B D E,P R S T,N L M Q],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k L O M,k M D J,k E Q E,k B O L,k B O M,k B K D,k G F A,k G J S,k G K A,k G K E,k K G T,k D B Q,k D B S,k D B T,k B S D,k B F S,k D D B,k E L J,k E T Q,k B G S,k J A F,k B G R,k A J S,k I O E,k J A J,k B E Q,k D I G,k E K E,k E K F,k E K G,k G K G,k L D J,k E L A,k M D K,k A S O,k A T F,k D D O,k D D S,k D E B,k I M D,k I O L,k M D O,k J A B,k G L R,k G M D,k L B I,k J G E,k E L M]), ([P I K O,P A F M,N Q R S],[k A A D,k A A F,k A A G,k A A I,k G J S,k G K J,k K I M,k E S T,k F A E,k F M G]),
  ([P G J L,P O R S,P R S T],[k A A A,k A A B,k A A F,k A A G,k A A I,k L L Q,k E Q D,k B K D,k G L T,k B F S]), ([P M R S,N F M O,N B F M,P B D G,P G K O,P R S T,P K Q R,P B D E,P E I J,P D I K,P A F M],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k A K B,k D E T,k D R D,k L I L,k F M L,k E Q D,k B F T,k B K D,k G K A,k K G T,k K I M,k I Q I,k D A R,k K L Q,k K L R,k B F S,k E T Q,k B G S,k F F T,k G O R,k E O T,k E R I,k D G F,k K M F,k G Q Q,k L O M,k K I O,k G J O,k M D S,k A R B,k E D K,k L T R,k D D R,k I O F,k D T L,k I O L,k L Q R,k J Q Q,k E G G,k A I K,k J R L,k A I L,k I J B]),
  ([N K O Q,P B D G,P R S T,N B F M,P B D E,P A F M],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k A B T,k E Q D,k B K D,k B K J,k G J S,k K G T,k F A E,k M D R,k A D B,k B F S,k B K I,k E S T,k E T A,k E T B,k B G S,k I O T,k B Q A,k D J B,k E E S,k E K F,k E R F,k F M G,k D A L,k B G R,k E R L,k B E I,k G O Q,k A J S,k L O M,k I M B,k I A R,k E D S,k I Q E,k M D T,k D A O,k D R E,k E T I,k E G M,k B R J,k G I A,k G L R,k G Q A,k G Q K,k J A E,k L Q G,k L T R,k L E A,k I J B,k D T O,k E R O,k F S M,k I T M,k J O S,k F O E,k D F K,k J Q Q,k M B Q,k D T L,k F G S,k F I R,k L A M,k K D E,k I S K,k E E E]), ([N E F R,N M R S,N D G K,N D E G,N Q R S,N L M Q,P K O Q,P G I O,P E G L],[k A A B,k A A D,k A A F,k A A I,k E Q E,k G J S,k K G T,k E T I,k G Q A,k K D E,k K S L,k K S M,k K S O,k E R L,k L R I])
]
private def rs16 : List (List Lit × List Cid) := [
  ([N M R S,P D I K,P R S T,N L M Q,N D E G,P D G J],[k A A B,k A A D,k A A F,k A A I,k L I L,k L Q E,k L T O,k M D J,k E Q E,k I T Q,k B K J,k G F A,k G J S,k G K B,k K G T,k D B O,k D R E,k B K I,k D D B,k E T F,k E T I,k B G S,k B R J,k G I A,k B G R,k B R G,k G Q K,k A J S,k F Q E,k J A K,k D D G,k F R D,k I J B,k I M B,k M E A,k F S M,k L B O,k I T M,k J O S,k F O E,k D F K,k D T B,k M E B,k F I R,k F I S,k K Q D,k K Q I,k K R B,k K S J,k E S L,k M B O,k F M K]), ([P D I K,N D E G,N L M Q,P R S T,N G J L],[k A A D,k A A F,k A A I,k L I L,k L Q E,k L T O,k M D D,k E M M,k J A E,k G F A,k G J S,k K G T,k F A K,k D B O,k A B T,k M E D,k D D B,k B G S,k A B A,k F M L,k G O T,k B G R,k A G G,k B J K,k A J S,k I O E,k I M D,k J A K,k D D O,k D D G,k J F G,k M E A,k E S J,k L B I]),
  ([P M R S,N D I K,N G J L,N A B D,P R S T,P A F M],[k A A D,k A A F,k A A G,k A A I,k L I L,k F M L,k E M L,k G K A,k K G T,k G R J,k E T Q,k B G S,k K M F,k G Q Q,k E D K,k M A K]), ([N D E G,N G J L,N L M Q,P R S T],[k A A A,k A A D,k A A F,k A A G,k A A I,k D T G,k E M M,k L I L,k L Q E,k M A J,k M D D,k M E E,k B K D,k B K J,k G J S,k G J T,k G K D,k K G S,k K G T,k D B O,k M D R,k A B T,k A Q K,k A S I,k D D M,k M E F,k B B M,k B S D,k I O T,k A T A,k B O L,k D G I,k E E S,k E F A,k A D B,k A Q L,k D D R,k D R E,k E T I,k E E Q,k I J I,k A T F,k B S I,k A D S,k A Q M,k I O L,k L M B,k G I A,k G K O,k G K G,k A M J,k D E B,k E F F,k L B R,k A S K,k E B I,k E F K,k G T O,k L T T,k A S F,k B M O,k K Q B,k A L R,k F G S,k F L I,k E B D,k K D E,k I S O,k I K T,k I A S,k I A B]),
  ([N G J L,N L M Q,P R S T],[k A A B,k A A D,k A A F,k A A G,k A A I,k E M M,k L I L,k M A J,k M D J,k M E G,k B K J,k G J S,k G K A,k K G T,k M D R,k E T Q,k I O T,k M D Q,k I J G,k L T R,k E I Q,k B E K,k K M F,k E K O,k F M L,k G K O,k E T I]), ([N L M Q,P R S T],[k A A A,k A A B,k A A D,k A A F,k A A I,k L I L,k L Q E,k M A J,k M D J,k M E I,k E Q E,k B K D,k G J S,k F A K,k M D R,k A B T,k I Q B,k B F S,k M D Q,k A B A,k G L R,k G L T,k A G G,k E T I,k L D B,k J B R,k F M L,k E Q B,k D D I,k B J K,k K L G,k K L K,k M E A,k E F E,k L B I,k I J T,k E S J,k D D O,k J F G]),
  ([N A B D,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A I,k L I L,k M E J,k E Q D,k B F T,k B K D,k G F A,k G J S,k G J T,k G K A,k K G T,k L I I,k B Q M,k B R F,k B F S,k D D B,k E T A,k E T B,k B S D,k E T Q,k B G S,k G A K,k G G T,k G O Q,k K J J,k G L Q,k B R S,k B T O,k G Q I,k K M O,k B G R,k D A L,k F A A,k F Q K,k G Q K,k L D Q,k F A E,k G K F,k G K J,k E E Q,k E K E,k E R K,k J A E,k J A J,k J O R,k I J B,k D B Q,k F S L,k I J G,k I T M,k J O S,k I T Q,k F O I,k D F K,k J T G,k J T J,k J T K,k E E E,k M D B,k I T S,k E D R,k G S L,k J T E,k D T K,k K O T,k L A L,k F G S,k I S K]), ([P B D E,P A B D,P B I K,P L M Q,P F Q R,P L M R,P D I K],[k A A B,k A A D,k A A F,k A A G,k A A I,k E Q D,k K G T,k B G S,k F L Q,k G G T,k B G R,k G T S,k I T S,k J T K,k K E J,k F B A,k F B Q,k I T M,k J G O,k F K Q,k I K L,k G T J]),
  ([N B D F,N E G I,P L M R,N I K O,P D E J,N D F J,P E G J,P B I K],[k A A D,k I I R,k I K E,k D E G,k L J T]), ([P R S T],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k L I L,k M E J,k M E K,k E Q D,k B F T,k B K D,k G G Q,k G J S,k G J T,k G K A,k K G T,k B T I,k B R F,k B F S,k E T A,k E T B,k B S D,k E T Q,k B G S,k F L Q,k G F D,k G O Q,k G L Q,k B R S,k B T O,k G Q I,k K M O,k B G R,k D A L,k E O M,k F A A,k G Q K,k L D Q,k F A E,k G K F,k G K J,k D S D,k E E Q,k E K E,k E R K,k L M D,k M E L,k J O R,k G T T,k D J G,k I K I,k G D D,k J O S,k D J K,k A L I,k G E J,k M E M,k L G B,k A A M,k F D M,k E J D,k J G S,k J I K,k J I L,k J I I,k E J M,k B M M,k D L E,k D Q B,k K O T,k L A L,k F G S,k I S M]),
  ([P L M Q,P G I O,P E G L,N D F Q,N E G I,P A B D,P L M R],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k B B S,k B T I,k E Q D,k G J T,k K G T,k G K S,k B R F,k B S D,k G O Q,k G O T,k K M L,k B Q I,k F A Q,k E S I,k F A D,k B K S,k G Q G,k G K G,k L A F,k D S D,k E E Q,k J G R,k M E L,k D J K]), ([P B D F,P A B D,P L M R],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k A A M,k B T K,k E Q D,k B K J,k G J S,k G J T,k G K B,k K G T,k B R J,k B K I,k G K T,k E S T,k E T B,k B S D,k E T T,k B G S,k F L R,k G I A,k G O T,k K L E,k K M L,k K Q G,k B G R,k D A O,k F A D,k L D S,k F D F,k F G I,k F D M,k F D R,k E S M,k F A G,k G K G,k E S E,k J A K,k J M J,k G K K,k D S D,k E R G,k L M D,k I K L,k G T T,k G T J,k D K Q,k I K I,k F K R,k J M E,k I K S,k J O S,k E J M,k M E Q,k K S M,k K S O,k B Q L,k D L E,k G Q D,k J M A,k E J D,k I M E,k J A I,k D E G,k D J K,k F F B,k G T S,k K D J,k E A L]),
  ([P B D E,P A B D,P D I K,P F L R,P D E R,N A D F],[k A A D,k A A F,k A A I,k M E O,k F B T,k G R Q,k G K B,k I T M,k E T T,k K F J]), ([P A B D,P L M R],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M E R,k E Q D,k B K D,k G A G,k G G Q,k G J S,k G J T,k K G Q,k K G T,k B F S,k A F T,k E T B,k B S D,k B G S,k G A L,k G F E,k G O T,k K L E,k G L R,k B G R,k A J G,k D A O,k F A D,k D L B,k A G A,k F A G,k G K G,k G K K,k D L Q,k D S D,k E K E,k I K E,k J O R,k F J J,k J L K,k M E S,k D J G,k A D G,k G D E,k J O S,k D F K,k M E M,k A L I]),
  ([P L M R],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A I,k M E O,k M E T,k B T K,k E Q D,k B F T,k B K D,k B K J,k G F A,k G J S,k G J T,k G K B,k K G T,k B Q M,k B R J,k B F S,k G K T,k D D B,k E S T,k E T B,k B S D,k E T T,k B G S,k G A L,k G I A,k G O T,k K L E,k K M L,k G L R,k B Q I,k K Q G,k B G R,k D A O,k E S I,k F A D,k L D S,k F Q L,k F A G,k G K G,k J A K,k G K K,k E E Q,k E K E,k D D G,k E D A,k E R G,k J A E,k J A J,k J O R,k I J B,k D B Q,k F S M,k I J G,k I T M,k J O S,k I T Q,k F O L,k D F K,k K D E,k K D I,k K D J,k E E E,k M D B,k I T S,k E D R,k G S L,k K D A,k D T K,k G M J,k K S G,k F A R,k F G Q,k G Q G,k I R F,k L A F]), ([N G L M,P G K R,P D G L,P B D G,P F Q S,P J L Q,P A D E,P D E J,N I K O,P G K O,P K O Q],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k K S O,k E O I,k E Q D,k K G T,k K T R,k L A A,k G A K,k G O R,k E R Q,k E R J,k G S L,k L D R,k F G R,k G Q J,k I R F,k L A K])
]
private def rs17 : List (List Lit × List Cid) := [
  ([P G K O,P D G L,P B D G,P E G L,N E F Q,P F Q S,P A D E,P D E J,N I K O,P K O Q,N D E G],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k J T F,k A L J,k E Q D,k B F T,k G J S,k D T M,k F R B,k G M J,k K J T,k K S G,k F A R,k M F B,k F R I,k I O I,k E T E,k G B I]), ([P G L M,P K O R,P G I O,N O Q R,P D G L,P A D G,P B D G,P E G L,N E F Q],[k A A D,k A A F,k A A I,k M E O,k F K E,k F K F,k I F J,k G J S,k F A R,k E T E,k L B L,k F M J,k E S M,k K J O,k B Q L]),
  ([P D G L,N D G K,P B D E,P D E F,P G I O,P D E J,P A D E,P B D G,P E G L,N E F Q,N D E G,P F Q S,N I K O,P K O Q],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k A R R,k A F B,k M F D,k B O M,k E Q D,k K I G,k G J S,k K G T,k A F A,k D G E,k D T K,k E D T,k B S D,k F J B,k L B I,k B G Q,k E D R,k J Q A,k F A R,k M F E,k J T E,k K T S,k E S M,k L B L,k L B Q,k B R L,k G A M,k G Q B,k G O R,k B R K,k G S L,k E O J,k K S M,k F J D,k F G D,k G Q O,k E S K,k I M E,k J S Q,k D E G,k E E A,k L B T,k L D I,k K R I,k K E K,k F F D]), ([P L M S,P E G K,N O Q R,P G L M,N J M Q,N D G K,P G I O,P B E F,N E G I,P D E J,P A D E,P B D G,P D G J,P E G L],[k A A B,k A A D,k A A F,k A A G,k A A I,k A G L,k F T M,k K E L,k E Q D,k G J S,k K G S,k A F R,k D E G,k B R L,k F F D,k B R K,k K R G,k F F I,k F R E,k J S Q,k K S J,k E E A,k E S K,k L B T]),
  ([N G K O,P M Q R,P D E J,P B D E,N O Q R,N D G K,P G L M,P B E F,N E G I,P B D G,P E G L,N D E G],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k E D T,k A L J,k D F K,k D T B,k D T D,k D T K,k E Q D,k G J S,k K G T,k F A R,k B G S,k G L J,k G Q O,k M F G,k L B L,k L B M,k E S M,k E E A,k B Q J,k J S Q,k K J O,k I F E,k F M J]), ([N D G K,P K O Q,P B D G,P D E J,P B D E,P B E F,N E G I,P E G L,N D E G,N E F Q,P D E F,P F Q S,N I K O],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k A L J,k D F K,k D T B,k E Q D,k B F T,k G J S,k G K A,k K G T,k M F F,k L B I,k B S F,k B G S,k E E E,k F A R,k J T I,k J T G,k D G G,k E T E,k G Q O,k M F I,k K J T,k K S K,k F M J,k I F G]),
  ([N B M Q,N K O R,P A D E,N A B F,P K O Q,P B E K,P F K O],[k I S E,k I S I,k E B B,k I A F]), ([P G L M,P K O Q,P D E F,P A D E,P E G K,N E G I,P B E F,P D G K,P B D G,N D F K,P G I O,P E G M,P E G L,N E F Q],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k A D G,k A G Q,k B E D,k B B S,k F J A,k J T G,k E I G,k E Q D,k G J S,k K G T,k A D F,k A G O,k B K I,k D T D,k B F S,k B F G,k B M B,k E T E,k L B I,k A R Q,k I O G,k F A R,k F R K,k G B I,k G L J,k L B M,k K J O,k E Q A,k B Q J,k K J Q,k E S M,k L B L,k E B M,k E M G,k K K B,k I J Q,k F F T,k A B B,k D E G,k A I R,k M F K,k F I E,k I D M,k I D O,k J S A,k E B B]),
  ([P B M Q,P K O Q,P A D E,P D E F,P B L M,P B F M,P O R S,P D E J,P F Q R],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k A K D,k E Q D,k G J S,k K G T,k E L J,k L B I,k F A R,k F G Q,k G S L,k G A K,k G A M,k E T E,k L B L,k F I E,k G B I,k A D E,k I D M,k I B S,k J S A,k E B B]), ([N K O R,N B M Q,P A D E,N E G I,P K O Q,P B E F,P D G K,P B D G,N D F K],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k B S O,k A G Q,k E B M,k E O T,k E Q D,k B K J,k G J S,k K G T,k F A I,k A G O,k B K I,k B G S,k F S K,k I M B,k I M F,k B G R,k I S J,k A J S,k E T E,k G B I,k K K B,k D G R,k I J Q,k F F T,k A B B,k M F K,k D E G,k A I R]),
  ([P K O Q,P F Q R,N E G I,P B E F,P B D G,N D F K,P D E F,P D E J,P E G L,N D E G,P B D E,N I K O],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k B B S,k D F K,k D T B,k D T E,k F O I,k E Q D,k G J S,k G K A,k K G T,k B K I,k K I G,k K Q L,k B S F,k B J T,k J T I,k M F J,k B M M,k F R G,k I M B,k D T Q,k D T K,k A J S,k M F L,k A J R,k K T S,k E S M,k M F M,k M F O,k L B L,k F G D,k G A M,k G S L]), ([N G L M,P K O R,P B D G,N K O Q,P G I O],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k E O S,k E Q D,k G J S,k K G T,k K T S,k L A A,k E S M,k E D S,k G O L,k L B L,k I J Q,k G A M]),
  ([P D G K,P K Q R,P D E J,N G J L,P G I Q,P A D E,P G L M,P B D G],[k A A D,k A A F,k A A I,k M E O,k B K J,k G J S,k G K B,k K G T,k B K I,k E T T,k A R Q,k I M B,k F R K,k L B M,k E S O,k K K T,k K S T,k F G I,k G A T,k G S L]), ([P K O R,N K O Q,P D E F,P B D E,N A B D,P G I O,P D I K,P B D G,P D G J,P A D E,P D E J,P E G L,P G I Q],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k B S Q,k B S T,k A F B,k M F R,k E Q D,k K I G,k B F T,k F Q T,k G J S,k G K B,k K G T,k F A L,k G L E,k A F A,k F J A,k F J B,k F R B,k E T J,k E T T,k B G Q,k A L D,k J Q A,k M F S,k E A F,k E D S,k G M L,k K L A,k K L Q,k K T A,k E S M,k G A T,k G S L,k F G I,k F G L,k I M D,k I O D,k I O I,k I O Q,k D D O,k K B M,k D E G,k J K J,k K R L,k K E M,k F F D]),
  ([N L M S,P D I Q,P E G L,N D G L,P D E F,P B D E,P J M S,P O Q R,P L O Q],[k A A B,k A A D,k A A F,k A A I,k M E O,k A L S,k G J I,k L D L,k E Q G,k G J S,k G K B,k K G T,k A L T,k D G G,k E S O,k E T K,k E T T,k B G S,k A D K,k J K K,k K R M,k K E M,k F I T]), ([N B F M,P G K O,P O Q R,P G L M,P D E F,P B D E,P K R S,N D E G,N A B D,N I K Q,N E G I,P D I K,P D E J],[k A A B,k A A D,k A A F,k A A G,k A A I,k A F B,k I O A,k A L G,k D F K,k D T B,k D T D,k A L J,k A L L,k I O D,k I T Q,k E Q D,k B F T,k G J S,k K G T,k A F A,k A L F,k E A D,k K I G,k B E E,k I O Q,k J Q G,k G M J,k E S T,k B G S,k D D G,k A J S,k B D O,k D E G,k G Q L,k I O I,k M F T,k I M D,k J R G,k J R I,k J R J,k D D Q,k D O Q,k D O R,k E E F,k E E I,k E R J,k L A G,k D A K,k M G A,k G J G,k K E L,k L E B,k F F D,k E R M,k K R K,k K T B])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P L M S,P G K O,N D E G,P B F M,N I K Q,P D E F,P B D E,P A D E,P D E J,P O Q R],[k A A B,k A A D,k A A F,k A A G,k A A I,k M F A,k E Q D,k B F T,k G J S,k K G T,k D A B,k E S T,k G A M,k G Q B,k K O I,k G B F,k G S L,k L E B,k F I K,k F G L,k E R M,k J Q Q,k K L R,k D T L]), ([P A B F,N D G K,P O Q R,N L M S,P B D E,P D E F,N D E G,P O R S,P K R S,P G I Q,P B F M],[k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k A D A,k B F T,k G J S,k F A L,k E S T,k E T K,k F G L,k F I B,k F G O,k K L J,k I Q J,k K O B,k E S O,k D T M,k K O L,k L B M,k J S B,k E E A]),
  ([N D G K,P G L M,P D E J,P B D E,P D E F,N D E G,P K R S,N I K Q,P O Q R,N A B D,N E G I,P D I K,N K O R],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k A L J,k D D J,k D F K,k D T D,k E D T,k E Q D,k G J S,k G K B,k K G T,k F A G,k M G B,k F J B,k F R B,k E S T,k E T T,k M G D,k M G E,k G S L,k G A T,k K S T,k E S O,k G B S,k L D L,k I R A,k E L G]), ([P G L M,P O Q R,P D E J,P B D E,P D E F,N D E G,P K R S,N I K Q,N A B D,N E G I,P D I K,N K O R],[k A A B,k A A D,k A A F,k A A G,k A A I,k A L G,k D F K,k D T A,k D T B,k D T D,k M G F,k I T Q,k E Q D,k G J S,k K G T,k A L F,k B K I,k K I G,k F J B,k E S T,k D D G,k A R Q,k F I G,k B D J,k I M B,k F R K,k M F S,k E R L,k F M Q,k G B S,k L D L,k E I D,k E L G,k I G G,k I R A,k G S L]),
  ([N L M S,P O Q R,P A D E,P D E J,P B D G,P G I Q,N D E G,N G L M,P K R S],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k L A I,k E Q G,k E O G,k B K J,k G J S,k K G T,k K T T,k D T M,k F J B,k B K I,k E S O,k B A J,k F M Q,k G B S,k L B M,k L D L,k I G J,k E I D,k E L G,k B G T,k I R A,k G Q R,k G S L,k J S T,k I G G,k E E A,k I M B]), ([N K O Q,N I K O,P D E F,P B D E,P D E J,N A B D,N E G I,P D I K,N D E G],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k B Q A,k E R E,k A L G,k A L J,k D F K,k D T A,k D T B,k D T D,k I T Q,k E Q D,k B F T,k G J S,k K G T,k A L F,k B K I,k K I G,k E S T,k D D G,k M F T,k B Q E,k E R Q,k M G G,k K T T,k M G I,k E S O,k G A M,k G Q B,k K O I,k G R D,k G S L,k L E B,k F I K,k F G D,k E R M,k I M B,k G M M,k E D S,k D T L,k J Q Q]),
  ([P L M S,P K O Q,P D E J,P B D E,P B E F,N E G I,P E G L,N D E G,P B D G,P D E F,N I K O],[k A A B,k A A D,k A A F,k A A G,k A A I,k B B S,k D F K,k D T B,k E Q D,k K G T,k B K I,k K I G,k G A M,k K O O,k G S L,k F I O,k F G D,k M F J,k I M B]), ([P D G K,P A B F,N E G I,P K O Q,P B E F,P B D G,P F K Q,P B D F,N L M S,P G I O,P A D E],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k E I G,k E Q G,k K I G,k B K J,k G J S,k G K B,k K G T,k F A L,k B F S,k B K I,k L B I,k E T T,k F F T,k I M B,k F A R,k I J Q,k A J S,k F G A,k F G I,k L B M,k F G L,k E T E,k K K S,k E Q A,k B J K,k E S M,k K J Q,k K K B,k L B L,k E M G]),
  ([P E G K,P O R S,P D E F,P A D E,P G K O,N E F M,P K O Q],[k A A D,k A A F,k A A G,k A A I,k J Q Q,k J T F,k G J S,k F I O,k E T A,k K O R]), ([N D G K,P K O Q,P D E J,P B D E,P B E F,N E G I,P E G L,N D E G,P B D G,P D E F,N I K O],[k A A D,k A A F,k A A I,k M E O,k A L O,k D F K,k D T B,k M G K,k B F T,k G J S,k A K R,k M F Q,k K M G,k K M I,k E R Q,k E S M,k L B L,k E D T,k K J T,k F I I,k M G M,k D T M,k K O M,k F I O,k M F J]),
  ([N I K O,P D E J,N E G I,P D E F,P B D E,N D E G,N E F K,N A B D,P D I K],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k A F B,k A L G,k D F K,k D T A,k D T B,k M G J,k I T Q,k E Q D,k G J S,k G K B,k K G T,k A F A,k A L F,k A D G,k B K I,k K I G,k F J B,k E L J,k L B I,k E T T,k D D G,k A D F,k B D J,k F A R,k M G K,k M G O,k L B M,k A G Q,k I M B,k E G T,k A G O,k A J S,k M G L,k A J R,k A B B,k G S L,k D E G,k G A K,k G A T,k A I R,k E T E,k K S S,k G B I,k E S M,k L B L,k E G S,k M F K,k F I E,k A D E,k I D M,k I B S,k J S A,k E B B]), ([P D E J,N D E G,P D E F,P B D E,N E G I,N E F K,N A B D,P D I K],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k A L J,k A L G,k M G Q,k E Q D,k G J S,k K G T,k A L F,k G K K,k K I M,k E T A,k B G S,k D D G,k F A G,k G B G,k G Q M,k I O F,k K R S]),
  ([P O Q R,P B E J,P E J L,P Q R S,N L M S],[k A A B,k A A D,k A A F,k A A G,k A A I,k L D L,k G J S,k E Q J,k E S T,k I Q S,k G B S]), ([N A B F,N I K O,P A D E,N K O R,N D E J,P F K O,P D E F,P E J L,N L M S,P B D M,P B F M,N G J L,P G I Q,P B G K,P E G J,N E G I,P B E F],[k A A A,k A A D,k A A F,k A A I,k M E O,k D S F,k E M Q,k A L K,k A B E,k E O T,k L A S,k G J S,k I L L,k D J K,k D E G,k E T T,k A F D,k A I O,k A I R,k A G J,k F T S,k G A B,k E T E,k K S T,k E S O,k G B I,k M G S,k E R E,k F S A,k M F K,k A M Q,k F I E,k E B B,k I D M,k J S A]),
  ([P D G K,P O R S,N D E J,P B D G,P D E F,P E J L,N L M S,N E G I,P B E F,N D E G,N E F L,P B D E],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A I,k M E O,k M F A,k A G Q,k D F K,k D S T,k D T A,k D T B,k D T D,k B A K,k E I B,k A E S,k E Q G,k B F A,k G J S,k G K B,k F A L,k A G O,k B F S,k B K I,k G L I,k B A R,k E S T,k E T A,k E T K,k L B L,k E T T,k I M B,k E G S,k E O T,k A J S,k A G F,k G B G,k K I M,k K I O,k B Q B,k A R D,k D T F,k E R Q,k F R B,k M G T,k A D A,k F F T,k F G A,k F G I,k F G L,k F G O,k F I D,k I J Q,k E T E,k K K T,k I Q L,k K O G,k B J K,k E S O,k E A K,k K K B,k J Q M,k E O B,k I G G,k F M Q]), ([P Q R S,P A B F,N D G K,P B D E,P D E F,N D E G,P O R S,P O Q R,P G I Q,N L M S,P E J L],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k L D L,k G L J,k G J S,k E Q J,k B Q K,k E S T,k G R D,k J Q T,k K I M,k I O A,k B Q B,k M G E,k E R Q])
]
private def rs19 : List (List Lit × List Cid) := [
  ([P A B F,P O Q R,P D E F,P B D E,P D I K,P B D G,P G I Q,N D G K,N D E G,P O R S,N A B D,N L M S,P E J L],[k A A D,k A A F,k A A I,k M E O,k M F A,k M I B,k I T Q,k G J S,k G K B,k F A L,k E S O,k E T J,k E T K,k E T T,k K K T,k K L J,k K T T,k F G I,k B J R,k F G L,k I M D,k B J S,k I O I,k D D Q,k F O M,k J K K,k K E M]), ([P I Q R,P B E G,N D E G,P E J L,P J K O,P D E F,P B D E,P O R S,P M S T,P E G L,P G I Q],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k F T G,k G L J,k K L J,k E Q D,k B K D,k G J S,k G K B,k D A T,k K T T,k D F K,k F A R,k B F S,k E S T,k E T T,k B J R,k I O Q,k B J S,k G B F,k F I T,k K I O,k K E Q,k D T F,k K S T,k F T J]),
  ([P O Q R,P O R S,P E J L,N L M S,P D E F,P B D E,N D E G,N E G I,P D I K,N D G K,N A B D],[k A A A,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k A F B,k D S T,k D T D,k D D J,k I T Q,k G J S,k A F A,k B F S,k M I D,k E S T,k E T K,k L B I,k A B E,k E D S,k E O S,k D E G,k M I E,k E S O,k G B S,k G R D,k M G S,k I Q Q,k K I O,k D E M,k B D F]), ([P B F M,P B E G,P E J L,P G K O,N D E G,N O Q R,P J K O,P O R S],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k E Q D,k B F T,k B K D,k G J S,k F A R,k B F S,k E T A,k G B G,k K I M,k K I O,k E R E,k D T F,k K J T,k A I Q,k G B I,k F T S,k E T E]),
  ([N A B E,P J K O,P E J L,P G K M,P E G L,P G K O,N D E G,N O Q R,P O R S,N E G I],[k A A B,k A A D,k A A F,k A A G,k A A I,k D E G,k E Q D,k G J S,k M I G,k B F E,k E T A,k I O Q,k I O S,k G J J,k B L M,k A I O,k D R O]), ([N G L M,N E F M,N L M S,P D E F,P A D E,P G K O,N D E G,P O R S,N O Q R],[k A A G,k A A I,k M E O,k M F A,k K R T,k K T R,k E R E,k E R Q,k M G M,k L A I,k D T M]),
  ([N I K O,P G K R,P E J M,N E F R,N B F M,P B D G,P D I K,P G L M,P D E F,P B D E,N D E G,P G K O,N O Q R,N K O R],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k I O I,k I O A,k I O D,k E R E,k B Q E,k D J D,k E O T,k B O L,k I T Q,k E Q D,k B F T,k B K D,k G J S,k F A R,k A L R,k I T S,k E R Q,k E S B,k I O Q,k B F S,k I B G,k K O M,k G L K,k F I O,k D O I,k J T G,k J T L,k J Q G,k E T E,k E D J,k G J K,k I O F,k K S K]), ([P I K O,N D G L,P B D E,P L O Q,P E G L,P O R S,P D I K,P D E F],[k A A D,k A A F,k A A G,k A A I,k J D Q,k G J S,k K I M,k J T I,k E T A,k F O J,k K O R]),
  ([N B F M,P G K O,P D E F,P A D E,N D E G,P O R S,P E J M,N E F R,P B D G,P D I K,P B D E,N O Q R,N L M S],[k A A D,k A A F,k A A I,k I O A,k I T Q,k B F T,k G J T,k M I J,k G M L,k E T L,k I O I,k I O Q,k M I L,k E R E,k M I K,k M G M,k D O R]), ([P O R S,N L M S,P B D E,P D I K,N D E G,N E G I,N A B D,N E F L],[k A A A,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k A L G,k D F K,k D T E,k E I B,k I T M,k I T Q,k B F T,k G J S,k G J T,k K G T,k K I A,k F A L,k A L F,k K Q L,k A D G,k A F B,k E T A,k E T K,k L B L,k B S D,k B G Q,k B A S,k D D G,k F I R,k A D F,k A F A,k E O T,k G Q M,k M G R,k E A Q,k I T S,k M I A,k E D R,k E D T,k M I F,k M I I,k M I M,k A B B,k G B G,k M I G,k F G L,k F G O,k K I M,k K L G,k E R E,k E R Q,k K J T,k K O B,k F E S,k D O R,k J Q Q]),
  ([N L M S,N D E G,P D I K,N A B D,P B D E,N E G I,N E F L],[k A A A,k A A B,k A A D,k A A F,k A A I,k M E O,k M F A,k A L G,k D F K,k D S T,k D T B,k D T E,k E I B,k M I O,k E Q G,k I T M,k I T Q,k G J S,k G K B,k K I A,k A L F,k B F S,k K Q L,k E S M,k F A G,k E T J,k E T K,k E T T,k B A S,k D D G,k F I R,k K L I,k K M I,k K T S,k M G R,k B B I,k B J R,k B B K,k I T S,k B J S,k J T G,k F I T,k E T E,k K E M,k K E Q,k K S S,k J Q G,k D T F,k G L L,k E O S,k L B I,k B Q L,k F A R,k K J O,k G B I,k A J S,k I O I,k I M D,k J K J,k D D O]), ([N O Q R,N E F M,N D G K,N D E G,N F S T,P M Q R,P O Q S,N I O Q,N I K O],[k A A B,k A A D,k A A F,k A A G,k A A I,k E S K,k E R E,k E Q D,k B F T,k G J S,k K G T,k K R O,k G M K,k K R I,k D T K,k L B T,k J R Q,k E E A]),
  ([N D E G,N E F L,P D I K,P B D E,N A B D,N E G I],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k A L G,k D F K,k D S T,k D T A,k D T B,k D T D,k D T E,k M I Q,k I T M,k I T Q,k E I A,k E Q D,k B F T,k G J S,k K G T,k K I A,k A L F,k B F S,k B K I,k K Q L,k G K Q,k B R L,k E S T,k E T J,k B G Q,k G Q B,k K O I,k K O O,k B A S,k D D G,k G L S,k F I R,k B R K,k F I K,k F I O,k M G R,k B D M,k J A E,k I T S,k F R E,k B F E,k F L K,k G A A,k J T K,k K E O,k B F D,k J T M,k A E G,k A I Q,k E R R,k E R S,k F I T,k K R S,k D E G,k K D M,k D A S,k K R L,k F F K,k K S I,k K S J,k K T F,k I L R,k E S L,k E S O,k M I R,k G R D,k L B I,k L E B,k E D S,k E R M,k J Q Q,k G M M,k D I F]), ([P L M S,N I K O,P D E G,P B D E,P E I J],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k E Q D,k B K D,k K G T,k B F S,k G A M,k G L S,k L T R]),
  ([N G J L,N I K O,P D E G,P B D E,P O Q R,P D I K],[k A A D,k A A E,k A A F,k A A G,k A A I,k M E O,k M F A,k J A E,k E M L,k G A G,k G J S,k G K B,k K G T,k A L I,k E S T,k L B I,k E T T,k F O T,k F Q A,k E K F,k B E G,k F O S,k L T R,k M I T,k F F T,k G A T,k G R R,k D F O,k K B L,k E S O,k G B S,k L D L,k I R A,k E L G]), ([P B F J,N L M S,P O Q R,P B D E,N D E I,P G J L,N E F M,P D E G],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k E Q G,k B K D,k G A G,k G J S,k G K B,k K G T,k B F S,k E S T,k L B I,k E T T,k F F T,k I O T,k E O S,k G A T,k G R R,k G B F,k D F O,k J Q S,k K I Q,k D F Q,k E Q J,k F Q A,k L D L,k K B L,k E S O])
]
private def rs20 : List (List Lit × List Cid) := [
  ([P Q R S,P G J L,P O Q R,N L M S],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k L D L,k B K D,k G J S,k E Q J,k B F S,k E S T,k K I Q,k G R D]), ([P J L O,P I Q R,N A B D,N G M O,P J K O,P A I K,P B D E,P D I K,P D E G,N I L O,P O Q S,P G J L],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k G R I,k B R D,k B K D,k G J S,k G K B,k K G T,k E K Q,k E S B,k B F S,k E S T,k E T T,k B G S,k K I K,k B E K,k K I Q,k G M E,k G B F,k A J M,k A J S,k I O B,k I J I,k I M D,k J R F,k D D Q,k K B L,k A M M,k A M O]),
  ([P F M O,P I Q R,N J L R,N A B D,P D I K,P G L M,P B D G,P O Q R,P L O Q,P O Q S],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M F A,k B I O,k E Q D,k G J S,k K G S,k G B D,k E S T,k L B I,k G M Q,k I M D,k G B F,k E O S,k D D Q,k I O I,k J L E,k J D R,k I O L,k D D R]), ([N B F M,P I Q R,N A B D,N J L R,P D I K,P B D J],[k A A B,k A A D,k A A F,k A A G,k A A I,k E Q D,k K G T,k I O L,k B G S,k J L E,k B G R,k D D Q,k A J S,k I M D]),
  ([N B F L,N D G J,P I Q R,P M S T,P B F M,N A B D,P A I K,P D I K],[k A A A,k A A D,k A A F,k A A I,k M E O,k I B B,k I M D,k B K D,k D A T,k F G O,k D D Q,k B F S,k F G M,k J K I,k K L F,k K O A,k E R D]), ([N B D I,P I Q R,P B D E,N J L R,N E J K,P D E G,P B E F,P M S T,P B F M,N D G J,N D E I,N A B D],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k A F K,k D D Q,k B O K,k E M B,k E Q D,k G A G,k J K I,k E R D,k B F R,k K O A,k F G O,k A B E,k G R R,k D E L,k D F Q,k K B L,k F Q A]),
  ([N I K O,N E F M,P D E G,P D I K,P B E F,N A B D,P O Q R,P B D E],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k A F I,k M J A,k B O L,k E Q D,k B K D,k G A G,k G J S,k G K B,k K G S,k B L O,k F R B,k B F S,k E S T,k L B I,k E T T,k B L M,k B G D,k G L S,k B Q A,k D J B,k E K F,k E O S,k E R F,k G M E,k F O R,k G O B,k E T K,k M J D,k F O S,k E R L,k E S O,k M J B,k M J E,k E Q J,k G M Q,k M J F,k J R B,k K I O,k A R D,k E D G,k A R B,k D D R,k M J G,k M J I,k M J J,k I J R,k K L D,k F G I,k G R R,k D F O,k D F Q,k K B L,k F Q A]), ([P I K O,P O Q R,P B D E,P D E G,P D I K],[k A A D,k A A F,k A A G,k A A I,k B K M,k G J S,k K G S,k K I M,k K R T,k K I G,k E L J,k E S T,k B G I,k G B F,k G O B,k A J S,k I O B,k I M A,k J R D,k A M G]),
  ([P O Q R,P D E G,P D I K,P B D E,N A B D,N E F L],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k A F I,k M J L,k I T M,k E Q D,k B K D,k B K J,k G A G,k G G Q,k G J S,k G K B,k K G S,k K G T,k M J A,k B F S,k B K I,k I I O,k L B I,k E T T,k B L O,k F R B,k G L S,k F O Q,k M J K,k B Q A,k E K F,k E O S,k G M E,k B L M,k E T K,k M J D,k F O B,k F O E,k F O F,k I O A,k F O S,k F O R,k E R L,k E S O,k K I O,k K O E,k B D F,k E D G,k K A S,k M J J,k K M B,k D F O,k I J R,k G R R,k F F T]), ([P G J L,P B F M,P D E G,N A B D,P B D E,N O Q R,P D I K],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A I,k M E O,k A F I,k B K E,k B L A,k E Q D,k F A J,k B F T,k B K D,k G A G,k G J S,k G J T,k K G S,k K G T,k F A R,k F O Q,k B L O,k F R B,k B F S,k E T L,k B L M,k G L Q,k G L S,k G K S,k F O R,k E T E,k E T K,k L B M,k B O G,k G B I,k G M F,k E J I,k E Q A,k E Q S,k B J E,k K J M,k K J R,k B K O,k K J Q,k K J S,k K I M,k E K K,k E Q M,k G L J,k A R D,k E D F,k A R M,k E R E,k F O S,k G M T,k K J T,k K K B,k E D T,k L B F,k E S M,k B Q J,k J S F,k K J O,k D F M,k A Q O,k G R R,k D D O,k F F T,k I J R]),
  ([P A B F,N I K O,P B D E,P D E G,N G J L,N E F L,P B F L,P L O Q],[k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k F G F,k E I A,k E M L,k K G T,k F A L,k E I E,k A J S,k F F T,k F G L,k I J G,k K M E,k E I O]), ([N B F J,P K O Q,P B F M,P Q R S,P B D I,P D I K,P B D E,P D E G,N G J L,N I K O],[k A A A,k A A B,k A A D,k A A G,k I J R,k L T R,k A S R,k F R R,k B E K,k E J S,k E K O,k K K B,k F R T,k G B I,k E T E]),
  ([N I K O,P B D I,P D E G,P B F M,N G J L,P B D E,P D I K,N E F L,N O Q R],[k A A D,k A A F,k A A G,k A A I,k M E O,k E R E,k B O L,k F R R,k F R S,k I M D,k E I A,k E M L,k B F T,k G A G,k K G T,k F A R,k E S B,k E O A,k E T T,k B G Q,k M J R,k M J Q,k F O Q,k G A K,k G A M,k G A Q,k G A T,k G R R,k E T E,k E T K,k L B M,k E I O,k K S R,k G B I,k G B B,k F O O,k E R Q,k K J M,k K J T,k L A G,k E K K,k E J F,k F O S,k L B L,k D F M,k E S M,k K A O]), ([P I K O,P B F M],[k A A D,k A A F,k A A G,k A A I,k M E O,k G J S,k G K K,k K I M,k E T A,k F A G,k G B G]),
  ([P B F M,P D E G,P B D E,P D I K,N E F L,N A B D],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k M J T,k M J M,k E I A,k E Q D,k B K J,k G G Q,k G J S,k G K B,k K G T,k F A L,k E R E,k M J O,k B K I,k I I O,k E T T,k B G Q,k J A E,k M J S,k F O Q,k A L I,k A F K,k F Q A,k D Q F,k D Q G,k L T R,k M I T,k J O R,k F F T,k G A K,k G A T,k G B A,k F O O,k A B E,k E T E,k D E K,k B S A,k K B K,k K S K,k E S M,k E J F,k L B L]), ([N E F L,N E G I,P D I K,P B D E,N A B D],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M I S,k E I G,k E I A,k E Q D,k G J S,k G K B,k K G S,k K G T,k M J M,k M K A,k B F S,k E L J,k E S T,k E T T,k B G F,k F A R,k A J S,k I O B,k I O T,k I M A,k I M D,k I J G,k A M G,k D D O,k J O R,k G L Q,k G L S,k G M E,k E T E,k L B M,k G O E,k E Q A,k B M T,k J S J,k J R D,k A M R,k E R E,k D D R,k J S L,k I O L,k E B B,k J L D,k L B L,k E S M])
]
private def rs21 : List (List Lit × List Cid) := [
  ([P K O Q,N L M S,N D G K,P G I O,P E F M,P M Q R],[k A A D,k A A F,k A A I,k M E O,k M F A,k B F T,k G J S,k L B I,k F A R,k G I M,k K J O,k K J T,k B Q L,k E D T,k E S M,k L B L]), ([P G J L,N D G K,N A B D,N B F M,P D I K,P E F M,N I K O,P G I O],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k E Q D,k B K D,k G J S,k G K B,k B F S,k E S T,k E T T,k G L Q,k G L S,k G M E,k E T E,k M K D,k E O S,k E R E,k G I K,k M J D,k K I O,k E S O,k A R B,k M J G,k D D R]),
  ([N B F M,N I K O,P G I O,P B D G,P D I K,N A B D,P E F L],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k E Q D,k K I G,k B K J,k G J S,k G K B,k K G T,k A J S,k B B D,k I O M,k B K I,k E S T,k E T T,k I M D,k A I K,k I M B,k D D Q,k M K E,k J A E,k A G L,k I J B,k I M R,k G G T,k G I B,k G I F,k E T E,k J L E,k M K D,k E S O,k E R E,k G J M,k L D L,k J R L,k E G F]), ([N L M S,P Q R S,P E F L,P D I K,P G I Q,P O Q R,P B D G],[k A A B,k A A D,k A A F,k A A G,k A A I,k L D L,k M J D,k G J S,k K G T,k E Q J,k K I S,k J A E,k E S T,k G B S,k G J M,k I Q O,k J R L,k I J B]),
  ([P L M S,P B D G,P D I K,P E F L],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k E Q D,k B K D,k K G T,k B F S,k B G S,k G I B,k G L S,k B G R,k J A E,k F S O,k I J B]), ([N K O Q,N O Q R,P E F M],[k A A D,k A A F,k A A G,k A A I,k M E O,k B S T,k E R E,k G J S,k F A G,k K I M,k E T A,k G I L]),
  ([N B E F,P J K O,P K O Q,P B D G,P G I O,N L M S,P E F M,P Q R S,P E J L,P D G J],[k A A B,k A A D,k A A F,k A A I,k I J B,k E Q G,k G G Q,k G J S,k K G T,k G G S,k D E D,k G G T,k F F G,k E T E,k M K D,k I J M,k I J Q,k K A D,k I M S,k F F O]), ([P J K O,P K O Q,N D E F,P E F L,P B D G,P G I O,N L M S,P Q R S,P D G J],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k E Q G,k K I G,k G J S,k K G T,k F A L,k B B D,k B A J,k M K K,k F S K,k F S L,k F S T,k D S Q,k E T E,k K K B,k B J K]),
  ([P I O R,P D G J,P B D G,P E F M,P G I O,N G J L],[k A A D,k A A F,k A A I,k M E O,k M F A,k K S S,k K L I,k G K B,k K G T,k F A L,k E T T,k F S T,k G I F,k I J B]), ([P K O Q,P J K O,P E F L,P B D G,P G I O,N L M S,N D E F,P D G J],[k A A D,k A A F,k A A I,k M E O,k M F A,k M K L,k G J S,k F A R,k L B I]),
  ([N G J L,P B D G,P G I Q,P E F L,P D I K,P G I O,N D E F],[k A A D,k A A E,k A A F,k A A G,k A A I,k M E O,k M K I,k J A E,k B L B,k K I G,k G J S,k G K B,k K G T,k B B D,k E T A,k E T T,k M K M,k E S M,k G I L,k L B L,k K I M,k E M G,k M K O,k E R E,k M K G,k E S O,k K K T,k K S T,k F S S,k G I F,k I J B]), ([N K O Q,P G J L,N E G I,N D E G,P B D G,P D I K,N A B D,P E F L],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k D S T,k D T B,k D T D,k M K I,k E O S,k E Q D,k F L O,k G J S,k G K B,k F A L,k B F S,k K I G,k E S T,k E T K,k E T T,k B B D,k M K J,k G I K,k M J D,k K I M,k K I O,k E S O,k M K F,k D T F,k K K T,k K L J,k F T J,k K F A,k F G L,k D E G,k A B M,k F F R,k D F D,k I M T]),
  ([N E G I,P D I K,N A B D,P B D E],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k M K B,k A S J,k E I G,k E Q D,k G F A,k G J S,k K G T,k B F S,k B A J,k B G S,k F Q A,k B G R,k A M E,k B B D,k F M T,k A L F,k A K O,k D D G,k D T B,k D T D,k M K I,k M K Q,k F R B,k G L Q,k M K R,k E T E,k G K J,k L B I,k M K D,k M K F,k F A R,k A R D,k G B I,k L B M,k K J Q,k E Q A]), ([N D G J,P K O Q,P D I K,P E J L,P Q R S,P L Q R,N A B D,N D E F,N L M S,P E F M,P M Q R],[k A A A,k A A B,k A A D,k A A F,k A A I,k E Q G,k I T M,k J A E,k B K D,k G G Q,k G J S,k G K J,k K G T,k G I J,k M J D,k B F S,k L B M,k B O B,k E Q A,k E Q S,k K J F,k K J G,k A R D,k E D F,k A R M,k M K D,k K J I,k A Q O,k D S Q,k D D O,k F S K,k I L S,k D E D,k G A D,k F F G,k J T Q,k I J O]),
  ([P G J L,P Q R S,N A B D,P D I K,P B D E,N L M S],[k A A A,k A A B,k A A D,k A A F,k A A I,k M K S,k M J D,k E Q G,k B K D,k G F A,k G G Q,k G J S,k K G T,k J O S,k J Q A,k B B O,k B F S,k D D B,k L B M,k G J B,k J Q G,k K I F,k F Q B,k E Q A,k E T E,k M K J,k F M T,k G I M,k D F J,k K J R,k E Q M,k M K T,k F R B,k J B G,k D D G,k F J F,k I T E,k I T I,k J T R]), ([N B D G,P Q R S,P J K Q,P B D E,P E L M,N D E F,N A B D],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k D D G,k L I I,k E Q D,k B K D,k G F A,k G G Q,k G J S,k K G T,k J A G,k I T E,k D D B,k D F J,k E T E,k A O D,k F Q B,k F J F,k I T I,k J T R])
]
private def rs22 : List (List Lit × List Cid) := [
  ([P E F J,P B D I,P D I K,P K O R,P B E M,P E J L,N D F J,P J K Q,N E M Q],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k J T R,k F R S,k I L S,k I T T,k E Q D,k G G Q,k E B J,k E T T,k F S K,k D E D,k F F G,k F F L,k I J O,k K D Q]), ([P M Q R,P K O Q,P E F L,N D E J,P B D G,N D E F,P D I K,P E J L,P Q R S,N A B D,N G J L,N K Q R],[k A A A,k A A D,k A A F,k A A G,k A A I,k E Q A,k J A E,k E M L,k F Q T,k G A G,k K G T,k B F E,k A F T,k B G S,k B F D,k F Q B,k B G R,k B A T,k G I M,k K J M,k B Q G,k B Q F,k E D E,k M K Q,k A Q Q,k D G A,k E D D,k A Q O,k B Q D,k D D O,k I L S,k A J F,k G A E,k M L D,k D S Q,k G T M,k I J B,k K K B,k I D S,k F E R,k E A I,k F I E,k G S J,k I S D]),
  ([P L M Q,P D G J,P B D G,P E F L],[k A A B,k A A D,k A A F,k A A G,k A A I,k E Q D,k K G T,k B G S,k G G T,k B G R,k I J B,k F S L]), ([P Q R S,N L M S,P D I K,N A B D,P B D E],[k A A B,k A A D,k A A E,k A A F,k A A I,k M K S,k M L A,k E Q G,k G J S,k K G T,k J O S,k J Q A,k B L B,k J A E,k L B M,k B G S,k B F E,k F Q A,k E M I,k B G R,k B F D,k B B D,k F M T,k M L B,k F Q T,k M L F,k E T E,k G I M,k M L E,k K J M,k M K J,k B Q G,k M K G,k B Q F,k E D E]),
  ([N E F J,P A D G,P O Q R,P K Q R,N D E J,P D G J,P E F L,P B D G,N D E F],[k A A B,k A A D,k A A E,k A A F,k A A G,k A A I,k M E O,k M F A,k G T M,k I J B,k D S Q,k D S R,k F J T,k E Q D,k G J S,k G K B,k B G R,k E S T,k L B I,k E T T,k F E R,k I D S,k E M F,k F L A,k G S J,k F I B,k K L D,k I Q R,k E A J]), ([P D G J,P B D G,P D I K,P E J L,P O Q R,N D E J,P E F L,P K Q R,N D E F,N A B D],[k A A B,k A A D,k A A E,k A A F,k A A G,k A A I,k M E O,k M F A,k F R A,k E Q D,k F Q T,k G A G,k G G Q,k G J S,k G K B,k G K L,k K G T,k B F E,k F R B,k A F T,k E S T,k L B I,k E T T,k B G S,k B F D,k F Q B,k B O T,k E M F,k B G R,k B A T,k E D B,k G I K,k M K Q,k K I M,k A Q S,k D G B,k M K F,k A Q R,k M L I,k A J R,k D D Q,k F S K,k I L S,k D E D,k A J E,k F F G,k F F L,k F F M,k I J O,k J R K,k K D R,k E B K]),
  ([P A B E,P B D I,P J K Q,P D I K,P K Q R,P B E M,P E J L],[k A A B,k A A G,k M E O,k M F A,k E Q D,k F A L,k F F G,k F F Q,k I J O,k K E G]), ([P B E F,P J K Q,P K Q R,N D E F,P E F L],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k E Q D,k G K B,k K G T,k E T T,k F S K,k F S S,k D S Q,k K L D]),
  ([N E F J,P B D J,P M S T,P I Q R,N J L R,P E F L,N A B D,P K Q R,P J K Q,P D I J,N D E F],[k A A B,k A A G,k D S Q,k M L L,k E Q O,k E Q D,k K L D,k D E F,k I J D,k K F A,k D D Q,k F F R,k J L E,k I M R]), ([N B E M,N J L R,P I Q R,N A B D,P D I K,P B D J,P E L M],[k A A B,k A A D,k A A G,k A J F,k E Q D,k I L S,k I M R,k D D Q,k J L E]),
  ([P B D G,P I Q R,P E G I,N A B D,P D I K,P K Q R,N D E F,P O Q R,N D E J],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k A S J,k I T M,k I T S,k E Q D,k B K D,k B K J,k G F A,k G G Q,k G I S,k G I T,k M K I,k M L J,k B F E,k B B O,k B F S,k E S T,k L B I,k E T T,k E T K,k A O E,k J A E,k B F D,k E O S,k G J A,k G J F,k J Q G,k B O J,k G I K,k E R D,k K I O,k A R D,k E D G,k A R B,k M L L,k D D R,k D E D,k M L M,k M L O,k F F R,k M L K,k K E S,k D D Q,k J K A]), ([N Q R S,P D I K,N A B D,P B D E],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k M K S,k E Q D,k B K D,k G F A,k G G Q,k G J S,k K G T,k E S O,k F A I,k F A R,k J O S,k J Q A,k D D B,k E S T,k B G S,k L B I,k B F E,k F Q A,k F Q B,k B G R,k E O S,k B F D,k F M T,k D F J,k M L Q,k D D G,k I T E,k I T I,k J A G,k J R K,k A O D,k F J E]),
  ([P D I K,N A B D,P B D E],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M K S,k M L R,k E Q D,k B K D,k K G T,k J O S,k M L G,k G I B,k K M S,k M K I,k F O A,k D D G,k I T E]), ([P K Q R,P Q R S,N E F J,P E F L,P F J K,P B D I],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k B A M,k G O M,k E Q D,k G J S,k E E K,k B G S,k L B M,k I J D,k B G R,k F S O]),
  ([N I K O,P E F L,N E F J,N D I K,P F J K,P B D I],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k B A I,k B A M,k D G I,k E E S,k E Q D,k B K J,k G J S,k B F E,k B G S,k L B I,k B F D,k B G R,k F A R,k B A T,k M L T,k E F B,k K J M,k G I M,k E T E,k F K Q,k G K M,k G T O,k E F F,k A S M]), ([P E F L,N E F J,N D I K,P F J K,P B D I],[k A A A,k A A D,k A A F,k A A G,k A A I,k M E O,k M M A,k B G M,k G J S,k G K K,k K I M,k K I J,k E T A,k F A G,k B B D,k G I L])
]
private def rs23 : List (List Lit × List Cid) := [
  ([N B E F,P O R S,N I L O,P B D I,N E F J,N E F L],[k A A B,k D O B,k I J D,k I K M,k E E L,k E F I,k G Q F]), ([N D I J,P O R S,N I L O,N D J L],[k A A B,k A A D,k A A F,k A A I,k A S K,k E E L,k K G T,k E F I,k G Q F]),
  ([P L O R,P D I J,P B D I,P I K O,N D E G],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k M J T,k E Q D,k G K K,k K G S,k K G T,k K I M,k K R T,k B T L,k F A G,k G I L,k G M S,k G Q F,k D T O,k K R R,k I O Q,k J Q G,k I J F]), ([P I K O,P Q R S,N D E G,N E F J,N E F L,P B D I,P B D G,P B D J],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M J T,k E I A,k E Q D,k B K D,k B K J,k G J S,k G J T,k G K J,k G K K,k K G S,k K G T,k K I M,k K R T,k I O L,k B F S,k E S T,k E T A,k F A G,k B G Q,k I O I,k G R D,k K O R,k G Q M,k E T L,k K R S,k G K S,k M M D,k M M E,k M M F,k E E G,k E F I,k E G G,k G M R,k G M A,k F A F,k D T G,k F T D,k I O O,k J T I,k I K T]),
  ([P O R S,P K O R,N K M S,N D I O,P G I O],[k A A B,k A A D,k A A F,k A A G,k A A I,k G L I,k E Q D,k G J S,k K G T,k E F M,k L B L,k L D G,k G Q B]), ([N J L O,P D I J,N D I K,N E F M,N I K O,P B D G,P I K Q,N D E G,P Q R S,N E F Q,N D E J],[k A A B,k A A D,k A A F,k A A G,k A A I,k D G I,k E A L,k B R B,k E Q D,k F Q T,k G G Q,k G J S,k K J M,k E A Q,k J T K,k A D S,k J Q B,k E T E,k F M J,k G B I,k G J K,k G O E,k I O S,k K S I,k D T R,k I F G,k L S T,k E D J,k J Q G]),
  ([P G J M,P B E J,P F M Q,P Q R S,N E G I,P L O R,P J L O,N D E J,P E G J,N B F M,N E F Q],[k B D Q,k I O O,k J T D,k B D O,k D E G,k L B A,k I E R,k F M J]), ([P D I J,P B D K,P E L M,N E F Q,P Q R S,P I K Q,N E G I,N D E J,N D E G,N D I K,N E F M,N I K O,P B D G],[k A A D,k A A E,k A A F,k A A G,k A A I,k M E O,k M F A,k D S T,k D T A,k D T B,k B B B,k A T A,k B Q A,k D G I,k E E T,k M M J,k G J S,k G K A,k G K B,k K G T,k K J M,k F A L,k B F S,k B Q O,k E G J,k B S F,k B S G,k B G Q,k G L K,k F M A,k G A Q,k J T L,k G Q F,k K M E,k K M M,k D T F,k G S O,k I L D,k E F L,k F G L,k F G Q,k K T S,k M M K,k K S I,k G Q O,k E T E,k G K M,k I R L,k J T G,k E F F,k I L A,k I A S,k I A B]),
  ([N K Q R,N E F J,N D E F,N A B D,N D I K],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k A K Q,k D S Q,k D S R,k D D M,k E F B,k A S I,k E Q D,k A Q K,k B K D,k B K J,k G F A,k G J S,k G J T,k G K A,k G K B,k F A I,k F A L,k M M B,k K J M,k D D R,k A Q L,k D D J,k B F S,k A K O,k E G J,k B S D,k A L A,k J O S,k M M G,k E E Q,k E B D,k D T B,k A T A,k B Q A,k E E T,k G K I,k A S T,k B S F,k B S G,k M M I,k D D T,k E F L,k I K O,k K L I,k K M I,k F S T,k F T B,k J A T,k M M L,k A Q G,k A S K,k E E J,k E E L,k E F F,k G L K,k J T L,k G K M,k D T F,k I L D,k E T E,k G B I,k G Q O,k M M K,k E D M]), ([N Q R S,N B F M,P B E F,N E G I,P E G J,P B D K,N D E F,N D I K,N D E J,P J L O],[k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k A L K,k B R D,k A Q K,k G J S,k K G T,k E S O,k F A O,k F A R,k F A L,k D T D,k D T E,k A G R,k E G J,k E S T,k B G S,k L B I,k K L J,k K Q L,k G Q L,k E E S,k F S T,k E A Q,k K R S,k M D R,k J Q G,k I O F,k I O O,k E D K,k D E G,k F F B,k I E R,k K D L,k I L D]),
  ([P Q R S,P J K O,N D I K,P F J K,P K Q R,N D E G,N E F J,P B D I,P B D G,P B D J],[k G O M,k M L T,k B Q S,k M M G,k E E S]), ([P J L O,P E G J,N D I K,P B D K,N D E F,N D E J,P K Q R,N E F J,P B D I,P B D G,P B D J],[k A A D,k A A E,k A A F,k A A G,k A A I,k M E O,k A L K,k D S Q,k B Q O,k G J S,k M M B,k M M Q,k E G J,k J O S,k F A R,k I K O,k G O K,k M M O,k E E S,k M D I]),
  ([P E G J,P K Q R,N D I K,P B D I,P B D K,N D E F,N D E J,N E F J,P B D G,P B D J],[k A A B,k A A D,k A A E,k A A F,k A A I,k M E O,k M F A,k A L K,k D S Q,k M M R,k G J S,k M M B,k E E L,k E Q K,k J O S,k J O T,k M M F,k D T B,k A T A,k E E S,k L B I,k E F J,k F A R,k K S A,k G O M]), ([N E F J,N D E F,N D I K,N A B D],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A I,k M E O,k A K Q,k D S Q,k D D M,k M M M,k A S I,k E Q D,k A Q K,k B K D,k B K J,k G F A,k G G Q,k G J S,k G K B,k M M B,k G K L,k D D R,k B Q M,k D D J,k B F S,k A K O,k D S O,k E G J,k E S T,k E T T,k A T D,k D G J,k G L D,k A T B,k B O J,k D E A,k E R D,k I K O,k M M S,k D T F,k D T G,k D T J,k G L M,k G L S,k K O A,k E A J,k E E K,k E T K,k L B M,k I J F,k F T A,k F A R,k D S S,k G O B,k F M G,k G B F,k D T Q,k I O R,k I E Q,k G S K]),
  ([P O Q R,P E F M,N D I K],[k A A D,k A A F,k A A G,k A A I,k M F A,k G J S,k E S T,k L B I,k G I K,k E E S,k K I M]), ([P E F J,N D I K],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k E Q D,k G J S,k K G T,k G G T,k G I B,k J Q D,k E T E,k M O A,k F A R,k G I M,k L B M,k K J M,k E F B])
]
private def rs24 : List (List Lit × List Cid) := [
  ([P E F M,P Q R S,N D I K,P D E F,P B D E],[k A A B,k A A D,k A A F,k A A G,k A A I,k F O D,k F O F,k E Q D,k G J S,k K G T,k K J M,k K O I,k E F B,k L B M]), ([P K Q R,P Q R S,N E G I,P B D E,N D I K],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k E I G,k E Q D,k G J S,k G J T,k G K B,k G K L,k K G T,k B F S,k L B M,k B S D,k B S K,k A T D,k G A M,k G L S,k G Q B,k E E Q,k G Q G,k G K I,k E I Q,k L D I,k I J G,k E F R,k D T D,k G L J]),
  ([P E G J,P L M S,P B D E,P Q R S,N A B D],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M F A,k M L S,k E Q D,k B K D,k B K J,k G F A,k G J T,k K G T,k A Q K,k A S I,k D D M,k M O B,k B R L,k B B M,k G K Q,k D D B,k B S D,k B G S,k F L S,k G A M,k G Q B,k K M S,k K O I,k K O O,k A Q L,k D D J,k D D R,k M M T,k B R K,k E F F,k E E Q,k I J G,k I J I,k A F A,k F O A,k F O F,k F O J,k A S M,k G K I,k J O S,k M M G,k D F K,k D T B,k M O E,k A T A,k D G I,k E A B,k E E S,k E E T,k E F B,k A S T,k A D S,k G S O,k L D G,k D D T,k E F M,k K M I,k K T S,k F G Q,k F K F,k A L R,k E B D,k M M L,k F J D,k M F J,k J S R,k I K T,k G Q O,k I A B,k E R R,k I A S,k I R L]), ([P L M S,P Q R S,P B D E,N A B D],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M L S,k M O F,k B T M,k E Q D,k B K D,k B K J,k G A G,k G J S,k G K A,k K G T,k D D M,k B F S,k G K Q,k G L A,k E S T,k E T A,k B G S,k G A M,k G Q B,k G L S,k B O F,k E F F,k E K O,k D T G,k E I O,k E I Q,k J O R,k I L I,k B E K,k G Q G,k I J I,k L T R,k E T R,k D F L,k E A E,k G K J,k G K K,k L E B,k G R R,k K M G,k F A G,k E S B,k F G Q,k G Q M,k G Q E,k E I S,k F A F,k I R O,k D A S,k E Q R]),
  ([N G J L,P L O Q,N E G M,N E G J,P A D E,N B F Q,P J O Q,P B D I,N D G L,P I K O],[k A A D,k A A F,k A A G,k A A I,k M E O,k D I D,k E I M,k E I O,k J O R,k B K J,k G J S,k G K K,k K G T,k K I M,k G K S,k E T A,k F A G,k B G S,k F M I,k G Q F,k G Q M,k D S L,k E E G,k E F I,k E I S,k I R R,k I L I,k I E T,k A B F,k I B D,k D E J,k E B F,k A J A,k I R M]), ([P I K O,P Q R S,P B D I,P B D E,P B D G,P B D J,N E F J,N E F L],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M J T,k M M G,k E I A,k E Q D,k B K D,k B K J,k B K M,k G A G,k G J S,k G J T,k G K K,k K G S,k K G T,k K I M,k K R T,k I O B,k I O L,k B F S,k E S T,k E T A,k F A G,k B G F,k B G Q,k I O T,k I O I,k G R D,k F M I,k G L I,k G O D,k G Q M,k I J G,k E T L,k J R D,k G K S,k B O G,k M M E,k E Q S,k I O J,k E K D,k I J I,k D F L,k E A E,k E A G,k G R R,k K M G,k F G Q,k M O I,k G L Q,k G M A,k I Q B,k E T E,k E G G,k G O E,k G M S,k J S I,k J S K,k E F J,k I Q D,k I Q F,k I O S,k I F A,k E A L,k G S S]),
  ([P G J L,P D E G,P I K Q,P B D E,N I K O,P Q R S],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k B Q A,k E Q D,k B K D,k G J S,k G K A,k K G T,k K J M,k B L O,k B F S,k B S F,k B G S,k B G D,k G L Q,k G M A,k E T E,k E J T,k G B I,k G O E,k A J M,k I O B,k I J I,k J S G,k E A B]), ([N B F M,P B G J,P I K Q,P Q R S,P K O R,P B D E,N I K O,P D E G,P B E J,P I K M],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M O K,k E Q D,k B K J,k G J S,k G K B,k I Q A,k K G T,k K I D,k K I E,k K J M,k I O S,k E L J,k E T T,k I O T,k A J S,k G L D,k I J G,k L T R,k I M A,k B O J,k B E J,k E A A,k K B F,k E K O,k D F R,k G K M,k G S B,k E T E,k F M J,k G Q O,k I E T,k E I T]),
  ([P D E G,N I K O,P B D E,P Q R S,P I K Q,P K O R,P I K M,P B D K,P B D G],[k A A B,k A A D,k A A F,k A A G,k A A I,k M O K,k A F F,k E Q D,k B K J,k G J S,k K G T,k K J M,k E G J,k I L J,k A I O,k M O L,k G B I,k E T E,k F T S,k G A K,k G K M,k L T R,k E K O,k B E J]), ([P B F M,N D J L,P A D I,N B F J,P F M R,P F M Q,P Q R S],[k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k G B I,k B K J,k G J S,k F A L,k E T E,k F G L,k G K M,k G S O,k E F F,k A S K]),
  ([P L M Q,P E L M,P A D I,P Q R S,P F Q R,P E G J,N A F J,N B F L,P B D K,N E F Q,P G L M],[k A A D,k A A F,k A A G,k A A I,k J T G,k B K J,k G J S,k G K M,k E G J,k E F F,k I L A,k I A T,k I A B,k F G Q,k I A S,k I R L]), ([N G J L,P I K Q,N E G I,P E I K,P Q R S,P A D I,P B D K,N E F Q,P G L M,N D E G,P B D G,N E F S,P B D J,P I O R],[k A A D,k A A F,k A A G,k A A I,k M E O,k D T B,k D T G,k E M L,k G J S,k G K B,k K G T,k K J M,k K I G,k K L I,k K M I,k K S S,k E G J,k E T T,k B G S,k F M E,k F S G,k G A T,k K E Q,k M O O,k I L D,k A J S,k I O I,k A L R,k E B D,k M O Q,k E T E,k F M J,k G Q O,k J S R,k K S I,k I E R,k I O O,k D E G]),
  ([P Q R S,N A B D,P B D E],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M F A,k M L S,k M O G,k E Q D,k B K D,k G J S,k G J T,k G K A,k K G T,k A Q K,k A S I,k D D M,k M O B,k B F S,k E T J,k E T K,k L B M,k B S D,k B G S,k A Q L,k D D J,k D D R,k M M T,k E F B,k E E Q,k B G R,k M O D,k F M T,k J Q E,k M O J,k A T A,k B Q A,k D G I,k E E T,k A S T,k B S F,k A D S,k L B L,k D D T,k E F L,k M O M,k A D K,k A L D,k D T B,k E A B,k K L I,k K M I,k K T S,k B J R,k F I M,k B J S,k F I T,k M O R,k F K A,k G M A,k A L J,k E E L,k M M J]), ([P G J L,P E G M,P A D I,N A F M,N B F M,P B D I,N D E J,N E F M],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k E Q D,k B K D,k G K B,k J Q G,k B F S,k E T T,k G M E,k E A O,k E E O,k I O S,k I J F,k G S K,k I E Q]),
  ([N D E G,N A F M,N E G I,P B D K,P G J M,N B F M,P L Q R,N E F R,N D G J,P A D I,P B D I,N E F M,N G M O],[k A A D,k A A F,k A A G,k A A I,k A L J,k D T Q,k G J S,k B D O,k M O T,k E G J,k D T G,k E D K,k I O O,k K D L,k D E G,k I L D,k I E R]), ([N A B D,P B D E],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k M L S,k M O S,k E Q D,k B K D,k G J S,k G J T,k K G T,k A Q K,k D D M,k M O B,k D B L,k F A I,k F A O,k F A R,k B F S,k E G J,k E L J,k E S T,k B S D,k B G S,k D D J,k M M T,k D B J,k G K L,k L B I,k M O A,k E E Q,k B G B,k B G R,k G Q L,k A T D,k D G J,k E E S,k F A F,k J Q E,k G O B,k A T B,k K I M,k K R S,k M D I,k M D R,k D E A,k K Q K,k A J M,k A J S,k I O F,k I Q A,k F O L,k I M A,k M Q A,k I O B,k J R D,k B E S,k E A D,k B E R,k I J I,k D F S,k E K A,k G S B,k G M D,k I E T,k I L J])
]
private def rs25 : List (List Lit × List Cid) := [
  ([N Q R S,N D I K,N A F M,P A B D,N E G I,P E G J],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k E Q D,k G J S,k K G T,k F A I,k F A R,k E S T,k B G S,k G K L,k L B I,k G Q L,k D L S,k E E S,k G S F,k K R S,k I F M]), ([P B D I,P Q R S,P I K Q,P E G J,N A F M,P A B D,N E G I],[k A A B,k A A D,k A A F,k A A G,k A A I,k G S F,k E Q D,k B K J,k G J S,k K G T,k I F M,k B G S,k I F R,k K S I,k I A A,k G Q O,k A S M,k E T E,k E F F,k G K M]),
  ([P A D I,N E F J,N G J L,N A F M,N E G I,P B D E],[k A A A,k A A D,k A A E,k A A F,k A A G,k A A I,k M E O,k M Q B,k B L B,k E M L,k B K J,k F L O,k G J S,k G J T,k G K B,k K G T,k A A R,k G S A,k E S T,k E T A,k E T T,k B G S,k A L G,k D T F,k G L D,k B G R,k A L F,k A E M,k A D S,k I D E,k I D G,k A A O,k M Q D,k M O E,k D S G,k M Q E,k D L O,k D L R,k D L T,k D M A,k G T O,k G K K,k K I M,k K R R,k K R T,k K M G,k I F K,k F A G,k G R D,k I F A,k F L F,k D S J,k G Q F,k G Q M,k E T L,k D R T,k K R S,k J T I,k I F M,k I B Q]), ([N E F Q,P M Q R,P B D E,P Q R T,P L O Q,N D E M,N L O R,N A E G,P G L O],[k M E O,k M Q B,k J T I,k D B L,k I B O,k D M T,k J E O,k J F B,k F B D,k K E R]),
  ([P E F Q,P F Q R,P G J M,N E F M,P F Q S,P Q S T,N G J L,P B D E],[k A A D,k A A E,k A A F,k A A I,k F L G,k G D R,k M Q B,k B L B,k G G Q,k J A Q,k G R T,k D L A]), ([P I K R,P L O Q,P B D E,P Q R T,P J L Q,N D E M,N L O R,N A E G,P G J M,N E F M,P F Q S,P Q S T,N G J L],[k A A D,k A A F,k A A I,k D I D,k G J S,k K M G,k L A D,k M Q I,k J T D,k M Q G,k B R E,k E T E]),
  ([P I K O,N A E G,N D E J,N E F M,N A D I,P J L Q,N D E M,P B D E,P G J M,N G J L,P Q R S],[k A A D,k A A F,k A A G,k A A I,k M E O,k M Q B,k B K M,k G J S,k G J T,k G K A,k G K J,k G K K,k K G T,k K I M,k K R R,k K I G,k E S T,k E T A,k F A G,k G Q G,k B B D,k G R D,k G Q F,k K O R,k E T R,k E T L,k G Q E,k F A F,k M Q J,k D G K,k I T M,k I T S,k F B A,k J T L]), ([P G J M,P I K Q,P B D E,N E F M,N G J L,P Q R S,N A F M],[k A A D,k A A E,k A A F,k A A I,k M Q B,k B L L,k B L Q,k B L B,k F L O,k G J S,k K G S,k K G T,k K S E,k I E K,k G S A,k B G I,k I F R,k J Q D,k D T F,k B G G,k G T S,k I F M,k B B D,k J O S,k M Q F,k M Q K,k D G I,k I T M,k I T Q,k J E R,k F B A,k F B D,k J T G,k K E R,k E T E]),
  ([P I K O,N G J M],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k E Q D,k G J S,k G K K,k K G T,k K R S,k E T A,k F A G,k B G S,k G Q M]), ([P I K Q,P Q R S,P B D E,N E F M,N G J L,N A F M],[k A A D,k A A E,k A A F,k A A G,k A A I,k M O S,k M Q L,k B L B,k E M L,k F L O,k G J S,k K G T,k K S I,k M Q M,k G S A,k B G S,k I F R,k D T F,k B G R,k G Q O,k G T S,k B B D,k E T E,k J O S,k M Q E,k D L R,k I T M,k I T S,k F B A,k J T K]),
  ([P Q R S,N E F M,N G J L,P B D E,N A F M],[k A A D,k A A E,k A A F,k A A G,k A A I,k M E O,k M O S,k M Q O,k B L B,k E M L,k F L O,k G J S,k G K B,k K G T,k A A J,k I E K,k G S A,k E G J,k E S T,k E T T,k B G S,k I F R,k J Q D,k D T F,k B G R,k G T S,k I A B,k A E M,k B B D,k I D B,k J O S,k D O E,k M Q F,k D G J,k I T M,k I T S,k F B A,k F B D,k J T K,k K E O,k K E Q,k E T E,k K S S,k K E R,k E S M,k B F M,k L B L,k J D E,k D M Q,k J F A,k E R E,k G R D,k L D L,k J Q T,k E M R]), ([N E F M,N A F M,N G J L,P B D E],[k A A D,k A A E,k A A F,k A A G,k A A I,k M E O,k M Q B,k M Q Q,k B L B,k E M L,k F L O,k G K B,k K G T,k A A J,k E S O,k G S A,k E T T,k B G S,k I F R,k D T F,k B G R,k G T S,k I A B,k B B D,k J O S,k D O F,k M Q D,k K S T,k I T M,k I T S,k F B D,k K E Q]),
  ([N Q R S,N A E F,P B D E,P E F M,P G I Q,N G J L],[k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k M Q B,k G J S,k G K B,k K G T,k E S O,k F A R,k E S T,k E T J,k E T T,k K L J,k K S T,k L B I,k G I K,k K G L,k G I F,k K I M,k F D B,k G T J,k D S E,k J O G,k I K L]), ([P J L O,N J L R,P A B D,N A E F,N D E M,N E M O],[k A A D,k A A F,k A A I,k J D G,k K G T,k D M K,k J R L,k G T J]),
  ([N K O Q,P L O Q,P A B D,N A E F,N D E F,N D E M,P Q R S,N I K O],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k B Q A,k E R E,k E O S,k E Q D,k G J S,k K G T,k G J L,k L D L,k E S T,k B F I,k G I B,k G Q B,k J D F,k D G R,k G T J,k L E B,k D M G,k E R M,k G O M]), ([N Q R T,N O Q R,P E F M,P Q R S,P G I O],[k A A D,k A A F,k A A I,k M F A,k E S K,k G K A,k K J O,k E T R,k G I M,k B T Q])
]
private def rs26 : List (List Lit × List Cid) := [
  ([P D E Q,N E M O,N D E M,N A D J,P K R S,P F J K,P E F M,P O R S,P E F L,P B D E],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A I,k M Q B,k B G O,k E Q D,k G J S,k F B R,k F B S,k B A J,k K F F,k E T K,k L B L,k K G E,k E O T,k K O G,k J D F,k D G O]), ([P M Q R,P D J L,P Q R T,P E F L,P B D E,N D E M,P O R S,N B D J,N G J K,P K O Q,P F J K,P E F M,P Q R S],[k A A B,k A A D,k A A E,k A A F,k A A G,k A A I,k M Q B,k G I O,k B G O,k E Q D,k G J S,k K K B,k B G S,k D M F,k E M G,k B G R,k L B L,k J O F,k F D B,k K G K,k K G M,k L B T,k J E S,k E M I]),
  ([N E F J,P K O Q,P K R S,P E F M,P E F L,P B D E,N G J K,P O R S,P Q R S,N A F M,N J L R],[k A A B,k A A D,k A A F,k A A G,k A A I,k M F A,k M Q B,k A E D,k E M E,k E Q D,k G G Q,k G J S,k F A S,k I E K,k A E E,k E T A,k L B I,k D S Q,k I T E,k G R T,k G T J,k D K Q,k D M K,k M R B,k I E I,k M R E,k E T E,k J G O,k F B R,k M R D,k K F G]), ([P K O Q,P O R S,P Q R S,P E F M,P K R S,P E F L,P B D E,N G J K,N A F M,N J L R],[k A A B,k A A D,k A A F,k A A G,k A A I,k M O S,k A E D,k M R F,k E Q D,k G J S,k K G T,k I E K,k E G J,k G G T,k G I B,k J Q J,k J B F,k E T E,k L B L,k A E I,k G I M,k E M G,k I D A,k G G S,k D M Q,k D K G,k J F J,k I E F]),
  ([N J L R,N I K O,P B D E,N A F M,N G J L],[k A A B,k A A D,k A A E,k A A F,k A A G,k A A I,k M E O,k M Q B,k E D L,k M Q R,k E E O,k B L B,k E M L,k G G Q,k G J S,k K G T,k K S R,k A A J,k I E K,k A E D,k F A T,k B A E,k E S T,k B G S,k I F R,k E R Q,k A E E,k I E G,k B A O,k G T T,k I A A,k B F D,k L M O,k D L R,k A O D,k K S S,k I T M,k J A G,k E S M,k D K R,k M Q S,k M R G,k E R E,k M R A,k G J M,k E M R,k M Q T]), ([N K O Q,N B D J,N D E M,P Q R S,P A B D,N A E F,N D E F,N I K O],[k A A B,k A A D,k A A F,k A A G,k A A I,k D S E,k E R E,k M R A,k G J S,k I K L,k E Q J,k E S T,k J D G,k G J M]),
  ([P I O R,N I K O,N A D G,N B D J,N D E Q,P J L R,P B D E,P E F M,P Q R S,P G I O,N I Q R],[k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k M Q B,k B Q J,k G G R,k K L I,k B K J,k G J S,k F A L,k K T S,k K J O,k F L E,k G I M,k G R T,k E T E,k G K M,k J G M,k D S J,k I K I,k I B L,k D F G]), ([N D J L,P F J K,P O R S,N I K O,N B D J],[k A A D,k A A E,k D M J,k I K L,k B Q O,k D S F,k G O L]),
  ([N I K O,N A F M,P B D E,N G J L],[k A A A,k A A D,k A A E,k A A F,k A A G,k A A I,k M E O,k M F A,k M Q B,k M Q R,k M R I,k B L B,k E M L,k B K D,k G G Q,k G J S,k G K B,k K G Q,k K G T,k A A J,k I E K,k A E D,k F A T,k B A E,k E T T,k A E E,k I E G,k G I F,k K O J,k K O Q,k G R T,k B A F,k D G R,k G T J,k I T E,k B B J,k D L A,k L M O,k G S E,k D K R,k B B L,k G T M,k D L R,k M Q S,k F B R,k I T M,k G L J,k M R J,k M R K,k L B I,k E S M,k M R B,k M R L,k J G O,k M R E,k E T E]), ([N A F M,N G J L,P B D E],[k A A D,k A A F,k A A G,k A A I,k M Q R,k M R M,k G J S,k G K J,k K I M,k E S T,k M K J,k G I K]),
  ([P I K O,P A F M],[k A A D,k A A F,k A A G,k A A I,k M E O,k G J S,k G K K,k K I M,k E T A,k F A G,k F M I]), ([P F M Q,P F J K,P K R S,P O R S,P E F M,P E F L,P B D E,P D J L,P Q R S],[k A A B,k A A D,k A A F,k A A G,k A A I,k B B F,k M Q B,k G I M,k E Q D,k G J S,k B B E,k E T A,k E T E,k F B K,k F K G,k J G O,k F B R,k M R D,k K F G]),
  ([P F J K,P Q R T,P O R S,P B D E,N G J K,P D J L,P E F L,P E J L,P K O Q,P E F M,P Q R S,P G I R,P K R S],[k A A B,k A A D,k A A F,k A A G,k A A I,k M F A,k M Q B,k M R R,k E Q D,k G J S,k K K G,k K K B,k K K K,k F E G,k E M G,k M R E,k L B L,k F B M,k K E T]), ([P D E M,P K O Q,N D E L,N K O R,P Q R S,P F K O,P E F J,P B D E],[k A A B,k A A D,k A A F,k A A G,k A A I,k M O S,k E Q D,k K G T,k F B K,k F B M,k F K O,k J T S,k J T T,k E Q M,k I A I,k K F B,k D M Q,k J E Q]),
  ([N O Q R,P E F M,P B D E,P G I O,P G I R,P Q R S,P O R S,N G J K,P D J L,N I K O],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M K J,k M Q B,k M R B,k A S L,k G L I,k E Q D,k K I G,k G J S,k K G T,k A A J,k F A T,k A S M,k B Q B,k F E G,k B B A,k E R Q,k A G T,k F B I,k D L R,k A M T,k I T M,k F E R,k M R S,k D O A,k G G T,k G I B,k E T E,k L B L,k G I M,k K K F,k M R T,k J B F,k A O I,k D K G,k A O G,k A I A,k D M Q,k J F A,k J F J,k F L L,k I E F]), ([N D E M,P O Q R,P Q R S,P D J L,N I K O,P A B D,N D E F],[k A A B,k A A D,k A A F,k A A G,k A A I,k M F A,k E Q D,k G J S,k K G T,k F E G,k J A T,k E S T,k L B I,k B G S,k M O A,k G J M,k M R J,k B G R,k I T M,k J D G,k F K S,k E Q J,k L D L])
]
private def rs27 : List (List Lit × List Cid) := [
  ([P E F M,P Q R S,P B D E,P D J L,N I K O,P G I O,P G I R,P O R S,N G J K],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M O S,k M S A,k G L I,k E Q D,k K I G,k G J S,k K G T,k A A J,k F A T,k M O A,k B Q B,k F E G,k E S T,k M S B,k I T M,k E R Q,k F M Q,k G J M,k F B M,k F B O,k F E R,k I G E,k K E T,k K F D,k E T K,k L B M,k L D L,k K F R,k E M I,k E Q J,k J F D,k J R L,k D M I,k D O A,k K O G]), ([P Q R S,P D J L,P O R S,P B D E,P A F M,P G I O,P G I R,N G J K],[k A A B,k A A D,k A A F,k A A G,k A A I,k M O S,k M R Q,k A S L,k E Q D,k F L O,k G J S,k M S D,k A S M,k F E G,k G S A,k E L J,k E T A,k J A T,k A F S,k A G T,k D T F,k F B G,k F M I,k F B A,k F B D,k D L R,k J Q G,k I T S,k J Q T,k J T K,k K E O,k E M R,k E T E,k L B L,k L D L,k F M J,k E B B,k E R E,k J S A]),
  ([P D J L,P O R S,N G J L,P B D E],[k A A B,k A A D,k A A E,k A A F,k A A G,k A A I,k M E O,k M F A,k A R G,k M Q B,k M R O,k A S L,k B L B,k E M L,k G J S,k G K B,k A R J,k M R Q,k A S M,k F E G,k E T A,k E T J,k E T T,k A F S,k A G L,k A G T,k F M I,k J B B,k A F D,k D L R,k B F D,k L M O,k I T S,k F B I,k J A G,k D K R,k D K S,k M S E,k E S O,k K L J,k K S T,k J O G,k K E Q,k F D B,k F B D,k K G L,k D S S]), ([N E F J,P E F M,N D G I,P I Q R,P D G J,N B E F,P A B D,P B D J],[k A A F,k M E O,k M F A,k I J B,k G T J,k F A L,k D K R,k F L E,k K L J]),
  ([P E F M,N Q R S,P B D E,N D G I,N G J L,P B D J],[k A A D,k A A F,k A A G,k A A I,k M E O,k M Q B,k E M L,k G G Q,k K G T,k E S O,k F A R,k A A J,k F A T,k B G S,k M O A,k B G R,k I T M,k J A E,k F E R,k M S G,k F K O,k G R T,k M Q S,k D K R]), ([N Q R S,N F M O,N G J L,P B D E,N D J L],[k A A D,k A A F,k A A I,k M E O,k M F A,k M Q B,k F L O,k G J S,k G K B,k J A O,k K G T,k K I M,k E S O,k F A I,k F A R,k G S A,k E T T,k G K L,k L B I,k B O T,k D S E,k E E S,k E D B,k I K L,k M S I,k D S S,k J Q O,k F B D,k D T D,k K S T,k F M E,k K E Q,k G T S,k I T S]),
  ([P O Q R,N E J L,P B D E,P Q R S,N I K O],[k A A D,k A A F,k A A G,k A A I,k M F A,k M Q B,k E L E,k G J S,k K G T,k E S T,k L B I,k F M Q,k D S E,k E E S,k I L G,k I T S,k A F O,k G T S,k F E G,k F L S,k I G M,k L D L,k E G F]), ([P D E J,P K O Q,P O R S,P B D E],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k M Q B,k E Q D,k G J S,k K G T,k F A L,k F B F,k G T S,k E L J,k B G S,k F L Q,k F L S,k F B G,k F M F,k E T E,k L B L,k B S A,k E B B,k J S S]),
  ([N E J L,P D I J,N I K O,P O R S,P B D E,P Q R S],[k A A D,k A A F,k A A I,k M Q B,k M S K,k B O L,k K G T,k E R E,k E S B,k M S L,k E A L,k I T S,k F M A,k D L R,k I A A]), ([N E F M,P K O Q,P A F M,P Q R S,P O R S,P E J L,P B D E],[k A A B,k A A D,k A A E,k A A F,k A A G,k A A I,k M O S,k B F A,k E Q D,k G J S,k F B G,k E T A,k F M I,k D S S,k F B A,k F B D,k J T K,k K E O,k E T E,k L B L,k F M J,k E B B,k J S A]),
  ([P M Q R,N A F J,P K O Q,N K O R,N D E L,P Q R S,P F K O,P B D E,P B D J,N D E F,N O Q S,P G I O,P A F M],[k A A A,k M O S,k F M J,k E O T,k A A T,k K K B,k A B O,k D S Q,k I A J,k A G B,k M R T,k D M Q,k J F A,k J F J,k F L L,k I E F]), ([P L M Q,P B D J,P A B D,P E F L],[k A A B,k A A D,k A A F,k A A G,k A A I,k E Q D,k K G T,k B G S,k G G T,k B G R,k G T J,k F K Q]),
  ([N L M S,P K O Q,P Q R S,P B D E,P A F M,N D J L,P O R S],[k A A D,k A A E,k A A F,k A A G,k A A I,k M O S,k M R Q,k E G E,k M S L,k A T I,k G J S,k J A O,k K G T,k A A J,k B O L,k A M S,k E G J,k L B K,k L B L,k A O J,k M M E,k B Q E,k D S F,k E E T,k E F T,k A O Q,k E B O,k M S M,k B Q D,k I K L,k E B M,k M S O,k E D D,k F A T,k I T M,k F E R,k M S R,k E T E,k F M J,k M S Q,k K K B,k I E J,k D O A,k F L L,k F K O,k M R T,k J T T,k J F A,k I A I,k D M Q]), ([P K O Q,P O R S,N D J L,P Q R S,P B D E,P A F M],[k A A D,k A A F,k A A G,k A A I,k M O S,k M R Q,k M S S,k E G B,k K G T,k B O L,k A O J,k F L S,k G I B,k M M E,k E B O,k I A A,k M S M,k D L R,k K E O,k F B D,k D S Q,k I T M,k M R L,k F K S,k G T J]),
  ([P A E F,P E F L,P O Q R,N D F L,P Q R S],[k A A D,k A A F,k A A G,k A A I,k E B O,k G J S,k F K S,k E S T,k L D L,k F M Q,k E B Q,k I G L]), ([P E F J,P Q R S,P O Q R],[k A A B,k A A D,k A A F,k A A G,k A A I,k E Q D,k G J S,k K G T,k E S T,k G I B,k G J M,k L D L,k J R L,k E Q J])
]
private def rs28 : List (List Lit × List Cid) := [
  ([P O R S,N G J L,P B D E],[k A A D,k A A F,k A A G,k A A I,k M Q B,k M R O,k M S F,k E M L,k G J S,k K G T,k M R Q,k E T A,k A O J,k B O L,k F M I,k M M E,k M S J,k M S M,k M S T,k D S E,k E E S,k E R E,k I K L,k M T B,k G T J,k M T A,k I T M,k F A T,k F B D,k J Q T,k K E O,k E G F,k L D L]), ([N E F L,P Q R S,P B D E,N G J L],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k M O S,k M R O,k M T D,k B K J,k F L O,k G J S,k G K B,k J O S,k K G T,k M R Q,k D B A,k E S M,k G S A,k E T T,k D B D,k D T B,k B Q L,k K S S,k K T S,k K J O,k F M E,k F M J,k E T E,k G K M,k E F F,k A S M,k I A A,k D L R,k I T M,k I T Q,k F B A,k J T G]),
  ([P D G J,P Q R S,P B D E,N E F J,N G J L],[k A A A,k A A D,k A A F,k A A G,k A A I,k M E O,k M O S,k M R O,k M T D,k M T E,k E M L,k B K D,k G K B,k K G T,k A A J,k M R Q,k E S M,k F A S,k E T T,k B G S,k I T E,k B G R,k B B D,k F E R,k I J B,k D K Q,k D K R,k K K S,k K S S,k G L J,k F L A,k K F E,k G T J,k G T M,k F B R,k M R K]), ([P Q R S,N E F J,N G J L,P B D E],[k A A D,k M O S,k M R O,k M T E,k M T F,k M R Q,k F A S,k J A E,k D S Q,k D L R,k M M A]),
  ([N Q R S,N G J L,P B D E],[k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k M Q B,k M R O,k M T D,k E M L,k G J S,k G K B,k F A R,k M D R,k E S M,k F A G,k E L J,k E S T,k E T J,k E T T,k L B I,k F B G,k F M G,k D S E,k E B A,k M S J,k I L L,k K B S,k F E G,k F B I,k A G J,k A M T,k J A G,k D K Q,k K L I,k K S S,k J O G,k K E Q,k F D B,k F B D,k K G L,k D S S]), ([N G J L,P B D E],[k A A D,k A A F,k A A G,k A A I,k M E O,k M Q B,k M T D,k M T I,k E M L,k G A G,k G G Q,k G K B,k K G T,k A A J,k E S M,k M T G,k E T T,k F E Q,k F K O,k G I F,k A I F,k G R T,k K S S,k L M O]),
  ([N G I O,P J K Q,P B D E,N O Q R,N D G I],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A I,k M E O,k M Q B,k M T J,k D G A,k D K Q,k E B T,k E Q D,k B K K,k F L O,k G G Q,k G J S,k G K B,k K G T,k B L A,k A A O,k B F S,k B K F,k G S A,k G R T,k E T T,k F E E,k F I A,k G L Q,k D T B,k D T I,k F K O,k E D T,k E T E,k J O S,k J Q G,k J O Q,k F L A,k F L D,k K L B,k K J Q,k D R G]), ([P E F L,N E F J,P Q R S,P B D E],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k B A I,k M O S,k M T G,k E Q D,k B K D,k G J S,k F A S,k B F E,k B F S,k D S Q,k I T E,k B F D,k G L Q,k G L S,k B A T,k E T E,k L B M,k M J D,k G I M,k E Q A,k M K J,k K J Q,k M T K,k K K B,k K J O,k E M G,k B Q L,k L B L,k E S M]),
  ([N D I K,N I K O,P Q R S,P A B D,P D I J,N K Q R,P M Q R],[k A A B,k A A D,k A A F,k A A G,k A A I,k D L R,k E F B,k E Q D,k K G T,k I A A,k K J M,k I F R,k F M J]), ([P K O Q,N E F L,P Q R S,P B D E],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M O S,k M T E,k E Q D,k B K D,k F L O,k G J S,k G K A,k G K J,k A A J,k B L O,k B F S,k G S A,k B S F,k B L M,k G L Q,k G L S,k G M A,k E T E,k L B M,k E E L,k E Q A,k M T M,k I T M,k I T Q,k F A T,k F B D,k F F F,k J Q G,k K E R,k D O I,k G L K,k K J Q,k F M J,k I E K,k I F O,k J E S,k G T Q,k D M F]),
  ([N K O Q,N O Q R,P B D E],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k B S T,k E R E,k F A E,k M K J,k M Q B,k M T J,k E Q D,k B K D,k B K J,k F L O,k G J S,k G J T,k K G S,k F A G,k K R T,k M R Q,k J Q G,k B F S,k G S A,k E T L,k I E K,k G L Q,k D T I,k G K S,k G M A,k E T E,k G M I,k B O G,k E Q K,k E Q S,k G M S,k D T O,k I F O,k G T Q,k D M J,k D M M,k J A T,k J E T,k F B D,k K E R]), ([P Q R S,P B D E],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M O S,k M T J,k E Q D,k B K D,k F L O,k G G Q,k G J S,k G J T,k K G S,k K G T,k B L O,k B F S,k G S A,k B L M,k B G D,k G L Q,k G L S,k K I F,k E T E,k L B M,k M J D,k G O E,k E Q A,k E T L,k M T Q,k D T R,k G K J,k M T O,k B E D,k B B D,k M T L,k F B I,k G I M,k F K O,k J A G,k K J Q,k K K A,k G R T,k M T K,k D K S,k D L I,k K J O,k A R F,k B Q L,k M S A,k E S M]),
  ([N B D G,P E F L,P B D E,N G J K],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k A F D,k M Q B,k M T J,k M T R,k D L A,k E Q D,k G K B,k D O I,k E S O,k F K A,k J B G,k E T T,k J Q K,k F B M,k F B I,k K F A,k J A G,k K K T,k D G B]), ([P E F M,P B D E],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k M Q B,k M T J,k M T R,k E Q D,k B K D,k G G Q,k G J S,k G K B,k K G T,k A A J,k F A T,k F A I,k F A R,k B F S,k E S T,k E T T,k L B I,k M O A,k K I F,k G I K,k E O S,k I T M,k K I O,k F E R,k M T S,k F E B,k G R T,k E D G,k F K O,k F L A,k D O A,k K L D]),
  ([P B D E],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k M Q B,k M T J,k M T R,k M T T,k E Q D,k B K D,k F L O,k G J S,k K G T,k F A I,k F A O,k F A R,k B L O,k J Q G,k B F S,k G S A,k E S T,k B G S,k G K L,k L B I,k B L M,k G M D,k K I F,k D T F,k E O S,k E E M,k B B D,k G L M,k K I O,k F M G,k A E K,k I E K,k I A A,k D L S,k I T M,k I T Q,k F B B,k I F O,k K D O,k G T Q,k J D F,k D M G]), ([N D E M,N G M O,P D E G],[k O A A,k A M B,k D K E,k J D S,k B E F])
]
private def rs29 : List (List Lit × List Cid) := [
  ([N D G M,P I Q R,N J L R,N D F M,N J K Q,N K O Q,N G M O,P D I K,P D E M],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k O A A,k J E A,k A M D,k E O S,k E Q D,k K G T,k E K F,k J R E,k B G S,k D K A,k B G R,k J B M,k A O T,k K B L,k J A J,k D J T]), ([P O Q R,P G J K,P D E G,P G J L,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A I,k M E O,k M F A,k O A A,k K R Q,k E Q D,k G J S,k G K B,k K G T,k B F S,k B L O,k B Q M,k E S T,k E T D,k L B I,k E T T,k B G S,k G L S,k K I B,k K I F,k B L M,k E O S,k G M E,k E T K,k M J D,k G O B,k K I O,k D S B,k E E O,k E K B,k E S O,k F A I,k O A B,k B J G,k F M G,k G F Q,k G K L,k G L M,k B J S,k A E K,k A O T,k J B L,k J B Q,k I A A,k D L S,k O A D,k I E L,k I J A,k D Q I,k J A J,k D J T,k K A S,k K B L,k I F Q,k J B M,k D I K,k J R E,k I F D,k G T A,k D F I,k I K E,k I K I,k F D T,k J O K]),
  ([N K O Q,N B E I,N D G J,N D F M,N J L R,P G L M,N A F M,N E G L,P D I K,P L O R,N O Q R],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k O A A,k B R R,k B S T,k E R E,k E S Q,k E Q D,k K G S,k F A G,k G M S,k J D Q,k J R A,k J R B,k I F J,k D E J,k D K A,k G T F,k J B M,k D Q L]), ([N B D G,P D I K,P F S T,P D E G,N A F M,N G M Q,N D F M,N O Q R,N J L R,N L M S,P G J K,N D G J,P G L M,P A B D,P L O R],[k A A A,k A A B,k A A D,k A A F,k A A I,k M E O,k O A A,k D L L,k D L D,k J B L,k D S B,k E K B,k E M B,k E M E,k E Q G,k E Q O,k J B S,k F A R,k A S B,k I J A,k B F R,k B K G,k A O R,k O A F,k G L J,k G K J,k G L K,k D Q G,k E O T,k J A J,k L B L,k D J S,k E S M,k B Q J,k K A R,k K B K,k J S I,k J B M,k I F D,k G T A,k D F G,k I K E,k I K I,k F D T,k J O K]),
  ([P D I K,N D F M,N J L R,N L M S,P G J K,N O Q R,N G M Q,P A B D,N A F M,P F S T,P D E G,N D G J,P G L M,P L O R],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k O A A,k O A G,k E M B,k J B S,k F A J,k G F A,k F A R,k F E F,k I E L,k B F R,k B M T,k L B M,k A O F,k J F Q,k J E A,k O A B,k E Q A,k B Q G,k E K K,k E R E,k A M D,k J F S,k E R Q,k J A J,k G L K,k J S J,k G L O,k D J S,k E F T,k K B J,k L B L,k E S M]), ([P B D G,N O Q R,P D I O,N G M Q,P D E I,N G L O,P A B D,N A F M,P G L M],[k I E L,k B M L,k J F R,k J D T,k E K S]),
  ([P G J K,P D E G,P A B D,P G J L],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A I,k M E O,k O A A,k O A E,k B K E,k K R Q,k E Q D,k G J S,k G J T,k G K B,k K G S,k K G T,k F A R,k B F S,k B L O,k B Q M,k E T L,k E T T,k B G S,k G L Q,k G L S,k K I B,k B L M,k G K S,k G M A,k G M E,k E T E,k E T G,k E T K,k L B M,k B O G,k E E L,k E J T,k E Q K,k G O E,k E Q A,k K J Q,k B J M,k F M J,k G F S,k B J S,k A E K,k J B L,k J B Q,k I A A,k O A I,k D L R,k B K M,k B O D,k G K K,k F A G,k G L I,k G M S,k D M E,k J R A,k J R B,k D J R,k D K A,k O A J,k J B M,k D L I,k I J A,k D Q L,k I F J,k D E J,k G T F]), ([P D G J,N E G L,N E G K,N O Q R,P B E G,P G J L,P A B D,N A F M],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k B D L,k I T O,k E J M,k E Q D,k F A J,k B F T,k B K D,k G F A,k G G Q,k G J S,k F A R,k O A K,k B L K,k G G B,k G G D,k I F S,k J B R,k J D D,k B F S,k B A D,k E I K,k E T E,k E T K,k L B M,k A E R,k A D O,k I E O,k G F S,k G G F,k E J I,k A D Q,k B J E,k K J M,k K J R,k B K O,k G R S,k K I M,k D J E,k E K K,k E Q M,k G L J,k E R E,k I B J,k I L O,k K J T,k G F M,k D E K,k D J A,k J R O,k L B F,k B Q J,k E S M]),
  ([P E I K,N B D K,N L M S,N D G M,N G M Q,N J L R,N E J L,N O Q R,N E G M,N G J K,N D G J],[k A A D,k A A F,k A A G,k A A I,k M E O,k O A A,k E L F,k E D F,k E D L,k I T J,k J Q I,k F A J,k K G O,k B L O,k D J S,k E T K,k B M T,k K B K,k G M F,k J R D,k E S M,k E R E,k L B F,k J F T,k D M Q]), ([N A F M,N O Q R,N G J K,P D E M,P A B D,N E G K,P B E G,P G J L,P A E G],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k O A A,k B D F,k E Q D,k F A J,k G J S,k G J T,k G K B,k K G O,k K G T,k F A R,k D K A,k B L O,k I F S,k E T L,k E T T,k G L Q,k G L S,k K I B,k I F R,k B L M,k I A O,k G M A,k G M E,k E T E,k L B M,k I F O,k E E L,k G O E,k O A L,k I A A,k B M T,k D L A,k I E L,k A M D,k J B T,k O A M,k D J R,k E K K,k J D T,k J F Q,k E K S,k D L R,k J F R,k B K M,k G K K,k D M E,k F A G,k G L I]),
  ([N O Q R,P D E G,P G J L,P A B D],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k O A A,k O A K,k B K E,k E Q D,k F A J,k B F T,k G F A,k G J S,k G J T,k K G T,k F A R,k K G O,k B L O,k G D T,k E T L,k G L Q,k G L S,k K I B,k B D G,k D I B,k D O I,k E I K,k G K S,k E T E,k E T K,k L B M,k B O G,k G O E,k G M F,k E J I,k E Q S,k B M T,k B K O,k O A B,k G L J,k O A O,k F M J,k M R Q,k K J M,k K J R,k K J S,k E R E,k E K K,k E Q M,k B D R,k K J T,k K K B,k E J F,k L B F,k E S M,k B Q J,k K J O,k B B T,k D J S,k I T G,k J A M,k F J G,k F E G,k G R S,k D E K,k I J L,k I L O,k J I Q,k F E I]), ([P D F L,P F L R,N J L R,P E I K,P A B D,N E J K,P M S T,P I Q R,P B E G],[k A A B,k A A D,k A A F,k A A G,k A A I,k A Q D,k E Q O,k E Q D,k G F A,k A Q B,k F J M,k J O M,k F E J,k G R S,k F E O,k I L O,k D E M,k D E L,k I M M,k K B L]),
  ([P I O R,P E I K,N J L R,P B I K,P A B D,N E J K,P M S T,P I Q R,P B E G,P G I O],[k A A B,k A A D,k A A F,k A A G,k O A A,k K K S,k K L I,k E Q D,k D K A,k O A R,k I K E,k J A J,k F D J,k D J S,k J B M,k K B K]), ([N E I Q,P E I K,P K Q R,P A B D,P J K Q,P B E G,N J L R,N E J K,P M S T,P I Q R],[k A A B,k A A D,k A A F,k A A G,k A A I,k O A A,k E Q O,k E Q D,k G F A,k K G T,k D J T,k B G S,k J A J,k J A M,k B G R,k O A R,k F E G,k F D E,k K L D,k D K G,k F J G,k G R S,k D E L,k I J L,k I L O,k J M M,k F E J]),
  ([N I K O,N E J K,N J L R,P A B D,P M S T,P I Q R,P B E G,N E F L,N E G K,P K Q R,P J K Q,P G I O,N K O Q],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k O A A,k D S E,k E K F,k E Q D,k B F T,k D K A,k O A S,k O A T,k B Q B,k K A F,k K A Q,k K B L,k E R Q,k O A R,k J B M,k K O B,k I K E,k F D K]), ([N E F L,P G J L,P A B D],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k O A A,k E I A,k E Q D,k B K D,k G J S,k G K B,k J O S,k K G S,k K G T,k B F S,k E S T,k E T T,k D J K,k B G F,k B G Q,k G L S,k G M E,k G D T,k O A K,k O A Q,k E T K,k E E O,k B D G,k D O I,k E I L,k G O B,k L A R,k L B I,k M J D,k B D F,k E I I,k E S O,k F A I,k G K L,k O B A,k K I M,k M D R,k G F Q,k A E K,k J B R,k I A A,k D L A,k D L S,k I E L,k J E A])
]
private def rs30 : List (List Lit × List Cid) := [
  ([P B E G,P G J L,P A B D],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k O A A,k O B B,k E Q D,k B K D,k F T F,k G A G,k G G Q,k G J S,k G K B,k F A L,k B L O,k F T J,k B F S,k D J K,k A I F,k B A D,k E T T,k B L M,k G L S,k O A K,k O A Q,k F S S,k G M E,k I M L,k I O Q,k E T K,k B D G,k E I L,k L B I,k M J D,k F E M,k M J T,k B D F,k E O R,k E S O,k F A I,k E K F,k J M O,k K K T,k O A T,k B D B]), ([N Q R S,N B D F,P G J L,N J K R,P E G J,P D E M,N F L R],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k O A A,k E M D,k E Q D,k G J S,k E O R,k E S O,k E S S,k F A R,k G D T,k E S T,k K K T,k B R A,k L B I,k D J Q,k G E S,k E O S,k K B I,k J R M,k D I R,k D R I,k I E E,k F I A,k F K K,k D F B,k J E I,k I I Q]),
  ([P G J L,P A B D],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k O A A,k O B B,k O B D,k E Q D,k B K D,k G G Q,k G J S,k G K B,k K G T,k B F S,k D J G,k E S T,k E T T,k G L Q,k G L S,k K I F,k A K T,k G D B,k G D J,k E T E,k E T K,k B B D,k F I G,k J B E,k A K S,k K K Q,k K K R,k G D L,k G D M,k G D Q,k F D E,k E R D,k E R Q,k K I M,k K I Q,k K J R,k K M T,k K O A,k E Q J,k E Q M,k E Q Q,k D O M,k B J D,k G D K,k G D T,k D F K,k J O Q,k K M R,k O B E,k G E R,k L B M,k L D L,k E Q A,k E R E,k J T O,k K J I,k D I S,k D R J,k E M G,k I E E,k F I A,k L B L,k F K L,k E S M,k J J B,k K K S,k I I T,k D F A]), ([N G I O,P E J K,P A B D,P Q R S,P B G J,P J K Q,N B E G],[k A A B,k A A D,k A A F,k A A G,k A A I,k O A A,k D O E,k E Q D,k G G Q,k G J S,k K G T,k J O S,k D J G,k B G S,k G D B,k B G R,k F I G,k G D D,k J D A,k L O I,k E T E,k J I T,k F E L,k F K L,k A I E,k I E B,k I L Q,k G T K,k D F A]),
  ([P D E J,P O R S,P K O Q,P E J K],[k A A A,k A A B,k A A E,k A A G,k G E I,k B F B,k G E G,k E Q D,k E O T,k G E L,k L B L]), ([P E J K,N B E G,N O Q R,N J L R,P A B D,P J K Q,P K O Q],[k A A B,k A A D,k A A E,k A A F,k A A G,k A A I,k M E O,k M F A,k O A A,k O B F,k B F B,k E Q D,k G G Q,k G J S,k K G T,k F A R,k F A L,k B L B,k D R M,k E D L,k B F E,k D J G,k B G S,k O B G,k B F D,k G D B,k B G R,k K S S,k E S M,k O B I,k A L I,k D J K,k J O Q,k J O S,k B A T,k G D D,k G D F,k G D O,k E T E,k L B L,k B J K,k E M G,k K K B]),
  ([P E F L,P G I O,P K O Q,P J K O,N B E G,N O Q R],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k O A A,k E Q D,k K I G,k G G Q,k G J S,k K G T,k F A L,k B B D,k D J G,k G D B,k G D D,k G D O,k E T E,k B J K,k K K B,k D O A,k J O Q,k F E R,k D E G]), ([P E F M,P M Q R,N K O R,P D E G,P K O Q,P F K O,N B E G,P Q R S,P A B E,P J K O,P K R S,P G I O,N L M S,P B E F],[k A A B,k A A D,k A A F,k A A I,k G I M,k M K D,k I E A,k E Q G,k B F T,k K G T,k K K B,k A L M,k F K L,k K J T,k J J A,k J J E,k D O O,k D Q R,k I T F,k I A G,k F J G]),
  ([N F M Q,N F J K,P F K O,P Q R S,P M Q R,P A B E,P D E G,P K O Q,N K O R,N E F M],[k A A B,k A A D,k A A F,k A A G,k A A I,k J S A,k E Q D,k B F T,k K G T,k D Q R,k K J T,k I A K,k E J F,k I E D,k I T F,k F K L,k F J G,k J J E,k I A G]), ([N D F M,P D E G,N L M S,P K R S,N B E G,P E G L],[k A A D,k A A F,k A A G,k A A I,k J B L,k B K J,k G D S,k L A I,k B K I,k D O E,k D O R,k K I G,k J A I,k A O T]),
  ([P F M Q,P A B E,N J L R,P D E J,P B I K,P A B D,P D F M,P Q R S],[k A A B,k A A D,k A A F,k A A G,k A A I,k F D I,k G F S,k E Q D,k G J S,k K G T,k I K E,k E T E,k B G S,k G E J,k G F D,k B G R,k D Q O,k F J I,k G T B]), ([P G I O,P F K O,N B E G,N L M S,P K O Q,N K O R,P J K O,N J L R,P D E J,P A B D,N O Q R],[k A A D,k A A F,k A A I,k M E O,k O A A,k O B F,k O B K,k G K J,k F A R,k K S R,k J O S,k D S F,k E R Q,k D E G,k D J K,k D O G,k I K S,k I L B,k O B O,k O B Q,k K K B,k K K K,k O B L,k O B M]),
  ([N K O R,N L M S,P J K O,N B E G,P K O Q,N J L R,P D E J,P A B D,N O Q R,N E F K],[k A A B,k A A D,k A A F,k A A I,k O A A,k O B F,k E G S,k E M E,k E Q G,k K G T,k A F E,k D J J,k K S R,k O B R,k B G S,k G D B,k B Q D,k D K Q,k D O E,k B G R,k D R F,k J A K,k J O Q,k F D E,k G F B,k I I T]), ([N L M S,P J K O,N B E G,N J L R,P K O Q,P D E J,P A B D,N O Q R,N E F K],[k A A B,k A A D,k A A F,k A A I,k M E O,k O A A,k O B F,k O B S,k E Q G,k E Q O,k G J S,k K G T,k D J J,k L B L,k G D B,k E S M,k K S S,k D O E,k J O Q,k J O S,k K L B,k G D J]),
  ([P L M S,P E G M,P K R S,P K O Q,N B E G,P E G L,N J L R,P D E J],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k O A A,k E M B,k E Q D,k B F T,k B K J,k G J S,k G K J,k K G T,k B F R,k G E L,k B K I,k E T D,k B G S,k G F F,k G Q B,k K O O,k G L S,k D Q O,k J Q A,k B G R,k D A Q,k D E G,k D J K,k D O E,k E R K,k A A K,k G T B,k G E F,k K S S,k F J K,k E S M,k J A I,k D O O,k G M L,k K S O,k D S F,k G O R,k I K E,k L A O,k F D O,k J G S]), ([N B E G,N J L R,P K O Q,P A B D,N O Q R,P J K Q],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k O A A,k O B F,k O B J,k E Q D,k G G Q,k G J S,k K G T,k B R I,k A F E,k B L T,k K S R,k D K A,k D J G,k B G S,k B L S,k B M A,k E R Q,k G D B,k B G R,k D Q A,k D Q D,k B A G,k O D A,k E T K,k O B T,k D Q J,k E L D,k A I J,k L B L,k E O Q,k E S M,k K S S,k D K Q,k D O E,k J A O,k G D S,k J O S,k F E G,k D J O,k I M K,k D M F,k K B G,k F E O,k J O O])
]
private def rs31 : List (List Lit × List Cid) := [
  ([P E I K,P J K O,P K O R,P A B D,N E I O,P E G J,P B E G],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k O A A,k E Q D,k G K B,k K G T,k D J S,k E T T,k B G S,k J A J,k J A M,k B G R,k F E G,k F D E,k L I S,k D E K,k I J L,k I L O,k J M L,k F E J]), ([P L M Q,N G I O,P A B D,P B E G,P E G J,P D G J],[k A A B,k A A D,k A A F,k A A G,k A A I,k E Q D,k F T F,k K G T,k D G T,k B G S,k F L Q,k G F D,k B G R,k G T T,k G T E,k D K Q,k F J I,k J A K]),
  ([N D F L,N J M Q,P A B D,P D G J,N K Q R,N G I O,P D E I],[k A A D,k A A I,k J A J,k J A K,k E K K,k D K Q,k K S I,k F E D]), ([P K O R,N L M S,P J K Q,P A B D,P B E G,P D G J,N J L R,P Q R S],[k A A B,k A A D,k A A F,k A A I,k M E O,k M F A,k O A A,k O B F,k E Q G,k F T F,k G A G,k G J S,k K G T,k B R I,k E I R,k A I F,k L B L,k L B M,k B G S,k F S K,k E S M,k B G R,k K S S,k B D A,k O D E,k B B T,k E T E,k D J S,k B S A,k O D F,k A O T,k F D E,k A O S,k G F S,k I I R,k L I S,k K J M,k D E K,k E K K,k I L O,k O D D,k A I E,k E G O,k F E L,k J J B]),
  ([P D F L,N K O R,P K O Q,P A B D,P B E G,P Q R S,P E G J],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k A I Q,k E O T,k E Q D,k B F T,k G A G,k G J S,k K G T,k F T Q,k A I F,k B G S,k F S K,k B G R,k B A G,k A O T,k F D E,k E G S,k I I R,k G F B,k G F D,k E T E,k G F S,k K J T,k E J F,k I J J,k I J S,k J J E,k I M O,k F E L]), ([P D G K,P O R S,P A B D,P B D F,P G K O,P K O Q],[k A A D,k A A F,k A A G,k A A I,k J I J,k B F T,k G J S,k F D O,k K J T,k E T A,k F D I,k K O R,k J D J]),
  ([N L M S,P B E G,P K O Q,P Q R S,P A B D,P J K Q,N J L R],[k A A B,k A A D,k A A F,k A A I,k M E O,k M F A,k O A A,k O B D,k E Q G,k B F T,k B K J,k F T F,k G J S,k G K J,k K G T,k B R I,k B L T,k E D L,k E I R,k K S R,k B K I,k D J K,k B L S,k O D G,k E R Q,k D S F,k E R I,k O D I,k I K E,k J A I,k E J F,k K J T,k O D J,k F D I,k J B J,k K S K,k B S A,k E T E,k F L Q,k G T T,k D L G,k D L J,k K O M,k L A I,k F D O,k J I K]), ([P G K O,P K O S,N D F Q,P D E G,P D G L,P Q R S,N G J M,P K O Q,N G J L,N J L R],[k A A D,k A A F,k A A G,k A A I,k M F A,k M Q M,k K S K,k K S G,k K T A,k E M L,k G J S,k K G T,k B R I,k E R J,k E T A,k B S A,k E T E,k G O R,k J I K,k L D R,k E J M,k G Q J,k J G R,k L A J]),
  ([N D F S,N E G K,P Q R T,N M S T,P K Q S,P D G K],[k A A D,k A A F,k A A G,k A A I,k J O J,k G J T,k E J I,k B S D,k L D I,k E J D,k J O I]), ([N J L R,P J K Q,N O Q R,P K O Q,P A B D],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k O A A,k O B F,k O D B,k E Q D,k B K J,k G J S,k G J T,k G K J,k K G T,k F A R,k B R I,k B L T,k E D L,k E I R,k F T F,k B K I,k E T D,k B S D,k B G S,k O D K,k B L S,k D J K,k B G R,k B R L,k F L S,k G F F,k G K Q,k G Q B,k K O I,k K O O,k B R K,k G T T,k I I R,k D A Q,k F T L,k D L J,k F D E,k F D K,k F D O,k E R K,k J A I,k J A K,k O D L,k E J D,k D K Q,k D L E,k E J F,k K S S,k J I I,k E S M,k L B Q,k G O R,k E R R,k E R S,k B S A,k D A S,k K S I,k K S J,k E R O,k E S K,k O D M,k F D T,k K R I,k K R O,k L B T,k J F F,k E J I]),
  ([N F S T,N D F M,P D G K,N E G K,P M Q R,N O Q R,P G I O,N G J L,P J L R,P L O T],[k A A D,k A A F,k A A G,k A A I,k M E O,k O A A,k K I G,k G K E,k K G T,k F A R,k D J M,k B G Q,k K R J,k K R K,k G Q O,k E I O,k B S M,k J B J,k K S J,k E S K,k B T G,k K R O,k E J K,k J F F]), ([N G J M,N E G K,N D F S,P D G K,P M Q T,P K O R,N O Q R,N J M Q,P G I O],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k K S J,k E Q D,k G J S,k K G T,k K S I,k B Q L,k E S K,k E S M,k L B L,k G Q B,k D A S,k O D M,k E R O]),
  ([P B D F,P K O R,P D G K,P M Q R,P M Q T,P A B D,N O Q R,P J L R,N G K O,P K O Q],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k O A A,k A A M,k O B F,k D A M,k E Q D,k A Q K,k B K J,k G J S,k G J T,k G K B,k G K E,k G K J,k K G T,k F A R,k A E T,k J A E,k B K I,k E L J,k L B G,k E T L,k E T T,k B G S,k B I G,k K K I,k A B D,k F E E,k B M F,k K O J,k K O Q,k G Q O,k B I F,k F D E,k D L K,k F D K,k F D O,k F L A,k J A K,k J O S,k D K Q,k D J K,k A L M,k J A I,k J I B,k E J G,k B S J,k O D Q,k F D T,k J O L,k O D R,k A R K,k J B J,k E I O,k J O R,k K K E,k D Q G,k F M J,k I E M,k I F G,k I K K,k G S D,k D E Q]), ([N E G K,P G K M,N B D F,P D G K,P Q R S,P M Q R,P L O Q,N I K O,N G J L,N G K O,N D F J],[k A A D,k A A E,k A A F,k A A G,k A A I,k O A A,k B E A,k B M G,k D O O,k E J E,k A G E,k D K G,k D K J,k B L B,k E M L,k G J S,k L L L,k B D T,k I I R,k G Q O,k E L J,k E I K,k J O R,k D M L,k E I T,k K K B,k D Q G,k E K E,k A T O,k F M J,k G F S,k I F G,k A O R,k J B O,k I K B,k G S D,k D E Q]),
  ([P G K M,N B D F,N D F J,P L O Q,P Q R S,P M Q R,P F L R,N E J L,N G J L,P D G K,N I K O,N G K O],[k A A D,k A A E,k A A F,k A A I,k M E O,k O A A,k D K I,k O D T,k B F B,k B K J,k G K B,k J Q A,k B D E,k B K I,k E T T,k D J K,k I I R,k J A I,k J B K,k D E G,k F J M,k G F S,k G T B,k K K E,k D Q L]), ([N B D F,N G K O,P F L R,N E J L,P L O Q,P Q R S,P M Q R,N G J L,P D G K,N I K O,N D F J],[k A A D,k A A E,k A A F,k A A G,k A A I,k M E O,k D K J,k O E A,k B O M,k B L B,k B K J,k G K B,k J Q A,k G Q O,k B S D,k B L D,k B K I,k E T T,k D R R,k E I T,k I K D,k I L F,k I I R,k F J M,k D E G,k G T B])
]
private def rs32 : List (List Lit × List Cid) := [
  ([N G K O,P M Q R,P D G K,P M Q T,P A B D,N O Q R,P J L R,P K O Q],[k A A D,k A A F,k A A I,k M E O,k M F A,k O A A,k O B F,k A Q K,k B K J,k G G Q,k G J T,k G K B,k G K J,k K G T,k F A R,k J A E,k B K I,k D J G,k E T L,k E T T,k B I G,k K K I,k G F J,k B I F,k G D J,k J O S,k D J K,k A L I,k G E Q,k O E B,k F D E,k O D S,k J A I,k E J F]), ([N L M Q,P D G K,P A B D,P K O Q,N O Q R,P J L R],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A I,k M E O,k O A A,k O B F,k E Q E,k B F T,k B K D,k G F A,k G G Q,k G J S,k G K B,k K G T,k F A R,k B L B,k B F S,k D J G,k E L J,k E T E,k E T G,k E T T,k B G S,k B I G,k O E D,k K O Q,k B G B,k G Q O,k B I F,k J E E,k J I J,k K J T,k G O E,k K S K,k G D J,k F D O,k B J K,k G F S,k J O S,k B J J,k A O R,k D J K,k F J Q,k I K B,k J B J,k D I B,k D O I,k I D L,k G R S,k J S L,k D E Q]),
  ([N B I K,P D F Q,P Q R S,P G K O,N D F J,P B I J,N I K O],[k A A F,k A A I,k D F G,k D S F,k B F T,k G T D,k K M J,k F J Q]), ([P G K O,P B I J,N D F J,N E J L,P Q R S,P F L R,P E I J,P A B D,P F Q S,P D G K,P K O Q],[k A A D,k A A F,k A A I,k M E O,k O B F,k J I J,k G K B,k G K J,k J Q A,k F D O,k E T T,k O E F,k I I S,k I K E,k I L G,k D Q G,k F J M,k J O R,k G T B,k I I R,k D E G]),
  ([N B D F,P B E G,N I K O,N D F J,N G J L,P E I J],[k A A D,k I I R,k I I S,k J O R,k D Q G]), ([P D G K,P J L R,P K O Q,N O Q R,P A B D],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k O A A,k O B F,k O E E,k E Q D,k A Q K,k B K J,k G G Q,k G J T,k G K B,k G K J,k K G T,k F A R,k J A E,k B K I,k G K M,k D J G,k B S D,k E T T,k B I G,k G F D,k G O R,k K K I,k A R Q,k F E E,k D S J,k E K O,k K O Q,k B I F,k G D D,k A K I,k B E K,k J O S,k D J K,k A L I,k G E J,k L G B,k O E G,k E J D,k D O O,k E J F,k O E I,k F D E,k F D O,k J A K,k J I I,k J I K,k D K Q,k L B Q,k K T S,k E S M]),
  ([P B E K,P I K Q,P A B D,P D I K,P Q R S,P F M Q,N D F Q,P G L M,N D J L,N B D G],[k A A D,k A A F,k A A G,k A A I,k E G B,k G J S,k K G T,k E L J,k B G S,k I K G,k I K K,k J I K,k E T E,k F M J,k G Q O,k I E M,k J G G]), ([N E G J,N D F Q,P K O Q,P Q R S,N E J L,N D G I,N A F J,P A B D,P G K O,N D F R,P L O Q,N K Q R],[k A A D,k A A F,k A A G,k A A I,k O A A,k B D I,k O B F,k E L E,k B F T,k B K J,k G J S,k G K J,k K G T,k E J M,k E I O,k J O R,k K J T,k L L L,k B G S,k J I O,k B E Q,k D Q G,k E K K,k A Q G,k G T T,k B E O,k I A A,k D L R,k O E K,k D E Q,k G S D,k I A D,k B E J,k E K O,k G K M,k E T E,k F M J,k G Q O,k I F G,k E I T]),
  ([N D G L,N D F Q,P L M Q,N D F L,P G K O,N A D E,N I K O,N B D G],[k A A D,k A A F,k A A G,k A A I,k M F A,k I K I,k B F T,k B K J,k A K J,k D F G,k D S F,k G K M,k G M L,k D S J,k E K O,k D S M,k I B F,k I K F,k J I D,k D Q G,k K B R,k J A J,k D F M]), ([P B D F,P G K R,P D E G,P G K O,P Q R S,P K O Q,N A F J,N E J L,N D G I,P A B D,P L O Q,N K Q R,P F R S,P F Q S,P F M S],[k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k O A A,k O B F,k F D R,k F D O,k F D K,k E L E,k B F T,k G J S,k G K J,k K G T,k K S G,k O E L,k K I I,k E T A,k L L L,k B G S,k I A E,k J B J,k A O T,k G T T,k K S K,k G Q O,k E T E,k G O R,k O E M,k J I K,k E J M,k K T R,k L A A,k J G R,k E R Q,k E R J,k L A K,k L D R,k G Q J]),
  ([P D G L,N B E K,N D G I,P G L M,P K O R,P Q R S,P F M Q,N I K O,N D F J,N G J L,N B D F,N E G L,N D F Q,P L O Q],[k A A A,k A A D,k A A F,k A A I,k A S D,k A Q E,k J I K,k J I L,k G J S,k D K L,k B T J,k D O S,k E T E,k G R D,k I M G,k O E I,k F M J,k G G G,k B S T,k D Q F,k I F J,k J S L,k G S D,k D E Q]), ([P M Q R,N B E K,N D G I,P K O R,N D F J,N G J L,N B D F,N D F M,P D E G,P G K O,P K O Q,P Q R S],[k A A D,k A A E,k A A F,k A A I,k O A A,k D K J,k D K M,k B L B,k G F A,k G K J,k G Q O,k F M J,k D K F,k L L L,k K S K,k G O E,k I F G,k J B J,k D O I,k J O R,k I M G,k D Q G,k J S L,k G S D,k D E Q]),
  ([N D F Q,N D F J,N G J L,N B D F,N A F J,P D E G,P G K O,N B D G,N D G I,P K O Q,P Q R S,P L O Q],[k A A D,k A A E,k A A F,k A A G,k A A I,k M F A,k D K K,k D L B,k D K O,k K S G,k B L B,k B F T,k G J S,k G K J,k A L I,k B I D,k K J T,k E L J,k J I A,k A Q A,k A Q E,k I K B,k I K E,k D S F,k L A A,k O E R,k J B L,k E T E,k O E Q,k G K M,k O E M,k E K O,k I A E,k B E J,k D O I,k O E I]), ([P K O R,N B E K,N D G I,N D F J,N G J L,N B D F,P D E G,P G K O,P K O Q,P Q R S,P D F Q,N E J L,P A B E],[k A A D,k A A F,k A A G,k A A I,k B F T,k B K J,k G J S,k G K J,k K J T,k K M J,k F J Q,k G T B,k A J D,k I L G,k A J B,k O E F,k A K G,k D S J,k G K M,k E T E,k G F S,k O E R]),
  ([N B E G,P F L R,N D F J,N B D F,N E J L,N D G I,N G J L,P G K O,P K O Q,P Q R S,P D F Q],[k A A D,k A A F,k A A I,k M E O,k O A A,k G K B,k G K J,k J Q A,k E T T,k D E G,k D J K,k G E D,k A I S,k O E T,k D S F,k I K E,k I L G,k F J M,k G T B]), ([P J L R,P K O Q,P A B D,N O Q R],[k A A A,k A A D,k A A F,k A A G,k A A I,k M E O,k O A A,k O B F,k O E J,k B F T,k B K J,k G F A,k G G Q,k G J S,k G J T,k G K B,k G K J,k K G T,k F A R,k A Q L,k D J G,k E L J,k B S D,k E T L,k E T T,k B O B,k L L L,k B I G,k B O Q,k F M E,k G F J,k K O J,k K O Q,k K Q G,k A Q G,k B I F,k G T T,k I A A,k G D J,k D L E,k D L F,k D L G,k D M B,k J O S,k K J T,k G M M,k D J K,k A L I,k G E Q,k O E O,k O E S,k O F A,k I I R,k O E I,k J O R,k B E J,k B E L,k E K G,k E K O,k B E O,k K M J,k A T E,k G K M,k F J Q,k E T E,k G R S,k G F S,k D E Q,k A O R,k I K B])
]
private def rs33 : List (List Lit × List Cid) := [
  ([N B E G,P L M S,P K O Q,P K R S,N J L R,P D E J,N G M O,N G L Q],[k D Q B,k D O T,k O D A]), ([P K O Q,N O Q R,P A B D],[k A A B,k A A D,k A A E,k A A F,k A A G,k A A I,k M E O,k O A A,k O B F,k O F B,k E Q D,k F A J,k B K J,k G G Q,k G J S,k K G T,k F A R,k B L B,k E D L,k E I R,k K S R,k O D O,k B Q M,k B K I,k D J G,k B G S,k E R Q,k B L J,k B Q Q,k B Q S,k E M I,k K S B,k K S D,k B Q R,k B G R,k B L R,k B R F,k E M G,k L B M,k E T G,k B R L,k F L S,k G D F,k G F F,k B R K,k G T T,k J O S,k D L E,k D J K,k A L I,k G E B,k O F D,k I I R,k F D E,k J A I,k J A K,k D K Q,k K S A,k O D R,k E S K,k F D T,k L B T,k K R I]),
  ([N D F Q,N E I K,N A D G,N B D G,N L O R,P L O Q,P G L O],[k A A D,k A A F,k A A I,k O A A,k J I L,k B K J,k D J R,k G K S,k E F I,k E K R,k A M I,k I K F,k J I E,k D E J,k D R A,k I B K]), ([N O Q R,P A B D],[k A A B,k A A D,k A A E,k A A F,k A A G,k A A I,k M E O,k O A A,k O B F,k O F E,k B K J,k G F A,k G J S,k G J T,k K G T,k B L B,k B S T,k E R E,k M K J,k E T A,k B S D,k E T L,k F A G,k K I M,k K R R,k K R T,k M Q M,k M R Q,k B O R,k G K S,k G F R,k K O R,k G F I,k G Q E,k G Q F,k J Q E,k F A F,k E K R,k D J K,k B E K,k J B J,k J B L,k D O I,k J O R,k E J Q,k D J R,k J A A,k F E D,k I F G,k O F F,k F D O,k F J R,k I I S,k G R S,k D E J]),
  ([P I K O,P B E G,P A B D],[k A A D,k A A F,k A A G,k A A I,k M E O,k O A A,k M J T,k M Q M,k M R Q,k O B D,k O F G,k B K M,k G J S,k G J T,k G K A,k K I M,k I O O,k K I G,k E L J,k E S T,k E T D,k B S D,k E I Q,k J O R,k G F Q,k G R D,k K Q M,k B O R,k A O T,k E T Q,k F A I,k J B O,k G K L,k B E S,k D Q I,k B E R,k D K D,k J A B,k A R L,k I F G,k A R K,k G S D,k I E M,k D E R,k I K B,k I K K,k F D R,k J M K]), ([P G J M,P B D F,P A B D,P B E G],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k O A A,k A A M,k O B F,k O F G,k O F I,k E Q D,k B F T,k B K J,k F T F,k G J S,k K G S,k K G T,k F A L,k B L L,k L L L,k B K I,k D J K,k E S T,k L B I,k B G S,k F E D,k E K F,k B G R,k J O R,k F D E,k I O O,k J B J,k J A I,k J A K,k F G L,k F D K,k D K R,k K L G,k K O D,k K L J,k E R Q,k E S O,k K O B,k F M Q,k K O L,k L B M,k D L G,k I G F,k E J I,k J F K]),
  ([N F M S,N D F O,P D G J,P A B D,N E G K,P Q R S,P K R S],[k A A B,k A A D,k A A F,k A A G,k A A I,k O B F,k O F G,k E Q D,k B F T,k G J S,k K G T,k K O L,k K O B,k E S T,k K O I,k F M Q,k L B M,k L D L,k E J I,k E M R,k J F K,k I G M,k D L G,k G T T]), ([N B D G,P Q R S,P O Q R,P B E G,P K R S,P F M S,P A B F,N I K Q,N D F M,N D G K,P B I K],[k A A B,k A A D,k A A F,k A A G,k A A I,k D L F,k D L G,k I K I,k E Q D,k B F T,k G J S,k K G T,k G M M,k E S T,k E R M,k G R D,k L E B,k J D K,k F G O,k G Q B,k L A I,k L D L,k I O Q,k E J O]),
  ([P Q R S,P B D F,P B E G,P A B D],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k O A A,k A A M,k O B D,k O F G,k O F I,k O F J,k E Q D,k B K J,k F T F,k G J S,k K G T,k D B D,k L L L,k B K I,k D J K,k E S T,k L B I,k B G S,k D B A,k F M Q,k G R D,k G R L,k B Q A,k D S E,k B G R,k I G F,k D R O,k B O T,k F D E,k E I I,k J A I,k G L I,k E J E,k B Q B,k E R Q,k O F K,k F D K,k J D J,k O F L,k A G J,k G T T,k F E G,k F L S,k I G M,k L D L,k E G F]), ([P B D F,P B E G,P A B D],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k O A A,k O B D,k O F G,k O F I,k O F J,k O F M,k E Q D,k B K J,k F T F,k G J S,k G K B,k K G T,k A E T,k L L L,k E O R,k E S O,k D J K,k E T J,k L B I,k E T T,k B G S,k F S K,k D S E,k E K F,k G L D,k B G R,k B O J,k F D E,k E R D,k J A J,k D J T,k K A E,k B I M,k B I L,k F D R,k J L Q,k B D B,k K L J,k K S T,k K T F,k K T T,k A Q F,k F M E,k K R L,k J B L,k G T T,k F D T,k K A S,k I K I,k J O K]),
  ([N Q R S,P D F J,P A B D,P E I K,N B D J,N A B E,N E G I],[k A A B,k A A D,k A A E,k A A F,k A A G,k A A I,k M E O,k M F A,k O B F,k O F G,k B A B,k E Q D,k G J S,k G K B,k K G T,k E S O,k F A I,k B L B,k D E E,k E S T,k L B I,k E T T,k J D B,k F S K,k E M F,k G F J,k K S T,k B D D,k B D B,k D E L,k I J L,k I L O,k A I E,k F E J,k F E K,k J M M,k J E K,k E G Q]), ([P B E G,P A B D],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M F A,k O B D,k O F G,k O F I,k O F O,k E Q D,k F T F,k G J S,k K G T,k E S T,k L B I,k D S E,k E K F,k I K E,k B E I,k J O R,k A O J,k O E I,k L I S,k F E G,k G F F,k O F Q,k G G L,k L D L,k J E L,k E M R]),
  ([P J L O,P D F L,N D M O,P E G J,N B E G,N A M O,P B I K],[k A A D,k A A F,k A A I,k O A A,k G G Q,k K G T,k D J G,k B I B,k J E L,k B I A,k I G K,k J E F,k A D G,k J O S,k D E G,k D F K,k G T B,k A L K,k I L G,k J E J]), ([N B D F,P Q R S,N B E G,P O Q R,P E G J],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M F A,k O A A,k M T B,k E Q D,k G F A,k G J S,k K G T,k D J I,k D D B,k E S T,k L B I,k B G S,k O B F,k F M Q,k G G L,k G R D,k E O S,k B G R,k K I M,k B Q A,k D S E,k I K E,k O F S,k E M R,k G F L,k L D L,k F J K,k G D F,k G F F,k G F K,k J O S,k J Q M,k D F T,k L E B,k D E G,k E R M,k G T B,k G O M,k D Q K]),
  ([P Q R S,P A B D],[k A A B,k A A D,k A A E,k A A F,k A A G,k A A I,k M E O,k M F A,k O A A,k O B F,k O F G,k O F R,k E Q D,k B F T,k B K J,k G J S,k K G T,k K I A,k B L B,k D B D,k A F E,k D O J,k B K I,k E S T,k L B I,k B G S,k D B A,k D L A,k O F T,k F M Q,k G R D,k B G R,k A A M,k A E T,k F D D,k I G F,k K I M,k F D E,k A B D,k E B L,k J A K,k M T A,k B G E,k D K Q,k J O S,k G O G,k G L I,k D J K,k D Q E,k B Q B,k J A I,k J D I,k E R Q,k F D K,k O F K]), ([N E G I,P B I K,P I Q R,N G J L,N B E G],[k A A D,k A A F,k A A I,k M E O,k M F A,k O A A,k D E G,k D O F,k D O J,k I L B,k G K B,k K G T,k F A L,k D J K,k K L J,k K S T,k K T T,k E T T,k A L K,k J B L,k G F J,k G E Q,k F J O,k I L G,k G T B])
]
private def rs34 : List (List Lit × List Cid) := [
  ([P A B G,P E F L,P O Q R,P E J K,P B G J],[k A A B,k A A D,k A A E,k A A F,k A A G,k A A I,k M F A,k O A A,k F G T,k E Q D,k G G Q,k G J S,k K G T,k D J G,k E S T,k L B I,k B G S,k G D B,k E M F,k B G R,k G T K,k F I G,k I E B,k G S T,k F K K,k J E I]), ([P B I K,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A I,k M E O,k M F A,k O A A,k O B F,k O F G,k O F R,k O G A,k E Q D,k B K D,k G G Q,k G J S,k G K B,k K G T,k B L B,k I L L,k E O R,k E S O,k D J G,k E S T,k L B I,k E T T,k B G S,k O G B,k G D B,k E M F,k B G R,k G D S,k J O S,k J O Q,k D J Q,k B B D,k G D F,k G D J,k E T K,k K K R,k K K T,k G D Q,k E R Q,k K O G,k K B I,k O G D,k D F B,k I I Q,k I J E,k J E I,k I M K,k F E K]),
  ([P A B D],[k A A D,k A A F,k A A G,k A A I,k M F A,k O A A,k O B F,k O F G,k O F R,k O G E,k G G Q,k G J S,k G J T,k D O J,k D J G,k E S T,k L B I,k B S D,k D S E,k D S D,k K I M,k M Q M,k G D L,k G F Q,k J Q E,k J B J,k D J K]), ([N B I K,P O Q R],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k O A A,k O G F,k E Q D,k B K D,k G F A,k G J S,k G J T,k G K B,k D B S,k D D A,k B F S,k D D B,k E L J,k E S T,k L B I,k B S D,k E T T,k J A F,k D S E,k D S D,k K I M,k M J T,k M Q M,k M R Q,k F Q M,k G R D,k J B O,k E L S,k F A I,k D D G,k G K L,k I O F,k D F I,k J A B,k A A S,k G M E,k A D T,k J L B,k I F L]),
  ([N B F M,N I K Q,P E I J,P D J L],[k A A B,k A A D,k A A F,k A A G,k A A I,k O A A,k O G F,k E Q D,k G F A,k K G T,k D B Q,k I O L,k D D B,k B G S,k G S I,k B G R,k D I I,k I O E,k J A J]), ([P G J L,P O Q R],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k O A A,k O G F,k E Q D,k B K D,k G F A,k G J S,k G K B,k K G T,k D B O,k D B Q,k D D A,k B F S,k D D B,k E S T,k L B I,k E T T,k G D T,k G L S,k F Q B,k E O S,k G M E,k M J D,k E K B,k E L S,k F A I,k J L B,k G K L,k O G I,k G B F,k M D I,k K I O,k E K F,k E I L,k I T G,k J A J,k K L D,k F Q L]),
  ([P D F L,P E Q R,P O Q S,N K O Q,N G J L,P I Q R],[k A A A,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k O A A,k O G F,k E O S,k E M L,k G F A,k G J S,k G K B,k K G T,k D B O,k D B Q,k D D A,k D D B,k E S T,k E T T,k B G S,k G D S,k J L J,k F Q B,k F Q L,k B G R,k A O R,k J J T,k K K R,k K K T,k F Q F,k I O E,k B I F,k E R Q,k D I A,k E T K,k M J T,k E I R,k F Q Q,k E K F,k E R E,k G S G,k G T E,k I T G,k I D Q,k K O G,k F I B,k J K T,k I Q M]), ([N D F L,P D G J,N K O Q],[k A A D,k A A I,k O A A,k O G F,k J A K,k D B Q,k D D G,k J A J,k E K F,k M J T,k M Q M,k I O F]),
  ([N Q R S,N K O Q,N G J L],[k A A D,k A A F,k A A G,k A A I,k M E O,k O A A,k O G F,k G J S,k D B L,k E L S,k E S O,k D B S,k E L J,k D B J,k J A B,k F A F,k O G L,k O G K]), ([P O Q R],[k A A B,k A A D,k A A F,k A A G,k A A I,k M F A,k O A A,k O G F,k O G G,k O G J,k E Q D,k G F A,k G J S,k K G T,k A A K,k D B M,k D B O,k D B S,k I L L,k D D B,k E L J,k E S T,k L B I,k B G S,k G D B,k G D S,k J A B,k O G M,k B G R,k D E G,k O G L,k G B S,k A I O,k F Q F,k I Q K,k L D L,k M G S,k E I D,k B A I]),
  ([P D F L],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k O A A,k O G F,k O G O,k E Q D,k B K D,k G F A,k G J S,k G J T,k G K B,k K G T,k D B O,k D B Q,k D B R,k D B T,k F A R,k B F S,k D D B,k E T L,k E T T,k B G S,k G D S,k F Q B,k F Q I,k F Q L,k B G R,k K I L,k B I T,k K K R,k A O T,k F Q D,k F Q F,k I M J,k E R E,k E R Q,k E T E,k E T K,k L B M,k B J K,k F S I,k F Q Q,k E Q A,k K J M,k J I T,k K J Q,k E K K,k I T G,k K K B,k K O G,k E I K,k E L D,k L B L,k E L R,k E S M,k J K S,k K K S,k D G T,k G S G,k G T E,k I S A,k I D Q,k F I E]), ([P B F M,P M S T,P A E I,P E O R,P B D J,P F M Q],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k O A A,k O G F,k O G O,k E Q D,k B K J,k G J S,k G K B,k K G T,k A F Q,k D B T,k F A R,k E T T,k G B I,k E T E,k F S B,k F T S,k G A K,k G K M,k J L A,k E K O,k K O J,k B E J,k F G O,k G S R]),
  ([N L M S,N G J L,P A E I,P K O R],[k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k O A A,k O G F,k O G O,k O G Q,k E M Q,k B K J,k G J S,k G K A,k G K B,k G K K,k K G T,k D B Q,k D B T,k F A R,k E B O,k J A K,k E T K,k L B L,k E T T,k L L L,k B G S,k J A J,k L B M,k D D G,k E L R,k E K K,k A G L,k J L I,k K J M,k O G R,k A J S,k I O F,k I O L,k K S I,k J L A,k G Q O,k K O Q,k E T E,k B T R,k G K M,k E T S,k E K O,k I A Q,k I B A,k I R I,k F G R]), ([P L M Q,P B D L,P F Q S,P A B F,P K O R],[k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k M F A,k O A A,k O G F,k O G Q,k E Q D,k G J T,k K G T,k D B Q,k D B T,k B S D,k G O R,k J A J,k E K E,k G K F,k F A B,k L B Q,k F G R,k E L R,k I R I,k J L I]),
  ([N G J L,P K O R,P A E I],[k A A D,k A A F,k A A G,k A A I,k M E O,k O A A,k O G F,k O G O,k O G Q,k O G S,k E M L,k B F T,k B K J,k G J T,k G K K,k K G T,k D B Q,k D B R,k D B T,k F A R,k E B O,k J A K,k B R L,k B K I,k G K Q,k B S D,k L L L,k B G S,k G A M,k G Q B,k K O O,k J A J,k G E L,k D D G,k B R K,k E K O,k E K E,k F R E,k B E J,k I A Q,k G K I,k G S R,k F G D,k O G T,k I M B,k E R R,k G Q O,k K S I,k E K K,k G M M,k L D I,k J F M,k E L O]), ([N I K O],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k O A A,k O G F,k O G O,k O G Q,k B O L,k E Q D,k B K D,k G J S,k G K B,k D B Q,k D B T,k F A R,k E S B,k B F S,k E T T,k J A J,k D I G,k E K G,k O I A,k G L Q,k G L S,k G M A,k G M E,k E T E,k L B L,k L B M,k E J T,k E L R,k E K K,k G S I,k J L A,k K J M,k I O L,k G B I])
]
private def rs35 : List (List Lit × List Cid) := [
  ([],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A I,k M E O,k O A A,k O G F,k O G O,k O G Q,k O I B,k E Q D,k B K D,k G J S,k G J T,k K G S,k D B R,k D B S,k F A J,k D D D,k J A K,k G K J,k G K K,k K I M,k K R T,k M J T,k B F S,k E L J,k E T L,k D D G,k E L K,k O G L,k F A G,k F Q M,k I O I,k J A B,k J B M,k J D O,k G M A,k G M S,k E L I])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.leaf rs3))) (.node (.node (.leaf rs4) (.leaf rs5)) (.node (.leaf rs6) (.node (.leaf rs7) (.leaf rs8))))) (.node (.node (.node (.leaf rs9) (.leaf rs10)) (.node (.leaf rs11) (.leaf rs12))) (.node (.node (.leaf rs13) (.leaf rs14)) (.node (.leaf rs15) (.node (.leaf rs16) (.leaf rs17)))))) (.node (.node (.node (.node (.leaf rs18) (.leaf rs19)) (.node (.leaf rs20) (.leaf rs21))) (.node (.node (.leaf rs22) (.leaf rs23)) (.node (.leaf rs24) (.node (.leaf rs25) (.leaf rs26))))) (.node (.node (.node (.leaf rs27) (.leaf rs28)) (.node (.leaf rs29) (.leaf rs30))) (.node (.node (.leaf rs31) (.leaf rs32)) (.node (.leaf rs33) (.node (.leaf rs34) (.leaf rs35))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1.H1
  intro fn
  dsimp only
  intro hp hm5 _ hm6 p0 p1 p2
  by_contra hj
  have hnc : ¬ CupCap6 fn := not_cupCap6_of_hyps (mono_of_packet hp) hm5 hm6 hj
  have he0 : EvalCl fn [P I J K] := ⟨P I J K, List.Mem.head _, p0.1⟩
  have he1 : EvalCl fn [P I J L] := ⟨P I J L, List.Mem.head _, p0.2.1⟩
  have he2 : EvalCl fn [N I K L] := ⟨N I K L, List.Mem.head _, p0.2.2.1⟩
  have he3 : EvalCl fn [N J K L] := ⟨N J K L, List.Mem.head _, p0.2.2.2⟩
  have he4 : EvalCl fn [N F G I] := ⟨N F G I, List.Mem.head _, p1.1⟩
  have he5 : EvalCl fn [P L M O] := ⟨P L M O, List.Mem.head _, p1.2⟩
  have he6 : EvalCl fn [N G I K] := ⟨N G I K, List.Mem.head _, p2⟩
  have hinit : ∀ cl ∈ initClauses, EvalCl fn cl := by
    intro cl hcl; simp only [initClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact he0
    · exact he1
    · exact he2
    · exact he3
    · exact he4
    · exact he5
    · exact he6
  exact checkProof_sound (mono_of_packet hp) hnc hinit cert_ok

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1.H1 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1_H1.main
