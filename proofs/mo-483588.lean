import OMAStatements.S_mo_483588
import Mathlib

/-!
Disproof of mo-483588.

Base graph: the 3-regular tree, realised as the reduced words over three letters (the Cayley
graph of `Z/2 * Z/2 * Z/2`, with `w ~ i·w`, the letter acting at the front of the word).
Right multiplication by a letter (acting at the back of the word) commutes with the front
action, so it gives automorphisms; they act transitively and flip each edge at the root.

Each tree vertex `w` carries a triangle `T i w` (one vertex per incident edge `i`) and a
reference vertex `Rf w`. For each tree edge `(w, i·w)`: a diamond `A, B` forces
`Rf w` and `Rf (i·w)` to have the same colour `x`, and a vertex `M` adjacent to
`T i w`, `T i (i·w)` and `Rf w` forces exactly one of `T i w`, `T i (i·w)` to have colour
`x`. In a proper 3-colouring, every triangle has exactly one vertex of colour `x`.
For an invariant probability measure, at the root the three events
`c (T i root) = c (Rf root)` have total mass `1`; across each root edge the two events have
total mass `1` and, by the flip automorphism, equal mass `1/2`. So `3/2 = 1`, absurd.
The graph is 3-colourable (orient the tree towards an end), connected, of bounded degree
and has finitely many vertex orbits.
-/

namespace OMA.P_mo_483588

open MeasureTheory

def Red : List (Fin 3) → Prop
  | [] => True
  | a :: l => l.head? ≠ some a ∧ Red l

def frontL (i : Fin 3) : List (Fin 3) → List (Fin 3)
  | [] => [i]
  | a :: t => if a = i then t else i :: a :: t

def backL (j : Fin 3) : List (Fin 3) → List (Fin 3)
  | [] => [j]
  | [a] => if a = j then [] else [a, j]
  | a :: b :: t => a :: backL j (b :: t)

theorem red_frontL (i : Fin 3) : ∀ l, Red l → Red (frontL i l)
  | [], _ => by simp [frontL, Red]
  | a :: t, h => by
    simp only [frontL]
    split_ifs with ha
    · exact h.2
    · exact ⟨by simp [ha], h⟩

theorem frontL_cons_of (a : Fin 3) (t : List (Fin 3)) (h : t.head? ≠ some a) :
    frontL a t = a :: t := by
  cases t with
  | nil => rfl
  | cons b s =>
    have : b ≠ a := by simpa using h
    simp [frontL, this]

theorem frontL_frontL (i : Fin 3) : ∀ l, Red l → frontL i (frontL i l) = l
  | [], _ => by simp [frontL]
  | a :: t, h => by
    by_cases ha : a = i
    · subst ha
      simp only [frontL, if_pos rfl]
      exact frontL_cons_of a t h.1
    · simp [frontL, ha]

theorem frontL_ne (i : Fin 3) (l : List (Fin 3)) : frontL i l ≠ l := by
  intro h
  have := congrArg List.length h
  cases l with
  | nil => simp [frontL] at this
  | cons a t =>
    simp only [frontL] at this
    split_ifs at this <;> simp at this

theorem backL_cons (j a : Fin 3) (t : List (Fin 3)) :
    backL j (a :: t) = [] ∨ (backL j (a :: t)).head? = some a := by
  cases t with
  | nil =>
    simp only [backL]
    split_ifs <;> simp
  | cons b s => right; simp [backL]

theorem red_backL (j : Fin 3) : ∀ l, Red l → Red (backL j l)
  | [], _ => by simp [backL, Red]
  | [a], _ => by
    simp only [backL]
    split_ifs with ha
    · trivial
    · exact ⟨by simp [Ne.symm ha], by simp [Red]⟩
  | a :: b :: t, h => by
    simp only [backL]
    refine ⟨?_, red_backL j (b :: t) h.2⟩
    rcases backL_cons j b t with h0 | h0
    · rw [h0]; simp
    · rw [h0]; exact h.1

theorem backL_backL (j : Fin 3) : ∀ l, Red l → backL j (backL j l) = l
  | [], _ => by simp [backL]
  | [a], _ => by
    by_cases ha : a = j
    · subst ha; simp [backL]
    · simp [backL, ha]
  | a :: b :: t, h => by
    have ih := backL_backL j (b :: t) h.2
    have hab : b ≠ a := by simpa [Red] using h.1
    simp only [backL]
    rcases hX : backL j (b :: t) with _ | ⟨c, Y⟩
    · rw [hX] at ih
      have : backL j [] = [j] := rfl
      rw [this] at ih
      -- ih : [j] = b :: t
      have hb : b = j := by simp at ih; exact ih.1.symm
      have ht : t = [] := by simp at ih; exact ih.2
      subst ht
      have haj : a ≠ j := hb ▸ fun e => hab (e.symm)
      simp [backL, haj, hb]
    · rw [hX] at ih
      simp only [backL]
      rw [ih]

theorem front_back (i j : Fin 3) : ∀ l, frontL i (backL j l) = backL j (frontL i l)
  | [] => by
    simp only [backL, frontL]
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  | [a] => by
    simp only [backL, frontL]
    by_cases ha : a = j <;> by_cases hb : a = i <;> simp [ha, hb, frontL, backL] <;>
      first | rfl | (subst_vars; simp_all [frontL, backL]) | simp_all [frontL, backL]
  | a :: b :: t => by
    simp only [backL, frontL]
    by_cases ha : a = i
    · simp [ha]
    · simp [ha, backL]

abbrev Word := {l : List (Fin 3) // Red l}

def root : Word := ⟨[], trivial⟩

def Lw (i : Fin 3) (w : Word) : Word := ⟨frontL i w.1, red_frontL i _ w.2⟩

def Rw (j : Fin 3) (w : Word) : Word := ⟨backL j w.1, red_backL j _ w.2⟩

theorem Lw_Lw (i : Fin 3) (w : Word) : Lw i (Lw i w) = w :=
  Subtype.ext (frontL_frontL i w.1 w.2)

theorem Rw_Rw (j : Fin 3) (w : Word) : Rw j (Rw j w) = w :=
  Subtype.ext (backL_backL j w.1 w.2)

theorem Rw_Lw (i j : Fin 3) (w : Word) : Rw j (Lw i w) = Lw i (Rw j w) :=
  Subtype.ext (front_back i j w.1).symm

theorem Lw_ne (i : Fin 3) (w : Word) : Lw i w ≠ w := fun h =>
  frontL_ne i w.1 (congrArg Subtype.val h)

def Rperm (j : Fin 3) : Word ≃ Word where
  toFun := Rw j
  invFun := Rw j
  left_inv := Rw_Rw j
  right_inv := Rw_Rw j

theorem exists_equiv : ∀ (l : List (Fin 3)) (h : Red l), ∃ e : Word ≃ Word,
    (∀ i w, e (Lw i w) = Lw i (e w)) ∧ e root = ⟨l, h⟩
  | [], h => ⟨Equiv.refl _, fun _ _ => rfl, rfl⟩
  | a :: t, h => by
    obtain ⟨e, he, he0⟩ := exists_equiv t h.2
    refine ⟨(Rperm a).trans e, ?_, ?_⟩
    · intro i w
      simp only [Equiv.trans_apply]
      change e (Rw a (Lw i w)) = Lw i (e (Rw a w))
      rw [Rw_Lw, he]
    · simp only [Equiv.trans_apply]
      have h1 : (Rperm a) root = Lw a root := Subtype.ext rfl
      rw [h1, he, he0]
      exact Subtype.ext (frontL_cons_of a t h.1)

inductive Kind
  | T (i : Fin 3)
  | Rf
  | A (i : Fin 3)
  | B (i : Fin 3)
  | M (i : Fin 3)
  deriving DecidableEq, Fintype

abbrev V := Word × Kind

def E : V → V → Prop
  | (w, .T i), (w', .T j) => (w' = w ∧ i ≠ j) ∨ (j = i ∧ w' = Lw i w)
  | (w, .M i), (w', .T j) => j = i ∧ (w' = w ∨ w' = Lw i w)
  | (w, .M _), (w', .Rf) => w' = w
  | (w, .A i), (w', .B j) => j = i ∧ w' = w
  | (w, .A i), (w', .Rf) => w' = w ∨ w' = Lw i w
  | (w, .B i), (w', .Rf) => w' = w ∨ w' = Lw i w
  | _, _ => False

def Γ : SimpleGraph V where
  Adj x y := x ≠ y ∧ (E x y ∨ E y x)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem adj_iff {x y : V} : Γ.Adj x y ↔ x ≠ y ∧ (E x y ∨ E y x) := Iff.rfl

theorem adj_of_E {x y : V} (hne : x ≠ y) (h : E x y) : Γ.Adj x y :=
  adj_iff.mpr ⟨hne, Or.inl h⟩

/-! ### Automorphisms -/

theorem E_map (e : Word ≃ Word) (he : ∀ i w, e (Lw i w) = Lw i (e w)) (x y : V) :
    E (e x.1, x.2) (e y.1, y.2) ↔ E x y := by
  obtain ⟨w, k⟩ := x
  obtain ⟨w', k'⟩ := y
  have h1 : ∀ i, (e w' = Lw i (e w)) ↔ (w' = Lw i w) := by
    intro i; rw [← he, e.apply_eq_iff_eq]
  have h2 : (e w' = e w) ↔ (w' = w) := e.apply_eq_iff_eq
  cases k <;> cases k' <;> simp only [E, h1, h2]

def liftIso (e : Word ≃ Word) (he : ∀ i w, e (Lw i w) = Lw i (e w)) : Γ ≃g Γ where
  toEquiv := Equiv.prodCongr e (Equiv.refl Kind)
  map_rel_iff' := by
    intro x y
    rw [adj_iff, adj_iff]
    change ((e x.1, x.2) ≠ (e y.1, y.2) ∧ (E (e x.1, x.2) (e y.1, y.2) ∨
      E (e y.1, y.2) (e x.1, x.2))) ↔ (x ≠ y ∧ (E x y ∨ E y x))
    rw [E_map e he, E_map e he]
    have : (e x.1, x.2) ≠ (e y.1, y.2) ↔ x ≠ y := by
      obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y
      simp [Prod.ext_iff, e.apply_eq_iff_eq]
    rw [this]

theorem liftIso_apply (e : Word ≃ Word) (he : ∀ i w, e (Lw i w) = Lw i (e w)) (x : V) :
    liftIso e he x = (e x.1, x.2) := rfl

/-! ### Colouring -/

def rl (n : ℕ) : Fin 3 := if n % 2 = 0 then 0 else 1

def ray : ℕ → List (Fin 3)
  | 0 => []
  | n + 1 => rl n :: ray n

def outL (l : List (Fin 3)) : Fin 3 := if l = ray l.length then rl l.length else l.headD 0

theorem rl_succ_ne (n : ℕ) : rl (n + 1) ≠ rl n := by
  unfold rl
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have : (n + 1) % 2 = 1 := by omega
    simp [h, this]
  · have : (n + 1) % 2 = 0 := by omega
    simp [h, this]

theorem child (l : List (Fin 3)) (i : Fin 3) (hl : l.head? ≠ some i) :
    outL l = i ↔ outL (i :: l) ≠ i := by
  unfold outL
  simp only [List.length_cons]
  by_cases h1 : l = ray l.length
  · rw [if_pos h1]
    by_cases h2 : i :: l = ray (l.length + 1)
    · rw [if_pos h2]
      have hi : i = rl l.length := by
        simp only [ray] at h2
        exact (List.cons.inj h2).1
      subst hi
      simp [rl_succ_ne]
    · rw [if_neg h2]
      simp only [List.headD_cons, ne_eq, not_true_eq_false, iff_false]
      intro h
      apply h2
      simp only [ray]
      rw [h, ← h1]
  · rw [if_neg h1]
    cases l with
    | nil => exact absurd rfl h1
    | cons a t =>
      have ha : a ≠ i := by simpa using hl
      have h2 : ¬ (i :: a :: t = ray ((a :: t).length + 1)) := by
        intro h
        simp only [ray] at h
        exact h1 (List.cons.inj h).2
      rw [if_neg h2]
      simp [ha]

def out (w : Word) : Fin 3 := outL w.1

theorem out_xor (w : Word) (i : Fin 3) : out w = i ↔ out (Lw i w) ≠ i := by
  obtain ⟨l, hl⟩ := w
  simp only [out, Lw]
  cases l with
  | nil => exact child [] i (by simp)
  | cons a t =>
    by_cases ha : a = i
    · subst ha
      simp only [frontL, if_pos rfl]
      have := child t a hl.1
      tauto
    · simp only [frontL, if_neg ha]
      exact child (a :: t) i (by simp [ha])

def col : V → Fin 3
  | (w, .T i) => i - out w
  | (_, .Rf) => 0
  | (_, .A _) => 1
  | (_, .B _) => 2
  | (w, .M i) => -((i - out w) + (i - out (Lw i w)))

theorem fin3_a : ∀ i a b : Fin 3, (a = i ↔ b ≠ i) → i - a ≠ i - b := by decide

theorem fin3_b : ∀ i a b : Fin 3, (a = i ↔ b ≠ i) →
    -((i - a) + (i - b)) ≠ i - a ∧ -((i - a) + (i - b)) ≠ i - b ∧
      -((i - a) + (i - b)) ≠ 0 := by decide

theorem col_E (x y : V) (h : E x y) : col x ≠ col y := by
  obtain ⟨w, k⟩ := x
  obtain ⟨w', k'⟩ := y
  have hx := fun i => out_xor w i
  rcases k with i | _ | i | i | i <;> rcases k' with j | _ | j | j | j <;>
    simp only [E] at h <;> simp only [col]
  all_goals first
    | decide
    | (rcases h with ⟨rfl, hij⟩ | ⟨rfl, rfl⟩
       · exact fun h' => hij (sub_left_inj.mp h')
       · exact fin3_a _ _ _ (hx _))
    | (obtain ⟨rfl, rfl | rfl⟩ := h
       · exact (fin3_b _ _ _ (hx _)).1
       · exact (fin3_b _ _ _ (hx _)).2.1)
    | exact (fin3_b _ _ _ (hx _)).2.2

def coloring : Γ.Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk col (by
    intro x y h
    rcases (adj_iff.mp h).2 with h' | h'
    · exact col_E x y h'
    · exact (col_E y x h').symm)

theorem chrom : Γ.chromaticNumber = ((3 : ℕ) : ℕ∞) := by
  apply le_antisymm
  · exact SimpleGraph.Colorable.chromaticNumber_le ⟨coloring⟩
  · apply SimpleGraph.le_chromaticNumber_of_pairwise_adj (ι := Fin 3) (by simp)
      (fun i => (root, Kind.T i))
    intro i j hij
    refine adj_of_E (by simp [hij]) ?_
    simp only [E] <;> simp_all

/-! ### Connectivity, degree, orbits -/

theorem gadget (w : Word) (k : Kind) : Γ.Reachable (w, Kind.T 0) (w, k) := by
  have hT : ∀ i, Γ.Reachable (w, Kind.T 0) (w, Kind.T i) := by
    intro i
    by_cases hi : i = 0
    · subst hi; rfl
    · exact (adj_of_E (by simp [Ne.symm hi]) (by simp only [E] <;> simp <;> exact Or.inl (Ne.symm hi))).reachable
  have hM : ∀ i, Γ.Reachable (w, Kind.T 0) (w, Kind.M i) := by
    intro i
    refine (hT i).trans ?_
    exact (adj_of_E (by simp) (by simp only [E] <;> simp_all)).symm.reachable
  have hR : Γ.Reachable (w, Kind.T 0) (w, Kind.Rf) :=
    (hM 0).trans (adj_of_E (by simp) (by simp only [E])).reachable
  cases k with
  | T i => exact hT i
  | Rf => exact hR
  | M i => exact hM i
  | A i =>
    exact hR.trans (adj_of_E (by simp) (by simp only [E] <;> simp_all)).symm.reachable
  | B i =>
    exact hR.trans (adj_of_E (by simp) (by simp only [E] <;> simp_all)).symm.reachable

theorem reach_root : ∀ (l : List (Fin 3)) (h : Red l),
    Γ.Reachable (root, Kind.T 0) (⟨l, h⟩, Kind.T 0)
  | [], h => by rfl
  | a :: t, h => by
    have ih := reach_root t h.2
    have hw : Lw a ⟨t, h.2⟩ = ⟨a :: t, h⟩ := Subtype.ext (frontL_cons_of a t h.1)
    have e1 : Γ.Adj (⟨t, h.2⟩, Kind.T a) (Lw a ⟨t, h.2⟩, Kind.T a) := by
      refine adj_of_E ?_ ?_
      · intro h'; exact Lw_ne a _ (congrArg Prod.fst h').symm
      · simp only [E] <;> simp_all
    rw [hw] at e1
    exact ih.trans ((gadget _ _).trans (e1.reachable.trans (gadget _ _).symm))

theorem connected : Γ.Connected := by
  have h : ∀ v : V, Γ.Reachable (root, Kind.T 0) v := by
    rintro ⟨⟨l, hl⟩, k⟩
    exact (reach_root l hl).trans (gadget _ k)
  haveI : Nonempty V := ⟨(root, Kind.T 0)⟩
  exact ⟨fun u v => (h u).symm.trans (h v)⟩

theorem E_base (x y : V) (h : E x y) : y.1 = x.1 ∨ ∃ i, y.1 = Lw i x.1 := by
  obtain ⟨w, k⟩ := x
  obtain ⟨w', k'⟩ := y
  cases k <;> cases k' <;> simp only [E] at h
  all_goals first
    | (rcases h with ⟨h1, _⟩ | ⟨_, h1⟩
       · exact Or.inl h1
       · exact Or.inr ⟨_, h1⟩)
    | (obtain ⟨_, h1 | h1⟩ := h
       · exact Or.inl h1
       · exact Or.inr ⟨_, h1⟩)
    | (exact Or.inl h)
    | (exact Or.inl h.2)
    | (rcases h with h1 | h1
       · exact Or.inl h1
       · exact Or.inr ⟨_, h1⟩)

def nbr (w : Word) : Option (Fin 3) × Kind → V
  | (none, k) => (w, k)
  | (some i, k) => (Lw i w, k)

theorem bdd (v : V) : (Γ.neighborSet v).encard ≤ (Fintype.card (Option (Fin 3) × Kind) : ℕ∞) := by
  classical
  have hsub : Γ.neighborSet v ⊆ ((Finset.univ.image (nbr v.1) : Finset V) : Set V) := by
    intro y hy
    have hy' : Γ.Adj v y := hy
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    have hb : y.1 = v.1 ∨ ∃ i, y.1 = Lw i v.1 := by
      rcases (adj_iff.mp hy').2 with h | h
      · exact E_base v y h
      · rcases E_base y v h with h1 | ⟨i, h1⟩
        · exact Or.inl h1.symm
        · exact Or.inr ⟨i, by rw [h1, Lw_Lw]⟩
    rcases hb with h1 | ⟨i, h1⟩
    · exact ⟨(none, y.2), by simp [nbr, ← h1]⟩
    · exact ⟨(some i, y.2), by simp [nbr, ← h1]⟩
  calc (Γ.neighborSet v).encard ≤ ((Finset.univ.image (nbr v.1) : Finset V) : Set V).encard :=
        Set.encard_le_encard hsub
    _ = ((Finset.univ.image (nbr v.1)).card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ _ := by
        exact_mod_cast (Finset.card_image_le.trans (le_of_eq Finset.card_univ))

theorem cocompact : ∃ S : Finset V, ∀ v, ∃ φ : Γ ≃g Γ, ∃ s ∈ S, φ s = v := by
  classical
  refine ⟨Finset.univ.image (fun k : Kind => (root, k)), ?_⟩
  rintro ⟨⟨l, hl⟩, k⟩
  obtain ⟨e, he, he0⟩ := exists_equiv l hl
  refine ⟨liftIso e he, (root, k), by simp, ?_⟩
  rw [liftIso_apply, he0]

/-! ### The measure argument -/

def flipIso (i : Fin 3) : Γ ≃g Γ := liftIso (Rperm i) (fun j w => Rw_Lw j i w)

theorem fin3_c : ∀ a b x y : Fin 3, a ≠ b → x ≠ a → x ≠ b → y ≠ a → y ≠ b → x = y := by
  decide

theorem fin3_d : ∀ m t1 t2 x : Fin 3, m ≠ t1 → m ≠ t2 → t1 ≠ t2 → m ≠ x →
    (t1 = x ∨ t2 = x) := by decide

theorem fin3_e : ∀ a b c x : Fin 3, a ≠ b → a ≠ c → b ≠ c → (a = x ∨ b = x ∨ c = x) := by
  decide

end OMA.P_mo_483588

namespace OMA.P_mo_483588

theorem ne_lw (i : Fin 3) (k k' : Kind) : (root, k) ≠ (Lw i root, k') := fun h =>
  Lw_ne i root (congrArg Prod.fst h).symm

theorem forced_ref (c : V → Fin 3) (p : ∀ x y, x ≠ y → E x y → c x ≠ c y) (i : Fin 3) :
    c (Lw i root, Kind.Rf) = c (root, Kind.Rf) := by
  have hab := p (root, Kind.A i) (root, Kind.B i) (by simp) (by simp [E])
  have hxa := p (root, Kind.A i) (root, Kind.Rf) (by simp) (by simp [E])
  have hxb := p (root, Kind.B i) (root, Kind.Rf) (by simp) (by simp [E])
  have hya := p (root, Kind.A i) (Lw i root, Kind.Rf) (ne_lw _ _ _) (by simp [E])
  have hyb := p (root, Kind.B i) (Lw i root, Kind.Rf) (ne_lw _ _ _) (by simp [E])
  exact (fin3_c _ _ _ _ hab (Ne.symm hxa) (Ne.symm hxb) (Ne.symm hya) (Ne.symm hyb)).symm

theorem forced_edge (c : V → Fin 3) (p : ∀ x y, x ≠ y → E x y → c x ≠ c y) (i : Fin 3) :
    (c (root, Kind.T i) = c (root, Kind.Rf) ∨
      c (Lw i root, Kind.T i) = c (Lw i root, Kind.Rf)) ∧
    ¬ (c (root, Kind.T i) = c (root, Kind.Rf) ∧
      c (Lw i root, Kind.T i) = c (Lw i root, Kind.Rf)) := by
  have hr := forced_ref c p i
  have hm1 := p (root, Kind.M i) (root, Kind.T i) (by simp) (by simp [E])
  have hm2 := p (root, Kind.M i) (Lw i root, Kind.T i) (ne_lw _ _ _) (by simp [E])
  have hT := p (root, Kind.T i) (Lw i root, Kind.T i) (ne_lw _ _ _) (by simp [E])
  have hmx := p (root, Kind.M i) (root, Kind.Rf) (by simp) (by simp [E])
  rw [hr]
  refine ⟨fin3_d _ _ _ _ hm1 hm2 hT hmx, ?_⟩
  rintro ⟨h1, h2⟩
  exact hT (h1.trans h2.symm)

theorem forced_root (c : V → Fin 3) (p : ∀ x y, x ≠ y → E x y → c x ≠ c y) :
    (∀ i j : Fin 3, i ≠ j →
      ¬ (c (root, Kind.T i) = c (root, Kind.Rf) ∧ c (root, Kind.T j) = c (root, Kind.Rf))) ∧
    (c (root, Kind.T 0) = c (root, Kind.Rf) ∨ c (root, Kind.T 1) = c (root, Kind.Rf) ∨
      c (root, Kind.T 2) = c (root, Kind.Rf)) := by
  have hne : ∀ i j : Fin 3, i ≠ j → c (root, Kind.T i) ≠ c (root, Kind.T j) := fun i j hij =>
    p _ _ (by simp [hij]) (by simp [E, hij])
  refine ⟨fun i j hij ⟨h1, h2⟩ => hne i j hij (h1.trans h2.symm), ?_⟩
  exact fin3_e _ _ _ _ (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 1 2 (by decide))

end OMA.P_mo_483588

open OMA.P_mo_483588 MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483588.main) := by
  intro h
  obtain ⟨μ, h1, h2, h3⟩ := h V Γ 3 connected chrom ⟨_, bdd⟩ cocompact
  let _ : MeasurableSpace (V → Fin 3) := borel _
  have _ : BorelSpace (V → Fin 3) := ⟨rfl⟩
  have hprop : ∀ c : V → Fin 3, c ∉ {c : V → Fin 3 | ∃ u v, Γ.Adj u v ∧ c u = c v} →
      ∀ x y, x ≠ y → E x y → c x ≠ c y := by
    intro c hc x y hxy hE heq
    exact hc ⟨x, y, adj_of_E hxy hE, heq⟩
  have hEm : ∀ a b : V, MeasurableSet {c : V → Fin 3 | c a = c b} := fun a b =>
    (isClosed_eq (continuous_apply a) (continuous_apply b)).measurableSet
  have hfull : μ (Set.univ \ {c : V → Fin 3 | ∃ u v, Γ.Adj u v ∧ c u = c v}) = 1 :=
    (measure_sdiff_null h2).trans h1
  have two : ∀ A B : Set (V → Fin 3), MeasurableSet B →
      A ∩ B ⊆ {c : V → Fin 3 | ∃ u v, Γ.Adj u v ∧ c u = c v} →
      Set.univ \ {c : V → Fin 3 | ∃ u v, Γ.Adj u v ∧ c u = c v} ⊆ A ∪ B → μ A + μ B = 1 := by
    intro A B hB hi hu
    have e1 := measure_union_add_inter (μ := μ) A hB
    rw [measure_mono_null hi h2, add_zero] at e1
    rw [← e1]
    apply le_antisymm
    · exact h1 ▸ measure_mono (Set.subset_univ _)
    · exact hfull ▸ measure_mono hu
  have hedge : ∀ i : Fin 3, μ {c : V → Fin 3 | c (root, Kind.T i) = c (root, Kind.Rf)} +
      μ {c : V → Fin 3 | c (Lw i root, Kind.T i) = c (Lw i root, Kind.Rf)} = 1 := by
    intro i
    apply two _ _ (hEm _ _)
    · rintro c ⟨hc1, hc2⟩
      by_contra hc
      exact (forced_edge c (hprop c hc) i).2 ⟨hc1, hc2⟩
    · rintro c ⟨-, hc⟩
      exact (forced_edge c (hprop c hc) i).1
  have hflip : ∀ i : Fin 3,
      μ {c : V → Fin 3 | c (Lw i root, Kind.T i) = c (Lw i root, Kind.Rf)} =
      μ {c : V → Fin 3 | c (root, Kind.T i) = c (root, Kind.Rf)} := by
    intro i
    have hf : Measurable (fun c : V → Fin 3 => c ∘ (flipIso i)) :=
      (continuous_pi (fun v => continuous_apply ((flipIso i) v))).measurable
    have hpre : (fun c : V → Fin 3 => c ∘ (flipIso i)) ⁻¹'
          {c : V → Fin 3 | c (root, Kind.T i) = c (root, Kind.Rf)} =
        {c : V → Fin 3 | c (Lw i root, Kind.T i) = c (Lw i root, Kind.Rf)} := by
      ext c
      have : (Rperm i) root = Lw i root := Subtype.ext rfl
      exact Iff.rfl
    rw [← hpre, ← Measure.map_apply hf (hEm _ _), h3 (flipIso i)]
  have hroot : μ {c : V → Fin 3 | c (root, Kind.T 0) = c (root, Kind.Rf)} +
      μ {c : V → Fin 3 | c (root, Kind.T 1) = c (root, Kind.Rf)} +
      μ {c : V → Fin 3 | c (root, Kind.T 2) = c (root, Kind.Rf)} = 1 := by
    have e01 := measure_union_add_inter (μ := μ)
      {c : V → Fin 3 | c (root, Kind.T 0) = c (root, Kind.Rf)} (hEm (root, Kind.T 1) (root, Kind.Rf))
    have hpair : ∀ i j : Fin 3, i ≠ j →
        {c : V → Fin 3 | c (root, Kind.T i) = c (root, Kind.Rf)} ∩
          {c : V → Fin 3 | c (root, Kind.T j) = c (root, Kind.Rf)} ⊆
          {c : V → Fin 3 | ∃ u v, Γ.Adj u v ∧ c u = c v} := by
      rintro i j hij c ⟨hc1, hc2⟩
      by_contra hc
      exact (forced_root c (hprop c hc)).1 i j hij ⟨hc1, hc2⟩
    rw [measure_mono_null (hpair 0 1 (by decide)) h2, add_zero] at e01
    rw [← e01]
    apply two _ _ (hEm _ _)
    · rintro c ⟨hc1 | hc1, hc2⟩
      · exact hpair 0 2 (by decide) ⟨hc1, hc2⟩
      · exact hpair 1 2 (by decide) ⟨hc1, hc2⟩
    · rintro c ⟨-, hc⟩
      rcases (forced_root c (hprop c hc)).2 with h' | h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inl (Or.inr h')
      · exact Or.inr h'
  have hhalf : ∀ i : Fin 3, μ {c : V → Fin 3 | c (root, Kind.T i) = c (root, Kind.Rf)} +
      μ {c : V → Fin 3 | c (root, Kind.T i) = c (root, Kind.Rf)} = 1 := by
    intro i
    have := hedge i
    rwa [hflip i] at this
  set a0 := μ {c : V → Fin 3 | c (root, Kind.T 0) = c (root, Kind.Rf)}
  set a1 := μ {c : V → Fin 3 | c (root, Kind.T 1) = c (root, Kind.Rf)}
  set a2 := μ {c : V → Fin 3 | c (root, Kind.T 2) = c (root, Kind.Rf)}
  have e0 := hhalf 0
  have e1 := hhalf 1
  have e2 := hhalf 2
  have key : (a0 + a1 + a2) + (a0 + a1 + a2) = 3 := by
    calc (a0 + a1 + a2) + (a0 + a1 + a2) = (a0 + a0) + (a1 + a1) + (a2 + a2) := by ring
      _ = 3 := by rw [e0, e1, e2]; norm_num
  rw [hroot] at key
  norm_num at key
