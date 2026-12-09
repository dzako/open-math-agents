import OMAStatements.S_oeis_a179831

-- Problem: oeis-a179831 (statement written in this run, statements/oeis-a179831.lean)
-- Credit: @julianibarz

namespace A179831
open OMA.S_oeis_a179831

inductive Tree
  | tip
  | node (left right : Tree)

open A179831.Tree

def bud : Tree := node tip tip

def size : Tree → ℕ
  | tip => 0
  | node l r => size l + size r + 1

/-- The first map scans a tree after dropping its first bit. The second scans
its pairs after dropping the last zero, prepending its output to a seed tree. -/
def rearrange : Tree → Tree × (Tree → Tree)
  | tip => (tip, id)
  | node l r =>
    let a := rearrange l
    let b := rearrange r
    (a.2 (match r with | tip => bud | node _ _ => node b.1 tip),
     fun s => match l with | tip => node tip (b.2 s) | node _ _ => node (b.2 s) a.1)

def U (t : Tree) : Tree := (rearrange t).1
def J (t s : Tree) : Tree := (rearrange t).2 s
def V (t : Tree) : Tree := J t bud
def H (t : Tree) : Tree := U (V t)

@[simp] lemma U_tip : U tip = tip := rfl
@[simp] lemma U_node_tip (l : Tree) : U (node l tip) = V l := rfl
@[simp] lemma U_node_node (l r s : Tree) :
    U (node l (node r s)) = J l (node (U (node r s)) tip) := rfl
@[simp] lemma J_tip (s : Tree) : J tip s = s := rfl
@[simp] lemma J_node_tip (r s : Tree) : J (node tip r) s = node tip (J r s) := rfl
@[simp] lemma J_node_node (a b r s : Tree) :
    J (node (node a b) r) s = node (J r s) (U (node a b)) := rfl

lemma size_rearrange (t : Tree) :
    size (U t) = size t ∧ ∀ s, size (J t s) = size t + size s := by
  induction t with
  | tip => simp [size]
  | node l r ihl ihr =>
    constructor
    · cases r with
      | tip => simp [V, ihl.2, bud, size]
      | node a b =>
        simp only [U_node_node, ihl.2, size, Nat.add_zero]
        have hh := ihr.1
        simp only [size] at hh
        omega
    · intro s
      cases l with
      | tip => simp [ihr.2, size]; omega
      | node a b =>
        simp only [J_node_node, ihr.2, size]
        have hh := ihl.1
        simp only [size] at hh
        omega

lemma size_V (t : Tree) : size (V t) = size t + 1 := (size_rearrange t).2 bud

lemma V_ne_tip (t : Tree) : V t ≠ tip := by
  intro h
  have hh := size_V t
  rw [h] at hh
  simp [size] at hh

/-- Little-endian preorder code, including both the root and the last leaf. -/
def code : Tree → List ℕ
  | tip => [0]
  | node l r => code r ++ code l ++ [1]

def tailCode : Tree → List ℕ
  | tip => []
  | node l r => tailCode r ++ code l ++ [1]

def headCode : Tree → List ℕ
  | tip => []
  | node l r => code r ++ code l

lemma code_tail (t : Tree) : code t = 0 :: tailCode t := by
  induction t with
  | tip => rfl
  | node l r _ hr => simp [code, tailCode, hr]

lemma length_code (t : Tree) : (code t).length = 2 * size t + 1 := by
  induction t with
  | tip => rfl
  | node l r hl hr =>
    simp only [code, size, List.length_append, List.length_cons, List.length_nil, hl, hr]
    omega

lemma code_lt (t : Tree) {x : ℕ} (hx : x ∈ code t) : x < 2 := by
  induction t with
  | tip => simp [code] at hx; omega
  | node l r ihl ihr =>
    simp only [code, List.mem_append, List.mem_singleton] at hx
    rcases hx with (h | h) | rfl
    · exact ihr h
    · exact ihl h
    · decide

def expand (d : List ℕ) : List ℕ := d.flatMap (fun x => [x % 2, x / 2])

/-- Pair the bits of the headless and tailless codes into base-four digits. -/
def pairCodes : Tree → List ℕ × List ℕ
  | tip => ([], [])
  | node l r =>
    let a := pairCodes l
    let b := pairCodes r
    ((match r with | tip => [0] | node _ _ => b.1 ++ [1]) ++ a.2,
     b.2 ++ (match l with | tip => [2] | node _ _ => a.1 ++ [3]))

def hp (t : Tree) : List ℕ := (pairCodes t).1
def tp (t : Tree) : List ℕ := (pairCodes t).2

@[simp] lemma hp_tip : hp tip = [] := rfl
@[simp] lemma hp_node_tip (l : Tree) : hp (node l tip) = [0] ++ tp l := rfl
@[simp] lemma hp_node_node (l a b : Tree) :
    hp (node l (node a b)) = (hp (node a b) ++ [1]) ++ tp l := rfl
@[simp] lemma tp_tip : tp tip = [] := rfl
@[simp] lemma tp_node_tip (r : Tree) : tp (node tip r) = tp r ++ [2] := rfl
@[simp] lemma tp_node_node (a b r : Tree) :
    tp (node (node a b) r) = tp r ++ (hp (node a b) ++ [3]) := rfl

lemma expand_append (a b : List ℕ) : expand (a ++ b) = expand a ++ expand b := by
  simp [expand]

@[simp] lemma expand_zero : expand [0] = [0, 0] := rfl
@[simp] lemma expand_one : expand [1] = [1, 0] := rfl
@[simp] lemma expand_two : expand [2] = [0, 1] := rfl
@[simp] lemma expand_three : expand [3] = [1, 1] := rfl

lemma expand_pairs (t : Tree) :
    expand (hp t) = headCode t ∧ expand (tp t) = tailCode t := by
  induction t with
  | tip => exact ⟨rfl, rfl⟩
  | node l r ihl ihr =>
    constructor
    · cases r with
      | tip => rw [hp_node_tip, expand_append, expand_zero, ihl.2]; simp [headCode, code, code_tail l]
      | node a b =>
        rw [hp_node_node, expand_append, expand_append, ihr.1, ihl.2]
        simp [headCode, code, code_tail l, List.append_assoc]
    · cases l with
      | tip => simp [expand_append, ihr.2, tailCode, code]
      | node a b =>
        rw [tp_node_node, expand_append, expand_append, ihr.2, ihl.1]
        simp [tailCode, headCode, code, List.append_assoc]

lemma pair_lt (t : Tree) :
    (∀ x ∈ hp t, x < 4) ∧ (∀ x ∈ tp t, x < 4) := by
  induction t with
  | tip => simp
  | node l r ihl ihr =>
    constructor
    · cases r <;> simp <;> grind
    · cases l <;> simp <;> grind

end A179831

namespace A179831
open OMA.S_oeis_a179831 A179831.Tree

def w (t : Tree) : Word := ⟨Nat.ofDigits 2 (code t), (code t).length⟩

@[simp] lemma w_tip : w tip = leaf := rfl
@[simp] lemma w_node (l r : Tree) : w (node l r) = fork (w l) (w r) := by
  simp only [w, code, fork, Nat.ofDigits_append, Nat.ofDigits_singleton, List.length_append,
    List.length_cons, List.length_nil]
  congr 1 <;> ring

def mirror : Tree → Tree
  | tip => tip
  | node l r => node (mirror r) (mirror l)

def mw (t : Tree) : Word := w (mirror t)

@[simp] lemma mw_tip : mw tip = leaf := rfl
@[simp] lemma mw_node (l r : Tree) : mw (node l r) = fork (mw r) (mw l) := w_node _ _
@[simp] lemma mw_bud : mw bud = fork leaf leaf := rfl

lemma mirror_mirror (t : Tree) : mirror (mirror t) = t := by
  induction t <;> simp [mirror, *]

lemma pair_fold (t : Tree) :
    (∀ ss, t ≠ tip → (hp t).foldl (fun ss a => baseFourStep a ss) ss = mw (U t) :: ss) ∧
    (∀ s ss, (tp t).foldl (fun ss a => baseFourStep a ss) (mw s :: ss) = mw (J t s) :: ss) := by
  classical
  induction t with
  | tip => simp
  | node l r ihl ihr =>
    constructor
    · intro ss _
      cases r with
      | tip => simpa [baseFourStep, V] using ihl.2 bud ss
      | node a b =>
        have hh := ihr.1 ss (by simp)
        simp only [hp_node_node, List.foldl_append, List.foldl_cons, List.foldl_nil, U_node_node]
        rw [hh]
        rw [show baseFourStep 1 (mw (U (node a b)) :: ss) =
          mw (node (U (node a b)) tip) :: ss by simp [baseFourStep]]
        exact ihl.2 (node (U (node a b)) tip) ss
    · intro s ss
      cases l with
      | tip =>
        simp only [tp_node_tip, List.foldl_append, List.foldl_cons, List.foldl_nil, J_node_tip]
        rw [ihr.2 s ss]
        simp [baseFourStep]
      | node a b =>
        have hh := ihl.1 (mw (J r s) :: ss) (by simp)
        simp only [tp_node_node, List.foldl_append, List.foldl_cons, List.foldl_nil, J_node_node]
        rw [ihr.2 s ss, hh]
        simp [baseFourStep]

lemma reflect_fold (t : Tree) (ss : List Word) :
    (code t).foldl reflectionStep ss = w (mirror t) :: ss := by
  induction t generalizing ss with
  | tip => rfl
  | node l r ihl ihr => simp [code, List.foldl_append, ihl, ihr, mirror, reflectionStep]

lemma binary_div (t : Tree) : (w t).bits / 2 = Nat.ofDigits 2 (tailCode t) := by
  simp only [w, code_tail t, Nat.ofDigits_cons]
  omega

lemma digits_tail (t : Tree) : Nat.digits 2 ((w t).bits / 2) = tailCode t := by
  rw [binary_div]
  apply Nat.digits_ofDigits 2 (by decide)
  · intro x hx
    apply code_lt t
    rw [code_tail]
    exact List.mem_cons_of_mem _ hx
  · intro h
    cases t with
    | tip => exact False.elim (h rfl)
    | node l r => simp [tailCode, List.append_assoc]

lemma of_expand (d : List ℕ) (hd : ∀ a ∈ d, a < 4) :
    Nat.ofDigits 2 (expand d ++ [1]) = Nat.ofDigits 4 (d ++ [1]) := by
  induction d with
  | nil => rfl
  | cons a d ih =>
    have ha := hd a List.mem_cons_self
    have ht : ∀ a ∈ d, a < 4 := fun a h => hd a (List.mem_cons_of_mem _ h)
    have harr : expand (a :: d) = (a % 2) :: (a / 2) :: expand d := rfl
    simp only [harr, List.cons_append, Nat.ofDigits_cons, ih ht]
    omega

lemma ofDigits_append_one_pos (d : List ℕ) : 0 < Nat.ofDigits 4 (d ++ [1]) := by
  rw [Nat.ofDigits_append]
  simp

lemma scan_digits (d : List ℕ) (ss : List Word) (hd : ∀ a ∈ d, a < 4) :
    baseFourScan (Nat.ofDigits 4 (d ++ [1])) ss = d.foldl (fun ss a => baseFourStep a ss) ss := by
  induction d generalizing ss with
  | nil => rw [show Nat.ofDigits 4 ([] ++ [1]) = 1 from rfl, baseFourScan]; rfl
  | cons a d ih =>
    have ha := hd a List.mem_cons_self
    have ht : ∀ a ∈ d, a < 4 := fun a h => hd a (List.mem_cons_of_mem _ h)
    simp only [List.cons_append, Nat.ofDigits_cons, List.foldl_cons]
    have hpos := ofDigits_append_one_pos d
    rw [baseFourScan, if_neg (by omega),
      show (a + 4 * Nat.ofDigits 4 (d ++ [1])) / 4 =
        Nat.ofDigits 4 (d ++ [1]) by omega,
      show (a + 4 * Nat.ofDigits 4 (d ++ [1])) % 4 = a by omega]
    exact ih _ ht

def row (x y : Tree) : ℕ := Nat.ofDigits 2 (code y ++ code x ++ [1, 1])

lemma row_div (x y : Tree) (hx : x ≠ tip) :
    row x y / 2 = Nat.ofDigits 2 (expand (tp y ++ hp x ++ [3]) ++ [1]) := by
  have hc : code x = headCode x ++ [1] := by cases x <;> simp_all [code, headCode]
  simp only [row, code_tail y, List.cons_append, Nat.ofDigits_cons]
  have ee : tailCode y ++ code x ++ [1, 1] = expand (tp y ++ hp x ++ [3]) ++ [1] := by
    rw [expand_append, expand_append, (expand_pairs y).2, (expand_pairs x).1, expand_three, hc]
    simp [List.append_assoc]
  rw [ee]
  omega

/-- One numeral step exchanges the subtrees while applying the two scans. -/
lemma step_row (x y : Tree) (hx : x ≠ tip) :
    rowStep (row x y) = row (V y) (U x) := by
  classical
  have hlt : ∀ a ∈ tp y ++ hp x ++ [3], a < 4 := by
    have a := (pair_lt y).2
    have b := (pair_lt x).1
    simp only [List.mem_append, List.mem_singleton]
    grind
  have hfold := (pair_fold x).1 [mw (V y)] hx
  have hscan : baseFourScan (row x y / 2) [fork leaf leaf] =
      [mw (node (V y) (U x))] := by
    rw [row_div x y hx, of_expand _ hlt, scan_digits _ _ hlt]
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [← mw_bud, (pair_fold y).2 bud [], ← show V y = J y bud from rfl, hfold]
    simp [baseFourStep]
  have href := reflect_fold (mirror (node (V y) (U x))) []
  rw [mirror_mirror] at href
  rw [code_tail, List.foldl_cons] at href
  simp only [reflectionStep] at href
  rw [rowStep, hscan]
  simp only [List.headD_cons, mw, digits_tail, href]
  have hr : row (V y) (U x) =
      Nat.ofDigits 2 (code (node (V y) (U x)) ++ [1]) := by
    simp [row, code, List.append_assoc]
  rw [hr, binary_div, code_tail (node (V y) (U x)), List.cons_append]
  simp only [Nat.ofDigits_cons, Nat.ofDigits_append, Nat.ofDigits_nil, zero_add, mul_zero, add_zero, mul_one]
  ring

end A179831

namespace A179831
open OMA.S_oeis_a179831 A179831.Tree

def advance (t : Tree) : Tree := H (H t)

lemma step_twice (t : Tree) :
    (rowStep^[2]) (row (V t) t) = row (V (H t)) (H t) := by
  change rowStep (rowStep (row (V t) t)) = _
  rw [step_row _ _ (V_ne_tip t), step_row _ _ (V_ne_tip t)]
  rfl

lemma step_four (t : Tree) :
    (rowStep^[4]) (row (V t) t) = row (V (advance t)) (advance t) := by
  rw [show 4 = 2 + 2 by decide, Function.iterate_add_apply, step_twice, step_twice]
  rfl

def orbit (n : ℕ) : Tree := (advance^[n]) tip

lemma orbit_succ (n : ℕ) : orbit (n + 1) = advance (orbit n) :=
  Function.iterate_succ_apply' advance n tip

lemma orbit_row (n : ℕ) :
    (rowStep^[4 * n]) 56 = row (V (orbit n)) (orbit n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 4 * (n + 1) = 4 + 4 * n by omega, Function.iterate_add_apply, ih,
      step_four, orbit_succ]

lemma orbit_size (n : ℕ) : size (orbit n) = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [orbit_succ, advance, H, (size_rearrange _).1, size_V, ih]; omega

lemma digits_bit (xs : List ℕ) (k : ℕ) (h : ∀ x ∈ xs, x < 2) :
    (Nat.ofDigits 2 xs).testBit k = decide (xs.getD k 0 = 1) := by
  induction xs generalizing k with
  | nil => simp
  | cons a xs ih =>
    have ha := h a List.mem_cons_self
    have ht : ∀ x ∈ xs, x < 2 := fun x h' => h x (List.mem_cons_of_mem _ h')
    cases k with
    | zero =>
      simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one,
        Nat.ofDigits_cons, List.getD_cons_zero]
      rw [show (a + 2 * Nat.ofDigits 2 xs) % 2 = a by omega]
    | succ k =>
      rw [Nat.testBit_succ, Nat.ofDigits_cons,
        show (a + 2 * Nat.ofDigits 2 xs) / 2 = Nat.ofDigits 2 xs by omega,
        ih _ ht]
      rfl

def flag (t : Tree) : Bool := decide ((code (V t)).getD 4 0 = 1)

lemma entry_flag (n : ℕ) (hn : 0 < n) : entry n = flag (orbit n) := by
  rw [entry, orbit_row]
  unfold row flag
  rw [digits_bit]
  · rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right]
    · rw [length_code, orbit_size, show 4 * n + 5 - (2 * (2 * n) + 1) = 4 by omega,
        ← List.getD_eq_getElem?_getD, List.getD_append]
      rw [length_code, size_V, orbit_size]
      omega
    · rw [length_code, orbit_size]; omega
  · simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false]
    intro x
    rintro ((hx | hx) | rfl | rfl)
    · exact code_lt _ hx
    · exact code_lt _ hx
    · decide
    · decide

def C : Tree := node bud tip

/-- The two alternating shapes of the right tree, with one arbitrary subtree. -/
def P (z : Tree) : Tree := node (node tip (node (node (node tip C) z) tip)) tip
def Q (z : Tree) : Tree := node tip (node (node (node bud C) z) tip)

lemma shape_P (z : Tree) : ∃ w, H (P z) = Q w := by
  simp only [H, P, Q, V, C, bud, J_node_node, J_node_tip, J_tip, U_node_tip, U_node_node]
  generalize hz : J z (node tip tip) = u
  cases u with
  | tip => exact False.elim (V_ne_tip z hz)
  | node a b =>
    simp only [J_node_node, J_tip, U_node_tip, U_node_node, V, bud]
    exact ⟨_, rfl⟩

lemma shape_Q (z : Tree) : ∃ w, H (Q z) = P w := by
  cases z <;> simp only [H, P, Q, V, C, bud, J_node_node, J_node_tip, J_tip, U_node_tip, U_node_node] <;>
    exact ⟨_, rfl⟩

lemma flag_P (z : Tree) : flag (P z) = true := by
  simp only [flag, P, V, C, bud, J_node_node, J_node_tip, J_tip, U_node_tip, U_node_node,
     code, List.append_assoc]
  rfl

lemma orbit_shape_step {t : Tree} (ht : ∃ z, t = P z) : ∃ z, advance t = P z := by
  rcases ht with ⟨z, rfl⟩
  rcases shape_P z with ⟨w, hw⟩
  unfold advance
  rw [hw]
  exact shape_Q w

def next (p : Tree × ℕ) : Tree × ℕ :=
  let u := advance p.1
  (u, p.2 + if flag u then 0 else 1)

def track (m : ℕ) (p : Tree × ℕ) : Tree × ℕ := (next^[m]) p

lemma track_add (m n : ℕ) (p : Tree × ℕ) : track (m+n) p = track n (track m p) := by
  rw [Nat.add_comm, track, Function.iterate_add_apply]
  rfl

lemma track_intro (n : ℕ) :
    track n (tip, 0) =
      (orbit n, ((Finset.range n).filter fun i => entry (i + 1) = false).card) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [track_add, ih]
    simp only [track, Function.iterate_one, next, orbit_succ, Finset.card_filter,
      Finset.sum_range_succ]
    rw [entry_flag (n + 1) (by omega), orbit_succ]
    cases h : flag (advance (orbit n)) <;> simp

lemma track_result {n : ℕ} {t : Tree} {c : ℕ} (h : track n (tip, 0) = (t, c)) :
    orbit n = t ∧ ((Finset.range n).filter fun i => entry (i + 1) = false).card = c := by
  rw [track_intro] at h
  exact Prod.mk.inj h

end A179831

namespace A179831
open A179831.Tree

-- Checkpoints for the finite orbit. Each equality reduces at most four advances.

def seed004 : Tree := (node (node tip (node (node (node (node tip (node tip bud)) tip) tip) tip)) tip)

lemma segment004 : track 4 (tip, 0) = (seed004, 4) := by
  rfl

lemma through004 : track 4 (tip, 0) = (seed004, 4) := segment004

def seed008 : Tree := (node (node tip (node (node tip (node (node tip bud) (node (node (node tip (node
  (node tip (node tip bud)) (node tip bud))) tip) tip))) tip)) tip)

lemma segment008 : track 4 (seed004, 4) = (seed008, 6) := by
  rfl

lemma through008 : track 8 (tip, 0) = (seed008, 6) := by
  calc track 8 (tip, 0) = track 4 (track 4 (tip, 0)) := track_add 4 4 _
       _ = _ := by rw [through004, segment008]

def seed012 : Tree := (node (node tip (node (node bud (node tip (node tip (node bud (node (node (node tip
  (node (node bud C) tip)) (node (node tip C) bud)) (node tip bud)))))) tip)) tip)

lemma segment012 : track 4 (seed008, 6) = (seed012, 9) := by
  rfl

lemma through012 : track 12 (tip, 0) = (seed012, 9) := by
  calc track 12 (tip, 0) = track 4 (track 8 (tip, 0)) := track_add 8 4 _
       _ = _ := by rw [through008, segment012]

def seed016 : Tree := (node (node tip (node (node (node tip bud) (node (node (node C tip) bud) (node
  (node (node (node bud (node (node bud bud) (node bud (node tip (node (node tip bud) tip))))) tip) (node
  bud (node C tip))) tip))) tip)) tip)

lemma segment016 : track 4 (seed012, 9) = (seed016, 10) := by
  rfl

lemma through016 : track 16 (tip, 0) = (seed016, 10) := by
  calc track 16 (tip, 0) = track 4 (track 12 (tip, 0)) := track_add 12 4 _
       _ = _ := by rw [through012, segment016]

def seed020 : Tree := (node (node tip (node (node (node (node (node bud (node (node tip (node C tip))
  (node tip (node tip (node (node (node C (node (node tip (node (node tip bud) (node tip (node tip (node
  tip (node (node (node (node (node tip (node tip bud)) tip) C) tip) tip)))))) bud)) tip) bud))))) bud)
  tip) tip) tip)) tip)

lemma segment020 : track 4 (seed016, 10) = (seed020, 13) := by
  rfl

lemma through020 : track 20 (tip, 0) = (seed020, 13) := by
  calc track 20 (tip, 0) = track 4 (track 16 (tip, 0)) := track_add 16 4 _
       _ = _ := by rw [through016, segment020]

def seed024 : Tree := (node (node tip (node (node (node tip (node (node (node tip (node (node tip (node
  tip (node (node (node (node bud bud) (node bud bud)) tip) tip))) (node (node (node tip bud) bud) (node
  tip bud)))) (node tip (node (node (node (node tip (node (node C tip) tip)) tip) C) C))) (node tip (node
  tip (node C bud))))) (node tip bud)) tip)) tip)

lemma segment024 : track 4 (seed020, 13) = (seed024, 16) := by
  rfl

lemma through024 : track 24 (tip, 0) = (seed024, 16) := by
  calc track 24 (tip, 0) = track 4 (track 20 (tip, 0)) := track_add 20 4 _
       _ = _ := by rw [through020, segment024]

def seed028 : Tree := (node (node tip (node (node (node (node tip (node (node tip (node tip (node bud
  (node (node (node bud (node (node tip (node (node C tip) tip)) tip)) tip) tip)))) (node tip (node tip
  (node tip (node (node (node (node (node (node tip bud) (node (node (node (node tip C) tip) tip) bud))
  (node tip (node tip bud))) (node tip bud)) (node tip bud)) (node (node C (node tip (node tip bud)))
  (node (node tip (node tip bud)) tip)))))))) tip) tip) tip)) tip)

lemma segment028 : track 4 (seed024, 16) = (seed028, 19) := by
  rfl

lemma through028 : track 28 (tip, 0) = (seed028, 19) := by
  calc track 28 (tip, 0) = track 4 (track 24 (tip, 0)) := track_add 24 4 _
       _ = _ := by rw [through024, segment028]

def seed032 : Tree := (node (node tip (node (node (node tip (node tip (node (node (node tip (node (node
  (node bud bud) tip) (node tip C))) (node bud (node C tip))) (node (node (node (node tip (node (node
  (node (node tip C) (node (node (node tip (node (node (node (node (node C tip) bud) (node bud (node C
  tip))) tip) tip)) (node tip bud)) tip)) tip) tip)) (node (node (node (node tip C) tip) tip) bud)) (node
  bud (node tip (node (node C tip) tip)))) tip)))) tip) tip)) tip)

lemma segment032 : track 4 (seed028, 19) = (seed032, 22) := by
  rfl

lemma through032 : track 32 (tip, 0) = (seed032, 22) := by
  calc track 32 (tip, 0) = track 4 (track 28 (tip, 0)) := track_add 28 4 _
       _ = _ := by rw [through028, segment032]

def seed036 : Tree := (node (node tip (node (node bud (node tip (node tip (node tip (node bud (node bud
  (node (node (node tip (node (node (node tip (node (node (node (node bud (node (node (node bud (node
  (node tip bud) tip)) tip) (node C tip))) tip) (node (node (node (node tip (node (node (node tip bud)
  (node tip bud)) tip)) (node tip (node (node tip (node tip (node bud C))) (node tip C)))) tip) (node
  (node (node (node tip (node bud bud)) bud) (node tip C)) bud))) tip)) tip) bud)) (node C C)) tip)))))))
  tip)) tip)

lemma segment036 : track 4 (seed032, 22) = (seed036, 25) := by
  rfl

lemma through036 : track 36 (tip, 0) = (seed036, 25) := by
  calc track 36 (tip, 0) = track 4 (track 32 (tip, 0)) := track_add 32 4 _
       _ = _ := by rw [through032, segment036]

def seed040 : Tree := (node (node tip (node (node (node bud bud) (node (node (node (node (node tip (node
  (node tip (node (node (node tip bud) tip) (node (node tip C) (node (node (node (node tip (node (node
  (node (node C tip) tip) bud) bud)) C) tip) (node (node (node (node (node bud (node (node (node bud
  (node (node tip (node tip (node tip (node (node C tip) C)))) bud)) C) tip)) tip) tip) (node (node (node
  (node tip (node tip (node bud (node tip bud)))) tip) (node tip (node tip (node (node tip bud) tip))))
  tip)) tip))))) tip)) bud) (node bud (node tip (node tip (node tip bud))))) tip) tip)) tip)) tip)

lemma segment040 : track 4 (seed036, 25) = (seed040, 28) := by
  rfl

lemma through040 : track 40 (tip, 0) = (seed040, 28) := by
  calc track 40 (tip, 0) = track 4 (track 36 (tip, 0)) := track_add 36 4 _
       _ = _ := by rw [through036, segment040]

def seed044 : Tree := (node (node tip (node (node bud (node tip (node tip (node tip (node bud (node bud
  (node (node tip (node (node (node (node (node tip (node (node tip (node (node tip (node bud (node (node
  tip (node (node (node bud (node (node (node tip (node tip bud)) tip) tip)) bud) bud)) (node tip (node
  (node tip (node (node tip (node (node (node (node (node tip (node (node (node (node tip (node bud (node
  (node tip (node (node bud (node tip (node (node (node tip bud) tip) tip))) (node tip (node tip bud))))
  (node tip (node (node (node (node tip bud) tip) bud) tip))))) tip) tip) tip)) bud) bud) (node (node bud
  C) bud)) tip)) tip)) bud))))) tip)) tip)) tip) bud) bud) (node C tip))) tip))))))) tip)) tip)

lemma segment044 : track 4 (seed040, 28) = (seed044, 31) := by
  rfl

lemma through044 : track 44 (tip, 0) = (seed044, 31) := by
  calc track 44 (tip, 0) = track 4 (track 40 (tip, 0)) := track_add 40 4 _
       _ = _ := by rw [through040, segment044]

def seed048 : Tree := (node (node tip (node (node (node bud bud) (node (node (node tip (node tip (node
  tip (node tip (node tip (node tip (node (node (node (node bud C) (node tip (node (node tip bud) (node
  (node bud (node (node (node (node bud (node tip bud)) bud) C) (node bud (node tip (node (node tip (node
  (node (node C (node tip (node (node (node tip bud) tip) tip))) (node tip (node (node tip (node (node
  (node bud (node (node (node tip (node C (node (node (node tip (node (node tip bud) tip)) tip) tip)))
  bud) tip)) bud) bud)) bud))) (node bud (node tip (node tip (node tip C)))))) C))))) tip)))) tip)
  tip))))))) bud) (node tip (node C (node bud (node C tip)))))) tip)) tip)

lemma segment048 : track 4 (seed044, 31) = (seed048, 34) := by
  rfl

lemma through048 : track 48 (tip, 0) = (seed048, 34) := by
  calc track 48 (tip, 0) = track 4 (track 44 (tip, 0)) := track_add 44 4 _
       _ = _ := by rw [through044, segment048]

def seed052 : Tree := (node (node tip (node (node bud (node tip (node tip (node tip (node bud (node bud
  (node (node tip (node (node (node tip C) (node tip (node (node (node (node tip (node tip (node (node
  tip (node C tip)) tip))) (node (node tip (node (node tip (node (node (node (node (node (node tip (node
  (node tip (node (node tip bud) (node tip (node tip C)))) tip)) C) (node (node tip (node tip (node tip
  (node tip (node tip (node bud (node (node (node (node bud (node (node C tip) (node C tip))) (node (node
  (node (node tip bud) tip) tip) (node tip (node bud (node (node (node tip bud) tip) tip))))) tip)
  tip))))))) (node (node (node tip (node tip (node bud bud))) bud) (node tip bud)))) C) (node tip (node
  tip bud))) tip)) tip)) bud)) tip) tip))) (node (node tip bud) bud))) bud))))))) tip)) tip)

lemma segment052 : track 4 (seed048, 34) = (seed052, 37) := by
  rfl

lemma through052 : track 52 (tip, 0) = (seed052, 37) := by
  calc track 52 (tip, 0) = track 4 (track 48 (tip, 0)) := track_add 48 4 _
       _ = _ := by rw [through048, segment052]

def seed056 : Tree := (node (node tip (node (node (node tip bud) (node (node (node (node tip (node tip
  (node (node tip C) tip))) (node (node (node (node (node tip (node C tip)) tip) tip) tip) (node (node
  (node (node (node bud (node tip (node bud (node C tip)))) tip) (node (node tip bud) (node tip (node
  (node (node (node tip (node (node tip bud) bud)) tip) (node tip (node (node (node (node tip bud) (node
  bud (node (node (node tip (node (node tip (node C tip)) tip)) bud) (node (node tip (node (node (node
  tip bud) (node bud bud)) bud)) tip)))) tip) (node (node (node (node tip (node tip bud)) (node (node tip
  (node tip (node C tip))) tip)) (node (node tip (node (node bud bud) tip)) tip)) tip)))) (node tip
  bud))))) tip) (node tip bud)))) (node (node (node (node (node C (node tip bud)) tip) C) tip) (node bud
  (node C tip)))) tip)) tip)) tip)

lemma segment056 : track 4 (seed052, 37) = (seed056, 39) := by
  rfl

lemma through056 : track 56 (tip, 0) = (seed056, 39) := by
  calc track 56 (tip, 0) = track 4 (track 52 (tip, 0)) := track_add 52 4 _
       _ = _ := by rw [through052, segment056]

def seed060 : Tree := (node (node tip (node (node (node (node (node tip (node (node tip bud) (node bud
  (node (node tip (node (node tip (node (node (node (node (node tip (node (node tip (node tip (node (node
  (node bud (node bud (node (node tip (node tip bud)) tip))) tip) (node (node (node tip bud) tip) (node
  tip (node bud (node tip (node tip (node (node tip (node tip C)) tip))))))))) tip)) tip) (node tip (node
  tip (node (node (node tip (node tip (node (node tip (node (node (node (node bud (node tip (node (node
  tip bud) tip))) tip) (node (node (node tip (node (node tip C) C)) (node (node tip (node tip (node (node
  (node (node tip bud) (node (node tip (node tip bud)) tip)) tip) (node (node tip (node C (node (node tip
  bud) tip))) (node (node (node (node C tip) (node tip (node C tip))) (node tip (node (node tip (node tip
  bud)) tip))) tip))))) tip)) tip)) tip)) tip))) bud) (node tip (node (node (node tip C) tip) tip))))))
  tip) tip)) tip)) (node (node tip bud) tip))))) bud) tip) tip) tip)) tip)

lemma segment060 : track 4 (seed056, 39) = (seed060, 43) := by
  rfl

lemma through060 : track 60 (tip, 0) = (seed060, 43) := by
  calc track 60 (tip, 0) = track 4 (track 56 (tip, 0)) := track_add 56 4 _
       _ = _ := by rw [through056, segment060]

def seed064 : Tree := (node (node tip (node (node (node tip (node tip (node C (node (node (node (node
  (node tip (node tip (node (node (node bud (node tip (node tip (node (node bud (node tip (node (node
  (node tip bud) tip) (node (node (node (node tip bud) (node (node C (node tip bud)) (node tip (node tip
  (node bud (node tip (node (node tip (node tip (node tip (node tip C)))) tip))))))) tip) tip)))) tip))))
  tip) (node (node (node (node (node (node (node (node tip bud) tip) (node tip (node bud bud))) bud) tip)
  tip) (node tip (node tip (node (node tip (node (node (node bud (node bud (node bud (node tip (node tip
  (node (node tip (node tip C)) bud)))))) tip) bud)) (node (node (node (node (node bud (node (node tip
  bud) (node tip bud))) bud) tip) tip) C))))) bud)))) (node (node (node C tip) tip) tip)) tip) (node
  (node (node tip (node (node tip C) (node tip bud))) tip) (node (node tip (node tip bud)) (node tip
  (node (node (node (node tip bud) tip) tip) tip))))) (node tip bud))))) tip) tip)) tip)

lemma segment064 : track 4 (seed060, 43) = (seed064, 46) := by
  rfl

lemma through064 : track 64 (tip, 0) = (seed064, 46) := by
  calc track 64 (tip, 0) = track 4 (track 60 (tip, 0)) := track_add 60 4 _
       _ = _ := by rw [through060, segment064]

def seed068 : Tree := (node (node tip (node (node (node (node bud (node (node tip (node (node (node C
  (node bud (node (node tip (node (node tip (node (node (node (node (node (node (node (node tip bud) tip)
  (node bud (node bud bud))) tip) (node (node tip C) tip)) (node (node (node tip bud) (node tip bud))
  (node (node tip (node tip (node bud (node (node tip (node tip (node bud (node tip (node tip bud)))))
  tip)))) tip))) (node (node tip (node tip (node (node bud bud) tip))) tip)) (node tip (node (node C tip)
  (node (node tip (node (node tip (node tip (node tip (node (node tip bud) tip)))) tip)) (node (node bud
  (node (node (node tip bud) (node tip (node (node (node (node tip bud) (node bud bud)) tip) tip))) tip))
  (node (node tip (node (node C (node C C)) bud)) tip))))))) (node (node (node tip (node (node tip (node
  (node (node tip (node (node (node (node bud bud) tip) tip) (node tip C))) bud) C)) tip)) bud) (node tip
  (node tip (node (node tip C) tip)))))) (node tip (node tip bud))))) tip) tip)) tip)) tip) tip) tip))
  tip)

lemma segment068 : track 4 (seed064, 46) = (seed068, 50) := by
  rfl

lemma through068 : track 68 (tip, 0) = (seed068, 50) := by
  calc track 68 (tip, 0) = track 4 (track 64 (tip, 0)) := track_add 64 4 _
       _ = _ := by rw [through064, segment068]

def seed072 : Tree := (node (node tip (node (node (node (node (node bud bud) tip) (node (node bud (node
  (node bud (node tip (node (node (node tip (node tip (node tip (node tip (node (node tip (node (node
  (node tip (node (node (node (node (node (node C tip) (node (node (node tip (node (node bud bud) bud))
  (node tip (node (node (node tip (node (node C (node tip bud)) tip)) (node tip (node (node (node tip
  bud) (node tip (node (node (node tip C) tip) tip))) (node tip (node bud (node (node (node tip (node
  (node (node tip (node bud (node (node tip (node (node tip (node tip bud)) tip)) tip))) (node (node
  (node tip (node tip (node tip bud))) (node bud (node (node C tip) (node tip (node tip (node tip (node
  (node tip (node tip (node (node bud (node (node tip (node (node (node (node bud C) (node (node (node
  tip bud) (node tip bud)) bud)) tip) tip)) tip)) C))) tip))))))) tip)) tip)) tip) bud)))))) tip))) tip))
  tip) bud) tip) tip)) tip) C)) tip))))) (node tip (node (node (node tip (node (node (node tip (node tip
  bud)) tip) tip)) (node tip bud)) tip))) tip))) (node tip (node (node tip (node (node tip bud) bud))
  tip)))) tip)) (node tip bud)) tip)) tip)

lemma segment072 : track 4 (seed068, 50) = (seed072, 53) := by
  rfl

lemma through072 : track 72 (tip, 0) = (seed072, 53) := by
  calc track 72 (tip, 0) = track 4 (track 68 (tip, 0)) := track_add 68 4 _
       _ = _ := by rw [through068, segment072]

def seed076 : Tree := (node (node tip (node (node (node (node (node (node bud (node (node tip (node tip
  C)) tip)) (node tip (node (node (node tip (node tip bud)) (node tip (node (node tip (node tip (node
  (node tip (node tip (node tip (node tip (node (node C bud) (node (node tip (node (node tip (node bud
  (node (node (node (node (node (node (node (node (node (node (node tip (node bud C)) tip) tip) tip) tip)
  tip) tip) (node tip (node (node (node (node tip (node (node (node (node tip C) (node bud (node tip
  (node tip (node (node tip (node tip (node (node tip C) tip))) tip))))) (node (node tip (node bud bud))
  tip)) tip)) (node (node (node tip (node (node (node tip (node tip (node (node bud (node (node (node
  (node tip C) (node (node bud (node (node tip (node tip bud)) bud)) (node bud bud))) tip) (node (node
  tip bud) (node (node (node (node tip (node tip bud)) tip) tip) (node (node (node (node (node tip (node
  tip (node bud C))) (node bud bud)) tip) (node tip bud)) tip))))) tip))) tip) C)) bud) tip)) tip) tip)))
  bud) bud) tip))) tip)) (node C (node tip bud)))))))) bud))) C))) bud))) (node tip (node (node tip C)
  tip))) tip) tip) tip)) tip)

lemma segment076 : track 4 (seed072, 53) = (seed076, 57) := by
  rfl

lemma through076 : track 76 (tip, 0) = (seed076, 57) := by
  calc track 76 (tip, 0) = track 4 (track 72 (tip, 0)) := track_add 72 4 _
       _ = _ := by rw [through072, segment076]

def seed080 : Tree := (node (node tip (node (node (node (node (node C (node tip C)) (node tip (node (node
  (node bud (node tip (node tip (node tip (node (node (node (node tip (node bud (node (node (node (node
  (node bud (node (node (node tip (node (node tip bud) tip)) (node tip (node tip (node (node (node tip
  bud) bud) (node (node (node (node C tip) tip) tip) (node (node tip (node (node (node (node bud bud)
  (node (node (node (node C (node C tip)) (node (node bud C) tip)) tip) (node (node tip (node tip (node
  (node tip bud) (node (node (node C (node tip (node (node (node (node tip bud) (node tip bud)) (node tip
  (node (node (node tip (node (node (node tip (node tip (node tip (node (node tip (node bud bud)) (node
  (node tip C) tip))))) tip) (node tip bud))) tip) (node bud (node tip (node (node (node (node tip bud)
  tip) (node (node (node tip (node (node C tip) tip)) tip) tip)) tip)))))) tip))) C) tip)))) (node tip
  (node (node bud (node tip bud)) (node tip C)))))) bud) bud)) tip)))))) tip)) tip) C) tip) (node tip
  bud)))) tip) (node tip (node tip C))) tip))))) bud) tip))) bud) (node bud (node tip (node (node (node
  bud (node tip C)) tip) tip)))) tip)) tip)

lemma segment080 : track 4 (seed076, 57) = (seed080, 60) := by
  rfl

lemma through080 : track 80 (tip, 0) = (seed080, 60) := by
  calc track 80 (tip, 0) = track 4 (track 76 (tip, 0)) := track_add 76 4 _
       _ = _ := by rw [through076, segment080]

def seed084 : Tree := (node (node tip (node (node (node (node (node tip (node (node tip (node C (node tip
  (node (node bud C) (node tip bud))))) tip)) (node (node (node (node (node tip (node (node (node (node
  bud (node tip (node tip bud))) tip) (node tip (node C tip))) (node (node (node bud C) tip) (node (node
  C tip) (node bud (node tip (node tip (node tip (node tip (node tip (node (node bud (node (node (node C
  (node (node (node (node (node (node (node tip bud) tip) (node (node tip C) bud)) (node tip (node (node
  bud C) (node (node (node tip (node (node tip (node (node tip (node bud (node (node (node (node tip
  (node (node tip (node (node (node (node (node tip bud) C) tip) (node tip bud)) tip)) tip)) tip) (node
  tip (node (node (node tip (node tip (node tip bud))) (node (node tip C) tip)) (node tip (node C
  tip))))) tip))) tip)) tip)) tip) tip)))) bud) bud) tip)) (node tip (node (node tip (node bud C)) (node
  tip (node tip (node tip bud)))))) tip)) tip))))))))))) (node tip (node C tip))) tip) bud) (node (node
  tip (node bud (node (node tip (node tip (node tip (node (node (node C tip) bud) (node (node (node tip
  bud) tip) (node (node tip (node (node (node tip C) tip) tip)) (node tip bud))))))) tip))) tip))) (node
  tip bud)) tip) tip)) tip)

lemma segment084 : track 4 (seed080, 60) = (seed084, 61) := by
  rfl

lemma through084 : track 84 (tip, 0) = (seed084, 61) := by
  calc track 84 (tip, 0) = track 4 (track 80 (tip, 0)) := track_add 80 4 _
       _ = _ := by rw [through080, segment084]

def seed088 : Tree := (node (node tip (node (node (node (node (node (node (node bud (node (node (node tip
  (node (node (node tip (node tip (node tip (node tip (node tip bud))))) (node tip (node tip (node tip
  C)))) (node (node (node tip (node tip (node (node tip (node (node tip (node bud (node (node tip bud)
  tip))) (node tip bud))) (node (node (node (node (node tip (node tip (node bud (node tip (node (node tip
  (node (node (node tip bud) (node (node C (node tip (node tip (node tip (node (node tip (node tip C))
  tip))))) (node (node (node tip (node (node (node (node (node (node (node tip bud) tip) (node bud C))
  (node (node (node (node tip (node tip (node tip bud))) (node (node (node (node (node (node tip (node
  (node tip (node tip bud)) (node bud (node tip bud)))) tip) tip) tip) bud) (node (node C tip) tip)))
  tip) bud)) (node tip (node bud (node tip bud)))) (node (node bud bud) tip)) tip)) tip) (node (node
  (node (node (node C (node (node bud bud) tip)) tip) tip) (node bud bud)) tip)))) tip)) tip))))) tip)
  bud) bud) (node tip (node (node tip (node tip (node bud bud))) bud)))))) tip) tip))) tip) tip)) tip)
  (node C (node tip (node (node C tip) (node (node (node tip (node (node C tip) (node (node tip bud)
  tip))) tip) tip))))) (node (node tip (node (node (node tip bud) tip) tip)) (node (node (node tip (node
  (node (node tip (node tip bud)) tip) bud)) tip) tip))) tip) tip) tip)) tip)

lemma segment088 : track 4 (seed084, 61) = (seed088, 65) := by
  rfl

lemma through088 : track 88 (tip, 0) = (seed088, 65) := by
  calc track 88 (tip, 0) = track 4 (track 84 (tip, 0)) := track_add 84 4 _
       _ = _ := by rw [through084, segment088]

def seed092 : Tree := (node (node tip (node (node tip (node (node tip (node (node tip (node C bud)) (node
  (node tip (node (node (node (node (node (node (node (node (node tip (node C (node bud (node (node bud
  (node tip (node (node tip (node tip bud)) (node (node (node (node (node (node tip bud) tip) (node C
  tip)) (node tip (node (node tip (node (node bud (node (node C (node (node tip (node (node (node tip
  (node (node tip (node tip (node tip (node tip (node (node C tip) tip))))) (node (node (node tip (node
  (node tip (node tip (node tip (node (node tip (node tip bud)) bud)))) tip)) (node (node (node (node tip
  (node tip (node tip (node tip (node (node tip (node (node tip bud) (node tip (node (node (node tip
  (node tip bud)) tip) bud)))) tip))))) tip) (node C (node tip C))) tip)) (node C (node tip bud))))) tip)
  (node (node tip (node tip bud)) bud))) (node tip (node (node (node tip (node tip (node tip (node tip
  bud)))) tip) tip)))) (node (node tip bud) (node (node bud (node tip (node tip (node tip bud)))) tip))))
  tip)) tip))) (node (node tip C) bud)) bud)))) tip)))) tip) tip) tip) tip) bud) (node tip (node tip
  (node (node (node bud (node (node tip bud) (node tip (node tip (node (node tip C) tip))))) (node (node
  (node C tip) tip) bud)) (node tip (node (node bud bud) tip)))))) bud) tip)) tip))) (node (node tip
  (node (node (node (node (node tip C) tip) tip) (node tip (node bud bud))) tip)) (node tip bud)))) tip))
  tip)

lemma segment092 : track 4 (seed088, 65) = (seed092, 67) := by
  rfl

lemma through092 : track 92 (tip, 0) = (seed092, 67) := by
  calc track 92 (tip, 0) = track 4 (track 88 (tip, 0)) := track_add 88 4 _
       _ = _ := by rw [through088, segment092]

def seed096 : Tree := (node (node tip (node (node bud (node tip (node tip (node bud (node (node (node
  (node (node tip (node (node (node tip bud) (node bud (node (node tip (node (node (node tip (node (node
  tip (node (node (node (node tip (node tip bud)) (node tip bud)) tip) tip)) (node (node tip (node C
  tip)) bud))) (node (node (node tip (node (node (node (node (node tip C) bud) tip) tip) bud)) tip) tip))
  (node tip (node (node (node (node (node (node (node tip (node (node (node tip (node bud (node C (node
  (node tip bud) tip)))) tip) tip)) tip) (node (node (node (node (node bud C) tip) tip) tip) (node (node
  (node bud C) C) (node (node (node (node (node tip bud) (node (node tip (node bud C)) (node (node tip C)
  tip))) bud) tip) tip)))) tip) bud) (node tip (node (node (node C tip) tip) (node (node tip (node tip
  (node bud (node bud (node C (node tip C)))))) tip)))) (node (node (node tip (node (node tip (node tip
  (node tip C))) tip)) tip) (node (node tip (node tip (node (node (node tip (node tip bud)) tip) (node C
  (node C tip))))) tip)))))) (node (node (node (node (node bud (node (node tip (node tip bud)) bud))
  (node (node (node (node (node tip (node tip (node tip (node tip (node (node bud (node tip bud))
  tip))))) bud) tip) (node tip (node tip (node (node tip C) tip)))) tip)) tip) tip) tip)))) tip)) tip)
  bud) (node (node (node bud bud) tip) bud)) (node tip (node C C))))))) tip)) tip)

lemma segment096 : track 4 (seed092, 67) = (seed096, 70) := by
  rfl

lemma through096 : track 96 (tip, 0) = (seed096, 70) := by
  calc track 96 (tip, 0) = track 4 (track 92 (tip, 0)) := track_add 92 4 _
       _ = _ := by rw [through092, segment096]

def seed100 : Tree := (node (node tip (node (node (node tip (node tip (node bud (node (node tip (node tip
  (node bud (node tip (node (node tip (node bud (node (node tip (node (node (node (node (node (node bud
  (node (node bud bud) (node (node tip bud) (node bud (node tip (node tip bud)))))) tip) tip) tip) (node
  tip (node bud bud))) tip)) tip))) tip))))) (node (node (node (node (node C (node tip (node tip (node
  (node C (node (node (node C (node tip (node tip bud))) bud) (node tip (node tip C)))) bud)))) tip)
  (node tip (node (node (node C bud) (node (node bud (node (node (node tip (node (node tip C) bud)) tip)
  tip)) bud)) (node (node tip (node tip (node (node (node tip bud) tip) bud))) tip)))) (node (node (node
  (node tip (node (node (node bud C) (node (node bud bud) tip)) (node bud bud))) tip) (node tip bud))
  (node tip (node tip (node bud (node tip (node bud bud))))))) (node (node (node (node tip (node tip
  (node (node (node tip (node (node bud bud) bud)) (node (node tip bud) tip)) (node (node tip (node tip
  (node bud (node (node tip (node (node (node (node (node tip C) C) tip) tip) tip)) bud)))) (node (node
  tip (node tip bud)) (node (node (node tip (node (node bud bud) tip)) tip) tip)))))) (node (node (node C
  C) tip) tip)) tip) tip)))))) (node (node (node tip (node tip (node (node (node tip bud) tip) (node
  (node tip (node tip (node (node tip bud) tip))) (node tip (node (node (node tip bud) bud) tip))))))
  tip) (node bud (node C tip)))) tip)) tip)

lemma segment100 : track 4 (seed096, 70) = (seed100, 74) := by
  rfl

lemma through100 : track 100 (tip, 0) = (seed100, 74) := by
  calc track 100 (tip, 0) = track 4 (track 96 (tip, 0)) := track_add 96 4 _
       _ = _ := by rw [through096, segment100]

def seed104 : Tree := (node (node tip (node (node tip (node tip (node tip (node bud (node (node bud (node
  (node C bud) tip)) (node (node (node (node tip (node tip (node (node (node (node tip (node tip (node
  (node tip (node tip (node (node (node (node (node (node (node (node (node (node bud bud) (node (node
  tip (node (node (node (node C (node (node bud (node (node (node (node (node tip (node (node (node (node
  tip (node tip (node C tip))) tip) (node tip bud)) (node C tip))) tip) bud) bud) tip)) tip)) bud) tip)
  tip)) tip)) (node (node bud bud) tip)) tip) (node tip (node (node (node tip (node (node (node (node tip
  (node (node C (node tip (node tip (node tip (node (node tip bud) tip))))) (node (node bud (node bud
  (node bud bud))) (node (node (node (node C (node (node (node tip (node tip (node (node (node tip (node
  (node bud C) tip)) bud) tip))) bud) tip)) tip) tip) tip)))) tip) tip) (node (node (node (node bud (node
  (node tip (node (node tip C) tip)) (node tip (node bud bud)))) tip) tip) tip))) tip) tip))) tip) (node
  tip (node tip (node tip (node (node (node tip (node tip bud)) (node tip (node (node (node (node tip
  bud) tip) (node (node (node (node tip (node tip bud)) tip) tip) tip)) tip))) (node (node (node tip
  (node bud bud)) C) tip)))))) tip) (node tip (node (node C tip) (node tip bud)))) (node C tip)))) (node
  tip C)))) (node tip (node tip bud))) (node tip bud)) tip))) (node tip (node (node tip (node bud (node
  tip (node (node bud (node bud bud)) (node (node (node bud bud) tip) tip))))) tip))) tip) (node (node
  tip (node tip (node bud bud))) bud))))))) tip)) tip)

lemma segment104 : track 4 (seed100, 74) = (seed104, 76) := by
  rfl

lemma through104 : track 104 (tip, 0) = (seed104, 76) := by
  calc track 104 (tip, 0) = track 4 (track 100 (tip, 0)) := track_add 100 4 _
       _ = _ := by rw [through100, segment104]

def seed108 : Tree := (node (node tip (node (node (node C (node tip (node (node (node tip (node tip (node
  tip bud))) tip) (node (node bud (node bud (node (node tip (node tip (node tip (node tip (node (node tip
  (node bud (node (node tip (node (node tip (node (node (node (node (node tip bud) tip) (node tip (node C
  (node C (node (node (node tip (node (node bud C) (node (node (node tip (node tip (node tip (node bud
  C)))) C) tip))) bud) tip))))) (node (node (node (node (node (node (node tip (node C tip)) tip) bud)
  tip) tip) tip) bud)) (node (node bud (node bud (node (node (node (node (node (node tip (node tip C))
  tip) C) (node (node (node (node (node (node tip (node tip (node (node tip (node (node (node tip (node
  tip (node (node tip (node tip (node tip bud))) tip))) (node tip (node tip (node tip bud)))) C)) tip)))
  tip) (node C bud)) tip) tip) bud)) C) (node (node (node tip bud) (node (node tip (node (node (node tip
  (node (node tip (node tip bud)) tip)) tip) bud)) (node tip (node tip (node bud (node (node (node tip
  (node tip (node (node (node (node (node (node bud bud) tip) bud) (node (node (node C (node C (node C
  tip))) tip) tip)) C) (node tip C)))) tip) (node bud (node (node (node tip (node (node tip (node tip
  bud)) tip)) (node C tip)) bud)))))))) tip)))) tip))) (node tip (node tip bud)))) tip))) bud))))) bud)))
  (node (node (node bud (node (node (node (node tip (node (node tip bud) tip)) tip) tip) tip)) (node tip
  (node (node (node tip (node (node (node (node C bud) tip) tip) bud)) tip) tip))) tip))))) (node (node
  tip bud) bud)) tip)) tip)

lemma segment108 : track 4 (seed104, 76) = (seed108, 79) := by
  rfl

lemma through108 : track 108 (tip, 0) = (seed108, 79) := by
  calc track 108 (tip, 0) = track 4 (track 104 (tip, 0)) := track_add 104 4 _
       _ = _ := by rw [through104, segment108]

def seed112 : Tree := (node (node tip (node (node bud (node tip (node tip (node tip (node bud (node (node
  (node bud (node (node (node (node (node (node bud bud) C) (node tip (node tip (node tip (node tip
  bud))))) (node (node (node (node (node (node tip (node tip (node tip bud))) tip) tip) bud) (node (node
  tip (node (node tip (node bud bud)) (node (node (node (node tip (node tip (node tip (node (node (node C
  (node (node tip (node (node (node (node (node (node tip bud) tip) (node C tip)) tip) (node C (node
  (node tip bud) tip))) tip)) (node (node (node tip bud) tip) tip))) bud) tip)))) bud) (node C (node
  (node (node (node tip bud) (node tip (node (node bud (node (node (node (node tip (node bud (node (node
  (node (node tip (node tip (node (node bud (node tip (node tip bud))) tip))) tip) tip) (node (node bud
  (node (node bud (node tip (node (node tip (node tip (node (node (node (node C tip) tip) (node (node C
  (node tip (node tip (node tip bud)))) tip)) tip))) tip))) bud)) tip)))) (node C tip)) (node bud bud))
  (node (node tip (node (node (node bud (node (node (node (node (node (node tip bud) (node (node (node
  tip (node bud bud)) tip) tip)) (node (node tip (node tip (node tip (node tip (node (node tip bud)
  C))))) (node (node tip (node tip (node tip C))) C))) tip) (node tip (node (node tip (node (node tip
  (node bud bud)) tip)) (node bud (node tip C))))) tip)) (node (node tip C) tip)) (node (node tip bud)
  bud))) bud))) tip))) tip) tip))) tip))) tip)) bud)) (node (node (node (node (node tip (node (node tip
  (node tip bud)) (node (node tip bud) bud))) bud) tip) tip) tip)) (node (node tip bud) (node tip bud))))
  (node tip bud)) C)))))) tip)) tip)

lemma segment112 : track 4 (seed108, 79) = (seed112, 82) := by
  rfl

lemma through112 : track 112 (tip, 0) = (seed112, 82) := by
  calc track 112 (tip, 0) = track 4 (track 108 (tip, 0)) := track_add 108 4 _
       _ = _ := by rw [through108, segment112]

def seed116 : Tree := (node (node tip (node (node (node (node (node bud bud) tip) (node bud (node (node
  (node bud (node (node (node (node tip (node tip (node (node tip (node (node (node bud (node tip (node
  tip (node bud (node C tip))))) (node (node (node (node tip (node tip (node (node tip bud) tip))) C)
  tip) bud)) tip)) (node (node (node (node (node tip (node (node (node tip (node (node (node (node (node
  tip (node bud bud)) (node tip (node bud (node (node tip (node (node tip (node (node (node (node tip
  bud) tip) tip) tip)) bud)) (node tip bud))))) tip) tip) C)) tip) (node tip (node bud (node tip (node
  (node (node bud (node (node bud (node bud C)) tip)) (node tip (node tip (node (node (node (node (node
  bud (node (node (node (node tip bud) (node (node C (node tip bud)) tip)) (node tip (node (node (node
  tip (node bud bud)) tip) tip))) tip)) tip) (node (node tip bud) tip)) tip) tip)))) (node (node (node
  (node tip bud) bud) (node tip (node tip bud))) bud))))))) (node (node (node tip (node (node (node (node
  tip (node (node (node (node bud (node (node (node tip (node (node tip (node tip (node (node C tip)
  bud))) (node (node C tip) (node tip (node tip (node tip (node tip bud))))))) tip) bud)) tip) C) (node
  tip (node (node tip (node tip bud)) (node (node (node tip (node (node (node (node tip bud) tip) (node
  (node C (node tip (node tip (node bud bud)))) bud)) tip)) tip) tip))))) tip) bud) tip)) C) (node bud
  bud))) bud) (node tip bud)) tip)))) tip) tip) (node (node tip (node (node (node bud bud) (node C tip))
  (node (node C bud) tip))) tip))) (node (node tip (node (node tip (node tip (node (node (node bud bud)
  bud) tip))) bud)) tip)) tip))) (node bud (node tip (node (node C tip) tip)))) tip)) tip)

lemma segment116 : track 4 (seed112, 82) = (seed116, 84) := by
  rfl

lemma through116 : track 116 (tip, 0) = (seed116, 84) := by
  calc track 116 (tip, 0) = track 4 (track 112 (tip, 0)) := track_add 112 4 _
       _ = _ := by rw [through112, segment116]

def seed120 : Tree := (node (node tip (node (node tip (node tip (node tip (node bud (node (node (node
  (node (node (node (node (node tip bud) (node (node (node tip (node tip (node bud (node tip (node (node
  (node (node tip (node (node (node tip (node tip (node (node (node bud (node tip (node tip (node (node
  tip (node tip (node (node (node (node (node tip (node (node (node tip C) tip) (node tip (node (node
  (node tip (node tip bud)) C) bud)))) tip) (node (node tip (node tip (node (node (node tip (node (node
  (node tip (node bud C)) bud) tip)) tip) (node (node bud (node tip (node tip (node (node tip (node (node
  (node (node (node (node (node tip (node (node (node (node bud (node tip bud)) (node tip (node tip (node
  tip (node tip C))))) (node (node (node (node tip (node (node (node bud (node (node (node tip (node
  (node bud bud) bud)) tip) tip)) tip) tip)) tip) tip) bud)) tip)) (node (node (node (node tip (node C
  C)) (node (node tip (node (node (node tip (node tip bud)) tip) (node tip (node (node tip (node (node
  bud bud) (node tip (node (node (node tip C) tip) (node (node (node tip (node bud (node tip bud))) tip)
  (node tip bud)))))) (node tip (node (node tip (node tip (node tip (node tip bud)))) tip)))))) tip))
  (node tip bud)) bud)) tip) tip) (node tip (node (node (node tip (node bud (node tip (node (node tip
  (node (node (node tip (node C (node (node (node (node C bud) tip) tip) bud))) (node (node tip bud) C))
  bud)) tip)))) (node (node (node tip bud) tip) tip)) bud))) tip) tip)) (node tip (node tip bud))))))
  (node (node (node tip (node (node (node tip bud) (node (node tip (node tip bud)) tip)) (node bud (node
  bud C)))) (node tip (node tip bud))) tip))))) (node tip (node C tip)))) bud) tip))) bud)))) (node (node
  tip (node (node tip (node tip C)) tip)) tip)) tip))) tip) tip)) tip) tip) (node tip bud)))))) bud)
  tip)) tip) bud) tip) tip) tip) tip))))) tip)) tip)

lemma segment120 : track 4 (seed116, 84) = (seed120, 86) := by
  rfl

lemma through120 : track 120 (tip, 0) = (seed120, 86) := by
  calc track 120 (tip, 0) = track 4 (track 116 (tip, 0)) := track_add 116 4 _
       _ = _ := by rw [through116, segment120]

def seed124 : Tree := (node (node tip (node (node (node C (node (node (node C tip) C) (node (node (node
  (node (node (node (node tip (node (node (node (node (node bud (node (node (node (node (node tip (node
  (node tip bud) tip)) tip) bud) tip) tip)) tip) (node (node (node bud (node (node (node bud (node (node
  bud (node (node (node tip (node (node tip (node (node tip (node tip (node (node tip C) tip))) tip))
  (node tip bud))) (node tip (node (node tip (node (node tip bud) tip)) tip))) tip)) tip)) (node (node
  (node (node (node (node bud bud) (node tip (node C tip))) tip) (node (node C (node (node (node bud
  (node tip (node tip (node (node bud (node (node tip (node (node (node (node (node tip (node tip (node
  tip bud))) tip) (node tip (node (node (node C tip) (node (node tip (node (node (node tip (node tip
  bud)) C) tip)) tip)) bud))) (node (node (node tip (node (node bud (node (node (node (node tip (node
  (node (node (node C tip) tip) tip) tip)) tip) tip) bud)) tip)) bud) tip)) (node (node tip (node tip
  (node (node tip (node (node (node (node bud (node (node (node (node tip (node (node (node (node tip
  (node (node (node tip (node tip bud)) tip) (node bud bud))) C) tip) (node (node (node bud (node (node
  tip (node (node (node (node (node tip bud) tip) bud) tip) tip)) tip)) tip) tip))) (node tip C)) tip)
  tip)) (node tip bud)) (node tip C)) (node (node tip (node (node (node (node (node tip (node (node tip
  (node (node (node (node tip bud) tip) tip) (node (node bud (node (node tip (node tip bud)) (node (node
  bud (node C (node C tip))) tip))) tip))) tip)) (node tip bud)) tip) tip) tip)) tip))) tip))) tip)))
  tip)) (node (node tip (node bud C)) C))))) tip) tip)) (node (node tip (node (node tip bud) (node C C)))
  tip))) bud) bud)) tip)) tip) (node tip bud))) tip) bud)) bud) bud) tip) tip) C) tip))) (node (node tip
  bud) bud)) tip)) tip)

lemma segment124 : track 4 (seed120, 86) = (seed124, 88) := by
  rfl

lemma through124 : track 124 (tip, 0) = (seed124, 88) := by
  calc track 124 (tip, 0) = track 4 (track 120 (tip, 0)) := track_add 120 4 _
       _ = _ := by rw [through120, segment124]

def seed128 : Tree := (node (node tip (node (node tip (node tip (node tip (node C (node (node tip (node
  bud (node tip (node (node tip (node (node (node tip (node (node C tip) (node (node (node (node tip
  (node (node (node (node (node tip (node (node tip (node (node bud (node tip bud)) tip)) tip)) (node tip
  bud)) (node (node tip bud) tip)) tip) bud)) (node (node tip (node (node (node bud (node (node (node
  (node tip (node (node bud C) (node bud bud))) (node tip (node C tip))) tip) (node bud C))) bud) (node
  bud (node tip (node (node (node bud C) tip) tip))))) tip)) (node bud (node bud bud))) (node (node (node
  (node (node (node (node (node (node (node (node tip bud) tip) (node (node (node (node (node (node (node
  tip (node (node C (node tip (node tip (node tip bud)))) (node tip C))) (node C tip)) tip) tip) tip)
  (node (node (node (node tip (node (node (node C (node tip (node (node bud (node tip bud)) (node tip
  (node (node tip (node (node tip (node (node (node (node tip bud) tip) tip) tip)) tip)) (node tip
  bud)))))) tip) (node tip (node (node (node tip (node (node (node (node (node (node bud bud) tip) tip)
  tip) (node (node (node (node tip (node (node (node bud (node tip bud)) tip) bud)) tip) (node bud (node
  (node tip (node (node C tip) tip)) tip))) tip)) tip)) (node tip bud)) tip)))) tip) C) (node tip (node
  (node (node (node (node (node bud (node tip (node tip bud))) bud) tip) (node tip (node (node tip (node
  (node tip (node (node (node (node tip (node (node C tip) tip)) (node tip (node (node tip C) (node tip
  (node bud bud))))) tip) tip)) tip)) tip))) (node tip C)) tip)))) bud)) tip) (node C (node (node (node
  tip (node (node (node tip (node tip bud)) (node bud C)) tip)) tip) tip))) bud) tip) (node tip (node
  (node (node (node (node tip (node tip bud)) tip) tip) tip) tip))) tip) (node (node tip (node (node
  (node tip (node (node tip (node tip C)) tip)) tip) tip)) tip)) tip)))) tip) tip)) (node tip bud)))))
  bud))))) tip)) tip)

lemma segment128 : track 4 (seed124, 88) = (seed128, 91) := by
  rfl

lemma through128 : track 128 (tip, 0) = (seed128, 91) := by
  calc track 128 (tip, 0) = track 4 (track 124 (tip, 0)) := track_add 124 4 _
       _ = _ := by rw [through124, segment128]

def seed132 : Tree := (node (node tip (node (node tip (node (node C (node (node tip (node (node tip (node
  (node (node C tip) tip) (node tip (node tip (node (node tip (node (node C (node (node (node tip (node
  bud bud)) tip) (node tip (node (node C tip) (node bud (node tip (node tip (node (node tip (node tip
  bud)) (node (node (node tip (node C bud)) bud) bud))))))))) (node tip (node tip (node (node (node (node
  (node tip (node (node (node tip (node (node (node (node tip (node (node (node tip (node tip bud)) tip)
  (node C tip))) tip) tip) tip)) (node bud bud)) tip)) tip) tip) (node (node (node tip bud) tip) tip))
  (node bud (node (node bud (node (node (node tip bud) bud) (node (node (node (node (node (node tip (node
  (node (node (node tip (node (node tip (node tip (node tip (node (node C tip) tip)))) tip)) (node tip
  (node tip bud))) tip) tip)) bud) (node (node (node tip (node tip bud)) (node (node (node (node tip
  (node (node tip (node (node (node C tip) tip) tip)) (node tip (node tip C)))) C) (node tip bud)) tip))
  bud)) bud) tip) (node tip (node (node (node (node tip (node tip (node tip (node (node bud C) tip))))
  (node tip (node (node (node bud (node tip bud)) tip) C))) (node tip (node (node tip bud) (node C
  tip)))) tip))))) (node (node tip (node (node tip (node tip (node bud (node (node (node (node C tip)
  tip) (node (node bud (node tip (node tip (node (node tip C) (node (node C tip) bud))))) (node tip (node
  tip (node tip (node tip (node (node (node (node (node (node (node tip (node tip (node bud (node tip
  bud)))) bud) tip) tip) tip) bud) bud))))))) tip)))) tip)) tip)))))))) (node bud (node (node tip (node
  tip (node (node tip (node tip (node tip (node (node (node (node tip (node bud (node (node tip (node tip
  (node tip (node tip (node bud (node (node (node tip (node tip bud)) tip) bud)))))) tip))) tip) C) C))))
  tip))) (node (node (node (node tip bud) tip) tip) tip)))))))) (node (node (node bud (node C tip)) tip)
  C))) tip)) (node (node tip bud) bud))) tip)) tip)

lemma segment132 : track 4 (seed128, 91) = (seed132, 95) := by
  rfl

lemma through132 : track 132 (tip, 0) = (seed132, 95) := by
  calc track 132 (tip, 0) = track 4 (track 128 (tip, 0)) := track_add 128 4 _
       _ = _ := by rw [through128, segment132]

def seed136 : Tree := (node (node tip (node (node tip (node tip (node tip (node C (node tip (node (node
  bud (node tip (node tip (node (node bud bud) (node tip (node (node tip (node (node tip bud) tip)) (node
  (node (node (node tip (node tip (node tip (node tip (node (node (node tip (node (node (node tip C)
  (node (node tip (node (node (node tip (node (node (node (node (node bud (node bud (node bud bud))) tip)
  bud) (node tip (node (node tip (node (node (node tip (node bud (node C (node (node tip (node tip (node
  tip (node (node tip bud) tip)))) tip)))) tip) tip)) bud))) (node (node (node bud (node tip (node bud
  bud))) tip) tip))) tip) tip)) tip)) (node (node (node bud bud) tip) tip))) (node (node (node tip C)
  tip) tip)) tip))))) (node (node tip (node tip bud)) tip)) (node (node (node (node (node (node C (node
  tip (node (node (node (node tip C) (node tip (node (node tip (node tip (node (node (node (node (node
  (node tip (node (node tip (node tip (node (node C bud) (node tip (node tip bud))))) tip)) tip) (node C
  bud)) tip) (node (node (node (node (node bud C) bud) tip) (node (node (node bud C) tip) tip)) tip))
  tip))) tip))) tip) tip))) (node tip (node tip (node bud (node (node (node (node (node C bud) (node tip
  (node tip (node tip bud)))) tip) bud) C))))) tip) tip) (node tip (node (node (node (node tip (node
  (node (node (node tip bud) tip) (node tip (node (node (node tip (node (node tip bud) (node (node (node
  (node (node tip bud) bud) (node tip (node (node (node (node tip (node (node (node tip bud) (node C
  (node (node bud bud) (node (node (node (node tip (node bud bud)) (node (node (node tip bud) tip) tip))
  (node tip (node (node (node (node (node (node tip bud) tip) tip) tip) tip) tip))) tip)))) bud)) bud)
  tip) tip))) C) tip))) tip) tip))) (node (node tip (node tip (node (node (node tip bud) C) bud))) (node
  (node (node (node tip bud) tip) tip) tip)))) (node tip (node tip (node bud bud)))) (node tip (node
  (node tip bud) tip))) bud))) C)) tip))))))) (node tip (node (node tip C) (node bud (node C
  tip)))))))))) tip)) tip)

lemma segment136 : track 4 (seed132, 95) = (seed136, 97) := by
  rfl

lemma through136 : track 136 (tip, 0) = (seed136, 97) := by
  calc track 136 (tip, 0) = track 4 (track 132 (tip, 0)) := track_add 132 4 _
       _ = _ := by rw [through132, segment136]

def seed140 : Tree := (node (node tip (node (node (node (node (node tip (node C (node tip C))) (node
  (node (node tip (node (node (node (node (node (node bud (node tip bud)) C) bud) (node (node tip (node
  (node tip (node (node (node (node (node tip bud) (node bud (node (node (node (node tip (node tip (node
  (node (node tip bud) tip) (node bud bud)))) (node (node (node tip (node (node tip (node (node (node tip
  (node (node (node tip (node (node (node (node tip (node (node (node tip bud) bud) bud)) tip) tip) (node
  (node tip (node tip (node tip C))) bud))) (node tip (node (node (node bud bud) bud) tip))) tip)) tip)
  (node C (node tip (node tip (node bud (node tip bud))))))) tip)) tip) tip)) (node tip (node (node tip
  C) (node (node (node tip (node C tip)) bud) tip)))) bud))) tip) (node (node tip (node bud (node bud
  (node tip (node (node tip (node tip (node bud C))) (node tip (node (node (node (node tip (node (node
  bud bud) tip)) tip) (node bud bud)) (node (node tip C) (node (node tip (node bud (node (node bud bud)
  (node tip (node (node (node (node C tip) tip) tip) tip))))) tip))))))))) tip)) bud)) (node (node (node
  bud (node tip (node tip bud))) tip) tip))) tip)) (node C (node tip C))) (node (node tip (node (node
  (node (node (node (node bud C) (node (node tip (node tip bud)) (node tip (node (node (node (node (node
  tip (node tip (node tip (node tip (node (node C (node C tip)) (node bud (node (node (node (node tip
  (node tip bud)) tip) (node bud C)) (node tip (node tip bud))))))))) tip) (node tip bud)) (node bud
  bud)) tip)))) (node (node (node bud bud) tip) (node (node tip bud) tip))) tip) tip) tip)) bud))) (node
  (node (node bud bud) (node (node tip (node (node (node (node tip bud) bud) (node (node (node C tip)
  tip) tip)) tip)) C)) tip)) (node (node (node tip (node tip bud)) (node tip (node (node tip C) bud)))
  tip))) (node (node (node bud bud) (node (node tip (node tip (node tip C))) (node (node bud (node tip
  bud)) tip))) tip)) (node (node (node tip bud) bud) tip)) tip)) tip)

lemma segment140 : track 4 (seed136, 97) = (seed140, 100) := by
  rfl

lemma through140 : track 140 (tip, 0) = (seed140, 100) := by
  calc track 140 (tip, 0) = track 4 (track 136 (tip, 0)) := track_add 136 4 _
       _ = _ := by rw [through136, segment140]

def seed144 : Tree := (node (node tip (node (node tip (node C (node (node (node (node bud (node (node
  (node (node tip C) tip) bud) C)) (node (node tip bud) (node tip (node (node (node C (node bud C)) C)
  tip)))) (node (node tip (node (node (node (node tip (node (node (node (node (node (node (node tip (node
  (node (node C (node (node (node (node tip (node (node (node (node tip (node tip (node (node (node (node
  (node (node tip (node tip bud)) tip) (node tip (node (node (node (node tip bud) (node tip bud)) C)
  tip))) (node tip (node (node (node tip (node (node (node (node bud (node C tip)) bud) tip) bud)) tip)
  (node tip (node tip (node bud bud)))))) tip) tip))) (node (node (node bud (node (node (node (node (node
  bud bud) tip) tip) (node C bud)) tip)) tip) tip)) tip) (node (node (node (node bud C) bud) tip) tip)))
  tip) tip) tip)) (node (node tip bud) tip)) (node bud (node (node tip (node (node (node (node tip (node
  bud (node tip (node (node (node (node tip bud) tip) tip) tip)))) (node tip (node C bud))) tip) tip))
  (node (node (node (node tip C) (node C tip)) tip) (node (node (node tip (node tip (node tip (node tip
  bud)))) tip) tip)))))) C) (node (node (node tip bud) (node (node tip (node tip bud)) tip)) tip)) tip)
  (node tip (node C bud))) tip) (node (node (node tip (node bud (node tip bud))) (node (node (node tip
  (node tip (node tip (node (node (node (node (node tip (node (node tip (node (node (node (node (node tip
  C) bud) tip) (node (node (node tip bud) (node (node tip bud) bud)) bud)) tip)) bud)) bud) (node tip
  bud)) tip) (node (node tip bud) tip))))) (node (node tip C) (node (node tip bud) tip))) bud)) bud)))
  tip) tip) (node (node tip bud) bud))) (node tip (node (node (node (node bud bud) (node bud (node tip
  (node C tip)))) tip) (node bud (node (node (node tip (node (node (node C tip) bud) tip)) tip) tip))))))
  (node C (node tip (node (node tip (node tip (node (node (node tip (node tip bud)) (node (node (node tip
  (node bud (node (node (node bud (node tip (node C tip))) tip) tip))) (node tip (node tip bud))) tip))
  (node tip bud)))) tip)))))) tip)) tip)

lemma segment144 : track 4 (seed140, 100) = (seed144, 101) := by
  rfl

lemma through144 : track 144 (tip, 0) = (seed144, 101) := by
  calc track 144 (tip, 0) = track 4 (track 140 (tip, 0)) := track_add 140 4 _
       _ = _ := by rw [through140, segment144]

def seed148 : Tree := (node (node tip (node (node (node tip (node (node (node (node (node tip (node (node
  bud (node tip (node tip (node (node (node (node C tip) (node tip (node tip (node (node (node (node C
  tip) tip) (node tip (node tip bud))) (node tip bud))))) tip) (node (node (node (node (node (node bud C)
  tip) tip) tip) bud) tip))))) (node (node (node (node (node (node (node tip (node C (node (node tip
  (node (node tip (node (node tip (node tip (node (node (node tip (node tip (node bud (node (node tip
  (node tip (node (node (node (node (node tip (node tip (node bud (node tip (node (node (node tip (node
  (node (node tip bud) tip) (node (node (node bud bud) tip) tip))) tip) tip))))) tip) tip) bud) (node
  (node (node (node (node tip bud) bud) bud) C) (node bud (node tip C)))))) bud)))) tip) bud))) (node tip
  C))) tip)) (node tip (node tip bud))))) (node (node tip (node (node bud bud) tip)) tip)) tip) tip) tip)
  (node tip bud)) (node tip (node (node (node bud (node tip (node (node (node tip bud) (node (node bud
  bud) tip)) bud))) tip) (node (node tip (node tip (node bud (node tip C)))) tip)))))) (node (node (node
  tip (node tip C)) tip) (node (node (node (node (node (node (node (node (node (node tip bud) tip) tip)
  bud) tip) tip) tip) (node tip (node (node (node (node (node tip bud) (node (node tip (node (node (node
  tip (node (node tip (node tip (node C (node (node (node tip (node tip C)) bud) bud)))) tip)) (node
  (node tip (node (node (node tip (node tip (node tip (node (node tip (node (node (node (node tip (node
  (node tip (node tip C)) bud)) tip) tip) bud)) tip)))) tip) tip)) tip)) tip)) (node (node (node (node
  (node tip bud) tip) bud) tip) (node (node (node tip (node (node (node tip C) tip) tip)) (node tip bud))
  tip)))) tip) tip) tip))) (node tip (node (node (node tip (node (node tip bud) bud)) (node tip (node
  (node (node (node (node (node tip (node (node (node (node tip bud) bud) tip) tip)) tip) tip) tip) tip)
  bud))) (node (node (node (node bud bud) tip) tip) (node tip bud))))) (node (node tip (node (node (node
  (node tip (node (node tip (node bud (node (node bud (node (node tip bud) tip)) bud))) (node (node tip
  (node tip (node tip (node (node (node tip (node (node tip C) tip)) tip) bud)))) (node (node bud bud)
  bud)))) tip) tip) tip)) (node C tip))))) tip) tip) tip)) (node tip bud)) tip)) tip)

lemma segment148 : track 4 (seed144, 101) = (seed148, 105) := by
  rfl

lemma through148 : track 148 (tip, 0) = (seed148, 105) := by
  calc track 148 (tip, 0) = track 4 (track 144 (tip, 0)) := track_add 144 4 _
       _ = _ := by rw [through144, segment148]

def seed152 : Tree := (node (node tip (node (node tip (node tip (node tip (node bud (node tip (node tip
  (node tip (node (node tip (node (node (node tip (node tip bud)) (node tip (node tip (node tip (node
  (node tip (node tip C)) (node (node tip (node tip (node (node (node (node (node tip bud) tip) (node
  (node bud (node (node (node (node (node tip bud) tip) tip) tip) tip)) bud)) bud) C))) (node (node (node
  (node (node tip (node (node bud (node (node (node (node tip (node tip bud)) (node (node bud (node (node
  (node (node (node (node (node tip (node C (node tip (node tip bud)))) (node (node (node tip bud) (node
  (node (node tip (node tip (node (node (node (node (node (node tip (node (node tip bud) (node bud C)))
  (node (node (node (node C (node (node (node tip (node tip (node bud bud))) tip) tip)) tip) tip) tip))
  tip) tip) tip) bud))) bud) tip)) tip)) tip) (node tip (node (node tip (node tip (node (node tip (node
  tip (node (node (node tip (node C tip)) tip) tip))) tip))) tip))) (node tip (node (node (node (node
  (node (node tip bud) tip) tip) tip) tip) bud))) tip) bud)) tip)) tip) (node (node (node bud (node tip
  (node tip (node tip (node tip (node tip (node (node bud bud) (node tip bud)))))))) tip) tip))) (node
  tip (node tip (node tip (node bud bud)))))) C) (node (node (node (node tip (node (node (node (node
  (node (node (node (node (node tip (node (node (node (node bud (node (node bud (node tip (node bud
  bud))) tip)) (node (node tip C) tip)) (node bud (node (node (node tip (node (node tip (node tip bud))
  tip)) tip) (node tip C)))) tip)) bud) (node (node (node (node (node tip (node tip C)) (node tip (node
  (node bud C) (node tip (node tip (node tip C)))))) tip) bud) (node C bud))) tip) tip) (node (node (node
  tip (node C (node tip bud))) tip) tip)) tip) (node (node (node (node tip (node C (node tip (node tip
  (node (node (node tip (node tip bud)) tip) (node tip bud)))))) C) bud) (node (node tip (node (node tip
  (node bud (node tip C))) tip)) (node (node tip (node C tip)) tip)))) tip)) tip) tip) tip)) tip)
  tip))))))) (node tip (node (node (node (node (node bud (node (node tip bud) (node tip (node tip (node
  tip (node (node (node tip (node tip C)) (node tip (node (node bud bud) tip))) tip)))))) tip) (node
  (node (node (node (node C tip) tip) tip) bud) tip)) (node tip bud)) tip)))) (node tip C))))))))) tip))
  tip)

lemma segment152 : track 4 (seed148, 105) = (seed152, 108) := by
  rfl

lemma through152 : track 152 (tip, 0) = (seed152, 108) := by
  calc track 152 (tip, 0) = track 4 (track 148 (tip, 0)) := track_add 148 4 _
       _ = _ := by rw [through148, segment152]

def seed156 : Tree := (node (node tip (node (node (node (node tip (node tip C)) (node (node (node (node
  (node (node (node tip bud) (node tip bud)) (node (node (node (node bud (node (node (node (node tip
  (node (node (node tip (node tip (node (node tip (node tip bud)) bud))) bud) (node (node (node tip bud)
  tip) tip))) tip) bud) (node tip (node tip (node (node (node tip (node C (node tip (node bud (node (node
  tip (node (node (node (node tip (node tip bud)) (node tip (node (node (node tip (node tip (node tip
  (node (node C (node (node (node (node (node (node (node bud (node tip (node (node tip bud) (node (node
  tip C) (node (node (node (node (node bud (node (node (node tip (node (node tip (node (node bud (node
  tip (node (node (node tip (node C tip)) tip) (node (node (node tip (node tip (node tip (node bud (node
  tip (node tip C)))))) tip) (node tip bud))))) (node tip (node tip (node C tip))))) tip)) tip) tip))
  tip) tip) tip) (node C tip)))))) tip) tip) tip) bud) tip) tip)) (node (node tip (node tip (node (node
  tip bud) tip))) tip))))) C) (node (node (node tip (node tip (node (node (node tip bud) (node (node tip
  (node tip (node tip bud))) tip)) bud))) tip) (node tip bud))))) bud) (node C tip))) (node C tip))))))
  (node tip (node tip (node (node tip (node (node bud bud) (node tip (node (node bud (node (node tip bud)
  (node tip (node tip (node tip (node tip bud)))))) (node (node (node (node tip C) tip) (node tip (node
  (node (node tip C) (node bud C)) C))) (node (node tip (node tip (node bud (node bud (node bud (node
  (node (node (node bud (node (node tip (node tip (node (node bud bud) tip))) (node tip bud))) tip) tip)
  bud)))))) tip)))))) (node (node (node tip C) tip) (node bud (node tip bud))))))) (node (node (node tip
  (node tip (node (node (node (node tip (node tip (node (node (node tip C) C) bud))) (node tip (node
  (node C (node (node bud bud) tip)) tip))) tip) bud))) (node tip bud)) (node tip (node (node (node (node
  bud (node bud (node (node (node (node tip bud) (node (node (node (node (node C tip) tip) (node bud
  (node (node (node tip (node tip (node (node tip (node tip bud)) tip))) tip) tip))) bud) tip)) tip)
  (node tip bud)))) tip) (node (node C tip) tip)) (node tip bud))))))))) tip) C) tip)) bud) tip) tip)
  (node (node tip bud) bud))) (node (node tip bud) bud)) tip)) tip)

lemma segment156 : track 4 (seed152, 108) = (seed156, 111) := by
  rfl

lemma through156 : track 156 (tip, 0) = (seed156, 111) := by
  calc track 156 (tip, 0) = track 4 (track 152 (tip, 0)) := track_add 152 4 _
       _ = _ := by rw [through152, segment156]

def seed160 : Tree := (node (node tip (node (node (node (node tip (node C (node tip (node bud (node (node
  bud bud) (node tip (node tip (node tip (node (node (node (node (node (node tip (node (node (node (node
  (node (node (node bud (node tip (node (node C (node (node (node (node (node tip (node bud (node (node
  tip (node tip (node tip bud))) (node tip (node (node tip (node (node (node tip (node (node (node (node
  tip bud) tip) tip) tip)) (node tip (node tip (node tip bud)))) tip)) tip))))) tip) tip) tip) tip))
  (node tip (node (node (node (node (node tip (node (node (node (node (node tip (node tip (node tip (node
  (node (node tip (node bud (node (node (node (node (node bud (node (node (node (node tip (node tip (node
  tip bud))) tip) (node tip (node (node tip (node tip (node bud (node (node (node (node tip (node tip
  (node (node tip (node (node tip bud) (node tip bud))) (node tip (node tip bud))))) tip) (node (node
  (node tip (node bud bud)) (node (node tip bud) (node bud (node (node tip C) (node (node (node tip (node
  (node (node (node (node tip bud) tip) tip) tip) tip)) bud) bud))))) bud)) tip)))) (node tip bud))))
  (node (node C tip) (node (node (node (node (node tip bud) bud) tip) tip) tip)))) bud) tip) tip) bud)))
  tip) (node C (node C tip)))))) tip) bud) (node tip (node tip bud))) tip)) tip) (node (node tip (node
  tip (node (node (node (node (node (node tip (node (node (node (node (node (node (node tip (node tip
  bud)) tip) tip) (node (node tip bud) tip)) (node tip (node tip bud))) tip) tip)) tip) tip) tip) tip)
  (node (node tip (node (node (node (node (node (node tip bud) (node (node C tip) (node (node C bud)
  tip))) tip) (node C bud)) (node bud (node (node tip (node tip C)) (node (node tip (node (node tip (node
  tip bud)) (node (node (node tip (node tip (node (node tip bud) tip))) bud) tip))) tip)))) tip)) bud))))
  (node (node C bud) tip))) bud) (node (node tip C) (node (node (node tip (node (node C (node bud (node
  bud (node tip (node tip (node (node (node tip (node (node C tip) tip)) bud) tip)))))) (node bud bud)))
  (node (node (node tip C) tip) tip)) tip))))))) tip) (node tip (node (node (node (node (node tip bud)
  bud) (node tip (node bud (node tip (node (node (node tip bud) (node (node tip (node tip C)) tip))
  tip))))) tip) tip))) (node (node tip (node bud C)) tip)) tip) tip) bud)) tip) tip) tip) tip)
  bud))))))))) (node bud (node (node (node (node tip (node (node tip (node (node tip C) tip)) (node tip
  bud))) tip) bud) tip))) tip) tip)) tip)

lemma segment160 : track 4 (seed156, 111) = (seed160, 115) := by
  rfl

lemma through160 : track 160 (tip, 0) = (seed160, 115) := by
  calc track 160 (tip, 0) = track 4 (track 156 (tip, 0)) := track_add 156 4 _
       _ = _ := by rw [through156, segment160]

def seed164 : Tree := (node (node tip (node (node (node tip (node tip (node tip (node tip (node (node
  (node (node (node C bud) (node (node bud (node (node tip (node bud (node (node (node tip (node (node
  bud (node (node tip (node (node (node (node tip (node (node (node (node (node bud (node (node bud C)
  (node (node tip (node (node bud (node tip (node (node (node tip bud) bud) (node (node tip (node bud
  (node tip C))) tip)))) C)) (node tip (node bud bud))))) tip) tip) (node tip (node (node tip (node (node
  bud bud) tip)) (node (node bud (node (node tip bud) (node (node (node (node tip bud) tip) tip) (node
  (node (node tip bud) (node (node tip (node tip (node (node bud (node tip (node (node (node (node (node
  tip (node (node C tip) (node (node tip (node tip (node tip C))) tip))) (node tip (node C tip))) tip)
  tip) (node (node (node tip (node (node (node bud bud) (node (node bud (node bud (node (node bud bud)
  bud))) tip)) tip)) tip) tip)))) tip))) (node (node tip (node (node bud C) (node (node bud bud) (node
  tip (node tip (node C bud)))))) tip))) tip)))) tip)))) tip)) (node tip (node bud bud))) (node (node tip
  (node (node tip (node C tip)) (node tip (node bud (node (node (node (node (node (node (node tip (node
  bud (node (node tip (node (node (node bud (node bud (node tip (node (node (node (node tip (node (node
  (node tip (node tip (node (node (node (node (node tip (node (node tip (node tip (node (node (node tip
  bud) tip) tip))) (node tip bud))) (node (node tip (node tip (node (node tip (node bud bud)) tip)))
  tip)) (node bud (node C C))) tip) bud))) tip) tip)) tip) bud) tip)))) (node bud (node bud (node tip
  (node tip (node bud (node bud (node tip (node bud (node tip bud)))))))))) tip)) tip))) C) tip) bud)
  bud) (node bud (node (node tip (node tip (node (node (node tip (node tip (node (node (node tip (node
  (node bud (node tip (node C (node (node (node tip bud) bud) bud)))) tip)) tip) tip))) tip) (node bud
  bud)))) tip))) tip))))) tip)) tip)) (node tip (node (node tip (node (node tip C) tip)) (node tip (node
  (node (node tip (node (node (node tip (node tip bud)) tip) tip)) (node tip (node tip (node tip (node
  (node bud (node (node (node (node tip bud) tip) tip) tip)) tip))))) (node tip (node tip (node (node bud
  (node tip (node tip bud))) tip))))))))) (node bud bud))) tip) tip))) (node (node (node (node (node
  (node tip (node bud (node tip (node (node bud bud) tip)))) tip) tip) tip) tip) tip))) bud)) (node tip
  bud)) tip) (node tip C)))))) tip) tip)) tip)

lemma segment164 : track 4 (seed160, 115) = (seed164, 119) := by
  rfl

lemma through164 : track 164 (tip, 0) = (seed164, 119) := by
  calc track 164 (tip, 0) = track 4 (track 160 (tip, 0)) := track_add 160 4 _
       _ = _ := by rw [through160, segment164]

def seed165 : Tree := P (node (node tip (node (node tip (node tip (node (node (node tip bud) tip) (node
  (node tip (node (node bud bud) (node tip (node (node (node (node tip (node (node (node (node (node
  (node (node tip (node (node tip (node (node (node C (node tip (node (node (node (node (node tip bud)
  (node (node bud (node tip (node (node (node bud (node (node (node tip bud) tip) (node (node tip (node
  tip (node (node tip (node tip bud)) tip))) tip))) tip) tip))) (node (node C bud) bud))) tip) tip)
  tip))) (node bud (node tip (node tip bud)))) (node (node (node (node (node (node (node (node tip (node
  tip C)) bud) (node tip (node (node tip (node tip (node (node (node (node (node tip bud) tip) (node
  (node (node (node bud (node (node tip (node tip (node (node (node tip (node (node (node (node bud C)
  (node tip (node bud C))) (node tip (node (node tip C) bud))) bud)) tip) (node (node tip (node (node C
  tip) C)) tip)))) (node tip bud))) C) tip) tip)) tip) (node C (node (node tip bud) (node tip (node bud
  (node C bud)))))))) bud))) tip) tip) tip) (node (node (node (node C tip) (node (node (node (node (node
  (node tip bud) tip) tip) tip) (node tip (node (node (node (node (node tip (node tip bud)) (node tip
  (node tip (node (node (node (node (node bud (node (node tip (node (node bud (node (node bud (node (node
  tip (node C bud)) (node (node (node bud (node (node tip bud) (node (node (node tip bud) tip) bud)))
  bud) tip))) (node tip (node (node tip (node (node bud C) tip)) (node tip (node tip bud)))))) (node
  (node tip (node tip bud)) tip))) tip)) bud) tip) C) (node (node (node tip (node tip (node (node tip
  (node tip bud)) tip))) (node bud (node tip bud))) tip))))) bud) C) (node tip (node (node bud (node
  (node (node tip (node (node (node tip (node (node tip bud) (node (node tip (node (node (node tip bud)
  tip) bud)) (node (node (node tip bud) tip) bud)))) tip) (node bud C))) tip) tip)) tip))))) tip)) bud)
  tip)) tip))) tip)) (node tip (node (node (node (node bud bud) tip) (node tip (node (node tip (node C
  bud)) (node (node (node (node tip (node tip (node tip (node tip (node bud bud))))) bud) (node tip (node
  tip (node tip (node tip (node (node tip C) bud)))))) bud)))) tip))) tip) tip) C) tip) tip)) tip) (node
  tip (node (node tip (node (node tip (node tip bud)) (node (node tip bud) tip))) tip))) bud)))) (node
  bud bud))))) tip)) (node C bud))

lemma segment165 : track 1 (seed164, 119) = (seed165, 119) := by
  rfl

lemma through165 : track 165 (tip, 0) = (seed165, 119) := by
  calc track 165 (tip, 0) = track 1 (track 164 (tip, 0)) := track_add 164 1 _
       _ = _ := by rw [through164, segment165]

lemma seed164_flag : flag seed164 = false := by rfl
end A179831

open A179831
open OMA.S_oeis_a179831

theorem OMA.solution : type_of% @OMA.S_oeis_a179831.main := by
  have h164 := track_result through164
  have h165 := track_result through165
  have hs : ∃ z, orbit 165 = P z := by
    rw [h165.1]
    exact ⟨_, rfl⟩
  have every (k : ℕ) : ∃ z, orbit (165 + k) = P z := by
    induction k with
    | zero => exact hs
    | succ k =>
      rw [show 165 + (k + 1) = (165 + k) + 1 by omega, orbit_succ]
      exact orbit_shape_step ‹∃ z, orbit (165 + k) = P z›
  refine ⟨?_, h164.2, ?_⟩
  · rw [entry_flag 164 (by decide), h164.1]
    exact seed164_flag
  · intro n hn
    rw [entry_flag n (by omega)]
    rcases every (n - 165) with ⟨z, hz⟩
    rw [show 165 + (n - 165) = n by omega] at hz
    rw [hz, flag_P]
