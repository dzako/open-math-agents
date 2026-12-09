import OMAStatements.S_mo_120315
import Mathlib

open OMA.S_mo_120315

namespace ProofMo120315

def unpackChunkZ (len : ℕ) (n : ℕ) : List ℤ :=
  match len with
  | 0 => []
  | k + 1 => (Int.ofNat (n % 64) - 20) :: unpackChunkZ k (n / 64)

def unpackRowZChunks : ℕ → List ℕ → List ℤ
  | _, [] => []
  | cols, c :: cs =>
    let k := min 9 cols
    unpackChunkZ k c ++ unpackRowZChunks (cols - k) cs

def unpackMatZChunks (cols : ℕ) (rows : List (List ℕ)) : List (List ℤ) :=
  rows.map (unpackRowZChunks cols)

def unpackChunkNat (len : ℕ) (n : ℕ) : List ℕ :=
  match len with
  | 0 => []
  | k + 1 => (n % 4) :: unpackChunkNat k (n / 4)

def unpackRowNatChunks : ℕ → List ℕ → List ℕ
  | _, [] => []
  | cols, c :: cs =>
    let k := min 18 cols
    unpackChunkNat k c ++ unpackRowNatChunks (cols - k) cs

def unpackMatNatChunks (cols : ℕ) (rows : List (List ℕ)) : List (List ℕ) :=
  rows.map (unpackRowNatChunks cols)

def matOfList {m n : ℕ} {α : Type} [Zero α] (a : List (List α)) : Matrix (Fin m) (Fin n) α :=
  Matrix.of fun i j => (a.getD i.1 []).getD j.1 0

def matOfNat3 {m n : ℕ} (a : List (List ℕ)) : Matrix (Fin m) (Fin n) (ZMod 3) :=
  Matrix.of fun i j => ((a.getD i.1 []).getD j.1 0 : ZMod 3)

def spMatZ (m k : ℕ) (S : List (List (ℕ × ℤ))) : Matrix (Fin m) (Fin k) ℤ :=
  Matrix.of fun i j => ((S.getD i.1 []).map (fun p => if p.1 = j.1 then p.2 else 0)).sum

def spMatNat3 (m k : ℕ) (S : List (List (ℕ × ℕ))) : Matrix (Fin m) (Fin k) (ZMod 3) :=
  Matrix.of fun i j => (((S.getD i.1 []).map (fun p => if p.1 = j.1 then p.2 else 0)).sum : ZMod 3)

def addScaled (c : ℤ) : List ℤ → List ℤ → List ℤ
  | x :: xs, y :: ys => (c * x + y) :: addScaled c xs ys
  | _, ys => ys

def mulSpRow (B : List (List ℤ)) : List (ℕ × ℤ) → List ℤ → List ℤ
  | [], acc => acc
  | (j, v) :: rest, acc => mulSpRow B rest (addScaled v (B.getD j []) acc)

def eqListInt : List ℤ → List ℤ → Bool
  | x :: xs, y :: ys => (x == y) && eqListInt xs ys
  | [], [] => true
  | _, _ => false

def mulSpCheck (k n : ℕ) (S : List (List (ℕ × ℤ))) (B C : List (List ℤ)) : Bool :=
  (B.length == k) &&
  (B.all fun r => r.length == n) &&
  (S.all fun sr => sr.all fun p => p.1 < k) &&
  (S.length == C.length) &&
  (List.zip S C).all fun p => eqListInt (mulSpRow B p.1 (List.replicate n 0)) p.2

def addScaledNat (c : ℕ) : List ℕ → List ℕ → List ℕ
  | x :: xs, y :: ys => (c * x + y) :: addScaledNat c xs ys
  | _, ys => ys

def mulSpRowNat (B : List (List ℕ)) : List (ℕ × ℕ) → List ℕ → List ℕ
  | [], acc => acc
  | (j, v) :: rest, acc => mulSpRowNat B rest (addScaledNat v (B.getD j []) acc)

def eqListNat3 : List ℕ → List ℕ → Bool
  | x :: xs, y :: ys => (x % 3 == y % 3) && eqListNat3 xs ys
  | [], [] => true
  | _, _ => false

def mulSpCheckNat3 (k n : ℕ) (S : List (List (ℕ × ℕ))) (B C : List (List ℕ)) : Bool :=
  (B.length == k) &&
  (B.all fun r => r.length == n) &&
  (S.all fun sr => sr.all fun p => p.1 < k) &&
  (S.length == C.length) &&
  (List.zip S C).all fun p => eqListNat3 (mulSpRowNat B p.1 (List.replicate n 0)) p.2

def addRowList {α : Type} [Add α] [BEq α] : List α → List α → List α → Bool
  | x :: xs, y :: ys, z :: zs => (x + y == z) && addRowList xs ys zs
  | [], [], [] => true
  | _, _, _ => false

def addMatsList {α : Type} [Add α] [BEq α] (n : ℕ) : List (List α) → List (List α) → List (List α) → Bool
  | a :: as, b :: bs, c :: cs => (a.length == n) && addRowList a b c && addMatsList n as bs cs
  | [], [], [] => true
  | _, _, _ => false

def addRowNat3 : List ℕ → List ℕ → List ℕ → Bool
  | x :: xs, y :: ys, z :: zs => ((x + y) % 3 == z % 3) && addRowNat3 xs ys zs
  | [], [], [] => true
  | _, _, _ => false

def addMatsNat3 (n : ℕ) : List (List ℕ) → List (List ℕ) → List (List ℕ) → Bool
  | a :: as, b :: bs, c :: cs => (a.length == n) && addRowNat3 a b c && addMatsNat3 n as bs cs
  | [], [], [] => true
  | _, _, _ => false

def checkDiagRow {α : Type} [BEq α] (d off : α) (tgt i : ℕ) : List α → Bool
  | [] => true
  | x :: xs => (x == (if i == tgt then d else off)) && checkDiagRow d off tgt (i + 1) xs

def eqDiagMats {α : Type} [BEq α] (n : ℕ) (d off : α) (i : ℕ) : List (List α) → Bool
  | [] => i == n
  | a :: as => (a.length == n) && checkDiagRow d off i 0 a && eqDiagMats n d off (i + 1) as

def checkDiagRowNat3 (d off : ℕ) (tgt i : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => (x % 3 == (if i == tgt then d else off)) && checkDiagRowNat3 d off tgt (i + 1) xs

def eqDiagMatsNat3 (n d off i : ℕ) : List (List ℕ) → Bool
  | [] => i == n
  | a :: as => (a.length == n) && checkDiagRowNat3 d off i 0 a && eqDiagMatsNat3 n d off (i + 1) as

def eqZeroListFast {α : Type} [Zero α] [BEq α] (m n : ℕ) (A : List (List α)) : Bool :=
  (A.length == m) && A.all fun row => (row.length == n) && row.all fun x => (x == (0 : α))

def eqZeroNat3Fast (m n : ℕ) (A : List (List ℕ)) : Bool :=
  (A.length == m) && A.all fun row => (row.length == n) && row.all fun x => (x % 3 == 0)

def eqCast3Row : List ℤ → List ℕ → Bool
  | x :: xs, y :: ys => ((x : ZMod 3) == (y : ZMod 3)) && eqCast3Row xs ys
  | [], [] => true
  | _, _ => false

def eqCast3Mats (n : ℕ) : List (List ℤ) → List (List ℕ) → Bool
  | a :: as, b :: bs => (a.length == n) && eqCast3Row a b && eqCast3Mats n as bs
  | [], [] => true
  | _, _ => false

def smul2RowNat3 : List ℕ → List ℕ → Bool
  | x :: xs, y :: ys => ((2 * x) % 3 == y % 3) && smul2RowNat3 xs ys
  | [], [] => true
  | _, _ => false

def smul2MatsNat3 (n : ℕ) : List (List ℕ) → List (List ℕ) → Bool
  | a :: as, b :: bs => (a.length == n) && smul2RowNat3 a b && smul2MatsNat3 n as bs
  | [], [] => true
  | _, _ => false

lemma getD_mem_of_lt {α : Type} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d ∈ l := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simp only [List.getD_cons_succ, List.mem_cons]
      right; exact ih i hi

lemma addScaled_len : ∀ (c : ℤ) (xs ys : List ℤ), (addScaled c xs ys).length = ys.length
  | _, [], [] => rfl
  | _, _ :: _, [] => rfl
  | _, [], _ :: _ => rfl
  | c, _ :: xs, _ :: ys => by simp [addScaled, addScaled_len c xs ys]

lemma addScaled_getD : ∀ (c : ℤ) (xs ys : List ℤ) (j : ℕ),
    j < ys.length → (addScaled c xs ys).getD j 0 = c * xs.getD j 0 + ys.getD j 0
  | _, [], [], j, hj => by simp at hj
  | _, _ :: _, [], j, hj => by simp at hj
  | _, [], _ :: _, 0, _ => by simp [addScaled]
  | _, [], _ :: _, _ + 1, _ => by simp [addScaled]
  | _, _ :: _, _ :: _, 0, _ => by simp [addScaled]
  | c, _ :: xs, _ :: ys, j + 1, hj => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
    simp only [addScaled, List.getD_cons_succ]
    exact addScaled_getD c xs ys j hj

lemma mulSpRow_getD (B : List (List ℤ)) (n : ℕ) (hBn : ∀ r ∈ B, r.length = n) :
    ∀ (sr : List (ℕ × ℤ)) (acc : List ℤ) (j : ℕ),
      acc.length = n → j < n → (∀ p ∈ sr, p.1 < B.length) →
      (mulSpRow B sr acc).getD j 0 =
        acc.getD j 0 + (sr.map (fun p => p.2 * (B.getD p.1 []).getD j 0)).sum
  | [], acc, _, _, _, _ => by simp [mulSpRow]
  | (c, v) :: rest, acc, j, hacc, hj, hsr => by
    have hc : c < B.length := hsr (c, v) (by simp)
    have hrest : ∀ p ∈ rest, p.1 < B.length := fun p hp => hsr p (by simp [hp])
    have hacc2 : (addScaled v (B.getD c []) acc).length = n := by rw [addScaled_len, hacc]
    rw [mulSpRow, mulSpRow_getD B n hBn rest _ j hacc2 hj hrest]
    rw [addScaled_getD v (B.getD c []) acc j (by omega)]
    simp only [List.map_cons, List.sum_cons]
    abel

lemma eqListInt_eq : ∀ (xs ys : List ℤ), eqListInt xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [eqListInt, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, eqListInt_eq xs ys h.2]
  | [], _ :: _, h => by simp [eqListInt] at h
  | _ :: _, [], h => by simp [eqListInt] at h

lemma all_zip_eqListInt {β : Type} :
    ∀ (l1 : List (List β)) (l2 : List (List ℤ)) (f : List β → List ℤ) (i : ℕ),
      l1.length = l2.length → i < l1.length →
      (List.zip l1 l2).all (fun p => eqListInt (f p.1) p.2) = true →
      f (l1.getD i []) = l2.getD i [] := by
  intro l1
  induction l1 with
  | nil => intro l2 f i _ hi _; simp at hi
  | cons a as ih =>
    intro l2 f i hlen hi hall
    cases l2 with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
      cases i with
      | zero =>
        simp only [List.getD_cons_zero]
        exact eqListInt_eq _ _ hall.1
      | succ i =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
        simp only [List.getD_cons_succ]
        exact ih bs f i hlen hi hall.2

lemma sum_sp_eq {R : Type} [CommRing R] (k : ℕ) (f : ℕ → R) :
    ∀ (sr : List (ℕ × R)), (∀ p ∈ sr, p.1 < k) →
    (sr.map (fun p => p.2 * f p.1)).sum =
      ∑ r : Fin k, ((sr.map (fun p => if p.1 = r.1 then p.2 else 0)).sum) * f r.1
  | [], _ => by simp
  | (c, v) :: rest, hsr => by
    have hc : c < k := hsr (c, v) (by simp)
    have hrest : ∀ p ∈ rest, p.1 < k := fun p hp => hsr p (by simp [hp])
    rw [List.map_cons, List.sum_cons, sum_sp_eq k f rest hrest]
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
    congr 1
    have hsingle : (∑ r : Fin k, (if c = r.1 then v else 0) * f r.1) = v * f c := by
      rw [Finset.sum_eq_single ⟨c, hc⟩]
      · simp
      · intro r _ hr
        have hne : c ≠ r.1 := fun he => hr (Fin.ext he.symm)
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    exact hsingle.symm

lemma mat_mul_of_mulSpZ (m k n : ℕ) (S : List (List (ℕ × ℤ))) (B C : List (List ℤ))
    (hm : S.length = m)
    (hcheck : mulSpCheck k n S B C = true) :
    spMatZ m k S * (matOfList B : Matrix (Fin k) (Fin n) ℤ) = matOfList C := by
  simp only [mulSpCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨hBk, hBn⟩, hSk⟩, hSC⟩, hall⟩
  ext i j
  simp only [Matrix.mul_apply, spMatZ, matOfList, Matrix.of_apply]
  have hi : i.1 < S.length := by omega
  have hS_mem : S.getD i.1 [] ∈ S := getD_mem_of_lt S i.1 [] hi
  have hsr : ∀ p ∈ S.getD i.1 [], p.1 < k := fun p hp => hSk _ hS_mem p hp
  have heq_row := all_zip_eqListInt S C (fun sr => mulSpRow B sr (List.replicate n 0)) i.1 hSC hi
    (List.all_eq_true.mpr hall)
  have hget : (mulSpRow B (S.getD i.1 []) (List.replicate n 0)).getD j.1 0 = (C.getD i.1 []).getD j.1 0 := by
    rw [heq_row]
  rw [← hget]
  rw [mulSpRow_getD B n hBn (S.getD i.1 []) (List.replicate n 0) j.1 (List.length_replicate) j.2
    (fun p hp => by have := hsr p hp; omega)]
  have hrep : (List.replicate n (0 : ℤ)).getD j.1 0 = 0 := by
    simp [List.getD_eq_getElem?_getD, j.2]
  rw [hrep, zero_add]
  exact (sum_sp_eq k (fun r => (B.getD r []).getD j.1 0) (S.getD i.1 []) hsr).symm

lemma addScaledNat_len : ∀ (c : ℕ) (xs ys : List ℕ), (addScaledNat c xs ys).length = ys.length
  | _, [], [] => rfl
  | _, _ :: _, [] => rfl
  | _, [], _ :: _ => rfl
  | c, _ :: xs, _ :: ys => by simp [addScaledNat, addScaledNat_len c xs ys]

lemma addScaledNat_getD : ∀ (c : ℕ) (xs ys : List ℕ) (j : ℕ),
    j < ys.length → (addScaledNat c xs ys).getD j 0 = c * xs.getD j 0 + ys.getD j 0
  | _, [], [], j, hj => by simp at hj
  | _, _ :: _, [], j, hj => by simp at hj
  | _, [], _ :: _, 0, _ => by simp [addScaledNat]
  | _, [], _ :: _, _ + 1, _ => by simp [addScaledNat]
  | _, _ :: _, _ :: _, 0, _ => by simp [addScaledNat]
  | c, _ :: xs, _ :: ys, j + 1, hj => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
    simp only [addScaledNat, List.getD_cons_succ]
    exact addScaledNat_getD c xs ys j hj

lemma mulSpRowNat_getD (B : List (List ℕ)) (n : ℕ) (hBn : ∀ r ∈ B, r.length = n) :
    ∀ (sr : List (ℕ × ℕ)) (acc : List ℕ) (j : ℕ),
      acc.length = n → j < n → (∀ p ∈ sr, p.1 < B.length) →
      (mulSpRowNat B sr acc).getD j 0 =
        acc.getD j 0 + (sr.map (fun p => p.2 * (B.getD p.1 []).getD j 0)).sum
  | [], acc, _, _, _, _ => by simp [mulSpRowNat]
  | (c, v) :: rest, acc, j, hacc, hj, hsr => by
    have hc : c < B.length := hsr (c, v) (by simp)
    have hrest : ∀ p ∈ rest, p.1 < B.length := fun p hp => hsr p (by simp [hp])
    have hacc2 : (addScaledNat v (B.getD c []) acc).length = n := by rw [addScaledNat_len, hacc]
    rw [mulSpRowNat, mulSpRowNat_getD B n hBn rest _ j hacc2 hj hrest]
    rw [addScaledNat_getD v (B.getD c []) acc j (by omega)]
    simp only [List.map_cons, List.sum_cons]
    omega

lemma eqListNat3_spec : ∀ (xs ys : List ℕ), eqListNat3 xs ys = true →
    ∀ j, (xs.getD j 0 : ZMod 3) = (ys.getD j 0 : ZMod 3)
  | [], [], _, j => by simp
  | x :: xs, y :: ys, h, 0 => by
    simp only [eqListNat3, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.getD_cons_zero]
    rw [← ZMod.natCast_mod x 3, h.1, ZMod.natCast_mod]
  | x :: xs, y :: ys, h, j + 1 => by
    simp only [eqListNat3, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.getD_cons_succ]
    exact eqListNat3_spec xs ys h.2 j
  | [], _ :: _, h, _ => by simp [eqListNat3] at h
  | _ :: _, [], h, _ => by simp [eqListNat3] at h

lemma all_zip_eqListNat3 {β : Type} :
    ∀ (l1 : List (List β)) (l2 : List (List ℕ)) (f : List β → List ℕ) (i j : ℕ),
      l1.length = l2.length → i < l1.length →
      (List.zip l1 l2).all (fun p => eqListNat3 (f p.1) p.2) = true →
      ((f (l1.getD i [])).getD j 0 : ZMod 3) = ((l2.getD i []).getD j 0 : ZMod 3) := by
  intro l1
  induction l1 with
  | nil => intro l2 f i _ _ hi _; simp at hi
  | cons a as ih =>
    intro l2 f i j hlen hi hall
    cases l2 with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
      cases i with
      | zero =>
        simp only [List.getD_cons_zero]
        exact eqListNat3_spec _ _ hall.1 j
      | succ i =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
        simp only [List.getD_cons_succ]
        exact ih bs f i j hlen hi hall.2

lemma mat_mul_of_mulSpNat3 (m k n : ℕ) (S : List (List (ℕ × ℕ))) (B C : List (List ℕ))
    (hm : S.length = m)
    (hcheck : mulSpCheckNat3 k n S B C = true) :
    spMatNat3 m k S * (matOfNat3 B : Matrix (Fin k) (Fin n) (ZMod 3)) = matOfNat3 C := by
  simp only [mulSpCheckNat3, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨hBk, hBn⟩, hSk⟩, hSC⟩, hall⟩
  ext i j
  simp only [Matrix.mul_apply, spMatNat3, matOfNat3, Matrix.of_apply]
  have hi : i.1 < S.length := by omega
  have hS_mem : S.getD i.1 [] ∈ S := getD_mem_of_lt S i.1 [] hi
  have hsr : ∀ p ∈ S.getD i.1 [], p.1 < k := fun p hp => hSk _ hS_mem p hp
  have heq_entry := all_zip_eqListNat3 S C (fun sr => mulSpRowNat B sr (List.replicate n 0)) i.1 j.1 hSC hi
    (List.all_eq_true.mpr hall)
  rw [← heq_entry]
  rw [mulSpRowNat_getD B n hBn (S.getD i.1 []) (List.replicate n 0) j.1 (List.length_replicate) j.2
    (fun p hp => by have := hsr p hp; omega)]
  have hrep : (List.replicate n 0).getD j.1 0 = 0 := by
    simp [List.getD_eq_getElem?_getD, j.2]
  rw [hrep, zero_add]
  have hcast_sum : (((S.getD i.1 []).map (fun p => p.2 * (B.getD p.1 []).getD j.1 0)).sum : ZMod 3) =
      ((S.getD i.1 []).map (fun p => (p.2 : ZMod 3) * ((B.getD p.1 []).getD j.1 0 : ZMod 3))).sum := by
    induction (S.getD i.1 []) with
    | nil => simp
    | cons p rest ih =>
      rw [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, ih, List.map_cons, List.sum_cons]
  rw [hcast_sum]
  have hsp := sum_sp_eq (R := ZMod 3) k (fun r => ((B.getD r []).getD j.1 0 : ZMod 3))
    ((S.getD i.1 []).map (fun p => (p.1, (p.2 : ZMod 3))))
    (fun p hp => by
      simp only [List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩
      exact hsr q hq)
  have hmap_lhs : (((S.getD i.1 []).map (fun p => (p.1, (p.2 : ZMod 3)))).map
      (fun p => p.2 * ((B.getD p.1 []).getD j.1 0 : ZMod 3))) =
      ((S.getD i.1 []).map (fun p => (p.2 : ZMod 3) * ((B.getD p.1 []).getD j.1 0 : ZMod 3))) := by
    induction (S.getD i.1 []) with
    | nil => simp
    | cons p rest _ => simp
  rw [hmap_lhs] at hsp
  rw [hsp]
  congr 1
  ext r
  congr 1
  induction (S.getD i.1 []) with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]

lemma addRowList_spec {α : Type} [Add α] [Zero α] [BEq α] [LawfulBEq α] :
    ∀ (xs ys zs : List α) (j : ℕ), addRowList xs ys zs = true → j < xs.length →
      xs.getD j 0 + ys.getD j 0 = zs.getD j 0
  | x :: xs, y :: ys, z :: zs, 0, h, _ => by
    simp only [addRowList, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1
  | x :: xs, y :: ys, z :: zs, j + 1, h, hj => by
    simp only [addRowList, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
    exact addRowList_spec xs ys zs j h.2 hj
  | [], _, _, _, _, hj => by simp at hj
  | _ :: _, [], _, _, h, _ => by simp [addRowList] at h
  | _ :: _, _ :: _, [], _, h, _ => by simp [addRowList] at h

lemma addMatsList_spec {α : Type} [Add α] [Zero α] [BEq α] [LawfulBEq α] :
    ∀ (n : ℕ) (A B C : List (List α)) (i j : ℕ),
      addMatsList n A B C = true → i < A.length → j < n →
      (A.getD i []).getD j 0 + (B.getD i []).getD j 0 = (C.getD i []).getD j 0
  | n, a :: as, b :: bs, c :: cs, 0, j, h, _, hj => by
    simp only [addMatsList, Bool.and_eq_true, beq_iff_eq] at h
    exact addRowList_spec a b c j h.1.2 (by omega)
  | n, a :: as, b :: bs, c :: cs, i + 1, j, h, hi, hj => by
    simp only [addMatsList, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
    exact addMatsList_spec n as bs cs i j h.2 hi hj
  | _, [], _, _, _, _, _, hi, _ => by simp at hi
  | _, _ :: _, [], _, _, _, h, _, _ => by simp [addMatsList] at h
  | _, _ :: _, _ :: _, [], _, _, h, _, _ => by simp [addMatsList] at h

lemma mat_add_of_addMatsList {α : Type} [Add α] [Zero α] [DecidableEq α] [LawfulBEq α]
    {m n : ℕ} (A B C : List (List α))
    (hm : A.length = m) (h : addMatsList n A B C = true) :
    (matOfList A : Matrix (Fin m) (Fin n) α) + (matOfList B : Matrix (Fin m) (Fin n) α) =
      (matOfList C : Matrix (Fin m) (Fin n) α) := by
  ext i j
  simp only [Matrix.add_apply, matOfList, Matrix.of_apply]
  exact addMatsList_spec n A B C i.1 j.1 h (by omega) j.2

lemma addRowNat3_spec :
    ∀ (xs ys zs : List ℕ) (j : ℕ), addRowNat3 xs ys zs = true → j < xs.length →
      (xs.getD j 0 + ys.getD j 0) % 3 = zs.getD j 0 % 3
  | x :: xs, y :: ys, z :: zs, 0, h, _ => by
    simp only [addRowNat3, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1
  | x :: xs, y :: ys, z :: zs, j + 1, h, hj => by
    simp only [addRowNat3, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
    exact addRowNat3_spec xs ys zs j h.2 hj
  | [], _, _, _, _, hj => by simp at hj
  | _ :: _, [], _, _, h, _ => by simp [addRowNat3] at h
  | _ :: _, _ :: _, [], _, h, _ => by simp [addRowNat3] at h

lemma addMatsNat3_spec :
    ∀ (n : ℕ) (A B C : List (List ℕ)) (i j : ℕ),
      addMatsNat3 n A B C = true → i < A.length → j < n →
      ((A.getD i []).getD j 0 + (B.getD i []).getD j 0) % 3 = (C.getD i []).getD j 0 % 3
  | n, a :: as, b :: bs, c :: cs, 0, j, h, _, hj => by
    simp only [addMatsNat3, Bool.and_eq_true, beq_iff_eq] at h
    exact addRowNat3_spec a b c j h.1.2 (by omega)
  | n, a :: as, b :: bs, c :: cs, i + 1, j, h, hi, hj => by
    simp only [addMatsNat3, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
    exact addMatsNat3_spec n as bs cs i j h.2 hi hj
  | _, [], _, _, _, _, _, hi, _ => by simp at hi
  | _, _ :: _, [], _, _, _, h, _, _ => by simp [addMatsNat3] at h
  | _, _ :: _, _ :: _, [], _, _, h, _, _ => by simp [addMatsNat3] at h

lemma mat_add_of_addMatsNat3 (m n : ℕ) (A B C : List (List ℕ))
    (hm : A.length = m) (h : addMatsNat3 n A B C = true) :
    (matOfNat3 A : Matrix (Fin m) (Fin n) (ZMod 3)) + (matOfNat3 B : Matrix (Fin m) (Fin n) (ZMod 3)) =
      (matOfNat3 C : Matrix (Fin m) (Fin n) (ZMod 3)) := by
  ext i j
  simp only [Matrix.add_apply, matOfNat3, Matrix.of_apply]
  have hmod := addMatsNat3_spec n A B C i.1 j.1 h (by omega) j.2
  rw [← Nat.cast_add, ← ZMod.natCast_mod _ 3, hmod, ZMod.natCast_mod]

lemma checkDiagRow_spec {α : Type} [BEq α] [LawfulBEq α] (d off : α) :
    ∀ (tgt i : ℕ) (xs : List α) (j : ℕ), checkDiagRow d off tgt i xs = true → j < xs.length →
      xs.getD j off = if (i + j) == tgt then d else off
  | _, _, [], _, _, hj => by simp at hj
  | tgt, i, x :: xs, 0, h, _ => by
    simp only [checkDiagRow, Bool.and_eq_true, beq_iff_eq] at h
    simpa using h.1
  | tgt, i, x :: xs, j + 1, h, hj => by
    simp only [checkDiagRow, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
    have ih := checkDiagRow_spec d off tgt (i + 1) xs j h.2 hj
    simpa [Nat.add_assoc, Nat.add_comm 1 j] using ih

lemma eqDiagMats_spec {α : Type} [Zero α] [BEq α] [LawfulBEq α] (n : ℕ) (d off : α) :
    ∀ (k : ℕ) (A : List (List α)) (i j : ℕ), eqDiagMats n d off k A = true → i < A.length → j < n →
      (A.getD i []).getD j off = if (k + i) == j then d else off
  | _, [], _, _, _, hi, _ => by simp at hi
  | k, a :: as, 0, j, h, _, hj => by
    simp only [eqDiagMats, Bool.and_eq_true, beq_iff_eq] at h
    have h1 := checkDiagRow_spec d off k 0 a j h.1.2 (by omega)
    simp only [Nat.zero_add, beq_iff_eq] at h1
    rw [List.getD_cons_zero, h1, Nat.add_zero]
    simp only [beq_iff_eq]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hkj : k ≠ j := fun h => hjk h.symm; simp [hjk, hkj]
  | k, a :: as, i + 1, j, h, hi, hj => by
    simp only [eqDiagMats, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
    have ih := eqDiagMats_spec n d off (k + 1) as i j h.2 hi hj
    simpa [Nat.add_assoc, Nat.add_comm 1 i] using ih

lemma mat_one_of_eqDiagMats {n : ℕ} (A : List (List ℤ))
    (h : eqDiagMats n (1 : ℤ) 0 0 A = true) :
    (matOfList A : Matrix (Fin n) (Fin n) ℤ) = 1 := by
  have hlen : A.length = n := by
    have haux : ∀ k B, eqDiagMats n (1 : ℤ) 0 k B = true → B.length + k = n := by
      intro k B hb
      induction B generalizing k with
      | nil => simp [eqDiagMats] at hb; simp; omega
      | cons b bs ih =>
        simp only [eqDiagMats, Bool.and_eq_true] at hb
        have := ih (k + 1) hb.2
        simp; omega
    simpa using haux 0 A h
  ext i j
  simp only [matOfList, Matrix.of_apply, Matrix.one_apply]
  have hs := eqDiagMats_spec n (1 : ℤ) 0 0 A i.1 j.1 h (by omega) j.2
  simp only [Nat.zero_add, beq_iff_eq] at hs
  rw [hs]
  split_ifs with h1 h2 h2 <;> try rfl
  · exact absurd (Fin.ext h1) h2
  · exact absurd (congrArg Fin.val h2) h1

lemma checkDiagRowNat3_spec (d off : ℕ) :
    ∀ (tgt i : ℕ) (xs : List ℕ) (j : ℕ), checkDiagRowNat3 d off tgt i xs = true → j < xs.length →
      xs.getD j 0 % 3 = if (i + j) == tgt then d else off
  | _, _, [], _, _, hj => by simp at hj
  | tgt, i, x :: xs, 0, h, _ => by
    simp only [checkDiagRowNat3, Bool.and_eq_true, beq_iff_eq] at h
    simpa using h.1
  | tgt, i, x :: xs, j + 1, h, hj => by
    simp only [checkDiagRowNat3, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
    have ih := checkDiagRowNat3_spec d off tgt (i + 1) xs j h.2 hj
    simpa [Nat.add_assoc, Nat.add_comm 1 j] using ih

lemma eqDiagMatsNat3_spec (n d off : ℕ) :
    ∀ (k : ℕ) (A : List (List ℕ)) (i j : ℕ), eqDiagMatsNat3 n d off k A = true → i < A.length → j < n →
      (A.getD i []).getD j 0 % 3 = if (k + i) == j then d else off
  | _, [], _, _, _, hi, _ => by simp at hi
  | k, a :: as, 0, j, h, _, hj => by
    simp only [eqDiagMatsNat3, Bool.and_eq_true, beq_iff_eq] at h
    have h1 := checkDiagRowNat3_spec d off k 0 a j h.1.2 (by omega)
    simp only [Nat.zero_add, beq_iff_eq] at h1
    rw [List.getD_cons_zero, h1, Nat.add_zero]
    simp only [beq_iff_eq]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hkj : k ≠ j := fun h => hjk h.symm; simp [hjk, hkj]
  | k, a :: as, i + 1, j, h, hi, hj => by
    simp only [eqDiagMatsNat3, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
    have ih := eqDiagMatsNat3_spec n d off (k + 1) as i j h.2 hi hj
    simpa [Nat.add_assoc, Nat.add_comm 1 i] using ih

lemma eqDiagMatsNat3_len (n d off : ℕ) :
    ∀ (k : ℕ) (A : List (List ℕ)), eqDiagMatsNat3 n d off k A = true → A.length + k = n
  | k, [], h => by simp [eqDiagMatsNat3] at h; simp; omega
  | k, _ :: as, h => by
    simp only [eqDiagMatsNat3, Bool.and_eq_true] at h
    have ih := eqDiagMatsNat3_len n d off (k + 1) as h.2
    simp; omega

lemma mat_one_of_eqDiagNat3 {n : ℕ} (A : List (List ℕ))
    (h : eqDiagMatsNat3 n 1 0 0 A = true) :
    (matOfNat3 A : Matrix (Fin n) (Fin n) (ZMod 3)) = 1 := by
  have hlen := eqDiagMatsNat3_len n 1 0 0 A h
  ext i j
  simp only [matOfNat3, Matrix.of_apply, Matrix.one_apply]
  have hs := eqDiagMatsNat3_spec n 1 0 0 A i.1 j.1 h (by omega) j.2
  simp only [Nat.zero_add, beq_iff_eq] at hs
  rw [← ZMod.natCast_mod _ 3, hs]
  split_ifs with h1 h2 h2 <;> try simp
  · exact absurd (Fin.ext h1) h2
  · exact absurd (congrArg Fin.val h2) h1

lemma mat_two_of_eqDiagNat3 {n : ℕ} (A : List (List ℕ))
    (h : eqDiagMatsNat3 n 2 0 0 A = true) :
    (matOfNat3 A : Matrix (Fin n) (Fin n) (ZMod 3)) = (2 : ZMod 3) • 1 := by
  have hlen := eqDiagMatsNat3_len n 2 0 0 A h
  ext i j
  simp only [matOfNat3, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hs := eqDiagMatsNat3_spec n 2 0 0 A i.1 j.1 h (by omega) j.2
  simp only [Nat.zero_add, beq_iff_eq] at hs
  rw [← ZMod.natCast_mod _ 3, hs]
  split_ifs with h1 h2 h2 <;> try simp
  · exact absurd (Fin.ext h1) h2
  · exact absurd (congrArg Fin.val h2) h1

lemma mat_zero_of_eqZeroFast {m n : ℕ} (A : List (List ℤ))
    (h : eqZeroListFast m n A = true) :
    (matOfList A : Matrix (Fin m) (Fin n) ℤ) = 0 := by
  simp only [eqZeroListFast, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨hm, hall⟩
  ext i j
  simp only [matOfList, Matrix.of_apply, Matrix.zero_apply]
  have hi : i.1 < A.length := by omega
  have hrow_mem : A.getD i.1 [] ∈ A := getD_mem_of_lt A i.1 [] hi
  have hrow := hall (A.getD i.1 []) hrow_mem
  have hj : j.1 < (A.getD i.1 []).length := by omega
  have hx_mem : (A.getD i.1 []).getD j.1 0 ∈ A.getD i.1 [] := getD_mem_of_lt _ j.1 0 hj
  exact hrow.2 _ hx_mem

lemma mat_zero_of_eqZeroNat3Fast {m n : ℕ} (A : List (List ℕ))
    (h : eqZeroNat3Fast m n A = true) :
    (matOfNat3 A : Matrix (Fin m) (Fin n) (ZMod 3)) = 0 := by
  simp only [eqZeroNat3Fast, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨hm, hall⟩
  ext i j
  simp only [matOfNat3, Matrix.of_apply, Matrix.zero_apply]
  have hi : i.1 < A.length := by omega
  have hrow_mem : A.getD i.1 [] ∈ A := getD_mem_of_lt A i.1 [] hi
  have hrow := hall (A.getD i.1 []) hrow_mem
  have hj : j.1 < (A.getD i.1 []).length := by omega
  have hx_mem : (A.getD i.1 []).getD j.1 0 ∈ A.getD i.1 [] := getD_mem_of_lt _ j.1 0 hj
  have hmod : (A.getD i.1 []).getD j.1 0 % 3 = 0 := hrow.2 _ hx_mem
  rw [← ZMod.natCast_mod _ 3, hmod]; rfl

lemma eqCast3Row_spec :
    ∀ (xs : List ℤ) (ys : List ℕ) (j : ℕ), eqCast3Row xs ys = true → j < xs.length →
      ((xs.getD j 0 : ℤ) : ZMod 3) = ((ys.getD j 0 : ℕ) : ZMod 3)
  | x :: xs, y :: ys, 0, h, _ => by
    simp only [eqCast3Row, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1
  | x :: xs, y :: ys, j + 1, h, hj => by
    simp only [eqCast3Row, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
    exact eqCast3Row_spec xs ys j h.2 hj
  | [], _, _, _, hj => by simp at hj
  | _ :: _, [], _, h, _ => by simp [eqCast3Row] at h

lemma eqCast3Mats_spec :
    ∀ (n : ℕ) (A : List (List ℤ)) (B : List (List ℕ)) (i j : ℕ),
      eqCast3Mats n A B = true → i < A.length → j < n →
      ((A.getD i []).getD j 0 : ZMod 3) = ((B.getD i []).getD j 0 : ZMod 3)
  | n, a :: as, b :: bs, 0, j, h, _, hj => by
    simp only [eqCast3Mats, Bool.and_eq_true, beq_iff_eq] at h
    exact eqCast3Row_spec a b j h.1.2 (by omega)
  | n, a :: as, b :: bs, i + 1, j, h, hi, hj => by
    simp only [eqCast3Mats, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
    exact eqCast3Mats_spec n as bs i j h.2 hi hj
  | _, [], _, _, _, _, hi, _ => by simp at hi
  | _, _ :: _, [], _, _, h, _, _ => by simp [eqCast3Mats] at h

lemma smul2RowNat3_spec :
    ∀ (xs ys : List ℕ) (j : ℕ), smul2RowNat3 xs ys = true → j < xs.length →
      (2 * xs.getD j 0) % 3 = ys.getD j 0 % 3
  | x :: xs, y :: ys, 0, h, _ => by
    simp only [smul2RowNat3, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1
  | x :: xs, y :: ys, j + 1, h, hj => by
    simp only [smul2RowNat3, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
    exact smul2RowNat3_spec xs ys j h.2 hj
  | [], _, _, _, hj => by simp at hj
  | _ :: _, [], _, h, _ => by simp [smul2RowNat3] at h

lemma smul2MatsNat3_spec :
    ∀ (n : ℕ) (A B : List (List ℕ)) (i j : ℕ),
      smul2MatsNat3 n A B = true → i < A.length → j < n →
      (2 * (A.getD i []).getD j 0) % 3 = (B.getD i []).getD j 0 % 3
  | n, a :: as, b :: bs, 0, j, h, _, hj => by
    simp only [smul2MatsNat3, Bool.and_eq_true, beq_iff_eq] at h
    exact smul2RowNat3_spec a b j h.1.2 (by omega)
  | n, a :: as, b :: bs, i + 1, j, h, hi, hj => by
    simp only [smul2MatsNat3, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
    exact smul2MatsNat3_spec n as bs i j h.2 hi hj
  | _, [], _, _, _, _, hi, _ => by simp at hi
  | _, _ :: _, [], _, _, h, _, _ => by simp [smul2MatsNat3] at h

def T_l : List (List ℤ) := (unpackMatZChunks 36 [[5718856669680916, 5718856669660436, 5718856669676820, 5437381692966164], [5718856669676821, 5718856669660436, 5718856669676820, 6000331646387476], [5432914909947220, 5723323435648211, 5718925406197077, 6004799502898516], [5428448143701268, 5723393228879059, 5718925406197142, 6004800593417621], [5718856669938964, 5718856669672724, 5718856669676820, 5718856669676820], [5718856686454036, 5718856669672724, 5718856669676820, 5718856669676820], [5718857743418644, 5718856669672724, 5718856669676820, 5718856669676820], [5718925389153556, 5718856669672724, 5718856669676820, 5718856669676820], [5723254716187924, 5718856669672724, 5718856669676820, 5718856669676820], [6000331646387476, 5718856669672724, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669672725, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669672788, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5437381692966164], [5718856669676820, 5718856669938964, 5718856669676820, 6000331646387476], [5718856669676820, 5718856686454036, 5718856669676820, 5718856669676820], [5718856669676820, 5718857743418644, 5718856669676820, 5437381692966164], [5718856669676820, 5718925389153556, 5718856669676820, 6000331646387476], [5718856669676820, 5723254716187924, 5718856669676820, 5718856669676820], [5718856669676820, 6000331646387476, 5718856669676820, 5437381692966164], [5718856669676820, 5718856669676820, 5718856669676821, 6000331646387476], [5718856669676820, 5718856669676820, 5718856669676884, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669680916, 5437381692966164], [5718856669676820, 5718856669676820, 5718856669938964, 6000331646387476], [5718856669676820, 5718856669676820, 5718856686454036, 5718856669676820], [5718856669676820, 5718856669676820, 5718857743418644, 5437381692966164], [5718856669676820, 5718856669676820, 5718925389153556, 5718856669676820], [5718856669676820, 5718856669676820, 5723254716187924, 6000331646387476], [5718856669676820, 5718856669676820, 6000331646387476, 5437381692966164], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676821], [5718856669676820, 5718856669676820, 5718856669676820, 6000331646387540], [5718856669676820, 5718856669676820, 5718856669676820, 5437381692970260], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669938964], [5718856669676820, 5718856669676820, 5718856669676820, 6000331663164692], [5718856669676820, 5718856669676820, 5718856669676820, 5437382766707988], [5718856669676820, 5718856669676820, 5718856669676820, 5718925389153556], [5718856669676820, 5718856669676820, 5718856669676820, 6004729692898580]])
def T2_l : List (List ℤ) := (unpackMatZChunks 36 [[5432914909947220, 5723323435664339, 5718925406197077, 5718926479676756], [5718856669680916, 5718856669676564, 5718856669676820, 5723254716187924], [5151438859490709, 6004798412370898, 5718926480205141, 6572216222569812], [5155835832518100, 6286204686382226, 6000401456915733, 6009265195668756], [5428448143701268, 5723393228883091, 5718925406197142, 6004800593417621], [5718856669938964, 5718856669676756, 5718856669676820, 5718856669676820], [5718856686454036, 5718856669676756, 5718856669676820, 5718856669676820], [5718857743418644, 5718856669676756, 5718856669676820, 5718856669676820], [5718925389153556, 5718856669676756, 5718856669676820, 5718856669676820], [5723254716187924, 5718856669676756, 5718856669676820, 5718856669676820], [6000331646387476, 5718856669676756, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676757, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5432983646455060], [5718856669676820, 5718856669676820, 5718856669676820, 5723254716187924], [5718856669676820, 5718856669938964, 5718856669676820, 6000331646387476], [5718856669676820, 5718856686454036, 5718856669676820, 5432983646455060], [5718856669676820, 5718857743418644, 5718856669676820, 5723254716187924], [5718856669676820, 5718925389153556, 5718856669676820, 6000331646387476], [5718856669676820, 5723254716187924, 5718856669676820, 5432983646455060], [5718856669676820, 6000331646387476, 5718856669676820, 5723254716187924], [5718856669676820, 5718856669676820, 5718856669676821, 6000331646387476], [5718856669676820, 5718856669676820, 5718856669676884, 5432983646455060], [5718856669676820, 5718856669676820, 5718856669680916, 5723254716187924], [5718856669676820, 5718856669676820, 5718856669938964, 6000331646387476], [5718856669676820, 5718856669676820, 5718856686454036, 5432983646455060], [5718856669676820, 5718856669676820, 5718857743418644, 5437381692966164], [5718856669676820, 5718856669676820, 5718925389153556, 6004729692898580], [5718856669676820, 5718856669676820, 5723254716187924, 5714458623165716], [5718856669676820, 5718856669676820, 6000331646387476, 5437381692966164], [5718856669676820, 5718856669676820, 5718856669676820, 6004729692898581], [5718856669676820, 5718856669676820, 5718856669676820, 5714458623165780], [5718856669676820, 5718856669676820, 5718856669676820, 5437381692970260], [5718856669676820, 5718856669676820, 5718856669676820, 6004729693160724], [5718856669676820, 5718856669676820, 5718856669676820, 5714458639942932], [5718856669676820, 5718856669676820, 5718856669676820, 5437382766707988], [5718856669676820, 5718856669676820, 5718856669676820, 6004798412375316]])
def T3_l : List (List ℤ) := (unpackMatZChunks 36 [[5151438859490709, 6004798412371150, 5718926480205141, 6286274479871316], [5432914909947220, 5723323435664591, 5718925406197077, 6004868222375252], [5151507579225430, 6004729692894415, 5718857760466260, 6013664298882324], [5147109515674903, 6009196459144402, 5723255806977428, 6004869279606100], [5155835832518100, 6286204686382289, 6000401456915733, 6009265195668756], [5428448143701268, 5723393228883154, 5718925406197142, 6004800593417621], [5718856669938964, 5718856669676819, 5718856669676820, 5718856669676820], [5718856686454036, 5718856669676819, 5718856669676820, 5718856669676820], [5718857743418644, 5718856669676819, 5718856669676820, 5718856669676820], [5718925389153556, 5718856669676819, 5718856669676820, 5718856669676820], [5723254716187924, 5718856669676819, 5718856669676820, 5718856669676820], [6000331646387476, 5718856669676819, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5432914926978324], [5718856669676820, 5718856669676820, 5718856669676820, 5718925389153556], [5718856669676820, 5718856669676820, 5718856669676820, 5723254716187924], [5718856669676820, 5718856669938964, 5718856669676820, 5714389903688980], [5718856669676820, 5718856686454036, 5718856669676820, 5718925389153556], [5718856669676820, 5718857743418644, 5718856669676820, 5723254716187924], [5718856669676820, 5718925389153556, 5718856669676820, 5714389903688980], [5718856669676820, 5723254716187924, 5718856669676820, 5718925389153556], [5718856669676820, 6000331646387476, 5718856669676820, 5723254716187924], [5718856669676820, 5718856669676820, 5718856669676821, 5714389903688980], [5718856669676820, 5718856669676820, 5718856669676884, 5718925389153556], [5718856669676820, 5718856669676820, 5718856669680916, 5723254716187924], [5718856669676820, 5718856669676820, 5718856669938964, 5714389903688980], [5718856669676820, 5718856669676820, 5718856686454036, 5432983646455060], [5718856669676820, 5718856669676820, 5718857743418644, 5723323435664660], [5718856669676820, 5718856669676820, 5718925389153556, 5718787950200084], [5718856669676820, 5718856669676820, 5723254716187924, 5714458623165716], [5718856669676820, 5718856669676820, 6000331646387476, 5723323435664660], [5718856669676820, 5718856669676820, 5718856669676820, 5718787950200085], [5718856669676820, 5718856669676820, 5718856669676820, 5714458623165780], [5718856669676820, 5718856669676820, 5718856669676820, 5723323435668756], [5718856669676820, 5718856669676820, 5718856669676820, 5718787950462228], [5718856669676820, 5718856669676820, 5718856669676820, 5714458639942932], [5718856669676820, 5718856669676820, 5718856669676820, 5723324509406484]])
def T4_l : List (List ℤ) := (unpackMatZChunks 36 [[4025607672382806, 6004729692894419, 5718857760466260, 6009196459152660], [4025538952648085, 6004798412371154, 5718926480205141, 6290742319600980], [4302616956593429, 5723323435664595, 5718856686720405, 6004938015593812], [5437381692966164, 5718856669676820, 5718856669676820, 5718856669676820], [4865634538964247, 6009196459144403, 5723255806977428, 6004869279606100], [4874360855807444, 6286204686382290, 6000401456915733, 6009265195668756], [5146973166990612, 5723393228883155, 5718925406197142, 6004800593417621], [5437381693228308, 5718856669676820, 5718856669676820, 5718856669676820], [5437381709743380, 5718856669676820, 5718856669676820, 5718856669676820], [5437382766707988, 5718856669676820, 5718856669676820, 5718856669676820], [5437450412442900, 5718856669676820, 5718856669676820, 5718856669676820], [5441779739477268, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5714388829947156], [5718856669676820, 5718856669676820, 5718856669676820, 5437382766707988], [5718856669676820, 5718856669676820, 5718856669676820, 5718925389153556], [5718856669676820, 5718856669676820, 5718856669676820, 5718786876458260], [5718856669676820, 5718856669938964, 5718856669676820, 5718857743418644], [5718856669676820, 5718856686454036, 5718856669676820, 5718925389153556], [5718856669676820, 5718857743418644, 5718856669676820, 5718786876458260], [5718856669676820, 5718925389153556, 5718856669676820, 5718857743418644], [5718856669676820, 5723254716187924, 5718856669676820, 5718925389153556], [5718856669676820, 6000331646387476, 5718856669676820, 5718786876458260], [5718856669676820, 5718856669676820, 5718856669676821, 5718857743418644], [5718856669676820, 5718856669676820, 5718856669676884, 5718925389153556], [5718856669676820, 5718856669676820, 5718856669680916, 5718786876458260], [5718856669676820, 5718856669676820, 5718856669938964, 5714389903688980], [5718856669676820, 5718856669676820, 5718856686454036, 5437451486184724], [5718856669676820, 5718856669676820, 5718857743418644, 5718855595934996], [5718856669676820, 5718856669676820, 5718925389153556, 5718787950200084], [5718856669676820, 5718856669676820, 5723254716187924, 5718926462895380], [5718856669676820, 5718856669676820, 6000331646387476, 5718855595934996], [5718856669676820, 5718856669676820, 5718856669676820, 5718787950200085], [5718856669676820, 5718856669676820, 5718856669676820, 5718926462895444], [5718856669676820, 5718856669676820, 5718856669676820, 5718855595939092], [5718856669676820, 5718856669676820, 5718856669676820, 5718787950462228], [5718856669676820, 5718856669676820, 5718856669676820, 5718926479672596]])
def T6_l : List (List ℤ) := (unpackMatZChunks 36 [[5151095262111124, 6004798412375250, 5718925406463318, 6290742319338836], [5428241985529109, 5723323435664595, 5718856686720405, 6004869296379220], [4865289867842966, 6290671435592914, 5718926480209301, 6576684096120148], [5718787950200084, 5718856669676884, 5718856669676820, 5718856669676820], [5718787950200084, 5718856669680916, 5718856669676820, 5718856669676820], [5718787950200084, 5718856669676820, 5718856669676820, 5718856669676820], [5147040796198167, 6009196459144403, 5723255806977428, 6004869279606100], [5155767113041364, 6286204686382290, 6000401456915733, 6009265195668756], [5428379424224532, 5723393228883155, 5718925406197142, 6004800593417621], [5718787950462228, 5718856669676820, 5718856669676820, 5718856669676820], [5718787966977300, 5718856669676820, 5718856669676820, 5718856669676820], [5718789023941908, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718855578895636], [5718856669676820, 5718856669676820, 5718856669676820, 5718787950462228], [5718856669676820, 5718856669676820, 5718856669676820, 5714458639942932], [5718856669676820, 5718856669676820, 5718856669676820, 5437381675926804], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669938964], [5718856669676820, 5718856669676820, 5718856669676820, 5718856686454036], [5718856669676820, 5718856669938964, 5718856669676820, 5718856652637460], [5718856669676820, 5718856686454036, 5718856669676820, 5718856669938964], [5718856669676820, 5718857743418644, 5718856669676820, 5718856686454036], [5718856669676820, 5718925389153556, 5718856669676820, 5718856652637460], [5718856669676820, 5723254716187924, 5718856669676820, 5718856669938964], [5718856669676820, 6000331646387476, 5718856669676820, 5718856686454036], [5718856669676820, 5718856669676820, 5718856669676821, 5718856652637460], [5718856669676820, 5718856669676820, 5718856669676884, 5718855579157780], [5718856669676820, 5718856669676820, 5718856669680916, 5718787967239444], [5718856669676820, 5718856669676820, 5718856669938964, 5714458622903572], [5718856669676820, 5718856669676820, 5718856686454036, 5437381676188948], [5718856669676820, 5718856669676820, 5718857743418644, 5718856686716180], [5718856669676820, 5718856669676820, 5718925389153556, 5718856669414676], [5718856669676820, 5718856669676820, 5723254716187924, 5718856652899604], [5718856669676820, 5718856669676820, 6000331646387476, 5718856686716180], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669414677], [5718856669676820, 5718856669676820, 5718856669676820, 5718856652899668], [5718856669676820, 5718856669676820, 5718856669676820, 5718856686720276]])
def T8_l : List (List ℤ) := (unpackMatZChunks 36 [[5147040729093462, 6009196458882259, 5718857760466325, 6295209085850900], [4865564678641046, 6290671435592914, 5718926480209301, 6576684079342996], [5432913769092437, 6004798412375251, 5718856686720341, 6009336062375252], [6000331629610260, 5718856669676820, 5718856669676820, 5718856669676820], [5718856652899604, 5718856669676821, 5718856669676820, 5718856669676820], [5718856652899604, 5718856669676884, 5718856669676820, 5718856669676820], [5718856652899604, 5718856669680916, 5718856669676820, 5718856669676820], [5718856652899604, 5718856669676820, 5718856669676820, 5718856669676820], [5147109498897687, 6009196459144403, 5723255806977428, 6004869279606100], [5155835815740884, 6286204686382290, 6000401456915733, 6009265195668756], [5428448126924052, 5723393228883155, 5718925406197142, 6004800593417621], [5718856653161748, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669410516], [5718856669676820, 5718856669676820, 5718856669676820, 5718856652899668], [5718856669676820, 5718856669676820, 5718856669676820, 5718855595939092], [5718856669676820, 5718856669676820, 5718856669676820, 5718787950195924], [5718856669676820, 5718856669676820, 5718856669676820, 5714458623165780], [5718856669676820, 5718856669676820, 5718856669676820, 5437381692970260], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669672660], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676884], [5718856669676820, 5718856669938964, 5718856669676820, 5718856669680916], [5718856669676820, 5718856686454036, 5718856669676820, 5718856669672660], [5718856669676820, 5718857743418644, 5718856669676820, 5718856669676884], [5718856669676820, 5718925389153556, 5718856669676820, 5718856669680916], [5718856669676820, 5723254716187924, 5718856669676820, 5718856669672660], [5718856669676820, 6000331646387476, 5718856669676820, 5718856669410580], [5718856669676820, 5718856669676820, 5718856669676821, 5718856652903764], [5718856669676820, 5718856669676820, 5718856669676884, 5718855595934932], [5718856669676820, 5718856669676820, 5718856669680916, 5718787950195988], [5718856669676820, 5718856669676820, 5718856669938964, 5714458623169876], [5718856669676820, 5718856669676820, 5718856686454036, 5437381692966100], [5718856669676820, 5718856669676820, 5718857743418644, 5718856669672724], [5718856669676820, 5718856669676820, 5718925389153556, 5718856669680980], [5718856669676820, 5718856669676820, 5723254716187924, 5718856669676756], [5718856669676820, 5718856669676820, 6000331646387476, 5718856669672724], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669680981]])
def T12_l : List (List ℤ) := (unpackMatZChunks 36 [[8005845285684552, 4557497511806488, 5978268331197204, 4865214755951636], [7719972245427465, 4561964277794328, 5701328839955284, 5146623177184341], [8005845285684489, 4557497511806488, 5710056213496596, 4860818839888980], [6290603840455953, 5428516880209237, 5714457532376212, 5432844059747540], [6290604897420561, 5428516880209237, 5714457532376212, 5432844059747540], [6290672543155473, 5428516880209237, 5714457532376212, 5432844059747540], [6295001870189841, 5428516880209237, 5714457532376212, 5432844059747540], [6572078800389393, 5428516880209237, 5714457532376212, 5432844059747540], [6290603823678737, 5428516880209238, 5714457532376212, 5432844059747540], [6290603823678737, 5428516880209301, 5714457532376212, 5432844059747540], [6290603823678737, 5428516880213333, 5714457532376212, 5432844059747540], [6290603823678737, 5428516880209237, 5714457532376212, 5432844059747540], [5718856669676820, 5718856669676820, 5432914926978324, 5718856669676820], [5718856669676820, 5718856669676820, 5718925389153556, 5718856669676819], [5718856669676820, 5718856669676820, 5723254716187924, 5718856669676756], [5718856669676820, 5718856669676820, 5714389903688980, 5718856669672724], [5718856669676820, 5718856669676820, 5718925389153556, 5718856669414676], [5718856669676820, 5718856669676820, 5723254716187924, 5718856652899604], [5718856669676820, 5718856669676820, 5714389903688980, 5718855595934996], [5718856669676820, 5718856669676820, 5718925389153556, 5718787950200084], [5718856669676820, 5718856669676820, 5723254716187924, 5714458623165716], [5718856669676820, 5718856669676820, 5714389903688980, 5437381692966164], [5718856669676820, 5718856669676820, 5718925389153556, 5718856669676820], [5718856669676820, 5718856669676820, 5723254716187924, 5718856669676820], [5718856669676820, 5718856669938964, 5714389903688980, 5718856669676820], [5718856669676820, 5718856686454036, 5432983646455060, 5718856669676820], [5718856669676820, 5718857743418644, 5723323435664660, 5718856669676819], [5718856669676820, 5718925389153556, 5718787950200084, 5718856669676756], [5718856669676820, 5723254716187924, 5714458623165716, 5718856669672724], [5718856669676820, 6000331646387476, 5723323435664660, 5718856669414676], [5718856669676820, 5718856669676820, 5718787950200085, 5718856652899604], [5718856669676820, 5718856669676820, 5714458623165780, 5718855595934996], [5718856669676820, 5718856669676820, 5723323435668756, 5718787950200084], [5718856669676820, 5718856669676820, 5718787950462228, 5714458623165716], [5718856669676820, 5718856669676820, 5714458639942932, 5437381692966164], [5718856669676820, 5718856669676820, 5723324509406484, 5718856669676820]])
def T13_l : List (List ℤ) := (unpackMatZChunks 36 [[5718856669676821, 5718856669676820, 5723184922969364, 6004869279606100], [5718856669676884, 5718856669676820, 6000332720129300, 6009265195668756], [5718856669680916, 5718856669676820, 5718994108630292, 6004800593417621], [5718856669938964, 5718856669676820, 5718856669676820, 5718856669676820], [5718856686454036, 5718856669676820, 5718856669676820, 5718856669676820], [5718857743418644, 5718856669676820, 5718856669676820, 5718856669676820], [5718925389153556, 5718856669676820, 5718856669676820, 5718856669676820], [5723254716187924, 5718856669676820, 5718856669676820, 5718856669676820], [6000331646387476, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676821, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676884, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669680916, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5714388829947156, 5718856669676820], [5718856669676820, 5718856669676820, 5437382766707988, 5718856669676820], [5718856669676820, 5718856669676820, 5718925389153556, 5718856669676819], [5718856669676820, 5718856669676820, 5718786876458260, 5718856669676756], [5718856669676820, 5718856669676820, 5718857743418644, 5718856669672724], [5718856669676820, 5718856669676820, 5718925389153556, 5718856669414676], [5718856669676820, 5718856669676820, 5718786876458260, 5718856652899604], [5718856669676820, 5718856669676820, 5718857743418644, 5718855595934996], [5718856669676820, 5718856669676820, 5718925389153556, 5718787950200084], [5718856669676820, 5718856669676820, 5718786876458260, 5714458623165716], [5718856669676820, 5718856669676820, 5718857743418644, 5437381692966164], [5718856669676820, 5718856669676820, 5718925389153556, 5718856669676820], [5718856669676820, 5718856669676820, 5718786876458260, 5718856669676820], [5718856669676820, 5718856669938964, 5714389903688980, 5718856669676820], [5718856669676820, 5718856686454036, 5437451486184724, 5718856669676820], [5718856669676820, 5718857743418644, 5718855595934996, 5718856669676819], [5718856669676820, 5718925389153556, 5718787950200084, 5718856669676756], [5718856669676820, 5723254716187924, 5718926462895380, 5718856669672724], [5718856669676820, 6000331646387476, 5718855595934996, 5718856669414676], [5718856669676820, 5718856669676820, 5718787950200085, 5718856652899604], [5718856669676820, 5718856669676820, 5718926462895444, 5718855595934996], [5718856669676820, 5718856669676820, 5718855595939092, 5718787950200084], [5718856669676820, 5718856669676820, 5718787950462228, 5714458623165716], [5718856669676820, 5718856669676820, 5718926479672596, 5437381692966164]])
def T26_l : List (List ℤ) := (unpackMatZChunks 36 [[5718856669676821, 6009196459148564, 5718927553684884, 5718856669676820], [5718856669676884, 6286204686386452, 5718925406463253, 5718856669676820], [5718856669680916, 5723393228883220, 5718787967243670, 5718856669676820], [5718856669938964, 5718856669676820, 5718856669676820, 5718856669676820], [5718856686454036, 5718856669676820, 5718856669676820, 5718856669676820], [5718857743418644, 5718856669676820, 5718856669676820, 5718856669676820], [5718925389153556, 5718856669676820, 5718856669676820, 5718856669676820], [5723254716187924, 5718856669676820, 5718856669676820, 5718856669676820], [6000331646387476, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676821, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676884, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669680916, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669414676, 5723324509406484, 5718856669676820], [5718856669676820, 5718856652899604, 6000330572645652, 5718856669676820], [5718856669676820, 5718855595934996, 5718787950200084, 5718856669676821], [5718856669676820, 5718787950200084, 5718926462895380, 5718856669676884], [5718856669676820, 5714458623165716, 5718855595934996, 5718856669680916], [5718856669676820, 5437381692966164, 5718787950200084, 5718856669938964], [5718856669676820, 5718856669676820, 5718926462895379, 5718856686454036], [5718856669676820, 5718856669676820, 5718855595934932, 5718857743418644], [5718856669676820, 5718856669676820, 5718787950195988, 5718925389153556], [5718856669676820, 5718856669676820, 5718926462633236, 5723254716187924], [5718856669676820, 5718856669676820, 5718855579157780, 6000331646387476], [5718856669676820, 5718856669676820, 5718786876458260, 5718856669676820], [5718856669676820, 5718856669676820, 5718857743418644, 5718856669676820], [5718856669676820, 5718856669414676, 5718925389153556, 5718856669676820], [5718856669676820, 5718856652899604, 5718786876458260, 5718856669676820], [5718856669676820, 5718855595934996, 5718857743418644, 5718856669676820], [5718856669676820, 5718787950200084, 5718925389153556, 5718856669676820], [5718856669676820, 5714458623165716, 5718786876458260, 5718856669676820], [5718856669676820, 5437381692966164, 5718857743418644, 5718856669676820], [5718856669676820, 5718856669676820, 5718925389153555, 5718856669676820], [5718856669676820, 5718856669676820, 5718786876458196, 5718856669676820], [5718856669676820, 5718856669676820, 5718857743414548, 5718856669676820], [5718856669676820, 5718856669676820, 5718925388891412, 5718856669676820], [5718856669676820, 5718856669676820, 5718786859681044, 5718856669676820]])
def I36_l : List (List ℤ) := (unpackMatZChunks 36 [[5718856669676821, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676884, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669680916, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669938964, 5718856669676820, 5718856669676820, 5718856669676820], [5718856686454036, 5718856669676820, 5718856669676820, 5718856669676820], [5718857743418644, 5718856669676820, 5718856669676820, 5718856669676820], [5718925389153556, 5718856669676820, 5718856669676820, 5718856669676820], [5723254716187924, 5718856669676820, 5718856669676820, 5718856669676820], [6000331646387476, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676821, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676884, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669680916, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669938964, 5718856669676820, 5718856669676820], [5718856669676820, 5718856686454036, 5718856669676820, 5718856669676820], [5718856669676820, 5718857743418644, 5718856669676820, 5718856669676820], [5718856669676820, 5718925389153556, 5718856669676820, 5718856669676820], [5718856669676820, 5723254716187924, 5718856669676820, 5718856669676820], [5718856669676820, 6000331646387476, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676821, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676884, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669680916, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669938964, 5718856669676820], [5718856669676820, 5718856669676820, 5718856686454036, 5718856669676820], [5718856669676820, 5718856669676820, 5718857743418644, 5718856669676820], [5718856669676820, 5718856669676820, 5718925389153556, 5718856669676820], [5718856669676820, 5718856669676820, 5723254716187924, 5718856669676820], [5718856669676820, 5718856669676820, 6000331646387476, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676821], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676884], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669680916], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669938964], [5718856669676820, 5718856669676820, 5718856669676820, 5718856686454036], [5718856669676820, 5718856669676820, 5718856669676820, 5718857743418644], [5718856669676820, 5718856669676820, 5718856669676820, 5718925389153556], [5718856669676820, 5718856669676820, 5718856669676820, 5723254716187924], [5718856669676820, 5718856669676820, 5718856669676820, 6000331646387476]])
def I_T_l : List (List ℤ) := (unpackMatZChunks 36 [[5718856669680917, 5718856669660436, 5718856669676820, 5437381692966164], [5718856669676885, 5718856669660436, 5718856669676820, 6000331646387476], [5432914909951316, 5723323435648211, 5718925406197077, 6004799502898516], [5428448143963412, 5723393228879059, 5718925406197142, 6004800593417621], [5718856686716180, 5718856669672724, 5718856669676820, 5718856669676820], [5718857760195860, 5718856669672724, 5718856669676820, 5718856669676820], [5718926462895380, 5718856669672724, 5718856669676820, 5718856669676820], [5723323435664660, 5718856669672724, 5718856669676820, 5718856669676820], [6004729692898580, 5718856669672724, 5718856669676820, 5718856669676820], [6000331646387476, 5718856669672725, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669672789, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676884, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669938964, 5718856669676820, 5437381692966164], [5718856669676820, 5718856686716180, 5718856669676820, 6000331646387476], [5718856669676820, 5718857760195860, 5718856669676820, 5718856669676820], [5718856669676820, 5718926462895380, 5718856669676820, 5437381692966164], [5718856669676820, 5723323435664660, 5718856669676820, 6000331646387476], [5718856669676820, 6004729692898580, 5718856669676820, 5718856669676820], [5718856669676820, 6000331646387476, 5718856669676821, 5437381692966164], [5718856669676820, 5718856669676820, 5718856669676885, 6000331646387476], [5718856669676820, 5718856669676820, 5718856669680980, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669943060, 5437381692966164], [5718856669676820, 5718856669676820, 5718856686716180, 6000331646387476], [5718856669676820, 5718856669676820, 5718857760195860, 5718856669676820], [5718856669676820, 5718856669676820, 5718926462895380, 5437381692966164], [5718856669676820, 5718856669676820, 5723323435664660, 5718856669676820], [5718856669676820, 5718856669676820, 6004729692898580, 6000331646387476], [5718856669676820, 5718856669676820, 6000331646387476, 5437381692966165], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676885], [5718856669676820, 5718856669676820, 5718856669676820, 6000331646391636], [5718856669676820, 5718856669676820, 5718856669676820, 5437381693232404], [5718856669676820, 5718856669676820, 5718856669676820, 5718856686716180], [5718856669676820, 5718856669676820, 5718856669676820, 6000332736906516], [5718856669676820, 5718856669676820, 5718856669676820, 5437451486184724], [5718856669676820, 5718856669676820, 5718856669676820, 5723323435664660], [5718856669676820, 5718856669676820, 5718856669676820, 6286204669609236]])
def S3_l : List (List ℤ) := (unpackMatZChunks 36 [[5432914909951317, 5723323435647955, 5718925406197077, 5437451502966100], [5718856669680981, 5718856669660180, 5718856669676820, 6004729692898580], [4865497099765205, 6009265178342289, 5718995216725398, 6858159055791508], [4865427306804692, 6290741245584465, 6000470193436055, 6295209119409557], [5428448160740628, 5723393228878995, 5718925406197142, 6004800593417621], [5718857760458004, 5718856669672660, 5718856669676820, 5718856669676820], [5718926479672596, 5718856669672660, 5718856669676820, 5718856669676820], [5723324509406484, 5718856669672660, 5718856669676820, 5718856669676820], [6004798412375316, 5718856669672660, 5718856669676820, 5718856669676820], [6004729692898580, 5718856669672661, 5718856669676820, 5718856669676820], [6000331646387476, 5718856669672725, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676821, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669938964, 5718856669676820, 5151508669744404], [5718856669676820, 5718856686716180, 5718856669676820, 6004729692898580], [5718856669676820, 5718857760458004, 5718856669676820, 6000331646387476], [5718856669676820, 5718926479672596, 5718856669676820, 5151508669744404], [5718856669676820, 5723324509406484, 5718856669676820, 6004729692898580], [5718856669676820, 6004798412375316, 5718856669676820, 6000331646387476], [5718856669676820, 6004729692898580, 5718856669676821, 5151508669744404], [5718856669676820, 6000331646387476, 5718856669676885, 6004729692898580], [5718856669676820, 5718856669676820, 5718856669680981, 6000331646387476], [5718856669676820, 5718856669676820, 5718856669943124, 5151508669744404], [5718856669676820, 5718856669676820, 5718856686720276, 6004729692898580], [5718856669676820, 5718856669676820, 5718857760458004, 6000331646387476], [5718856669676820, 5718856669676820, 5718926479672596, 5151508669744404], [5718856669676820, 5718856669676820, 5723324509406484, 5437381692966164], [5718856669676820, 5718856669676820, 6004798412375316, 6286204669609236], [5718856669676820, 5718856669676820, 6004729692898580, 5432983646455061], [5718856669676820, 5718856669676820, 6000331646387476, 5437381692966229], [5718856669676820, 5718856669676820, 5718856669676820, 6286204669613397], [5718856669676820, 5718856669676820, 5718856669676820, 5432983646721364], [5718856669676820, 5718856669676820, 5718856669676820, 5437381710009620], [5718856669676820, 5718856669676820, 5718856669676820, 6286205760390420], [5718856669676820, 5718856669676820, 5718856669676820, 5433053456450836], [5718856669676820, 5718856669676820, 5718856669676820, 5441849532695828], [5718856669676820, 5718856669676820, 5718856669676820, 6572146412307732]])
def I_T3_l : List (List ℤ) := (unpackMatZChunks 36 [[5151438859490710, 6004798412371150, 5718926480205141, 6286274479871316], [5432914909947284, 5723323435664591, 5718925406197077, 6004868222375252], [5151507579229526, 6004729692894415, 5718857760466260, 6013664298882324], [5147109515937047, 6009196459144402, 5723255806977428, 6004869279606100], [5155835849295316, 6286204686382289, 6000401456915733, 6009265195668756], [5428449217443092, 5723393228883154, 5718925406197142, 6004800593417621], [5718925389415700, 5718856669676819, 5718856669676820, 5718856669676820], [5723254732965140, 5718856669676819, 5718856669676820, 5718856669676820], [6000332720129300, 5718856669676819, 5718856669676820, 5718856669676820], [5718925389153556, 5718856669676820, 5718856669676820, 5718856669676820], [5723254716187924, 5718856669676883, 5718856669676820, 5718856669676820], [6000331646387476, 5718856669680915, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669938964, 5718856669676820, 5432914926978324], [5718856669676820, 5718856686454036, 5718856669676820, 5718925389153556], [5718856669676820, 5718857743418644, 5718856669676820, 5723254716187924], [5718856669676820, 5718925389415700, 5718856669676820, 5714389903688980], [5718856669676820, 5723254732965140, 5718856669676820, 5718925389153556], [5718856669676820, 6000332720129300, 5718856669676820, 5723254716187924], [5718856669676820, 5718925389153556, 5718856669676821, 5714389903688980], [5718856669676820, 5723254716187924, 5718856669676884, 5718925389153556], [5718856669676820, 6000331646387476, 5718856669680916, 5723254716187924], [5718856669676820, 5718856669676820, 5718856669938965, 5714389903688980], [5718856669676820, 5718856669676820, 5718856686454100, 5718925389153556], [5718856669676820, 5718856669676820, 5718857743422740, 5723254716187924], [5718856669676820, 5718856669676820, 5718925389415700, 5714389903688980], [5718856669676820, 5718856669676820, 5723254732965140, 5432983646455060], [5718856669676820, 5718856669676820, 6000332720129300, 5723323435664660], [5718856669676820, 5718856669676820, 5718925389153556, 5718787950200085], [5718856669676820, 5718856669676820, 5723254716187924, 5714458623165780], [5718856669676820, 5718856669676820, 6000331646387476, 5723323435668756], [5718856669676820, 5718856669676820, 5718856669676820, 5718787950462229], [5718856669676820, 5718856669676820, 5718856669676820, 5714458639942996], [5718856669676820, 5718856669676820, 5718856669676820, 5723324509410580], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669938964], [5718856669676820, 5718856669676820, 5718856669676820, 5718856686454036], [5718856669676820, 5718856669676820, 5718856669676820, 6004799486117140]])
def I_T6_l : List (List ℤ) := (unpackMatZChunks 36 [[5151095262111125, 6004798412375250, 5718925406463318, 6290742319338836], [5428241985529173, 5723323435664595, 5718856686720405, 6004869296379220], [4865289867847062, 6290671435592914, 5718926480209301, 6576684096120148], [5718787950462228, 5718856669676884, 5718856669676820, 5718856669676820], [5718787966977300, 5718856669680916, 5718856669676820, 5718856669676820], [5718789023941908, 5718856669676820, 5718856669676820, 5718856669676820], [5147109515674903, 6009196459144403, 5723255806977428, 6004869279606100], [5160165159552468, 6286204686382290, 6000401456915733, 6009265195668756], [5709854400935188, 5723393228883155, 5718925406197142, 6004800593417621], [5718787950462228, 5718856669676821, 5718856669676820, 5718856669676820], [5718787966977300, 5718856669676884, 5718856669676820, 5718856669676820], [5718789023941908, 5718856669680916, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669938964, 5718856669676820, 5718855578895636], [5718856669676820, 5718856686454036, 5718856669676820, 5718787950462228], [5718856669676820, 5718857743418644, 5718856669676820, 5714458639942932], [5718856669676820, 5718925389153556, 5718856669676820, 5437381675926804], [5718856669676820, 5723254716187924, 5718856669676820, 5718856669938964], [5718856669676820, 6000331646387476, 5718856669676820, 5718856686454036], [5718856669676820, 5718856669938964, 5718856669676821, 5718856652637460], [5718856669676820, 5718856686454036, 5718856669676884, 5718856669938964], [5718856669676820, 5718857743418644, 5718856669680916, 5718856686454036], [5718856669676820, 5718925389153556, 5718856669938964, 5718856652637460], [5718856669676820, 5723254716187924, 5718856686454036, 5718856669938964], [5718856669676820, 6000331646387476, 5718857743418644, 5718856686454036], [5718856669676820, 5718856669676820, 5718925389153557, 5718856652637460], [5718856669676820, 5718856669676820, 5723254716187988, 5718855579157780], [5718856669676820, 5718856669676820, 6000331646391572, 5718787967239444], [5718856669676820, 5718856669676820, 5718856669938964, 5714458622903573], [5718856669676820, 5718856669676820, 5718856686454036, 5437381676189012], [5718856669676820, 5718856669676820, 5718857743418644, 5718856686720276], [5718856669676820, 5718856669676820, 5718925389153556, 5718856669676820], [5718856669676820, 5718856669676820, 5723254716187924, 5718856669676820], [5718856669676820, 5718856669676820, 6000331646387476, 5718857760458004], [5718856669676820, 5718856669676820, 5718856669676820, 5718925388891413], [5718856669676820, 5718856669676820, 5718856669676820, 5723254699410772], [5718856669676820, 5718856669676820, 5718856669676820, 6000331663430932]])
def S6_part_l : List (List ℤ) := (unpackMatZChunks 36 [[4297734617400919, 6576681897768011, 5718995234035160, 7148639522227603], [4570484351276503, 6018129990857805, 5718926514030167, 6867233265255893], [4016464709117465, 6862417482032268, 5718927571264981, 7438979328738772], [5151438842709271, 6009196459144466, 5723255806977428, 6004869279606100], [5437242106267092, 6286204686386385, 6000401456915733, 6009265195668756], [5428380497704212, 5723393228883155, 5718925406197142, 6004800593417621], [5147109515674903, 6009196459144466, 5723255806977428, 6004869279606100], [5160165176067540, 6286204686386385, 6000401456915733, 6009265195668756], [5709855474414868, 5723393228883154, 5718925406197142, 6004800593417621], [5147109515674903, 6009196459144403, 5723255806977428, 6004869279606100], [5160165176067540, 6286204686382353, 6000401456915733, 6009265195668756], [5709855474414868, 5723393228887250, 5718925406197142, 6004800593417621], [5718856669676820, 5718856669938964, 5718856669676820, 5432913836192979], [5718856669676820, 5718856686454036, 5718856669676820, 5718856669676821], [5718856669676820, 5718857743418644, 5718856669676820, 5718856669676884], [5718856669676820, 5718925389415700, 5718856669676820, 5432913836197075], [5718856669676820, 5723254732965140, 5718856669676820, 5718856669938965], [5718856669676820, 6000332720129300, 5718856669676820, 5718856686454100], [5718856669676820, 5718925389415700, 5718856669676821, 5432914909938899], [5718856669676820, 5723254732965140, 5718856669676884, 5718925389415701], [5718856669676820, 6000332720129300, 5718856669680916, 5723254732965204], [5718856669676820, 5718925389415700, 5718856669938965, 5714389886649555], [5718856669676820, 5723254732965140, 5718856686454100, 5718925389415701], [5718856669676820, 6000332720129300, 5718857743422740, 5723254732965204], [5718856669676820, 5718925389153556, 5718925389415701, 5714389886649555], [5718856669676820, 5723254716187924, 5723254732965204, 5432982555931860], [5718856669676820, 6000331646387476, 6000332720133396, 5723254732965205], [5718856669676820, 5718856669676820, 5718925389415701, 5714389886649620], [5718856669676820, 5718856669676820, 5723254732965204, 5432982555936020], [5718856669676820, 5718856669676820, 6000332720133396, 5723254733231445], [5718856669676820, 5718856669676820, 5718925389415700, 5714389903688980], [5718856669676820, 5718856669676820, 5723254732965140, 5432983646455060], [5718856669676820, 5718856669676820, 6000332720129300, 5723324526450005], [5718856669676820, 5718856669676820, 5718925389153556, 5718856669676820], [5718856669676820, 5718856669676820, 5723254716187924, 5718856669676820], [5718856669676820, 5718856669676820, 6000331646387476, 6004799503160661]])
def S12_l : List (List ℤ) := (unpackMatZChunks 36 [[3431868053669088, 5736444493628432, 4025333885011472, 7711660258194639], [3717741093926175, 5731977727640592, 4878554908161488, 7997671811421521], [3431868053669151, 5736444493628432, 5155631838365200, 8859897284638098], [5147109498897687, 6009196459144403, 5723255806977428, 6004869279606100], [5147108441933079, 6009196459144403, 5723255806977428, 6004869279606100], [5147040796198167, 6009196459144403, 5723255806977428, 6004869279606100], [5142711469163799, 6009196459144403, 5723255806977428, 6004869279606100], [4865634538964247, 6009196459144403, 5723255806977428, 6004869279606100], [5147109515674903, 6009196459144402, 5723255806977428, 6004869279606100], [5147109515674903, 6009196459144339, 5723255806977428, 6004869279606100], [5147109515674903, 6009196459140307, 5723255806977428, 6004869279606100], [5147109515674903, 6009196459144403, 5723255806977428, 6004869279606100], [5718856669676820, 5718856669938964, 5151508669744404, 4861028169225297], [5718856669676820, 5718856686716180, 6004729692898580, 5718856669676821], [5718856669676820, 5718857760458004, 6000331646387476, 5718856669676885], [5718856669676820, 5718926479934740, 5151508669744404, 4861028169229458], [5718856669676820, 5723324526445844, 6004729692898580, 5718856669943125], [5718856669676820, 6004799503156500, 6000331646387476, 5718856686720341], [5718856669676820, 6004799503156500, 5151508669744405, 4861029260010642], [5718856669676820, 6004799503156500, 6004729692898645, 5718926479938901], [5718856669676820, 6004799503156500, 6000331646391637, 5723324526450005], [5718856669676820, 6004799503156500, 5151508670010709, 5146971002709138], [5718856669676820, 6004799503156500, 6004729709942101, 6004799503160661], [5718856669676820, 6004799503156500, 6000332737172821, 6004799503160661], [5718856669676820, 6004799502894356, 5151578480006485, 5146971002709138], [5718856669676820, 6004799486117140, 5441849549739349, 5146971002709138], [5718856669676820, 6004798412375316, 6572147503093077, 6004799503160662], [5718856669676820, 6004729692898580, 5718926479938901, 5146971002709204], [5718856669676820, 6000331646387476, 5723324526450005, 5146971002713364], [5718856669676820, 5718856669676820, 6572147503093077, 6004799503431127], [5718856669676820, 5718856669676820, 5718926479938900, 5146971020018964], [5718856669676820, 5718856669676820, 5723324526449940, 5146972110538004], [5718856669676820, 5718856669676820, 6572147503088916, 6004870404208087], [5718856669676820, 5718856669676820, 5718926479672596, 5151508669744404], [5718856669676820, 5718856669676820, 5723324509406484, 5437381692966164], [5718856669676820, 5718856669676820, 6572146412307732, 6576685170128343]])
def TS12_l : List (List ℤ) := (unpackMatZChunks 36 [[5718856669676819, 4575085335758100, 4284745546531856, 6858018344469455], [5718856669676756, 4575085335758100, 4861027078439952, 7425438318929042], [5718856669672724, 4575085335758100, 5146831382184976, 8001859454850258], [5718856669414676, 5718856669676820, 5718856669676820, 5718856669676820], [5718856652899604, 5718856669676820, 5718856669676820, 5718856669676820], [5718855595934996, 5718856669676820, 5718856669676820, 5718856669676820], [5718787950200084, 5718856669676820, 5718856669676820, 5718856669676820], [5714458623165716, 5718856669676820, 5718856669676820, 5718856669676820], [5437381692966164, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676819, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676756, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669672724, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 4865566927045908, 4861028169225297], [5718856669676820, 5718856669938964, 6004798412375316, 5718856669676820], [5718856669676820, 5718856686716180, 6004729692898580, 5718856669676821], [5718856669676820, 5718857760458004, 5147041903756564, 4861028169225362], [5718856669676820, 5718926479934740, 6004798412375316, 5718856669680981], [5718856669676820, 5723324526445844, 6004729692898580, 5718856669943125], [5718856669676820, 6004799503156500, 5147041903756564, 4861028186268818], [5718856669676820, 6004799503156500, 6004798412375317, 5718857760462165], [5718856669676820, 6004799503156500, 6004729692898645, 5718926479938901], [5718856669676820, 6004799503156500, 5147041903760725, 4865496025998482], [5718856669676820, 6004799503156500, 6004798412641621, 6004799503160661], [5718856669676820, 6004799503156500, 6004729709942101, 6004799503160661], [5718856669676820, 6004799503156500, 5147042994541909, 5146971002709138], [5718856669676820, 6004799502894356, 5151578480006485, 5146971002709138], [5718856669676820, 6004799486117140, 6295139292370261, 6004799503160661], [5718856669676820, 6004798412375316, 5718857760462165, 5146971002709139], [5718856669676820, 6004729692898580, 5718926479938901, 5146971002709204], [5718856669676820, 6000331646387476, 6576614269080917, 6004799503164887], [5718856669676820, 5718856669676820, 5718857760462165, 5146971002979604], [5718856669676820, 5718856669676820, 5718926479938900, 5146971020018964], [5718856669676820, 5718856669676820, 6576614269080852, 6004800610989527], [5718856669676820, 5718856669676820, 5718857760458004, 5147041903756564], [5718856669676820, 5718856669676820, 5718926479672596, 5151508669744404], [5718856669676820, 5718856669676820, 6576614252037396, 6295210193417687]])
def S13_l : List (List ℤ) := (unpackMatZChunks 36 [[5718856669676820, 4575085335758100, 4284745546531856, 6858018344469455], [5718856669676820, 4575085335758100, 4861027078439952, 7425438318929042], [5718856669676820, 4575085335758100, 5146831382184976, 8001859454850258], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669938964, 4865566927045908, 4861028169225297], [5718856669676820, 5718856686716180, 6004798412375316, 5718856669676820], [5718856669676820, 5718857760458004, 6004729692898580, 5718856669676821], [5718856669676820, 5718926479934740, 5147041903756564, 4861028169225362], [5718856669676820, 5723324526445844, 6004798412375316, 5718856669680981], [5718856669676820, 6004799503156500, 6004729692898580, 5718856669943125], [5718856669676820, 6004799503156500, 5147041903756565, 4861028186268818], [5718856669676820, 6004799503156500, 6004798412375381, 5718857760462165], [5718856669676820, 6004799503156500, 6004729692902741, 5718926479938901], [5718856669676820, 6004799503156500, 5147041904022869, 4865496025998482], [5718856669676820, 6004799503156500, 6004798429418837, 6004799503160661], [5718856669676820, 6004799503156500, 6004730783683925, 6004799503160661], [5718856669676820, 6004799503156500, 5147111714018645, 5146971002709138], [5718856669676820, 6004799502894356, 5155976526517589, 5146971002709138], [5718856669676820, 6004799486117140, 6576614269080917, 6004799503160661], [5718856669676820, 6004798412375316, 5718857760462165, 5146971002709140], [5718856669676820, 6004729692898580, 5718926479938901, 5146971002709268], [5718856669676820, 6000331646387476, 6576614269080917, 6004799503168983], [5718856669676820, 5718856669676820, 5718857760462165, 5146971003241748], [5718856669676820, 5718856669676820, 5718926479938900, 5146971036796180], [5718856669676820, 5718856669676820, 6576614269080852, 6004801684731351], [5718856669676820, 5718856669676820, 5718857760458004, 5147110623233300], [5718856669676820, 5718856669676820, 5718926479672596, 5155906716255508], [5718856669676820, 5718856669676820, 6576614252037396, 6576685170128343]])
def I_T13_l : List (List ℤ) := (unpackMatZChunks 36 [[5718856669676822, 5718856669676820, 5723184922969364, 6004869279606100], [5718856669676948, 5718856669676820, 6000332720129300, 6009265195668756], [5718856669685012, 5718856669676820, 5718994108630292, 6004800593417621], [5718856670201108, 5718856669676820, 5718856669676820, 5718856669676820], [5718856703231252, 5718856669676820, 5718856669676820, 5718856669676820], [5718858817160468, 5718856669676820, 5718856669676820, 5718856669676820], [5718994108630292, 5718856669676820, 5718856669676820, 5718856669676820], [5727652762699028, 5718856669676820, 5718856669676820, 5718856669676820], [6281806623098132, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676822, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676948, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669685012, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669938964, 5714388829947156, 5718856669676820], [5718856669676820, 5718856686454036, 5437382766707988, 5718856669676820], [5718856669676820, 5718857743418644, 5718925389153556, 5718856669676819], [5718856669676820, 5718925389153556, 5718786876458260, 5718856669676756], [5718856669676820, 5723254716187924, 5718857743418644, 5718856669672724], [5718856669676820, 6000331646387476, 5718925389153556, 5718856669414676], [5718856669676820, 5718856669676820, 5718786876458261, 5718856652899604], [5718856669676820, 5718856669676820, 5718857743418708, 5718855595934996], [5718856669676820, 5718856669676820, 5718925389157652, 5718787950200084], [5718856669676820, 5718856669676820, 5718786876720404, 5714458623165716], [5718856669676820, 5718856669676820, 5718857760195860, 5437381692966164], [5718856669676820, 5718856669676820, 5718926462895380, 5718856669676820], [5718856669676820, 5718856669676820, 5718855595934996, 5718856669676820], [5718856669676820, 5718856669938964, 5718787950200084, 5718856669676820], [5718856669676820, 5718856686454036, 5718926462895380, 5718856669676820], [5718856669676820, 5718857743418644, 5718855595934996, 5718856669676820], [5718856669676820, 5718925389153556, 5718787950200084, 5718856669676820], [5718856669676820, 5723254716187924, 5718926462895380, 5718856669676820], [5718856669676820, 6000331646387476, 5718855595934996, 5718856669676820], [5718856669676820, 5718856669676820, 5718787950200085, 5718856669676820], [5718856669676820, 5718856669676820, 5718926462895444, 5718856669676820], [5718856669676820, 5718856669676820, 5718855595939092, 5718856669676820], [5718856669676820, 5718856669676820, 5718787950462228, 5718856669676820], [5718856669676820, 5718856669676820, 5718926479672596, 5718856669676820]])
def I_T13_T26_l : List (List ℤ) := (unpackMatZChunks 36 [[5718856669676823, 6009196459148564, 5723255806977428, 6004869279606100], [5718856669677012, 6286204686386452, 6000401456915733, 6009265195668756], [5718856669689108, 5723393228883220, 5718925406197142, 6004800593417621], [5718856670463252, 5718856669676820, 5718856669676820, 5718856669676820], [5718856720008468, 5718856669676820, 5718856669676820, 5718856669676820], [5718859890902292, 5718856669676820, 5718856669676820, 5718856669676820], [5719062828107028, 5718856669676820, 5718856669676820, 5718856669676820], [5732050809210132, 5718856669676820, 5718856669676820, 5718856669676820], [6563281599808788, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676823, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669677012, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669689108, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820]])
def Z36_l : List (List ℤ) := (unpackMatZChunks 36 [[5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820], [5718856669676820, 5718856669676820, 5718856669676820, 5718856669676820]])

def T_sp : List (List (ℕ × ℤ)) := [[(2, 1), (11, -4), (35, -1)], [(0, 1), (11, -4), (35, 1)], [(1, 1), (2, 2), (3, -1), (4, -1), (6, -1), (7, -1), (8, -1), (9, -1), (10, -1), (11, -4), (15, 1), (16, 1), (18, 1), (19, 1), (20, 1), (21, 1), (22, 1), (24, 1), (28, 1), (29, 1), (31, 1), (32, 1), (33, 1), (34, 1), (35, 1)], [(2, 3), (3, -2), (4, -1), (6, -2), (7, -2), (8, -1), (9, -1), (10, -1), (11, -1), (14, 1), (15, 2), (16, 1), (18, 2), (19, 2), (20, 1), (21, 1), (22, 1), (24, 1), (27, 1), (28, 2), (29, 1), (31, 2), (32, 2), (33, 1), (34, 1), (35, 1)], [(3, 1), (11, -1)], [(4, 1), (11, -1)], [(5, 1), (11, -1)], [(6, 1), (11, -1)], [(7, 1), (11, -1)], [(8, 1), (11, -1)], [(9, 1), (11, -1)], [(10, 1), (11, -1)], [(35, -1)], [(12, 1), (35, 1)], [(13, 1)], [(14, 1), (35, -1)], [(15, 1), (35, 1)], [(16, 1)], [(17, 1), (35, -1)], [(18, 1), (35, 1)], [(19, 1)], [(20, 1), (35, -1)], [(21, 1), (35, 1)], [(22, 1)], [(23, 1), (35, -1)], [(24, 1)], [(25, 1), (35, 1)], [(26, 1), (35, -1)], [(27, 1)], [(28, 1), (35, 1)], [(29, 1), (35, -1)], [(30, 1)], [(31, 1), (35, 1)], [(32, 1), (35, -1)], [(33, 1)], [(34, 1), (35, 1)]]
def T2_sp : List (List (ℕ × ℤ)) := [[(1, 1), (2, 2), (3, -1), (4, -1), (6, -1), (7, -1), (8, -1), (9, -1), (10, -5), (15, 1), (16, 1), (18, 1), (19, 1), (20, 1), (21, 1), (22, 1), (24, 1), (28, 1), (29, 1), (31, 1), (32, 1), (33, 1)], [(2, 1), (10, -4), (34, 1)], [(0, 1), (1, 2), (2, 1), (3, -1), (4, -1), (5, -1), (6, -1), (7, -1), (8, -2), (9, -2), (10, -5), (11, -1), (15, 1), (16, 1), (17, 1), (18, 1), (19, 1), (20, 2), (21, 2), (22, 1), (23, 1), (24, 1), (28, 1), (29, 1), (30, 1), (31, 1), (32, 1), (33, 2), (34, 2), (35, 3)], [(1, 3), (4, -1), (5, -2), (6, -1), (8, -2), (9, -2), (10, -2), (11, -1), (13, 1), (16, 1), (17, 2), (18, 1), (20, 2), (21, 2), (22, 1), (23, 1), (24, 1), (26, 1), (29, 1), (30, 2), (31, 1), (33, 2), (34, 2), (35, 1)], [(2, 3), (3, -2), (4, -1), (6, -2), (7, -2), (8, -1), (9, -1), (10, -2), (14, 1), (15, 2), (16, 1), (18, 2), (19, 2), (20, 1), (21, 1), (22, 1), (24, 1), (27, 1), (28, 2), (29, 1), (31, 2), (32, 2), (33, 1), (34, 1), (35, 1)], [(3, 1), (10, -1)], [(4, 1), (10, -1)], [(5, 1), (10, -1)], [(6, 1), (10, -1)], [(7, 1), (10, -1)], [(8, 1), (10, -1)], [(9, 1), (10, -1)], [(34, -1), (35, -1)], [(34, 1)], [(12, 1), (35, 1)], [(13, 1), (34, -1), (35, -1)], [(14, 1), (34, 1)], [(15, 1), (35, 1)], [(16, 1), (34, -1), (35, -1)], [(17, 1), (34, 1)], [(18, 1), (35, 1)], [(19, 1), (34, -1), (35, -1)], [(20, 1), (34, 1)], [(21, 1), (35, 1)], [(22, 1), (34, -1), (35, -1)], [(23, 1), (35, -1)], [(24, 1), (34, 1), (35, 1)], [(25, 1), (34, -1)], [(26, 1), (35, -1)], [(27, 1), (34, 1), (35, 1)], [(28, 1), (34, -1)], [(29, 1), (35, -1)], [(30, 1), (34, 1), (35, 1)], [(31, 1), (34, -1)], [(32, 1), (35, -1)], [(33, 1), (34, 1), (35, 1)]]
def T4_sp : List (List (ℕ × ℤ)) := [[(0, 2), (1, 1), (4, -1), (5, -1), (7, -1), (8, -6), (9, -1), (10, -1), (11, -1), (16, 1), (17, 1), (19, 1), (20, 2), (21, 1), (22, 1), (23, 1), (29, 1), (30, 1), (33, 1), (34, 2), (35, 1)], [(0, 1), (1, 2), (2, 1), (3, -1), (4, -1), (5, -1), (6, -1), (7, -1), (8, -6), (9, -2), (10, -1), (11, -1), (15, 1), (16, 1), (17, 1), (18, 1), (19, 1), (20, 2), (21, 2), (22, 1), (23, 1), (24, 1), (28, 1), (29, 1), (30, 1), (31, 1), (32, 2), (33, 2), (34, 2), (35, 2)], [(0, 1), (2, 2), (3, -1), (4, -1), (6, -1), (7, -2), (8, -5), (9, -1), (10, -1), (15, 1), (16, 1), (18, 1), (19, 2), (20, 1), (21, 1), (22, 1), (28, 1), (29, 1), (31, 1), (32, 2), (33, 3), (34, 1), (35, 1)], [(8, -1)], [(0, 3), (3, -1), (4, -2), (5, -1), (7, -2), (8, -3), (9, -1), (10, -1), (11, -1), (12, 1), (15, 1), (16, 2), (17, 1), (19, 2), (20, 2), (21, 1), (22, 1), (23, 1), (25, 1), (28, 1), (29, 2), (30, 1), (32, 2), (33, 2), (34, 1), (35, 1)], [(1, 3), (4, -1), (5, -2), (6, -1), (8, -3), (9, -2), (10, -1), (11, -1), (13, 1), (16, 1), (17, 2), (18, 1), (20, 2), (21, 2), (22, 1), (23, 1), (24, 1), (26, 1), (29, 1), (30, 2), (31, 1), (33, 2), (34, 2), (35, 1)], [(2, 3), (3, -2), (4, -1), (6, -2), (7, -2), (8, -2), (9, -1), (10, -1), (14, 1), (15, 2), (16, 1), (18, 2), (19, 2), (20, 1), (21, 1), (22, 1), (24, 1), (27, 1), (28, 2), (29, 1), (31, 2), (32, 2), (33, 1), (34, 1), (35, 1)], [(3, 1), (8, -1)], [(4, 1), (8, -1)], [(5, 1), (8, -1)], [(6, 1), (8, -1)], [(7, 1), (8, -1)], [(32, -1), (33, -1), (34, -1)], [(32, 1), (35, -1)], [(33, 1)], [(32, -1), (33, -1)], [(12, 1), (32, 1)], [(13, 1), (33, 1)], [(14, 1), (32, -1), (33, -1)], [(15, 1), (32, 1)], [(16, 1), (33, 1)], [(17, 1), (32, -1), (33, -1)], [(18, 1), (32, 1)], [(19, 1), (33, 1)], [(20, 1), (32, -1), (33, -1)], [(21, 1), (33, -1), (34, -1)], [(22, 1), (32, 1), (33, 1), (35, -1)], [(23, 1), (32, -1)], [(24, 1), (33, -1)], [(25, 1), (32, 1), (33, 1)], [(26, 1), (32, -1)], [(27, 1), (33, -1)], [(28, 1), (32, 1), (33, 1)], [(29, 1), (32, -1)], [(30, 1), (33, -1)], [(31, 1), (32, 1), (33, 1)]]
def T13_sp : List (List (ℕ × ℤ)) := [[(0, 1), (23, -1), (24, -1), (25, 1), (28, 1), (29, 2), (30, 1), (32, 2), (33, 2), (34, 1), (35, 1)], [(1, 1), (23, 1), (26, 1), (29, 1), (30, 2), (31, 1), (33, 2), (34, 2), (35, 1)], [(2, 1), (24, 2), (27, 1), (28, 2), (29, 1), (31, 2), (32, 2), (33, 1), (34, 1), (35, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8, 1)], [(9, 1)], [(10, 1)], [(11, 1)], [(23, -1), (24, -1), (25, -1)], [(23, 1), (26, -1)], [(24, 1), (27, -1)], [(23, -1), (24, -1), (28, -1)], [(23, 1), (29, -1)], [(24, 1), (30, -1)], [(23, -1), (24, -1), (31, -1)], [(23, 1), (32, -1)], [(24, 1), (33, -1)], [(23, -1), (24, -1), (34, -1)], [(23, 1), (35, -1)], [(24, 1)], [(23, -1), (24, -1)], [(12, 1), (24, -1), (25, -1)], [(13, 1), (23, 1), (24, 1), (26, -1)], [(14, 1), (23, -1), (27, -1)], [(15, 1), (24, -1), (28, -1)], [(16, 1), (23, 1), (24, 1), (29, -1)], [(17, 1), (23, -1), (30, -1)], [(18, 1), (24, -1), (31, -1)], [(19, 1), (23, 1), (24, 1), (32, -1)], [(20, 1), (23, -1), (33, -1)], [(21, 1), (24, -1), (34, -1)], [(22, 1), (23, 1), (24, 1), (35, -1)]]
def I_T3_sp : List (List (ℕ × ℤ)) := [[(0, 2), (1, 2), (2, 1), (3, -1), (4, -1), (5, -1), (6, -1), (7, -1), (8, -2), (9, -6), (10, -1), (11, -1), (15, 1), (16, 1), (17, 1), (18, 1), (19, 1), (20, 2), (21, 2), (22, 1), (23, 1), (24, 1), (28, 1), (29, 1), (30, 1), (31, 1), (32, 1), (33, 1), (34, 1), (35, 2)], [(1, 2), (2, 2), (3, -1), (4, -1), (6, -1), (7, -1), (8, -1), (9, -5), (10, -1), (15, 1), (16, 1), (18, 1), (19, 1), (20, 1), (21, 1), (22, 1), (24, 1), (28, 1), (29, 1), (31, 1), (32, 1), (33, 2), (34, 1), (35, 1)], [(0, 2), (1, 1), (2, 1), (4, -1), (5, -1), (7, -1), (8, -2), (9, -5), (10, -1), (11, -1), (16, 1), (17, 1), (19, 1), (20, 2), (21, 1), (22, 1), (23, 1), (29, 1), (30, 1), (32, 1), (33, 2), (34, 3), (35, 1)], [(0, 3), (4, -2), (5, -1), (7, -2), (8, -2), (9, -2), (10, -1), (11, -1), (12, 1), (15, 1), (16, 2), (17, 1), (19, 2), (20, 2), (21, 1), (22, 1), (23, 1), (25, 1), (28, 1), (29, 2), (30, 1), (32, 2), (33, 2), (34, 1), (35, 1)], [(1, 3), (5, -2), (6, -1), (8, -2), (9, -3), (10, -1), (11, -1), (13, 1), (16, 1), (17, 2), (18, 1), (20, 2), (21, 2), (22, 1), (23, 1), (24, 1), (26, 1), (29, 1), (30, 2), (31, 1), (33, 2), (34, 2), (35, 1)], [(2, 3), (3, -2), (4, -1), (5, 1), (6, -2), (7, -2), (8, -1), (9, -2), (10, -1), (14, 1), (15, 2), (16, 1), (18, 2), (19, 2), (20, 1), (21, 1), (22, 1), (24, 1), (27, 1), (28, 2), (29, 1), (31, 2), (32, 2), (33, 1), (34, 1), (35, 1)], [(3, 1), (6, 1), (9, -1)], [(4, 1), (7, 1), (9, -1)], [(5, 1), (8, 1), (9, -1)], [(6, 1)], [(7, 1), (9, -1), (10, 1)], [(8, 1), (9, -1), (11, 1)], [(12, 1), (33, -1), (34, -1), (35, -1)], [(13, 1), (33, 1)], [(14, 1), (34, 1)], [(12, 1), (15, 1), (33, -1), (34, -1)], [(13, 1), (16, 1), (33, 1)], [(14, 1), (17, 1), (34, 1)], [(15, 1), (18, 1), (33, -1), (34, -1)], [(16, 1), (19, 1), (33, 1)], [(17, 1), (20, 1), (34, 1)], [(18, 1), (21, 1), (33, -1), (34, -1)], [(19, 1), (22, 1), (33, 1)], [(20, 1), (23, 1), (34, 1)], [(21, 1), (24, 1), (33, -1), (34, -1)], [(22, 1), (25, 1), (34, -1), (35, -1)], [(23, 1), (26, 1), (33, 1), (34, 1)], [(24, 1), (27, 1), (33, -1)], [(25, 1), (28, 1), (34, -1)], [(26, 1), (29, 1), (33, 1), (34, 1)], [(27, 1), (30, 1), (33, -1)], [(28, 1), (31, 1), (34, -1)], [(29, 1), (32, 1), (33, 1), (34, 1)], [(30, 1)], [(31, 1)], [(32, 1), (33, 1), (34, 1), (35, 1)]]
def S3_sp : List (List (ℕ × ℤ)) := [[(0, 1), (1, 1), (2, 3), (3, -1), (4, -1), (6, -1), (7, -1), (8, -1), (9, -1), (10, -5), (11, -4), (15, 1), (16, 1), (18, 1), (19, 1), (20, 1), (21, 1), (22, 1), (24, 1), (28, 1), (29, 1), (31, 1), (32, 1), (33, 1), (35, -1)], [(0, 1), (1, 1), (2, 1), (10, -4), (11, -4), (34, 1), (35, 1)], [(0, 1), (1, 3), (2, 4), (3, -2), (4, -2), (5, -1), (6, -2), (7, -2), (8, -3), (9, -3), (10, -6), (11, -5), (15, 2), (16, 2), (17, 1), (18, 2), (19, 2), (20, 3), (21, 3), (22, 2), (23, 1), (24, 2), (28, 2), (29, 2), (30, 1), (31, 2), (32, 2), (33, 3), (34, 3), (35, 4)], [(1, 3), (2, 3), (3, -1), (4, -2), (5, -2), (6, -3), (7, -2), (8, -3), (9, -3), (10, -3), (11, -2), (13, 1), (14, 1), (15, 2), (16, 2), (17, 2), (18, 3), (19, 2), (20, 3), (21, 3), (22, 2), (23, 1), (24, 2), (26, 1), (27, 1), (28, 2), (29, 2), (30, 2), (31, 3), (32, 2), (33, 3), (34, 3), (35, 2)], [(2, 3), (3, -1), (6, -2), (7, -2), (8, -1), (9, -1), (10, -2), (11, -1), (14, 1), (15, 2), (16, 1), (18, 2), (19, 2), (20, 1), (21, 1), (22, 1), (24, 1), (27, 1), (28, 2), (29, 1), (31, 2), (32, 2), (33, 1), (34, 1), (35, 1)], [(3, 1), (4, 1), (5, 1), (10, -1), (11, -1)], [(4, 1), (5, 1), (6, 1), (10, -1), (11, -1)], [(5, 1), (6, 1), (7, 1), (10, -1), (11, -1)], [(6, 1), (7, 1), (8, 1), (10, -1), (11, -1)], [(7, 1), (8, 1), (9, 1), (10, -1), (11, -1)], [(8, 1), (9, 1), (11, -1)], [(9, 1)], [(12, 1), (34, -1), (35, -2)], [(12, 1), (13, 1), (34, 1), (35, 1)], [(12, 1), (13, 1), (14, 1), (35, 1)], [(13, 1), (14, 1), (15, 1), (34, -1), (35, -2)], [(14, 1), (15, 1), (16, 1), (34, 1), (35, 1)], [(15, 1), (16, 1), (17, 1), (35, 1)], [(16, 1), (17, 1), (18, 1), (34, -1), (35, -2)], [(17, 1), (18, 1), (19, 1), (34, 1), (35, 1)], [(18, 1), (19, 1), (20, 1), (35, 1)], [(19, 1), (20, 1), (21, 1), (34, -1), (35, -2)], [(20, 1), (21, 1), (22, 1), (34, 1), (35, 1)], [(21, 1), (22, 1), (23, 1), (35, 1)], [(22, 1), (23, 1), (24, 1), (34, -1), (35, -2)], [(23, 1), (24, 1), (25, 1), (35, -1)], [(24, 1), (25, 1), (26, 1), (34, 1), (35, 2)], [(25, 1), (26, 1), (27, 1), (34, -1), (35, -1)], [(26, 1), (27, 1), (28, 1), (35, -1)], [(27, 1), (28, 1), (29, 1), (34, 1), (35, 2)], [(28, 1), (29, 1), (30, 1), (34, -1), (35, -1)], [(29, 1), (30, 1), (31, 1), (35, -1)], [(30, 1), (31, 1), (32, 1), (34, 1), (35, 2)], [(31, 1), (32, 1), (33, 1), (34, -1), (35, -1)], [(32, 1), (33, 1), (34, 1), (35, -1)], [(33, 1), (34, 2), (35, 3)]]
def I_T13_T26_sp : List (List (ℕ × ℤ)) := [[(0, 3), (12, 1), (15, 1), (16, 2), (17, 1), (19, 2), (20, 2), (21, 1), (22, 1), (23, 1), (25, 1), (28, 1), (29, 2), (30, 1), (32, 2), (33, 2), (34, 1), (35, 1)], [(1, 3), (13, 1), (16, 1), (17, 2), (18, 1), (20, 2), (21, 2), (22, 1), (23, 1), (24, 1), (26, 1), (29, 1), (30, 2), (31, 1), (33, 2), (34, 2), (35, 1)], [(2, 3), (14, 1), (15, 2), (16, 1), (18, 2), (19, 2), (20, 1), (21, 1), (22, 1), (24, 1), (27, 1), (28, 2), (29, 1), (31, 2), (32, 2), (33, 1), (34, 1), (35, 1)], [(3, 3)], [(4, 3)], [(5, 3)], [(6, 3)], [(7, 3)], [(8, 3)], [(9, 3)], [(10, 3)], [(11, 3)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

def T : Matrix (Fin 36) (Fin 36) ℤ := matOfList T_l
def T2_val : Matrix (Fin 36) (Fin 36) ℤ := matOfList T2_l
def T3_val : Matrix (Fin 36) (Fin 36) ℤ := matOfList T3_l
def T4_val : Matrix (Fin 36) (Fin 36) ℤ := matOfList T4_l
def T6_val : Matrix (Fin 36) (Fin 36) ℤ := matOfList T6_l
def T8_val : Matrix (Fin 36) (Fin 36) ℤ := matOfList T8_l
def T12_val : Matrix (Fin 36) (Fin 36) ℤ := matOfList T12_l
def T13_val : Matrix (Fin 36) (Fin 36) ℤ := matOfList T13_l
def T26_val : Matrix (Fin 36) (Fin 36) ℤ := matOfList T26_l
def S3_val : Matrix (Fin 36) (Fin 36) ℤ := matOfList S3_l
def S6_part_val : Matrix (Fin 36) (Fin 36) ℤ := matOfList S6_part_l
def S12_val : Matrix (Fin 36) (Fin 36) ℤ := matOfList S12_l
def TS12_val : Matrix (Fin 36) (Fin 36) ℤ := matOfList TS12_l
def S13_val : Matrix (Fin 36) (Fin 36) ℤ := matOfList S13_l
def I_T13_T26_val : Matrix (Fin 36) (Fin 36) ℤ := matOfList I_T13_T26_l

lemma hI36 : (matOfList I36_l : Matrix (Fin 36) (Fin 36) ℤ) = 1 := mat_one_of_eqDiagMats I36_l rfl
lemma hZ36 : (matOfList Z36_l : Matrix (Fin 36) (Fin 36) ℤ) = 0 := mat_zero_of_eqZeroFast Z36_l rfl

lemma sp_eq_T : spMatZ 36 36 T_sp = T := by
  have h := mat_mul_of_mulSpZ 36 36 36 T_sp I36_l T_l rfl rfl
  rwa [hI36, mul_one] at h

lemma sp_eq_T2 : spMatZ 36 36 T2_sp = T2_val := by
  have h := mat_mul_of_mulSpZ 36 36 36 T2_sp I36_l T2_l rfl rfl
  rwa [hI36, mul_one] at h

lemma sp_eq_T4 : spMatZ 36 36 T4_sp = T4_val := by
  have h := mat_mul_of_mulSpZ 36 36 36 T4_sp I36_l T4_l rfl rfl
  rwa [hI36, mul_one] at h

lemma sp_eq_T13 : spMatZ 36 36 T13_sp = T13_val := by
  have h := mat_mul_of_mulSpZ 36 36 36 T13_sp I36_l T13_l rfl rfl
  rwa [hI36, mul_one] at h

lemma sp_eq_I_T3 : spMatZ 36 36 I_T3_sp = matOfList I_T3_l := by
  have h := mat_mul_of_mulSpZ 36 36 36 I_T3_sp I36_l I_T3_l rfl rfl
  rwa [hI36, mul_one] at h

lemma sp_eq_S3 : spMatZ 36 36 S3_sp = S3_val := by
  have h := mat_mul_of_mulSpZ 36 36 36 S3_sp I36_l S3_l rfl rfl
  rwa [hI36, mul_one] at h

lemma sp_eq_I_T13_T26 : spMatZ 36 36 I_T13_T26_sp = I_T13_T26_val := by
  have h := mat_mul_of_mulSpZ 36 36 36 I_T13_T26_sp I36_l I_T13_T26_l rfl rfl
  rwa [hI36, mul_one] at h

lemma hT2 : T * T = T2_val := by nth_rw 1 [← sp_eq_T]; exact mat_mul_of_mulSpZ 36 36 36 T_sp T_l T2_l rfl rfl
lemma hT3 : T * T2_val = T3_val := by rw [← sp_eq_T]; exact mat_mul_of_mulSpZ 36 36 36 T_sp T2_l T3_l rfl rfl
lemma hT4 : T2_val * T2_val = T4_val := by nth_rw 1 [← sp_eq_T2]; exact mat_mul_of_mulSpZ 36 36 36 T2_sp T2_l T4_l rfl rfl
lemma hT6 : T2_val * T4_val = T6_val := by rw [← sp_eq_T2]; exact mat_mul_of_mulSpZ 36 36 36 T2_sp T4_l T6_l rfl rfl
lemma hT8 : T2_val * T6_val = T8_val := by rw [← sp_eq_T2]; exact mat_mul_of_mulSpZ 36 36 36 T2_sp T6_l T8_l rfl rfl
lemma hT12 : T4_val * T8_val = T12_val := by rw [← sp_eq_T4]; exact mat_mul_of_mulSpZ 36 36 36 T4_sp T8_l T12_l rfl rfl
lemma hT13 : T * T12_val = T13_val := by rw [← sp_eq_T]; exact mat_mul_of_mulSpZ 36 36 36 T_sp T12_l T13_l rfl rfl
lemma hT26 : T13_val * T13_val = T26_val := by nth_rw 1 [← sp_eq_T13]; exact mat_mul_of_mulSpZ 36 36 36 T13_sp T13_l T26_l rfl rfl

lemma hI_T : 1 + T = matOfList I_T_l := by rw [← hI36]; exact mat_add_of_addMatsList I36_l T_l I_T_l rfl rfl
lemma hS3 : matOfList I_T_l + T2_val = S3_val := mat_add_of_addMatsList I_T_l T2_l S3_l rfl rfl
lemma hI_T3 : 1 + T3_val = matOfList I_T3_l := by rw [← hI36]; exact mat_add_of_addMatsList I36_l T3_l I_T3_l rfl rfl
lemma hI_T6 : 1 + T6_val = matOfList I_T6_l := by rw [← hI36]; exact mat_add_of_addMatsList I36_l T6_l I_T6_l rfl rfl
lemma hS6_part : matOfList I_T3_l * matOfList I_T6_l = S6_part_val := by
  rw [← sp_eq_I_T3]; exact mat_mul_of_mulSpZ 36 36 36 I_T3_sp I_T6_l S6_part_l rfl rfl
lemma hS12 : S3_val * S6_part_val = S12_val := by
  rw [← sp_eq_S3]; exact mat_mul_of_mulSpZ 36 36 36 S3_sp S6_part_l S12_l rfl rfl
lemma hTS12 : T * S12_val = TS12_val := by
  rw [← sp_eq_T]; exact mat_mul_of_mulSpZ 36 36 36 T_sp S12_l TS12_l rfl rfl
lemma hS13 : 1 + TS12_val = S13_val := by rw [← hI36]; exact mat_add_of_addMatsList I36_l TS12_l S13_l rfl rfl
lemma hI_T13 : 1 + T13_val = matOfList I_T13_l := by rw [← hI36]; exact mat_add_of_addMatsList I36_l T13_l I_T13_l rfl rfl
lemma hI_T13_T26 : matOfList I_T13_l + T26_val = I_T13_T26_val := mat_add_of_addMatsList I_T13_l T26_l I_T13_T26_l rfl rfl
lemma hS39_prod : I_T13_T26_val * S13_val = 0 := by
  rw [← hZ36, ← sp_eq_I_T13_T26]
  exact mat_mul_of_mulSpZ 36 36 36 I_T13_T26_sp S13_l Z36_l rfl rfl

lemma sum_T_39 : (∑ i ∈ Finset.range 39, T ^ i) = 0 := by
  have hpow2 : T ^ 2 = T2_val := by rw [sq, hT2]
  have hpow3 : T ^ 3 = T3_val := by rw [pow_succ', hpow2, hT3]
  have hpow4 : T ^ 4 = T4_val := by rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, hpow2, hT4]
  have hpow6 : T ^ 6 = T6_val := by rw [show (6 : ℕ) = 2 + 4 by rfl, pow_add, hpow2, hpow4, hT6]
  have hpow8 : T ^ 8 = T8_val := by rw [show (8 : ℕ) = 2 + 6 by rfl, pow_add, hpow2, hpow6, hT8]
  have hpow13 : T ^ 13 = T13_val := by
    rw [show (13 : ℕ) = 1 + (4 + 8) by rfl, pow_add, pow_one, pow_add, hpow4, hpow8, hT12, hT13]
  have hpow26 : T ^ 26 = T26_val := by
    rw [show (26 : ℕ) = 13 + 13 by rfl, pow_add, hpow13, hT26]
  have hS13_eq : (1 + T * ((1 + T + T2_val) * ((1 + T3_val) * (1 + T6_val)))) = S13_val := by
    rw [hI_T, hS3, hI_T3, hI_T6, hS6_part, hS12, hTS12, hS13]
  have hsum13 : (∑ i ∈ Finset.range 13, T ^ i) = S13_val := by
    rw [← hS13_eq, ← hpow2, ← hpow3, ← hpow6]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one]
    noncomm_ring
  have hsplit : (∑ i ∈ Finset.range 39, T ^ i) =
      (1 + T ^ 13 + T ^ 26) * (∑ i ∈ Finset.range 13, T ^ i) := by
    have h1 : (∑ i ∈ Finset.range 39, T ^ i) =
        (∑ i ∈ Finset.range 13, T ^ i) + (∑ i ∈ Finset.range 13, T ^ (13 + i)) +
        (∑ i ∈ Finset.range 13, T ^ (26 + i)) := by
      rw [show (39 : ℕ) = 26 + 13 by rfl, Finset.sum_range_add,
          show (26 : ℕ) = 13 + 13 by rfl, Finset.sum_range_add]
    rw [h1]
    simp only [pow_add, ← Finset.mul_sum, add_mul, one_mul]
  rw [hsplit, hsum13, hpow13, hpow26, hI_T13, hI_T13_T26, hS39_prod]

lemma T_pow_39 : T ^ 39 = 1 := by
  have h := geom_sum_mul T 39
  rw [sum_T_39, zero_mul] at h
  exact sub_eq_zero.mp h.symm

def H_mat : Matrix (Fin 36) (Fin 36) ℤ := T ^ 2

lemma H_mat_pow_39 : H_mat ^ 39 = 1 := by
  rw [H_mat, ← pow_mul, mul_comm 2 39, pow_mul, T_pow_39, one_pow]

lemma sum_H_39 : (∑ i ∈ Finset.range 39, H_mat ^ i) = 0 := by
  rw [← sum_T_39]
  refine Finset.sum_bij (fun i _ => (2 * i) % 39) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num))
  · intro i hi j hj hij
    rw [Finset.mem_range] at hi hj
    omega
  · intro m hm
    rw [Finset.mem_range] at hm
    by_cases he : m % 2 = 0
    · refine ⟨m / 2, Finset.mem_range.mpr (by omega), by omega⟩
    · refine ⟨(m + 39) / 2, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _
    rw [H_mat, ← pow_mul]
    have hdiv := Nat.div_add_mod (2 * i) 39
    conv_lhs => rw [← hdiv, pow_add, pow_mul, T_pow_39, one_pow, one_mul]

def matPowInt (M : Matrix (Fin 36) (Fin 36) ℤ) (a : ℤ) : Matrix (Fin 36) (Fin 36) ℤ :=
  M ^ (a % 39).toNat

lemma matPowInt_zero (M : Matrix (Fin 36) (Fin 36) ℤ) : matPowInt M 0 = 1 := by
  have : (0 : ℤ) % 39 = 0 := rfl
  simp [matPowInt, this]

lemma matPowInt_add (M : Matrix (Fin 36) (Fin 36) ℤ) (hM : M ^ 39 = 1) (a b : ℤ) :
    matPowInt M (a + b) = matPowInt M a * matPowInt M b := by
  simp only [matPowInt]
  rw [← pow_add]
  have ha : 0 ≤ a % 39 := Int.emod_nonneg a (by norm_num)
  have hb : 0 ≤ b % 39 := Int.emod_nonneg b (by norm_num)
  have hab : 0 ≤ (a + b) % 39 := Int.emod_nonneg (a + b) (by norm_num)
  have ha_lt : a % 39 < 39 := Int.emod_lt_of_pos a (by norm_num)
  have hb_lt : b % 39 < 39 := Int.emod_lt_of_pos b (by norm_num)
  have h1 : (a + b) % 39 = (a % 39 + b % 39) % 39 := Int.add_emod a b 39
  have hnat : ((a + b) % 39).toNat = ((a % 39).toNat + (b % 39).toNat) % 39 := by
    have ha1 : ((a % 39).toNat : ℤ) = a % 39 := Int.toNat_of_nonneg ha
    have hb1 : ((b % 39).toNat : ℤ) = b % 39 := Int.toNat_of_nonneg hb
    have hab1 : (((a + b) % 39).toNat : ℤ) = (a + b) % 39 := Int.toNat_of_nonneg hab
    omega
  rw [hnat]
  have hdiv := Nat.div_add_mod ((a % 39).toNat + (b % 39).toNat) 39
  conv_rhs => rw [← hdiv, pow_add, pow_mul, hM, one_pow, one_mul]

lemma matPowInt_mul_neg (M : Matrix (Fin 36) (Fin 36) ℤ) (hM : M ^ 39 = 1) (a : ℤ) :
    matPowInt M (-a) * matPowInt M a = 1 := by
  rw [← matPowInt_add M hM (-a) a, neg_add_cancel, matPowInt_zero]

lemma matPowInt_neg_mul (M : Matrix (Fin 36) (Fin 36) ℤ) (hM : M ^ 39 = 1) (a : ℤ) :
    matPowInt M a * matPowInt M (-a) = 1 := by
  rw [← matPowInt_add M hM a (-a), add_neg_cancel, matPowInt_zero]

structure SDGroup (M : Matrix (Fin 36) (Fin 36) ℤ) where
  v : Fin 36 → ℤ
  z : ℤ

lemma sd_ext {M : Matrix (Fin 36) (Fin 36) ℤ} {x y : SDGroup M}
    (hv : ∀ i, x.v i = y.v i) (hz : x.z = y.z) : x = y := by
  cases x; cases y; congr; exact funext hv

def sdMul (M : Matrix (Fin 36) (Fin 36) ℤ) (x y : SDGroup M) : SDGroup M :=
  ⟨x.v + (matPowInt M x.z).mulVec y.v, x.z + y.z⟩

def sdOne (M : Matrix (Fin 36) (Fin 36) ℤ) : SDGroup M := ⟨0, 0⟩

def sdInv (M : Matrix (Fin 36) (Fin 36) ℤ) (x : SDGroup M) : SDGroup M :=
  ⟨-(matPowInt M (-x.z)).mulVec x.v, -x.z⟩

def sdGroupInst (M : Matrix (Fin 36) (Fin 36) ℤ) (hM : M ^ 39 = 1) : Group (SDGroup M) where
  mul := sdMul M
  one := sdOne M
  inv := sdInv M
  mul_assoc x y z := by
    refine sd_ext (fun i => ?_) ?_
    · change ((x.v + (matPowInt M x.z).mulVec y.v) + (matPowInt M (x.z + y.z)).mulVec z.v) i =
        (x.v + (matPowInt M x.z).mulVec (y.v + (matPowInt M y.z).mulVec z.v)) i
      simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, matPowInt_add M hM]
      ring
    · change (x.z + y.z) + z.z = x.z + (y.z + z.z); ring
  one_mul x := by
    refine sd_ext (fun i => ?_) ?_
    · change (0 + (matPowInt M 0).mulVec x.v) i = x.v i; simp [matPowInt_zero]
    · change 0 + x.z = x.z; ring
  mul_one x := by
    refine sd_ext (fun i => ?_) ?_
    · change (x.v + (matPowInt M x.z).mulVec 0) i = x.v i; simp
    · change x.z + 0 = x.z; ring
  inv_mul_cancel x := by
    refine sd_ext (fun i => ?_) ?_
    · change (-(matPowInt M (-x.z)).mulVec x.v + (matPowInt M (-x.z)).mulVec x.v) i = (0 : Fin 36 → ℤ) i
      simp
    · change -x.z + x.z = 0; ring

section SD
variable {M : Matrix (Fin 36) (Fin 36) ℤ}

lemma sd_one_def {hM : M ^ 39 = 1} : (letI := sdGroupInst M hM; (1 : SDGroup M)) = ⟨0, 0⟩ := rfl
lemma sd_mul_def {hM : M ^ 39 = 1} (x y : SDGroup M) :
    (letI := sdGroupInst M hM; x * y) = ⟨x.v + (matPowInt M x.z).mulVec y.v, x.z + y.z⟩ := rfl
lemma sd_inv_def {hM : M ^ 39 = 1} (x : SDGroup M) :
    (letI := sdGroupInst M hM; x⁻¹) = ⟨-(matPowInt M (-x.z)).mulVec x.v, -x.z⟩ := rfl

lemma sd_pow_z (M : Matrix (Fin 36) (Fin 36) ℤ) (hM : M ^ 39 = 1) (x : SDGroup M) (n : ℕ) :
    (letI := sdGroupInst M hM; (x ^ n).z) = (n : ℤ) * x.z := by
  letI := sdGroupInst M hM
  induction n with
  | zero => rw [pow_zero, sd_one_def]; simp
  | succ n ih =>
    rw [pow_succ, sd_mul_def, ih]; push_cast; ring

lemma sd_vec_pow (M : Matrix (Fin 36) (Fin 36) ℤ) (hM : M ^ 39 = 1) (v : Fin 36 → ℤ) (n : ℕ) :
    (letI := sdGroupInst M hM; ((⟨v, 0⟩ : SDGroup M) ^ n) = ⟨(n : ℤ) • v, 0⟩) := by
  letI := sdGroupInst M hM
  induction n with
  | zero => rw [pow_zero, sd_one_def]; simp
  | succ n ih =>
    rw [pow_succ, ih, sd_mul_def]
    refine sd_ext (fun i => ?_) ?_
    · simp [matPowInt_zero]; ring
    · simp

lemma sd_vec_zpow (M : Matrix (Fin 36) (Fin 36) ℤ) (hM : M ^ 39 = 1) (v : Fin 36 → ℤ) (k : ℤ) :
    (letI := sdGroupInst M hM; ((⟨v, 0⟩ : SDGroup M) ^ k) = ⟨k • v, 0⟩) := by
  letI := sdGroupInst M hM
  cases k with
  | ofNat n => simp [sd_vec_pow M hM]
  | negSucc n =>
    rw [zpow_negSucc, sd_vec_pow M hM, sd_inv_def]
    refine sd_ext (fun i => ?_) ?_
    · simp [matPowInt_zero, Int.negSucc_eq]; ring
    · simp

lemma sd_z_pow (M : Matrix (Fin 36) (Fin 36) ℤ) (hM : M ^ 39 = 1) (n : ℕ) :
    (letI := sdGroupInst M hM; ((⟨0, 1⟩ : SDGroup M) ^ n) = ⟨0, (n : ℤ)⟩) := by
  letI := sdGroupInst M hM
  induction n with
  | zero => rw [pow_zero, sd_one_def]; rfl
  | succ n ih =>
    rw [pow_succ, ih, sd_mul_def]
    refine sd_ext (fun i => ?_) ?_ <;> simp

lemma sd_z_zpow (M : Matrix (Fin 36) (Fin 36) ℤ) (hM : M ^ 39 = 1) (k : ℤ) :
    (letI := sdGroupInst M hM; ((⟨0, 1⟩ : SDGroup M) ^ k) = ⟨0, k⟩) := by
  letI := sdGroupInst M hM
  cases k with
  | ofNat n => simp [sd_z_pow M hM]
  | negSucc n =>
    rw [zpow_negSucc, sd_z_pow M hM, sd_inv_def]
    refine sd_ext (fun i => ?_) ?_ <;> simp [Int.negSucc_eq]

lemma sd_fg (M : Matrix (Fin 36) (Fin 36) ℤ) (hM : M ^ 39 = 1) : @Group.FG (SDGroup M) (sdGroupInst M hM) := by
  classical
  letI := sdGroupInst M hM
  let S : Finset (SDGroup M) :=
    insert (⟨0, 1⟩ : SDGroup M) (Finset.image (fun i : Fin 36 => (⟨Pi.single i 1, 0⟩ : SDGroup M)) Finset.univ)
  refine ⟨S, ?_⟩
  rw [eq_top_iff]
  intro x _
  have hx : x = ⟨x.v, 0⟩ * ⟨0, x.z⟩ := by
    refine sd_ext (fun i => ?_) ?_ <;> simp [sd_mul_def, matPowInt_zero]
  rw [hx]
  apply Subgroup.mul_mem
  · have hv : (⟨x.v, 0⟩ : SDGroup M) =
        ((List.finRange 36).map (fun i => (⟨Pi.single i 1, 0⟩ : SDGroup M) ^ (x.v i))).prod := by
      have hprod : ∀ (l : List (Fin 36)),
          ((l.map (fun i => (⟨Pi.single i 1, 0⟩ : SDGroup M) ^ (x.v i))).prod) =
            (⟨(l.map (fun i => Pi.single i (x.v i))).sum, 0⟩ : SDGroup M) := by
        intro l
        induction l with
        | nil => rw [List.map_nil, List.prod_nil, List.map_nil, List.sum_nil, sd_one_def]
        | cons a l ih =>
          rw [List.map_cons, List.prod_cons, ih, sd_vec_zpow M hM, sd_mul_def, List.map_cons, List.sum_cons]
          refine sd_ext (fun j => ?_) ?_
          · simp [matPowInt_zero, Pi.single_apply]
          · simp
      rw [hprod (List.finRange 36)]
      refine sd_ext (fun j => ?_) ?_
      · have hsum : (∑ i : Fin 36, Pi.single i (x.v i)) j = x.v j := by simp [Pi.single_apply]
        rw [← hsum, ← Fin.sum_univ_def]
      · rfl
    rw [hv]
    apply Subgroup.list_prod_mem
    intro y hy
    simp only [List.mem_map] at hy
    rcases hy with ⟨i, _, rfl⟩
    apply Subgroup.zpow_mem
    apply Subgroup.subset_closure
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  · rw [← sd_z_zpow M hM x.z]
    apply Subgroup.zpow_mem
    apply Subgroup.subset_closure
    exact Finset.mem_insert_self _ _

lemma sd_torsion_free (M : Matrix (Fin 36) (Fin 36) ℤ) (hM : M ^ 39 = 1) : @IsTorsionFree (SDGroup M) (sdGroupInst M hM) := by
  letI := sdGroupInst M hM
  intro g hg hfin
  rw [isOfFinOrder_iff_pow_eq_one] at hfin
  rcases hfin with ⟨n, hn, hpow⟩
  have hz : (g ^ n).z = 0 := by rw [hpow, sd_one_def]
  rw [sd_pow_z M hM] at hz
  have hgz : g.z = 0 := by
    rcases mul_eq_zero.mp hz with h | h
    · omega
    · exact h
  have hg_eq : g = ⟨g.v, 0⟩ := by refine sd_ext (fun i => ?_) ?_ <;> simp [hgz]
  rw [hg_eq, sd_vec_pow M hM] at hpow
  have hv : (n : ℤ) • g.v = 0 := congrArg SDGroup.v hpow
  have hgv : g.v = 0 := by
    ext i
    have hi : (n : ℤ) * g.v i = 0 := congrFun hv i
    rcases mul_eq_zero.mp hi with h | h
    · omega
    · exact h
  apply hg
  rw [sd_one_def]
  refine sd_ext (fun i => ?_) ?_ <;> simp [hgv, hgz]

lemma sd_virtually_abelian (M : Matrix (Fin 36) (Fin 36) ℤ) (hM : M ^ 39 = 1) :
    @IsVirtuallyAbelian (SDGroup M) (sdGroupInst M hM) := by
  letI := sdGroupInst M hM
  let proj : SDGroup M →* Multiplicative (ZMod 39) :=
    { toFun := fun x => Multiplicative.ofAdd (x.z : ZMod 39)
      map_one' := by rw [sd_one_def]; rfl
      map_mul' := fun x y => by simp [sd_mul_def, Int.cast_add, ofAdd_add] }
  refine ⟨proj.ker, ?_, ?_⟩
  · have hfin : Finite (SDGroup M ⧸ proj.ker) :=
      Finite.of_injective _ (QuotientGroup.kerLift_injective proj)
    exact Subgroup.finiteIndex_of_finite_quotient
  · intro a ha b hb
    have ha1 : Multiplicative.ofAdd (a.z : ZMod 39) = Multiplicative.ofAdd 0 := MonoidHom.mem_ker.mp ha
    have hb1 : Multiplicative.ofAdd (b.z : ZMod 39) = Multiplicative.ofAdd 0 := MonoidHom.mem_ker.mp hb
    have haz : (a.z : ZMod 39) = 0 := Multiplicative.ofAdd.injective ha1
    have hbz : (b.z : ZMod 39) = 0 := Multiplicative.ofAdd.injective hb1
    have hda : (39 : ℤ) ∣ a.z := (ZMod.intCast_zmod_eq_zero_iff_dvd a.z 39).mp haz
    have hdb : (39 : ℤ) ∣ b.z := (ZMod.intCast_zmod_eq_zero_iff_dvd b.z 39).mp hbz
    have hMa : matPowInt M a.z = 1 := by
      simp only [matPowInt, Int.emod_eq_zero_of_dvd hda, Int.toNat_zero, pow_zero]
    have hMb : matPowInt M b.z = 1 := by
      simp only [matPowInt, Int.emod_eq_zero_of_dvd hdb, Int.toNat_zero, pow_zero]
    refine sd_ext (fun i => ?_) ?_
    · simp only [sd_mul_def, hMa, hMb, Matrix.one_mulVec, Pi.add_apply]; ring
    · simp [sd_mul_def, add_comm]

end SD

lemma matPowInt_H_eq (a : ℤ) : matPowInt H_mat a = matPowInt T (2 * a) := by
  simp only [matPowInt, H_mat, ← pow_mul]
  have ha : 0 ≤ a % 39 := Int.emod_nonneg a (by norm_num)
  have h2a : 0 ≤ (2 * a) % 39 := Int.emod_nonneg (2 * a) (by norm_num)
  have hmod : (2 * (a % 39).toNat) % 39 = ((2 * a) % 39).toNat := by
    have h1 : (2 * a) % 39 = (2 * (a % 39)) % 39 := by
      rw [Int.mul_emod 2 a 39]; conv_rhs => rw [Int.mul_emod 2 (a % 39) 39, Int.emod_emod]
    have ha1 : ((a % 39).toNat : ℤ) = a % 39 := Int.toNat_of_nonneg ha
    have h2a1 : (((2 * a) % 39).toNat : ℤ) = (2 * a) % 39 := Int.toNat_of_nonneg h2a
    omega
  have hdiv := Nat.div_add_mod (2 * (a % 39).toNat) 39
  conv_lhs => rw [← hdiv, pow_add, pow_mul, T_pow_39, one_pow, one_mul, hmod]

noncomputable def crossIso :
    letI := sdGroupInst T T_pow_39
    letI := sdGroupInst H_mat H_mat_pow_39
    SDGroup H_mat × Multiplicative ℤ ≃* SDGroup T × Multiplicative ℤ := by
  letI := sdGroupInst T T_pow_39
  letI := sdGroupInst H_mat H_mat_pow_39
  refine
    { toFun := fun ⟨x, b⟩ =>
        (⟨x.v, 2 * x.z + 39 * Multiplicative.toAdd b⟩,
         Multiplicative.ofAdd (-x.z - 19 * Multiplicative.toAdd b))
      invFun := fun ⟨y, b'⟩ =>
        (⟨y.v, -19 * y.z - 39 * Multiplicative.toAdd b'⟩,
         Multiplicative.ofAdd (y.z + 2 * Multiplicative.toAdd b'))
      left_inv := fun ⟨⟨v, a⟩, b⟩ => by
        refine Prod.ext (sd_ext (fun _ => rfl) ?_) ?_
        · simp only [toAdd_ofAdd]; ring
        · simp only [toAdd_ofAdd]; rw [show (2 * a + 39 * Multiplicative.toAdd b) + 2 * (-a - 19 * Multiplicative.toAdd b) = Multiplicative.toAdd b by ring, ofAdd_toAdd]
      right_inv := fun ⟨⟨v, a'⟩, b'⟩ => by
        refine Prod.ext (sd_ext (fun _ => rfl) ?_) ?_
        · simp only [toAdd_ofAdd]; ring
        · simp only [toAdd_ofAdd]; rw [show -(-19 * a' - 39 * Multiplicative.toAdd b') - 19 * (a' + 2 * Multiplicative.toAdd b') = Multiplicative.toAdd b' by ring, ofAdd_toAdd]
      map_mul' := fun ⟨⟨v1, a1⟩, b1⟩ ⟨⟨v2, a2⟩, b2⟩ => by
        have hpow : matPowInt T (2 * a1 + 39 * Multiplicative.toAdd b1) = matPowInt H_mat a1 := by
          rw [matPowInt_H_eq]
          simp only [matPowInt]
          have hmod : (2 * a1 + 39 * Multiplicative.toAdd b1) % 39 = (2 * a1) % 39 := by
            simp [Int.add_emod, Int.mul_emod_right]
          rw [hmod]
        refine Prod.ext (sd_ext (fun _ => ?_) ?_) ?_
        · simp only [Prod.fst_mul, sd_mul_def, hpow, Pi.add_apply]
        · simp only [Prod.fst_mul, sd_mul_def, toAdd_mul]; ring
        · change Multiplicative.ofAdd (-(({ v := v1, z := a1 } : SDGroup H_mat) * { v := v2, z := a2 }).z - 19 * Multiplicative.toAdd (b1 * b2)) = Multiplicative.ofAdd (-a1 - 19 * Multiplicative.toAdd b1) * Multiplicative.ofAdd (-a2 - 19 * Multiplicative.toAdd b2); simp only [sd_mul_def, toAdd_mul, ← ofAdd_add]; congr 1; ring }


def cast3 : Matrix (Fin 36) (Fin 36) ℤ →+* Matrix (Fin 36) (Fin 36) (ZMod 3) :=
  (Int.castRingHom (ZMod 3)).mapMatrix

def T3 : Matrix (Fin 36) (Fin 36) (ZMod 3) := cast3 T
def f1Mat (M : Matrix (Fin 36) (Fin 36) (ZMod 3)) : Matrix (Fin 36) (Fin 36) (ZMod 3) :=
  (2 : ZMod 3) • (1 : Matrix (Fin 36) (Fin 36) (ZMod 3)) + M ^ 2 + M ^ 3

def T3m3_l : List (List ℕ) := (unpackMatNatChunks 36 [[8388624, 34359738368], [8388609, 17179869184], [5379891876, 22889369941], [6722048576, 23226224986], [8388672, 0], [8388864, 0], [8389632, 0], [8392704, 0], [8404992, 0], [8454144, 0], [8650752, 0], [9437184, 0], [0, 34359738368], [16777216, 17179869184], [67108864, 0], [268435456, 34359738368], [1073741824, 17179869184], [4294967296, 0], [17179869184, 34359738368], [0, 17179869185], [0, 4], [0, 34359738384], [0, 17179869248], [0, 256], [0, 34359739392], [0, 4096], [0, 17179885568], [0, 34359803904], [0, 262144], [0, 17180917760], [0, 34363932672], [0, 16777216], [0, 17246978048], [0, 34628173824], [0, 1073741824], [0, 21474836480]])
def T3_2_l : List (List ℕ) := (unpackMatNatChunks 36 [[5370454692, 1414533461], [2097168, 4294967296], [22558386841, 11094988197], [38731589120, 28022216097], [6712611392, 23226224986], [2097216, 0], [2097408, 0], [2098176, 0], [2101248, 0], [2113536, 0], [2162688, 0], [2359296, 0], [0, 42949672960], [0, 4294967296], [16777216, 17179869184], [67108864, 42949672960], [268435456, 4294967296], [1073741824, 17179869184], [4294967296, 42949672960], [17179869184, 4294967296], [0, 17179869185], [0, 42949672964], [0, 4294967312], [0, 17179869248], [0, 42949673216], [0, 34359739392], [0, 21474840576], [0, 8589950976], [0, 34359803904], [0, 21475098624], [0, 8590983168], [0, 34363932672], [0, 21491613696], [0, 8657043456], [0, 34628173824], [0, 22548578304]])
def T3_3_l : List (List ℕ) := (unpackMatNatChunks 36 [[22559173273, 40086017445], [5371241124, 23963111765], [21485685254, 19616761188], [26871155072, 24185423208], [38732375552, 28022216097], [6713397824, 23226224986], [524352, 0], [524544, 0], [525312, 0], [528384, 0], [540672, 0], [589824, 0], [0, 45097156608], [0, 1073741824], [0, 4294967296], [16777216, 10737418240], [67108864, 1073741824], [268435456, 4294967296], [1073741824, 10737418240], [4294967296, 1073741824], [17179869184, 4294967296], [0, 10737418241], [0, 1073741828], [0, 4294967312], [0, 10737418304], [0, 42949673216], [0, 5368710144], [0, 2147487744], [0, 8589950976], [0, 5368774656], [0, 2147745792], [0, 8590983168], [0, 5372903424], [0, 2164260864], [0, 8657043456], [0, 5637144576]])
def T3_4_l : List (List ℕ) := (unpackMatNatChunks 36 [[21485881862, 26864518500], [22559369881, 45723162021], [5371421345, 22084059481], [131072, 0], [26871351680, 24185423208], [38732572160, 28022216097], [6713594432, 23226224986], [131136, 0], [131328, 0], [132096, 0], [135168, 0], [147456, 0], [0, 11274289152], [0, 34628173824], [0, 1073741824], [0, 2684354560], [16777216, 268435456], [67108864, 1073741824], [268435456, 2684354560], [1073741824, 268435456], [4294967296, 1073741824], [17179869184, 2684354560], [0, 268435457], [0, 1073741828], [0, 2684354576], [0, 10737418304], [0, 35701915904], [0, 536871936], [0, 2147487744], [0, 1342193664], [0, 536936448], [0, 2147745792], [0, 1343225856], [0, 541065216], [0, 2164260864], [0, 1409286144]])
def T3_6_l : List (List ℕ) := (unpackMatNatChunks 36 [[22551038632, 45706383782], [5371482785, 24248320345], [44034184602, 579868041], [1056768, 0], [4202496, 0], [8192, 0], [26871425408, 24185423208], [38732633600, 28022216097], [6713655872, 23226224986], [8256, 0], [8448, 0], [9216, 0], [0, 704643072], [0, 2164260864], [0, 8657043456], [0, 34527510528], [0, 16777216], [0, 67108864], [16777216, 167772160], [67108864, 16777216], [268435456, 67108864], [1073741824, 167772160], [4294967296, 16777216], [17179869184, 67108864], [0, 167772161], [0, 671088644], [0, 2231369744], [0, 8623489088], [0, 34493956352], [0, 83887104], [0, 33558528], [0, 134234112], [0, 83951616], [0, 33816576], [0, 135266304], [0, 88080384]])
def twoT3_6_l : List (List ℕ) := (unpackMatNatChunks 36 [[45098878292, 22961726041], [10738835794, 44470108838], [23628130917, 291514950], [2101248, 0], [8392704, 0], [4096, 0], [40841418304, 44331731604], [25909930240, 39887972946], [10201956736, 45442671269], [4224, 0], [4608, 0], [6144, 0], [0, 352321536], [0, 1107296256], [0, 4429185024], [0, 17263755264], [0, 33554432], [0, 134217728], [33554432, 83886080], [134217728, 33554432], [536870912, 134217728], [2147483648, 83886080], [8589934592, 33554432], [34359738368, 134217728], [0, 83886082], [0, 335544328], [0, 1241514016], [0, 4311744640], [0, 17246978560], [0, 167774208], [0, 16785408], [0, 67141632], [0, 167903232], [0, 17301504], [0, 69206016], [0, 176160768]])

def I36_nat_l : List (List ℕ) := (unpackMatNatChunks 36 [[1, 0], [4, 0], [16, 0], [64, 0], [256, 0], [1024, 0], [4096, 0], [16384, 0], [65536, 0], [262144, 0], [1048576, 0], [4194304, 0], [16777216, 0], [67108864, 0], [268435456, 0], [1073741824, 0], [4294967296, 0], [17179869184, 0], [0, 1], [0, 4], [0, 16], [0, 64], [0, 256], [0, 1024], [0, 4096], [0, 16384], [0, 65536], [0, 262144], [0, 1048576], [0, 4194304], [0, 16777216], [0, 67108864], [0, 268435456], [0, 1073741824], [0, 4294967296], [0, 17179869184]])
def twoI36_nat_l : List (List ℕ) := (unpackMatNatChunks 36 [[2, 0], [8, 0], [32, 0], [128, 0], [512, 0], [2048, 0], [8192, 0], [32768, 0], [131072, 0], [524288, 0], [2097152, 0], [8388608, 0], [33554432, 0], [134217728, 0], [536870912, 0], [2147483648, 0], [8589934592, 0], [34359738368, 0], [0, 2], [0, 8], [0, 32], [0, 128], [0, 512], [0, 2048], [0, 8192], [0, 32768], [0, 131072], [0, 524288], [0, 2097152], [0, 8388608], [0, 33554432], [0, 134217728], [0, 536870912], [0, 2147483648], [0, 8589934592], [0, 34359738368]])

def M1_part_l : List (List ℕ) := (unpackMatNatChunks 36 [[5370454694, 1414533461], [2097176, 4294967296], [22558386825, 11094988197], [38731589248, 28022216097], [6712611136, 23226224986], [2099264, 0], [2105600, 0], [2130944, 0], [2232320, 0], [2637824, 0], [1114112, 0], [10747904, 0], [33554432, 42949672960], [134217728, 4294967296], [553648128, 17179869184], [2214592512, 42949672960], [8858370048, 4294967296], [35433480192, 17179869184], [4294967296, 42949672962], [17179869184, 4294967304], [0, 17179869217], [0, 42949673092], [0, 4294967824], [0, 17179871296], [0, 42949681408], [0, 34359772160], [0, 21474971648], [0, 8590475264], [0, 34361901056], [0, 21483487232], [0, 8624537600], [0, 34498150400], [0, 22028484608], [0, 10804527104], [0, 43218108416], [0, 5368709120]])
def M1_l : List (List ℕ) := (unpackMatNatChunks 36 [[27926223168, 41500550666], [5370192512, 28258079061], [44028290432, 27490523673], [1162502208, 36038597145], [45441631296, 34940986888], [6712351360, 23226224986], [2629952, 0], [2655488, 0], [2757632, 0], [2379776, 0], [1654784, 0], [10551296, 0], [33554432, 23622320128], [134217728, 5368709120], [553648128, 21474836480], [2231369728, 40802189312], [8925478912, 5368709120], [35701915648, 21474836480], [5368709120, 40802189314], [21474836480, 5368709128], [17179869184, 21474836513], [0, 40802189445], [0, 5368709652], [0, 21474838608], [0, 40802197824], [0, 25769837824], [0, 26843681792], [0, 10737963008], [0, 42951852032], [0, 26852261888], [0, 10772283392], [0, 43089133568], [0, 27401388032], [0, 9747562496], [0, 38990249984], [0, 11005853696]])
def M2_part_l : List (List ℕ) := (unpackMatNatChunks 36 [[21485881861, 26864518500], [22559369877, 45723162021], [5371421329, 22084059481], [131200, 0], [26871351424, 24185423208], [38732571136, 28022216097], [6713590336, 23226224986], [163904, 0], [65792, 0], [656384, 0], [2232320, 0], [8536064, 0], [33554432, 11274289152], [134217728, 34628173824], [536870912, 1073741824], [2147483648, 2684354560], [8606711808, 268435456], [34426847232, 1073741824], [268435456, 2684354562], [1073741824, 268435464], [4294967296, 1073741856], [17179869184, 2684354688], [0, 268435969], [0, 1073743876], [0, 2684362768], [0, 10737451072], [0, 35702046976], [0, 537396224], [0, 2149584896], [0, 1350582272], [0, 570490880], [0, 2281963520], [0, 1074790400], [0, 2688548864], [0, 10754195456], [0, 35769024512]])
def M2_l : List (List ℕ) := (unpackMatNatChunks 36 [[44032935329, 4925167130], [27926858054, 1520440834], [36516758632, 21846038038], [1187968, 0], [26862971008, 24185423208], [38732567040, 28022216097], [17474955264, 43369387654], [38732600896, 28022216097], [6713524288, 23226224986], [664640, 0], [2228480, 0], [8545280, 0], [33554432, 11173625856], [134217728, 36792434688], [536870912, 9730785280], [2147483648, 37211865088], [8606711808, 285212672], [34426847232, 1140850688], [285212672, 2852126722], [1140850688, 285212680], [4563402752, 1140850720], [18253611008, 2852126848], [4294967296, 285213185], [17179869184, 1140852740], [0, 2852134929], [0, 11408539716], [0, 34712191248], [0, 9160885312], [0, 36643541248], [0, 1434469376], [0, 553717760], [0, 2214871040], [0, 1158742016], [0, 2722365440], [0, 10889461760], [0, 35857104896]])
def M37_rev_part_l : List (List ℕ) := (unpackMatNatChunks 36 [[5370454693, 1414533461], [2097172, 4294967296], [22558386857, 11094988197], [38731589184, 28022216097], [6712610880, 23226224986], [2098240, 0], [2101504, 0], [2114560, 0], [2166784, 0], [2375680, 0], [65536, 0], [6553600, 0], [16777216, 42949672960], [67108864, 4294967296], [285212672, 17179869184], [1140850688, 42949672960], [4563402752, 4294967296], [18253611008, 17179869184], [4294967296, 42949672961], [17179869184, 4294967300], [0, 17179869201], [0, 42949673028], [0, 4294967568], [0, 17179870272], [0, 42949677312], [0, 34359755776], [0, 21474906112], [0, 8590213120], [0, 34360852480], [0, 21479292928], [0, 8607760384], [0, 34431041536], [0, 21760049152], [0, 9730785280], [0, 38923141120], [0, 39728447488]])
def M37_rev_l : List (List ℕ) := (unpackMatNatChunks 36 [[34362172425, 24159191202], [10737787238, 35880174246], [42951857426, 11383341096], [38730532416, 28022216097], [6721003584, 23226224986], [2102336, 0], [40840373312, 44331731604], [25908896000, 39887972946], [10200977792, 45442671269], [2379904, 0], [70144, 0], [6559744, 0], [16777216, 43301994496], [67108864, 5402263552], [285212672, 21609054208], [1140850688, 8673820672], [4563402752, 4328521728], [18253611008, 17314086912], [4328521728, 43033559041], [17314086912, 4328521732], [536870912, 17314086929], [2147483648, 43033559108], [8589934592, 4328522000], [34359738368, 17314088000], [0, 43033563394], [0, 34695300104], [0, 22716420128], [0, 17055872], [0, 68223488], [0, 21647067136], [0, 8624545792], [0, 34498183168], [0, 21877620736], [0, 9748086784], [0, 38992347136], [0, 39904608256]])

def K1_l : List (List ℕ) := (unpackMatNatChunks 36 [[43058813056, 577380937], [45510465792, 109340964], [18276979200, 310452354], [23157319168, 155751960], [11310106944, 697472081], [39905269312, 542507333], [20002767232, 174368020], [36551614720, 557977665], [6586475840, 34873604], [38723982922, 574707720], [17894245408, 84451329], [2840727554, 337805317], [25945971078, 160441346], [45206886418, 304484356], [23240648265, 106960897], [26193798177, 555294730], [17491428936, 441620482], [8726680610, 422207525], [1142040965, 293774466], [43106521690, 692431397], [21565442664, 274351265], [2573634152, 274361001], [4937065505, 555330192], [1183974984, 441550421], [41088756329, 140797256], [45712056741, 380176680], [19472605785, 19005592], [1445368866, 404062822], [37214033482, 707433866], [10847814688, 614569481], [40806393417, 106960897], [44599382438, 43553792], [35804243985, 638947337]])
def U1_l : List (List ℕ) := (unpackMatNatChunks 33 [[0, 0], [0, 0], [0, 0], [1, 0], [4, 0], [16, 0], [64, 0], [256, 0], [1024, 0], [4096, 0], [16384, 0], [65536, 0], [262144, 0], [1048576, 0], [4194304, 0], [16777216, 0], [67108864, 0], [268435456, 0], [1073741824, 0], [4294967296, 0], [17179869184, 0], [0, 1], [0, 4], [0, 16], [0, 64], [0, 256], [0, 1024], [0, 4096], [0, 16384], [0, 65536], [0, 262144], [0, 1048576], [0, 4194304], [0, 16777216], [0, 67108864], [0, 268435456]])
def M1U1_l : List (List ℕ) := (unpackMatNatChunks 33 [[11173765477, 648446104], [22632487562, 441532485], [27531487638, 429539432], [26861709697, 563103080], [9299960081, 545952920], [28022167914, 362909765], [41093, 0], [41492, 0], [43088, 0], [37184, 0], [25856, 0], [164864, 0], [524288, 369098752], [2097152, 83886080], [8650752, 335544320], [34865152, 637534208], [139460608, 83886080], [557842432, 335544320], [2231369728, 637534208], [8925478912, 83886080], [35701915648, 335544320], [5368709120, 637534210], [21474836480, 83886088], [17179869184, 335544353], [0, 637534341], [0, 402653716], [0, 419432528], [0, 167780672], [0, 671122688], [0, 419566592], [0, 168316928], [0, 673267712], [0, 428146688], [0, 152305664], [0, 609222656], [0, 171966464]])
def I33_l : List (List ℕ) := (unpackMatNatChunks 33 [[1, 0], [4, 0], [16, 0], [64, 0], [256, 0], [1024, 0], [4096, 0], [16384, 0], [65536, 0], [262144, 0], [1048576, 0], [4194304, 0], [16777216, 0], [67108864, 0], [268435456, 0], [1073741824, 0], [4294967296, 0], [17179869184, 0], [0, 1], [0, 4], [0, 16], [0, 64], [0, 256], [0, 1024], [0, 4096], [0, 16384], [0, 65536], [0, 262144], [0, 1048576], [0, 4194304], [0, 16777216], [0, 67108864], [0, 268435456]])
def L2_l : List (List ℕ) := (unpackMatNatChunks 36 [[21631488640, 21129216], [9284159744, 76170241], [7006610688, 275269636], [6617187648, 1080198160], [4873884672, 4299727936], [10758725760, 17190380800]])
def R2_l : List (List ℕ) := (unpackMatNatChunks 6 [[0], [0], [0], [328], [1112], [154], [0], [0], [0], [0], [0], [0], [1352], [166], [2386], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0]])
def L37_l : List (List ℕ) := (unpackMatNatChunks 36 [[27408007296, 26757120], [626566464, 67725313], [2520860800, 270901252], [10102392896, 1083605008], [2571248000, 4297476160], [10269387136, 17189904640]])
def R37_l : List (List ℕ) := (unpackMatNatChunks 6 [[0], [0], [0], [2368], [2436], [1554], [0], [0], [0], [0], [0], [0], [2134], [2464], [533], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0]])
def I6_l : List (List ℕ) := (unpackMatNatChunks 6 [[1], [4], [16], [64], [256], [1024]])
def Z6_36_l : List (List ℕ) := (unpackMatNatChunks 36 [[0, 0], [0, 0], [0, 0], [0, 0], [0, 0], [0, 0]])

def T3_sp : List (List (ℕ × ℕ)) := [[(2, 1), (11, 2), (35, 2)], [(0, 1), (11, 2), (35, 1)], [(1, 1), (2, 2), (3, 2), (4, 2), (6, 2), (7, 2), (8, 2), (9, 2), (10, 2), (11, 2), (15, 1), (16, 1), (18, 1), (19, 1), (20, 1), (21, 1), (22, 1), (24, 1), (28, 1), (29, 1), (31, 1), (32, 1), (33, 1), (34, 1), (35, 1)], [(3, 1), (4, 2), (6, 1), (7, 1), (8, 2), (9, 2), (10, 2), (11, 2), (14, 1), (15, 2), (16, 1), (18, 2), (19, 2), (20, 1), (21, 1), (22, 1), (24, 1), (27, 1), (28, 2), (29, 1), (31, 2), (32, 2), (33, 1), (34, 1), (35, 1)], [(3, 1), (11, 2)], [(4, 1), (11, 2)], [(5, 1), (11, 2)], [(6, 1), (11, 2)], [(7, 1), (11, 2)], [(8, 1), (11, 2)], [(9, 1), (11, 2)], [(10, 1), (11, 2)], [(35, 2)], [(12, 1), (35, 1)], [(13, 1)], [(14, 1), (35, 2)], [(15, 1), (35, 1)], [(16, 1)], [(17, 1), (35, 2)], [(18, 1), (35, 1)], [(19, 1)], [(20, 1), (35, 2)], [(21, 1), (35, 1)], [(22, 1)], [(23, 1), (35, 2)], [(24, 1)], [(25, 1), (35, 1)], [(26, 1), (35, 2)], [(27, 1)], [(28, 1), (35, 1)], [(29, 1), (35, 2)], [(30, 1)], [(31, 1), (35, 1)], [(32, 1), (35, 2)], [(33, 1)], [(34, 1), (35, 1)]]
def T3_2_sp : List (List (ℕ × ℕ)) := [[(1, 1), (2, 2), (3, 2), (4, 2), (6, 2), (7, 2), (8, 2), (9, 2), (10, 1), (15, 1), (16, 1), (18, 1), (19, 1), (20, 1), (21, 1), (22, 1), (24, 1), (28, 1), (29, 1), (31, 1), (32, 1), (33, 1)], [(2, 1), (10, 2), (34, 1)], [(0, 1), (1, 2), (2, 1), (3, 2), (4, 2), (5, 2), (6, 2), (7, 2), (8, 1), (9, 1), (10, 1), (11, 2), (15, 1), (16, 1), (17, 1), (18, 1), (19, 1), (20, 2), (21, 2), (22, 1), (23, 1), (24, 1), (28, 1), (29, 1), (30, 1), (31, 1), (32, 1), (33, 2), (34, 2)], [(4, 2), (5, 1), (6, 2), (8, 1), (9, 1), (10, 1), (11, 2), (13, 1), (16, 1), (17, 2), (18, 1), (20, 2), (21, 2), (22, 1), (23, 1), (24, 1), (26, 1), (29, 1), (30, 2), (31, 1), (33, 2), (34, 2), (35, 1)], [(3, 1), (4, 2), (6, 1), (7, 1), (8, 2), (9, 2), (10, 1), (14, 1), (15, 2), (16, 1), (18, 2), (19, 2), (20, 1), (21, 1), (22, 1), (24, 1), (27, 1), (28, 2), (29, 1), (31, 2), (32, 2), (33, 1), (34, 1), (35, 1)], [(3, 1), (10, 2)], [(4, 1), (10, 2)], [(5, 1), (10, 2)], [(6, 1), (10, 2)], [(7, 1), (10, 2)], [(8, 1), (10, 2)], [(9, 1), (10, 2)], [(34, 2), (35, 2)], [(34, 1)], [(12, 1), (35, 1)], [(13, 1), (34, 2), (35, 2)], [(14, 1), (34, 1)], [(15, 1), (35, 1)], [(16, 1), (34, 2), (35, 2)], [(17, 1), (34, 1)], [(18, 1), (35, 1)], [(19, 1), (34, 2), (35, 2)], [(20, 1), (34, 1)], [(21, 1), (35, 1)], [(22, 1), (34, 2), (35, 2)], [(23, 1), (35, 2)], [(24, 1), (34, 1), (35, 1)], [(25, 1), (34, 2)], [(26, 1), (35, 2)], [(27, 1), (34, 1), (35, 1)], [(28, 1), (34, 2)], [(29, 1), (35, 2)], [(30, 1), (34, 1), (35, 1)], [(31, 1), (34, 2)], [(32, 1), (35, 2)], [(33, 1), (34, 1), (35, 1)]]
def M1_sp : List (List (ℕ × ℕ)) := [[(3, 1), (4, 1), (5, 2), (6, 1), (7, 1), (9, 2), (11, 2), (15, 2), (16, 2), (17, 1), (18, 2), (19, 2), (22, 2), (23, 1), (24, 2), (28, 2), (29, 2), (30, 1), (31, 2), (32, 2), (33, 2), (34, 1), (35, 2)], [(3, 2), (4, 2), (6, 2), (7, 2), (8, 2), (9, 1), (10, 1), (15, 1), (16, 1), (18, 1), (19, 1), (20, 1), (21, 1), (22, 1), (24, 1), (28, 1), (29, 1), (31, 1), (32, 1), (33, 2), (34, 2), (35, 1)], [(3, 2), (4, 1), (5, 1), (6, 2), (7, 1), (8, 2), (9, 2), (11, 1), (15, 1), (16, 2), (17, 2), (18, 1), (19, 2), (20, 1), (22, 2), (23, 2), (24, 1), (28, 1), (29, 2), (30, 2), (31, 1), (32, 2), (33, 1), (34, 2), (35, 1)], [(3, 1), (6, 2), (7, 1), (8, 2), (9, 2), (11, 1), (12, 1), (13, 1), (15, 1), (18, 1), (19, 2), (20, 1), (22, 2), (23, 2), (24, 1), (25, 1), (26, 1), (28, 1), (31, 1), (32, 2), (33, 1), (35, 2)], [(3, 1), (5, 1), (7, 1), (9, 2), (11, 2), (13, 1), (14, 1), (15, 2), (16, 2), (17, 2), (19, 2), (22, 2), (23, 1), (24, 2), (26, 1), (27, 1), (28, 2), (29, 2), (30, 2), (32, 2), (35, 2)], [(3, 2), (4, 2), (5, 2), (6, 1), (7, 1), (8, 2), (9, 1), (10, 1), (14, 1), (15, 2), (16, 1), (18, 2), (19, 2), (20, 1), (21, 1), (22, 1), (24, 1), (27, 1), (28, 2), (29, 1), (31, 2), (32, 2), (33, 1), (34, 1), (35, 1)], [(3, 1), (4, 1), (6, 2), (9, 2), (10, 2)], [(4, 1), (5, 1), (7, 2), (9, 2), (10, 2)], [(5, 1), (6, 1), (8, 2), (9, 2), (10, 2)], [(6, 1), (7, 1), (9, 1), (10, 2)], [(7, 1), (8, 1), (9, 2), (10, 1)], [(8, 1), (10, 2), (11, 2)], [(12, 2), (33, 2), (34, 1), (35, 1)], [(13, 2), (33, 1), (34, 1)], [(12, 1), (14, 2), (34, 1), (35, 1)], [(12, 1), (13, 1), (15, 2), (33, 2), (34, 1), (35, 2)], [(13, 1), (14, 1), (16, 2), (33, 1), (34, 1)], [(14, 1), (15, 1), (17, 2), (34, 1), (35, 1)], [(15, 1), (16, 1), (18, 2), (33, 2), (34, 1), (35, 2)], [(16, 1), (17, 1), (19, 2), (33, 1), (34, 1)], [(17, 1), (18, 1), (20, 2), (34, 1), (35, 1)], [(18, 1), (19, 1), (21, 2), (33, 2), (34, 1), (35, 2)], [(19, 1), (20, 1), (22, 2), (33, 1), (34, 1)], [(20, 1), (21, 1), (23, 2), (34, 1), (35, 1)], [(21, 1), (22, 1), (24, 2), (33, 2), (34, 1), (35, 2)], [(22, 1), (23, 1), (25, 2), (34, 2), (35, 1)], [(23, 1), (24, 1), (26, 2), (33, 1), (34, 2), (35, 1)], [(24, 1), (25, 1), (27, 2), (33, 2), (34, 2)], [(25, 1), (26, 1), (28, 2), (34, 2), (35, 2)], [(26, 1), (27, 1), (29, 2), (33, 1), (34, 2), (35, 1)], [(27, 1), (28, 1), (30, 2), (33, 2), (34, 2)], [(28, 1), (29, 1), (31, 2), (34, 2), (35, 2)], [(29, 1), (30, 1), (32, 2), (33, 1), (34, 2), (35, 1)], [(30, 1), (31, 1), (33, 1), (34, 2)], [(31, 1), (32, 1), (34, 1), (35, 2)], [(32, 1), (33, 2), (34, 2)]]
def K1_sp : List (List (ℕ × ℕ)) := [[(3, 2), (5, 2), (6, 1), (7, 1), (8, 1), (11, 2), (12, 2), (13, 1), (16, 2), (17, 2), (18, 1), (19, 2), (21, 1), (22, 2), (24, 2), (26, 2), (27, 2), (28, 2), (29, 1), (30, 2), (32, 2)], [(4, 1), (5, 2), (6, 1), (7, 2), (8, 2), (10, 2), (11, 2), (13, 2), (14, 1), (15, 2), (16, 2), (17, 2), (19, 1), (20, 2), (22, 1), (23, 2), (24, 2), (25, 1), (27, 1), (29, 2), (30, 2), (31, 1)], [(4, 2), (6, 1), (7, 2), (9, 1), (10, 2), (11, 1), (12, 1), (15, 1), (17, 1), (18, 2), (21, 2), (24, 2), (26, 1), (29, 2), (30, 2), (32, 1)], [(4, 2), (5, 1), (6, 2), (7, 2), (9, 2), (11, 1), (13, 1), (14, 2), (15, 1), (16, 1), (17, 1), (19, 2), (20, 1), (22, 2), (23, 1), (24, 1), (25, 2), (27, 2), (29, 1), (30, 1), (31, 2)], [(3, 1), (4, 1), (5, 2), (7, 2), (8, 2), (10, 2), (12, 2), (14, 2), (15, 2), (16, 2), (18, 1), (20, 1), (21, 1), (23, 1), (24, 1), (25, 2), (26, 2), (28, 1), (29, 2), (30, 1), (31, 2), (32, 2)], [(3, 1), (4, 2), (5, 1), (6, 1), (8, 2), (9, 2), (11, 2), (12, 2), (13, 2), (15, 1), (16, 1), (17, 2), (18, 1), (19, 1), (21, 1), (22, 1), (26, 2), (27, 1), (28, 1), (29, 1), (32, 2)], [(3, 2), (4, 1), (8, 2), (11, 1), (13, 2), (14, 2), (15, 2), (17, 1), (19, 1), (20, 1), (22, 1), (23, 1), (24, 2), (25, 2), (27, 1), (28, 2), (29, 1), (30, 2), (31, 2)], [(4, 1), (6, 2), (7, 1), (8, 1), (9, 1), (10, 2), (11, 2), (12, 2), (15, 2), (17, 2), (18, 1), (21, 1), (24, 1), (26, 2), (29, 1), (30, 1), (32, 2)], [(3, 1), (4, 1), (5, 1), (6, 2), (7, 2), (8, 1), (9, 1), (10, 1), (11, 2), (13, 2), (15, 2), (16, 1), (19, 1), (22, 1), (24, 2), (27, 1), (28, 1), (30, 2)], [(0, 2), (1, 2), (3, 1), (4, 2), (5, 1), (6, 1), (8, 1), (10, 2), (13, 1), (16, 1), (17, 2), (19, 2), (23, 2), (24, 1), (25, 1), (26, 1), (29, 1), (30, 2), (32, 2)], [(2, 2), (5, 1), (7, 2), (9, 1), (10, 1), (11, 2), (12, 2), (13, 2), (14, 2), (17, 1), (18, 1), (24, 2), (25, 2), (27, 2), (30, 1), (31, 1)], [(0, 2), (6, 1), (8, 2), (10, 1), (11, 1), (12, 1), (13, 2), (14, 2), (15, 2), (18, 1), (19, 1), (25, 2), (26, 2), (28, 2), (31, 1), (32, 1)], [(0, 2), (1, 1), (3, 2), (4, 1), (5, 2), (6, 1), (11, 2), (12, 2), (13, 2), (16, 2), (17, 1), (18, 2), (23, 1), (24, 2), (28, 1), (29, 2), (30, 1), (31, 2)], [(0, 2), (2, 1), (5, 2), (6, 1), (7, 1), (8, 2), (9, 2), (11, 2), (12, 2), (13, 1), (15, 2), (16, 2), (17, 2), (19, 1), (24, 1), (26, 2), (27, 1), (28, 2), (30, 2), (32, 1)], [(0, 1), (1, 2), (3, 1), (4, 2), (5, 1), (6, 2), (11, 1), (12, 1), (13, 2), (14, 2), (15, 1), (16, 1), (17, 1), (18, 1), (23, 2), (24, 1), (28, 2), (29, 1), (30, 2), (31, 1)], [(0, 1), (2, 2), (5, 1), (6, 2), (7, 2), (8, 1), (9, 1), (11, 1), (12, 1), (13, 2), (14, 1), (16, 2), (17, 1), (18, 2), (19, 2), (24, 2), (26, 1), (27, 2), (28, 1), (30, 1), (32, 2)], [(1, 2), (3, 1), (4, 2), (5, 1), (8, 2), (10, 1), (11, 2), (12, 2), (14, 1), (17, 1), (18, 2), (23, 2), (24, 1), (25, 2), (26, 2), (28, 1), (29, 1), (30, 2), (31, 2), (32, 1)], [(0, 2), (2, 2), (5, 1), (6, 1), (7, 2), (8, 2), (9, 1), (10, 2), (13, 2), (16, 2), (18, 1), (19, 1), (20, 2), (24, 2), (25, 1), (26, 2), (27, 2), (28, 2), (30, 1), (31, 2), (32, 1)], [(0, 1), (1, 1), (3, 2), (4, 1), (5, 2), (6, 2), (8, 2), (10, 1), (13, 1), (15, 1), (18, 2), (21, 2), (23, 1), (24, 2), (25, 2), (26, 2), (29, 2), (30, 1), (32, 1)], [(0, 2), (1, 2), (2, 1), (3, 1), (4, 2), (6, 1), (7, 1), (8, 1), (9, 2), (10, 1), (11, 1), (12, 1), (13, 2), (16, 2), (17, 2), (18, 1), (19, 1), (20, 2), (22, 2), (23, 2), (24, 2), (25, 2), (26, 1), (27, 1), (29, 1), (30, 1), (31, 2), (32, 2)], [(1, 2), (2, 2), (3, 1), (4, 2), (5, 2), (7, 2), (8, 2), (9, 1), (10, 2), (11, 1), (12, 1), (13, 1), (16, 1), (17, 1), (18, 1), (20, 2), (21, 2), (23, 1), (25, 1), (26, 2), (27, 2), (28, 1), (29, 1), (32, 1)], [(1, 2), (2, 2), (3, 1), (4, 2), (5, 2), (7, 2), (8, 2), (9, 1), (10, 2), (11, 1), (12, 1), (13, 2), (14, 1), (15, 2), (18, 1), (19, 2), (20, 2), (21, 2), (22, 2), (23, 2), (24, 2), (25, 1), (26, 2), (27, 2), (28, 1), (29, 1), (32, 1)], [(0, 1), (2, 2), (5, 1), (6, 2), (7, 2), (8, 1), (9, 1), (11, 1), (12, 2), (13, 1), (14, 2), (16, 1), (20, 1), (21, 2), (22, 2), (23, 2), (24, 2), (25, 2), (26, 1), (27, 2), (28, 1), (30, 1), (32, 2)], [(1, 2), (3, 1), (4, 2), (5, 1), (8, 2), (10, 1), (11, 2), (12, 2), (13, 1), (15, 1), (18, 1), (19, 1), (20, 1), (21, 1), (22, 2), (23, 1), (25, 2), (26, 1), (28, 1), (29, 1), (30, 2), (31, 2), (32, 1)], [(0, 1), (1, 2), (2, 2), (3, 1), (4, 2), (5, 2), (6, 2), (7, 2), (9, 1), (10, 1), (12, 1), (14, 1), (15, 2), (16, 1), (17, 2), (19, 2), (21, 1), (22, 1), (23, 1), (24, 2), (25, 1), (27, 1), (28, 2), (29, 1), (31, 2)], [(0, 1), (1, 1), (2, 2), (3, 2), (4, 1), (6, 2), (7, 2), (8, 2), (9, 1), (10, 2), (11, 2), (13, 1), (14, 2), (15, 2), (16, 2), (17, 2), (19, 2), (20, 2), (22, 1), (23, 2), (26, 1), (27, 2), (28, 2), (29, 2), (30, 2), (31, 1), (32, 1)], [(0, 1), (1, 2), (2, 1), (3, 1), (4, 2), (6, 2), (7, 1), (9, 2), (10, 2), (11, 2), (13, 2), (15, 2), (17, 1), (19, 2), (20, 1), (21, 2), (26, 2), (28, 2), (30, 1)], [(0, 2), (2, 2), (5, 1), (6, 1), (7, 2), (8, 2), (9, 1), (10, 2), (12, 2), (13, 1), (14, 1), (15, 1), (18, 2), (19, 1), (20, 2), (21, 1), (22, 2), (25, 2), (26, 1), (27, 1), (28, 1), (31, 2), (32, 1)], [(0, 2), (1, 2), (3, 1), (4, 2), (5, 1), (6, 1), (8, 1), (10, 2), (12, 2), (13, 2), (14, 2), (15, 2), (17, 2), (18, 2), (19, 2), (21, 2), (22, 1), (23, 1), (24, 1), (25, 2), (26, 2), (27, 2), (28, 2), (30, 2), (31, 2), (32, 2)], [(2, 2), (5, 1), (7, 2), (9, 1), (10, 1), (11, 2), (12, 2), (13, 1), (15, 2), (16, 2), (18, 1), (19, 2), (22, 2), (23, 1), (24, 1), (25, 2), (26, 1), (28, 2), (29, 2), (31, 1), (32, 2)], [(0, 1), (1, 2), (3, 1), (4, 2), (5, 1), (6, 2), (11, 1), (15, 2), (16, 1), (17, 2), (18, 1), (23, 2), (24, 1), (28, 2), (29, 1), (30, 2), (31, 1)], [(0, 2), (1, 1), (2, 2), (3, 2), (4, 1), (6, 1), (7, 2), (9, 1), (10, 1), (11, 1), (12, 2), (14, 2), (15, 1), (16, 2), (17, 2), (23, 1), (24, 1), (25, 2), (27, 2), (28, 1), (29, 2), (30, 2)], [(0, 1), (2, 1), (5, 2), (6, 2), (7, 1), (8, 1), (9, 2), (10, 1), (12, 2), (13, 1), (14, 1), (15, 1), (17, 2), (18, 1), (19, 2), (24, 1), (25, 2), (26, 1), (27, 1), (28, 1), (30, 2), (31, 1), (32, 2)]]
def L2_sp : List (List (ℕ × ℕ)) := [[(3, 2), (4, 2), (6, 1), (7, 1), (8, 2), (9, 1), (10, 1), (11, 1), (12, 1), (13, 2), (16, 1), (17, 1), (23, 2), (24, 2), (25, 1), (26, 2), (29, 1), (30, 1)], [(4, 1), (5, 2), (8, 1), (10, 2), (11, 1), (12, 1), (13, 2), (14, 2), (16, 2), (18, 1), (23, 1), (25, 1), (26, 2), (27, 2), (29, 2), (31, 1)], [(4, 1), (5, 1), (6, 2), (7, 1), (10, 2), (11, 2), (12, 1), (14, 2), (15, 2), (16, 1), (19, 1), (23, 2), (25, 1), (27, 2), (28, 2), (29, 1), (32, 1)], [(3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (9, 2), (10, 2), (11, 1), (12, 2), (13, 2), (15, 2), (16, 1), (20, 1), (23, 1), (25, 2), (26, 2), (28, 2), (29, 1), (33, 1)], [(5, 1), (6, 1), (7, 2), (8, 1), (11, 2), (12, 2), (14, 2), (16, 1), (21, 1), (23, 1), (24, 2), (25, 2), (27, 2), (29, 1), (34, 1)], [(3, 2), (6, 2), (8, 1), (9, 1), (11, 1), (12, 1), (15, 2), (16, 2), (22, 1), (23, 1), (24, 2), (25, 1), (28, 2), (29, 2), (35, 1)]]
def L37_sp : List (List (ℕ × ℕ)) := [[(3, 2), (8, 1), (9, 1), (10, 2), (11, 2), (12, 1), (14, 2), (15, 1), (16, 2), (17, 1), (23, 2), (25, 1), (27, 2), (28, 1), (29, 2), (30, 1)], [(3, 1), (4, 1), (5, 1), (6, 2), (7, 2), (9, 2), (10, 1), (11, 1), (12, 1), (13, 1), (14, 2), (18, 1), (23, 2), (24, 2), (25, 1), (26, 1), (27, 2), (31, 1)], [(3, 2), (5, 2), (7, 1), (8, 1), (11, 1), (12, 2), (13, 1), (14, 1), (15, 2), (19, 1), (24, 2), (25, 2), (26, 1), (27, 1), (28, 2), (32, 1)], [(3, 1), (5, 2), (7, 1), (8, 2), (9, 1), (10, 2), (12, 2), (13, 2), (14, 1), (15, 1), (16, 2), (20, 1), (25, 2), (26, 2), (27, 1), (28, 1), (29, 2), (33, 1)], [(3, 2), (4, 1), (6, 2), (8, 2), (11, 1), (12, 1), (13, 2), (14, 1), (15, 2), (21, 1), (23, 2), (25, 1), (26, 2), (27, 1), (28, 2), (34, 1)], [(3, 2), (4, 1), (5, 2), (6, 2), (7, 1), (8, 2), (9, 2), (10, 1), (13, 1), (14, 2), (15, 1), (16, 2), (22, 1), (24, 2), (26, 1), (27, 2), (28, 1), (29, 2), (35, 1)]]

def K1 : Matrix (Fin 33) (Fin 36) (ZMod 3) := matOfNat3 K1_l
def U1 : Matrix (Fin 36) (Fin 33) (ZMod 3) := matOfNat3 U1_l
def L2 : Matrix (Fin 6) (Fin 36) (ZMod 3) := matOfNat3 L2_l
def R2 : Matrix (Fin 36) (Fin 6) (ZMod 3) := matOfNat3 R2_l
def L37 : Matrix (Fin 6) (Fin 36) (ZMod 3) := matOfNat3 L37_l
def R37 : Matrix (Fin 36) (Fin 6) (ZMod 3) := matOfNat3 R37_l

lemma hI36_nat : (matOfNat3 I36_nat_l : Matrix (Fin 36) (Fin 36) (ZMod 3)) = 1 :=
  mat_one_of_eqDiagNat3 I36_nat_l rfl

lemma htwoI36_nat : (matOfNat3 twoI36_nat_l : Matrix (Fin 36) (Fin 36) (ZMod 3)) = (2 : ZMod 3) • 1 :=
  mat_two_of_eqDiagNat3 twoI36_nat_l rfl

lemma sp_eq_T3 : spMatNat3 36 36 T3_sp = matOfNat3 T3m3_l := by
  have h := mat_mul_of_mulSpNat3 36 36 36 T3_sp I36_nat_l T3m3_l rfl rfl
  rwa [hI36_nat, mul_one] at h

lemma sp_eq_T3_2 : spMatNat3 36 36 T3_2_sp = matOfNat3 T3_2_l := by
  have h := mat_mul_of_mulSpNat3 36 36 36 T3_2_sp I36_nat_l T3_2_l rfl rfl
  rwa [hI36_nat, mul_one] at h

lemma sp_eq_M1 : spMatNat3 36 36 M1_sp = matOfNat3 M1_l := by
  have h := mat_mul_of_mulSpNat3 36 36 36 M1_sp I36_nat_l M1_l rfl rfl
  rwa [hI36_nat, mul_one] at h

lemma sp_eq_K1 : spMatNat3 33 36 K1_sp = K1 := by
  have h := mat_mul_of_mulSpNat3 33 36 36 K1_sp I36_nat_l K1_l rfl rfl
  rwa [hI36_nat, Matrix.mul_one] at h

lemma sp_eq_L2 : spMatNat3 6 36 L2_sp = L2 := by
  have h := mat_mul_of_mulSpNat3 6 36 36 L2_sp I36_nat_l L2_l rfl rfl
  rwa [hI36_nat, Matrix.mul_one] at h

lemma sp_eq_L37 : spMatNat3 6 36 L37_sp = L37 := by
  have h := mat_mul_of_mulSpNat3 6 36 36 L37_sp I36_nat_l L37_l rfl rfl
  rwa [hI36_nat, Matrix.mul_one] at h

lemma hT3_eq : T3 = matOfNat3 T3m3_l := by
  ext i j
  simp only [T3, cast3, T, matOfList, matOfNat3, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.of_apply, Int.coe_castRingHom]
  have hlen : T_l.length = 36 := rfl
  exact eqCast3Mats_spec 36 T_l T3m3_l i.1 j.1 rfl (by omega) j.2

lemma hT3_2 : T3 ^ 2 = matOfNat3 T3_2_l := by
  rw [sq, hT3_eq]; nth_rw 1 [← sp_eq_T3]; exact mat_mul_of_mulSpNat3 36 36 36 T3_sp T3m3_l T3_2_l rfl rfl

lemma hT3_3 : T3 ^ 3 = matOfNat3 T3_3_l := by
  rw [pow_succ', hT3_2, hT3_eq, ← sp_eq_T3]; exact mat_mul_of_mulSpNat3 36 36 36 T3_sp T3_2_l T3_3_l rfl rfl

lemma hT3_4 : T3 ^ 4 = matOfNat3 T3_4_l := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, hT3_2]; nth_rw 1 [← sp_eq_T3_2]
  exact mat_mul_of_mulSpNat3 36 36 36 T3_2_sp T3_2_l T3_4_l rfl rfl

lemma hT3_6 : T3 ^ 6 = matOfNat3 T3_6_l := by
  rw [show (6 : ℕ) = 2 + 4 by rfl, pow_add, hT3_2, hT3_4, ← sp_eq_T3_2]
  exact mat_mul_of_mulSpNat3 36 36 36 T3_2_sp T3_4_l T3_6_l rfl rfl

lemma htwoT3_6 : (2 : ZMod 3) • (T3 ^ 6) = matOfNat3 twoT3_6_l := by
  rw [hT3_6]
  ext i j
  simp only [Matrix.smul_apply, matOfNat3, Matrix.of_apply, smul_eq_mul]
  have hlen : T3_6_l.length = 36 := rfl
  have hij := smul2MatsNat3_spec 36 T3_6_l twoT3_6_l i.1 j.1 rfl (by omega) j.2
  rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, ← ZMod.natCast_mod, hij, ZMod.natCast_mod]

lemma hM1 : f1Mat T3 = matOfNat3 M1_l := by
  rw [f1Mat, hT3_2, hT3_3, ← htwoI36_nat]
  rw [mat_add_of_addMatsNat3 36 36 twoI36_nat_l T3_2_l M1_part_l rfl rfl]
  exact mat_add_of_addMatsNat3 36 36 M1_part_l T3_3_l M1_l rfl rfl

lemma hM2 : f1Mat (T3 ^ 2) = matOfNat3 M2_l := by
  have h22 : (T3 ^ 2) ^ 2 = matOfNat3 T3_4_l := by rw [← pow_mul, hT3_4]
  have h23 : (T3 ^ 2) ^ 3 = matOfNat3 T3_6_l := by rw [← pow_mul, hT3_6]
  rw [f1Mat, h22, h23, ← htwoI36_nat]
  rw [mat_add_of_addMatsNat3 36 36 twoI36_nat_l T3_4_l M2_part_l rfl rfl]
  exact mat_add_of_addMatsNat3 36 36 M2_part_l T3_6_l M2_l rfl rfl

lemma hM37_rev : (1 : Matrix (Fin 36) (Fin 36) (ZMod 3)) + T3 ^ 2 + (2 : ZMod 3) • (T3 ^ 6) =
    matOfNat3 M37_rev_l := by
  rw [← hI36_nat, hT3_2, htwoT3_6]
  rw [mat_add_of_addMatsNat3 36 36 I36_nat_l T3_2_l M37_rev_part_l rfl rfl]
  exact mat_add_of_addMatsNat3 36 36 M37_rev_part_l twoT3_6_l M37_rev_l rfl rfl

lemma cert_K1 : K1 * f1Mat T3 * U1 = 1 := by
  rw [Matrix.mul_assoc, hM1]
  have h1 : (matOfNat3 M1_l : Matrix (Fin 36) (Fin 36) (ZMod 3)) * U1 = matOfNat3 M1U1_l := by
    rw [← sp_eq_M1, U1]; exact mat_mul_of_mulSpNat3 36 36 33 M1_sp U1_l M1U1_l rfl rfl
  rw [h1]
  have h2 : K1 * (matOfNat3 M1U1_l : Matrix (Fin 36) (Fin 33) (ZMod 3)) = matOfNat3 I33_l := by
    rw [← sp_eq_K1]; exact mat_mul_of_mulSpNat3 33 36 33 K1_sp M1U1_l I33_l rfl rfl
  rw [h2]
  exact mat_one_of_eqDiagNat3 I33_l rfl

lemma cert_L2 : L2 * f1Mat (T3 ^ 2) = 0 := by
  rw [hM2, ← sp_eq_L2]
  have h1 := mat_mul_of_mulSpNat3 6 36 36 L2_sp M2_l Z6_36_l rfl rfl
  rw [h1]
  exact mat_zero_of_eqZeroNat3Fast Z6_36_l rfl

lemma cert_R2 : L2 * R2 = 1 := by
  rw [← sp_eq_L2]
  have h1 := mat_mul_of_mulSpNat3 6 36 6 L2_sp R2_l I6_l rfl rfl
  change spMatNat3 6 36 L2_sp * matOfNat3 R2_l = 1
  rw [h1]
  exact mat_one_of_eqDiagNat3 I6_l rfl

lemma cert_L37_rev : L37 * ((1 : Matrix (Fin 36) (Fin 36) (ZMod 3)) + T3 ^ 2 + (2 : ZMod 3) • (T3 ^ 6)) = 0 := by
  rw [hM37_rev, ← sp_eq_L37]
  have h1 := mat_mul_of_mulSpNat3 6 36 36 L37_sp M37_rev_l Z6_36_l rfl rfl
  rw [h1]
  exact mat_zero_of_eqZeroNat3Fast Z6_36_l rfl

lemma cert_R37 : L37 * R37 = 1 := by
  rw [← sp_eq_L37]
  have h1 := mat_mul_of_mulSpNat3 6 36 6 L37_sp R37_l I6_l rfl rfl
  change spMatNat3 6 36 L37_sp * matOfNat3 R37_l = 1
  rw [h1]
  exact mat_one_of_eqDiagNat3 I6_l rfl

lemma T3_pow_39 : T3 ^ 39 = 1 := by
  rw [T3, ← map_pow, T_pow_39, map_one]

lemma ring_pow6_2 {α : Type} [Ring α] (x : α) (h : x ^ 39 = 1) :
    x ^ 6 * (x ^ 37) ^ 2 = x ^ 2 := by
  rw [← pow_mul, ← pow_add, show 6 + 37 * 2 = 2 + 39 * 2 by rfl, pow_add, pow_mul, h, one_pow, mul_one]

lemma ring_pow6_3 {α : Type} [Ring α] (x : α) (h : x ^ 39 = 1) :
    x ^ 6 * (x ^ 37) ^ 3 = 1 := by
  rw [← pow_mul, ← pow_add, show 6 + 37 * 3 = 39 * 3 by rfl, pow_mul, h, one_pow]

lemma not_conj_mod3_pos_aux (T3v : Matrix (Fin 36) (Fin 36) (ZMod 3))
    (K1v : Matrix (Fin 33) (Fin 36) (ZMod 3)) (U1v : Matrix (Fin 36) (Fin 33) (ZMod 3))
    (L2v : Matrix (Fin 6) (Fin 36) (ZMod 3)) (R2v : Matrix (Fin 36) (Fin 6) (ZMod 3))
    (hK1 : K1v * f1Mat T3v * U1v = 1) (hL2 : L2v * f1Mat (T3v ^ 2) = 0) (hR2 : L2v * R2v = 1)
    (P Q : Matrix (Fin 36) (Fin 36) (ZMod 3))
    (hQP : Q * P = 1) (hPT : P * T3v = (T3v ^ 2) * P) : False := by
  have hPf : P * f1Mat T3v = f1Mat (T3v ^ 2) * P := by
    have hPT2 : P * T3v ^ 2 = (T3v ^ 2) ^ 2 * P := by
      calc P * T3v ^ 2 = P * (T3v * T3v) := by rw [sq]
        _ = (P * T3v) * T3v := by rw [mul_assoc]
        _ = (T3v ^ 2 * P) * T3v := by rw [hPT]
        _ = T3v ^ 2 * (P * T3v) := by rw [mul_assoc]
        _ = (T3v ^ 2) ^ 2 * P := by rw [hPT, ← mul_assoc, ← sq]
    have hPT3 : P * T3v ^ 3 = (T3v ^ 2) ^ 3 * P := by
      calc P * T3v ^ 3 = P * (T3v ^ 2 * T3v) := by rw [pow_succ]
        _ = (P * T3v ^ 2) * T3v := by rw [mul_assoc]
        _ = ((T3v ^ 2) ^ 2 * P) * T3v := by rw [hPT2]
        _ = (T3v ^ 2) ^ 2 * (P * T3v) := by rw [mul_assoc]
        _ = (T3v ^ 2) ^ 3 * P := by rw [hPT, ← mul_assoc, ← pow_succ]
    simp only [f1Mat, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hPT2, hPT3]
  let phi : (Fin 33 → ZMod 3) × (Fin 6 → ZMod 3) → Fin 36 → ZMod 3 :=
    fun ⟨x, y⟩ => (P * f1Mat T3v * U1v).mulVec x + R2v.mulVec y
  have hinj : Function.Injective phi := by
    intro ⟨x1, y1⟩ ⟨x2, y2⟩ heq
    have heq' : (P * f1Mat T3v * U1v).mulVec (x1 - x2) + R2v.mulVec (y1 - y2) = 0 := by
      simp only [Matrix.mulVec_sub]
      have hsub : phi (x1, y1) - phi (x2, y2) = 0 := sub_eq_zero.mpr heq
      rw [← hsub]
      simp only [phi]
      abel
    have hLmul := congrArg L2v.mulVec heq'
    simp only [Matrix.mulVec_add, Matrix.mulVec_zero, Matrix.mulVec_mulVec] at hLmul
    have hLP : L2v * (P * f1Mat T3v * U1v) = 0 := by
      calc L2v * (P * f1Mat T3v * U1v)
          = L2v * ((P * f1Mat T3v) * U1v) := by rfl
        _ = L2v * ((f1Mat (T3v ^ 2) * P) * U1v) := by rw [hPf]
        _ = ((L2v * f1Mat (T3v ^ 2)) * P) * U1v := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hL2, Matrix.zero_mul, Matrix.zero_mul]
    rw [hLP, Matrix.zero_mulVec, zero_add, hR2, Matrix.one_mulVec] at hLmul
    have hy : y1 = y2 := sub_eq_zero.mp hLmul
    rw [hy, sub_self, Matrix.mulVec_zero, add_zero] at heq'
    have hKmul := congrArg (K1v * Q).mulVec heq'
    simp only [Matrix.mulVec_zero, Matrix.mulVec_mulVec] at hKmul
    have hKQ : (K1v * Q) * (P * f1Mat T3v * U1v) = 1 := by
      rw [← Matrix.mul_assoc (K1v * Q) (P * f1Mat T3v) U1v, ← Matrix.mul_assoc (K1v * Q) P (f1Mat T3v),
          Matrix.mul_assoc K1v Q P, hQP, Matrix.mul_one, hK1]
    rw [hKQ, Matrix.one_mulVec] at hKmul
    have hx : x1 = x2 := sub_eq_zero.mp hKmul
    exact Prod.ext hx hy
  have hcard := Fintype.card_le_of_injective phi hinj
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card] at hcard
  norm_num at hcard

lemma not_conj_mod3_neg_aux (T3v : Matrix (Fin 36) (Fin 36) (ZMod 3))
    (K1v : Matrix (Fin 33) (Fin 36) (ZMod 3)) (U1v : Matrix (Fin 36) (Fin 33) (ZMod 3))
    (L37v : Matrix (Fin 6) (Fin 36) (ZMod 3)) (R37v : Matrix (Fin 36) (Fin 6) (ZMod 3))
    (hT39 : T3v ^ 39 = 1) (hK1 : K1v * f1Mat T3v * U1v = 1)
    (hL37 : L37v * ((1 : Matrix (Fin 36) (Fin 36) (ZMod 3)) + T3v ^ 2 + (2 : ZMod 3) • (T3v ^ 6)) = 0)
    (hR37 : L37v * R37v = 1)
    (P Q : Matrix (Fin 36) (Fin 36) (ZMod 3))
    (hQP : Q * P = 1) (hPT : P * T3v = (T3v ^ 37) * P) : False := by
  have hPf : P * f1Mat T3v = f1Mat (T3v ^ 37) * P := by
    have hPT2 : P * T3v ^ 2 = (T3v ^ 37) ^ 2 * P := by
      calc P * T3v ^ 2 = P * (T3v * T3v) := by rw [sq]
        _ = (P * T3v) * T3v := by rw [mul_assoc]
        _ = (T3v ^ 37 * P) * T3v := by rw [hPT]
        _ = T3v ^ 37 * (P * T3v) := by rw [mul_assoc]
        _ = (T3v ^ 37) ^ 2 * P := by rw [hPT, ← mul_assoc, ← sq]
    have hPT3 : P * T3v ^ 3 = (T3v ^ 37) ^ 3 * P := by
      calc P * T3v ^ 3 = P * (T3v ^ 2 * T3v) := by rw [pow_succ]
        _ = (P * T3v ^ 2) * T3v := by rw [mul_assoc]
        _ = ((T3v ^ 37) ^ 2 * P) * T3v := by rw [hPT2]
        _ = (T3v ^ 37) ^ 2 * (P * T3v) := by rw [mul_assoc]
        _ = (T3v ^ 37) ^ 3 * P := by rw [hPT, ← mul_assoc, ← pow_succ]
    simp only [f1Mat, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hPT2, hPT3]
  have hrev : T3v ^ 6 * f1Mat (T3v ^ 37) =
      (1 : Matrix (Fin 36) (Fin 36) (ZMod 3)) + T3v ^ 2 + (2 : ZMod 3) • (T3v ^ 6) := by
    have h6_2 : T3v ^ 6 * (T3v ^ 37) ^ 2 = T3v ^ 2 := ring_pow6_2 T3v hT39
    have h6_3 : T3v ^ 6 * (T3v ^ 37) ^ 3 = 1 := ring_pow6_3 T3v hT39
    rw [f1Mat, mul_add, mul_add, mul_smul_comm, mul_one, h6_2, h6_3]
    rw [add_comm ((2 : ZMod 3) • T3v ^ 6 + T3v ^ 2) 1, add_assoc (1 : Matrix (Fin 36) (Fin 36) (ZMod 3)) _ _,
        add_comm ((2 : ZMod 3) • T3v ^ 6) (T3v ^ 2), ← add_assoc]
  let phi : (Fin 33 → ZMod 3) × (Fin 6 → ZMod 3) → Fin 36 → ZMod 3 :=
    fun ⟨x, y⟩ => (T3v ^ 6 * P * f1Mat T3v * U1v).mulVec x + R37v.mulVec y
  have hinj : Function.Injective phi := by
    intro ⟨x1, y1⟩ ⟨x2, y2⟩ heq
    have heq' : (T3v ^ 6 * P * f1Mat T3v * U1v).mulVec (x1 - x2) + R37v.mulVec (y1 - y2) = 0 := by
      simp only [Matrix.mulVec_sub]
      have hsub : phi (x1, y1) - phi (x2, y2) = 0 := sub_eq_zero.mpr heq
      rw [← hsub]
      simp only [phi]
      abel
    have hLmul := congrArg L37v.mulVec heq'
    simp only [Matrix.mulVec_add, Matrix.mulVec_zero, Matrix.mulVec_mulVec] at hLmul
    have hLP : L37v * (T3v ^ 6 * P * f1Mat T3v * U1v) = 0 := by
      calc L37v * (T3v ^ 6 * P * f1Mat T3v * U1v)
          = (L37v * (T3v ^ 6 * (P * f1Mat T3v))) * U1v := by simp only [Matrix.mul_assoc]
        _ = (L37v * (T3v ^ 6 * f1Mat (T3v ^ 37)) * P) * U1v := by rw [hPf]; simp only [Matrix.mul_assoc]
        _ = ((L37v * ((1 : Matrix (Fin 36) (Fin 36) (ZMod 3)) + T3v ^ 2 + (2 : ZMod 3) • (T3v ^ 6))) * P) * U1v := by
          rw [hrev]
        _ = 0 := by rw [hL37, Matrix.zero_mul, Matrix.zero_mul]
    rw [hLP, Matrix.zero_mulVec, zero_add, hR37, Matrix.one_mulVec] at hLmul
    have hy : y1 = y2 := sub_eq_zero.mp hLmul
    rw [hy, sub_self, Matrix.mulVec_zero, add_zero] at heq'
    have hKmul := congrArg (K1v * Q * T3v ^ 33).mulVec heq'
    simp only [Matrix.mulVec_zero, Matrix.mulVec_mulVec] at hKmul
    have hKQ : (K1v * Q * T3v ^ 33) * (T3v ^ 6 * P * f1Mat T3v * U1v) = 1 := by
      have h39 : T3v ^ 33 * T3v ^ 6 = 1 := by rw [← pow_add, hT39]
      calc (K1v * Q * T3v ^ 33) * (T3v ^ 6 * P * f1Mat T3v * U1v)
          = ((K1v * Q * (T3v ^ 33 * T3v ^ 6) * P) * f1Mat T3v) * U1v := by simp only [Matrix.mul_assoc]
        _ = ((K1v * (Q * P)) * f1Mat T3v) * U1v := by rw [h39, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = K1v * f1Mat T3v * U1v := by rw [hQP, Matrix.mul_one]
        _ = 1 := hK1
    rw [hKQ, Matrix.one_mulVec] at hKmul
    have hx : x1 = x2 := sub_eq_zero.mp hKmul
    exact Prod.ext hx hy
  have hcard := Fintype.card_le_of_injective phi hinj
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card] at hcard
  norm_num at hcard

lemma no_iso :
    letI := sdGroupInst T T_pow_39
    letI := sdGroupInst H_mat H_mat_pow_39
    IsEmpty (SDGroup T ≃* SDGroup H_mat) := by
  letI := sdGroupInst T T_pow_39
  letI := sdGroupInst H_mat H_mat_pow_39
  refine ⟨fun e => ?_⟩
  let piG : SDGroup T →* Multiplicative ℤ :=
    { toFun := fun x => Multiplicative.ofAdd x.z
      map_one' := rfl
      map_mul' := fun x y => by simp [sd_mul_def, ofAdd_add] }
  let piH : SDGroup H_mat →* Multiplicative ℤ :=
    { toFun := fun x => Multiplicative.ofAdd x.z
      map_one' := rfl
      map_mul' := fun x y => by simp [sd_mul_def, ofAdd_add] }
  have hconjG : ∀ v : Fin 36 → ℤ,
      (⟨0, 1⟩ : SDGroup T) * ⟨v, 0⟩ * (⟨0, 1⟩ : SDGroup T)⁻¹ = ⟨T.mulVec v, 0⟩ := by
    intro v
    refine sd_ext (fun i => ?_) ?_
    · simp [sd_mul_def, sd_inv_def, matPowInt, Matrix.mulVec_mulVec]
    · simp [sd_mul_def, sd_inv_def]
  have hconjH : ∀ w : Fin 36 → ℤ,
      (⟨0, 1⟩ : SDGroup H_mat) * ⟨w, 0⟩ * (⟨0, 1⟩ : SDGroup H_mat)⁻¹ = ⟨H_mat.mulVec w, 0⟩ := by
    intro w
    refine sd_ext (fun i => ?_) ?_
    · simp [sd_mul_def, sd_inv_def, matPowInt, Matrix.mulVec_mulVec]
    · simp [sd_mul_def, sd_inv_def]
  have hpi_T : ∀ v : Fin 36 → ℤ, (e ⟨T.mulVec v, 0⟩).z = (e ⟨v, 0⟩).z := by
    intro v
    have h1 : piH (e ⟨T.mulVec v, 0⟩) = piH (e (⟨0, 1⟩ * ⟨v, 0⟩ * ⟨0, 1⟩⁻¹)) := by
      rw [hconjG v]
    simp only [map_mul, map_inv, mul_assoc] at h1
    have hc : piH (e ⟨v, 0⟩) * (piH (e ⟨0, 1⟩))⁻¹ = (piH (e ⟨0, 1⟩))⁻¹ * piH (e ⟨v, 0⟩) :=
      mul_comm _ _
    rw [hc, ← mul_assoc, mul_inv_cancel, one_mul] at h1
    exact congrArg Multiplicative.toAdd h1
  have hpi_Tpow : ∀ (n : ℕ) (v : Fin 36 → ℤ), (e ⟨(T ^ n).mulVec v, 0⟩).z = (e ⟨v, 0⟩).z := by
    intro n
    induction n with
    | zero => intro v; simp
    | succ n ih =>
      intro v
      rw [pow_succ', ← Matrix.mulVec_mulVec, hpi_T, ih]
  have hsum_z : ∀ (s : Finset ℕ) (v : Fin 36 → ℤ),
      (e ⟨(∑ i ∈ s, T ^ i).mulVec v, 0⟩).z = ∑ i ∈ s, (e ⟨(T ^ i).mulVec v, 0⟩).z := by
    intro s v
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Matrix.zero_mulVec]
      rw [← sd_one_def, map_one]; rfl
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Matrix.add_mulVec, Finset.sum_insert ha]
      have hadd : (⟨(T ^ a).mulVec v + (∑ i ∈ s, T ^ i).mulVec v, 0⟩ : SDGroup T) =
          ⟨(T ^ a).mulVec v, 0⟩ * ⟨(∑ i ∈ s, T ^ i).mulVec v, 0⟩ := by
        refine sd_ext (fun j => ?_) ?_ <;> simp [sd_mul_def, matPowInt_zero]
      rw [hadd, map_mul, sd_mul_def]
      simp [ih]
  have he_z_zero : ∀ v : Fin 36 → ℤ, (e ⟨v, 0⟩).z = 0 := by
    intro v
    have h := hsum_z (Finset.range 39) v
    rw [sum_T_39, Matrix.zero_mulVec] at h
    have h0 : (e ⟨0, 0⟩).z = 0 := by
      rw [← sd_one_def, map_one]; rfl
    rw [h0] at h
    have hconst : (∑ i ∈ Finset.range 39, (e ⟨(T ^ i).mulVec v, 0⟩).z) = 39 * (e ⟨v, 0⟩).z := by
      simp only [hpi_Tpow, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
    rw [hconst] at h
    omega
  have hpi_H : ∀ w : Fin 36 → ℤ, (e.symm ⟨H_mat.mulVec w, 0⟩).z = (e.symm ⟨w, 0⟩).z := by
    intro w
    have h1 : piG (e.symm ⟨H_mat.mulVec w, 0⟩) = piG (e.symm (⟨0, 1⟩ * ⟨w, 0⟩ * ⟨0, 1⟩⁻¹)) := by
      rw [hconjH w]
    simp only [map_mul, map_inv, mul_assoc] at h1
    have hc : piG (e.symm ⟨w, 0⟩) * (piG (e.symm ⟨0, 1⟩))⁻¹ = (piG (e.symm ⟨0, 1⟩))⁻¹ * piG (e.symm ⟨w, 0⟩) :=
      mul_comm _ _
    rw [hc, ← mul_assoc, mul_inv_cancel, one_mul] at h1
    exact congrArg Multiplicative.toAdd h1
  have hpi_Hpow : ∀ (n : ℕ) (w : Fin 36 → ℤ), (e.symm ⟨(H_mat ^ n).mulVec w, 0⟩).z = (e.symm ⟨w, 0⟩).z := by
    intro n
    induction n with
    | zero => intro w; simp
    | succ n ih =>
      intro w
      rw [pow_succ', ← Matrix.mulVec_mulVec, hpi_H, ih]
  have hsum_Hz : ∀ (s : Finset ℕ) (w : Fin 36 → ℤ),
      (e.symm ⟨(∑ i ∈ s, H_mat ^ i).mulVec w, 0⟩).z = ∑ i ∈ s, (e.symm ⟨(H_mat ^ i).mulVec w, 0⟩).z := by
    intro s w
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Matrix.zero_mulVec]
      rw [← sd_one_def, map_one]; rfl
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Matrix.add_mulVec, Finset.sum_insert ha]
      have hadd : (⟨(H_mat ^ a).mulVec w + (∑ i ∈ s, H_mat ^ i).mulVec w, 0⟩ : SDGroup H_mat) =
          ⟨(H_mat ^ a).mulVec w, 0⟩ * ⟨(∑ i ∈ s, H_mat ^ i).mulVec w, 0⟩ := by
        refine sd_ext (fun j => ?_) ?_ <;> simp [sd_mul_def, matPowInt_zero]
      rw [hadd, map_mul, sd_mul_def]
      simp [ih]
  have he_symm_z_zero : ∀ w : Fin 36 → ℤ, (e.symm ⟨w, 0⟩).z = 0 := by
    intro w
    have h := hsum_Hz (Finset.range 39) w
    rw [sum_H_39, Matrix.zero_mulVec] at h
    have h0 : (e.symm ⟨0, 0⟩).z = 0 := by
      rw [← sd_one_def, map_one]; rfl
    rw [h0] at h
    have hconst : (∑ i ∈ Finset.range 39, (e.symm ⟨(H_mat ^ i).mulVec w, 0⟩).z) = 39 * (e.symm ⟨w, 0⟩).z := by
      simp only [hpi_Hpow, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
    rw [hconst] at h
    omega
  let psi : (Fin 36 → ℤ) →+ (Fin 36 → ℤ) :=
    { toFun := fun v => (e ⟨v, 0⟩).v
      map_zero' := by
        change (e ⟨0, 0⟩).v = 0
        rw [← sd_one_def, map_one]; rfl
      map_add' := fun u v => by
        have hadd : (⟨u + v, 0⟩ : SDGroup T) = ⟨u, 0⟩ * ⟨v, 0⟩ := by
          refine sd_ext (fun j => ?_) ?_ <;> simp [sd_mul_def, matPowInt_zero]
        rw [hadd, map_mul, sd_mul_def, he_z_zero u, matPowInt_zero, Matrix.one_mulVec] }
  let psiInv : (Fin 36 → ℤ) →+ (Fin 36 → ℤ) :=
    { toFun := fun w => (e.symm ⟨w, 0⟩).v
      map_zero' := by
        change (e.symm ⟨0, 0⟩).v = 0
        rw [← sd_one_def, map_one]; rfl
      map_add' := fun u w => by
        have hadd : (⟨u + w, 0⟩ : SDGroup H_mat) = ⟨u, 0⟩ * ⟨w, 0⟩ := by
          refine sd_ext (fun j => ?_) ?_ <;> simp [sd_mul_def, matPowInt_zero]
        rw [hadd, map_mul, sd_mul_def, he_symm_z_zero u, matPowInt_zero, Matrix.one_mulVec] }
  have hpsi_inv : ∀ w, psi (psiInv w) = w := by
    intro w
    have h1 : (⟨psiInv w, 0⟩ : SDGroup T) = e.symm ⟨w, 0⟩ := by
      refine sd_ext (fun j => ?_) ?_
      · rfl
      · exact (he_symm_z_zero w).symm
    change (e ⟨psiInv w, 0⟩).v = w
    rw [h1, e.apply_symm_apply]
  have hpsiInv_psi : ∀ v, psiInv (psi v) = v := by
    intro v
    have h1 : (⟨psi v, 0⟩ : SDGroup H_mat) = e ⟨v, 0⟩ := by
      refine sd_ext (fun j => ?_) ?_
      · rfl
      · exact (he_z_zero v).symm
    change (e.symm ⟨psi v, 0⟩).v = v
    rw [h1, e.symm_apply_apply]
  let P_int : Matrix (Fin 36) (Fin 36) ℤ := Matrix.of (fun i j => psi (Pi.single j 1) i)
  let Q_int : Matrix (Fin 36) (Fin 36) ℤ := Matrix.of (fun i j => psiInv (Pi.single j 1) i)
  have hP_mulVec : ∀ v, P_int.mulVec v = psi v := by
    intro v
    have hv : v = ∑ j : Fin 36, v j • Pi.single j 1 := by
      ext i; simp [Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    have hsm : (∑ j : Fin 36, psi (v j • Pi.single j 1)) = ∑ j : Fin 36, v j • psi (Pi.single j 1) :=
      Finset.sum_congr rfl fun j _ => map_zsmul psi (v j) (Pi.single j 1)
    rw [hsm]
    ext i
    simp [P_int, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hQ_mulVec : ∀ w, Q_int.mulVec w = psiInv w := by
    intro w
    have hw : w = ∑ j : Fin 36, w j • Pi.single j 1 := by
      ext i; simp [Pi.single_apply]
    conv_rhs => rw [hw, map_sum]
    have hsm : (∑ j : Fin 36, psiInv (w j • Pi.single j 1)) = ∑ j : Fin 36, w j • psiInv (Pi.single j 1) :=
      Finset.sum_congr rfl fun j _ => map_zsmul psiInv (w j) (Pi.single j 1)
    rw [hsm]
    ext i
    simp [Q_int, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hPQ : P_int * Q_int = 1 := by
    ext i j
    have hv := congrFun (hpsi_inv (Pi.single j 1)) i
    rw [← hQ_mulVec, ← hP_mulVec, Matrix.mulVec_mulVec] at hv
    simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply] using hv
  have hQP : Q_int * P_int = 1 := by
    ext i j
    have hv := congrFun (hpsiInv_psi (Pi.single j 1)) i
    rw [← hP_mulVec, ← hQ_mulVec, Matrix.mulVec_mulVec] at hv
    simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply] using hv
  let c : ℤ := (e ⟨0, 1⟩).z
  let d : ℤ := (e.symm ⟨0, 1⟩).z
  have hpiH_general : ∀ x : SDGroup T, (e x).z = x.z * c := by
    intro x
    have hx : x = ⟨x.v, 0⟩ * ⟨0, 1⟩ ^ x.z := by
      refine sd_ext (fun j => ?_) ?_ <;> simp [sd_z_zpow T T_pow_39, sd_mul_def, matPowInt_zero]
    have h := congrArg piH (congrArg e hx)
    simp only [map_mul, map_zpow] at h
    have hz0 : piH (e ⟨x.v, 0⟩) = 1 := by
      change Multiplicative.ofAdd (e ⟨x.v, 0⟩).z = 1
      rw [he_z_zero]; rfl
    rw [hz0, one_mul] at h
    have ht := congrArg Multiplicative.toAdd h
    rw [toAdd_zpow, zsmul_eq_mul] at ht
    exact ht
  have hpiG_general : ∀ y : SDGroup H_mat, (e.symm y).z = y.z * d := by
    intro y
    have hy : y = ⟨y.v, 0⟩ * ⟨0, 1⟩ ^ y.z := by
      refine sd_ext (fun j => ?_) ?_ <;> simp [sd_z_zpow H_mat H_mat_pow_39, sd_mul_def, matPowInt_zero]
    have h := congrArg piG (congrArg e.symm hy)
    simp only [map_mul, map_zpow] at h
    have hz0 : piG (e.symm ⟨y.v, 0⟩) = 1 := by
      change Multiplicative.ofAdd (e.symm ⟨y.v, 0⟩).z = 1
      rw [he_symm_z_zero]; rfl
    rw [hz0, one_mul] at h
    have ht := congrArg Multiplicative.toAdd h
    rw [toAdd_zpow, zsmul_eq_mul] at ht
    exact ht
  have hcd : c * d = 1 := by
    have h := hpiG_general (e ⟨0, 1⟩)
    rw [e.symm_apply_apply] at h
    simpa [c, d] using h.symm
  have hc_pm : c = 1 ∨ c = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hcd
  have hconj_eq : ∀ v : Fin 36 → ℤ, psi (T.mulVec v) = (matPowInt H_mat c).mulVec (psi v) := by
    intro v
    have h1 : e ⟨T.mulVec v, 0⟩ = e ⟨0, 1⟩ * e ⟨v, 0⟩ * (e ⟨0, 1⟩)⁻¹ := by
      rw [← hconjG v, map_mul, map_mul, map_inv]
    have hv0 : e ⟨v, 0⟩ = ⟨psi v, 0⟩ := by
      refine sd_ext (fun j => ?_) ?_
      · rfl
      · exact he_z_zero v
    have hTv0 : e ⟨T.mulVec v, 0⟩ = ⟨psi (T.mulVec v), 0⟩ := by
      refine sd_ext (fun j => ?_) ?_
      · rfl
      · exact he_z_zero _
    rw [hTv0, hv0] at h1
    have hc_eq : e ⟨0, 1⟩ = ⟨(e ⟨0, 1⟩).v, c⟩ := rfl
    rw [hc_eq] at h1
    have hprod : (⟨(e ⟨0, 1⟩).v, c⟩ : SDGroup H_mat) * ⟨psi v, 0⟩ * (⟨(e ⟨0, 1⟩).v, c⟩)⁻¹ =
        ⟨(matPowInt H_mat c).mulVec (psi v), 0⟩ := by
      refine sd_ext (fun j => ?_) ?_
      · simp only [sd_mul_def (hM := H_mat_pow_39), sd_inv_def (hM := H_mat_pow_39),
          add_zero, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
          matPowInt_neg_mul H_mat H_mat_pow_39, Matrix.one_mulVec,
          Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
        ring
      · simp [sd_mul_def (hM := H_mat_pow_39), sd_inv_def (hM := H_mat_pow_39)]
    rw [hprod] at h1
    exact congrArg SDGroup.v h1
  have hPT_int : ∀ k : ℕ, matPowInt H_mat c = T ^ k → P_int * T = (T ^ k) * P_int := by
    intro k hk
    ext i j
    have hv := congrFun (hconj_eq (Pi.single j 1)) i
    rw [← hP_mulVec, ← hP_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hk] at hv
    simpa [Matrix.mulVec_single] using hv
  rcases hc_pm with hc1 | hcm1
  · have hk2 : matPowInt H_mat c = T ^ 2 := by
      rw [hc1]; simp [matPowInt, H_mat]
    have hPT2 := hPT_int 2 hk2
    exact not_conj_mod3_pos_aux T3 K1 U1 L2 R2 cert_K1 cert_L2 cert_R2 (cast3 P_int) (cast3 Q_int)
      (by rw [← map_mul, hQP, map_one])
      (by rw [T3, ← map_mul, hPT2, map_mul, map_pow])
  · have hk37 : matPowInt H_mat c = T ^ 37 := by
      rw [hcm1]
      simp only [matPowInt, H_mat]
      have hmod : ((-1 : ℤ) % 39).toNat = 38 := by decide
      rw [hmod, ← pow_mul]
      have h76 : 2 * 38 = 39 + 37 := rfl
      rw [h76, pow_add, T_pow_39, one_mul]
    have hPT37 := hPT_int 37 hk37
    exact not_conj_mod3_neg_aux T3 K1 U1 L37 R37 T3_pow_39 cert_K1 cert_L37_rev cert_R37 (cast3 P_int) (cast3 Q_int)
      (by rw [← map_mul, hQP, map_one])
      (by rw [T3, ← map_mul, hPT37, map_mul, map_pow])

end ProofMo120315

theorem OMA.solution : type_of% @OMA.S_mo_120315.main := by
  letI := ProofMo120315.sdGroupInst ProofMo120315.T ProofMo120315.T_pow_39
  letI := ProofMo120315.sdGroupInst ProofMo120315.H_mat ProofMo120315.H_mat_pow_39
  exact ⟨ProofMo120315.SDGroup ProofMo120315.T, ProofMo120315.SDGroup ProofMo120315.H_mat,
    _, _,
    ProofMo120315.sd_fg ProofMo120315.T ProofMo120315.T_pow_39,
    ProofMo120315.sd_fg ProofMo120315.H_mat ProofMo120315.H_mat_pow_39,
    ProofMo120315.sd_torsion_free ProofMo120315.T ProofMo120315.T_pow_39,
    ProofMo120315.sd_torsion_free ProofMo120315.H_mat ProofMo120315.H_mat_pow_39,
    ProofMo120315.sd_virtually_abelian ProofMo120315.T ProofMo120315.T_pow_39,
    ProofMo120315.sd_virtually_abelian ProofMo120315.H_mat ProofMo120315.H_mat_pow_39,
    ProofMo120315.no_iso, ⟨ProofMo120315.crossIso.symm⟩⟩

