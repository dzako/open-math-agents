import OMAReductions.R_oeis_a111151_R1
import Mathlib

theorem foldOr_bit (f : ℕ → ℕ) (i : ℕ) : ∀ (l : List ℕ) (a : ℕ),
    (l.foldl (fun acc q => acc ||| f q) a).testBit i = true ↔ a.testBit i = true ∨ ∃ q ∈ l, (f q).testBit i = true := by
  intro l
  induction l with
  | nil => intro a; simp
  | cons q l ih =>
    intro a
    simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨r, hr, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨q, Or.inl rfl, h⟩
      · exact Or.inr ⟨r, Or.inr hr, h⟩
    · rintro (h | ⟨r, (rfl | hr), h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨r, hr, h⟩


def orS (S : List ℕ) : ℕ := S.foldl (fun a p => a ||| 2 ^ p) 0

theorem orS_bit (S : List ℕ) (i : ℕ) : (orS S).testBit i = true ↔ i ∈ S := by
  have := foldOr_bit (fun p => 2 ^ p) i S 0
  unfold orS
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, Nat.testBit_two_pow, decide_eq_true_eq] at this
  rw [this]
  constructor
  · rintro ⟨q, hq, rfl⟩; exact hq
  · intro h; exact ⟨i, h, rfl⟩

def sortedB : List ℕ → Bool
  | a :: b :: t => decide (a < b) && sortedB (b :: t)
  | _ => true

theorem sortedB_pw : ∀ S : List ℕ, sortedB S = true → S.Pairwise (· < ·) := by
  intro S
  induction S with
  | nil => intro _; exact List.Pairwise.nil
  | cons a t ih =>
    intro h
    cases t with
    | nil => exact List.pairwise_singleton _ _
    | cons b t =>
      simp only [sortedB, Bool.and_eq_true, decide_eq_true_eq] at h
      have ih' := ih h.2
      refine List.pairwise_cons.2 ⟨?_, ih'⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h.1
      · exact lt_trans h.1 ((List.pairwise_cons.1 ih').1 x hx)

theorem sortedB_nodup (S : List ℕ) (h : sortedB S = true) : S.Nodup :=
  (sortedB_pw S h).imp (fun h => ne_of_lt h)


def addSet (A : List ℕ) (B : ℕ) : ℕ := A.foldl (fun acc a => acc ||| (B <<< a)) 0

theorem addSet_bit (A : List ℕ) (B i : ℕ) :
    (addSet A B).testBit i = true ↔ ∃ a ∈ A, a ≤ i ∧ B.testBit (i - a) = true := by
  have := foldOr_bit (fun a => B <<< a) i A 0
  unfold addSet
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at this
  rw [this]

def L2 : List ℕ := (List.range 548).map (fun a => a ^ 2)
def L3 : List ℕ := (List.range 67).map (fun a => a ^ 3)
def L4 : List ℕ := (List.range 24).map (fun a => a ^ 4)
def L5 : List ℕ := (List.range 13).map (fun a => a ^ 5)

def Rm : ℕ := addSet L5 (addSet L4 (addSet L2 (orS L3)))

def excL : List ℕ := [15, 23, 55, 62, 71, 471, 478, 510, 646, 806, 839, 879, 939, 1023, 1063, 1287, 2127, 5135, 6811, 7499, 9191, 26471]

theorem Rm_check : Rm % 2 ^ 300001 = (2 ^ 300001 - 1) ^^^ orS excL := by decide +kernel

theorem Rm_bit (n : ℕ) : Rm.testBit n = true ↔ ∃ d ∈ L5, ∃ c ∈ L4, ∃ a ∈ L2, ∃ b ∈ L3, d + (c + (a + b)) = n := by
  unfold Rm
  rw [addSet_bit]
  constructor
  · rintro ⟨d, hd, h1, h2⟩
    rw [addSet_bit] at h2
    obtain ⟨c, hc, h3, h4⟩ := h2
    rw [addSet_bit] at h4
    obtain ⟨a, ha, h5, h6⟩ := h4
    rw [orS_bit] at h6
    exact ⟨d, hd, c, hc, a, ha, _, h6, by omega⟩
  · rintro ⟨d, hd, c, hc, a, ha, b, hb, h⟩
    refine ⟨d, hd, by omega, ?_⟩
    rw [addSet_bit]
    refine ⟨c, hc, by omega, ?_⟩
    rw [addSet_bit]
    refine ⟨a, ha, by omega, ?_⟩
    rw [orS_bit]
    have : n - d - c - a = b := by omega
    rw [show n - d - (c) - a = b from this]
    exact hb

theorem pow_iff (n : ℕ) (hn : n ≤ 300000) :
    (∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = n) ↔ Rm.testBit n = true := by
  rw [Rm_bit]
  constructor
  · rintro ⟨a, b, c, d, h⟩
    have ha : a < 548 := by
      by_contra hc; have hc := not_lt.1 hc
      have : 548 ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hc 2
      have : 0 ≤ b ^ 3 + c ^ 4 + d ^ 5 := Nat.zero_le _
      omega
    have hb : b < 67 := by
      by_contra hc; have hc := not_lt.1 hc
      have : 67 ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left hc 3
      omega
    have hc4 : c < 24 := by
      by_contra hc; have hc := not_lt.1 hc
      have : 24 ^ 4 ≤ c ^ 4 := Nat.pow_le_pow_left hc 4
      omega
    have hd : d < 13 := by
      by_contra hc; have hc := not_lt.1 hc
      have : 13 ^ 5 ≤ d ^ 5 := Nat.pow_le_pow_left hc 5
      omega
    refine ⟨d ^ 5, ?_, c ^ 4, ?_, a ^ 2, ?_, b ^ 3, ?_, by omega⟩
    · simp only [L5, List.mem_map, List.mem_range]; exact ⟨d, hd, rfl⟩
    · simp only [L4, List.mem_map, List.mem_range]; exact ⟨c, hc4, rfl⟩
    · simp only [L2, List.mem_map, List.mem_range]; exact ⟨a, ha, rfl⟩
    · simp only [L3, List.mem_map, List.mem_range]; exact ⟨b, hb, rfl⟩
  · rintro ⟨d, hd, c, hc, a, ha, b, hb, h⟩
    simp only [L5, L4, L2, L3, List.mem_map, List.mem_range] at hd hc ha hb
    obtain ⟨d', _, rfl⟩ := hd
    obtain ⟨c', _, rfl⟩ := hc
    obtain ⟨a', _, rfl⟩ := ha
    obtain ⟨b', _, rfl⟩ := hb
    exact ⟨a', b', c', d', by omega⟩

theorem OMA.solution : OMA.R_oeis_a111151_R1.H1 := by
  intro n hn
  have hchk := congrArg (fun x => x.testBit n) Rm_check
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_two_pow_sub_one] at hchk
  have hlt : n < 300001 := by omega
  rw [pow_iff n hn]
  have hexc : n ∈ ({15, 23, 55, 62, 71, 471, 478, 510, 646, 806, 839, 879, 939, 1023, 1063, 1287, 2127, 5135,
        6811, 7499, 9191, 26471} : Set ℕ) ↔ n ∈ excL := by simp [excL]
  rw [hexc]
  have hmem := orS_bit excL n
  simp only [hlt, decide_true, Bool.true_and] at hchk
  cases hb : Rm.testBit n <;> cases ho : (orS excL).testBit n <;> rw [ho] at hmem <;> simp [hb, ho] at hchk ⊢ <;> tauto
