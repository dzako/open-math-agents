import OMAReductions.R_oeis_a372078_R1

/-!
The certificate gives the first 333 terms in chronological order. Each new term is
checked against the greedy rule and all smaller candidates. For each prime in the
given range, a second check certifies the index of its first divisible term.
-/

namespace A372078Certificate

private def seq : List ℕ := [
  1, 2, 3, 4, 9, 8, 15, 14, 5, 6, 7, 10, 21, 16,
  25, 12, 35, 18, 49, 20, 27, 22, 39, 11, 13, 24, 55, 26,
  33, 28, 45, 32, 51, 38, 17, 19, 30, 77, 34, 57, 40, 63,
  44, 65, 36, 85, 42, 95, 46, 75, 23, 48, 91, 50, 69, 52,
  81, 56, 87, 62, 29, 31, 54, 115, 58, 93, 64, 99, 68, 105,
  74, 117, 37, 60, 119, 66, 125, 72, 121, 70, 111, 76, 123, 80,
  41, 78, 133, 82, 129, 88, 43, 84, 143, 86, 135, 92, 141, 98,
  47, 90, 161, 94, 145, 96, 155, 102, 169, 100, 147, 104, 153, 106,
  165, 53, 108, 175, 114, 185, 112, 159, 110, 171, 116, 177, 122, 59,
  61, 118, 183, 124, 187, 120, 203, 128, 189, 130, 201, 136, 67, 126,
  205, 132, 215, 134, 195, 142, 207, 71, 138, 209, 140, 213, 146, 217,
  73, 144, 221, 148, 219, 152, 225, 154, 235, 156, 245, 158, 231, 79,
  150, 247, 160, 237, 164, 243, 166, 253, 83, 162, 259, 170, 249, 172,
  255, 176, 261, 178, 265, 89, 168, 275, 174, 287, 180, 289, 182, 267,
  184, 273, 188, 279, 190, 291, 196, 97, 186, 295, 192, 299, 194, 285,
  202, 297, 101, 198, 301, 200, 303, 206, 305, 103, 204, 319, 208, 309,
  212, 315, 214, 323, 107, 210, 341, 216, 325, 218, 321, 109, 220, 327,
  224, 333, 226, 329, 113, 222, 335, 228, 343, 230, 339, 232, 345, 236,
  351, 238, 355, 234, 361, 240, 371, 242, 357, 244, 363, 248, 365, 246,
  377, 250, 369, 254, 375, 127, 252, 391, 256, 381, 260, 387, 262, 385,
  131, 258, 395, 264, 403, 266, 393, 268, 399, 272, 405, 274, 407, 137,
  270, 413, 276, 415, 278, 411, 139, 280, 417, 284, 423, 286, 425, 282,
  427, 288, 437, 290, 429, 292, 435, 296, 441, 298, 445, 149, 294, 451,
  300, 469, 302, 447, 151, 304, 453, 308, 459, 310, 471]

private theorem seq_length : seq.length = 333 := by decide +kernel

/-- A bit at position `y` records that `y` has appeared in the history. -/
private def usedMask : List ℕ → ℕ
  | [] => 0
  | x :: xs => 2 ^ x ||| usedMask xs

private theorem usedMask_spec (xs : List ℕ) (y : ℕ) :
    (usedMask xs).testBit y = true ↔ y ∈ xs := by
  induction xs with
  | nil => simp [usedMask]
  | cons x xs ih =>
    simp only [usedMask, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, ih, List.mem_cons]
    rw [eq_comm (a := x) (b := y)]

/-- Testing coprimality against the product detects a common factor with any older term. -/
private def eligibleB (mask prev product y : ℕ) : Bool :=
  decide (mask.testBit y = false ∧ 0 < y ∧ y.Coprime prev ∧ ¬y.Coprime product)

private theorem eligibleB_spec (prev : ℕ) (rest : List ℕ) (y : ℕ) :
    eligibleB (usedMask (prev :: rest)) prev rest.prod y = true ↔
      0 < y ∧ y ∉ prev :: rest ∧ y.Coprime prev ∧ ∃ x ∈ rest, ¬y.Coprime x := by
  have hbit : (usedMask (prev :: rest)).testBit y = false ↔ y ∉ prev :: rest :=
    Bool.eq_false_iff.trans (not_congr (usedMask_spec _ _))
  simp only [eligibleB, decide_eq_true_eq, hbit, Nat.coprime_list_prod_right_iff,
    not_forall]
  tauto

private def stepOK (hist : List ℕ) (m : ℕ) : Bool :=
  match hist with
  | [] => false
  | prev :: rest =>
    let test := eligibleB (usedMask (prev :: rest)) prev rest.prod
    test m && (List.range m).all (fun y => !(test y))

private theorem stepOK_sound {hist : List ℕ} {m : ℕ} (h : stepOK hist m = true) :
    OMA.S_oeis_a372078.next hist = m := by
  cases hist with
  | nil => simp [stepOK] at h
  | cons prev rest =>
    simp only [stepOK, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      Bool.not_eq_true', Bool.eq_false_iff] at h
    have hm := (eligibleB_spec prev rest m).mp h.1
    rw [OMA.S_oeis_a372078.next]
    refine le_antisymm (Nat.sInf_le hm) (le_csInf ⟨m, hm⟩ ?_)
    intro y hy
    exact le_of_not_gt fun hlt => h.2 y hlt ((eligibleB_spec prev rest y).mpr hy)

private def checkAt (k : ℕ) : Bool :=
  stepOK (seq.take (k + 3)).reverse (seq[k + 3]?.getD 0)

private def checkBlock (start : ℕ) : Bool :=
  (List.range' start 30).all checkAt

private theorem checked_in_block {start k : ℕ} (h : checkBlock start = true)
    (hlo : start ≤ k) (hhi : k < start + 30) : checkAt k = true :=
  List.all_eq_true.mp h k (List.mem_range'_1.mpr ⟨hlo, hhi⟩)

private theorem next_eq (k : ℕ) (hk : k < 330) :
    OMA.S_oeis_a372078.next (seq.take (k + 3)).reverse = seq[k + 3]?.getD 0 := by
  have h0 : checkBlock 0 = true := by decide +kernel
  have h30 : checkBlock 30 = true := by decide +kernel
  have h60 : checkBlock 60 = true := by decide +kernel
  have h90 : checkBlock 90 = true := by decide +kernel
  have h120 : checkBlock 120 = true := by decide +kernel
  have h150 : checkBlock 150 = true := by decide +kernel
  have h180 : checkBlock 180 = true := by decide +kernel
  have h210 : checkBlock 210 = true := by decide +kernel
  have h240 : checkBlock 240 = true := by decide +kernel
  have h270 : checkBlock 270 = true := by decide +kernel
  have h300 : checkBlock 300 = true := by decide +kernel
  apply stepOK_sound
  change checkAt k = true
  by_cases hk0 : k < 30
  · exact checked_in_block h0 (by omega) hk0
  by_cases hk30 : k < 60
  · exact checked_in_block h30 (by omega) hk30
  by_cases hk60 : k < 90
  · exact checked_in_block h60 (by omega) hk60
  by_cases hk90 : k < 120
  · exact checked_in_block h90 (by omega) hk90
  by_cases hk120 : k < 150
  · exact checked_in_block h120 (by omega) hk120
  by_cases hk150 : k < 180
  · exact checked_in_block h150 (by omega) hk150
  by_cases hk180 : k < 210
  · exact checked_in_block h180 (by omega) hk180
  by_cases hk210 : k < 240
  · exact checked_in_block h210 (by omega) hk210
  by_cases hk240 : k < 270
  · exact checked_in_block h240 (by omega) hk240
  by_cases hk270 : k < 300
  · exact checked_in_block h270 (by omega) hk270
  exact checked_in_block h300 (by omega) hk

open OMA.S_oeis_a372078 (L a)

private theorem history_extends {k n : ℕ} (h : k ≤ n) :
    (L k).reverse <+: (L n).reverse := by
  induction h with
  | refl => exact List.prefix_refl _
  | @step t _ ih =>
    change (L k).reverse <+: (OMA.S_oeis_a372078.next (L t) :: L t).reverse
    rw [List.reverse_cons]
    exact List.prefix_append_of_prefix ih

private theorem term_of_trace (xs : List ℕ) (len : xs.length = 333)
    (seed : xs.take 3 = [1, 2, 3])
    (trace : ∀ k, k < 330 →
      OMA.S_oeis_a372078.next (xs.take (k + 3)).reverse = xs[k + 3]?.getD 0)
    {n : ℕ} (hn : 0 < n) (hle : n ≤ 333) : a n = xs[n - 1]?.getD 0 := by
  have prefix_correct (k : ℕ) (hk : k ≤ 330) : (L k).reverse = xs.take (k + 3) := by
    induction k with
    | zero => exact seed.symm
    | succ k ih =>
      have hk' : k < 330 := by omega
      have prev := ih (by omega)
      have hrev : L k = (xs.take (k + 3)).reverse := by rw [← prev, List.reverse_reverse]
      have hindex : k + 3 < xs.length := by omega
      change (OMA.S_oeis_a372078.next (L k) :: L k).reverse = xs.take ((k + 3) + 1)
      rw [List.reverse_cons, prev, hrev, trace k hk', List.getElem?_eq_getElem hindex]
      exact (List.take_succ_eq_append_getElem hindex).symm
  obtain ⟨suffix, hsuffix⟩ := history_extends (k := n - 3) (n := n) (by omega)
  have hi : n - 1 < n - 3 + 3 := by omega
  have hi' : n - 1 < (xs.take (n - 3 + 3)).length := by
    simp only [List.length_take, len]
    omega
  rw [a, List.getD_eq_getElem?_getD, ← hsuffix, prefix_correct (n - 3) (by omega),
    List.getElem?_append_left hi', List.getElem?_take_of_lt hi]

private theorem term_eq {n : ℕ} (hn : 0 < n) (hle : n ≤ 333) :
    a n = seq[n - 1]?.getD 0 := by
  exact term_of_trace seq seq_length rfl next_eq hn hle

private def reportedPrimes : Finset ℕ :=
  {5, 13, 17, 29, 41, 43, 47, 59, 67, 97, 157}

/-- The one-based index of the first multiple of each prime in the finite range. -/
private def firstHit : ℕ → ℕ
  | 5 => 7
  | 7 => 8
  | 11 => 22
  | 13 => 23
  | 17 => 33
  | 19 => 34
  | 23 => 49
  | 29 => 59
  | 31 => 60
  | 37 => 71
  | 41 => 83
  | 43 => 89
  | 47 => 97
  | 53 => 112
  | 59 => 124
  | 61 => 125
  | 67 => 137
  | 71 => 146
  | 73 => 153
  | 79 => 166
  | 83 => 175
  | 89 => 186
  | 97 => 202
  | 101 => 211
  | 103 => 218
  | 107 => 227
  | 109 => 234
  | 113 => 241
  | 127 => 270
  | 131 => 279
  | 137 => 292
  | 139 => 299
  | 149 => 318
  | 151 => 325
  | 157 => 333
  | _ => 0

private def entry (n : ℕ) : ℕ := (seq[n - 1]?).getD 0

private theorem primeRows : ∀ p : Fin 158,
    ((p.val.Prime ∧ 3 < p.val) →
      1 < firstHit p ∧ firstHit p ≤ 333 ∧ p.val ∣ entry (firstHit p) ∧
      (seq.take (firstHit p - 1)).all (fun x => decide (¬p.val ∣ x)) = true ∧
      ((2 ∣ entry (firstHit p - 1) ∧ ¬3 ∣ entry (firstHit p - 1)) ↔
        p.val ∈ reportedPrimes)) ∧
    (p.val ∈ reportedPrimes → p.val.Prime ∧ 3 < p.val) := by
  decide +kernel

private theorem classify
    (term : ∀ {n : ℕ}, 0 < n → n ≤ 333 → OMA.S_oeis_a372078.a n = (seq[n-1]?).getD 0) :
    OMA.R_oeis_a372078_R1.H1 := by
  intro p hp
  change (p.Prime ∧ 3 < p ∧ ∃ n, 0 < n ∧ p ∣ OMA.S_oeis_a372078.a n ∧
    (∀ i, 0 < i → i < n → ¬p ∣ OMA.S_oeis_a372078.a i) ∧
    2 ∣ OMA.S_oeis_a372078.a (n-1) ∧ ¬3 ∣ OMA.S_oeis_a372078.a (n-1)) ↔
      p ∈ reportedPrimes
  obtain ⟨row, listed⟩ := primeRows ⟨p, by omega⟩
  change (p.Prime ∧ 3 < p → _) at row
  change (p ∈ reportedPrimes → p.Prime ∧ 3 < p) at listed
  by_cases h : p.Prime ∧ 3 < p
  · obtain ⟨hj, hjb, hd, hearly, hclass⟩ := row h
    change 1 < firstHit p at hj
    change firstHit p ≤ 333 at hjb
    have hit : p ∣ OMA.S_oeis_a372078.a (firstHit p) := by
      rw [term (by omega) hjb]
      exact hd
    have prior (i : ℕ) (hi : 0 < i) (hij : i < firstHit p) :
        ¬p ∣ OMA.S_oeis_a372078.a i := by
      have hlen := seq_length
      have hidx : i - 1 < seq.length := by omega
      have hmem : seq[i-1] ∈ seq.take (firstHit p - 1) :=
        List.mem_take_iff_getElem.mpr ⟨i-1, by omega, rfl⟩
      have ht := List.all_eq_true.mp hearly _ hmem
      rw [term hi (by omega), getElem?_pos seq (i - 1) hidx]
      exact of_decide_eq_true ht
    have pred := term (n := firstHit p - 1) (by omega) (by omega)
    change OMA.S_oeis_a372078.a (firstHit p - 1) = entry (firstHit p - 1) at pred
    rw [← pred] at hclass
    constructor
    · rintro ⟨_, _, n, hn, hd', hf, hp'⟩
      have hn' : n = firstHit p := by
        apply le_antisymm
        · exact le_of_not_gt (fun hlt => hf _ (by omega) hlt hit)
        · exact le_of_not_gt (fun hlt => prior n hn hlt hd')
      exact hclass.mp (hn' ▸ hp')
    · intro hp'
      exact ⟨h.1, h.2, firstHit p, by omega, hit, prior, hclass.mpr hp'⟩
  · exact iff_of_false (fun hc => h ⟨hc.1, hc.2.1⟩) (fun hp' => h (listed hp'))

end A372078Certificate

theorem OMA.solution : OMA.R_oeis_a372078_R1.H1 :=
  A372078Certificate.classify (@A372078Certificate.term_eq)

