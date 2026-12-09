import OMAReductions.R_oeis_a211165_R1
import Mathlib

/-!
# Proof of oeis-a211165.R1.H1

Verifies for every `5 < n ≤ 3000` an explicit representation `n = p + q + Nat.fib j` with
`p, q, q + 2` prime and `p - 1`, `p + 1` practical, using kernel-verified divisor tables
(`greedyOk` + square-root divisor completeness, zero `native_decide`) and `6k±1` trial division.
-/

namespace OEIS_A211165_H1

open OMA.S_oeis_a211165

private def noDiv6 (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if n < d * d then true
    else
      decide (n % d ≠ 0) &&
      (decide (n % (d + 2) ≠ 0) &&
      (decide (n % (d + 6) ≠ 0) &&
      (decide (n % (d + 8) ≠ 0) &&
      (decide (n % (d + 12) ≠ 0) &&
      (decide (n % (d + 14) ≠ 0) &&
      noDiv6 n (d + 18) fuel)))))

private theorem noDiv6_sound (n d fuel : ℕ) (hd : 5 ≤ d) (hd6 : d % 6 = 5)
    (h : noDiv6 n d fuel = true) :
    ∀ k, d ≤ k → (k % 6 = 1 ∨ k % 6 = 5) → k * k ≤ n → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero => simp [noDiv6] at h
  | succ f ih =>
    unfold noDiv6 at h
    split_ifs at h with hlt
    · intro k hdk _ hk2
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨h0, h2, h6, h8, h12, h14, hrec⟩
      intro k hdk hk6 hk2 hdkn
      by_cases h18 : d + 18 ≤ k
      · exact ih (d + 18) (by omega) (by omega) hrec k h18 hk6 hk2 hdkn
      · have hmod := Nat.mod_eq_zero_of_dvd hdkn
        have hcases : k = d ∨ k = d + 2 ∨ k = d + 6 ∨ k = d + 8 ∨ k = d + 12 ∨ k = d + 14 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction

private def isPrimeBool (n : ℕ) : Bool :=
  (n == 2) || (n == 3) || (decide (5 ≤ n) && decide (n % 2 = 1) && decide (n % 3 ≠ 0) && noDiv6 n 5 6)

private theorem isPrimeBool_sound {n : ℕ} (h : isPrimeBool n = true) : n.Prime := by
  simp only [isPrimeBool, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (rfl | rfl) | ⟨⟨⟨hn5, hn2⟩, hn3⟩, hnd⟩
  · exact Nat.prime_two
  · exact Nat.prime_three
  · rw [Nat.prime_def_lt']
    refine ⟨by omega, fun k hk2 hkn hd => ?_⟩
    have hnot2 : ¬ 2 ∣ k := fun hk => by have := hk.trans hd; omega
    have hnot3 : ¬ 3 ∣ k := fun hk => by have := hk.trans hd; omega
    have hk6 : k % 6 = 1 ∨ k % 6 = 5 := by omega
    have hnd_s := noDiv6_sound n 5 6 (by omega) (by omega) hnd
    by_cases hsq : k * k ≤ n
    · exact hnd_s k (by omega) hk6 hsq hd
    · obtain ⟨m, hm⟩ := hd
      have hm2 : 2 ≤ m := by nlinarith
      have hm6 : m % 6 = 1 ∨ m % 6 = 5 := by
        have h2m : ¬ 2 ∣ m := fun h2 => by
          have : 2 ∣ n := hm ▸ dvd_mul_of_dvd_right h2 k; omega
        have h3m : ¬ 3 ∣ m := fun h3 => by
          have : 3 ∣ n := hm ▸ dvd_mul_of_dvd_right h3 k; omega
        omega
      exact hnd_s m (by omega) hm6 (by nlinarith) ⟨k, by rw [hm, mul_comm]⟩

private def strictIncFrom (prev : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (prev < d) && strictIncFrom d ds

private theorem strictIncFrom_mem_gt {prev : ℕ} {ds : List ℕ}
    (h : strictIncFrom prev ds = true) : ∀ x ∈ ds, prev < x := by
  induction ds generalizing prev with
  | nil => simp
  | cons d rest ih =>
    simp only [strictIncFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact lt_trans h.1 (ih h.2 x hx')

private theorem strictIncFrom_nodup {prev : ℕ} {ds : List ℕ}
    (h : strictIncFrom prev ds = true) : ds.Nodup := by
  induction ds generalizing prev with
  | nil => simp
  | cons d rest ih =>
    simp only [strictIncFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    refine List.nodup_cons.mpr ⟨fun hd => ?_, ih h.2⟩
    exact (lt_irrefl d) (strictIncFrom_mem_gt h.2 d hd)

private def allDivs (m : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (m % d = 0) && allDivs m ds

private theorem allDivs_sound {m : ℕ} {ds : List ℕ} (h : allDivs m ds = true) :
    ∀ d ∈ ds, d ∣ m := by
  induction ds with
  | nil => simp
  | cons d rest ih =>
    simp only [allDivs, Bool.and_eq_true, decide_eq_true_eq] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Nat.dvd_of_mod_eq_zero h.1
    · exact ih h.2 x hx'

private def memNat (x : ℕ) : List ℕ → Bool
  | [] => false
  | d :: ds => decide (x = d) || memNat x ds

private theorem memNat_sound {x : ℕ} {ds : List ℕ} (h : memNat x ds = true) : x ∈ ds := by
  induction ds with
  | nil => simp [memNat] at h
  | cons d rest ih =>
    simp only [memNat, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | hr
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem d (ih hr)

private def sqrtCov (m : ℕ) (ds : List ℕ) (d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if m < d * d then true
    else (if m % d = 0 then memNat d ds && memNat (m / d) ds else true) && sqrtCov m ds (d + 1) fuel

private theorem sqrtCov_sound {m : ℕ} {ds : List ℕ} {d fuel : ℕ} (hd1 : 1 ≤ d)
    (h : sqrtCov m ds d fuel = true) :
    ∀ x, d ≤ x → x * x ≤ m → x ∣ m → x ∈ ds ∧ m / x ∈ ds := by
  induction fuel generalizing d with
  | zero => simp [sqrtCov] at h
  | succ f ih =>
    unfold sqrtCov at h
    by_cases hlt : m < d * d
    · rw [if_pos hlt] at h
      intro x hdx hx2 _
      have : d * d ≤ x * x := Nat.mul_le_mul hdx hdx
      omega
    · rw [if_neg hlt] at h
      simp only [Bool.and_eq_true] at h
      intro x hdx hx2 hxdvd
      rcases eq_or_lt_of_le hdx with rfl | hgt
      · have hm : m % d = 0 := Nat.mod_eq_zero_of_dvd hxdvd
        have hchk := h.1
        rw [if_pos hm, Bool.and_eq_true] at hchk
        exact ⟨memNat_sound hchk.1, memNat_sound hchk.2⟩
      · exact ih (by omega) h.2 x (by omega) hx2 hxdvd

private def greedyOk : List ℕ → ℕ → Bool
  | [], _ => true
  | d :: ds, acc => decide (d ≤ acc + 1) && greedyOk ds (acc + d)

private theorem greedyOk_sound (ds : List ℕ) : ∀ (prev : ℕ) (S : Finset ℕ),
    strictIncFrom prev ds = true →
    (∀ x ∈ S, x ≤ prev) →
    (∀ k ≤ ∑ x ∈ S, x, ∃ s ⊆ S, ∑ x ∈ s, x = k) →
    greedyOk ds (∑ x ∈ S, x) = true →
    ∀ k ≤ (∑ x ∈ S, x) + ds.sum, ∃ s ⊆ S ∪ ds.toFinset, ∑ x ∈ s, x = k := by
  induction ds with
  | nil =>
    intro prev S _ _ hCov _ k hk
    simp only [List.sum_nil, add_zero, List.toFinset_nil, Finset.union_empty] at hk ⊢
    exact hCov k hk
  | cons d rest ih =>
    intro prev S hInc hBound hCov hOk k hk
    simp only [strictIncFrom, Bool.and_eq_true, decide_eq_true_eq] at hInc
    simp only [greedyOk, Bool.and_eq_true, decide_eq_true_eq] at hOk
    have hdS : d ∉ S := fun hmem => absurd (hBound d hmem) (not_le_of_gt hInc.1)
    let S' := insert d S
    have hsumS' : ∑ x ∈ S', x = d + ∑ x ∈ S, x := Finset.sum_insert hdS
    have hBound' : ∀ x ∈ S', x ≤ d := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact le_rfl
      · exact le_of_lt (lt_of_le_of_lt (hBound x hxS) hInc.1)
    have hCov' : ∀ j ≤ ∑ x ∈ S', x, ∃ s ⊆ S', ∑ x ∈ s, x = j := by
      intro j hj
      by_cases hjS : j ≤ ∑ x ∈ S, x
      · obtain ⟨s, hs, hsum⟩ := hCov j hjS
        exact ⟨s, hs.trans (Finset.subset_insert d S), hsum⟩
      · have hjd : d ≤ j := by omega
        have hrem : j - d ≤ ∑ x ∈ S, x := by omega
        obtain ⟨s, hs, hsum⟩ := hCov (j - d) hrem
        have hds : d ∉ s := fun hmem => hdS (hs hmem)
        refine ⟨insert d s, Finset.insert_subset_insert d hs, ?_⟩
        rw [Finset.sum_insert hds, hsum]; omega
    have hOk' : greedyOk rest (∑ x ∈ S', x) = true := by
      rw [hsumS', add_comm d]; exact hOk.2
    have hk' : k ≤ (∑ x ∈ S', x) + rest.sum := by
      simp only [List.sum_cons] at hk; omega
    obtain ⟨s, hs, hsum⟩ := ih d S' hInc.2 hBound' hCov' hOk' k hk'
    refine ⟨s, hs.trans ?_, hsum⟩
    intro x hx
    rcases Finset.mem_union.mp hx with hxS' | hxR
    · rcases Finset.mem_insert.mp hxS' with rfl | hxS
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr List.mem_cons_self)
      · exact Finset.mem_union_left _ hxS
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_cons_of_mem d (List.mem_toFinset.mp hxR)))

private def checkPractEntry (entry : ℕ × List ℕ) : Bool :=
  let m := entry.1; let ds := entry.2
  decide (0 < m) && strictIncFrom 0 ds && allDivs m ds && sqrtCov m ds 1 100 && greedyOk ds 0

private theorem checkPractEntry_sound {m : ℕ} {ds : List ℕ}
    (h : checkPractEntry (m, ds) = true) : Practical m := by
  simp only [checkPractEntry, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hm, hInc⟩, hDiv⟩, hSqrt⟩, hGreedy⟩ := h
  have hFin : ds.toFinset = m.divisors := by
    ext x
    simp only [List.mem_toFinset, Nat.mem_divisors, ne_eq, hm.ne', not_false_eq_true, and_true]
    constructor
    · exact fun hx => allDivs_sound hDiv x hx
    · intro hx
      have hxpos : 0 < x := Nat.pos_of_dvd_of_pos hx hm
      by_cases hle : x * x ≤ m
      · exact (sqrtCov_sound (by omega) hSqrt x hxpos hle hx).1
      · have hgt : m < x * x := Nat.lt_of_not_le hle
        let d := m / x
        have hmul : d * x = m := Nat.div_mul_cancel hx
        have hdpos : 0 < d := by
          by_contra! hd0
          rw [Nat.le_zero.mp hd0, zero_mul] at hmul
          exact absurd hmul.symm hm.ne'
        have hdx : d < x := by nlinarith
        have hdle : d * d ≤ m := by nlinarith
        have hpair := sqrtCov_sound (by omega) hSqrt d hdpos hdle ⟨x, hmul.symm⟩
        have hdiv : m / d = x := by rw [← hmul]; exact Nat.mul_div_right x hdpos
        rw [← hdiv]; exact hpair.2
  have hSum : ∑ d ∈ m.divisors, d = ds.sum := by
    rw [← hFin, List.sum_toFinset (fun d => d) (strictIncFrom_nodup hInc)]
    simp
  refine ⟨hm, fun k hk => ?_⟩
  rw [hSum] at hk
  have hk' : k ≤ (∑ x ∈ (∅ : Finset ℕ), x) + ds.sum := by simpa using hk
  have hCov0 : ∀ j ≤ ∑ x ∈ (∅ : Finset ℕ), x, ∃ s ⊆ (∅ : Finset ℕ), ∑ x ∈ s, x = j := by
    intro j hj; simp at hj; subst hj; exact ⟨∅, subset_rfl, by simp⟩
  obtain ⟨s, hs, hsum⟩ := greedyOk_sound ds 0 ∅ hInc (by simp) hCov0 (by simpa using hGreedy) k hk'
  rw [Finset.empty_union, hFin] at hs
  exact ⟨s, hs, hsum⟩

private def practSub_0 : List (ℕ × List ℕ) := [
  (2, [1, 2]),
  (4, [1, 2, 4]),
  (6, [1, 2, 3, 6]),
  (8, [1, 2, 4, 8]),
  (16, [1, 2, 4, 8, 16]),
  (18, [1, 2, 3, 6, 9, 18]),
  (20, [1, 2, 4, 5, 10, 20]),
  (28, [1, 2, 4, 7, 14, 28]),
  (30, [1, 2, 3, 5, 6, 10, 15, 30]),
  (32, [1, 2, 4, 8, 16, 32]),
  (40, [1, 2, 4, 5, 8, 10, 20, 40]),
  (42, [1, 2, 3, 6, 7, 14, 21, 42]),
  (78, [1, 2, 3, 6, 13, 26, 39, 78]),
  (80, [1, 2, 4, 5, 8, 10, 16, 20, 40, 80]),
  (88, [1, 2, 4, 8, 11, 22, 44, 88]),
  (90, [1, 2, 3, 5, 6, 9, 10, 15, 18, 30, 45, 90])
]
private theorem checkPract_0 : practSub_0.all checkPractEntry = true := by decide +kernel

private def practSub_1 : List (ℕ × List ℕ) := [
  (126, [1, 2, 3, 6, 7, 9, 14, 18, 21, 42, 63, 126]),
  (128, [1, 2, 4, 8, 16, 32, 64, 128]),
  (198, [1, 2, 3, 6, 9, 11, 18, 22, 33, 66, 99, 198]),
  (200, [1, 2, 4, 5, 8, 10, 20, 25, 40, 50, 100, 200]),
  (270, [1, 2, 3, 5, 6, 9, 10, 15, 18, 27, 30, 45, 54, 90, 135, 270]),
  (272, [1, 2, 4, 8, 16, 17, 34, 68, 136, 272]),
  (306, [1, 2, 3, 6, 9, 17, 18, 34, 51, 102, 153, 306]),
  (308, [1, 2, 4, 7, 11, 14, 22, 28, 44, 77, 154, 308]),
  (378, [1, 2, 3, 6, 7, 9, 14, 18, 21, 27, 42, 54, 63, 126, 189, 378]),
  (380, [1, 2, 4, 5, 10, 19, 20, 38, 76, 95, 190, 380]),
  (448, [1, 2, 4, 7, 8, 14, 16, 28, 32, 56, 64, 112, 224, 448]),
  (450, [1, 2, 3, 5, 6, 9, 10, 15, 18, 25, 30, 45, 50, 75, 90, 150, 225, 450]),
  (700, [1, 2, 4, 5, 7, 10, 14, 20, 25, 28, 35, 50, 70, 100, 140, 175, 350, 700]),
  (702, [1, 2, 3, 6, 9, 13, 18, 26, 27, 39, 54, 78, 117, 234, 351, 702]),
  (810, [1, 2, 3, 5, 6, 9, 10, 15, 18, 27, 30, 45, 54, 81, 90, 135, 162, 270, 405, 810]),
  (812, [1, 2, 4, 7, 14, 28, 29, 58, 116, 203, 406, 812])
]
private theorem checkPract_1 : practSub_1.all checkPractEntry = true := by decide +kernel

private def practChunks : List (List (ℕ × List ℕ)) := [
  practSub_0, practSub_1
]

private theorem practChunks_ok : ∀ sub ∈ practChunks, ∀ e ∈ sub, checkPractEntry e = true := by
  intro sub hsub e he
  simp only [practChunks, List.mem_cons, List.not_mem_nil, or_false] at hsub
  rcases hsub with rfl | rfl
  · exact List.all_eq_true.mp checkPract_0 e he
  · exact List.all_eq_true.mp checkPract_1 e he

private def getPract (idx : ℕ) : ℕ := ((practChunks.getD (idx / 16) []).getD (idx % 16) (0, [])).1

private theorem getPract_practical (idx : ℕ) (h : idx < 32) : Practical (getPract idx) := by
  have h1 : idx / 16 < practChunks.length := by change idx / 16 < 2; omega
  unfold getPract
  have hsub : practChunks[idx / 16] ∈ practChunks := List.getElem_mem h1
  have h2 : idx % 16 < practChunks[idx / 16].length := by
    have : idx / 16 < 2 := by omega
    interval_cases (idx / 16) <;> simp [practChunks, practSub_0, practSub_1] <;> omega
  have he : (practChunks.getD (idx / 16) []).getD (idx % 16) (0, []) ∈ practChunks[idx / 16] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD_some]
    exact List.getElem_mem h2
  exact checkPractEntry_sound (practChunks_ok _ hsub _ he)

private def pTable : List (ℕ × ℕ × ℕ) := [
  (3, 0, 1),
  (5, 1, 2),
  (7, 2, 3),
  (17, 4, 5),
  (19, 5, 6),
  (29, 7, 8),
  (31, 8, 9),
  (41, 10, 11),
  (79, 12, 13),
  (89, 14, 15),
  (127, 16, 17),
  (199, 18, 19),
  (271, 20, 21),
  (307, 22, 23),
  (379, 24, 25),
  (449, 26, 27),
  (701, 28, 29),
  (811, 30, 31)
]

private def checkPEntry (e : ℕ × ℕ × ℕ) : Bool :=
  isPrimeBool e.1 && decide (e.2.1 < 32) && decide (e.2.2 < 32) &&
    decide (getPract e.2.1 = e.1 - 1) && decide (getPract e.2.2 = e.1 + 1)

private theorem checkPTable_ok : pTable.all checkPEntry = true := by decide +kernel

private def fibTbl : List ℕ := [0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181]

private theorem fibTbl_eq : ∀ k < 20, fibTbl.getD k 0 = Nat.fib k := by
  intro k hk; interval_cases k <;> decide

private def checkWit (n : ℕ) (w : ℕ × ℕ × ℕ) : Bool :=
  let pi := w.1; let q := w.2.1; let j := w.2.2
  let p := (pTable.getD pi (0, 0, 0)).1
  decide (pi < 18) && decide (j < 20) && isPrimeBool q && isPrimeBool (q + 2) &&
    decide (p + q + fibTbl.getD j 0 = n)

private def checkBlk (start : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | w :: ws => checkWit start w && checkBlk (start + 1) ws

private theorem checkBlk_sound (start : ℕ) (ws : List (ℕ × ℕ × ℕ)) (h : checkBlk start ws = true) :
    ∀ i (hi : i < ws.length), checkWit (start + i) ws[i] = true := by
  induction ws generalizing start with
  | nil => intro i hi; simp at hi
  | cons w rest ih =>
    intro i hi
    simp only [checkBlk, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ j =>
      have := ih (start + 1) h.2 j (by simp at hi; omega)
      rwa [Nat.add_assoc, Nat.add_comm 1 j] at this

private theorem checkWit_sound {n : ℕ} {w : ℕ × ℕ × ℕ} (h : checkWit n w = true) : 0 < a n := by
  simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hpi, hj20⟩, hq1⟩, hq2⟩, hsum⟩ := h
  rw [fibTbl_eq _ hj20] at hsum
  have hplen : w.1 < pTable.length := by simpa [pTable] using hpi
  have hpmem : pTable.getD w.1 (0, 0, 0) ∈ pTable := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hplen]; exact List.getElem_mem hplen
  have hpe := List.all_eq_true.mp checkPTable_ok _ hpmem
  simp only [checkPEntry, Bool.and_eq_true, decide_eq_true_eq] at hpe
  obtain ⟨⟨⟨⟨hpr, hi1⟩, hi2⟩, hm1⟩, hm2⟩ := hpe
  let p := (pTable.getD w.1 (0, 0, 0)).1
  have hp_mem : (p, w.2.1, Nat.fib w.2.2) ∈ {t : ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2} := by
    exact ⟨hsum, isPrimeBool_sound hpr, hm1 ▸ getPract_practical _ hi1, hm2 ▸ getPract_practical _ hi2,
      isPrimeBool_sound hq1, isPrimeBool_sound hq2, w.2.2, rfl⟩
  have hfin : {t : ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2}.Finite := by
    refine ((Set.finite_Icc 0 n).prod ((Set.finite_Icc 0 n).prod (Set.finite_Icc 0 n))).subset ?_
    rintro ⟨a1, a2, a3⟩ ⟨hs, _⟩
    simp only [Set.mem_prod, Set.mem_Icc]; dsimp only at hs ⊢
    refine ⟨⟨Nat.zero_le _, by omega⟩, ⟨Nat.zero_le _, by omega⟩, ⟨Nat.zero_le _, by omega⟩⟩
  exact (Set.ncard_pos hfin).mpr ⟨_, hp_mem⟩

private def wC_0 : List (ℕ × ℕ × ℕ) := [(0, 3, 0), (0, 3, 2), (0, 3, 3), (0, 3, 4), (0, 5, 3), (0, 3, 5), (1, 5, 3), (0, 5, 5), (0, 3, 6), (0, 11, 2), (0, 5, 6), (0, 11, 4), (1, 5, 6), (0, 3, 7), (0, 17, 0), (0, 5, 7)]
private theorem checkC_0 : checkBlk 6 wC_0 = true := by decide +kernel
private def wC_1 : List (ℕ × ℕ × ℕ) := [(0, 11, 6), (0, 17, 4), (1, 11, 6), (0, 17, 5), (2, 11, 6), (0, 3, 8), (0, 17, 6), (0, 5, 8), (1, 17, 6), (1, 5, 8), (0, 29, 0), (0, 17, 7), (0, 29, 3), (0, 11, 8), (1, 29, 3), (0, 29, 5)]
private theorem checkC_1 : checkBlk 22 wC_1 = true := by decide +kernel
private def wC_2 : List (ℕ × ℕ × ℕ) := [(2, 29, 3), (1, 29, 5), (0, 3, 9), (0, 17, 8), (0, 5, 9), (1, 17, 8), (0, 41, 0), (0, 29, 7), (0, 41, 3), (0, 41, 4), (0, 11, 9), (0, 41, 5), (1, 11, 9), (1, 41, 5), (0, 41, 6), (0, 29, 8)]
private theorem checkC_2 : checkBlk 38 wC_2 = true := by decide +kernel
private def wC_3 : List (ℕ × ℕ × ℕ) := [(0, 17, 9), (1, 29, 8), (1, 17, 9), (0, 41, 7), (2, 17, 9), (1, 41, 7), (3, 41, 3), (0, 3, 10), (0, 59, 0), (0, 5, 10), (0, 59, 3), (0, 41, 8), (0, 29, 9), (0, 59, 5), (1, 29, 9), (0, 11, 10)]
private theorem checkC_3 : checkBlk 54 wC_3 = true := by decide +kernel
private def wC_4 : List (ℕ × ℕ × ℕ) := [(0, 59, 6), (1, 11, 10), (1, 59, 6), (2, 11, 10), (0, 71, 0), (0, 17, 10), (0, 71, 3), (0, 71, 4), (0, 41, 9), (0, 71, 5), (1, 41, 9), (1, 71, 5), (0, 71, 6), (0, 59, 8), (1, 71, 6), (1, 59, 8)]
private theorem checkC_4 : checkBlk 70 wC_4 = true := by decide +kernel
private def wC_5 : List (ℕ × ℕ × ℕ) := [(2, 71, 6), (0, 29, 10), (3, 71, 0), (1, 29, 10), (3, 71, 3), (2, 29, 10), (3, 41, 9), (3, 71, 5), (4, 41, 9), (0, 3, 11), (0, 59, 9), (0, 5, 11), (1, 59, 9), (0, 41, 10), (2, 59, 9), (1, 41, 10)]
private theorem checkC_5 : checkBlk 86 wC_5 = true := by decide +kernel
private def wC_6 : List (ℕ × ℕ × ℕ) := [(5, 71, 3), (0, 11, 11), (0, 101, 0), (0, 101, 2), (0, 101, 3), (0, 101, 4), (0, 71, 9), (0, 17, 11), (0, 107, 0), (0, 107, 2), (0, 101, 6), (0, 107, 4), (1, 101, 6), (0, 107, 5), (2, 101, 6), (0, 59, 10)]
private theorem checkC_6 : checkBlk 102 wC_6 = true := by decide +kernel
private def wC_7 : List (ℕ × ℕ × ℕ) := [(0, 107, 6), (1, 59, 10), (1, 107, 6), (0, 29, 11), (2, 107, 6), (0, 107, 7), (3, 107, 0), (0, 101, 8), (3, 101, 6), (1, 101, 8), (4, 101, 6), (0, 71, 10), (5, 101, 0), (0, 107, 8), (3, 107, 6), (0, 41, 11)]
private theorem checkC_7 : checkBlk 118 wC_7 = true := by decide +kernel
private def wC_8 : List (ℕ × ℕ × ℕ) := [(4, 107, 6), (1, 41, 11), (5, 107, 0), (2, 41, 11), (0, 101, 9), (3, 101, 8), (0, 137, 0), (0, 137, 2), (0, 137, 3), (0, 137, 4), (0, 107, 9), (0, 137, 5), (1, 107, 9), (1, 137, 5), (0, 137, 6), (2, 137, 5)]
private theorem checkC_8 : checkBlk 134 wC_8 = true := by decide +kernel
private def wC_9 : List (ℕ × ℕ × ℕ) := [(0, 3, 12), (0, 59, 11), (0, 5, 12), (0, 137, 7), (0, 149, 3), (0, 149, 4), (1, 149, 3), (0, 149, 5), (0, 11, 12), (0, 101, 10), (0, 149, 6), (0, 137, 8), (1, 149, 6), (0, 71, 11), (0, 17, 12), (0, 107, 10)]
private theorem checkC_9 : checkBlk 150 wC_9 = true := by decide +kernel
private def wC_10 : List (ℕ × ℕ × ℕ) := [(1, 17, 12), (1, 107, 10), (2, 17, 12), (2, 107, 10), (4, 149, 3), (3, 149, 5), (3, 11, 12), (0, 149, 8), (0, 137, 9), (1, 149, 8), (0, 29, 12), (2, 149, 8), (1, 29, 12), (3, 107, 10), (2, 29, 12), (4, 107, 10)]
private theorem checkC_10 : checkBlk 166 wC_10 = true := by decide +kernel
private def wC_11 : List (ℕ × ℕ × ℕ) := [(0, 179, 0), (0, 179, 2), (0, 179, 3), (0, 179, 4), (0, 149, 9), (0, 179, 5), (0, 41, 12), (1, 179, 5), (0, 179, 6), (2, 179, 5), (1, 179, 6), (0, 101, 11), (0, 191, 0), (0, 137, 10), (0, 191, 3), (0, 191, 4)]
private theorem checkC_11 : checkBlk 182 wC_11 = true := by decide +kernel
private def wC_12 : List (ℕ × ℕ × ℕ) := [(1, 191, 3), (0, 107, 11), (0, 197, 0), (0, 197, 2), (0, 191, 6), (0, 179, 8), (1, 191, 6), (0, 197, 5), (0, 59, 12), (0, 149, 10), (0, 197, 6), (1, 149, 10), (1, 197, 6), (2, 149, 10), (2, 197, 6), (0, 197, 7)]
private theorem checkC_12 : checkBlk 198 wC_12 = true := by decide +kernel
private def wC_13 : List (ℕ × ℕ × ℕ) := [(3, 197, 0), (0, 191, 8), (0, 179, 9), (1, 191, 8), (0, 71, 12), (2, 191, 8), (1, 71, 12), (0, 197, 8), (2, 71, 12), (1, 197, 8), (4, 197, 6), (2, 197, 8), (5, 197, 0), (3, 197, 7), (0, 191, 9), (0, 137, 11)]
private theorem checkC_13 : checkBlk 214 wC_13 = true := by decide +kernel
private def wC_14 : List (ℕ × ℕ × ℕ) := [(0, 227, 0), (0, 227, 2), (0, 227, 3), (0, 227, 4), (0, 197, 9), (0, 227, 5), (1, 197, 9), (0, 179, 10), (0, 227, 6), (0, 3, 13), (1, 227, 6), (0, 5, 13), (0, 239, 0), (0, 227, 7), (0, 239, 3), (0, 239, 4)]
private theorem checkC_14 : checkBlk 230 wC_14 = true := by decide +kernel
private def wC_15 : List (ℕ × ℕ × ℕ) := [(1, 239, 3), (0, 11, 13), (0, 101, 12), (0, 191, 10), (0, 239, 6), (0, 227, 8), (1, 239, 6), (0, 17, 13), (0, 107, 12), (0, 197, 10), (1, 107, 12), (1, 197, 10), (2, 107, 12), (2, 197, 10), (4, 239, 3), (3, 11, 13)]
private theorem checkC_15 : checkBlk 246 wC_15 = true := by decide +kernel
private def wC_16 : List (ℕ × ℕ × ℕ) := [(3, 101, 12), (0, 239, 8), (0, 227, 9), (0, 29, 13), (1, 227, 9), (1, 29, 13), (2, 227, 9), (2, 29, 13), (4, 107, 12), (0, 179, 11), (0, 269, 0), (0, 269, 2), (0, 269, 3), (0, 269, 4), (0, 239, 9), (0, 41, 13)]
private theorem checkC_16 : checkBlk 262 wC_16 = true := by decide +kernel
private def wC_17 : List (ℕ × ℕ × ℕ) := [(1, 239, 9), (1, 41, 13), (0, 269, 6), (2, 41, 13), (1, 269, 6), (0, 191, 11), (0, 137, 12), (0, 227, 10), (0, 281, 3), (0, 281, 4), (1, 281, 3), (0, 197, 11), (2, 281, 3), (1, 197, 11), (0, 281, 6), (0, 269, 8)]
private theorem checkC_17 : checkBlk 278 wC_17 = true := by decide +kernel
private def wC_18 : List (ℕ × ℕ × ℕ) := [(1, 281, 6), (0, 59, 13), (0, 149, 12), (0, 239, 10), (1, 149, 12), (1, 239, 10), (2, 149, 12), (2, 239, 10), (4, 281, 3), (3, 197, 11), (6, 239, 9), (0, 281, 8), (0, 269, 9), (0, 71, 13), (1, 269, 9), (1, 71, 13)]
private theorem checkC_18 : checkBlk 294 wC_18 = true := by decide +kernel
private def wC_19 : List (ℕ × ℕ × ℕ) := [(2, 269, 9), (2, 71, 13), (4, 149, 12), (4, 239, 10), (0, 311, 0), (0, 311, 2), (0, 311, 3), (0, 311, 4), (0, 281, 9), (0, 227, 11), (1, 281, 9), (1, 227, 11), (0, 311, 6), (2, 227, 11), (1, 311, 6), (6, 239, 10)]
private theorem checkC_19 : checkBlk 310 wC_19 = true := by decide +kernel
private def wC_20 : List (ℕ × ℕ × ℕ) := [(0, 179, 12), (0, 269, 10), (1, 179, 12), (1, 269, 10), (2, 179, 12), (0, 239, 11), (3, 281, 9), (1, 239, 11), (4, 281, 9), (0, 311, 8), (3, 311, 6), (0, 101, 13), (0, 191, 12), (0, 281, 10), (1, 191, 12), (1, 281, 10)]
private theorem checkC_20 : checkBlk 326 wC_20 = true := by decide +kernel
private def wC_21 : List (ℕ × ℕ × ℕ) := [(2, 191, 12), (0, 107, 13), (0, 197, 12), (1, 107, 13), (1, 197, 12), (2, 107, 13), (0, 311, 9), (3, 311, 8), (0, 347, 0), (0, 347, 2), (0, 347, 3), (0, 347, 4), (1, 347, 3), (0, 347, 5), (2, 347, 3), (1, 347, 5)]
private theorem checkC_21 : checkBlk 342 wC_21 = true := by decide +kernel
private def wC_22 : List (ℕ × ℕ × ℕ) := [(0, 347, 6), (2, 347, 5), (1, 347, 6), (0, 269, 11), (2, 347, 6), (0, 347, 7), (3, 347, 0), (1, 347, 7), (3, 347, 3), (2, 347, 7), (4, 347, 3), (0, 311, 10), (5, 197, 12), (0, 347, 8), (3, 347, 6), (0, 137, 13)]
private theorem checkC_22 : checkBlk 358 wC_22 = true := by decide +kernel
private def wC_23 : List (ℕ × ℕ × ℕ) := [(0, 227, 12), (1, 137, 13), (1, 227, 12), (2, 137, 13), (2, 227, 12), (4, 347, 7), (6, 347, 3), (5, 347, 5), (7, 197, 12), (0, 3, 14), (0, 347, 9), (0, 5, 14), (0, 239, 12), (1, 5, 14), (1, 239, 12), (2, 5, 14)]
private theorem checkC_23 : checkBlk 374 wC_23 = true := by decide +kernel
private def wC_24 : List (ℕ × ℕ × ℕ) := [(2, 239, 12), (0, 11, 14), (8, 311, 3), (1, 11, 14), (8, 281, 9), (2, 11, 14), (7, 347, 6), (0, 17, 14), (3, 347, 9), (1, 17, 14), (3, 239, 12), (2, 17, 14), (4, 239, 12), (0, 311, 11), (9, 281, 9), (0, 347, 10)]
private theorem checkC_24 : checkBlk 390 wC_24 = true := by decide +kernel
private def wC_25 : List (ℕ × ℕ × ℕ) := [(12, 101, 9), (1, 347, 10), (9, 311, 6), (0, 29, 14), (5, 347, 9), (1, 29, 14), (5, 239, 12), (2, 29, 14), (6, 239, 12), (0, 179, 13), (0, 269, 12), (1, 179, 13), (1, 269, 12), (2, 179, 13), (2, 269, 12), (0, 41, 14)]
private theorem checkC_25 : checkBlk 406 wC_25 = true := by decide +kernel
private def wC_26 : List (ℕ × ℕ × ℕ) := [(0, 419, 0), (0, 419, 2), (0, 419, 3), (0, 419, 4), (1, 419, 3), (0, 191, 13), (0, 281, 12), (1, 191, 13), (0, 419, 6), (2, 191, 13), (1, 419, 6), (0, 197, 13), (0, 431, 0), (0, 419, 7), (0, 431, 3), (0, 431, 4)]
private theorem checkC_26 : checkBlk 422 wC_26 = true := by decide +kernel
private def wC_27 : List (ℕ × ℕ × ℕ) := [(1, 431, 3), (0, 59, 14), (2, 431, 3), (1, 59, 14), (0, 431, 6), (0, 419, 8), (1, 431, 6), (1, 419, 8), (2, 431, 6), (0, 431, 7), (3, 431, 0), (1, 431, 7), (3, 431, 3), (0, 71, 14), (4, 431, 3), (1, 71, 14)]
private theorem checkC_27 : checkBlk 438 wC_27 = true := by decide +kernel
private def wC_28 : List (ℕ × ℕ × ℕ) := [(5, 281, 12), (0, 431, 8), (0, 419, 9), (1, 431, 8), (0, 311, 12), (2, 431, 8), (1, 311, 12), (3, 431, 7), (2, 311, 12), (0, 227, 13), (0, 461, 0), (0, 461, 2), (0, 461, 3), (0, 461, 4), (0, 431, 9), (0, 461, 5)]
private theorem checkC_28 : checkBlk 454 wC_28 = true := by decide +kernel
private def wC_29 : List (ℕ × ℕ × ℕ) := [(1, 431, 9), (1, 461, 5), (0, 461, 6), (2, 461, 5), (1, 461, 6), (0, 239, 13), (2, 461, 6), (0, 419, 10), (3, 461, 0), (1, 419, 10), (3, 461, 3), (0, 101, 14), (3, 431, 9), (1, 101, 14), (4, 431, 9), (0, 461, 8)]
private theorem checkC_29 : checkBlk 470 wC_29 = true := by decide +kernel
private def wC_30 : List (ℕ × ℕ × ℕ) := [(3, 461, 6), (0, 107, 14), (4, 461, 6), (0, 431, 10), (5, 461, 0), (1, 431, 10), (5, 461, 3), (2, 431, 10), (0, 347, 12), (3, 101, 14), (1, 347, 12), (4, 101, 14), (0, 461, 9), (3, 461, 8), (1, 461, 9), (3, 107, 14)]
private theorem checkC_30 : checkBlk 486 wC_30 = true := by decide +kernel
private def wC_31 : List (ℕ × ℕ × ℕ) := [(2, 461, 9), (3, 431, 10), (7, 461, 3), (0, 269, 13), (7, 431, 9), (1, 269, 13), (3, 347, 12), (2, 269, 13), (4, 347, 12), (0, 419, 11), (3, 461, 9), (1, 419, 11), (4, 461, 9), (2, 419, 11), (9, 419, 6), (0, 137, 14)]
private theorem checkC_31 : checkBlk 502 wC_31 = true := by decide +kernel
private def wC_32 : List (ℕ × ℕ × ℕ) := [(8, 431, 6), (0, 461, 10), (5, 347, 12), (1, 461, 10), (6, 347, 12), (0, 431, 11), (0, 521, 0), (0, 521, 2), (0, 521, 3), (0, 521, 4), (1, 521, 3), (0, 149, 14), (2, 521, 3), (1, 149, 14), (0, 521, 6), (2, 149, 14)]
private theorem checkC_32 : checkBlk 518 wC_32 = true := by decide +kernel
private def wC_33 : List (ℕ × ℕ × ℕ) := [(1, 521, 6), (4, 461, 10), (2, 521, 6), (0, 521, 7), (3, 521, 0), (1, 521, 7), (3, 521, 3), (2, 521, 7), (4, 521, 3), (3, 149, 14), (8, 431, 9), (0, 521, 8), (3, 521, 6), (0, 311, 13), (4, 521, 6), (1, 311, 13)]
private theorem checkC_33 : checkBlk 534 wC_33 = true := by decide +kernel
private def wC_34 : List (ℕ × ℕ × ℕ) := [(5, 521, 0), (2, 311, 13), (5, 521, 3), (0, 461, 11), (6, 521, 3), (1, 461, 11), (15, 107, 0), (2, 461, 11), (0, 521, 9), (0, 179, 14), (1, 521, 9), (1, 179, 14), (2, 521, 9), (2, 179, 14), (7, 521, 3), (6, 521, 7)]
private theorem checkC_34 : checkBlk 550 wC_34 = true := by decide +kernel
private def wC_35 : List (ℕ × ℕ × ℕ) := [(0, 419, 12), (3, 461, 11), (1, 419, 12), (4, 461, 11), (2, 419, 12), (0, 191, 14), (0, 569, 0), (0, 569, 2), (0, 569, 3), (0, 569, 4), (1, 569, 3), (0, 197, 14), (0, 431, 12), (0, 521, 10), (0, 569, 6), (1, 521, 10)]
private theorem checkC_35 : checkBlk 566 wC_35 = true := by decide +kernel
private def wC_36 : List (ℕ × ℕ × ℕ) := [(1, 569, 6), (0, 347, 13), (2, 569, 6), (0, 569, 7), (3, 569, 0), (1, 569, 7), (3, 569, 3), (2, 569, 7), (4, 569, 3), (3, 197, 14), (3, 431, 12), (0, 569, 8), (3, 569, 6), (1, 569, 8), (4, 569, 6), (2, 569, 8)]
private theorem checkC_36 : checkBlk 582 wC_36 = true := by decide +kernel
private def wC_37 : List (ℕ × ℕ × ℕ) := [(5, 569, 0), (3, 569, 7), (5, 569, 3), (4, 569, 7), (0, 599, 0), (0, 599, 2), (0, 599, 3), (0, 599, 4), (0, 569, 9), (0, 227, 14), (0, 461, 12), (1, 227, 14), (0, 599, 6), (2, 227, 14), (1, 599, 6), (0, 521, 11)]
private theorem checkC_37 : checkBlk 598 wC_37 = true := by decide +kernel
private def wC_38 : List (ℕ × ℕ × ℕ) := [(2, 599, 6), (0, 599, 7), (0, 3, 15), (1, 599, 7), (0, 5, 15), (0, 239, 14), (0, 617, 0), (0, 617, 2), (0, 617, 3), (0, 599, 8), (0, 11, 15), (0, 617, 5), (1, 11, 15), (0, 569, 10), (0, 617, 6), (1, 569, 10)]
private theorem checkC_38 : checkBlk 614 wC_38 = true := by decide +kernel
private def wC_39 : List (ℕ × ℕ × ℕ) := [(0, 17, 15), (2, 569, 10), (1, 17, 15), (0, 617, 7), (2, 17, 15), (1, 617, 7), (0, 599, 9), (2, 617, 7), (1, 599, 9), (3, 617, 5), (2, 599, 9), (0, 617, 8), (0, 29, 15), (1, 617, 8), (0, 641, 0), (0, 641, 2)]
private theorem checkC_39 : checkBlk 630 wC_39 = true := by decide +kernel
private def wC_40 : List (ℕ × ℕ × ℕ) := [(0, 641, 3), (0, 641, 4), (1, 641, 3), (0, 269, 14), (2, 641, 3), (1, 269, 14), (0, 641, 6), (2, 269, 14), (0, 41, 15), (0, 419, 13), (1, 41, 15), (0, 599, 10), (2, 41, 15), (1, 599, 10), (3, 641, 3), (0, 281, 14)]
private theorem checkC_40 : checkBlk 646 wC_40 = true := by decide +kernel
private def wC_41 : List (ℕ × ℕ × ℕ) := [(0, 659, 0), (0, 659, 2), (0, 659, 3), (0, 641, 8), (1, 659, 3), (0, 431, 13), (0, 521, 12), (1, 431, 13), (0, 659, 6), (2, 431, 13), (0, 59, 15), (4, 599, 10), (1, 59, 15), (0, 617, 10), (2, 59, 15), (1, 617, 10)]
private theorem checkC_41 : checkBlk 662 wC_41 = true := by decide +kernel
private def wC_42 : List (ℕ × ℕ × ℕ) := [(0, 641, 9), (2, 617, 10), (1, 641, 9), (3, 431, 13), (2, 641, 9), (0, 659, 8), (0, 71, 15), (1, 659, 8), (1, 71, 15), (2, 659, 8), (2, 71, 15), (3, 617, 10), (5, 659, 3), (0, 311, 14), (3, 641, 9), (1, 311, 14)]
private theorem checkC_42 : checkBlk 678 wC_42 = true := by decide +kernel
private def wC_43 : List (ℕ × ℕ × ℕ) := [(4, 641, 9), (2, 311, 14), (0, 659, 9), (0, 461, 13), (1, 659, 9), (0, 641, 10), (2, 659, 9), (1, 641, 10), (7, 659, 3), (2, 641, 10), (5, 641, 9), (3, 311, 14), (6, 641, 9), (4, 311, 14), (7, 659, 6), (0, 617, 11)]
private theorem checkC_43 : checkBlk 694 wC_43 = true := by decide +kernel
private def wC_44 : List (ℕ × ℕ × ℕ) := [(3, 659, 9), (1, 617, 11), (4, 659, 9), (2, 617, 11), (0, 101, 15), (4, 641, 10), (0, 569, 12), (0, 659, 10), (1, 569, 12), (1, 659, 10), (0, 107, 15), (2, 659, 10), (1, 107, 15), (3, 617, 11), (2, 107, 15), (4, 617, 11)]
private theorem checkC_44 : checkBlk 710 wC_44 = true := by decide +kernel
private def wC_45 : List (ℕ × ℕ × ℕ) := [(12, 311, 12), (0, 347, 14), (3, 101, 15), (1, 347, 14), (3, 569, 12), (2, 347, 14), (4, 569, 12), (0, 641, 11), (3, 107, 15), (1, 641, 11), (4, 107, 15), (2, 641, 11), (8, 659, 0), (8, 659, 2), (5, 101, 15), (3, 347, 14)]
private theorem checkC_45 : checkBlk 726 wC_45 = true := by decide +kernel
private def wC_46 : List (ℕ × ℕ × ℕ) := [(5, 569, 12), (4, 347, 14), (6, 569, 12), (6, 659, 10), (0, 599, 12), (3, 641, 11), (1, 599, 12), (4, 641, 11), (0, 137, 15), (0, 659, 11), (1, 137, 15), (1, 659, 11), (2, 137, 15), (2, 659, 11), (9, 659, 6), (0, 521, 13)]
private theorem checkC_46 : checkBlk 742 wC_46 = true := by decide +kernel
private def wC_47 : List (ℕ × ℕ × ℕ) := [(7, 107, 15), (1, 521, 13), (3, 599, 12), (2, 521, 13), (0, 149, 15), (15, 311, 4), (0, 617, 12), (3, 659, 11), (1, 617, 12), (4, 659, 11), (2, 617, 12), (9, 659, 8), (9, 71, 15), (3, 521, 13), (5, 599, 12), (4, 521, 13)]
private theorem checkC_47 : checkBlk 758 wC_47 = true := by decide +kernel
private def wC_48 : List (ℕ × ℕ × ℕ) := [(6, 599, 12), (8, 641, 10), (3, 149, 15), (5, 659, 11), (3, 617, 12), (6, 659, 11), (4, 617, 12), (15, 311, 8), (9, 659, 9), (5, 521, 13), (7, 599, 12), (6, 521, 13), (10, 659, 0), (10, 659, 2), (0, 641, 12), (7, 659, 11)]
private theorem checkC_48 : checkBlk 774 wC_48 = true := by decide +kernel
private def wC_49 : List (ℕ × ℕ × ℕ) := [(1, 641, 12), (10, 431, 13), (0, 179, 15), (8, 659, 10), (1, 179, 15), (7, 521, 13), (2, 179, 15), (12, 149, 14), (15, 347, 3), (0, 419, 14), (7, 149, 15), (1, 419, 14), (3, 641, 12), (2, 419, 14), (0, 191, 15), (0, 569, 13)]
private theorem checkC_49 : checkBlk 790 wC_49 = true := by decide +kernel
private def wC_50 : List (ℕ × ℕ × ℕ) := [(0, 659, 12), (1, 569, 13), (1, 659, 12), (2, 569, 13), (0, 197, 15), (0, 431, 14), (0, 809, 0), (0, 809, 2), (0, 809, 3), (0, 809, 4), (1, 809, 3), (0, 809, 5), (2, 809, 3), (1, 809, 5), (0, 809, 6), (2, 809, 5)]
private theorem checkC_50 : checkBlk 806 wC_50 = true := by decide +kernel
private def wC_51 : List (ℕ × ℕ × ℕ) := [(1, 809, 6), (10, 641, 10), (0, 821, 0), (0, 809, 7), (0, 821, 3), (0, 821, 4), (1, 821, 3), (0, 821, 5), (0, 827, 0), (0, 827, 2), (0, 821, 6), (0, 809, 8), (1, 821, 6), (0, 599, 13), (2, 821, 6), (0, 821, 7)]
private theorem checkC_51 : checkBlk 822 wC_51 = true := by decide +kernel
private def wC_52 : List (ℕ × ℕ × ℕ) := [(0, 827, 6), (1, 821, 7), (0, 227, 15), (0, 461, 14), (1, 227, 15), (0, 827, 7), (2, 227, 15), (0, 821, 8), (0, 809, 9), (1, 821, 8), (1, 809, 9), (2, 821, 8), (2, 809, 9), (0, 827, 8), (0, 239, 15), (0, 617, 13)]
private theorem checkC_52 : checkBlk 838 wC_52 = true := by decide +kernel
private def wC_53 : List (ℕ × ℕ × ℕ) := [(1, 239, 15), (1, 617, 13), (2, 239, 15), (2, 617, 13), (0, 821, 9), (3, 821, 8), (0, 857, 0), (0, 857, 2), (0, 857, 3), (0, 857, 4), (0, 827, 9), (0, 857, 5), (1, 827, 9), (0, 809, 10), (0, 857, 6), (1, 809, 10)]
private theorem checkC_53 : checkBlk 854 wC_53 = true := by decide +kernel
private def wC_54 : List (ℕ × ℕ × ℕ) := [(1, 857, 6), (2, 809, 10), (2, 857, 6), (0, 857, 7), (3, 857, 0), (1, 857, 7), (3, 857, 3), (0, 641, 13), (3, 827, 9), (0, 821, 10), (4, 827, 9), (0, 857, 8), (0, 269, 15), (1, 857, 8), (0, 881, 0), (0, 827, 10)]
private theorem checkC_54 : checkBlk 870 wC_54 = true := by decide +kernel
private def wC_55 : List (ℕ × ℕ × ℕ) := [(0, 881, 3), (0, 881, 4), (1, 881, 3), (0, 881, 5), (2, 881, 3), (1, 881, 5), (0, 881, 6), (2, 881, 5), (0, 281, 15), (0, 659, 13), (1, 281, 15), (0, 881, 7), (2, 281, 15), (1, 881, 7), (3, 881, 3), (0, 521, 14)]
private theorem checkC_55 : checkBlk 886 wC_55 = true := by decide +kernel
private def wC_56 : List (ℕ × ℕ × ℕ) := [(4, 881, 3), (1, 521, 14), (12, 599, 9), (0, 881, 8), (3, 881, 6), (1, 881, 8), (3, 281, 15), (2, 881, 8), (4, 281, 15), (3, 881, 7), (5, 881, 3), (0, 821, 11), (6, 881, 3), (0, 857, 10), (8, 227, 15), (1, 857, 10)]
private theorem checkC_56 : checkBlk 902 wC_56 = true := by decide +kernel
private def wC_57 : List (ℕ × ℕ × ℕ) := [(0, 881, 9), (0, 827, 11), (1, 881, 9), (1, 827, 11), (2, 881, 9), (2, 827, 11), (0, 311, 15), (6, 881, 7), (1, 311, 15), (3, 821, 11), (2, 311, 15), (3, 857, 10), (7, 881, 6), (4, 857, 10), (3, 881, 9), (3, 827, 11)]
private theorem checkC_57 : checkBlk 918 wC_57 = true := by decide +kernel
private def wC_58 : List (ℕ × ℕ × ℕ) := [(4, 881, 9), (4, 827, 11), (8, 857, 0), (8, 857, 2), (3, 311, 15), (0, 881, 10), (4, 311, 15), (1, 881, 10), (11, 599, 12), (2, 881, 10), (5, 881, 9), (5, 827, 11), (6, 881, 9), (6, 827, 11), (9, 857, 3), (0, 569, 14)]
private theorem checkC_58 : checkBlk 934 wC_58 = true := by decide +kernel
private def wC_59 : List (ℕ × ℕ × ℕ) := [(5, 311, 15), (1, 569, 14), (6, 311, 15), (2, 569, 14), (9, 857, 6), (4, 881, 10), (0, 809, 12), (7, 827, 11), (1, 809, 12), (9, 857, 7), (0, 347, 15), (8, 827, 10), (1, 347, 15), (3, 569, 14), (2, 347, 15), (4, 569, 14)]
private theorem checkC_59 : checkBlk 950 wC_59 = true := by decide +kernel
private def wC_60 : List (ℕ × ℕ × ℕ) := [(13, 659, 0), (6, 881, 10), (0, 821, 12), (10, 821, 8), (1, 821, 12), (8, 659, 13), (2, 821, 12), (0, 881, 11), (0, 827, 12), (1, 881, 11), (1, 827, 12), (2, 881, 11), (2, 827, 12), (0, 599, 14), (9, 281, 15), (1, 599, 14)]
private theorem checkC_60 : checkBlk 966 wC_60 = true := by decide +kernel
private def wC_61 : List (ℕ × ℕ × ℕ) := [(3, 821, 12), (2, 599, 14), (4, 821, 12), (10, 857, 2), (5, 347, 15), (3, 881, 11), (3, 827, 12), (4, 881, 11), (4, 827, 12), (8, 857, 10), (10, 857, 6), (0, 3, 16), (5, 821, 12), (0, 5, 16), (6, 821, 12), (0, 617, 14)]
private theorem checkC_61 : checkBlk 982 wC_61 = true := by decide +kernel
private def wC_62 : List (ℕ × ℕ × ℕ) := [(7, 347, 15), (1, 617, 14), (5, 827, 12), (0, 11, 16), (6, 827, 12), (1, 11, 16), (0, 857, 12), (2, 11, 16), (1, 857, 12), (0, 17, 16), (2, 857, 12), (1, 17, 16), (9, 311, 15), (2, 17, 16), (7, 827, 12), (4, 617, 14)]
private theorem checkC_62 : checkBlk 998 wC_62 = true := by decide +kernel
private def wC_63 : List (ℕ × ℕ × ℕ) := [(12, 599, 12), (3, 11, 16), (10, 881, 6), (4, 11, 16), (3, 857, 12), (0, 29, 16), (4, 857, 12), (0, 641, 14), (0, 1019, 0), (0, 1019, 2), (0, 1019, 3), (0, 1019, 4), (1, 1019, 3), (0, 1019, 5), (0, 881, 12), (1, 1019, 5)]
private theorem checkC_63 : checkBlk 1014 wC_63 = true := by decide +kernel
private def wC_64 : List (ℕ × ℕ × ℕ) := [(0, 1019, 6), (0, 41, 16), (0, 419, 15), (1, 41, 16), (0, 1031, 0), (0, 1019, 7), (0, 1031, 3), (0, 1031, 4), (1, 1031, 3), (0, 659, 14), (2, 1031, 3), (1, 659, 14), (0, 1031, 6), (0, 1019, 8), (0, 431, 15), (0, 809, 13)]
private theorem checkC_64 : checkBlk 1030 wC_64 = true := by decide +kernel
private def wC_65 : List (ℕ × ℕ × ℕ) := [(1, 431, 15), (0, 1031, 7), (2, 431, 15), (0, 59, 16), (3, 1031, 3), (1, 59, 16), (0, 1049, 0), (0, 1049, 2), (0, 1049, 3), (0, 1031, 8), (0, 1019, 9), (0, 821, 13), (1, 1019, 9), (1, 821, 13), (0, 1049, 6), (0, 71, 16)]
private theorem checkC_65 : checkBlk 1046 wC_65 = true := by decide +kernel
private def wC_66 : List (ℕ × ℕ × ℕ) := [(1, 1049, 6), (0, 827, 13), (0, 1061, 0), (0, 1049, 7), (0, 1061, 3), (0, 1061, 4), (0, 1031, 9), (0, 1061, 5), (1, 1031, 9), (1, 1061, 5), (0, 1061, 6), (0, 1049, 8), (0, 461, 15), (1, 1049, 8), (1, 461, 15), (0, 1019, 10)]
private theorem checkC_66 : checkBlk 1062 wC_66 = true := by decide +kernel
private def wC_67 : List (ℕ × ℕ × ℕ) := [(2, 461, 15), (1, 1019, 10), (3, 1061, 3), (2, 1019, 10), (3, 1031, 9), (3, 1061, 5), (4, 1031, 9), (0, 1061, 8), (0, 1049, 9), (1, 1061, 8), (1, 1049, 9), (0, 1031, 10), (2, 1049, 9), (0, 101, 16), (5, 1061, 3), (0, 857, 13)]
private theorem checkC_67 : checkBlk 1078 wC_67 = true := by decide +kernel
private def wC_68 : List (ℕ × ℕ × ℕ) := [(0, 1091, 0), (0, 1091, 2), (0, 1091, 3), (0, 107, 16), (0, 1061, 9), (0, 1091, 5), (1, 1061, 9), (1, 1091, 5), (0, 1091, 6), (2, 1091, 5), (1, 1091, 6), (3, 101, 16), (2, 1091, 6), (0, 1049, 10), (3, 1091, 0), (1, 1049, 10)]
private theorem checkC_68 : checkBlk 1094 wC_68 = true := by decide +kernel
private def wC_69 : List (ℕ × ℕ × ℕ) := [(3, 1091, 3), (0, 1019, 11), (3, 1061, 9), (1, 1019, 11), (4, 1061, 9), (0, 1091, 8), (3, 1091, 6), (0, 881, 13), (4, 1091, 6), (0, 1061, 10), (5, 1091, 0), (1, 1061, 10), (5, 1091, 3), (0, 1031, 11), (5, 1061, 9), (1, 1031, 11)]
private theorem checkC_69 : checkBlk 1110 wC_69 = true := by decide +kernel
private def wC_70 : List (ℕ × ℕ × ℕ) := [(6, 1061, 9), (0, 137, 16), (0, 1091, 9), (1, 137, 16), (1, 1091, 9), (2, 137, 16), (2, 1091, 9), (3, 1061, 10), (0, 521, 15), (4, 1061, 10), (1, 521, 15), (3, 1031, 11), (2, 521, 15), (0, 149, 16), (7, 1091, 6), (0, 1049, 11)]
private theorem checkC_70 : checkBlk 1126 wC_70 = true := by decide +kernel
private def wC_71 : List (ℕ × ℕ × ℕ) := [(3, 1091, 9), (1, 1049, 11), (4, 1091, 9), (2, 1049, 11), (9, 1049, 6), (6, 1061, 10), (3, 521, 15), (0, 1091, 10), (4, 521, 15), (1, 1091, 10), (9, 1061, 3), (0, 1061, 11), (0, 1151, 0), (0, 1151, 2), (0, 1151, 3), (0, 1151, 4)]
private theorem checkC_71 : checkBlk 1142 wC_71 = true := by decide +kernel
private def wC_72 : List (ℕ × ℕ × ℕ) := [(1, 1151, 3), (0, 1151, 5), (2, 1151, 3), (1, 1151, 5), (0, 1151, 6), (2, 1151, 5), (1, 1151, 6), (4, 1091, 10), (0, 1019, 12), (0, 1151, 7), (1, 1019, 12), (0, 179, 16), (2, 1019, 12), (1, 179, 16), (4, 1151, 3), (2, 179, 16)]
private theorem checkC_72 : checkBlk 1158 wC_72 = true := by decide +kernel
private def wC_73 : List (ℕ × ℕ × ℕ) := [(8, 1061, 9), (0, 1151, 8), (3, 1151, 6), (1, 1151, 8), (0, 1031, 12), (2, 1151, 8), (1, 1031, 12), (0, 191, 16), (0, 569, 15), (0, 1091, 11), (1, 569, 15), (1, 1091, 11), (2, 569, 15), (0, 197, 16), (0, 1151, 9), (0, 809, 14)]
private theorem checkC_73 : checkBlk 1174 wC_73 = true := by decide +kernel
private def wC_74 : List (ℕ × ℕ × ℕ) := [(1, 1151, 9), (1, 809, 14), (2, 1151, 9), (2, 809, 14), (4, 1031, 12), (3, 191, 16), (0, 1049, 12), (3, 1091, 11), (1, 1049, 12), (4, 1091, 11), (2, 1049, 12), (0, 821, 14), (3, 1151, 9), (1, 821, 14), (4, 1151, 9), (2, 821, 14)]
private theorem checkC_74 : checkBlk 1190 wC_74 = true := by decide +kernel
private def wC_75 : List (ℕ × ℕ × ℕ) := [(6, 1031, 12), (0, 827, 14), (0, 1061, 12), (0, 1151, 10), (1, 1061, 12), (1, 1151, 10), (0, 599, 15), (2, 1151, 10), (1, 599, 15), (3, 821, 14), (2, 599, 15), (0, 227, 16), (10, 1091, 0), (1, 227, 16), (7, 569, 15), (2, 227, 16)]
private theorem checkC_75 : checkBlk 1206 wC_75 = true := by decide +kernel
private def wC_76 : List (ℕ × ℕ × ℕ) := [(3, 1061, 12), (3, 1151, 10), (4, 1061, 12), (4, 1151, 10), (3, 599, 15), (5, 821, 14), (4, 599, 15), (0, 239, 16), (0, 617, 15), (1, 239, 16), (0, 1229, 0), (0, 1229, 2), (0, 1229, 3), (0, 1229, 4), (1, 1229, 3), (0, 857, 14)]
private theorem checkC_76 : checkBlk 1222 wC_76 = true := by decide +kernel
private def wC_77 : List (ℕ × ℕ × ℕ) := [(0, 1091, 12), (1, 857, 14), (0, 1229, 6), (2, 857, 14), (1, 1229, 6), (0, 1151, 11), (2, 1229, 6), (0, 1229, 7), (3, 1229, 0), (1, 1229, 7), (3, 1229, 3), (2, 1229, 7), (4, 1229, 3), (3, 857, 14), (3, 1091, 12), (0, 1229, 8)]
private theorem checkC_77 : checkBlk 1238 wC_77 = true := by decide +kernel
private def wC_78 : List (ℕ × ℕ × ℕ) := [(0, 641, 15), (0, 1019, 13), (1, 641, 15), (1, 1019, 13), (2, 641, 15), (0, 269, 16), (5, 1229, 3), (0, 881, 14), (6, 1229, 3), (1, 881, 14), (5, 1091, 12), (2, 881, 14), (0, 1229, 9), (0, 1031, 13), (1, 1229, 9), (1, 1031, 13)]
private theorem checkC_78 : checkBlk 1254 wC_78 = true := by decide +kernel
private def wC_79 : List (ℕ × ℕ × ℕ) := [(2, 1229, 9), (0, 281, 16), (0, 659, 15), (1, 281, 16), (1, 659, 15), (2, 281, 16), (2, 659, 15), (4, 881, 14), (7, 1229, 6), (5, 1229, 8), (0, 1277, 0), (0, 1277, 2), (0, 1277, 3), (0, 1277, 4), (1, 1277, 3), (0, 1049, 13)]
private theorem checkC_79 : checkBlk 1270 wC_79 = true := by decide +kernel
private def wC_80 : List (ℕ × ℕ × ℕ) := [(2, 1277, 3), (0, 1229, 10), (0, 1277, 6), (1, 1229, 10), (1, 1277, 6), (2, 1229, 10), (0, 1289, 0), (0, 1277, 7), (0, 1289, 3), (0, 1289, 4), (1, 1289, 3), (0, 1061, 13), (0, 1151, 12), (1, 1061, 13), (0, 1289, 6), (0, 311, 16)]
private theorem checkC_80 : checkBlk 1286 wC_80 = true := by decide +kernel
private def wC_81 : List (ℕ × ℕ × ℕ) := [(1, 1289, 6), (1, 311, 16), (0, 1301, 0), (0, 1289, 7), (0, 1301, 3), (0, 1301, 4), (1, 1301, 3), (0, 1301, 5), (2, 1301, 3), (1, 1301, 5), (0, 1301, 6), (0, 1289, 8), (0, 1277, 9), (1, 1289, 8), (1, 1277, 9), (0, 1301, 7)]
private theorem checkC_81 : checkBlk 1302 wC_81 = true := by decide +kernel
private def wC_82 : List (ℕ × ℕ × ℕ) := [(2, 1277, 9), (1, 1301, 7), (3, 1301, 3), (0, 1229, 11), (0, 1319, 0), (0, 1319, 2), (0, 1319, 3), (0, 1301, 8), (0, 1289, 9), (0, 1091, 13), (1, 1289, 9), (1, 1091, 13), (0, 1319, 6), (2, 1091, 13), (1, 1319, 6), (4, 1301, 7)]
private theorem checkC_82 : checkBlk 1318 wC_82 = true := by decide +kernel
private def wC_83 : List (ℕ × ℕ × ℕ) := [(2, 1319, 6), (0, 1277, 10), (3, 1319, 0), (0, 347, 16), (0, 1301, 9), (1, 347, 16), (1, 1301, 9), (2, 347, 16), (2, 1301, 9), (0, 1319, 8), (3, 1319, 6), (1, 1319, 8), (4, 1319, 6), (0, 1289, 10), (5, 1319, 0), (1, 1289, 10)]
private theorem checkC_83 : checkBlk 1334 wC_83 = true := by decide +kernel
private def wC_84 : List (ℕ × ℕ × ℕ) := [(5, 1319, 3), (2, 1289, 10), (3, 1301, 9), (4, 347, 16), (4, 1301, 9), (6, 1091, 13), (0, 1319, 9), (3, 1319, 8), (1, 1319, 9), (0, 1301, 10), (2, 1319, 9), (1, 1301, 10), (7, 1319, 3), (2, 1301, 10), (5, 1301, 9), (6, 347, 16)]
private theorem checkC_84 : checkBlk 1350 wC_84 = true := by decide +kernel
private def wC_85 : List (ℕ × ℕ × ℕ) := [(6, 1301, 9), (9, 1277, 2), (7, 1319, 6), (0, 1277, 11), (3, 1319, 9), (1, 1277, 11), (4, 1319, 9), (2, 1277, 11), (8, 1151, 12), (4, 1301, 10), (0, 1229, 12), (0, 1319, 10), (1, 1229, 12), (1, 1319, 10), (2, 1229, 12), (0, 1289, 11)]
private theorem checkC_85 : checkBlk 1366 wC_85 = true := by decide +kernel
private def wC_86 : List (ℕ × ℕ × ℕ) := [(5, 1319, 9), (1, 1289, 11), (6, 1319, 9), (2, 1289, 11), (9, 1289, 6), (0, 1151, 13), (8, 1301, 6), (1, 1151, 13), (3, 1229, 12), (2, 1151, 13), (4, 1229, 12), (0, 1301, 11), (7, 1319, 9), (1, 1301, 11), (10, 659, 15), (2, 1301, 11)]
private theorem checkC_86 : checkBlk 1382 wC_86 = true := by decide +kernel
private def wC_87 : List (ℕ × ℕ × ℕ) := [(8, 1319, 0), (0, 1019, 14), (8, 1319, 3), (1, 1019, 14), (5, 1229, 12), (2, 1019, 14), (6, 1229, 12), (6, 1319, 10), (8, 1319, 6), (3, 1301, 11), (9, 1319, 0), (0, 419, 16), (9, 1319, 3), (0, 1031, 14), (9, 1289, 9), (1, 1031, 14)]
private theorem checkC_87 : checkBlk 1398 wC_87 = true := by decide +kernel
private def wC_88 : List (ℕ × ℕ × ℕ) := [(7, 1229, 12), (2, 1031, 14), (9, 1319, 6), (10, 1277, 7), (10, 1289, 3), (5, 1301, 11), (15, 827, 12), (0, 431, 16), (0, 809, 15), (1, 431, 16), (0, 1277, 12), (2, 431, 16), (1, 1277, 12), (4, 1031, 14), (2, 1277, 12), (0, 1049, 14)]
private theorem checkC_88 : checkBlk 1414 wC_88 = true := by decide +kernel
private def wC_89 : List (ℕ × ℕ × ℕ) := [(0, 1427, 0), (0, 1427, 2), (0, 1427, 3), (0, 1427, 4), (0, 821, 15), (0, 1427, 5), (0, 1289, 12), (1, 1427, 5), (0, 1427, 6), (2, 1427, 5), (0, 827, 15), (0, 1061, 14), (1, 827, 15), (0, 1427, 7), (2, 827, 15), (1, 1427, 7)]
private theorem checkC_89 : checkBlk 1430 wC_89 = true := by decide +kernel
private def wC_90 : List (ℕ × ℕ × ℕ) := [(3, 1427, 3), (2, 1427, 7), (0, 1301, 12), (3, 1427, 5), (1, 1301, 12), (0, 461, 16), (2, 1301, 12), (1, 461, 16), (0, 1451, 0), (0, 1451, 2), (0, 1451, 3), (0, 1451, 4), (1, 1451, 3), (0, 1451, 5), (2, 1451, 3), (1, 1451, 5)]
private theorem checkC_90 : checkBlk 1446 wC_90 = true := by decide +kernel
private def wC_91 : List (ℕ × ℕ × ℕ) := [(0, 1451, 6), (2, 1451, 5), (0, 1427, 9), (0, 1229, 13), (0, 1319, 12), (0, 1451, 7), (1, 1319, 12), (1, 1451, 7), (0, 857, 15), (0, 1091, 14), (1, 857, 15), (1, 1091, 14), (2, 857, 15), (0, 1451, 8), (3, 1451, 6), (1, 1451, 8)]
private theorem checkC_91 : checkBlk 1462 wC_91 = true := by decide +kernel
private def wC_92 : List (ℕ × ℕ × ℕ) := [(3, 1427, 9), (2, 1451, 8), (3, 1319, 12), (3, 1451, 7), (4, 1319, 12), (4, 1451, 7), (0, 1481, 0), (0, 1427, 10), (0, 1481, 3), (0, 1481, 4), (0, 1451, 9), (0, 1481, 5), (0, 1487, 0), (0, 1487, 2), (0, 1481, 6), (0, 1487, 4)]
private theorem checkC_92 : checkBlk 1478 wC_92 = true := by decide +kernel
private def wC_93 : List (ℕ × ℕ × ℕ) := [(0, 881, 15), (0, 1487, 5), (1, 881, 15), (0, 1481, 7), (0, 1487, 6), (1, 1481, 7), (1, 1487, 6), (2, 1481, 7), (2, 1487, 6), (0, 1487, 7), (3, 1487, 0), (0, 1481, 8), (3, 1481, 6), (1, 1481, 8), (3, 881, 15), (0, 1451, 10)]
private theorem checkC_93 : checkBlk 1494 wC_93 = true := by decide +kernel
private def wC_94 : List (ℕ × ℕ × ℕ) := [(4, 881, 15), (0, 521, 16), (3, 1487, 6), (0, 1277, 13), (4, 1487, 6), (1, 1277, 13), (5, 1487, 0), (2, 1277, 13), (0, 1481, 9), (0, 1427, 11), (1, 1481, 9), (1, 1427, 11), (2, 1481, 9), (2, 1427, 11), (0, 1487, 9), (0, 1289, 13)]
private theorem checkC_94 : checkBlk 1510 wC_94 = true := by decide +kernel
private def wC_95 : List (ℕ × ℕ × ℕ) := [(1, 1487, 9), (1, 1289, 13), (2, 1487, 9), (2, 1289, 13), (7, 1481, 6), (0, 1151, 14), (3, 1481, 9), (1, 1151, 14), (4, 1481, 9), (2, 1151, 14), (7, 1487, 6), (0, 1301, 13), (3, 1487, 9), (0, 1481, 10), (4, 1487, 9), (1, 1481, 10)]
private theorem checkC_95 : checkBlk 1526 wC_95 = true := by decide +kernel
private def wC_96 : List (ℕ × ℕ × ℕ) := [(8, 1319, 12), (0, 1451, 11), (5, 1481, 9), (0, 1487, 10), (6, 1481, 9), (1, 1487, 10), (9, 1451, 6), (2, 1487, 10), (5, 1487, 9), (3, 1301, 13), (6, 1487, 9), (3, 1481, 10), (10, 1427, 0), (0, 1319, 13), (7, 1481, 9), (1, 1319, 13)]
private theorem checkC_96 : checkBlk 1542 wC_96 = true := by decide +kernel
private def wC_97 : List (ℕ × ℕ × ℕ) := [(10, 821, 15), (0, 569, 16), (8, 1481, 0), (1, 569, 16), (7, 1487, 9), (2, 569, 16), (8, 1451, 9), (5, 1481, 10), (8, 1487, 0), (6, 1481, 10), (8, 1481, 6), (3, 1319, 13), (8, 881, 15), (4, 1319, 13), (9, 1481, 3), (0, 1481, 11)]
private theorem checkC_97 : checkBlk 1558 wC_97 = true := by decide +kernel
private def wC_98 : List (ℕ × ℕ × ℕ) := [(0, 1427, 12), (1, 1481, 11), (1, 1427, 12), (2, 1481, 11), (2, 1427, 12), (0, 1487, 11), (9, 881, 15), (1, 1487, 11), (12, 1277, 9), (2, 1487, 11), (9, 1487, 6), (5, 569, 16), (10, 1451, 6), (3, 1481, 11), (3, 1427, 12), (0, 599, 16)]
private theorem checkC_98 : checkBlk 1574 wC_98 = true := by decide +kernel
private def wC_99 : List (ℕ × ℕ × ℕ) := [(4, 1427, 12), (1, 599, 16), (12, 1319, 3), (2, 599, 16), (8, 1481, 9), (4, 1487, 11), (13, 1289, 0), (7, 569, 16), (0, 1451, 12), (5, 1481, 11), (1, 1451, 12), (6, 1481, 11), (2, 1451, 12), (0, 3, 17), (9, 1481, 9), (0, 5, 17)]
private theorem checkC_99 : checkBlk 1590 wC_99 = true := by decide +kernel
private def wC_100 : List (ℕ × ℕ × ℕ) := [(12, 1301, 9), (0, 617, 16), (10, 1481, 0), (0, 1229, 14), (0, 1607, 0), (0, 11, 17), (0, 1607, 3), (0, 1607, 4), (1, 1607, 3), (0, 1607, 5), (2, 1607, 3), (0, 17, 17), (0, 1607, 6), (1, 17, 17), (1, 1607, 6), (2, 17, 17)]
private theorem checkC_100 : checkBlk 1606 wC_100 = true := by decide +kernel
private def wC_101 : List (ℕ × ℕ × ℕ) := [(0, 1619, 0), (0, 1607, 7), (0, 1619, 3), (0, 1619, 4), (1, 1619, 3), (0, 1619, 5), (0, 1481, 12), (0, 29, 17), (0, 1619, 6), (0, 641, 16), (0, 1019, 15), (1, 641, 16), (0, 1487, 12), (0, 1619, 7), (1, 1487, 12), (1, 1619, 7)]
private theorem checkC_101 : checkBlk 1622 wC_101 = true := by decide +kernel
private def wC_102 : List (ℕ × ℕ × ℕ) := [(2, 1487, 12), (2, 1619, 7), (4, 1619, 3), (0, 41, 17), (3, 1481, 12), (0, 1619, 8), (0, 1031, 15), (1, 1619, 8), (1, 1031, 15), (2, 1619, 8), (2, 1031, 15), (0, 659, 16), (4, 1487, 12), (1, 659, 16), (6, 1619, 3), (2, 659, 16)]
private theorem checkC_102 : checkBlk 1638 wC_102 = true := by decide +kernel
private def wC_103 : List (ℕ × ℕ × ℕ) := [(5, 1481, 12), (3, 41, 17), (0, 1619, 9), (0, 1277, 14), (1, 1619, 9), (0, 59, 17), (2, 1619, 9), (1, 59, 17), (0, 1049, 15), (0, 1427, 13), (1, 1049, 15), (0, 1607, 10), (2, 1049, 15), (1, 1607, 10), (7, 1619, 6), (0, 1289, 14)]
private theorem checkC_103 : checkBlk 1654 wC_103 = true := by decide +kernel
private def wC_104 : List (ℕ × ℕ × ℕ) := [(0, 1667, 0), (0, 71, 17), (0, 1667, 3), (0, 1667, 4), (0, 1061, 15), (0, 1667, 5), (1, 1061, 15), (0, 1619, 10), (0, 1667, 6), (1, 1619, 10), (1, 1667, 6), (0, 1301, 14), (2, 1667, 6), (0, 1667, 7), (3, 1667, 0), (1, 1667, 7)]
private theorem checkC_104 : checkBlk 1670 wC_104 = true := by decide +kernel
private def wC_105 : List (ℕ × ℕ × ℕ) := [(3, 1667, 3), (0, 1451, 13), (3, 1061, 15), (1, 1451, 13), (4, 1061, 15), (0, 1667, 8), (3, 1667, 6), (1, 1667, 8), (4, 1667, 6), (2, 1667, 8), (5, 1667, 0), (3, 1667, 7), (5, 1667, 3), (0, 1319, 14), (0, 1697, 0), (0, 101, 17)]
private theorem checkC_105 : checkBlk 1686 wC_105 = true := by decide +kernel
private def wC_106 : List (ℕ × ℕ × ℕ) := [(0, 1697, 3), (0, 1697, 4), (0, 1091, 15), (0, 1697, 5), (1, 1091, 15), (0, 107, 17), (0, 1697, 6), (1, 107, 17), (1, 1697, 6), (0, 1619, 11), (2, 1697, 6), (0, 1697, 7), (3, 1697, 0), (1, 1697, 7), (3, 1697, 3), (0, 1481, 13)]
private theorem checkC_106 : checkBlk 1702 wC_106 = true := by decide +kernel
private def wC_107 : List (ℕ × ℕ × ℕ) := [(3, 1091, 15), (1, 1481, 13), (4, 1091, 15), (0, 1697, 8), (3, 1697, 6), (0, 1487, 13), (0, 1721, 0), (0, 1667, 10), (0, 1721, 3), (0, 1721, 4), (1, 1721, 3), (0, 1721, 5), (2, 1721, 3), (1, 1721, 5), (0, 1721, 6), (2, 1721, 5)]
private theorem checkC_107 : checkBlk 1718 wC_107 = true := by decide +kernel
private def wC_108 : List (ℕ × ℕ × ℕ) := [(0, 1697, 9), (3, 1697, 8), (1, 1697, 9), (0, 137, 17), (2, 1697, 9), (1, 137, 17), (3, 1721, 3), (2, 137, 17), (4, 1721, 3), (3, 1721, 5), (13, 827, 15), (0, 1721, 8), (3, 1721, 6), (1, 1721, 8), (3, 1697, 9), (0, 149, 17)]
private theorem checkC_108 : checkBlk 1734 wC_108 = true := by decide +kernel
private def wC_109 : List (ℕ × ℕ × ℕ) := [(4, 1697, 9), (1, 149, 17), (5, 1721, 3), (2, 149, 17), (0, 1607, 12), (0, 1697, 10), (1, 1607, 12), (1, 1697, 10), (0, 1721, 9), (0, 1667, 11), (1, 1721, 9), (1, 1667, 11), (2, 1721, 9), (2, 1667, 11), (0, 1151, 15), (4, 149, 17)]
private theorem checkC_109 : checkBlk 1750 wC_109 = true := by decide +kernel
private def wC_110 : List (ℕ × ℕ × ℕ) := [(0, 1619, 12), (7, 1721, 5), (1, 1619, 12), (3, 1697, 10), (2, 1619, 12), (4, 1697, 10), (3, 1721, 9), (3, 1667, 11), (4, 1721, 9), (4, 1667, 11), (8, 1697, 0), (6, 149, 17), (3, 1151, 15), (0, 179, 17), (3, 1619, 12), (1, 179, 17)]
private theorem checkC_110 : checkBlk 1766 wC_110 = true := by decide +kernel
private def wC_111 : List (ℕ × ℕ × ℕ) := [(4, 1619, 12), (2, 179, 17), (5, 1721, 9), (5, 1667, 11), (6, 1721, 9), (6, 1667, 11), (9, 1697, 3), (0, 1697, 11), (0, 1787, 0), (0, 191, 17), (0, 1787, 3), (0, 1787, 4), (1, 1787, 3), (0, 1787, 5), (2, 1787, 3), (0, 197, 17)]
private theorem checkC_111 : checkBlk 1782 wC_111 = true := by decide +kernel
private def wC_112 : List (ℕ × ℕ × ℕ) := [(0, 1787, 6), (0, 809, 16), (1, 1787, 6), (1, 809, 16), (2, 1787, 6), (0, 1787, 7), (3, 1787, 0), (1, 1787, 7), (3, 1787, 3), (0, 1427, 14), (4, 1787, 3), (1, 1427, 14), (8, 1697, 9), (0, 821, 16), (3, 1787, 6), (0, 1721, 11)]
private theorem checkC_112 : checkBlk 1798 wC_112 = true := by decide +kernel
private def wC_113 : List (ℕ × ℕ × ℕ) := [(0, 1667, 12), (1, 1721, 11), (1, 1667, 12), (0, 827, 16), (2, 1667, 12), (1, 827, 16), (6, 1787, 3), (2, 827, 16), (13, 1481, 9), (4, 1427, 14), (0, 1787, 9), (3, 821, 16), (1, 1787, 9), (0, 227, 17), (2, 1787, 9), (1, 227, 17)]
private theorem checkC_113 : checkBlk 1814 wC_113 = true := by decide +kernel
private def wC_114 : List (ℕ × ℕ × ℕ) := [(4, 1667, 12), (0, 1451, 14), (10, 1697, 6), (1, 1451, 14), (8, 1721, 9), (2, 1451, 14), (7, 1787, 6), (5, 821, 16), (3, 1787, 9), (0, 239, 17), (4, 1787, 9), (1, 239, 17), (0, 1229, 15), (0, 1607, 13), (0, 1697, 12), (0, 1787, 10)]
private theorem checkC_114 : checkBlk 1830 wC_114 = true := by decide +kernel
private def wC_115 : List (ℕ × ℕ × ℕ) := [(1, 1697, 12), (0, 857, 16), (2, 1697, 12), (1, 857, 16), (5, 1787, 9), (2, 857, 16), (6, 1787, 9), (3, 239, 17), (16, 1151, 3), (0, 1619, 13), (3, 1229, 15), (1, 1619, 13), (3, 1697, 12), (2, 1619, 13), (4, 1697, 12), (0, 1481, 14)]
private theorem checkC_115 : checkBlk 1846 wC_115 = true := by decide +kernel
private def wC_116 : List (ℕ × ℕ × ℕ) := [(7, 1787, 9), (1, 1481, 14), (16, 1019, 12), (2, 1481, 14), (8, 1787, 0), (0, 1487, 14), (0, 1721, 12), (0, 269, 17), (1, 1721, 12), (0, 881, 16), (2, 1721, 12), (1, 881, 16), (0, 1871, 0), (0, 1871, 2), (0, 1871, 3), (0, 1871, 4)]
private theorem checkC_116 : checkBlk 1862 wC_116 = true := by decide +kernel
private def wC_117 : List (ℕ × ℕ × ℕ) := [(1, 1871, 3), (0, 1787, 11), (0, 1877, 0), (0, 281, 17), (0, 1871, 6), (0, 1877, 4), (1, 1871, 6), (0, 1877, 5), (2, 1871, 6), (0, 1871, 7), (0, 1877, 6), (1, 1871, 7), (0, 1277, 15), (2, 1871, 7), (1, 1277, 15), (0, 1877, 7)]
private theorem checkC_117 : checkBlk 1878 wC_117 = true := by decide +kernel
private def wC_118 : List (ℕ × ℕ × ℕ) := [(2, 1277, 15), (0, 1871, 8), (3, 1871, 6), (1, 1871, 8), (4, 1871, 6), (2, 1871, 8), (5, 1871, 0), (0, 1877, 8), (0, 1289, 15), (0, 1667, 13), (1, 1289, 15), (1, 1667, 13), (2, 1289, 15), (2, 1667, 13), (0, 1871, 9), (3, 1871, 8)]
private theorem checkC_118 : checkBlk 1894 wC_118 = true := by decide +kernel
private def wC_119 : List (ℕ × ℕ × ℕ) := [(1, 1871, 9), (0, 311, 17), (2, 1871, 9), (1, 311, 17), (0, 1301, 15), (2, 311, 17), (1, 1301, 15), (3, 1667, 13), (2, 1301, 15), (4, 1667, 13), (7, 1871, 6), (5, 1871, 8), (3, 1871, 9), (6, 1871, 8), (4, 1871, 9), (3, 311, 17)]
private theorem checkC_119 : checkBlk 1910 wC_119 = true := by decide +kernel
private def wC_120 : List (ℕ × ℕ × ℕ) := [(7, 1877, 6), (4, 311, 17), (3, 1301, 15), (0, 1871, 10), (4, 1301, 15), (1, 1871, 10), (0, 1319, 15), (0, 1697, 13), (0, 1787, 12), (0, 1877, 10), (0, 1931, 3), (0, 1931, 4), (1, 1931, 3), (0, 1931, 5), (2, 1931, 3), (1, 1931, 5)]
private theorem checkC_120 : checkBlk 1926 wC_120 = true := by decide +kernel
private def wC_121 : List (ℕ × ℕ × ℕ) := [(0, 1931, 6), (2, 1931, 5), (1, 1931, 6), (4, 1871, 10), (2, 1931, 6), (0, 347, 17), (3, 1787, 12), (1, 347, 17), (3, 1931, 3), (2, 347, 17), (0, 1949, 0), (0, 1949, 2), (0, 1949, 3), (0, 1931, 8), (1, 1949, 3), (0, 1721, 13)]
private theorem checkC_121 : checkBlk 1942 wC_121 = true := by decide +kernel
private def wC_122 : List (ℕ × ℕ × ℕ) := [(2, 1949, 3), (1, 1721, 13), (0, 1949, 6), (2, 1721, 13), (1, 1949, 6), (0, 1871, 11), (2, 1949, 6), (0, 1949, 7), (3, 1949, 0), (1, 1949, 7), (0, 1931, 9), (0, 1877, 11), (1, 1931, 9), (1, 1877, 11), (2, 1931, 9), (0, 1949, 8)]
private theorem checkC_122 : checkBlk 1958 wC_122 = true := by decide +kernel
private def wC_123 : List (ℕ × ℕ × ℕ) := [(3, 1949, 6), (1, 1949, 8), (4, 1949, 6), (2, 1949, 8), (5, 1949, 0), (3, 1949, 7), (5, 1949, 3), (4, 1949, 7), (3, 1931, 9), (3, 1877, 11), (4, 1931, 9), (4, 1877, 11), (0, 1949, 9), (0, 1607, 14), (1, 1949, 9), (0, 1931, 10)]
private theorem checkC_123 : checkBlk 1974 wC_123 = true := by decide +kernel
private def wC_124 : List (ℕ × ℕ × ℕ) := [(2, 1949, 9), (1, 1931, 10), (7, 1949, 3), (2, 1931, 10), (5, 1931, 9), (5, 1877, 11), (6, 1931, 9), (6, 1877, 11), (7, 1949, 6), (0, 1619, 14), (0, 1997, 0), (0, 1997, 2), (0, 1997, 3), (0, 1997, 4), (1, 1997, 3), (0, 1997, 5)]
private theorem checkC_124 : checkBlk 1990 wC_124 = true := by decide +kernel
private def wC_125 : List (ℕ × ℕ × ℕ) := [(2, 1997, 3), (0, 1949, 10), (0, 1997, 6), (0, 1019, 16), (1, 1997, 6), (1, 1019, 16), (2, 1997, 6), (0, 1997, 7), (3, 1997, 0), (1, 1997, 7), (3, 1997, 3), (2, 1997, 7), (0, 1871, 12), (0, 419, 17), (1, 1871, 12), (0, 1031, 16)]
private theorem checkC_125 : checkBlk 2006 wC_125 = true := by decide +kernel
private def wC_126 : List (ℕ × ℕ × ℕ) := [(2, 1871, 12), (0, 1787, 13), (0, 1877, 12), (1, 1787, 13), (1, 1877, 12), (2, 1787, 13), (2, 1877, 12), (4, 1997, 7), (0, 2027, 0), (0, 431, 17), (0, 2027, 3), (0, 2027, 4), (0, 1997, 9), (0, 2027, 5), (1, 1997, 9), (1, 2027, 5)]
private theorem checkC_126 : checkBlk 2022 wC_126 = true := by decide +kernel
private def wC_127 : List (ℕ × ℕ × ℕ) := [(0, 2027, 6), (0, 1049, 16), (0, 1427, 15), (0, 1949, 11), (1, 1427, 15), (0, 2027, 7), (2, 1427, 15), (1, 2027, 7), (3, 2027, 3), (0, 1667, 14), (3, 1997, 9), (1, 1667, 14), (4, 1997, 9), (0, 1061, 16), (3, 2027, 6), (1, 1061, 16)]
private theorem checkC_127 : checkBlk 2038 wC_127 = true := by decide +kernel
private def wC_128 : List (ℕ × ℕ × ℕ) := [(3, 1427, 15), (0, 1997, 10), (4, 1427, 15), (1, 1997, 10), (5, 2027, 3), (2, 1997, 10), (5, 1997, 9), (0, 461, 17), (6, 1997, 9), (1, 461, 17), (0, 1451, 15), (2, 461, 17), (1, 1451, 15), (4, 1061, 16), (2, 1451, 15), (3, 1997, 10)]
private theorem checkC_128 : checkBlk 2054 wC_128 = true := by decide +kernel
private def wC_129 : List (ℕ × ℕ × ℕ) := [(7, 2027, 3), (4, 1997, 10), (7, 1997, 9), (5, 1667, 14), (15, 1481, 12), (3, 461, 17), (7, 2027, 6), (0, 1697, 14), (0, 1931, 12), (1, 1697, 14), (1, 1931, 12), (0, 1091, 16), (2, 1931, 12), (1, 1091, 16), (0, 2081, 0), (0, 2027, 10)]
private theorem checkC_129 : checkBlk 2070 wC_129 = true := by decide +kernel
private def wC_130 : List (ℕ × ℕ × ℕ) := [(0, 2081, 3), (0, 2081, 4), (1, 2081, 3), (0, 1997, 11), (0, 2087, 0), (0, 2087, 2), (0, 2081, 6), (0, 2087, 4), (0, 1481, 15), (0, 2087, 5), (0, 1949, 12), (0, 2081, 7), (0, 2087, 6), (1, 2081, 7), (0, 1487, 15), (0, 1721, 14)]
private theorem checkC_130 : checkBlk 2086 wC_130 = true := by decide +kernel
private def wC_131 : List (ℕ × ℕ × ℕ) := [(1, 1487, 15), (0, 2087, 7), (2, 1487, 15), (0, 2081, 8), (3, 2081, 6), (0, 1871, 13), (3, 1481, 15), (1, 1871, 13), (3, 1949, 12), (0, 2087, 8), (3, 2087, 6), (0, 1877, 13), (0, 2111, 0), (0, 2111, 2), (0, 2111, 3), (0, 2111, 4)]
private theorem checkC_131 : checkBlk 2102 wC_131 = true := by decide +kernel
private def wC_132 : List (ℕ × ℕ × ℕ) := [(0, 2081, 9), (0, 2027, 11), (1, 2081, 9), (0, 521, 17), (0, 2111, 6), (1, 521, 17), (0, 2087, 9), (2, 521, 17), (1, 2087, 9), (0, 2111, 7), (2, 2087, 9), (1, 2111, 7), (3, 2111, 3), (2, 2111, 7), (0, 2129, 0), (0, 2129, 2)]
private theorem checkC_132 : checkBlk 2118 wC_132 = true := by decide +kernel
private def wC_133 : List (ℕ × ℕ × ℕ) := [(0, 2129, 3), (0, 2111, 8), (1, 2129, 3), (0, 2129, 5), (2, 2129, 3), (0, 2081, 10), (0, 2129, 6), (0, 1151, 16), (1, 2129, 6), (1, 1151, 16), (0, 1997, 12), (0, 2087, 10), (0, 2141, 3), (0, 2141, 4), (0, 2111, 9), (0, 2141, 5)]
private theorem checkC_133 : checkBlk 2134 wC_133 = true := by decide +kernel
private def wC_134 : List (ℕ × ℕ × ℕ) := [(1, 2111, 9), (1, 2141, 5), (0, 2141, 6), (0, 2129, 8), (1, 2141, 6), (1, 2129, 8), (2, 2141, 6), (0, 2141, 7), (3, 1997, 12), (1, 2141, 7), (3, 2141, 3), (2, 2141, 7), (3, 2111, 9), (3, 2141, 5), (4, 2111, 9), (0, 2141, 8)]
private theorem checkC_134 : checkBlk 2150 wC_134 = true := by decide +kernel
private def wC_135 : List (ℕ × ℕ × ℕ) := [(0, 2129, 9), (0, 1787, 14), (1, 2129, 9), (0, 569, 17), (2, 2129, 9), (1, 569, 17), (5, 2141, 3), (0, 2081, 11), (0, 2027, 12), (1, 2081, 11), (1, 2027, 12), (2, 2081, 11), (0, 2141, 9), (0, 2087, 11), (1, 2141, 9), (1, 2087, 11)]
private theorem checkC_135 : checkBlk 2166 wC_135 = true := by decide +kernel
private def wC_136 : List (ℕ × ℕ × ℕ) := [(2, 2141, 9), (2, 2087, 11), (7, 2141, 3), (0, 1949, 13), (7, 2111, 9), (0, 2129, 10), (3, 2027, 12), (1, 2129, 10), (4, 2027, 12), (2, 2129, 10), (3, 2141, 9), (3, 2087, 11), (4, 2141, 9), (4, 2087, 11), (11, 1997, 0), (6, 569, 17)]
private theorem checkC_136 : checkBlk 2182 wC_136 = true := by decide +kernel
private def wC_137 : List (ℕ × ℕ × ℕ) := [(8, 2111, 6), (0, 599, 17), (5, 2027, 12), (1, 599, 17), (6, 2027, 12), (0, 2111, 11), (5, 2141, 9), (1, 2111, 11), (6, 2141, 9), (2, 2111, 11), (8, 2129, 0), (8, 2129, 2), (8, 2129, 3), (5, 1949, 13), (7, 2027, 12), (3, 599, 17)]
private theorem checkC_137 : checkBlk 2198 wC_137 = true := by decide +kernel
private def wC_138 : List (ℕ × ℕ × ℕ) := [(10, 2087, 0), (4, 599, 17), (7, 2141, 9), (0, 617, 17), (9, 2129, 0), (0, 1229, 16), (0, 1607, 15), (0, 2129, 11), (1, 1607, 15), (1, 2129, 11), (2, 1607, 15), (2, 2129, 11), (9, 2129, 6), (6, 599, 17), (0, 2081, 12), (5, 2111, 11)]
private theorem checkC_138 : checkBlk 2214 wC_138 = true := by decide +kernel
private def wC_139 : List (ℕ × ℕ × ℕ) := [(1, 2081, 12), (3, 617, 17), (0, 1619, 15), (0, 1997, 13), (0, 2087, 12), (1, 1997, 13), (1, 2087, 12), (2, 1997, 13), (2, 2087, 12), (9, 2129, 8), (0, 2237, 0), (0, 641, 17), (0, 2237, 3), (0, 2237, 4), (1, 2237, 3), (0, 2237, 5)]
private theorem checkC_139 : checkBlk 2230 wC_139 = true := by decide +kernel
private def wC_140 : List (ℕ × ℕ × ℕ) := [(2, 2237, 3), (1, 2237, 5), (0, 2237, 6), (2, 2237, 5), (1, 2237, 6), (0, 1871, 14), (2, 2237, 6), (0, 2237, 7), (3, 2237, 0), (1, 2237, 7), (3, 2237, 3), (0, 1877, 14), (0, 2111, 12), (0, 659, 17), (1, 2111, 12), (0, 2237, 8)]
private theorem checkC_140 : checkBlk 2246 wC_140 = true := by decide +kernel
private def wC_141 : List (ℕ × ℕ × ℕ) := [(2, 2111, 12), (0, 2027, 13), (4, 2237, 6), (1, 2027, 13), (5, 2237, 0), (0, 1277, 16), (5, 2237, 3), (1, 1277, 16), (0, 2267, 0), (0, 2267, 2), (0, 2267, 3), (0, 2267, 4), (0, 2237, 9), (0, 2267, 5), (0, 2129, 12), (1, 2267, 5)]
private theorem checkC_141 : checkBlk 2262 wC_141 = true := by decide +kernel
private def wC_142 : List (ℕ × ℕ × ℕ) := [(0, 2267, 6), (0, 1289, 16), (0, 1667, 15), (1, 1289, 16), (1, 1667, 15), (0, 2267, 7), (2, 1667, 15), (1, 2267, 7), (3, 2267, 3), (2, 2267, 7), (0, 2141, 12), (3, 2267, 5), (1, 2141, 12), (0, 1301, 16), (2, 2141, 12), (1, 1301, 16)]
private theorem checkC_142 : checkBlk 2278 wC_142 = true := by decide +kernel
private def wC_143 : List (ℕ × ℕ × ℕ) := [(3, 1667, 15), (0, 2237, 10), (4, 1667, 15), (1, 2237, 10), (5, 2267, 3), (2, 2237, 10), (5, 2237, 9), (5, 2267, 5), (3, 2141, 12), (6, 2267, 5), (0, 2267, 9), (3, 1301, 16), (1, 2267, 9), (4, 1301, 16), (2, 2267, 9), (0, 1319, 16)]
private theorem checkC_143 : checkBlk 2294 wC_143 = true := by decide +kernel
private def wC_144 : List (ℕ × ℕ × ℕ) := [(0, 1697, 15), (0, 1931, 14), (0, 2309, 0), (0, 2309, 2), (0, 2309, 3), (0, 2309, 4), (1, 2309, 3), (0, 2081, 13), (2, 2309, 3), (1, 2081, 13), (0, 2309, 6), (2, 2081, 13), (1, 2309, 6), (0, 2087, 13), (2, 2309, 6), (0, 2267, 10)]
private theorem checkC_144 : checkBlk 2310 wC_144 = true := by decide +kernel
private def wC_145 : List (ℕ × ℕ × ℕ) := [(3, 2309, 0), (1, 2267, 10), (3, 2309, 3), (0, 1949, 14), (4, 2309, 3), (1, 1949, 14), (6, 2267, 9), (0, 2309, 8), (0, 1721, 15), (1, 2309, 8), (1, 1721, 15), (2, 2309, 8), (2, 1721, 15), (3, 2267, 10), (5, 2309, 3), (4, 2267, 10)]
private theorem checkC_145 : checkBlk 2326 wC_145 = true := by decide +kernel
private def wC_146 : List (ℕ × ℕ × ℕ) := [(0, 2339, 0), (0, 2339, 2), (0, 2339, 3), (0, 2339, 4), (0, 2309, 9), (0, 2111, 13), (1, 2309, 9), (1, 2111, 13), (0, 2339, 6), (2, 2111, 13), (1, 2339, 6), (6, 2267, 10), (2, 2339, 6), (0, 2339, 7), (3, 2339, 0), (1, 2339, 7)]
private theorem checkC_146 : checkBlk 2342 wC_146 = true := by decide +kernel
private def wC_147 : List (ℕ × ℕ × ℕ) := [(3, 2339, 3), (0, 2267, 11), (3, 2309, 9), (1, 2267, 11), (4, 2309, 9), (0, 2339, 8), (3, 2339, 6), (0, 2129, 13), (4, 2339, 6), (0, 2309, 10), (5, 2339, 0), (1, 2309, 10), (5, 2339, 3), (2, 2309, 10), (5, 2309, 9), (3, 2267, 11)]
private theorem checkC_147 : checkBlk 2358 wC_147 = true := by decide +kernel
private def wC_148 : List (ℕ × ℕ × ℕ) := [(6, 2309, 9), (4, 2267, 11), (0, 2339, 9), (0, 1997, 14), (1, 2339, 9), (1, 1997, 14), (2, 2339, 9), (2, 1997, 14), (7, 2339, 3), (4, 2309, 10), (0, 2237, 12), (0, 2381, 2), (0, 2381, 3), (0, 2381, 4), (1, 2381, 3), (0, 2381, 5)]
private theorem checkC_148 : checkBlk 2374 wC_148 = true := by decide +kernel
private def wC_149 : List (ℕ × ℕ × ℕ) := [(2, 2381, 3), (1, 2381, 5), (0, 2381, 6), (2, 2381, 5), (1, 2381, 6), (6, 2309, 10), (2, 2381, 6), (0, 2339, 10), (3, 2237, 12), (1, 2339, 10), (0, 1787, 15), (0, 2309, 11), (1, 1787, 15), (1, 2309, 11), (2, 1787, 15), (0, 2381, 8)]
private theorem checkC_149 : checkBlk 2390 wC_149 = true := by decide +kernel
private def wC_150 : List (ℕ × ℕ × ℕ) := [(3, 2381, 6), (0, 2027, 14), (4, 2381, 6), (0, 809, 17), (5, 2237, 12), (1, 809, 17), (5, 2381, 3), (2, 809, 17), (0, 2267, 12), (3, 2309, 11), (1, 2267, 12), (0, 1427, 16), (0, 2381, 9), (1, 1427, 16), (1, 2381, 9), (0, 821, 17)]
private theorem checkC_150 : checkBlk 2406 wC_150 = true := by decide +kernel
private def wC_151 : List (ℕ × ℕ × ℕ) := [(2, 2381, 9), (1, 821, 17), (7, 2381, 3), (2, 821, 17), (5, 1787, 15), (0, 827, 17), (3, 2267, 12), (1, 827, 17), (4, 2267, 12), (0, 2339, 11), (3, 2381, 9), (1, 2339, 11), (4, 2381, 9), (2, 2339, 11), (9, 2339, 6), (4, 821, 17)]
private theorem checkC_151 : checkBlk 2422 wC_151 = true := by decide +kernel
private def wC_152 : List (ℕ × ℕ × ℕ) := [(7, 1787, 15), (0, 2381, 10), (5, 2267, 12), (0, 1451, 16), (6, 2267, 12), (1, 1451, 16), (5, 2381, 9), (2, 1451, 16), (6, 2381, 9), (4, 2339, 11), (13, 1997, 12), (6, 821, 17), (13, 2141, 3), (9, 2129, 13), (7, 2267, 12), (3, 2381, 10)]
private theorem checkC_152 : checkBlk 2438 wC_152 = true := by decide +kernel
private def wC_153 : List (ℕ × ℕ × ℕ) := [(11, 2111, 12), (3, 1451, 16), (0, 2309, 12), (0, 857, 17), (1, 2309, 12), (1, 857, 17), (2, 2309, 12), (0, 2081, 14), (8, 2381, 3), (1, 2081, 14), (15, 1871, 12), (2, 2081, 14), (10, 2339, 0), (0, 2087, 14), (8, 2381, 6), (1, 2087, 14)]
private theorem checkC_153 : checkBlk 2454 wC_153 = true := by decide +kernel
private def wC_154 : List (ℕ × ℕ × ℕ) := [(3, 2309, 12), (0, 1481, 16), (4, 2309, 12), (0, 2237, 13), (10, 2339, 6), (1, 2237, 13), (8, 1787, 15), (0, 1487, 16), (9, 2381, 6), (1, 1487, 16), (15, 1997, 9), (0, 881, 17), (5, 2309, 12), (1, 881, 17), (0, 1871, 15), (2, 881, 17)]
private theorem checkC_154 : checkBlk 2470 wC_154 = true := by decide +kernel
private def wC_155 : List (ℕ × ℕ × ℕ) := [(0, 2339, 12), (3, 2237, 13), (1, 2339, 12), (4, 2237, 13), (0, 1877, 15), (0, 2111, 14), (1, 1877, 15), (1, 2111, 14), (2, 1877, 15), (2, 2111, 14), (12, 2081, 12), (4, 881, 17), (3, 1871, 15), (5, 2237, 13), (3, 2339, 12), (6, 2237, 13)]
private theorem checkC_155 : checkBlk 2486 wC_155 = true := by decide +kernel
private def wC_156 : List (ℕ × ℕ × ℕ) := [(4, 2339, 12), (0, 2267, 13), (3, 1877, 15), (1, 2267, 13), (4, 1877, 15), (2, 2267, 13), (10, 2237, 12), (0, 2129, 14), (5, 1871, 15), (1, 2129, 14), (5, 2339, 12), (2, 2129, 14), (6, 2339, 12), (7, 1487, 16), (5, 1877, 15), (3, 2267, 13)]
private theorem checkC_156 : checkBlk 2502 wC_156 = true := by decide +kernel
private def wC_157 : List (ℕ × ℕ × ℕ) := [(6, 1877, 15), (4, 2267, 13), (14, 1997, 12), (0, 2141, 14), (7, 1871, 15), (1, 2141, 14), (7, 2339, 12), (2, 2141, 14), (12, 2111, 12), (9, 1451, 16), (0, 2381, 12), (5, 2267, 13), (1, 2381, 12), (6, 2267, 13), (2, 2381, 12), (8, 857, 17)]
private theorem checkC_157 : checkBlk 2518 wC_157 = true := by decide +kernel
private def wC_158 : List (ℕ × ℕ × ℕ) := [(17, 1721, 3), (3, 2141, 14), (13, 1619, 15), (4, 2141, 14), (10, 2267, 12), (11, 2339, 2), (11, 2339, 3), (7, 2267, 13), (3, 2381, 12), (8, 2087, 14), (0, 1931, 15), (0, 2309, 13), (1, 1931, 15), (1, 2309, 13), (2, 1931, 15), (2, 2309, 13)]
private theorem checkC_158 : checkBlk 2534 wC_158 = true := by decide +kernel
private def wC_159 : List (ℕ × ℕ × ℕ) := [(14, 2027, 12), (10, 827, 17), (0, 2549, 0), (0, 2549, 2), (0, 2549, 3), (0, 2549, 4), (1, 2549, 3), (0, 2549, 5), (2, 2549, 3), (1, 2549, 5), (0, 2549, 6), (2, 2549, 5), (0, 1949, 15), (9, 1487, 16), (1, 1949, 15), (0, 2549, 7)]
private theorem checkC_159 : checkBlk 2550 wC_159 = true := by decide +kernel
private def wC_160 : List (ℕ × ℕ × ℕ) := [(2, 1949, 15), (1, 2549, 7), (3, 2549, 3), (2, 2549, 7), (4, 2549, 3), (3, 2549, 5), (6, 1931, 15), (0, 2549, 8), (3, 2549, 6), (0, 2339, 13), (3, 1949, 15), (1, 2339, 13), (4, 1949, 15), (2, 2339, 13), (5, 2549, 3), (4, 2549, 7)]
private theorem checkC_160 : checkBlk 2566 wC_160 = true := by decide +kernel
private def wC_161 : List (ℕ × ℕ × ℕ) := [(6, 2549, 3), (5, 2549, 5), (13, 1667, 15), (6, 2549, 5), (0, 2549, 9), (3, 2549, 8), (1, 2549, 9), (3, 2339, 13), (0, 3, 18), (4, 2339, 13), (0, 5, 18), (6, 2549, 7), (0, 2591, 0), (0, 2591, 2), (0, 2591, 3), (0, 1607, 16)]
private theorem checkC_161 : checkBlk 2582 wC_161 = true := by decide +kernel
private def wC_162 : List (ℕ × ℕ × ℕ) := [(0, 11, 18), (0, 2591, 5), (1, 11, 18), (1, 2591, 5), (0, 2591, 6), (2, 2591, 5), (0, 17, 18), (10, 881, 17), (1, 17, 18), (0, 2549, 10), (2, 17, 18), (0, 1619, 16), (0, 1997, 15), (1, 1619, 16), (1, 1997, 15), (2, 1619, 16)]
private theorem checkC_162 : checkBlk 2598 wC_162 = true := by decide +kernel
private def wC_163 : List (ℕ × ℕ × ℕ) := [(2, 1997, 15), (0, 2591, 8), (0, 29, 18), (0, 2237, 14), (1, 29, 18), (0, 1019, 17), (2, 29, 18), (1, 1019, 17), (5, 2591, 3), (2, 1019, 17), (3, 1997, 15), (4, 1619, 16), (4, 1997, 15), (6, 2591, 5), (0, 41, 18), (3, 2591, 8)]
private theorem checkC_163 : checkBlk 2614 wC_163 = true := by decide +kernel
private def wC_164 : List (ℕ × ℕ × ℕ) := [(1, 41, 18), (0, 1031, 17), (2, 41, 18), (1, 1031, 17), (7, 2591, 3), (2, 1031, 17), (5, 1997, 15), (6, 1619, 16), (6, 1997, 15), (9, 2549, 2), (0, 2027, 15), (0, 2549, 11), (1, 2027, 15), (1, 2549, 11), (2, 2027, 15), (2, 2549, 11)]
private theorem checkC_164 : checkBlk 2630 wC_164 = true := by decide +kernel
private def wC_165 : List (ℕ × ℕ × ℕ) := [(0, 59, 18), (0, 2267, 14), (1, 59, 18), (0, 1049, 17), (2, 59, 18), (1, 1049, 17), (10, 2381, 12), (2, 1049, 17), (3, 2027, 15), (3, 2549, 11), (4, 2027, 15), (0, 1667, 16), (0, 71, 18), (1, 1667, 16), (0, 2657, 0), (0, 1061, 17)]
private theorem checkC_165 : checkBlk 2646 wC_165 = true := by decide +kernel
private def wC_166 : List (ℕ × ℕ × ℕ) := [(0, 2657, 3), (0, 2657, 4), (1, 2657, 3), (0, 2657, 5), (2, 2657, 3), (1, 2657, 5), (0, 2657, 6), (2, 2657, 5), (1, 2657, 6), (3, 1667, 16), (2, 2657, 6), (0, 2657, 7), (3, 2657, 0), (1, 2657, 7), (3, 2657, 3), (2, 2657, 7)]
private theorem checkC_166 : checkBlk 2662 wC_166 = true := by decide +kernel
private def wC_167 : List (ℕ × ℕ × ℕ) := [(4, 2657, 3), (3, 2657, 5), (8, 17, 18), (0, 2657, 8), (3, 2657, 6), (0, 2591, 11), (4, 2657, 6), (1, 2591, 11), (5, 2657, 0), (0, 1697, 16), (0, 101, 18), (0, 2309, 14), (0, 2687, 0), (0, 1091, 17), (0, 2687, 3), (0, 2687, 4)]
private theorem checkC_167 : checkBlk 2678 wC_167 = true := by decide +kernel
private def wC_168 : List (ℕ × ℕ × ℕ) := [(0, 107, 18), (0, 2687, 5), (0, 2549, 12), (1, 2687, 5), (0, 2687, 6), (2, 2687, 5), (0, 2087, 15), (3, 1697, 16), (1, 2087, 15), (0, 2687, 7), (2, 2087, 15), (1, 2687, 7), (3, 2687, 3), (2, 2687, 7), (3, 107, 18), (3, 2687, 5)]
private theorem checkC_168 : checkBlk 2694 wC_168 = true := by decide +kernel
private def wC_169 : List (ℕ × ℕ × ℕ) := [(3, 2549, 12), (0, 1721, 16), (3, 2687, 6), (1, 1721, 16), (0, 2711, 0), (0, 2657, 10), (0, 2711, 3), (0, 2711, 4), (1, 2711, 3), (0, 2339, 14), (2, 2711, 3), (1, 2339, 14), (0, 2711, 6), (2, 2339, 14), (0, 137, 18), (3, 1721, 16)]
private theorem checkC_169 : checkBlk 2710 wC_169 = true := by decide +kernel
private def wC_170 : List (ℕ × ℕ × ℕ) := [(1, 137, 18), (0, 2711, 7), (2, 137, 18), (1, 2711, 7), (3, 2711, 3), (2, 2711, 7), (0, 2729, 0), (0, 2729, 2), (0, 2729, 3), (0, 2711, 8), (0, 149, 18), (0, 2729, 5), (0, 2591, 12), (1, 2729, 5), (0, 2729, 6), (2, 2729, 5)]
private theorem checkC_170 : checkBlk 2726 wC_170 = true := by decide +kernel
private def wC_171 : List (ℕ × ℕ × ℕ) := [(0, 2129, 15), (4, 2711, 7), (1, 2129, 15), (0, 2687, 10), (2, 2129, 15), (1, 2687, 10), (0, 2711, 9), (0, 2657, 11), (1, 2711, 9), (0, 1151, 17), (2, 2711, 9), (0, 2729, 8), (0, 2141, 15), (1, 2729, 8), (1, 2141, 15), (2, 2729, 8)]
private theorem checkC_171 : checkBlk 2742 wC_171 = true := by decide +kernel
private def wC_172 : List (ℕ × ℕ × ℕ) := [(2, 2141, 15), (3, 2687, 10), (5, 2729, 3), (0, 2381, 14), (3, 2711, 9), (1, 2381, 14), (4, 2711, 9), (2, 2381, 14), (0, 179, 18), (3, 2729, 8), (1, 179, 18), (0, 2711, 10), (2, 179, 18), (1, 2711, 10), (7, 2729, 3), (2, 2711, 10)]
private theorem checkC_172 : checkBlk 2758 wC_172 = true := by decide +kernel
private def wC_173 : List (ℕ × ℕ × ℕ) := [(5, 2711, 9), (3, 2381, 14), (6, 2711, 9), (0, 1787, 16), (0, 191, 18), (0, 2687, 11), (1, 191, 18), (1, 2687, 11), (2, 191, 18), (2, 2687, 11), (0, 197, 18), (0, 2549, 13), (1, 197, 18), (0, 2729, 10), (2, 197, 18), (1, 2729, 10)]
private theorem checkC_173 : checkBlk 2774 wC_173 = true := by decide +kernel
private def wC_174 : List (ℕ × ℕ × ℕ) := [(8, 2711, 0), (2, 2729, 10), (0, 2789, 0), (0, 2789, 2), (0, 2789, 3), (0, 2789, 4), (1, 2789, 3), (0, 2789, 5), (2, 2789, 3), (1, 2789, 5), (0, 2789, 6), (2, 2789, 5), (1, 2789, 6), (0, 2711, 11), (0, 2657, 12), (0, 2789, 7)]
private theorem checkC_174 : checkBlk 2790 wC_174 = true := by decide +kernel
private def wC_175 : List (ℕ × ℕ × ℕ) := [(0, 2801, 3), (0, 2801, 4), (1, 2801, 3), (0, 2801, 5), (2, 2801, 3), (1, 2801, 5), (0, 2801, 6), (0, 2789, 8), (0, 227, 18), (1, 2789, 8), (1, 227, 18), (0, 2801, 7), (2, 227, 18), (1, 2801, 7), (3, 2801, 3), (0, 2729, 11)]
private theorem checkC_175 : checkBlk 2806 wC_175 = true := by decide +kernel
private def wC_176 : List (ℕ × ℕ × ℕ) := [(4, 2801, 3), (1, 2729, 11), (8, 2711, 9), (0, 2801, 8), (0, 239, 18), (0, 2591, 13), (1, 239, 18), (0, 1229, 17), (2, 239, 18), (1, 1229, 17), (5, 2801, 3), (2, 1229, 17), (0, 2687, 12), (3, 2729, 11), (1, 2687, 12), (4, 2729, 11)]
private theorem checkC_176 : checkBlk 2822 wC_176 = true := by decide +kernel
private def wC_177 : List (ℕ × ℕ × ℕ) := [(0, 2801, 9), (3, 2801, 8), (1, 2801, 9), (3, 2591, 13), (2, 2801, 9), (3, 1229, 17), (7, 2801, 3), (4, 1229, 17), (10, 2711, 6), (0, 2789, 10), (3, 2687, 12), (1, 2789, 10), (0, 2237, 15), (2, 2789, 10), (1, 2237, 15), (5, 2591, 13)]
private theorem checkC_177 : checkBlk 2838 wC_177 = true := by decide +kernel
private def wC_178 : List (ℕ × ℕ × ℕ) := [(2, 2237, 15), (5, 1229, 17), (0, 269, 18), (6, 1229, 17), (0, 2711, 12), (0, 2801, 10), (1, 2711, 12), (0, 1871, 16), (2, 2711, 12), (1, 1871, 16), (3, 2237, 15), (2, 1871, 16), (4, 2237, 15), (0, 1877, 16), (0, 281, 18), (1, 1877, 16)]
private theorem checkC_178 : checkBlk 2854 wC_178 = true := by decide +kernel
private def wC_179 : List (ℕ × ℕ × ℕ) := [(1, 281, 18), (2, 1877, 16), (2, 281, 18), (3, 2801, 10), (4, 2711, 12), (3, 1871, 16), (0, 2729, 12), (0, 1277, 17), (1, 2729, 12), (1, 1277, 17), (0, 2267, 15), (0, 2789, 11), (1, 2267, 15), (1, 2789, 11), (2, 2267, 15), (2, 2789, 11)]
private theorem checkC_179 : checkBlk 2870 wC_179 = true := by decide +kernel
private def wC_180 : List (ℕ × ℕ × ℕ) := [(6, 2711, 12), (5, 1871, 16), (7, 2237, 15), (0, 1289, 17), (3, 2729, 12), (1, 1289, 17), (4, 2729, 12), (0, 2657, 13), (3, 2267, 15), (1, 2657, 13), (4, 2267, 15), (2, 2657, 13), (0, 311, 18), (7, 1871, 16), (1, 311, 18), (0, 1301, 17)]
private theorem checkC_180 : checkBlk 2886 wC_180 = true := by decide +kernel
private def wC_181 : List (ℕ × ℕ × ℕ) := [(2, 311, 18), (1, 1301, 17), (6, 2729, 12), (2, 1301, 17), (5, 2267, 15), (3, 2657, 13), (6, 2267, 15), (4, 2657, 13), (8, 2687, 12), (9, 2801, 8), (3, 311, 18), (9, 2591, 13), (4, 311, 18), (3, 1301, 17), (10, 2789, 0), (4, 1301, 17)]
private theorem checkC_181 : checkBlk 2902 wC_181 = true := by decide +kernel
private def wC_182 : List (ℕ × ℕ × ℕ) := [(7, 2267, 15), (0, 1319, 17), (9, 2687, 12), (0, 1931, 16), (0, 2309, 15), (0, 2687, 13), (1, 2309, 15), (1, 2687, 13), (2, 2309, 15), (2, 2687, 13), (10, 2657, 12), (0, 2549, 14), (10, 2801, 3), (1, 2549, 14), (8, 269, 18), (2, 2549, 14)]
private theorem checkC_182 : checkBlk 2918 wC_182 = true := by decide +kernel
private def wC_183 : List (ℕ × ℕ × ℕ) := [(0, 347, 18), (3, 1931, 16), (0, 2789, 12), (3, 2687, 13), (1, 2789, 12), (0, 1949, 16), (2, 2789, 12), (1, 1949, 16), (9, 269, 18), (2, 1949, 16), (8, 281, 18), (4, 2549, 14), (16, 2237, 6), (0, 2711, 13), (0, 2801, 12), (1, 2711, 13)]
private theorem checkC_183 : checkBlk 2934 wC_183 = true := by decide +kernel
private def wC_184 : List (ℕ × ℕ × ℕ) := [(1, 2801, 12), (2, 2711, 13), (0, 2339, 15), (3, 1949, 16), (1, 2339, 15), (4, 1949, 16), (2, 2339, 15), (6, 2549, 14), (10, 2687, 12), (7, 1931, 16), (5, 347, 18), (3, 2711, 13), (3, 2801, 12), (4, 2711, 13), (4, 2801, 12), (0, 2729, 13)]
private theorem checkC_184 : checkBlk 2950 wC_184 = true := by decide +kernel
private def wC_185 : List (ℕ × ℕ × ℕ) := [(3, 2339, 15), (1, 2729, 13), (4, 2339, 15), (2, 2729, 13), (14, 2591, 0), (0, 2591, 14), (0, 2969, 0), (0, 2969, 2), (0, 2969, 3), (0, 2969, 4), (1, 2969, 3), (0, 2969, 5), (2, 2969, 3), (1, 2969, 5), (0, 2969, 6), (2, 2969, 5)]
private theorem checkC_185 : checkBlk 2966 wC_185 = true := by decide +kernel
private def wC_186 : List (ℕ × ℕ × ℕ) := [(1, 2969, 6), (10, 2801, 10), (2, 2969, 6), (0, 2969, 7), (3, 2969, 0), (0, 1997, 16), (3, 2969, 3), (1, 1997, 16), (4, 2969, 3), (2, 1997, 16), (10, 281, 18), (0, 2969, 8), (0, 2381, 15), (1, 2969, 8), (1, 2381, 15), (2, 2969, 8)]
private theorem checkC_186 : checkBlk 2982 wC_186 = true := by decide +kernel
private def wC_187 : List (ℕ × ℕ × ℕ) := [(2, 2381, 15), (3, 2969, 7), (5, 2969, 3)]
private theorem checkC_187 : checkBlk 2998 wC_187 = true := by decide +kernel

end OEIS_A211165_H1

theorem OMA.solution : OMA.R_oeis_a211165_R1.H1 := by
  intro n hn1 hn2
  by_cases h_0_187 : n ≤ 1509
  · by_cases h_0_93 : n ≤ 757
    · by_cases h_0_46 : n ≤ 389
      · by_cases h_0_23 : n ≤ 197
        · by_cases h_0_11 : n ≤ 101
          · by_cases h_0_5 : n ≤ 53
            · by_cases h_0_2 : n ≤ 37
              · by_cases h_0_1 : n ≤ 21
                · have hlen : n - 6 < OEIS_A211165_H1.wC_0.length := by
                    change n - 6 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 6 _ OEIS_A211165_H1.checkC_0 (n - 6) hlen
                  rw [show 6 + (n - 6) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 22 < OEIS_A211165_H1.wC_1.length := by
                    change n - 22 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 22 _ OEIS_A211165_H1.checkC_1 (n - 22) hlen
                  rw [show 22 + (n - 22) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 38 < OEIS_A211165_H1.wC_2.length := by
                  change n - 38 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 38 _ OEIS_A211165_H1.checkC_2 (n - 38) hlen
                rw [show 38 + (n - 38) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
            · by_cases h_3_5 : n ≤ 85
              · by_cases h_3_4 : n ≤ 69
                · have hlen : n - 54 < OEIS_A211165_H1.wC_3.length := by
                    change n - 54 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 54 _ OEIS_A211165_H1.checkC_3 (n - 54) hlen
                  rw [show 54 + (n - 54) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 70 < OEIS_A211165_H1.wC_4.length := by
                    change n - 70 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 70 _ OEIS_A211165_H1.checkC_4 (n - 70) hlen
                  rw [show 70 + (n - 70) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 86 < OEIS_A211165_H1.wC_5.length := by
                  change n - 86 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 86 _ OEIS_A211165_H1.checkC_5 (n - 86) hlen
                rw [show 86 + (n - 86) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
          · by_cases h_6_11 : n ≤ 149
            · by_cases h_6_8 : n ≤ 133
              · by_cases h_6_7 : n ≤ 117
                · have hlen : n - 102 < OEIS_A211165_H1.wC_6.length := by
                    change n - 102 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 102 _ OEIS_A211165_H1.checkC_6 (n - 102) hlen
                  rw [show 102 + (n - 102) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 118 < OEIS_A211165_H1.wC_7.length := by
                    change n - 118 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 118 _ OEIS_A211165_H1.checkC_7 (n - 118) hlen
                  rw [show 118 + (n - 118) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 134 < OEIS_A211165_H1.wC_8.length := by
                  change n - 134 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 134 _ OEIS_A211165_H1.checkC_8 (n - 134) hlen
                rw [show 134 + (n - 134) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
            · by_cases h_9_11 : n ≤ 181
              · by_cases h_9_10 : n ≤ 165
                · have hlen : n - 150 < OEIS_A211165_H1.wC_9.length := by
                    change n - 150 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 150 _ OEIS_A211165_H1.checkC_9 (n - 150) hlen
                  rw [show 150 + (n - 150) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 166 < OEIS_A211165_H1.wC_10.length := by
                    change n - 166 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 166 _ OEIS_A211165_H1.checkC_10 (n - 166) hlen
                  rw [show 166 + (n - 166) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 182 < OEIS_A211165_H1.wC_11.length := by
                  change n - 182 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 182 _ OEIS_A211165_H1.checkC_11 (n - 182) hlen
                rw [show 182 + (n - 182) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
        · by_cases h_12_23 : n ≤ 293
          · by_cases h_12_17 : n ≤ 245
            · by_cases h_12_14 : n ≤ 229
              · by_cases h_12_13 : n ≤ 213
                · have hlen : n - 198 < OEIS_A211165_H1.wC_12.length := by
                    change n - 198 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 198 _ OEIS_A211165_H1.checkC_12 (n - 198) hlen
                  rw [show 198 + (n - 198) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 214 < OEIS_A211165_H1.wC_13.length := by
                    change n - 214 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 214 _ OEIS_A211165_H1.checkC_13 (n - 214) hlen
                  rw [show 214 + (n - 214) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 230 < OEIS_A211165_H1.wC_14.length := by
                  change n - 230 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 230 _ OEIS_A211165_H1.checkC_14 (n - 230) hlen
                rw [show 230 + (n - 230) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
            · by_cases h_15_17 : n ≤ 277
              · by_cases h_15_16 : n ≤ 261
                · have hlen : n - 246 < OEIS_A211165_H1.wC_15.length := by
                    change n - 246 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 246 _ OEIS_A211165_H1.checkC_15 (n - 246) hlen
                  rw [show 246 + (n - 246) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 262 < OEIS_A211165_H1.wC_16.length := by
                    change n - 262 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 262 _ OEIS_A211165_H1.checkC_16 (n - 262) hlen
                  rw [show 262 + (n - 262) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 278 < OEIS_A211165_H1.wC_17.length := by
                  change n - 278 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 278 _ OEIS_A211165_H1.checkC_17 (n - 278) hlen
                rw [show 278 + (n - 278) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
          · by_cases h_18_23 : n ≤ 341
            · by_cases h_18_20 : n ≤ 325
              · by_cases h_18_19 : n ≤ 309
                · have hlen : n - 294 < OEIS_A211165_H1.wC_18.length := by
                    change n - 294 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 294 _ OEIS_A211165_H1.checkC_18 (n - 294) hlen
                  rw [show 294 + (n - 294) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 310 < OEIS_A211165_H1.wC_19.length := by
                    change n - 310 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 310 _ OEIS_A211165_H1.checkC_19 (n - 310) hlen
                  rw [show 310 + (n - 310) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 326 < OEIS_A211165_H1.wC_20.length := by
                  change n - 326 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 326 _ OEIS_A211165_H1.checkC_20 (n - 326) hlen
                rw [show 326 + (n - 326) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
            · by_cases h_21_23 : n ≤ 373
              · by_cases h_21_22 : n ≤ 357
                · have hlen : n - 342 < OEIS_A211165_H1.wC_21.length := by
                    change n - 342 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 342 _ OEIS_A211165_H1.checkC_21 (n - 342) hlen
                  rw [show 342 + (n - 342) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 358 < OEIS_A211165_H1.wC_22.length := by
                    change n - 358 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 358 _ OEIS_A211165_H1.checkC_22 (n - 358) hlen
                  rw [show 358 + (n - 358) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 374 < OEIS_A211165_H1.wC_23.length := by
                  change n - 374 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 374 _ OEIS_A211165_H1.checkC_23 (n - 374) hlen
                rw [show 374 + (n - 374) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
      · by_cases h_24_46 : n ≤ 581
        · by_cases h_24_35 : n ≤ 485
          · by_cases h_24_29 : n ≤ 437
            · by_cases h_24_26 : n ≤ 421
              · by_cases h_24_25 : n ≤ 405
                · have hlen : n - 390 < OEIS_A211165_H1.wC_24.length := by
                    change n - 390 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 390 _ OEIS_A211165_H1.checkC_24 (n - 390) hlen
                  rw [show 390 + (n - 390) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 406 < OEIS_A211165_H1.wC_25.length := by
                    change n - 406 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 406 _ OEIS_A211165_H1.checkC_25 (n - 406) hlen
                  rw [show 406 + (n - 406) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 422 < OEIS_A211165_H1.wC_26.length := by
                  change n - 422 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 422 _ OEIS_A211165_H1.checkC_26 (n - 422) hlen
                rw [show 422 + (n - 422) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
            · by_cases h_27_29 : n ≤ 469
              · by_cases h_27_28 : n ≤ 453
                · have hlen : n - 438 < OEIS_A211165_H1.wC_27.length := by
                    change n - 438 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 438 _ OEIS_A211165_H1.checkC_27 (n - 438) hlen
                  rw [show 438 + (n - 438) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 454 < OEIS_A211165_H1.wC_28.length := by
                    change n - 454 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 454 _ OEIS_A211165_H1.checkC_28 (n - 454) hlen
                  rw [show 454 + (n - 454) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 470 < OEIS_A211165_H1.wC_29.length := by
                  change n - 470 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 470 _ OEIS_A211165_H1.checkC_29 (n - 470) hlen
                rw [show 470 + (n - 470) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
          · by_cases h_30_35 : n ≤ 533
            · by_cases h_30_32 : n ≤ 517
              · by_cases h_30_31 : n ≤ 501
                · have hlen : n - 486 < OEIS_A211165_H1.wC_30.length := by
                    change n - 486 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 486 _ OEIS_A211165_H1.checkC_30 (n - 486) hlen
                  rw [show 486 + (n - 486) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 502 < OEIS_A211165_H1.wC_31.length := by
                    change n - 502 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 502 _ OEIS_A211165_H1.checkC_31 (n - 502) hlen
                  rw [show 502 + (n - 502) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 518 < OEIS_A211165_H1.wC_32.length := by
                  change n - 518 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 518 _ OEIS_A211165_H1.checkC_32 (n - 518) hlen
                rw [show 518 + (n - 518) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
            · by_cases h_33_35 : n ≤ 565
              · by_cases h_33_34 : n ≤ 549
                · have hlen : n - 534 < OEIS_A211165_H1.wC_33.length := by
                    change n - 534 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 534 _ OEIS_A211165_H1.checkC_33 (n - 534) hlen
                  rw [show 534 + (n - 534) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 550 < OEIS_A211165_H1.wC_34.length := by
                    change n - 550 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 550 _ OEIS_A211165_H1.checkC_34 (n - 550) hlen
                  rw [show 550 + (n - 550) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 566 < OEIS_A211165_H1.wC_35.length := by
                  change n - 566 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 566 _ OEIS_A211165_H1.checkC_35 (n - 566) hlen
                rw [show 566 + (n - 566) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
        · by_cases h_36_46 : n ≤ 677
          · by_cases h_36_41 : n ≤ 629
            · by_cases h_36_38 : n ≤ 613
              · by_cases h_36_37 : n ≤ 597
                · have hlen : n - 582 < OEIS_A211165_H1.wC_36.length := by
                    change n - 582 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 582 _ OEIS_A211165_H1.checkC_36 (n - 582) hlen
                  rw [show 582 + (n - 582) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 598 < OEIS_A211165_H1.wC_37.length := by
                    change n - 598 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 598 _ OEIS_A211165_H1.checkC_37 (n - 598) hlen
                  rw [show 598 + (n - 598) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 614 < OEIS_A211165_H1.wC_38.length := by
                  change n - 614 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 614 _ OEIS_A211165_H1.checkC_38 (n - 614) hlen
                rw [show 614 + (n - 614) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
            · by_cases h_39_41 : n ≤ 661
              · by_cases h_39_40 : n ≤ 645
                · have hlen : n - 630 < OEIS_A211165_H1.wC_39.length := by
                    change n - 630 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 630 _ OEIS_A211165_H1.checkC_39 (n - 630) hlen
                  rw [show 630 + (n - 630) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 646 < OEIS_A211165_H1.wC_40.length := by
                    change n - 646 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 646 _ OEIS_A211165_H1.checkC_40 (n - 646) hlen
                  rw [show 646 + (n - 646) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 662 < OEIS_A211165_H1.wC_41.length := by
                  change n - 662 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 662 _ OEIS_A211165_H1.checkC_41 (n - 662) hlen
                rw [show 662 + (n - 662) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
          · by_cases h_42_46 : n ≤ 725
            · by_cases h_42_44 : n ≤ 709
              · by_cases h_42_43 : n ≤ 693
                · have hlen : n - 678 < OEIS_A211165_H1.wC_42.length := by
                    change n - 678 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 678 _ OEIS_A211165_H1.checkC_42 (n - 678) hlen
                  rw [show 678 + (n - 678) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 694 < OEIS_A211165_H1.wC_43.length := by
                    change n - 694 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 694 _ OEIS_A211165_H1.checkC_43 (n - 694) hlen
                  rw [show 694 + (n - 694) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 710 < OEIS_A211165_H1.wC_44.length := by
                  change n - 710 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 710 _ OEIS_A211165_H1.checkC_44 (n - 710) hlen
                rw [show 710 + (n - 710) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
            · by_cases h_45_46 : n ≤ 741
              · have hlen : n - 726 < OEIS_A211165_H1.wC_45.length := by
                  change n - 726 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 726 _ OEIS_A211165_H1.checkC_45 (n - 726) hlen
                rw [show 726 + (n - 726) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 742 < OEIS_A211165_H1.wC_46.length := by
                  change n - 742 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 742 _ OEIS_A211165_H1.checkC_46 (n - 742) hlen
                rw [show 742 + (n - 742) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
    · by_cases h_47_93 : n ≤ 1141
      · by_cases h_47_70 : n ≤ 949
        · by_cases h_47_58 : n ≤ 853
          · by_cases h_47_52 : n ≤ 805
            · by_cases h_47_49 : n ≤ 789
              · by_cases h_47_48 : n ≤ 773
                · have hlen : n - 758 < OEIS_A211165_H1.wC_47.length := by
                    change n - 758 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 758 _ OEIS_A211165_H1.checkC_47 (n - 758) hlen
                  rw [show 758 + (n - 758) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 774 < OEIS_A211165_H1.wC_48.length := by
                    change n - 774 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 774 _ OEIS_A211165_H1.checkC_48 (n - 774) hlen
                  rw [show 774 + (n - 774) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 790 < OEIS_A211165_H1.wC_49.length := by
                  change n - 790 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 790 _ OEIS_A211165_H1.checkC_49 (n - 790) hlen
                rw [show 790 + (n - 790) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
            · by_cases h_50_52 : n ≤ 837
              · by_cases h_50_51 : n ≤ 821
                · have hlen : n - 806 < OEIS_A211165_H1.wC_50.length := by
                    change n - 806 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 806 _ OEIS_A211165_H1.checkC_50 (n - 806) hlen
                  rw [show 806 + (n - 806) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 822 < OEIS_A211165_H1.wC_51.length := by
                    change n - 822 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 822 _ OEIS_A211165_H1.checkC_51 (n - 822) hlen
                  rw [show 822 + (n - 822) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 838 < OEIS_A211165_H1.wC_52.length := by
                  change n - 838 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 838 _ OEIS_A211165_H1.checkC_52 (n - 838) hlen
                rw [show 838 + (n - 838) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
          · by_cases h_53_58 : n ≤ 901
            · by_cases h_53_55 : n ≤ 885
              · by_cases h_53_54 : n ≤ 869
                · have hlen : n - 854 < OEIS_A211165_H1.wC_53.length := by
                    change n - 854 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 854 _ OEIS_A211165_H1.checkC_53 (n - 854) hlen
                  rw [show 854 + (n - 854) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 870 < OEIS_A211165_H1.wC_54.length := by
                    change n - 870 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 870 _ OEIS_A211165_H1.checkC_54 (n - 870) hlen
                  rw [show 870 + (n - 870) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 886 < OEIS_A211165_H1.wC_55.length := by
                  change n - 886 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 886 _ OEIS_A211165_H1.checkC_55 (n - 886) hlen
                rw [show 886 + (n - 886) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
            · by_cases h_56_58 : n ≤ 933
              · by_cases h_56_57 : n ≤ 917
                · have hlen : n - 902 < OEIS_A211165_H1.wC_56.length := by
                    change n - 902 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 902 _ OEIS_A211165_H1.checkC_56 (n - 902) hlen
                  rw [show 902 + (n - 902) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 918 < OEIS_A211165_H1.wC_57.length := by
                    change n - 918 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 918 _ OEIS_A211165_H1.checkC_57 (n - 918) hlen
                  rw [show 918 + (n - 918) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 934 < OEIS_A211165_H1.wC_58.length := by
                  change n - 934 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 934 _ OEIS_A211165_H1.checkC_58 (n - 934) hlen
                rw [show 934 + (n - 934) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
        · by_cases h_59_70 : n ≤ 1045
          · by_cases h_59_64 : n ≤ 997
            · by_cases h_59_61 : n ≤ 981
              · by_cases h_59_60 : n ≤ 965
                · have hlen : n - 950 < OEIS_A211165_H1.wC_59.length := by
                    change n - 950 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 950 _ OEIS_A211165_H1.checkC_59 (n - 950) hlen
                  rw [show 950 + (n - 950) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 966 < OEIS_A211165_H1.wC_60.length := by
                    change n - 966 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 966 _ OEIS_A211165_H1.checkC_60 (n - 966) hlen
                  rw [show 966 + (n - 966) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 982 < OEIS_A211165_H1.wC_61.length := by
                  change n - 982 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 982 _ OEIS_A211165_H1.checkC_61 (n - 982) hlen
                rw [show 982 + (n - 982) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
            · by_cases h_62_64 : n ≤ 1029
              · by_cases h_62_63 : n ≤ 1013
                · have hlen : n - 998 < OEIS_A211165_H1.wC_62.length := by
                    change n - 998 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 998 _ OEIS_A211165_H1.checkC_62 (n - 998) hlen
                  rw [show 998 + (n - 998) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 1014 < OEIS_A211165_H1.wC_63.length := by
                    change n - 1014 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1014 _ OEIS_A211165_H1.checkC_63 (n - 1014) hlen
                  rw [show 1014 + (n - 1014) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 1030 < OEIS_A211165_H1.wC_64.length := by
                  change n - 1030 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 1030 _ OEIS_A211165_H1.checkC_64 (n - 1030) hlen
                rw [show 1030 + (n - 1030) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
          · by_cases h_65_70 : n ≤ 1093
            · by_cases h_65_67 : n ≤ 1077
              · by_cases h_65_66 : n ≤ 1061
                · have hlen : n - 1046 < OEIS_A211165_H1.wC_65.length := by
                    change n - 1046 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1046 _ OEIS_A211165_H1.checkC_65 (n - 1046) hlen
                  rw [show 1046 + (n - 1046) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 1062 < OEIS_A211165_H1.wC_66.length := by
                    change n - 1062 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1062 _ OEIS_A211165_H1.checkC_66 (n - 1062) hlen
                  rw [show 1062 + (n - 1062) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 1078 < OEIS_A211165_H1.wC_67.length := by
                  change n - 1078 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 1078 _ OEIS_A211165_H1.checkC_67 (n - 1078) hlen
                rw [show 1078 + (n - 1078) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
            · by_cases h_68_70 : n ≤ 1125
              · by_cases h_68_69 : n ≤ 1109
                · have hlen : n - 1094 < OEIS_A211165_H1.wC_68.length := by
                    change n - 1094 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1094 _ OEIS_A211165_H1.checkC_68 (n - 1094) hlen
                  rw [show 1094 + (n - 1094) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 1110 < OEIS_A211165_H1.wC_69.length := by
                    change n - 1110 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1110 _ OEIS_A211165_H1.checkC_69 (n - 1110) hlen
                  rw [show 1110 + (n - 1110) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 1126 < OEIS_A211165_H1.wC_70.length := by
                  change n - 1126 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 1126 _ OEIS_A211165_H1.checkC_70 (n - 1126) hlen
                rw [show 1126 + (n - 1126) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
      · by_cases h_71_93 : n ≤ 1333
        · by_cases h_71_82 : n ≤ 1237
          · by_cases h_71_76 : n ≤ 1189
            · by_cases h_71_73 : n ≤ 1173
              · by_cases h_71_72 : n ≤ 1157
                · have hlen : n - 1142 < OEIS_A211165_H1.wC_71.length := by
                    change n - 1142 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1142 _ OEIS_A211165_H1.checkC_71 (n - 1142) hlen
                  rw [show 1142 + (n - 1142) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 1158 < OEIS_A211165_H1.wC_72.length := by
                    change n - 1158 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1158 _ OEIS_A211165_H1.checkC_72 (n - 1158) hlen
                  rw [show 1158 + (n - 1158) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 1174 < OEIS_A211165_H1.wC_73.length := by
                  change n - 1174 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 1174 _ OEIS_A211165_H1.checkC_73 (n - 1174) hlen
                rw [show 1174 + (n - 1174) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
            · by_cases h_74_76 : n ≤ 1221
              · by_cases h_74_75 : n ≤ 1205
                · have hlen : n - 1190 < OEIS_A211165_H1.wC_74.length := by
                    change n - 1190 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1190 _ OEIS_A211165_H1.checkC_74 (n - 1190) hlen
                  rw [show 1190 + (n - 1190) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 1206 < OEIS_A211165_H1.wC_75.length := by
                    change n - 1206 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1206 _ OEIS_A211165_H1.checkC_75 (n - 1206) hlen
                  rw [show 1206 + (n - 1206) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 1222 < OEIS_A211165_H1.wC_76.length := by
                  change n - 1222 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 1222 _ OEIS_A211165_H1.checkC_76 (n - 1222) hlen
                rw [show 1222 + (n - 1222) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
          · by_cases h_77_82 : n ≤ 1285
            · by_cases h_77_79 : n ≤ 1269
              · by_cases h_77_78 : n ≤ 1253
                · have hlen : n - 1238 < OEIS_A211165_H1.wC_77.length := by
                    change n - 1238 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1238 _ OEIS_A211165_H1.checkC_77 (n - 1238) hlen
                  rw [show 1238 + (n - 1238) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 1254 < OEIS_A211165_H1.wC_78.length := by
                    change n - 1254 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1254 _ OEIS_A211165_H1.checkC_78 (n - 1254) hlen
                  rw [show 1254 + (n - 1254) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 1270 < OEIS_A211165_H1.wC_79.length := by
                  change n - 1270 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 1270 _ OEIS_A211165_H1.checkC_79 (n - 1270) hlen
                rw [show 1270 + (n - 1270) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
            · by_cases h_80_82 : n ≤ 1317
              · by_cases h_80_81 : n ≤ 1301
                · have hlen : n - 1286 < OEIS_A211165_H1.wC_80.length := by
                    change n - 1286 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1286 _ OEIS_A211165_H1.checkC_80 (n - 1286) hlen
                  rw [show 1286 + (n - 1286) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 1302 < OEIS_A211165_H1.wC_81.length := by
                    change n - 1302 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1302 _ OEIS_A211165_H1.checkC_81 (n - 1302) hlen
                  rw [show 1302 + (n - 1302) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 1318 < OEIS_A211165_H1.wC_82.length := by
                  change n - 1318 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 1318 _ OEIS_A211165_H1.checkC_82 (n - 1318) hlen
                rw [show 1318 + (n - 1318) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
        · by_cases h_83_93 : n ≤ 1429
          · by_cases h_83_88 : n ≤ 1381
            · by_cases h_83_85 : n ≤ 1365
              · by_cases h_83_84 : n ≤ 1349
                · have hlen : n - 1334 < OEIS_A211165_H1.wC_83.length := by
                    change n - 1334 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1334 _ OEIS_A211165_H1.checkC_83 (n - 1334) hlen
                  rw [show 1334 + (n - 1334) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 1350 < OEIS_A211165_H1.wC_84.length := by
                    change n - 1350 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1350 _ OEIS_A211165_H1.checkC_84 (n - 1350) hlen
                  rw [show 1350 + (n - 1350) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 1366 < OEIS_A211165_H1.wC_85.length := by
                  change n - 1366 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 1366 _ OEIS_A211165_H1.checkC_85 (n - 1366) hlen
                rw [show 1366 + (n - 1366) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
            · by_cases h_86_88 : n ≤ 1413
              · by_cases h_86_87 : n ≤ 1397
                · have hlen : n - 1382 < OEIS_A211165_H1.wC_86.length := by
                    change n - 1382 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1382 _ OEIS_A211165_H1.checkC_86 (n - 1382) hlen
                  rw [show 1382 + (n - 1382) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 1398 < OEIS_A211165_H1.wC_87.length := by
                    change n - 1398 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1398 _ OEIS_A211165_H1.checkC_87 (n - 1398) hlen
                  rw [show 1398 + (n - 1398) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 1414 < OEIS_A211165_H1.wC_88.length := by
                  change n - 1414 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 1414 _ OEIS_A211165_H1.checkC_88 (n - 1414) hlen
                rw [show 1414 + (n - 1414) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
          · by_cases h_89_93 : n ≤ 1477
            · by_cases h_89_91 : n ≤ 1461
              · by_cases h_89_90 : n ≤ 1445
                · have hlen : n - 1430 < OEIS_A211165_H1.wC_89.length := by
                    change n - 1430 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1430 _ OEIS_A211165_H1.checkC_89 (n - 1430) hlen
                  rw [show 1430 + (n - 1430) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 1446 < OEIS_A211165_H1.wC_90.length := by
                    change n - 1446 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1446 _ OEIS_A211165_H1.checkC_90 (n - 1446) hlen
                  rw [show 1446 + (n - 1446) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 1462 < OEIS_A211165_H1.wC_91.length := by
                  change n - 1462 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 1462 _ OEIS_A211165_H1.checkC_91 (n - 1462) hlen
                rw [show 1462 + (n - 1462) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
            · by_cases h_92_93 : n ≤ 1493
              · have hlen : n - 1478 < OEIS_A211165_H1.wC_92.length := by
                  change n - 1478 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 1478 _ OEIS_A211165_H1.checkC_92 (n - 1478) hlen
                rw [show 1478 + (n - 1478) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 1494 < OEIS_A211165_H1.wC_93.length := by
                  change n - 1494 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 1494 _ OEIS_A211165_H1.checkC_93 (n - 1494) hlen
                rw [show 1494 + (n - 1494) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
  · by_cases h_94_187 : n ≤ 2261
    · by_cases h_94_140 : n ≤ 1893
      · by_cases h_94_117 : n ≤ 1701
        · by_cases h_94_105 : n ≤ 1605
          · by_cases h_94_99 : n ≤ 1557
            · by_cases h_94_96 : n ≤ 1541
              · by_cases h_94_95 : n ≤ 1525
                · have hlen : n - 1510 < OEIS_A211165_H1.wC_94.length := by
                    change n - 1510 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1510 _ OEIS_A211165_H1.checkC_94 (n - 1510) hlen
                  rw [show 1510 + (n - 1510) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 1526 < OEIS_A211165_H1.wC_95.length := by
                    change n - 1526 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1526 _ OEIS_A211165_H1.checkC_95 (n - 1526) hlen
                  rw [show 1526 + (n - 1526) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 1542 < OEIS_A211165_H1.wC_96.length := by
                  change n - 1542 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 1542 _ OEIS_A211165_H1.checkC_96 (n - 1542) hlen
                rw [show 1542 + (n - 1542) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
            · by_cases h_97_99 : n ≤ 1589
              · by_cases h_97_98 : n ≤ 1573
                · have hlen : n - 1558 < OEIS_A211165_H1.wC_97.length := by
                    change n - 1558 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1558 _ OEIS_A211165_H1.checkC_97 (n - 1558) hlen
                  rw [show 1558 + (n - 1558) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 1574 < OEIS_A211165_H1.wC_98.length := by
                    change n - 1574 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1574 _ OEIS_A211165_H1.checkC_98 (n - 1574) hlen
                  rw [show 1574 + (n - 1574) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 1590 < OEIS_A211165_H1.wC_99.length := by
                  change n - 1590 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 1590 _ OEIS_A211165_H1.checkC_99 (n - 1590) hlen
                rw [show 1590 + (n - 1590) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
          · by_cases h_100_105 : n ≤ 1653
            · by_cases h_100_102 : n ≤ 1637
              · by_cases h_100_101 : n ≤ 1621
                · have hlen : n - 1606 < OEIS_A211165_H1.wC_100.length := by
                    change n - 1606 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1606 _ OEIS_A211165_H1.checkC_100 (n - 1606) hlen
                  rw [show 1606 + (n - 1606) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 1622 < OEIS_A211165_H1.wC_101.length := by
                    change n - 1622 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1622 _ OEIS_A211165_H1.checkC_101 (n - 1622) hlen
                  rw [show 1622 + (n - 1622) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 1638 < OEIS_A211165_H1.wC_102.length := by
                  change n - 1638 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 1638 _ OEIS_A211165_H1.checkC_102 (n - 1638) hlen
                rw [show 1638 + (n - 1638) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
            · by_cases h_103_105 : n ≤ 1685
              · by_cases h_103_104 : n ≤ 1669
                · have hlen : n - 1654 < OEIS_A211165_H1.wC_103.length := by
                    change n - 1654 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1654 _ OEIS_A211165_H1.checkC_103 (n - 1654) hlen
                  rw [show 1654 + (n - 1654) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 1670 < OEIS_A211165_H1.wC_104.length := by
                    change n - 1670 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1670 _ OEIS_A211165_H1.checkC_104 (n - 1670) hlen
                  rw [show 1670 + (n - 1670) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 1686 < OEIS_A211165_H1.wC_105.length := by
                  change n - 1686 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 1686 _ OEIS_A211165_H1.checkC_105 (n - 1686) hlen
                rw [show 1686 + (n - 1686) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
        · by_cases h_106_117 : n ≤ 1797
          · by_cases h_106_111 : n ≤ 1749
            · by_cases h_106_108 : n ≤ 1733
              · by_cases h_106_107 : n ≤ 1717
                · have hlen : n - 1702 < OEIS_A211165_H1.wC_106.length := by
                    change n - 1702 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1702 _ OEIS_A211165_H1.checkC_106 (n - 1702) hlen
                  rw [show 1702 + (n - 1702) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 1718 < OEIS_A211165_H1.wC_107.length := by
                    change n - 1718 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1718 _ OEIS_A211165_H1.checkC_107 (n - 1718) hlen
                  rw [show 1718 + (n - 1718) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 1734 < OEIS_A211165_H1.wC_108.length := by
                  change n - 1734 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 1734 _ OEIS_A211165_H1.checkC_108 (n - 1734) hlen
                rw [show 1734 + (n - 1734) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
            · by_cases h_109_111 : n ≤ 1781
              · by_cases h_109_110 : n ≤ 1765
                · have hlen : n - 1750 < OEIS_A211165_H1.wC_109.length := by
                    change n - 1750 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1750 _ OEIS_A211165_H1.checkC_109 (n - 1750) hlen
                  rw [show 1750 + (n - 1750) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 1766 < OEIS_A211165_H1.wC_110.length := by
                    change n - 1766 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1766 _ OEIS_A211165_H1.checkC_110 (n - 1766) hlen
                  rw [show 1766 + (n - 1766) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 1782 < OEIS_A211165_H1.wC_111.length := by
                  change n - 1782 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 1782 _ OEIS_A211165_H1.checkC_111 (n - 1782) hlen
                rw [show 1782 + (n - 1782) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
          · by_cases h_112_117 : n ≤ 1845
            · by_cases h_112_114 : n ≤ 1829
              · by_cases h_112_113 : n ≤ 1813
                · have hlen : n - 1798 < OEIS_A211165_H1.wC_112.length := by
                    change n - 1798 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1798 _ OEIS_A211165_H1.checkC_112 (n - 1798) hlen
                  rw [show 1798 + (n - 1798) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 1814 < OEIS_A211165_H1.wC_113.length := by
                    change n - 1814 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1814 _ OEIS_A211165_H1.checkC_113 (n - 1814) hlen
                  rw [show 1814 + (n - 1814) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 1830 < OEIS_A211165_H1.wC_114.length := by
                  change n - 1830 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 1830 _ OEIS_A211165_H1.checkC_114 (n - 1830) hlen
                rw [show 1830 + (n - 1830) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
            · by_cases h_115_117 : n ≤ 1877
              · by_cases h_115_116 : n ≤ 1861
                · have hlen : n - 1846 < OEIS_A211165_H1.wC_115.length := by
                    change n - 1846 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1846 _ OEIS_A211165_H1.checkC_115 (n - 1846) hlen
                  rw [show 1846 + (n - 1846) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 1862 < OEIS_A211165_H1.wC_116.length := by
                    change n - 1862 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1862 _ OEIS_A211165_H1.checkC_116 (n - 1862) hlen
                  rw [show 1862 + (n - 1862) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 1878 < OEIS_A211165_H1.wC_117.length := by
                  change n - 1878 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 1878 _ OEIS_A211165_H1.checkC_117 (n - 1878) hlen
                rw [show 1878 + (n - 1878) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
      · by_cases h_118_140 : n ≤ 2085
        · by_cases h_118_129 : n ≤ 1989
          · by_cases h_118_123 : n ≤ 1941
            · by_cases h_118_120 : n ≤ 1925
              · by_cases h_118_119 : n ≤ 1909
                · have hlen : n - 1894 < OEIS_A211165_H1.wC_118.length := by
                    change n - 1894 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1894 _ OEIS_A211165_H1.checkC_118 (n - 1894) hlen
                  rw [show 1894 + (n - 1894) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 1910 < OEIS_A211165_H1.wC_119.length := by
                    change n - 1910 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1910 _ OEIS_A211165_H1.checkC_119 (n - 1910) hlen
                  rw [show 1910 + (n - 1910) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 1926 < OEIS_A211165_H1.wC_120.length := by
                  change n - 1926 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 1926 _ OEIS_A211165_H1.checkC_120 (n - 1926) hlen
                rw [show 1926 + (n - 1926) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
            · by_cases h_121_123 : n ≤ 1973
              · by_cases h_121_122 : n ≤ 1957
                · have hlen : n - 1942 < OEIS_A211165_H1.wC_121.length := by
                    change n - 1942 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1942 _ OEIS_A211165_H1.checkC_121 (n - 1942) hlen
                  rw [show 1942 + (n - 1942) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 1958 < OEIS_A211165_H1.wC_122.length := by
                    change n - 1958 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1958 _ OEIS_A211165_H1.checkC_122 (n - 1958) hlen
                  rw [show 1958 + (n - 1958) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 1974 < OEIS_A211165_H1.wC_123.length := by
                  change n - 1974 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 1974 _ OEIS_A211165_H1.checkC_123 (n - 1974) hlen
                rw [show 1974 + (n - 1974) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
          · by_cases h_124_129 : n ≤ 2037
            · by_cases h_124_126 : n ≤ 2021
              · by_cases h_124_125 : n ≤ 2005
                · have hlen : n - 1990 < OEIS_A211165_H1.wC_124.length := by
                    change n - 1990 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 1990 _ OEIS_A211165_H1.checkC_124 (n - 1990) hlen
                  rw [show 1990 + (n - 1990) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 2006 < OEIS_A211165_H1.wC_125.length := by
                    change n - 2006 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2006 _ OEIS_A211165_H1.checkC_125 (n - 2006) hlen
                  rw [show 2006 + (n - 2006) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 2022 < OEIS_A211165_H1.wC_126.length := by
                  change n - 2022 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 2022 _ OEIS_A211165_H1.checkC_126 (n - 2022) hlen
                rw [show 2022 + (n - 2022) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
            · by_cases h_127_129 : n ≤ 2069
              · by_cases h_127_128 : n ≤ 2053
                · have hlen : n - 2038 < OEIS_A211165_H1.wC_127.length := by
                    change n - 2038 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2038 _ OEIS_A211165_H1.checkC_127 (n - 2038) hlen
                  rw [show 2038 + (n - 2038) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 2054 < OEIS_A211165_H1.wC_128.length := by
                    change n - 2054 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2054 _ OEIS_A211165_H1.checkC_128 (n - 2054) hlen
                  rw [show 2054 + (n - 2054) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 2070 < OEIS_A211165_H1.wC_129.length := by
                  change n - 2070 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 2070 _ OEIS_A211165_H1.checkC_129 (n - 2070) hlen
                rw [show 2070 + (n - 2070) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
        · by_cases h_130_140 : n ≤ 2181
          · by_cases h_130_135 : n ≤ 2133
            · by_cases h_130_132 : n ≤ 2117
              · by_cases h_130_131 : n ≤ 2101
                · have hlen : n - 2086 < OEIS_A211165_H1.wC_130.length := by
                    change n - 2086 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2086 _ OEIS_A211165_H1.checkC_130 (n - 2086) hlen
                  rw [show 2086 + (n - 2086) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 2102 < OEIS_A211165_H1.wC_131.length := by
                    change n - 2102 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2102 _ OEIS_A211165_H1.checkC_131 (n - 2102) hlen
                  rw [show 2102 + (n - 2102) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 2118 < OEIS_A211165_H1.wC_132.length := by
                  change n - 2118 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 2118 _ OEIS_A211165_H1.checkC_132 (n - 2118) hlen
                rw [show 2118 + (n - 2118) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
            · by_cases h_133_135 : n ≤ 2165
              · by_cases h_133_134 : n ≤ 2149
                · have hlen : n - 2134 < OEIS_A211165_H1.wC_133.length := by
                    change n - 2134 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2134 _ OEIS_A211165_H1.checkC_133 (n - 2134) hlen
                  rw [show 2134 + (n - 2134) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 2150 < OEIS_A211165_H1.wC_134.length := by
                    change n - 2150 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2150 _ OEIS_A211165_H1.checkC_134 (n - 2150) hlen
                  rw [show 2150 + (n - 2150) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 2166 < OEIS_A211165_H1.wC_135.length := by
                  change n - 2166 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 2166 _ OEIS_A211165_H1.checkC_135 (n - 2166) hlen
                rw [show 2166 + (n - 2166) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
          · by_cases h_136_140 : n ≤ 2229
            · by_cases h_136_138 : n ≤ 2213
              · by_cases h_136_137 : n ≤ 2197
                · have hlen : n - 2182 < OEIS_A211165_H1.wC_136.length := by
                    change n - 2182 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2182 _ OEIS_A211165_H1.checkC_136 (n - 2182) hlen
                  rw [show 2182 + (n - 2182) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 2198 < OEIS_A211165_H1.wC_137.length := by
                    change n - 2198 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2198 _ OEIS_A211165_H1.checkC_137 (n - 2198) hlen
                  rw [show 2198 + (n - 2198) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 2214 < OEIS_A211165_H1.wC_138.length := by
                  change n - 2214 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 2214 _ OEIS_A211165_H1.checkC_138 (n - 2214) hlen
                rw [show 2214 + (n - 2214) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
            · by_cases h_139_140 : n ≤ 2245
              · have hlen : n - 2230 < OEIS_A211165_H1.wC_139.length := by
                  change n - 2230 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 2230 _ OEIS_A211165_H1.checkC_139 (n - 2230) hlen
                rw [show 2230 + (n - 2230) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 2246 < OEIS_A211165_H1.wC_140.length := by
                  change n - 2246 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 2246 _ OEIS_A211165_H1.checkC_140 (n - 2246) hlen
                rw [show 2246 + (n - 2246) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
    · by_cases h_141_187 : n ≤ 2645
      · by_cases h_141_164 : n ≤ 2453
        · by_cases h_141_152 : n ≤ 2357
          · by_cases h_141_146 : n ≤ 2309
            · by_cases h_141_143 : n ≤ 2293
              · by_cases h_141_142 : n ≤ 2277
                · have hlen : n - 2262 < OEIS_A211165_H1.wC_141.length := by
                    change n - 2262 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2262 _ OEIS_A211165_H1.checkC_141 (n - 2262) hlen
                  rw [show 2262 + (n - 2262) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 2278 < OEIS_A211165_H1.wC_142.length := by
                    change n - 2278 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2278 _ OEIS_A211165_H1.checkC_142 (n - 2278) hlen
                  rw [show 2278 + (n - 2278) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 2294 < OEIS_A211165_H1.wC_143.length := by
                  change n - 2294 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 2294 _ OEIS_A211165_H1.checkC_143 (n - 2294) hlen
                rw [show 2294 + (n - 2294) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
            · by_cases h_144_146 : n ≤ 2341
              · by_cases h_144_145 : n ≤ 2325
                · have hlen : n - 2310 < OEIS_A211165_H1.wC_144.length := by
                    change n - 2310 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2310 _ OEIS_A211165_H1.checkC_144 (n - 2310) hlen
                  rw [show 2310 + (n - 2310) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 2326 < OEIS_A211165_H1.wC_145.length := by
                    change n - 2326 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2326 _ OEIS_A211165_H1.checkC_145 (n - 2326) hlen
                  rw [show 2326 + (n - 2326) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 2342 < OEIS_A211165_H1.wC_146.length := by
                  change n - 2342 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 2342 _ OEIS_A211165_H1.checkC_146 (n - 2342) hlen
                rw [show 2342 + (n - 2342) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
          · by_cases h_147_152 : n ≤ 2405
            · by_cases h_147_149 : n ≤ 2389
              · by_cases h_147_148 : n ≤ 2373
                · have hlen : n - 2358 < OEIS_A211165_H1.wC_147.length := by
                    change n - 2358 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2358 _ OEIS_A211165_H1.checkC_147 (n - 2358) hlen
                  rw [show 2358 + (n - 2358) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 2374 < OEIS_A211165_H1.wC_148.length := by
                    change n - 2374 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2374 _ OEIS_A211165_H1.checkC_148 (n - 2374) hlen
                  rw [show 2374 + (n - 2374) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 2390 < OEIS_A211165_H1.wC_149.length := by
                  change n - 2390 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 2390 _ OEIS_A211165_H1.checkC_149 (n - 2390) hlen
                rw [show 2390 + (n - 2390) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
            · by_cases h_150_152 : n ≤ 2437
              · by_cases h_150_151 : n ≤ 2421
                · have hlen : n - 2406 < OEIS_A211165_H1.wC_150.length := by
                    change n - 2406 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2406 _ OEIS_A211165_H1.checkC_150 (n - 2406) hlen
                  rw [show 2406 + (n - 2406) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 2422 < OEIS_A211165_H1.wC_151.length := by
                    change n - 2422 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2422 _ OEIS_A211165_H1.checkC_151 (n - 2422) hlen
                  rw [show 2422 + (n - 2422) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 2438 < OEIS_A211165_H1.wC_152.length := by
                  change n - 2438 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 2438 _ OEIS_A211165_H1.checkC_152 (n - 2438) hlen
                rw [show 2438 + (n - 2438) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
        · by_cases h_153_164 : n ≤ 2549
          · by_cases h_153_158 : n ≤ 2501
            · by_cases h_153_155 : n ≤ 2485
              · by_cases h_153_154 : n ≤ 2469
                · have hlen : n - 2454 < OEIS_A211165_H1.wC_153.length := by
                    change n - 2454 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2454 _ OEIS_A211165_H1.checkC_153 (n - 2454) hlen
                  rw [show 2454 + (n - 2454) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 2470 < OEIS_A211165_H1.wC_154.length := by
                    change n - 2470 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2470 _ OEIS_A211165_H1.checkC_154 (n - 2470) hlen
                  rw [show 2470 + (n - 2470) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 2486 < OEIS_A211165_H1.wC_155.length := by
                  change n - 2486 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 2486 _ OEIS_A211165_H1.checkC_155 (n - 2486) hlen
                rw [show 2486 + (n - 2486) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
            · by_cases h_156_158 : n ≤ 2533
              · by_cases h_156_157 : n ≤ 2517
                · have hlen : n - 2502 < OEIS_A211165_H1.wC_156.length := by
                    change n - 2502 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2502 _ OEIS_A211165_H1.checkC_156 (n - 2502) hlen
                  rw [show 2502 + (n - 2502) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 2518 < OEIS_A211165_H1.wC_157.length := by
                    change n - 2518 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2518 _ OEIS_A211165_H1.checkC_157 (n - 2518) hlen
                  rw [show 2518 + (n - 2518) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 2534 < OEIS_A211165_H1.wC_158.length := by
                  change n - 2534 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 2534 _ OEIS_A211165_H1.checkC_158 (n - 2534) hlen
                rw [show 2534 + (n - 2534) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
          · by_cases h_159_164 : n ≤ 2597
            · by_cases h_159_161 : n ≤ 2581
              · by_cases h_159_160 : n ≤ 2565
                · have hlen : n - 2550 < OEIS_A211165_H1.wC_159.length := by
                    change n - 2550 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2550 _ OEIS_A211165_H1.checkC_159 (n - 2550) hlen
                  rw [show 2550 + (n - 2550) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 2566 < OEIS_A211165_H1.wC_160.length := by
                    change n - 2566 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2566 _ OEIS_A211165_H1.checkC_160 (n - 2566) hlen
                  rw [show 2566 + (n - 2566) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 2582 < OEIS_A211165_H1.wC_161.length := by
                  change n - 2582 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 2582 _ OEIS_A211165_H1.checkC_161 (n - 2582) hlen
                rw [show 2582 + (n - 2582) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
            · by_cases h_162_164 : n ≤ 2629
              · by_cases h_162_163 : n ≤ 2613
                · have hlen : n - 2598 < OEIS_A211165_H1.wC_162.length := by
                    change n - 2598 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2598 _ OEIS_A211165_H1.checkC_162 (n - 2598) hlen
                  rw [show 2598 + (n - 2598) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 2614 < OEIS_A211165_H1.wC_163.length := by
                    change n - 2614 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2614 _ OEIS_A211165_H1.checkC_163 (n - 2614) hlen
                  rw [show 2614 + (n - 2614) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 2630 < OEIS_A211165_H1.wC_164.length := by
                  change n - 2630 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 2630 _ OEIS_A211165_H1.checkC_164 (n - 2630) hlen
                rw [show 2630 + (n - 2630) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
      · by_cases h_165_187 : n ≤ 2837
        · by_cases h_165_176 : n ≤ 2741
          · by_cases h_165_170 : n ≤ 2693
            · by_cases h_165_167 : n ≤ 2677
              · by_cases h_165_166 : n ≤ 2661
                · have hlen : n - 2646 < OEIS_A211165_H1.wC_165.length := by
                    change n - 2646 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2646 _ OEIS_A211165_H1.checkC_165 (n - 2646) hlen
                  rw [show 2646 + (n - 2646) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 2662 < OEIS_A211165_H1.wC_166.length := by
                    change n - 2662 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2662 _ OEIS_A211165_H1.checkC_166 (n - 2662) hlen
                  rw [show 2662 + (n - 2662) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 2678 < OEIS_A211165_H1.wC_167.length := by
                  change n - 2678 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 2678 _ OEIS_A211165_H1.checkC_167 (n - 2678) hlen
                rw [show 2678 + (n - 2678) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
            · by_cases h_168_170 : n ≤ 2725
              · by_cases h_168_169 : n ≤ 2709
                · have hlen : n - 2694 < OEIS_A211165_H1.wC_168.length := by
                    change n - 2694 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2694 _ OEIS_A211165_H1.checkC_168 (n - 2694) hlen
                  rw [show 2694 + (n - 2694) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 2710 < OEIS_A211165_H1.wC_169.length := by
                    change n - 2710 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2710 _ OEIS_A211165_H1.checkC_169 (n - 2710) hlen
                  rw [show 2710 + (n - 2710) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 2726 < OEIS_A211165_H1.wC_170.length := by
                  change n - 2726 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 2726 _ OEIS_A211165_H1.checkC_170 (n - 2726) hlen
                rw [show 2726 + (n - 2726) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
          · by_cases h_171_176 : n ≤ 2789
            · by_cases h_171_173 : n ≤ 2773
              · by_cases h_171_172 : n ≤ 2757
                · have hlen : n - 2742 < OEIS_A211165_H1.wC_171.length := by
                    change n - 2742 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2742 _ OEIS_A211165_H1.checkC_171 (n - 2742) hlen
                  rw [show 2742 + (n - 2742) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 2758 < OEIS_A211165_H1.wC_172.length := by
                    change n - 2758 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2758 _ OEIS_A211165_H1.checkC_172 (n - 2758) hlen
                  rw [show 2758 + (n - 2758) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 2774 < OEIS_A211165_H1.wC_173.length := by
                  change n - 2774 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 2774 _ OEIS_A211165_H1.checkC_173 (n - 2774) hlen
                rw [show 2774 + (n - 2774) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
            · by_cases h_174_176 : n ≤ 2821
              · by_cases h_174_175 : n ≤ 2805
                · have hlen : n - 2790 < OEIS_A211165_H1.wC_174.length := by
                    change n - 2790 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2790 _ OEIS_A211165_H1.checkC_174 (n - 2790) hlen
                  rw [show 2790 + (n - 2790) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 2806 < OEIS_A211165_H1.wC_175.length := by
                    change n - 2806 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2806 _ OEIS_A211165_H1.checkC_175 (n - 2806) hlen
                  rw [show 2806 + (n - 2806) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 2822 < OEIS_A211165_H1.wC_176.length := by
                  change n - 2822 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 2822 _ OEIS_A211165_H1.checkC_176 (n - 2822) hlen
                rw [show 2822 + (n - 2822) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
        · by_cases h_177_187 : n ≤ 2933
          · by_cases h_177_182 : n ≤ 2885
            · by_cases h_177_179 : n ≤ 2869
              · by_cases h_177_178 : n ≤ 2853
                · have hlen : n - 2838 < OEIS_A211165_H1.wC_177.length := by
                    change n - 2838 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2838 _ OEIS_A211165_H1.checkC_177 (n - 2838) hlen
                  rw [show 2838 + (n - 2838) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 2854 < OEIS_A211165_H1.wC_178.length := by
                    change n - 2854 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2854 _ OEIS_A211165_H1.checkC_178 (n - 2854) hlen
                  rw [show 2854 + (n - 2854) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 2870 < OEIS_A211165_H1.wC_179.length := by
                  change n - 2870 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 2870 _ OEIS_A211165_H1.checkC_179 (n - 2870) hlen
                rw [show 2870 + (n - 2870) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
            · by_cases h_180_182 : n ≤ 2917
              · by_cases h_180_181 : n ≤ 2901
                · have hlen : n - 2886 < OEIS_A211165_H1.wC_180.length := by
                    change n - 2886 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2886 _ OEIS_A211165_H1.checkC_180 (n - 2886) hlen
                  rw [show 2886 + (n - 2886) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 2902 < OEIS_A211165_H1.wC_181.length := by
                    change n - 2902 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2902 _ OEIS_A211165_H1.checkC_181 (n - 2902) hlen
                  rw [show 2902 + (n - 2902) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 2918 < OEIS_A211165_H1.wC_182.length := by
                  change n - 2918 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 2918 _ OEIS_A211165_H1.checkC_182 (n - 2918) hlen
                rw [show 2918 + (n - 2918) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
          · by_cases h_183_187 : n ≤ 2981
            · by_cases h_183_185 : n ≤ 2965
              · by_cases h_183_184 : n ≤ 2949
                · have hlen : n - 2934 < OEIS_A211165_H1.wC_183.length := by
                    change n - 2934 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2934 _ OEIS_A211165_H1.checkC_183 (n - 2934) hlen
                  rw [show 2934 + (n - 2934) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
                · have hlen : n - 2950 < OEIS_A211165_H1.wC_184.length := by
                    change n - 2950 < 16; omega
                  have hchk := OEIS_A211165_H1.checkBlk_sound 2950 _ OEIS_A211165_H1.checkC_184 (n - 2950) hlen
                  rw [show 2950 + (n - 2950) = n by omega] at hchk
                  exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 2966 < OEIS_A211165_H1.wC_185.length := by
                  change n - 2966 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 2966 _ OEIS_A211165_H1.checkC_185 (n - 2966) hlen
                rw [show 2966 + (n - 2966) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
            · by_cases h_186_187 : n ≤ 2997
              · have hlen : n - 2982 < OEIS_A211165_H1.wC_186.length := by
                  change n - 2982 < 16; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 2982 _ OEIS_A211165_H1.checkC_186 (n - 2982) hlen
                rw [show 2982 + (n - 2982) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
              · have hlen : n - 2998 < OEIS_A211165_H1.wC_187.length := by
                  change n - 2998 < 3; omega
                have hchk := OEIS_A211165_H1.checkBlk_sound 2998 _ OEIS_A211165_H1.checkC_187 (n - 2998) hlen
                rw [show 2998 + (n - 2998) = n by omega] at hchk
                exact OEIS_A211165_H1.checkWit_sound hchk
