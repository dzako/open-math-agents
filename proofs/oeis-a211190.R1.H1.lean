import OMAReductions.R_oeis_a211190_R1
import Mathlib

/-!
# Proof of oeis-a211190.R1.H1

Verifies for every `8 < n ≤ 3000` an explicit representation `2 * n = p + 2 * q + 3 * r` with
`p, q, r` in A210479 (prime with `x - 1`, `x + 1` practical), using kernel-verified divisor
tables (`greedyOk` + square-root divisor completeness, zero `native_decide`) and `6k±1` trial division.
-/

namespace OEIS_A211190_H1

open OMA.S_oeis_a211190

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
  (n == 2) || (n == 3) || (decide (5 ≤ n) && decide (n % 2 = 1) && decide (n % 3 ≠ 0) && noDiv6 n 5 10)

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
    have hnd_s := noDiv6_sound n 5 10 (by omega) (by omega) hnd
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
  (196, [1, 2, 4, 7, 14, 28, 49, 98, 196]),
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
  (460, [1, 2, 4, 5, 10, 20, 23, 46, 92, 115, 230, 460]),
  (462, [1, 2, 3, 6, 7, 11, 14, 21, 22, 33, 42, 66, 77, 154, 231, 462]),
  (464, [1, 2, 4, 8, 16, 29, 58, 116, 232, 464])
]
private theorem checkPract_1 : practSub_1.all checkPractEntry = true := by decide +kernel

private def practSub_2 : List (ℕ × List ℕ) := [
  (520, [1, 2, 4, 5, 8, 10, 13, 20, 26, 40, 52, 65, 104, 130, 260, 520]),
  (522, [1, 2, 3, 6, 9, 18, 29, 58, 87, 174, 261, 522]),
  (700, [1, 2, 4, 5, 7, 10, 14, 20, 25, 28, 35, 50, 70, 100, 140, 175, 350, 700]),
  (702, [1, 2, 3, 6, 9, 13, 18, 26, 27, 39, 54, 78, 117, 234, 351, 702]),
  (726, [1, 2, 3, 6, 11, 22, 33, 66, 121, 242, 363, 726]),
  (728, [1, 2, 4, 7, 8, 13, 14, 26, 28, 52, 56, 91, 104, 182, 364, 728]),
  (810, [1, 2, 3, 5, 6, 9, 10, 15, 18, 27, 30, 45, 54, 81, 90, 135, 162, 270, 405, 810]),
  (812, [1, 2, 4, 7, 14, 28, 29, 58, 116, 203, 406, 812]),
  (858, [1, 2, 3, 6, 11, 13, 22, 26, 33, 39, 66, 78, 143, 286, 429, 858]),
  (860, [1, 2, 4, 5, 10, 20, 43, 86, 172, 215, 430, 860]),
  (880, [1, 2, 4, 5, 8, 10, 11, 16, 20, 22, 40, 44, 55, 80, 88, 110, 176, 220, 440, 880]),
  (882, [1, 2, 3, 6, 7, 9, 14, 18, 21, 42, 49, 63, 98, 126, 147, 294, 441, 882]),
  (918, [1, 2, 3, 6, 9, 17, 18, 27, 34, 51, 54, 102, 153, 306, 459, 918]),
  (920, [1, 2, 4, 5, 8, 10, 20, 23, 40, 46, 92, 115, 184, 230, 460, 920]),
  (928, [1, 2, 4, 8, 16, 29, 32, 58, 116, 232, 464, 928]),
  (930, [1, 2, 3, 5, 6, 10, 15, 30, 31, 62, 93, 155, 186, 310, 465, 930])
]
private theorem checkPract_2 : practSub_2.all checkPractEntry = true := by decide +kernel

private def practSub_3 : List (ℕ × List ℕ) := [
  (966, [1, 2, 3, 6, 7, 14, 21, 23, 42, 46, 69, 138, 161, 322, 483, 966]),
  (968, [1, 2, 4, 8, 11, 22, 44, 88, 121, 242, 484, 968]),
  (990, [1, 2, 3, 5, 6, 9, 10, 11, 15, 18, 22, 30, 33, 45, 55, 66, 90, 99, 110, 165, 198, 330, 495, 990]),
  (992, [1, 2, 4, 8, 16, 31, 32, 62, 124, 248, 496, 992]),
  (1216, [1, 2, 4, 8, 16, 19, 32, 38, 64, 76, 152, 304, 608, 1216]),
  (1218, [1, 2, 3, 6, 7, 14, 21, 29, 42, 58, 87, 174, 203, 406, 609, 1218]),
  (1230, [1, 2, 3, 5, 6, 10, 15, 30, 41, 82, 123, 205, 246, 410, 615, 1230]),
  (1232, [1, 2, 4, 7, 8, 11, 14, 16, 22, 28, 44, 56, 77, 88, 112, 154, 176, 308, 616, 1232]),
  (1288, [1, 2, 4, 7, 8, 14, 23, 28, 46, 56, 92, 161, 184, 322, 644, 1288]),
  (1290, [1, 2, 3, 5, 6, 10, 15, 30, 43, 86, 129, 215, 258, 430, 645, 1290]),
  (1300, [1, 2, 4, 5, 10, 13, 20, 25, 26, 50, 52, 65, 100, 130, 260, 325, 650, 1300]),
  (1302, [1, 2, 3, 6, 7, 14, 21, 31, 42, 62, 93, 186, 217, 434, 651, 1302]),
  (1408, [1, 2, 4, 8, 11, 16, 22, 32, 44, 64, 88, 128, 176, 352, 704, 1408]),
  (1410, [1, 2, 3, 5, 6, 10, 15, 30, 47, 94, 141, 235, 282, 470, 705, 1410]),
  (1470, [1, 2, 3, 5, 6, 7, 10, 14, 15, 21, 30, 35, 42, 49, 70, 98, 105, 147, 210, 245, 294, 490, 735, 1470]),
  (1472, [1, 2, 4, 8, 16, 23, 32, 46, 64, 92, 184, 368, 736, 1472])
]
private theorem checkPract_3 : practSub_3.all checkPractEntry = true := by decide +kernel

private def practSub_4 : List (ℕ × List ℕ) := [
  (1480, [1, 2, 4, 5, 8, 10, 20, 37, 40, 74, 148, 185, 296, 370, 740, 1480]),
  (1482, [1, 2, 3, 6, 13, 19, 26, 38, 39, 57, 78, 114, 247, 494, 741, 1482]),
  (1484, [1, 2, 4, 7, 14, 28, 53, 106, 212, 371, 742, 1484]),
  (1566, [1, 2, 3, 6, 9, 18, 27, 29, 54, 58, 87, 174, 261, 522, 783, 1566]),
  (1568, [1, 2, 4, 7, 8, 14, 16, 28, 32, 49, 56, 98, 112, 196, 224, 392, 784, 1568]),
  (1720, [1, 2, 4, 5, 8, 10, 20, 40, 43, 86, 172, 215, 344, 430, 860, 1720]),
  (1722, [1, 2, 3, 6, 7, 14, 21, 41, 42, 82, 123, 246, 287, 574, 861, 1722]),
  (1888, [1, 2, 4, 8, 16, 32, 59, 118, 236, 472, 944, 1888]),
  (1890, [1, 2, 3, 5, 6, 7, 9, 10, 14, 15, 18, 21, 27, 30, 35, 42, 45, 54, 63, 70, 90, 105, 126, 135, 189, 210, 270, 315, 378, 630, 945, 1890]),
  (1950, [1, 2, 3, 5, 6, 10, 13, 15, 25, 26, 30, 39, 50, 65, 75, 78, 130, 150, 195, 325, 390, 650, 975, 1950]),
  (1952, [1, 2, 4, 8, 16, 32, 61, 122, 244, 488, 976, 1952]),
  (1998, [1, 2, 3, 6, 9, 18, 27, 37, 54, 74, 111, 222, 333, 666, 999, 1998]),
  (2000, [1, 2, 4, 5, 8, 10, 16, 20, 25, 40, 50, 80, 100, 125, 200, 250, 400, 500, 1000, 2000]),
  (2128, [1, 2, 4, 7, 8, 14, 16, 19, 28, 38, 56, 76, 112, 133, 152, 266, 304, 532, 1064, 2128]),
  (2130, [1, 2, 3, 5, 6, 10, 15, 30, 71, 142, 213, 355, 426, 710, 1065, 2130]),
  (2392, [1, 2, 4, 8, 13, 23, 26, 46, 52, 92, 104, 184, 299, 598, 1196, 2392])
]
private theorem checkPract_4 : practSub_4.all checkPractEntry = true := by decide +kernel

private def practSub_5 : List (ℕ × List ℕ) := [
  (2394, [1, 2, 3, 6, 7, 9, 14, 18, 19, 21, 38, 42, 57, 63, 114, 126, 133, 171, 266, 342, 399, 798, 1197, 2394]),
  (2440, [1, 2, 4, 5, 8, 10, 20, 40, 61, 122, 244, 305, 488, 610, 1220, 2440]),
  (2442, [1, 2, 3, 6, 11, 22, 33, 37, 66, 74, 111, 222, 407, 814, 1221, 2442]),
  (2548, [1, 2, 4, 7, 13, 14, 26, 28, 49, 52, 91, 98, 182, 196, 364, 637, 1274, 2548]),
  (2550, [1, 2, 3, 5, 6, 10, 15, 17, 25, 30, 34, 50, 51, 75, 85, 102, 150, 170, 255, 425, 510, 850, 1275, 2550]),
  (2552, [1, 2, 4, 8, 11, 22, 29, 44, 58, 88, 116, 232, 319, 638, 1276, 2552]),
  (2728, [1, 2, 4, 8, 11, 22, 31, 44, 62, 88, 124, 248, 341, 682, 1364, 2728]),
  (2730, [1, 2, 3, 5, 6, 7, 10, 13, 14, 15, 21, 26, 30, 35, 39, 42, 65, 70, 78, 91, 105, 130, 182, 195, 210, 273, 390, 455, 546, 910, 1365, 2730]),
  (2752, [1, 2, 4, 8, 16, 32, 43, 64, 86, 172, 344, 688, 1376, 2752]),
  (2754, [1, 2, 3, 6, 9, 17, 18, 27, 34, 51, 54, 81, 102, 153, 162, 306, 459, 918, 1377, 2754]),
  (2860, [1, 2, 4, 5, 10, 11, 13, 20, 22, 26, 44, 52, 55, 65, 110, 130, 143, 220, 260, 286, 572, 715, 1430, 2860]),
  (2862, [1, 2, 3, 6, 9, 18, 27, 53, 54, 106, 159, 318, 477, 954, 1431, 2862]),
  (2968, [1, 2, 4, 7, 8, 14, 28, 53, 56, 106, 212, 371, 424, 742, 1484, 2968]),
  (2970, [1, 2, 3, 5, 6, 9, 10, 11, 15, 18, 22, 27, 30, 33, 45, 54, 55, 66, 90, 99, 110, 135, 165, 198, 270, 297, 330, 495, 594, 990, 1485, 2970]),
  (3040, [1, 2, 4, 5, 8, 10, 16, 19, 20, 32, 38, 40, 76, 80, 95, 152, 160, 190, 304, 380, 608, 760, 1520, 3040]),
  (3042, [1, 2, 3, 6, 9, 13, 18, 26, 39, 78, 117, 169, 234, 338, 507, 1014, 1521, 3042])
]
private theorem checkPract_5 : practSub_5.all checkPractEntry = true := by decide +kernel

private def practSub_6 : List (ℕ × List ℕ) := [
  (3078, [1, 2, 3, 6, 9, 18, 19, 27, 38, 54, 57, 81, 114, 162, 171, 342, 513, 1026, 1539, 3078]),
  (3080, [1, 2, 4, 5, 7, 8, 10, 11, 14, 20, 22, 28, 35, 40, 44, 55, 56, 70, 77, 88, 110, 140, 154, 220, 280, 308, 385, 440, 616, 770, 1540, 3080]),
  (3318, [1, 2, 3, 6, 7, 14, 21, 42, 79, 158, 237, 474, 553, 1106, 1659, 3318]),
  (3320, [1, 2, 4, 5, 8, 10, 20, 40, 83, 166, 332, 415, 664, 830, 1660, 3320]),
  (3328, [1, 2, 4, 8, 13, 16, 26, 32, 52, 64, 104, 128, 208, 256, 416, 832, 1664, 3328]),
  (3330, [1, 2, 3, 5, 6, 9, 10, 15, 18, 30, 37, 45, 74, 90, 111, 185, 222, 333, 370, 555, 666, 1110, 1665, 3330]),
  (3332, [1, 2, 4, 7, 14, 17, 28, 34, 49, 68, 98, 119, 196, 238, 476, 833, 1666, 3332]),
  (3498, [1, 2, 3, 6, 11, 22, 33, 53, 66, 106, 159, 318, 583, 1166, 1749, 3498]),
  (3500, [1, 2, 4, 5, 7, 10, 14, 20, 25, 28, 35, 50, 70, 100, 125, 140, 175, 250, 350, 500, 700, 875, 1750, 3500]),
  (3738, [1, 2, 3, 6, 7, 14, 21, 42, 89, 178, 267, 534, 623, 1246, 1869, 3738]),
  (3740, [1, 2, 4, 5, 10, 11, 17, 20, 22, 34, 44, 55, 68, 85, 110, 170, 187, 220, 340, 374, 748, 935, 1870, 3740]),
  (3760, [1, 2, 4, 5, 8, 10, 16, 20, 40, 47, 80, 94, 188, 235, 376, 470, 752, 940, 1880, 3760]),
  (3762, [1, 2, 3, 6, 9, 11, 18, 19, 22, 33, 38, 57, 66, 99, 114, 171, 198, 209, 342, 418, 627, 1254, 1881, 3762]),
  (4048, [1, 2, 4, 8, 11, 16, 22, 23, 44, 46, 88, 92, 176, 184, 253, 368, 506, 1012, 2024, 4048]),
  (4050, [1, 2, 3, 5, 6, 9, 10, 15, 18, 25, 27, 30, 45, 50, 54, 75, 81, 90, 135, 150, 162, 225, 270, 405, 450, 675, 810, 1350, 2025, 4050]),
  (4158, [1, 2, 3, 6, 7, 9, 11, 14, 18, 21, 22, 27, 33, 42, 54, 63, 66, 77, 99, 126, 154, 189, 198, 231, 297, 378, 462, 594, 693, 1386, 2079, 4158])
]
private theorem checkPract_6 : practSub_6.all checkPractEntry = true := by decide +kernel

private def practSub_7 : List (ℕ × List ℕ) := [
  (4160, [1, 2, 4, 5, 8, 10, 13, 16, 20, 26, 32, 40, 52, 64, 65, 80, 104, 130, 160, 208, 260, 320, 416, 520, 832, 1040, 2080, 4160]),
  (4288, [1, 2, 4, 8, 16, 32, 64, 67, 134, 268, 536, 1072, 2144, 4288]),
  (4290, [1, 2, 3, 5, 6, 10, 11, 13, 15, 22, 26, 30, 33, 39, 55, 65, 66, 78, 110, 130, 143, 165, 195, 286, 330, 390, 429, 715, 858, 1430, 2145, 4290]),
  (4420, [1, 2, 4, 5, 10, 13, 17, 20, 26, 34, 52, 65, 68, 85, 130, 170, 221, 260, 340, 442, 884, 1105, 2210, 4420]),
  (4422, [1, 2, 3, 6, 11, 22, 33, 66, 67, 134, 201, 402, 737, 1474, 2211, 4422]),
  (4424, [1, 2, 4, 7, 8, 14, 28, 56, 79, 158, 316, 553, 632, 1106, 2212, 4424]),
  (4480, [1, 2, 4, 5, 7, 8, 10, 14, 16, 20, 28, 32, 35, 40, 56, 64, 70, 80, 112, 128, 140, 160, 224, 280, 320, 448, 560, 640, 896, 1120, 2240, 4480]),
  (4482, [1, 2, 3, 6, 9, 18, 27, 54, 83, 166, 249, 498, 747, 1494, 2241, 4482]),
  (4590, [1, 2, 3, 5, 6, 9, 10, 15, 17, 18, 27, 30, 34, 45, 51, 54, 85, 90, 102, 135, 153, 170, 255, 270, 306, 459, 510, 765, 918, 1530, 2295, 4590]),
  (4592, [1, 2, 4, 7, 8, 14, 16, 28, 41, 56, 82, 112, 164, 287, 328, 574, 656, 1148, 2296, 4592]),
  (4648, [1, 2, 4, 7, 8, 14, 28, 56, 83, 166, 332, 581, 664, 1162, 2324, 4648]),
  (4650, [1, 2, 3, 5, 6, 10, 15, 25, 30, 31, 50, 62, 75, 93, 150, 155, 186, 310, 465, 775, 930, 1550, 2325, 4650]),
  (4662, [1, 2, 3, 6, 7, 9, 14, 18, 21, 37, 42, 63, 74, 111, 126, 222, 259, 333, 518, 666, 777, 1554, 2331, 4662]),
  (4664, [1, 2, 4, 8, 11, 22, 44, 53, 88, 106, 212, 424, 583, 1166, 2332, 4664]),
  (4758, [1, 2, 3, 6, 13, 26, 39, 61, 78, 122, 183, 366, 793, 1586, 2379, 4758]),
  (4760, [1, 2, 4, 5, 7, 8, 10, 14, 17, 20, 28, 34, 35, 40, 56, 68, 70, 85, 119, 136, 140, 170, 238, 280, 340, 476, 595, 680, 952, 1190, 2380, 4760])
]
private theorem checkPract_7 : practSub_7.all checkPractEntry = true := by decide +kernel

private def practSub_8 : List (ℕ × List ℕ) := [
  (4816, [1, 2, 4, 7, 8, 14, 16, 28, 43, 56, 86, 112, 172, 301, 344, 602, 688, 1204, 2408, 4816]),
  (4818, [1, 2, 3, 6, 11, 22, 33, 66, 73, 146, 219, 438, 803, 1606, 2409, 4818]),
  (4998, [1, 2, 3, 6, 7, 14, 17, 21, 34, 42, 49, 51, 98, 102, 119, 147, 238, 294, 357, 714, 833, 1666, 2499, 4998]),
  (5000, [1, 2, 4, 5, 8, 10, 20, 25, 40, 50, 100, 125, 200, 250, 500, 625, 1000, 1250, 2500, 5000]),
  (5166, [1, 2, 3, 6, 7, 9, 14, 18, 21, 41, 42, 63, 82, 123, 126, 246, 287, 369, 574, 738, 861, 1722, 2583, 5166]),
  (5168, [1, 2, 4, 8, 16, 17, 19, 34, 38, 68, 76, 136, 152, 272, 304, 323, 646, 1292, 2584, 5168]),
  (5236, [1, 2, 4, 7, 11, 14, 17, 22, 28, 34, 44, 68, 77, 119, 154, 187, 238, 308, 374, 476, 748, 1309, 2618, 5236]),
  (5238, [1, 2, 3, 6, 9, 18, 27, 54, 97, 194, 291, 582, 873, 1746, 2619, 5238]),
  (5740, [1, 2, 4, 5, 7, 10, 14, 20, 28, 35, 41, 70, 82, 140, 164, 205, 287, 410, 574, 820, 1148, 1435, 2870, 5740]),
  (5742, [1, 2, 3, 6, 9, 11, 18, 22, 29, 33, 58, 66, 87, 99, 174, 198, 261, 319, 522, 638, 957, 1914, 2871, 5742]),
  (5778, [1, 2, 3, 6, 9, 18, 27, 54, 107, 214, 321, 642, 963, 1926, 2889, 5778]),
  (5780, [1, 2, 4, 5, 10, 17, 20, 34, 68, 85, 170, 289, 340, 578, 1156, 1445, 2890, 5780]),
  (5850, [1, 2, 3, 5, 6, 9, 10, 13, 15, 18, 25, 26, 30, 39, 45, 50, 65, 75, 78, 90, 117, 130, 150, 195, 225, 234, 325, 390, 450, 585, 650, 975, 1170, 1950, 2925, 5850]),
  (5852, [1, 2, 4, 7, 11, 14, 19, 22, 28, 38, 44, 76, 77, 133, 154, 209, 266, 308, 418, 532, 836, 1463, 2926, 5852])
]
private theorem checkPract_8 : practSub_8.all checkPractEntry = true := by decide +kernel

private def practChunks : List (List (ℕ × List ℕ)) := [
  practSub_0, practSub_1, practSub_2, practSub_3, practSub_4, practSub_5, practSub_6, practSub_7, practSub_8
]

private theorem practChunks_ok : ∀ sub ∈ practChunks, ∀ e ∈ sub, checkPractEntry e = true := by
  intro sub hsub e he
  simp only [practChunks, List.mem_cons, List.not_mem_nil, or_false] at hsub
  rcases hsub with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact List.all_eq_true.mp checkPract_0 e he
  · exact List.all_eq_true.mp checkPract_1 e he
  · exact List.all_eq_true.mp checkPract_2 e he
  · exact List.all_eq_true.mp checkPract_3 e he
  · exact List.all_eq_true.mp checkPract_4 e he
  · exact List.all_eq_true.mp checkPract_5 e he
  · exact List.all_eq_true.mp checkPract_6 e he
  · exact List.all_eq_true.mp checkPract_7 e he
  · exact List.all_eq_true.mp checkPract_8 e he

private def getPract (idx : ℕ) : ℕ := ((practChunks.getD (idx / 16) []).getD (idx % 16) (0, [])).1

private theorem getPract_practical (idx : ℕ) (h : idx < 142) : Practical (getPract idx) := by
  have h1 : idx / 16 < practChunks.length := by change idx / 16 < 9; omega
  unfold getPract
  have hsub : practChunks[idx / 16] ∈ practChunks := List.getElem_mem h1
  have h2 : idx % 16 < practChunks[idx / 16].length := by
    have hok : ∀ k < 9, (if k < 8 then 16 else 14) ≤ (practChunks.getD k []).length := by decide
    have hk := hok (idx / 16) (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at hk
    split_ifs at hk <;> omega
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
  (197, 18, 19),
  (199, 19, 20),
  (271, 21, 22),
  (307, 23, 24),
  (379, 25, 26),
  (449, 27, 28),
  (461, 29, 30),
  (463, 30, 31),
  (521, 32, 33),
  (701, 34, 35),
  (727, 36, 37),
  (811, 38, 39),
  (859, 40, 41),
  (881, 42, 43),
  (919, 44, 45),
  (929, 46, 47),
  (967, 48, 49),
  (991, 50, 51),
  (1217, 52, 53),
  (1231, 54, 55),
  (1289, 56, 57),
  (1301, 58, 59),
  (1409, 60, 61),
  (1471, 62, 63),
  (1481, 64, 65),
  (1483, 65, 66),
  (1567, 67, 68),
  (1721, 69, 70),
  (1889, 71, 72),
  (1951, 73, 74),
  (1999, 75, 76),
  (2129, 77, 78),
  (2393, 79, 80),
  (2441, 81, 82),
  (2549, 83, 84),
  (2551, 84, 85),
  (2729, 86, 87),
  (2753, 88, 89),
  (2861, 90, 91),
  (2969, 92, 93),
  (3041, 94, 95),
  (3079, 96, 97),
  (3319, 98, 99),
  (3329, 100, 101),
  (3331, 101, 102),
  (3499, 103, 104),
  (3739, 105, 106),
  (3761, 107, 108),
  (4049, 109, 110),
  (4159, 111, 112),
  (4289, 113, 114),
  (4421, 115, 116),
  (4423, 116, 117),
  (4481, 118, 119),
  (4591, 120, 121),
  (4649, 122, 123),
  (4663, 124, 125),
  (4759, 126, 127),
  (4817, 128, 129),
  (4999, 130, 131),
  (5167, 132, 133),
  (5237, 134, 135),
  (5741, 136, 137),
  (5779, 138, 139),
  (5851, 140, 141)
]

private def checkPEntry (e : ℕ × ℕ × ℕ) : Bool :=
  isPrimeBool e.1 && decide (e.2.1 < 142) && decide (e.2.2 < 142) &&
    decide (getPract e.2.1 = e.1 - 1) && decide (getPract e.2.2 = e.1 + 1)

private theorem checkPTable_ok : pTable.all checkPEntry = true := by decide +kernel

private theorem pTable_S (i : ℕ) (hi : i < 76) : S (pTable.getD i (0, 0, 0)).1 := by
  have hplen : i < pTable.length := by simpa [pTable] using hi
  have hpmem : pTable.getD i (0, 0, 0) ∈ pTable := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hplen]; exact List.getElem_mem hplen
  have hpe := List.all_eq_true.mp checkPTable_ok _ hpmem
  simp only [checkPEntry, Bool.and_eq_true, decide_eq_true_eq] at hpe
  obtain ⟨⟨⟨⟨hpr, hi1⟩, hi2⟩, hm1⟩, hm2⟩ := hpe
  exact ⟨isPrimeBool_sound hpr, hm1 ▸ getPract_practical _ hi1, hm2 ▸ getPract_practical _ hi2⟩

private def checkWit (n : ℕ) (w : ℕ × ℕ × ℕ) : Bool :=
  let p := (pTable.getD w.1 (0, 0, 0)).1
  let q := (pTable.getD w.2.1 (0, 0, 0)).1
  let r := (pTable.getD w.2.2 (0, 0, 0)).1
  decide (w.1 < 76) && decide (w.2.1 < 76) && decide (w.2.2 < 76) &&
    decide (p + 2 * q + 3 * r = 2 * n)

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
  obtain ⟨⟨⟨hp1, hp2⟩, hp3⟩, hsum⟩ := h
  let p := (pTable.getD w.1 (0, 0, 0)).1
  let q := (pTable.getD w.2.1 (0, 0, 0)).1
  let r := (pTable.getD w.2.2 (0, 0, 0)).1
  have hmem : (p, q, r) ∈ {t : ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2} := by
    exact ⟨hsum, pTable_S w.1 hp1, pTable_S w.2.1 hp2, pTable_S w.2.2 hp3⟩
  have hfin : {t : ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2}.Finite := by
    refine ((Set.finite_Icc 0 (2 * n)).prod ((Set.finite_Icc 0 (2 * n)).prod (Set.finite_Icc 0 (2 * n)))).subset ?_
    rintro ⟨a1, a2, a3⟩ ⟨hs, _⟩
    simp only [Set.mem_prod, Set.mem_Icc]; dsimp only at hs ⊢
    refine ⟨⟨Nat.zero_le _, by omega⟩, ⟨Nat.zero_le _, by omega⟩, ⟨Nat.zero_le _, by omega⟩⟩
  exact (Set.ncard_pos hfin).mpr ⟨_, hmem⟩

private def wC_0 : List (ℕ × ℕ × ℕ) := [(0, 0, 0), (1, 0, 0), (2, 0, 0), (1, 1, 0), (2, 1, 0), (1, 2, 0), (2, 2, 0), (3, 0, 0), (4, 0, 0), (3, 1, 0), (4, 1, 0), (3, 2, 0), (4, 2, 0), (5, 0, 0), (6, 0, 0), (5, 1, 0)]
private theorem checkC_0 : checkBlk 9 wC_0 = true := by decide +kernel
private def wC_1 : List (ℕ × ℕ × ℕ) := [(6, 1, 0), (5, 2, 0), (6, 2, 0), (7, 0, 0), (5, 2, 1), (7, 1, 0), (4, 3, 0), (7, 2, 0), (4, 4, 0), (4, 3, 1), (0, 5, 0), (5, 3, 0), (6, 3, 0), (5, 4, 0), (6, 4, 0), (6, 3, 1)]
private theorem checkC_1 : checkBlk 25 wC_1 = true := by decide +kernel
private def wC_2 : List (ℕ × ℕ × ℕ) := [(5, 4, 1), (7, 3, 0), (4, 5, 0), (7, 4, 0), (4, 6, 0), (4, 5, 1), (8, 0, 0), (5, 5, 0), (8, 1, 0), (5, 6, 0), (8, 2, 0), (9, 0, 0), (5, 6, 1), (9, 1, 0), (4, 7, 0), (9, 2, 0)]
private theorem checkC_2 : checkBlk 41 wC_2 = true := by decide +kernel
private def wC_3 : List (ℕ × ℕ × ℕ) := [(9, 1, 1), (4, 7, 1), (9, 2, 1), (5, 7, 0), (8, 3, 0), (9, 2, 2), (8, 4, 0), (8, 3, 1), (7, 4, 3), (9, 3, 0), (8, 3, 2), (9, 4, 0), (9, 3, 1), (8, 1, 3), (10, 0, 0), (9, 3, 2)]
private theorem checkC_3 : checkBlk 57 wC_3 = true := by decide +kernel
private def wC_4 : List (ℕ × ℕ × ℕ) := [(10, 1, 0), (10, 0, 1), (10, 2, 0), (10, 1, 1), (10, 0, 2), (9, 5, 0), (10, 1, 2), (9, 6, 0), (9, 5, 1), (8, 3, 3), (9, 6, 1), (9, 5, 2), (10, 3, 0), (1, 8, 0), (10, 4, 0), (10, 3, 1)]
private theorem checkC_4 : checkBlk 73 wC_4 = true := by decide +kernel
private def wC_5 : List (ℕ × ℕ × ℕ) := [(1, 8, 1), (9, 7, 0), (10, 3, 2), (3, 8, 0), (4, 8, 0), (10, 1, 3), (0, 9, 0), (1, 9, 0), (10, 5, 0), (5, 8, 0), (10, 6, 0), (10, 5, 1), (5, 8, 1), (3, 9, 0), (4, 9, 0), (7, 8, 0)]
private theorem checkC_5 : checkBlk 89 wC_5 = true := by decide +kernel
private def wC_6 : List (ℕ × ℕ × ℕ) := [(3, 9, 1), (11, 0, 0), (12, 0, 0), (11, 1, 0), (12, 1, 0), (11, 2, 0), (12, 2, 0), (12, 1, 1), (11, 2, 1), (7, 9, 0), (12, 1, 2), (11, 2, 2), (7, 9, 1), (10, 5, 3), (5, 8, 3), (11, 3, 0)]
private theorem checkC_6 : checkBlk 105 wC_6 = true := by decide +kernel
private def wC_7 : List (ℕ × ℕ × ℕ) := [(12, 3, 0), (11, 4, 0), (12, 4, 0), (12, 3, 1), (11, 4, 1), (12, 4, 1), (12, 3, 2), (9, 8, 0), (12, 4, 2), (12, 1, 3), (9, 8, 1), (11, 5, 0), (12, 5, 0), (11, 6, 0), (12, 6, 0), (12, 5, 1)]
private theorem checkC_7 : checkBlk 121 wC_7 = true := by decide +kernel
private def wC_8 : List (ℕ × ℕ × ℕ) := [(11, 6, 1), (9, 9, 0), (12, 5, 2), (3, 10, 0), (4, 10, 0), (12, 3, 3), (13, 0, 0), (11, 7, 0), (13, 1, 0), (5, 10, 0), (13, 2, 0), (13, 1, 1), (5, 10, 1), (13, 2, 1), (13, 1, 2), (7, 10, 0)]
private theorem checkC_8 : checkBlk 137 wC_8 = true := by decide +kernel
private def wC_9 : List (ℕ × ℕ × ℕ) := [(13, 2, 2), (12, 5, 3), (7, 10, 1), (12, 6, 3), (13, 3, 0), (7, 10, 2), (13, 4, 0), (13, 3, 1), (14, 0, 0), (13, 4, 1), (14, 1, 0), (14, 0, 1), (14, 2, 0), (14, 1, 1), (14, 0, 2), (14, 2, 1)]
private theorem checkC_9 : checkBlk 153 wC_9 = true := by decide +kernel
private def wC_10 : List (ℕ × ℕ × ℕ) := [(13, 5, 0), (5, 10, 4), (13, 6, 0), (13, 5, 1), (7, 10, 3), (13, 6, 1), (14, 3, 0), (9, 10, 0), (14, 4, 0), (14, 3, 1), (9, 10, 1), (14, 4, 1), (13, 7, 0), (11, 8, 0), (12, 8, 0), (13, 7, 1)]
private theorem checkC_10 : checkBlk 169 wC_10 = true := by decide +kernel
private def wC_11 : List (ℕ × ℕ × ℕ) := [(11, 8, 1), (12, 8, 1), (14, 5, 0), (11, 8, 2), (14, 6, 0), (14, 5, 1), (7, 10, 5), (11, 9, 0), (12, 9, 0), (7, 10, 6), (10, 10, 0), (12, 9, 1), (15, 0, 0), (10, 10, 1), (15, 1, 0), (15, 0, 1)]
private theorem checkC_11 : checkBlk 185 wC_11 = true := by decide +kernel
private def wC_12 : List (ℕ × ℕ × ℕ) := [(15, 2, 0), (15, 1, 1), (0, 11, 0), (1, 11, 0), (2, 11, 0), (1, 12, 0), (2, 12, 0), (2, 11, 1), (1, 12, 1), (3, 11, 0), (15, 3, 0), (3, 12, 0), (15, 4, 0), (15, 3, 1), (3, 12, 1), (5, 11, 0)]
private theorem checkC_12 : checkBlk 201 wC_12 = true := by decide +kernel
private def wC_13 : List (ℕ × ℕ × ℕ) := [(6, 11, 0), (5, 12, 0), (13, 8, 0), (6, 11, 1), (5, 12, 1), (7, 11, 0), (15, 5, 0), (7, 12, 0), (15, 6, 0), (15, 5, 1), (7, 12, 1), (15, 6, 1), (13, 9, 0), (11, 10, 0), (12, 10, 0), (16, 0, 0)]
private theorem checkC_13 : checkBlk 217 wC_13 = true := by decide +kernel
private def wC_14 : List (ℕ × ℕ × ℕ) := [(11, 10, 1), (16, 1, 0), (15, 7, 0), (16, 2, 0), (14, 8, 0), (17, 0, 0), (18, 0, 0), (17, 1, 0), (18, 1, 0), (17, 2, 0), (18, 2, 0), (18, 1, 1), (17, 2, 1), (16, 3, 0), (14, 9, 0), (16, 4, 0)]
private theorem checkC_14 : checkBlk 233 wC_14 = true := by decide +kernel
private def wC_15 : List (ℕ × ℕ × ℕ) := [(16, 3, 1), (14, 9, 1), (16, 4, 1), (17, 3, 0), (18, 3, 0), (17, 4, 0), (18, 4, 0), (18, 3, 1), (17, 4, 1), (16, 5, 0), (18, 3, 2), (16, 6, 0), (16, 5, 1), (18, 1, 3), (16, 6, 1), (17, 5, 0)]
private theorem checkC_15 : checkBlk 249 wC_15 = true := by decide +kernel
private def wC_16 : List (ℕ × ℕ × ℕ) := [(18, 5, 0), (17, 6, 0), (18, 6, 0), (19, 0, 0), (17, 6, 1), (19, 1, 0), (19, 0, 1), (19, 2, 0), (15, 8, 0), (19, 0, 2), (19, 2, 1), (17, 7, 0), (18, 7, 0), (1, 13, 0), (2, 13, 0), (18, 7, 1)]
private theorem checkC_16 : checkBlk 265 wC_16 = true := by decide +kernel
private def wC_17 : List (ℕ × ℕ × ℕ) := [(1, 13, 1), (19, 3, 0), (15, 9, 0), (19, 4, 0), (14, 10, 0), (15, 9, 1), (19, 4, 1), (14, 10, 1), (15, 9, 2), (5, 13, 0), (6, 13, 0), (19, 0, 4), (5, 13, 1), (19, 5, 0), (18, 3, 6), (19, 6, 0)]
private theorem checkC_17 : checkBlk 281 wC_17 = true := by decide +kernel
private def wC_18 : List (ℕ × ℕ × ℕ) := [(19, 5, 1), (18, 7, 3), (19, 6, 1), (11, 11, 0), (12, 11, 0), (11, 12, 0), (12, 12, 0), (12, 11, 1), (11, 12, 1), (19, 7, 0), (12, 11, 2), (16, 8, 0), (19, 7, 1), (19, 0, 6), (16, 8, 1), (19, 7, 2)]
private theorem checkC_18 : checkBlk 297 wC_18 = true := by decide +kernel
private def wC_19 : List (ℕ × ℕ × ℕ) := [(0, 14, 0), (17, 8, 0), (18, 8, 0), (0, 14, 1), (17, 8, 1), (16, 9, 0), (0, 14, 2), (9, 13, 0), (15, 10, 0), (12, 11, 3), (9, 13, 1), (17, 9, 0), (18, 9, 0), (5, 14, 0), (6, 14, 0), (18, 9, 1)]
private theorem checkC_19 : checkBlk 313 wC_19 = true := by decide +kernel
private def wC_20 : List (ℕ × ℕ × ℕ) := [(5, 14, 1), (6, 14, 1), (18, 9, 2), (7, 14, 0), (6, 14, 2), (0, 14, 3), (7, 14, 1), (18, 8, 3), (13, 11, 0), (7, 14, 2), (13, 12, 0), (13, 11, 1), (9, 13, 3), (13, 12, 1), (13, 11, 2), (19, 8, 0)]
private theorem checkC_20 : checkBlk 329 wC_20 = true := by decide +kernel
private def wC_21 : List (ℕ × ℕ × ℕ) := [(13, 12, 2), (18, 9, 3), (19, 8, 1), (6, 14, 3), (18, 9, 4), (19, 8, 2), (8, 14, 0), (0, 14, 5), (7, 14, 3), (19, 9, 0), (14, 11, 0), (16, 10, 0), (14, 12, 0), (20, 0, 0), (16, 10, 1), (20, 1, 0)]
private theorem checkC_21 : checkBlk 345 wC_21 = true := by decide +kernel
private def wC_22 : List (ℕ × ℕ × ℕ) := [(20, 0, 1), (20, 2, 0), (18, 10, 0), (20, 0, 2), (20, 2, 1), (18, 10, 1), (18, 9, 6), (20, 2, 2), (18, 10, 2), (0, 14, 7), (21, 0, 0), (20, 3, 0), (21, 1, 0), (20, 4, 0), (21, 2, 0), (21, 1, 1)]
private theorem checkC_22 : checkBlk 361 wC_22 = true := by decide +kernel
private def wC_23 : List (ℕ × ℕ × ℕ) := [(20, 4, 1), (21, 2, 1), (21, 1, 2), (20, 4, 2), (21, 2, 2), (20, 0, 4), (20, 2, 3), (20, 5, 0), (21, 3, 0), (20, 6, 0), (21, 4, 0), (21, 3, 1), (20, 6, 1), (21, 4, 1), (15, 11, 0), (19, 10, 0)]
private theorem checkC_23 : checkBlk 377 wC_23 = true := by decide +kernel
private def wC_24 : List (ℕ × ℕ × ℕ) := [(15, 12, 0), (15, 11, 1), (19, 10, 1), (20, 7, 0), (21, 5, 0), (5, 15, 0), (21, 6, 0), (21, 5, 1), (5, 15, 1), (21, 6, 1), (21, 5, 2), (7, 15, 0), (21, 6, 2), (21, 3, 3), (7, 15, 1), (21, 4, 3)]
private theorem checkC_24 : checkBlk 393 wC_24 = true := by decide +kernel
private def wC_25 : List (ℕ × ℕ × ℕ) := [(21, 7, 0), (11, 14, 0), (13, 13, 0), (21, 7, 1), (22, 0, 0), (13, 13, 1), (22, 1, 0), (22, 0, 1), (22, 2, 0), (22, 1, 1), (22, 0, 2), (22, 2, 1), (22, 1, 2), (5, 15, 4), (8, 15, 0), (21, 3, 5)]
private theorem checkC_25 : checkBlk 409 wC_25 = true := by decide +kernel
private def wC_26 : List (ℕ × ℕ × ℕ) := [(7, 15, 3), (16, 11, 0), (22, 3, 0), (16, 12, 0), (22, 4, 0), (22, 3, 1), (16, 12, 1), (17, 11, 0), (18, 11, 0), (20, 8, 0), (18, 12, 0), (18, 11, 1), (23, 0, 0), (18, 12, 1), (23, 1, 0), (23, 0, 1)]
private theorem checkC_26 : checkBlk 425 wC_26 = true := by decide +kernel
private def wC_27 : List (ℕ × ℕ × ℕ) := [(23, 2, 0), (23, 1, 1), (23, 0, 2), (20, 9, 0), (23, 1, 2), (7, 15, 6), (21, 8, 0), (24, 0, 0), (16, 12, 3), (24, 1, 0), (23, 3, 0), (24, 2, 0), (23, 4, 0), (23, 3, 1), (0, 16, 0), (1, 16, 0)]
private theorem checkC_27 : checkBlk 441 wC_27 = true := by decide +kernel
private def wC_28 : List (ℕ × ℕ × ℕ) := [(21, 9, 0), (0, 16, 1), (1, 16, 1), (21, 9, 1), (0, 16, 2), (24, 3, 0), (23, 5, 0), (24, 4, 0), (23, 6, 0), (23, 5, 1), (25, 0, 0), (5, 16, 0), (25, 1, 0), (1, 18, 0), (25, 2, 0), (26, 0, 0)]
private theorem checkC_28 : checkBlk 457 wC_28 = true := by decide +kernel
private def wC_29 : List (ℕ × ℕ × ℕ) := [(1, 18, 1), (26, 1, 0), (23, 7, 0), (26, 2, 0), (4, 18, 0), (23, 7, 1), (26, 2, 1), (5, 17, 0), (25, 3, 0), (20, 10, 0), (25, 4, 0), (25, 3, 1), (20, 10, 1), (26, 3, 0), (25, 3, 2), (26, 4, 0)]
private theorem checkC_29 : checkBlk 473 wC_29 = true := by decide +kernel
private def wC_30 : List (ℕ × ℕ × ℕ) := [(22, 8, 0), (25, 1, 3), (27, 0, 0), (22, 8, 1), (27, 1, 0), (27, 0, 1), (27, 2, 0), (27, 1, 1), (27, 0, 2), (26, 5, 0), (22, 9, 0), (26, 6, 0), (15, 14, 0), (22, 9, 1), (28, 0, 0), (15, 14, 1)]
private theorem checkC_30 : checkBlk 489 wC_30 = true := by decide +kernel
private def wC_31 : List (ℕ × ℕ × ℕ) := [(28, 1, 0), (17, 13, 0), (28, 2, 0), (28, 1, 1), (17, 13, 1), (26, 7, 0), (28, 1, 2), (9, 18, 0), (23, 8, 0), (27, 1, 3), (9, 18, 1), (23, 8, 1), (28, 3, 0), (9, 18, 2), (28, 4, 0), (28, 3, 1)]
private theorem checkC_31 : checkBlk 505 wC_31 = true := by decide +kernel
private def wC_32 : List (ℕ × ℕ × ℕ) := [(26, 6, 3), (28, 4, 1), (23, 9, 0), (24, 8, 0), (28, 4, 2), (23, 9, 1), (0, 19, 0), (1, 19, 0), (28, 5, 0), (0, 19, 1), (28, 6, 0), (28, 5, 1), (0, 19, 2), (24, 9, 0), (4, 19, 0), (19, 13, 0)]
private theorem checkC_32 : checkBlk 521 wC_32 = true := by decide +kernel
private def wC_33 : List (ℕ × ℕ × ℕ) := [(22, 10, 0), (4, 19, 1), (19, 13, 1), (5, 19, 0), (28, 7, 0), (17, 14, 0), (25, 8, 0), (28, 7, 1), (17, 14, 1), (7, 19, 0), (28, 7, 2), (26, 8, 0), (7, 19, 1), (28, 5, 3), (26, 8, 1), (20, 11, 0)]
private theorem checkC_33 : checkBlk 537 wC_33 = true := by decide +kernel
private def wC_34 : List (ℕ × ℕ × ℕ) := [(25, 9, 0), (20, 12, 0), (20, 11, 1), (25, 9, 1), (20, 12, 1), (26, 9, 0), (25, 9, 2), (20, 12, 2), (23, 10, 0), (28, 7, 3), (17, 14, 3), (11, 17, 0), (21, 11, 0), (11, 18, 0), (27, 8, 0), (21, 11, 1)]
private theorem checkC_34 : checkBlk 553 wC_34 = true := by decide +kernel
private def wC_35 : List (ℕ × ℕ × ℕ) := [(11, 18, 1), (9, 19, 0), (21, 11, 2), (24, 10, 0), (15, 15, 0), (25, 9, 3), (24, 10, 1), (15, 15, 1), (27, 9, 0), (24, 10, 2), (28, 8, 0), (27, 9, 1), (17, 14, 5), (28, 8, 1), (27, 9, 2), (17, 14, 6)]
private theorem checkC_35 : checkBlk 569 wC_35 = true := by decide +kernel
private def wC_36 : List (ℕ × ℕ × ℕ) := [(28, 8, 2), (21, 11, 3), (11, 18, 3), (27, 8, 3), (28, 9, 0), (11, 18, 4), (25, 10, 0), (28, 9, 1), (24, 10, 3), (25, 10, 1), (28, 9, 2), (26, 10, 0), (25, 10, 2), (27, 9, 3), (26, 10, 1), (28, 8, 3)]
private theorem checkC_36 : checkBlk 585 wC_36 = true := by decide +kernel
private def wC_37 : List (ℕ × ℕ × ℕ) := [(13, 17, 0), (26, 10, 2), (13, 18, 0), (13, 17, 1), (11, 18, 5), (13, 18, 1), (22, 11, 0), (16, 15, 0), (22, 12, 0), (22, 11, 1), (16, 15, 1), (22, 12, 1), (22, 11, 2), (17, 15, 0), (27, 10, 0), (29, 0, 0)]
private theorem checkC_37 : checkBlk 601 wC_37 = true := by decide +kernel
private def wC_38 : List (ℕ × ℕ × ℕ) := [(17, 15, 1), (29, 1, 0), (14, 17, 0), (29, 2, 0), (14, 18, 0), (14, 17, 1), (30, 0, 0), (11, 19, 0), (30, 1, 0), (20, 13, 0), (30, 2, 0), (30, 1, 1), (20, 13, 1), (29, 3, 0), (23, 11, 0), (29, 4, 0)]
private theorem checkC_38 : checkBlk 617 wC_38 = true := by decide +kernel
private def wC_39 : List (ℕ × ℕ × ℕ) := [(23, 12, 0), (23, 11, 1), (29, 4, 1), (23, 12, 1), (30, 3, 0), (29, 4, 2), (30, 4, 0), (30, 3, 1), (29, 2, 3), (29, 5, 0), (15, 16, 0), (29, 6, 0), (29, 5, 1), (15, 16, 1), (29, 6, 1), (29, 5, 2)]
private theorem checkC_39 : checkBlk 633 wC_39 = true := by decide +kernel
private def wC_40 : List (ℕ × ℕ × ℕ) := [(30, 5, 0), (29, 6, 2), (30, 6, 0), (31, 0, 0), (29, 4, 3), (31, 1, 0), (15, 17, 0), (31, 2, 0), (15, 18, 0), (32, 0, 0), (31, 2, 1), (32, 1, 0), (30, 7, 0), (32, 2, 0), (25, 12, 0), (30, 7, 1)]
private theorem checkC_40 : checkBlk 649 wC_40 = true := by decide +kernel
private def wC_41 : List (ℕ × ℕ × ℕ) := [(32, 2, 1), (31, 3, 0), (30, 7, 2), (31, 4, 0), (31, 3, 1), (30, 5, 3), (31, 4, 1), (32, 3, 0), (31, 0, 3), (32, 4, 0), (21, 14, 0), (15, 17, 3), (32, 4, 1), (31, 5, 0), (14, 19, 0), (31, 6, 0)]
private theorem checkC_41 : checkBlk 665 wC_41 = true := by decide +kernel
private def wC_42 : List (ℕ × ℕ × ℕ) := [(22, 13, 0), (14, 19, 1), (31, 6, 1), (32, 5, 0), (27, 11, 0), (32, 6, 0), (27, 12, 0), (27, 11, 1), (32, 6, 1), (31, 7, 0), (27, 11, 2), (29, 8, 0), (31, 7, 1), (15, 17, 5), (29, 8, 1), (32, 7, 0)]
private theorem checkC_42 : checkBlk 681 wC_42 = true := by decide +kernel
private def wC_43 : List (ℕ × ℕ × ℕ) := [(28, 11, 0), (17, 18, 0), (30, 8, 0), (28, 11, 1), (17, 18, 1), (29, 9, 0), (28, 11, 2), (17, 18, 2), (23, 13, 0), (27, 11, 3), (0, 20, 0), (1, 20, 0), (30, 9, 0), (0, 20, 1), (1, 20, 1), (33, 0, 0)]
private theorem checkC_43 : checkBlk 697 wC_43 = true := by decide +kernel
private def wC_44 : List (ℕ × ℕ × ℕ) := [(0, 20, 2), (33, 1, 0), (15, 19, 0), (33, 2, 0), (22, 14, 0), (15, 19, 1), (33, 2, 1), (5, 20, 0), (6, 20, 0), (33, 2, 2), (5, 20, 1), (6, 20, 1), (32, 6, 5), (33, 3, 0), (6, 20, 2), (33, 4, 0)]
private theorem checkC_44 : checkBlk 713 wC_44 = true := by decide +kernel
private def wC_45 : List (ℕ × ℕ × ℕ) := [(33, 3, 1), (30, 9, 3), (33, 4, 1), (33, 3, 2), (0, 21, 0), (32, 8, 0), (25, 13, 0), (0, 21, 1), (32, 8, 1), (33, 5, 0), (0, 21, 2), (33, 6, 0), (23, 14, 0), (6, 20, 3), (34, 0, 0), (32, 9, 0)]
private theorem checkC_45 : checkBlk 729 wC_45 = true := by decide +kernel
private def wC_46 : List (ℕ × ℕ × ℕ) := [(34, 1, 0), (5, 21, 0), (34, 2, 0), (35, 0, 0), (36, 0, 0), (35, 1, 0), (36, 1, 0), (35, 2, 0), (36, 2, 0), (36, 1, 1), (35, 2, 1), (17, 19, 0), (34, 3, 0), (35, 2, 2), (34, 4, 0), (34, 3, 1)]
private theorem checkC_46 : checkBlk 745 wC_46 = true := by decide +kernel
private def wC_47 : List (ℕ × ℕ × ℕ) := [(33, 6, 3), (35, 3, 0), (36, 3, 0), (35, 4, 0), (36, 4, 0), (36, 3, 1), (35, 4, 1), (36, 4, 1), (34, 5, 0), (35, 4, 2), (34, 6, 0), (34, 5, 1), (35, 2, 3), (35, 5, 0), (36, 5, 0), (35, 6, 0)]
private theorem checkC_47 : checkBlk 761 wC_47 = true := by decide +kernel
private def wC_48 : List (ℕ × ℕ × ℕ) := [(36, 6, 0), (36, 5, 1), (35, 6, 1), (36, 6, 1), (34, 7, 0), (32, 10, 0), (36, 6, 2), (34, 7, 1), (32, 10, 1), (35, 7, 0), (36, 7, 0), (33, 8, 0), (22, 15, 0), (36, 7, 1), (37, 0, 0), (22, 15, 1)]
private theorem checkC_48 : checkBlk 777 wC_48 = true := by decide +kernel
private def wC_49 : List (ℕ × ℕ × ℕ) := [(37, 1, 0), (37, 0, 1), (37, 2, 0), (37, 1, 1), (37, 0, 2), (33, 9, 0), (37, 1, 2), (35, 6, 4), (33, 9, 1), (34, 7, 3), (32, 10, 3), (20, 16, 0), (37, 3, 0), (32, 10, 4), (37, 4, 0), (37, 3, 1)]
private theorem checkC_49 : checkBlk 793 wC_49 = true := by decide +kernel
private def wC_50 : List (ℕ × ℕ × ℕ) := [(33, 8, 3), (29, 11, 0), (37, 3, 2), (29, 12, 0), (23, 15, 0), (37, 1, 3), (29, 12, 1), (20, 17, 0), (37, 5, 0), (20, 18, 0), (37, 6, 0), (37, 5, 1), (20, 18, 1), (37, 6, 1), (37, 5, 2), (35, 8, 0)]
private theorem checkC_50 : checkBlk 809 wC_50 = true := by decide +kernel
private def wC_51 : List (ℕ × ℕ × ℕ) := [(36, 8, 0), (37, 3, 3), (35, 8, 1), (36, 8, 1), (37, 7, 0), (11, 21, 0), (21, 18, 0), (37, 7, 1), (11, 21, 1), (35, 9, 0), (36, 9, 0), (33, 10, 0), (35, 9, 1), (36, 9, 1), (33, 10, 1), (35, 9, 2)]
private theorem checkC_51 : checkBlk 825 wC_51 = true := by decide +kernel
private def wC_52 : List (ℕ × ℕ × ℕ) := [(13, 20, 0), (33, 10, 2), (25, 15, 0), (13, 20, 1), (35, 8, 3), (31, 11, 0), (13, 20, 2), (31, 12, 0), (31, 11, 1), (37, 7, 3), (31, 12, 1), (32, 11, 0), (37, 7, 4), (32, 12, 0), (8, 22, 0), (36, 9, 3)]
private theorem checkC_52 : checkBlk 841 wC_52 = true := by decide +kernel
private def wC_53 : List (ℕ × ℕ × ℕ) := [(32, 12, 1), (8, 22, 1), (22, 16, 0), (9, 22, 0), (8, 22, 2), (22, 16, 1), (9, 22, 1), (25, 15, 3), (0, 23, 0), (1, 23, 0), (37, 8, 0), (38, 0, 0), (1, 23, 1), (38, 1, 0), (22, 17, 0), (38, 2, 0)]
private theorem checkC_53 : checkBlk 857 wC_53 = true := by decide +kernel
private def wC_54 : List (ℕ × ℕ × ℕ) := [(36, 10, 0), (22, 17, 1), (38, 2, 1), (20, 19, 0), (37, 9, 0), (5, 23, 0), (28, 15, 0), (37, 9, 1), (5, 23, 1), (38, 3, 0), (23, 16, 0), (38, 4, 0), (14, 21, 0), (23, 16, 1), (0, 24, 0), (1, 24, 0)]
private theorem checkC_54 : checkBlk 873 wC_54 = true := by decide +kernel
private def wC_55 : List (ℕ × ℕ × ℕ) := [(21, 19, 0), (0, 24, 1), (30, 13, 0), (21, 19, 1), (0, 24, 2), (38, 5, 0), (23, 17, 0), (38, 6, 0), (23, 18, 0), (23, 17, 1), (38, 6, 1), (5, 24, 0), (6, 24, 0), (38, 6, 2), (8, 23, 0), (6, 24, 1)]
private theorem checkC_55 : checkBlk 889 wC_55 = true := by decide +kernel
private def wC_56 : List (ℕ × ℕ × ℕ) := [(38, 4, 3), (38, 7, 0), (6, 24, 2), (33, 12, 0), (38, 7, 1), (21, 19, 3), (33, 12, 1), (38, 7, 2), (25, 16, 0), (11, 22, 0), (37, 10, 0), (25, 16, 1), (11, 22, 1), (26, 16, 0), (25, 16, 2), (31, 13, 0)]
private theorem checkC_56 : checkBlk 905 wC_56 = true := by decide +kernel
private def wC_57 : List (ℕ × ℕ × ℕ) := [(15, 21, 0), (6, 24, 3), (31, 13, 1), (15, 21, 1), (25, 17, 0), (32, 13, 0), (30, 14, 0), (25, 17, 1), (32, 13, 1), (26, 17, 0), (22, 19, 0), (26, 18, 0), (4, 25, 0), (22, 19, 1), (0, 26, 0), (17, 20, 0)]
private theorem checkC_57 : checkBlk 921 wC_57 = true := by decide +kernel
private def wC_58 : List (ℕ × ℕ × ℕ) := [(34, 11, 0), (5, 25, 0), (34, 12, 0), (34, 11, 1), (5, 25, 1), (35, 11, 0), (36, 11, 0), (38, 8, 0), (36, 12, 0), (36, 11, 1), (38, 8, 1), (5, 26, 0), (28, 16, 0), (38, 8, 2), (27, 18, 0), (39, 0, 0)]
private theorem checkC_58 : checkBlk 937 wC_58 = true := by decide +kernel
private def wC_59 : List (ℕ × ℕ × ℕ) := [(26, 18, 3), (39, 1, 0), (23, 19, 0), (39, 2, 0), (39, 1, 1), (23, 19, 1), (39, 2, 1), (39, 1, 2), (28, 17, 0), (32, 14, 0), (28, 18, 0), (28, 17, 1), (32, 14, 1), (39, 3, 0), (28, 17, 2), (39, 4, 0)]
private theorem checkC_59 : checkBlk 953 wC_59 = true := by decide +kernel
private def wC_60 : List (ℕ × ℕ × ℕ) := [(14, 22, 0), (28, 16, 3), (39, 4, 1), (14, 22, 1), (8, 26, 0), (1, 27, 0), (2, 27, 0), (8, 26, 1), (1, 27, 1), (39, 5, 0), (8, 26, 2), (39, 6, 0), (4, 27, 0), (28, 17, 3), (40, 0, 0), (11, 24, 0)]
private theorem checkC_60 : checkBlk 969 wC_60 = true := by decide +kernel
private def wC_61 : List (ℕ × ℕ × ℕ) := [(40, 1, 0), (5, 27, 0), (40, 2, 0), (40, 1, 1), (5, 27, 1), (39, 7, 0), (40, 1, 2), (38, 10, 0), (39, 7, 1), (8, 26, 3), (38, 10, 1), (39, 7, 2), (40, 3, 0), (1, 28, 0), (40, 4, 0), (40, 3, 1)]
private theorem checkC_61 : checkBlk 985 wC_61 = true := by decide +kernel
private def wC_62 : List (ℕ × ℕ × ℕ) := [(1, 28, 1), (40, 4, 1), (40, 3, 2), (3, 28, 0), (15, 22, 0), (40, 1, 3), (41, 0, 0), (15, 22, 1), (41, 1, 0), (5, 28, 0), (41, 2, 0), (41, 1, 1), (5, 28, 1), (41, 2, 1), (41, 1, 2), (35, 13, 0)]
private theorem checkC_62 : checkBlk 1001 wC_62 = true := by decide +kernel
private def wC_63 : List (ℕ × ℕ × ℕ) := [(36, 13, 0), (40, 3, 3), (35, 13, 1), (36, 13, 1), (41, 3, 0), (11, 25, 0), (41, 4, 0), (41, 3, 1), (11, 25, 1), (41, 4, 1), (41, 3, 2), (39, 8, 0), (41, 4, 2), (41, 1, 3), (39, 8, 1), (11, 26, 0)]
private theorem checkC_63 : checkBlk 1017 wC_63 = true := by decide +kernel
private def wC_64 : List (ℕ × ℕ × ℕ) := [(41, 5, 0), (32, 15, 0), (41, 6, 0), (41, 5, 1), (32, 15, 1), (39, 9, 0), (14, 24, 0), (16, 22, 0), (39, 9, 1), (14, 24, 1), (16, 22, 1), (39, 9, 2), (41, 7, 0), (17, 22, 0), (34, 14, 0), (41, 7, 1)]
private theorem checkC_64 : checkBlk 1033 wC_64 = true := by decide +kernel
private def wC_65 : List (ℕ × ℕ × ℕ) := [(17, 22, 1), (34, 14, 1), (41, 7, 2), (35, 14, 0), (36, 14, 0), (41, 5, 3), (35, 14, 1), (20, 20, 0), (41, 5, 4), (35, 14, 2), (40, 8, 0), (14, 24, 3), (16, 22, 3), (38, 11, 0), (14, 24, 4), (38, 12, 0)]
private theorem checkC_65 : checkBlk 1049 wC_65 = true := by decide +kernel
private def wC_66 : List (ℕ × ℕ × ℕ) := [(38, 11, 1), (41, 7, 3), (38, 12, 1), (38, 11, 2), (40, 9, 0), (11, 27, 0), (12, 27, 0), (42, 0, 0), (11, 27, 1), (42, 1, 0), (15, 24, 0), (42, 2, 0), (14, 25, 0), (15, 24, 1), (42, 2, 1), (14, 25, 1)]
private theorem checkC_66 : checkBlk 1065 wC_66 = true := by decide +kernel
private def wC_67 : List (ℕ × ℕ × ℕ) := [(30, 17, 0), (20, 21, 0), (41, 8, 0), (30, 17, 1), (20, 21, 1), (42, 3, 0), (14, 26, 0), (42, 4, 0), (42, 3, 1), (14, 26, 1), (42, 4, 1), (42, 3, 2), (41, 9, 0), (17, 23, 0), (37, 14, 0), (41, 9, 1)]
private theorem checkC_67 : checkBlk 1081 wC_67 = true := by decide +kernel
private def wC_68 : List (ℕ × ℕ × ℕ) := [(17, 23, 1), (42, 5, 0), (41, 9, 2), (42, 6, 0), (42, 5, 1), (30, 17, 3), (42, 6, 1), (32, 16, 0), (30, 17, 4), (42, 6, 2), (40, 10, 0), (14, 26, 3), (42, 4, 3), (42, 7, 0), (22, 20, 0), (31, 18, 0)]
private theorem checkC_68 : checkBlk 1097 wC_68 = true := by decide +kernel
private def wC_69 : List (ℕ × ℕ × ℕ) := [(15, 25, 0), (22, 20, 1), (31, 18, 1), (32, 17, 0), (18, 24, 0), (32, 18, 0), (34, 15, 0), (18, 24, 1), (32, 18, 1), (34, 15, 1), (15, 26, 0), (35, 15, 0), (36, 15, 0), (15, 26, 1), (35, 15, 1), (36, 15, 1)]
private theorem checkC_69 : checkBlk 1113 wC_69 = true := by decide +kernel
private def wC_70 : List (ℕ × ℕ × ℕ) := [(15, 26, 2), (35, 15, 2), (41, 10, 0), (22, 20, 3), (31, 18, 3), (29, 19, 0), (23, 20, 0), (38, 13, 0), (22, 21, 0), (23, 20, 1), (38, 13, 1), (22, 21, 1), (30, 19, 0), (38, 13, 2), (22, 21, 2), (30, 19, 1)]
private theorem checkC_70 : checkBlk 1129 wC_70 = true := by decide +kernel
private def wC_71 : List (ℕ × ℕ × ℕ) := [(35, 15, 3), (39, 11, 0), (30, 19, 2), (42, 8, 0), (14, 28, 0), (22, 20, 5), (42, 8, 1), (14, 28, 1), (22, 20, 6), (17, 25, 0), (18, 25, 0), (23, 20, 3), (17, 25, 1), (42, 9, 0), (23, 20, 4), (17, 25, 2)]
private theorem checkC_71 : checkBlk 1145 wC_71 = true := by decide +kernel
private def wC_72 : List (ℕ × ℕ × ℕ) := [(23, 21, 0), (30, 19, 3), (35, 15, 5), (17, 26, 0), (25, 20, 0), (20, 22, 0), (37, 15, 0), (25, 20, 1), (20, 22, 1), (33, 17, 0), (25, 20, 2), (38, 14, 0), (33, 17, 1), (23, 20, 5), (38, 14, 1), (32, 19, 0)]
private theorem checkC_72 : checkBlk 1161 wC_72 = true := by decide +kernel
private def wC_73 : List (ℕ × ℕ × ℕ) := [(40, 11, 0), (38, 14, 2), (40, 12, 0), (40, 11, 1), (35, 15, 7), (40, 12, 1), (40, 11, 2), (19, 25, 0), (15, 28, 0), (25, 20, 3), (19, 25, 1), (15, 28, 1), (34, 16, 0), (19, 25, 2), (25, 21, 0), (34, 16, 1)]
private theorem checkC_73 : checkBlk 1177 wC_73 = true := by decide +kernel
private def wC_74 : List (ℕ × ℕ × ℕ) := [(38, 14, 3), (35, 16, 0), (36, 16, 0), (42, 10, 0), (35, 16, 1), (36, 16, 1), (42, 10, 1), (35, 16, 2), (41, 11, 0), (17, 27, 0), (41, 12, 0), (43, 0, 0), (17, 27, 1), (43, 1, 0), (36, 17, 0), (43, 2, 0)]
private theorem checkC_74 : checkBlk 1193 wC_74 = true := by decide +kernel
private def wC_75 : List (ℕ × ℕ × ℕ) := [(36, 18, 0), (36, 17, 1), (43, 2, 1), (36, 18, 1), (36, 17, 2), (20, 23, 0), (27, 21, 0), (36, 16, 3), (20, 23, 1), (43, 3, 0), (36, 16, 4), (43, 4, 0), (22, 22, 0), (41, 11, 3), (0, 29, 0), (1, 29, 0)]
private theorem checkC_75 : checkBlk 1209 wC_75 = true := by decide +kernel
private def wC_76 : List (ℕ × ℕ × ℕ) := [(2, 29, 0), (17, 28, 0), (28, 21, 0), (44, 0, 0), (17, 28, 1), (44, 1, 0), (4, 29, 0), (44, 2, 0), (44, 1, 1), (4, 29, 1), (44, 2, 1), (20, 24, 0), (37, 16, 0), (1, 30, 0), (2, 30, 0), (37, 16, 1)]
private theorem checkC_76 : checkBlk 1225 wC_76 = true := by decide +kernel
private def wC_77 : List (ℕ × ℕ × ℕ) := [(1, 30, 1), (44, 3, 0), (37, 16, 2), (44, 4, 0), (23, 22, 0), (2, 29, 3), (44, 4, 1), (23, 22, 1), (37, 17, 0), (5, 30, 0), (40, 13, 0), (37, 17, 1), (5, 30, 1), (44, 5, 0), (37, 17, 2), (44, 6, 0)]
private theorem checkC_77 : checkBlk 1241 wC_77 = true := by decide +kernel
private def wC_78 : List (ℕ × ℕ × ℕ) := [(44, 5, 1), (37, 16, 3), (44, 6, 1), (44, 5, 2), (34, 19, 0), (44, 6, 2), (44, 3, 3), (34, 19, 1), (44, 4, 3), (44, 7, 0), (36, 19, 0), (42, 12, 0), (22, 23, 0), (36, 19, 1), (42, 12, 1), (22, 23, 1)]
private theorem checkC_78 : checkBlk 1257 wC_78 = true := by decide +kernel
private def wC_79 : List (ℕ × ℕ × ℕ) := [(36, 19, 2), (20, 25, 0), (41, 13, 0), (37, 16, 5), (20, 25, 1), (41, 13, 1), (37, 16, 6), (43, 8, 0), (41, 13, 2), (45, 0, 0), (46, 0, 0), (45, 1, 0), (46, 1, 0), (45, 2, 0), (46, 2, 0), (46, 1, 1)]
private theorem checkC_79 : checkBlk 1273 wC_79 = true := by decide +kernel
private def wC_80 : List (ℕ × ℕ × ℕ) := [(45, 2, 1), (43, 9, 0), (22, 24, 0), (45, 2, 2), (23, 23, 0), (22, 24, 1), (0, 31, 0), (45, 3, 0), (46, 3, 0), (45, 4, 0), (46, 4, 0), (46, 3, 1), (45, 4, 1), (3, 31, 0), (4, 31, 0), (44, 8, 0)]
private theorem checkC_80 : checkBlk 1289 wC_80 = true := by decide +kernel
private def wC_81 : List (ℕ × ℕ × ℕ) := [(3, 31, 1), (4, 31, 1), (0, 32, 0), (45, 5, 0), (46, 5, 0), (45, 6, 0), (46, 6, 0), (46, 5, 1), (45, 6, 1), (44, 9, 0), (23, 24, 0), (45, 6, 2), (44, 9, 1), (23, 24, 1), (45, 4, 3), (45, 7, 0)]
private theorem checkC_81 : checkBlk 1305 wC_81 = true := by decide +kernel
private def wC_82 : List (ℕ × ℕ × ℕ) := [(46, 7, 0), (20, 27, 0), (25, 23, 0), (46, 7, 1), (20, 27, 1), (38, 17, 0), (46, 7, 2), (43, 10, 0), (22, 25, 0), (46, 5, 3), (43, 10, 1), (22, 25, 1), (8, 31, 0), (11, 30, 0), (21, 27, 0), (8, 31, 1)]
private theorem checkC_82 : checkBlk 1321 wC_82 = true := by decide +kernel
private def wC_83 : List (ℕ × ℕ × ℕ) := [(11, 30, 1), (9, 31, 0), (22, 26, 0), (42, 13, 0), (9, 31, 1), (22, 26, 1), (42, 13, 1), (9, 31, 2), (25, 24, 0), (20, 28, 0), (30, 21, 0), (25, 24, 1), (20, 28, 1), (31, 20, 0), (25, 24, 2), (44, 10, 0)]
private theorem checkC_83 : checkBlk 1337 wC_83 = true := by decide +kernel
private def wC_84 : List (ℕ × ℕ × ℕ) := [(23, 25, 0), (8, 31, 3), (44, 10, 1), (32, 20, 0), (13, 29, 0), (45, 8, 0), (46, 8, 0), (13, 29, 1), (45, 8, 1), (46, 8, 1), (23, 26, 0), (24, 25, 0), (46, 8, 2), (23, 26, 1), (24, 25, 1), (45, 9, 0)]
private theorem checkC_84 : checkBlk 1353 wC_84 = true := by decide +kernel
private def wC_85 : List (ℕ × ℕ × ℕ) := [(46, 9, 0), (24, 25, 2), (13, 30, 0), (47, 0, 0), (44, 10, 3), (47, 1, 0), (14, 29, 0), (47, 2, 0), (22, 27, 0), (14, 29, 1), (47, 2, 1), (22, 27, 1), (28, 24, 0), (32, 21, 0), (41, 15, 0), (48, 0, 0)]
private theorem checkC_85 : checkBlk 1369 wC_85 = true := by decide +kernel
private def wC_86 : List (ℕ × ℕ × ℕ) := [(32, 21, 1), (48, 1, 0), (48, 0, 1), (48, 2, 0), (14, 30, 0), (48, 0, 2), (48, 2, 1), (11, 31, 0), (25, 26, 0), (48, 2, 2), (11, 31, 1), (25, 26, 1), (47, 2, 3), (48, 3, 0), (25, 26, 2), (48, 4, 0)]
private theorem checkC_86 : checkBlk 1385 wC_86 = true := by decide +kernel
private def wC_87 : List (ℕ × ℕ × ℕ) := [(23, 27, 0), (28, 24, 3), (48, 4, 1), (11, 32, 0), (12, 32, 0), (45, 10, 0), (46, 10, 0), (12, 32, 1), (45, 10, 1), (48, 5, 0), (15, 29, 0), (48, 6, 0), (48, 5, 1), (15, 29, 1), (0, 33, 0), (1, 33, 0)]
private theorem checkC_87 : checkBlk 1401 wC_87 = true := by decide +kernel
private def wC_88 : List (ℕ × ℕ × ℕ) := [(27, 26, 0), (0, 33, 1), (28, 25, 0), (27, 26, 1), (0, 33, 2), (48, 7, 0), (4, 33, 0), (44, 12, 0), (23, 28, 0), (4, 33, 1), (44, 12, 1), (5, 33, 0), (40, 16, 0), (44, 12, 2), (30, 22, 0), (40, 16, 1)]
private theorem checkC_88 : checkBlk 1417 wC_88 = true := by decide +kernel
private def wC_89 : List (ℕ × ℕ × ℕ) := [(48, 6, 3), (7, 33, 0), (40, 16, 2), (33, 21, 0), (7, 33, 1), (49, 0, 0), (33, 21, 1), (49, 1, 0), (40, 17, 0), (49, 2, 0), (40, 18, 0), (40, 17, 1), (49, 2, 1), (35, 20, 0), (36, 20, 0), (47, 8, 0)]
private theorem checkC_89 : checkBlk 1433 wC_89 = true := by decide +kernel
private def wC_90 : List (ℕ × ℕ × ℕ) := [(35, 20, 1), (36, 20, 1), (47, 8, 1), (49, 3, 0), (41, 16, 0), (49, 4, 0), (27, 27, 0), (41, 16, 1), (49, 4, 1), (47, 9, 0), (14, 32, 0), (48, 8, 0), (47, 9, 1), (14, 32, 1), (48, 8, 1), (49, 5, 0)]
private theorem checkC_90 : checkBlk 1449 wC_90 = true := by decide +kernel
private def wC_91 : List (ℕ × ℕ × ℕ) := [(41, 17, 0), (49, 6, 0), (41, 18, 0), (41, 17, 1), (49, 6, 1), (48, 9, 0), (41, 17, 2), (43, 13, 0), (36, 21, 0), (41, 16, 3), (43, 13, 1), (49, 7, 0), (46, 11, 0), (45, 12, 0), (46, 12, 0), (46, 11, 1)]
private theorem checkC_91 : checkBlk 1465 wC_91 = true := by decide +kernel
private def wC_92 : List (ℕ × ℕ × ℕ) := [(45, 12, 1), (19, 29, 0), (15, 31, 0), (3, 34, 0), (4, 34, 0), (15, 31, 1), (0, 35, 0), (1, 35, 0), (37, 20, 0), (5, 34, 0), (28, 28, 0), (50, 0, 0), (5, 34, 1), (50, 1, 0), (15, 32, 0), (50, 2, 0)]
private theorem checkC_92 : checkBlk 1481 wC_92 = true := by decide +kernel
private def wC_93 : List (ℕ × ℕ × ℕ) := [(4, 36, 0), (15, 32, 1), (50, 2, 1), (5, 35, 0), (40, 19, 0), (5, 36, 0), (6, 36, 0), (40, 19, 1), (5, 36, 1), (50, 3, 0), (40, 19, 2), (50, 4, 0), (50, 3, 1), (37, 20, 3), (50, 4, 1), (11, 33, 0)]
private theorem checkC_93 : checkBlk 1497 wC_93 = true := by decide +kernel
private def wC_94 : List (ℕ × ℕ × ℕ) := [(12, 33, 0), (49, 8, 0), (37, 21, 0), (12, 33, 1), (49, 8, 1), (50, 5, 0), (12, 33, 2), (50, 6, 0), (50, 5, 1), (40, 19, 3), (50, 6, 1), (49, 9, 0), (41, 19, 0), (50, 6, 2), (8, 36, 0), (51, 0, 0)]
private theorem checkC_94 : checkBlk 1513 wC_94 = true := by decide +kernel
private def wC_95 : List (ℕ × ℕ × ℕ) := [(50, 4, 3), (51, 1, 0), (51, 0, 1), (51, 2, 0), (51, 1, 1), (51, 0, 2), (51, 2, 1), (32, 24, 0), (18, 32, 0), (51, 2, 2), (30, 25, 0), (18, 32, 1), (50, 6, 3), (51, 3, 0), (18, 32, 2), (51, 4, 0)]
private theorem checkC_95 : checkBlk 1529 wC_95 = true := by decide +kernel
private def wC_96 : List (ℕ × ℕ × ℕ) := [(51, 3, 1), (41, 19, 3), (52, 0, 0), (51, 3, 2), (52, 1, 0), (45, 13, 0), (52, 2, 0), (52, 1, 1), (45, 13, 1), (51, 5, 0), (52, 1, 2), (51, 6, 0), (36, 22, 0), (18, 32, 3), (51, 6, 1), (36, 22, 1)]
private theorem checkC_96 : checkBlk 1545 wC_96 = true := by decide +kernel
private def wC_97 : List (ℕ × ℕ × ℕ) := [(52, 3, 0), (49, 10, 0), (52, 4, 0), (52, 3, 1), (49, 10, 1), (51, 7, 0), (14, 33, 0), (50, 8, 0), (51, 7, 1), (14, 33, 1), (50, 8, 1), (20, 29, 0), (52, 5, 0), (32, 25, 0), (52, 6, 0), (52, 5, 1)]
private theorem checkC_97 : checkBlk 1561 wC_97 = true := by decide +kernel
private def wC_98 : List (ℕ × ℕ × ℕ) := [(32, 25, 1), (50, 9, 0), (52, 5, 2), (48, 12, 0), (4, 37, 0), (52, 3, 3), (48, 12, 1), (32, 26, 0), (52, 7, 0), (45, 14, 0), (46, 14, 0), (52, 7, 1), (45, 14, 1), (42, 19, 0), (52, 7, 2), (38, 21, 0)]
private theorem checkC_98 : checkBlk 1577 wC_98 = true := by decide +kernel
private def wC_99 : List (ℕ × ℕ × ℕ) := [(42, 19, 1), (52, 5, 3), (38, 21, 1), (42, 19, 2), (52, 5, 4), (38, 21, 2), (37, 22, 0), (52, 3, 5), (48, 12, 3), (37, 22, 1), (15, 33, 0), (51, 8, 0), (36, 23, 0), (15, 33, 1), (51, 8, 1), (36, 23, 1)]
private theorem checkC_99 : checkBlk 1593 wC_99 = true := by decide +kernel
private def wC_100 : List (ℕ × ℕ × ℕ) := [(15, 33, 2), (51, 8, 2), (30, 28, 0), (52, 5, 5), (38, 21, 3), (51, 9, 0), (52, 5, 6), (50, 10, 0), (51, 9, 1), (52, 3, 7), (50, 10, 1), (51, 9, 2), (34, 24, 0), (32, 27, 0), (52, 8, 0), (34, 24, 1)]
private theorem checkC_100 : checkBlk 1609 wC_100 = true := by decide +kernel
private def wC_101 : List (ℕ × ℕ × ℕ) := [(32, 27, 1), (35, 24, 0), (36, 24, 0), (33, 25, 0), (14, 34, 0), (36, 24, 1), (33, 25, 1), (49, 11, 0), (52, 9, 0), (49, 12, 0), (10, 37, 0), (52, 9, 1), (49, 12, 1), (33, 26, 0), (14, 35, 0), (47, 13, 0)]
private theorem checkC_101 : checkBlk 1625 wC_101 = true := by decide +kernel
private def wC_102 : List (ℕ × ℕ × ℕ) := [(22, 30, 0), (14, 35, 1), (47, 13, 1), (20, 31, 0), (18, 33, 0), (32, 28, 0), (37, 23, 0), (18, 33, 1), (32, 28, 1), (43, 16, 0), (23, 29, 0), (51, 10, 0), (43, 16, 1), (23, 29, 1), (51, 10, 1), (20, 32, 0)]
private theorem checkC_102 : checkBlk 1641 wC_102 = true := by decide +kernel
private def wC_103 : List (ℕ × ℕ × ℕ) := [(21, 31, 0), (45, 15, 0), (46, 15, 0), (21, 31, 1), (45, 15, 1), (43, 17, 0), (21, 31, 2), (43, 18, 0), (36, 25, 0), (18, 33, 3), (53, 0, 0), (36, 25, 1), (53, 1, 0), (11, 37, 0), (53, 2, 0), (54, 0, 0)]
private theorem checkC_103 : checkBlk 1657 wC_103 = true := by decide +kernel
private def wC_104 : List (ℕ × ℕ × ℕ) := [(55, 0, 0), (54, 1, 0), (55, 1, 0), (54, 2, 0), (55, 2, 0), (55, 1, 1), (54, 2, 1), (55, 2, 1), (53, 3, 0), (54, 2, 2), (53, 4, 0), (53, 3, 1), (43, 18, 3), (54, 3, 0), (55, 3, 0), (54, 4, 0)]
private theorem checkC_104 : checkBlk 1673 wC_104 = true := by decide +kernel
private def wC_105 : List (ℕ × ℕ × ℕ) := [(55, 4, 0), (55, 3, 1), (54, 4, 1), (55, 4, 1), (53, 5, 0), (54, 4, 2), (53, 6, 0), (53, 5, 1), (54, 2, 3), (54, 5, 0), (55, 5, 0), (54, 6, 0), (55, 6, 0), (55, 5, 1), (54, 6, 1), (55, 6, 1)]
private theorem checkC_105 : checkBlk 1689 wC_105 = true := by decide +kernel
private def wC_106 : List (ℕ × ℕ × ℕ) := [(53, 7, 0), (49, 13, 0), (40, 21, 0), (53, 7, 1), (49, 13, 1), (54, 7, 0), (55, 7, 0), (35, 27, 0), (36, 27, 0), (55, 7, 1), (35, 27, 1), (17, 35, 0), (37, 26, 0), (17, 36, 0), (27, 30, 0), (37, 26, 1)]
private theorem checkC_106 : checkBlk 1705 wC_106 = true := by decide +kernel
private def wC_107 : List (ℕ × ℕ × ℕ) := [(17, 36, 1), (51, 11, 0), (23, 31, 0), (51, 12, 0), (14, 37, 0), (23, 31, 1), (0, 38, 0), (45, 16, 0), (46, 16, 0), (0, 38, 1), (41, 21, 0), (46, 16, 1), (0, 38, 2), (24, 31, 0), (23, 32, 0), (35, 28, 0)]
private theorem checkC_107 : checkBlk 1721 wC_107 = true := by decide +kernel
private def wC_108 : List (ℕ × ℕ × ℕ) := [(36, 28, 0), (23, 32, 1), (35, 28, 1), (45, 17, 0), (52, 11, 0), (49, 14, 0), (53, 8, 0), (52, 11, 1), (49, 14, 1), (44, 19, 0), (52, 11, 2), (54, 8, 0), (55, 8, 0), (46, 16, 3), (54, 8, 1), (55, 8, 1)]
private theorem checkC_108 : checkBlk 1737 wC_108 = true := by decide +kernel
private def wC_109 : List (ℕ × ℕ × ℕ) := [(53, 9, 0), (54, 8, 2), (37, 27, 0), (53, 9, 1), (56, 0, 0), (54, 9, 0), (56, 1, 0), (50, 13, 0), (56, 2, 0), (56, 1, 1), (50, 13, 1), (20, 33, 0), (25, 32, 0), (50, 13, 2), (20, 33, 1), (25, 32, 1)]
private theorem checkC_109 : checkBlk 1753 wC_109 = true := by decide +kernel
private def wC_110 : List (ℕ × ℕ × ℕ) := [(54, 8, 3), (42, 20, 0), (56, 3, 0), (54, 8, 4), (56, 4, 0), (56, 3, 1), (35, 28, 5), (56, 4, 1), (27, 31, 0), (56, 0, 3), (37, 28, 0), (27, 31, 1), (50, 13, 3), (37, 28, 1), (56, 5, 0), (38, 25, 0)]
private theorem checkC_110 : checkBlk 1769 wC_110 = true := by decide +kernel
private def wC_111 : List (ℕ × ℕ × ℕ) := [(56, 6, 0), (56, 5, 1), (38, 25, 1), (56, 6, 1), (28, 31, 0), (38, 25, 2), (53, 10, 0), (28, 31, 1), (35, 28, 7), (38, 26, 0), (56, 7, 0), (54, 10, 0), (55, 10, 0), (56, 7, 1), (54, 10, 1), (45, 19, 0)]
private theorem checkC_111 : checkBlk 1785 wC_111 = true := by decide +kernel
private def wC_112 : List (ℕ × ℕ × ℕ) := [(46, 19, 0), (17, 37, 0), (18, 37, 0), (46, 19, 1), (17, 37, 1), (18, 37, 1), (46, 19, 2), (39, 23, 0), (18, 37, 2), (28, 31, 3), (39, 23, 1), (53, 10, 3), (28, 31, 4), (49, 15, 0), (52, 13, 0), (56, 7, 3)]
private theorem checkC_112 : checkBlk 1801 wC_112 = true := by decide +kernel
private def wC_113 : List (ℕ × ℕ × ℕ) := [(49, 15, 1), (47, 16, 0), (22, 33, 0), (49, 15, 2), (47, 16, 1), (22, 33, 1), (17, 37, 3), (11, 38, 0), (12, 38, 0), (20, 34, 0), (11, 38, 1), (12, 38, 1), (20, 34, 1), (48, 16, 0), (12, 38, 2), (51, 14, 0)]
private theorem checkC_113 : checkBlk 1817 wC_113 = true := by decide +kernel
private def wC_114 : List (ℕ × ℕ × ℕ) := [(56, 8, 0), (56, 7, 5), (51, 14, 1), (20, 35, 0), (30, 29, 0), (20, 36, 0), (40, 23, 0), (30, 29, 1), (20, 36, 1), (48, 17, 0), (56, 9, 0), (48, 18, 0), (48, 17, 1), (56, 9, 1), (48, 18, 1), (48, 17, 2)]
private theorem checkC_114 : checkBlk 1833 wC_114 = true := by decide +kernel
private def wC_115 : List (ℕ × ℕ × ℕ) := [(21, 35, 0), (48, 18, 2), (52, 14, 0), (21, 35, 1), (51, 14, 3), (24, 33, 0), (21, 35, 2), (38, 28, 0), (24, 33, 1), (30, 29, 3), (38, 28, 1), (24, 33, 2), (53, 11, 0), (38, 28, 2), (53, 12, 0), (53, 11, 1)]
private theorem checkC_115 : checkBlk 1849 wC_115 = true := by decide +kernel
private def wC_116 : List (ℕ × ℕ × ℕ) := [(48, 18, 3), (54, 11, 0), (55, 11, 0), (54, 12, 0), (55, 12, 0), (55, 11, 1), (54, 12, 1), (32, 29, 0), (25, 33, 0), (54, 12, 2), (32, 29, 1), (25, 33, 1), (57, 0, 0), (39, 26, 0), (57, 1, 0), (42, 22, 0)]
private theorem checkC_116 : checkBlk 1865 wC_116 = true := by decide +kernel
private def wC_117 : List (ℕ × ℕ × ℕ) := [(57, 2, 0), (57, 1, 1), (42, 22, 1), (49, 16, 0), (41, 24, 0), (32, 30, 0), (49, 16, 1), (58, 0, 0), (32, 30, 1), (58, 1, 0), (57, 3, 0), (58, 2, 0), (57, 4, 0), (57, 3, 1), (0, 39, 0), (49, 17, 0)]
private theorem checkC_117 : checkBlk 1881 wC_117 = true := by decide +kernel
private def wC_118 : List (ℕ × ℕ × ℕ) := [(27, 33, 0), (49, 18, 0), (40, 25, 0), (27, 33, 1), (49, 18, 1), (58, 3, 0), (57, 5, 0), (58, 4, 0), (57, 6, 0), (57, 5, 1), (58, 4, 1), (5, 39, 0), (40, 26, 0), (58, 4, 2), (5, 39, 1), (40, 26, 1)]
private theorem checkC_118 : checkBlk 1897 wC_118 = true := by decide +kernel
private def wC_119 : List (ℕ × ℕ × ℕ) := [(58, 2, 3), (58, 5, 0), (57, 7, 0), (58, 6, 0), (23, 36, 0), (57, 7, 1), (58, 6, 1), (23, 36, 1), (30, 32, 0), (20, 37, 0), (52, 15, 0), (30, 32, 1), (20, 37, 1), (58, 7, 0), (30, 32, 2), (43, 21, 0)]
private theorem checkC_119 : checkBlk 1913 wC_119 = true := by decide +kernel
private def wC_120 : List (ℕ × ℕ × ℕ) := [(58, 7, 1), (40, 26, 3), (43, 21, 1), (58, 7, 2), (41, 26, 0), (43, 21, 2), (53, 13, 0), (41, 26, 1), (58, 6, 3), (50, 16, 0), (41, 26, 2), (54, 13, 0), (55, 13, 0), (30, 32, 3), (54, 13, 1), (32, 31, 0)]
private theorem checkC_120 : checkBlk 1929 wC_120 = true := by decide +kernel
private def wC_121 : List (ℕ × ℕ × ℕ) := [(25, 35, 0), (54, 13, 2), (40, 27, 0), (25, 35, 1), (43, 21, 3), (50, 17, 0), (56, 11, 0), (50, 18, 0), (57, 8, 0), (56, 11, 1), (50, 18, 1), (49, 19, 0), (34, 29, 0), (1, 40, 0), (27, 34, 0), (34, 29, 1)]
private theorem checkC_121 : checkBlk 1945 wC_121 = true := by decide +kernel
private def wC_122 : List (ℕ × ℕ × ℕ) := [(1, 40, 1), (35, 29, 0), (57, 9, 0), (58, 8, 0), (4, 40, 0), (57, 9, 1), (58, 8, 1), (4, 40, 1), (27, 35, 0), (5, 40, 0), (53, 14, 0), (27, 35, 1), (5, 40, 1), (58, 9, 0), (27, 35, 2), (54, 14, 0)]
private theorem checkC_122 : checkBlk 1961 wC_122 = true := by decide +kernel
private def wC_123 : List (ℕ × ℕ × ℕ) := [(55, 14, 0), (34, 29, 3), (54, 14, 1), (45, 20, 0), (46, 20, 0), (54, 14, 2), (28, 36, 0), (46, 20, 1), (58, 8, 3), (51, 17, 0), (46, 20, 2), (51, 18, 0), (51, 17, 1), (27, 35, 3), (51, 18, 1), (11, 39, 0)]
private theorem checkC_123 : checkBlk 1977 wC_123 = true := by decide +kernel
private def wC_124 : List (ℕ × ℕ × ℕ) := [(52, 16, 0), (51, 18, 2), (41, 28, 0), (52, 16, 1), (54, 14, 3), (42, 26, 0), (52, 16, 2), (9, 40, 0), (57, 10, 0), (46, 20, 3), (9, 40, 1), (57, 10, 1), (52, 17, 0), (45, 21, 0), (52, 18, 0), (52, 17, 1)]
private theorem checkC_124 : checkBlk 1993 wC_124 = true := by decide +kernel
private def wC_125 : List (ℕ × ℕ × ℕ) := [(45, 21, 1), (50, 19, 0), (52, 17, 2), (58, 10, 0), (4, 41, 0), (52, 16, 3), (58, 10, 1), (4, 41, 1), (52, 16, 4), (5, 41, 0), (37, 30, 0), (46, 20, 5), (5, 41, 1), (29, 33, 0), (46, 20, 6), (7, 41, 0)]
private theorem checkC_125 : checkBlk 2009 wC_125 = true := by decide +kernel
private def wC_126 : List (ℕ × ℕ × ℕ) := [(56, 13, 0), (52, 17, 3), (7, 41, 1), (56, 13, 1), (34, 31, 0), (7, 41, 2), (25, 37, 0), (59, 0, 0), (58, 10, 3), (59, 1, 0), (36, 31, 0), (59, 2, 0), (59, 1, 1), (36, 31, 1), (59, 2, 1), (59, 1, 2)]
private theorem checkC_126 : checkBlk 2025 wC_126 = true := by decide +kernel
private def wC_127 : List (ℕ × ℕ × ℕ) := [(34, 32, 0), (59, 2, 2), (53, 15, 0), (34, 32, 1), (7, 41, 3), (59, 3, 0), (36, 32, 0), (59, 4, 0), (55, 15, 0), (36, 32, 1), (59, 4, 1), (55, 15, 1), (36, 32, 2), (11, 40, 0), (27, 37, 0), (36, 31, 3)]
private theorem checkC_127 : checkBlk 2041 wC_127 = true := by decide +kernel
private def wC_128 : List (ℕ × ℕ × ℕ) := [(11, 40, 1), (59, 5, 0), (36, 31, 4), (59, 6, 0), (56, 14, 0), (34, 32, 3), (59, 6, 1), (32, 33, 0), (52, 19, 0), (59, 6, 2), (28, 37, 0), (52, 19, 1), (59, 4, 3), (59, 7, 0), (57, 11, 0), (59, 4, 4)]
private theorem checkC_128 : checkBlk 2057 wC_128 = true := by decide +kernel
private def wC_129 : List (ℕ × ℕ × ℕ) := [(57, 12, 0), (57, 11, 1), (11, 40, 3), (20, 38, 0), (37, 31, 0), (11, 40, 4), (20, 38, 1), (37, 31, 1), (59, 6, 3), (58, 11, 0), (15, 39, 0), (58, 12, 0), (58, 11, 1), (15, 39, 1), (60, 0, 0), (58, 11, 2)]
private theorem checkC_129 : checkBlk 2073 wC_129 = true := by decide +kernel
private def wC_130 : List (ℕ × ℕ × ℕ) := [(60, 1, 0), (45, 22, 0), (60, 2, 0), (60, 1, 1), (45, 22, 1), (29, 35, 0), (60, 1, 2), (47, 21, 0), (29, 35, 1), (37, 31, 3), (47, 21, 1), (29, 35, 2), (60, 3, 0), (11, 41, 0), (60, 4, 0), (60, 3, 1)]
private theorem checkC_130 : checkBlk 2089 wC_130 = true := by decide +kernel
private def wC_131 : List (ℕ × ℕ × ℕ) := [(11, 41, 1), (44, 24, 0), (60, 3, 2), (59, 8, 0), (14, 40, 0), (60, 1, 3), (59, 8, 1), (14, 40, 1), (60, 5, 0), (59, 8, 2), (60, 6, 0), (60, 5, 1), (47, 21, 3), (59, 9, 0), (55, 16, 0), (43, 25, 0)]
private theorem checkC_131 : checkBlk 2105 wC_131 = true := by decide +kernel
private def wC_132 : List (ℕ × ℕ × ℕ) := [(59, 9, 1), (55, 16, 1), (43, 25, 1), (17, 39, 0), (60, 7, 0), (32, 34, 0), (53, 18, 0), (60, 7, 1), (32, 34, 1), (54, 17, 0), (55, 17, 0), (54, 18, 0), (56, 15, 0), (55, 17, 1), (0, 42, 0), (49, 20, 0)]
private theorem checkC_132 : checkBlk 2121 wC_132 = true := by decide +kernel
private def wC_133 : List (ℕ × ℕ × ℕ) := [(2, 42, 0), (45, 23, 0), (46, 23, 0), (2, 42, 1), (45, 23, 1), (3, 42, 0), (4, 42, 0), (44, 25, 0), (57, 13, 0), (4, 42, 1), (44, 25, 1), (5, 42, 0), (34, 33, 0), (44, 25, 2), (5, 42, 1), (61, 0, 0)]
private theorem checkC_133 : checkBlk 2137 wC_133 = true := by decide +kernel
private def wC_134 : List (ℕ × ℕ × ℕ) := [(54, 18, 3), (61, 1, 0), (36, 33, 0), (61, 2, 0), (14, 41, 0), (36, 33, 1), (61, 2, 1), (45, 24, 0), (46, 24, 0), (49, 21, 0), (60, 8, 0), (46, 24, 1), (49, 21, 1), (61, 3, 0), (46, 24, 2), (61, 4, 0)]
private theorem checkC_134 : checkBlk 2153 wC_134 = true := by decide +kernel
private def wC_135 : List (ℕ × ℕ × ℕ) := [(61, 3, 1), (34, 33, 3), (61, 4, 1), (61, 3, 2), (60, 9, 0), (61, 4, 2), (61, 1, 3), (60, 9, 1), (61, 2, 3), (61, 5, 0), (60, 9, 2), (61, 6, 0), (57, 14, 0), (46, 24, 3), (61, 6, 1), (57, 14, 1)]
private theorem checkC_135 : checkBlk 2169 wC_135 = true := by decide +kernel
private def wC_136 : List (ℕ × ℕ × ℕ) := [(53, 19, 0), (17, 40, 0), (30, 37, 0), (53, 19, 1), (17, 40, 1), (61, 7, 0), (55, 19, 0), (58, 14, 0), (15, 41, 0), (55, 19, 1), (58, 14, 1), (15, 41, 1), (40, 29, 0), (45, 25, 0), (46, 25, 0), (40, 29, 1)]
private theorem checkC_136 : checkBlk 2185 wC_136 = true := by decide +kernel
private def wC_137 : List (ℕ × ℕ × ℕ) := [(45, 25, 1), (46, 25, 1), (56, 16, 0), (45, 25, 2), (46, 25, 2), (56, 16, 1), (17, 40, 3), (45, 26, 0), (46, 26, 0), (17, 40, 4), (60, 10, 0), (46, 26, 1), (58, 14, 3), (60, 10, 1), (56, 17, 0), (50, 21, 0)]
private theorem checkC_137 : checkBlk 2201 wC_137 = true := by decide +kernel
private def wC_138 : List (ℕ × ℕ × ℕ) := [(56, 18, 0), (62, 0, 0), (63, 0, 0), (62, 1, 0), (63, 1, 0), (62, 2, 0), (63, 2, 0), (63, 1, 1), (62, 2, 1), (59, 11, 0), (36, 35, 0), (61, 8, 0), (36, 36, 0), (36, 35, 1), (61, 8, 1), (62, 3, 0)]
private theorem checkC_138 : checkBlk 2217 wC_138 = true := by decide +kernel
private def wC_139 : List (ℕ × ℕ × ℕ) := [(63, 3, 0), (62, 4, 0), (63, 4, 0), (63, 3, 1), (62, 4, 1), (61, 9, 0), (63, 3, 2), (48, 23, 0), (61, 9, 1), (63, 1, 3), (48, 23, 1), (62, 5, 0), (63, 5, 0), (62, 6, 0), (63, 6, 0), (64, 0, 0)]
private theorem checkC_139 : checkBlk 2233 wC_139 = true := by decide +kernel
private def wC_140 : List (ℕ × ℕ × ℕ) := [(62, 6, 1), (64, 1, 0), (64, 0, 1), (64, 2, 0), (57, 15, 0), (64, 0, 2), (64, 2, 1), (62, 7, 0), (63, 7, 0), (64, 2, 2), (37, 34, 0), (63, 7, 1), (48, 23, 3), (64, 3, 0), (63, 7, 2), (64, 4, 0)]
private theorem checkC_140 : checkBlk 2249 wC_140 = true := by decide +kernel
private def wC_141 : List (ℕ × ℕ × ℕ) := [(64, 3, 1), (63, 5, 3), (64, 4, 1), (64, 3, 2), (40, 31, 0), (45, 28, 0), (52, 21, 0), (40, 31, 1), (45, 28, 1), (64, 5, 0), (56, 19, 0), (64, 6, 0), (64, 5, 1), (56, 19, 1), (64, 6, 1), (64, 5, 2)]
private theorem checkC_141 : checkBlk 2265 wC_141 = true := by decide +kernel
private def wC_142 : List (ℕ × ℕ × ℕ) := [(60, 11, 0), (64, 6, 2), (60, 12, 0), (60, 11, 1), (64, 4, 3), (64, 7, 0), (14, 42, 0), (47, 25, 0), (64, 7, 1), (14, 42, 1), (47, 25, 1), (64, 7, 2), (41, 31, 0), (62, 8, 0), (63, 8, 0), (41, 31, 1)]
private theorem checkC_142 : checkBlk 2281 wC_142 = true := by decide +kernel
private def wC_143 : List (ℕ × ℕ × ℕ) := [(62, 8, 1), (47, 26, 0), (22, 39, 0), (59, 13, 0), (47, 26, 1), (22, 39, 1), (65, 0, 0), (62, 9, 0), (65, 1, 0), (20, 40, 0), (65, 2, 0), (65, 1, 1), (20, 40, 1), (48, 26, 0), (65, 1, 2), (35, 37, 0)]
private theorem checkC_143 : checkBlk 2297 wC_143 = true := by decide +kernel
private def wC_144 : List (ℕ × ℕ × ℕ) := [(36, 37, 0), (41, 31, 3), (35, 37, 1), (49, 24, 0), (65, 3, 0), (35, 37, 2), (65, 4, 0), (65, 3, 1), (59, 13, 3), (65, 4, 1), (57, 16, 0), (64, 8, 0), (65, 4, 2), (57, 16, 1), (64, 8, 1), (65, 2, 3)]
private theorem checkC_144 : checkBlk 2313 wC_144 = true := by decide +kernel
private def wC_145 : List (ℕ × ℕ × ℕ) := [(65, 5, 0), (64, 8, 2), (65, 6, 0), (66, 0, 0), (35, 37, 3), (66, 1, 0), (57, 17, 0), (66, 2, 0), (57, 18, 0), (57, 17, 1), (67, 0, 0), (57, 18, 1), (67, 1, 0), (62, 10, 0), (67, 2, 0), (67, 1, 1)]
private theorem checkC_145 : checkBlk 2329 wC_145 = true := by decide +kernel
private def wC_146 : List (ℕ × ℕ × ℕ) := [(62, 10, 1), (66, 3, 0), (67, 1, 2), (66, 4, 0), (66, 3, 1), (65, 5, 3), (66, 4, 1), (66, 3, 2), (67, 3, 0), (49, 25, 0), (67, 4, 0), (67, 3, 1), (49, 25, 1), (66, 5, 0), (67, 3, 2), (66, 6, 0)]
private theorem checkC_146 : checkBlk 2345 wC_146 = true := by decide +kernel
private def wC_147 : List (ℕ × ℕ × ℕ) := [(22, 40, 0), (67, 1, 3), (66, 6, 1), (49, 26, 0), (67, 5, 0), (66, 6, 2), (67, 6, 0), (67, 5, 1), (66, 4, 3), (66, 7, 0), (55, 20, 0), (64, 10, 0), (66, 7, 1), (55, 20, 1), (64, 10, 1), (32, 38, 0)]
private theorem checkC_147 : checkBlk 2361 wC_147 = true := by decide +kernel
private def wC_148 : List (ℕ × ℕ × ℕ) := [(67, 7, 0), (64, 10, 2), (65, 8, 0), (67, 7, 1), (66, 6, 3), (65, 8, 1), (67, 7, 2), (51, 23, 0), (23, 40, 0), (67, 5, 3), (68, 0, 0), (23, 40, 1), (68, 1, 0), (68, 0, 1), (68, 2, 0), (68, 1, 1)]
private theorem checkC_148 : checkBlk 2377 wC_148 = true := by decide +kernel
private def wC_149 : List (ℕ × ℕ × ℕ) := [(68, 0, 2), (19, 42, 0), (57, 19, 0), (54, 21, 0), (55, 21, 0), (57, 19, 1), (0, 43, 0), (1, 43, 0), (68, 3, 0), (49, 27, 0), (68, 4, 0), (68, 3, 1), (49, 27, 1), (58, 19, 0), (4, 43, 0), (66, 8, 0)]
private theorem checkC_149 : checkBlk 2393 wC_149 = true := by decide +kernel
private def wC_150 : List (ℕ × ℕ × ℕ) := [(22, 41, 0), (4, 43, 1), (66, 8, 1), (62, 11, 0), (68, 5, 0), (62, 12, 0), (68, 6, 0), (69, 0, 0), (62, 12, 1), (69, 1, 0), (69, 0, 1), (69, 2, 0), (69, 1, 1), (69, 0, 2), (69, 2, 1), (69, 1, 2)]
private theorem checkC_150 : checkBlk 2409 wC_150 = true := by decide +kernel
private def wC_151 : List (ℕ × ℕ × ℕ) := [(68, 7, 0), (49, 28, 0), (65, 10, 0), (68, 7, 1), (49, 28, 1), (69, 3, 0), (68, 7, 2), (69, 4, 0), (23, 41, 0), (68, 5, 3), (69, 4, 1), (23, 41, 1), (8, 43, 0), (69, 4, 2), (27, 40, 0), (8, 43, 1)]
private theorem checkC_151 : checkBlk 2425 wC_151 = true := by decide +kernel
private def wC_152 : List (ℕ × ℕ × ℕ) := [(69, 2, 3), (69, 5, 0), (8, 43, 2), (69, 6, 0), (69, 5, 1), (68, 7, 3), (0, 44, 0), (1, 44, 0), (2, 44, 0), (0, 44, 1), (40, 34, 0), (2, 44, 1), (0, 44, 2), (69, 7, 0), (56, 20, 0), (66, 10, 0)]
private theorem checkC_152 : checkBlk 2441 wC_152 = true := by decide +kernel
private def wC_153 : List (ℕ × ℕ × ℕ) := [(69, 7, 1), (56, 20, 1), (66, 10, 1), (5, 44, 0), (40, 35, 0), (66, 10, 2), (68, 8, 0), (40, 35, 1), (69, 6, 3), (35, 38, 0), (36, 38, 0), (26, 41, 0), (35, 38, 1), (36, 38, 1), (26, 41, 1), (35, 38, 2)]
private theorem checkC_153 : checkBlk 2457 wC_153 = true := by decide +kernel
private def wC_154 : List (ℕ × ℕ × ℕ) := [(68, 9, 0), (26, 41, 2), (53, 22, 0), (68, 9, 1), (66, 10, 3), (59, 16, 0), (68, 9, 2), (54, 22, 0), (56, 21, 0), (40, 35, 3), (54, 22, 1), (20, 42, 0), (41, 35, 0), (62, 13, 0), (63, 13, 0), (41, 35, 1)]
private theorem checkC_154 : checkBlk 2473 wC_154 = true := by decide +kernel
private def wC_155 : List (ℕ × ℕ × ℕ) := [(62, 13, 1), (59, 17, 0), (41, 35, 2), (69, 8, 0), (59, 17, 1), (68, 9, 3), (69, 8, 1), (45, 29, 0), (65, 11, 0), (69, 8, 2), (65, 12, 0), (65, 11, 1), (54, 22, 3), (69, 9, 0), (65, 11, 2), (54, 22, 4)]
private theorem checkC_155 : checkBlk 2489 wC_155 = true := by decide +kernel
private def wC_156 : List (ℕ × ℕ × ℕ) := [(69, 9, 1), (41, 35, 3), (70, 0, 0), (69, 9, 2), (70, 1, 0), (45, 30, 0), (70, 2, 0), (70, 1, 1), (45, 30, 1), (44, 31, 0), (70, 1, 2), (64, 13, 0), (44, 31, 1), (65, 11, 3), (64, 13, 1), (44, 31, 2)]
private theorem checkC_156 : checkBlk 2505 wC_156 = true := by decide +kernel
private def wC_157 : List (ℕ × ℕ × ℕ) := [(70, 3, 0), (62, 14, 0), (70, 4, 0), (70, 3, 1), (62, 14, 1), (66, 11, 0), (70, 3, 2), (66, 12, 0), (55, 23, 0), (70, 1, 3), (66, 12, 1), (55, 23, 1), (70, 5, 0), (66, 12, 2), (70, 6, 0), (70, 5, 1)]
private theorem checkC_157 : checkBlk 2521 wC_157 = true := by decide +kernel
private def wC_158 : List (ℕ × ℕ × ℕ) := [(64, 13, 3), (31, 39, 0), (22, 42, 0), (69, 10, 0), (31, 39, 1), (22, 42, 1), (69, 10, 1), (32, 39, 0), (70, 7, 0), (69, 10, 2), (60, 18, 0), (70, 7, 1), (66, 12, 3), (59, 19, 0), (55, 24, 0), (64, 14, 0)]
private theorem checkC_158 : checkBlk 2537 wC_158 = true := by decide +kernel
private def wC_159 : List (ℕ × ℕ × ℕ) := [(59, 19, 1), (55, 24, 1), (0, 45, 0), (1, 45, 0), (2, 45, 0), (1, 46, 0), (2, 46, 0), (2, 45, 1), (1, 46, 1), (3, 45, 0), (23, 42, 0), (29, 40, 0), (56, 22, 0), (23, 42, 1), (29, 40, 1), (45, 31, 0)]
private theorem checkC_159 : checkBlk 2553 wC_159 = true := by decide +kernel
private def wC_160 : List (ℕ × ℕ × ℕ) := [(46, 31, 0), (5, 46, 0), (65, 13, 0), (46, 31, 1), (5, 46, 1), (24, 42, 0), (57, 20, 0), (7, 46, 0), (24, 42, 1), (57, 20, 1), (7, 46, 1), (45, 32, 0), (68, 11, 0), (7, 46, 2), (70, 8, 0), (68, 11, 1)]
private theorem checkC_160 : checkBlk 2569 wC_160 = true := by decide +kernel
private def wC_161 : List (ℕ × ℕ × ℕ) := [(29, 40, 3), (58, 20, 0), (15, 43, 0), (54, 25, 0), (55, 25, 0), (15, 43, 1), (71, 0, 0), (55, 25, 1), (71, 1, 0), (62, 15, 0), (71, 2, 0), (71, 1, 1), (62, 15, 1), (61, 16, 0), (55, 26, 0), (66, 13, 0)]
private theorem checkC_161 : checkBlk 2585 wC_161 = true := by decide +kernel
private def wC_162 : List (ℕ × ℕ × ℕ) := [(57, 21, 0), (55, 26, 1), (66, 13, 1), (57, 21, 1), (71, 3, 0), (32, 40, 0), (71, 4, 0), (71, 3, 1), (32, 40, 1), (69, 11, 0), (71, 3, 2), (69, 12, 0), (56, 23, 0), (71, 1, 3), (69, 12, 1), (56, 23, 1)]
private theorem checkC_162 : checkBlk 2601 wC_162 = true := by decide +kernel
private def wC_163 : List (ℕ × ℕ × ℕ) := [(71, 5, 0), (69, 12, 2), (71, 6, 0), (71, 5, 1), (66, 13, 3), (16, 43, 0), (71, 5, 2), (64, 15, 0), (16, 43, 1), (72, 0, 0), (64, 15, 1), (72, 1, 0), (71, 7, 0), (72, 2, 0), (70, 10, 0), (71, 7, 1)]
private theorem checkC_163 : checkBlk 2617 wC_163 = true := by decide +kernel
private def wC_164 : List (ℕ × ℕ × ℕ) := [(72, 2, 1), (44, 33, 0), (56, 24, 0), (66, 14, 0), (55, 27, 0), (56, 24, 1), (66, 14, 1), (72, 3, 0), (56, 24, 2), (72, 4, 0), (67, 14, 0), (71, 3, 5), (72, 4, 1), (67, 14, 1), (72, 0, 3), (31, 41, 0)]
private theorem checkC_164 : checkBlk 2633 wC_164 = true := by decide +kernel
private def wC_165 : List (ℕ × ℕ × ℕ) := [(67, 14, 2), (71, 7, 3), (31, 41, 1), (72, 5, 0), (12, 45, 0), (72, 6, 0), (68, 13, 0), (12, 45, 1), (72, 6, 1), (47, 31, 0), (12, 45, 2), (54, 28, 0), (55, 28, 0), (71, 3, 7), (54, 28, 1), (72, 7, 0)]
private theorem checkC_165 : checkBlk 2649 wC_165 = true := by decide +kernel
private def wC_166 : List (ℕ × ℕ × ℕ) := [(63, 16, 0), (49, 30, 0), (71, 8, 0), (63, 16, 1), (49, 30, 1), (61, 19, 0), (63, 16, 2), (43, 34, 0), (56, 25, 0), (12, 45, 3), (43, 34, 1), (62, 17, 0), (71, 9, 0), (62, 18, 0), (65, 15, 0), (71, 9, 1)]
private theorem checkC_166 : checkBlk 2665 wC_166 = true := by decide +kernel
private def wC_167 : List (ℕ × ℕ × ℕ) := [(62, 18, 1), (48, 32, 0), (56, 26, 0), (69, 13, 0), (57, 22, 0), (56, 26, 1), (69, 13, 1), (45, 33, 0), (46, 33, 0), (69, 13, 2), (68, 14, 0), (46, 33, 1), (43, 34, 3), (64, 16, 0), (46, 33, 2), (58, 22, 0)]
private theorem checkC_167 : checkBlk 2681 wC_167 = true := by decide +kernel
private def wC_168 : List (ℕ × ℕ × ℕ) := [(36, 40, 0), (71, 9, 3), (58, 22, 1), (36, 40, 1), (70, 11, 0), (72, 8, 0), (70, 12, 0), (70, 11, 1), (72, 8, 1), (64, 17, 0), (14, 45, 0), (66, 15, 0), (14, 46, 0), (14, 45, 1), (66, 15, 1), (72, 9, 0)]
private theorem checkC_168 : checkBlk 2697 wC_168 = true := by decide +kernel
private def wC_169 : List (ℕ × ℕ × ℕ) := [(14, 45, 2), (66, 15, 2), (71, 10, 0), (71, 9, 5), (58, 22, 3), (71, 10, 1), (71, 9, 6), (69, 14, 0), (56, 27, 0), (70, 11, 3), (69, 14, 1), (49, 31, 0), (41, 38, 0), (69, 14, 2), (49, 31, 1), (41, 38, 1)]
private theorem checkC_169 : checkBlk 2713 wC_169 = true := by decide +kernel
private def wC_170 : List (ℕ × ℕ × ℕ) := [(66, 15, 3), (59, 20, 0), (41, 38, 2), (66, 15, 4), (57, 23, 0), (71, 9, 7), (0, 47, 0), (62, 19, 0), (63, 19, 0), (0, 47, 1), (37, 40, 0), (63, 19, 1), (0, 47, 2), (51, 29, 0), (15, 45, 0), (58, 23, 0)]
private theorem checkC_170 : checkBlk 2729 wC_170 = true := by decide +kernel
private def wC_171 : List (ℕ × ℕ × ℕ) := [(56, 28, 0), (15, 45, 1), (58, 23, 1), (20, 43, 0), (65, 16, 0), (72, 10, 0), (46, 34, 0), (65, 16, 1), (72, 10, 1), (38, 39, 0), (57, 24, 0), (59, 21, 0), (38, 39, 1), (57, 24, 1), (0, 48, 0), (45, 35, 0)]
private theorem checkC_171 : checkBlk 2745 wC_171 = true := by decide +kernel
private def wC_172 : List (ℕ × ℕ × ℕ) := [(65, 17, 0), (45, 36, 0), (68, 15, 0), (65, 17, 1), (45, 36, 1), (64, 19, 0), (4, 48, 0), (43, 37, 0), (64, 19, 1), (4, 48, 1), (43, 37, 1), (5, 48, 0), (8, 47, 0), (43, 37, 2), (70, 13, 0), (8, 47, 1)]
private theorem checkC_172 : checkBlk 2761 wC_172 = true := by decide +kernel
private def wC_173 : List (ℕ × ℕ × ℕ) := [(59, 21, 3), (66, 16, 0), (8, 47, 2), (16, 46, 0), (66, 16, 1), (65, 17, 3), (16, 46, 1), (32, 42, 0), (71, 11, 0), (17, 46, 0), (71, 12, 0), (71, 11, 1), (17, 46, 1), (66, 17, 0), (71, 11, 2), (69, 15, 0)]
private theorem checkC_173 : checkBlk 2777 wC_173 = true := by decide +kernel
private def wC_174 : List (ℕ × ℕ × ℕ) := [(57, 25, 0), (8, 47, 3), (69, 15, 1), (20, 44, 0), (67, 17, 0), (69, 15, 2), (67, 18, 0), (67, 17, 1), (16, 46, 3), (9, 48, 0), (57, 26, 0), (58, 25, 0), (9, 48, 1), (57, 26, 1), (58, 25, 1), (9, 48, 2)]
private theorem checkC_174 : checkBlk 2793 wC_174 = true := by decide +kernel
private def wC_175 : List (ℕ × ℕ × ℕ) := [(21, 44, 0), (58, 25, 2), (70, 14, 0), (21, 44, 1), (69, 15, 3), (58, 26, 0), (21, 44, 2), (38, 40, 0), (58, 26, 1), (67, 17, 3), (38, 40, 1), (72, 11, 0), (65, 19, 0), (72, 12, 0), (72, 11, 1), (65, 19, 1)]
private theorem checkC_175 : checkBlk 2809 wC_175 = true := by decide +kernel
private def wC_176 : List (ℕ × ℕ × ℕ) := [(72, 12, 1), (51, 32, 0), (23, 43, 0), (72, 12, 2), (51, 32, 1), (23, 43, 1), (69, 15, 5), (11, 47, 0), (68, 16, 0), (69, 15, 6), (11, 47, 1), (68, 16, 1), (38, 40, 3), (39, 39, 0), (68, 16, 2), (59, 22, 0)]
private theorem checkC_176 : checkBlk 2825 wC_176 = true := by decide +kernel
private def wC_177 : List (ℕ × ℕ × ℕ) := [(57, 27, 0), (65, 19, 3), (59, 22, 1), (49, 33, 0), (68, 17, 0), (45, 37, 0), (68, 18, 0), (68, 17, 1), (45, 37, 1), (66, 19, 0), (22, 44, 0), (58, 27, 0), (66, 19, 1), (22, 44, 1), (58, 27, 1), (11, 48, 0)]
private theorem checkC_177 : checkBlk 2841 wC_177 = true := by decide +kernel
private def wC_178 : List (ℕ × ℕ × ℕ) := [(67, 19, 0), (58, 27, 2), (71, 13, 0), (67, 19, 1), (59, 22, 3), (69, 16, 0), (67, 19, 2), (48, 36, 0), (57, 28, 0), (68, 17, 3), (0, 49, 0), (1, 49, 0), (40, 39, 0), (0, 49, 1), (1, 49, 1), (40, 39, 1)]
private theorem checkC_178 : checkBlk 2857 wC_178 = true := by decide +kernel
private def wC_179 : List (ℕ × ℕ × ℕ) := [(0, 49, 2), (69, 17, 0), (36, 42, 0), (69, 18, 0), (69, 17, 1), (73, 0, 0), (69, 18, 1), (73, 1, 0), (53, 29, 0), (73, 2, 0), (70, 15, 0), (53, 29, 1), (73, 2, 1), (54, 29, 0), (55, 29, 0), (59, 23, 0)]
private theorem checkC_179 : checkBlk 2873 wC_179 = true := by decide +kernel
private def wC_180 : List (ℕ × ℕ × ℕ) := [(54, 29, 1), (55, 29, 1), (59, 23, 1), (73, 3, 0), (41, 39, 0), (73, 4, 0), (71, 14, 0), (41, 39, 1), (74, 0, 0), (50, 33, 0), (74, 1, 0), (54, 30, 0), (74, 2, 0), (74, 1, 1), (54, 30, 1), (73, 5, 0)]
private theorem checkC_180 : checkBlk 2889 wC_180 = true := by decide +kernel
private def wC_181 : List (ℕ × ℕ × ℕ) := [(68, 19, 0), (73, 6, 0), (73, 5, 1), (68, 19, 1), (73, 6, 1), (59, 24, 0), (74, 3, 0), (73, 6, 2), (74, 4, 0), (74, 3, 1), (73, 4, 3), (73, 7, 0), (63, 20, 0), (49, 36, 0), (21, 46, 0), (63, 20, 1)]
private theorem checkC_181 : checkBlk 2905 wC_181 = true := by decide +kernel
private def wC_182 : List (ℕ × ℕ × ℕ) := [(49, 36, 1), (43, 38, 0), (74, 5, 0), (49, 36, 2), (74, 6, 0), (74, 5, 1), (73, 6, 3), (74, 6, 1), (27, 44, 0), (72, 14, 0), (40, 40, 0), (27, 44, 1), (75, 0, 0), (69, 19, 0), (75, 1, 0), (47, 37, 0)]
private theorem checkC_182 : checkBlk 2921 wC_182 = true := by decide +kernel
private def wC_183 : List (ℕ × ℕ × ℕ) := [(75, 2, 0), (75, 1, 1), (47, 37, 1), (75, 2, 1), (28, 44, 0), (62, 21, 0), (63, 21, 0), (28, 44, 1), (62, 21, 1), (64, 20, 0), (75, 3, 0), (59, 25, 0), (75, 4, 0), (75, 3, 1), (59, 25, 1), (75, 4, 1)]
private theorem checkC_183 : checkBlk 2937 wC_183 = true := by decide +kernel
private def wC_184 : List (ℕ × ℕ × ℕ) := [(70, 16, 0), (73, 8, 0), (41, 40, 0), (70, 16, 1), (73, 8, 1), (59, 26, 0), (75, 5, 0), (61, 22, 0), (75, 6, 0), (75, 5, 1), (61, 22, 1), (73, 9, 0), (70, 17, 0), (61, 22, 2), (71, 15, 0), (70, 17, 1)]
private theorem checkC_184 : checkBlk 2953 wC_184 = true := by decide +kernel
private def wC_185 : List (ℕ × ℕ × ℕ) := [(59, 25, 3), (54, 32, 0), (75, 7, 0), (64, 21, 0), (74, 8, 0), (75, 7, 1), (0, 50, 0), (1, 50, 0), (2, 50, 0), (0, 50, 1), (40, 41, 0), (2, 50, 1), (0, 50, 2), (16, 48, 0), (74, 9, 0), (61, 22, 4)]
private theorem checkC_185 : checkBlk 2969 wC_185 = true := by decide +kernel
private def wC_186 : List (ℕ × ℕ × ℕ) := [(56, 30, 0), (74, 9, 1), (59, 25, 5), (17, 48, 0), (18, 48, 0), (59, 25, 6), (17, 48, 1), (18, 48, 1), (64, 21, 3), (38, 42, 0), (18, 48, 2), (59, 27, 0), (38, 42, 1), (2, 50, 3), (59, 27, 1), (45, 38, 0)]
private theorem checkC_186 : checkBlk 2985 wC_186 = true := by decide +kernel

end OEIS_A211190_H1

theorem OMA.solution : OMA.R_oeis_a211190_R1.H1 := by
  intro n hn1 hn2
  by_cases h_0_186 : n ≤ 1512
  · by_cases h_0_93 : n ≤ 760
    · by_cases h_0_46 : n ≤ 392
      · by_cases h_0_23 : n ≤ 200
        · by_cases h_0_11 : n ≤ 104
          · by_cases h_0_5 : n ≤ 56
            · by_cases h_0_2 : n ≤ 40
              · by_cases h_0_1 : n ≤ 24
                · have hlen : n - 9 < OEIS_A211190_H1.wC_0.length := by
                    change n - 9 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 9 _ OEIS_A211190_H1.checkC_0 (n - 9) hlen
                  rw [show 9 + (n - 9) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 25 < OEIS_A211190_H1.wC_1.length := by
                    change n - 25 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 25 _ OEIS_A211190_H1.checkC_1 (n - 25) hlen
                  rw [show 25 + (n - 25) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 41 < OEIS_A211190_H1.wC_2.length := by
                  change n - 41 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 41 _ OEIS_A211190_H1.checkC_2 (n - 41) hlen
                rw [show 41 + (n - 41) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
            · by_cases h_3_5 : n ≤ 88
              · by_cases h_3_4 : n ≤ 72
                · have hlen : n - 57 < OEIS_A211190_H1.wC_3.length := by
                    change n - 57 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 57 _ OEIS_A211190_H1.checkC_3 (n - 57) hlen
                  rw [show 57 + (n - 57) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 73 < OEIS_A211190_H1.wC_4.length := by
                    change n - 73 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 73 _ OEIS_A211190_H1.checkC_4 (n - 73) hlen
                  rw [show 73 + (n - 73) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 89 < OEIS_A211190_H1.wC_5.length := by
                  change n - 89 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 89 _ OEIS_A211190_H1.checkC_5 (n - 89) hlen
                rw [show 89 + (n - 89) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
          · by_cases h_6_11 : n ≤ 152
            · by_cases h_6_8 : n ≤ 136
              · by_cases h_6_7 : n ≤ 120
                · have hlen : n - 105 < OEIS_A211190_H1.wC_6.length := by
                    change n - 105 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 105 _ OEIS_A211190_H1.checkC_6 (n - 105) hlen
                  rw [show 105 + (n - 105) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 121 < OEIS_A211190_H1.wC_7.length := by
                    change n - 121 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 121 _ OEIS_A211190_H1.checkC_7 (n - 121) hlen
                  rw [show 121 + (n - 121) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 137 < OEIS_A211190_H1.wC_8.length := by
                  change n - 137 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 137 _ OEIS_A211190_H1.checkC_8 (n - 137) hlen
                rw [show 137 + (n - 137) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
            · by_cases h_9_11 : n ≤ 184
              · by_cases h_9_10 : n ≤ 168
                · have hlen : n - 153 < OEIS_A211190_H1.wC_9.length := by
                    change n - 153 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 153 _ OEIS_A211190_H1.checkC_9 (n - 153) hlen
                  rw [show 153 + (n - 153) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 169 < OEIS_A211190_H1.wC_10.length := by
                    change n - 169 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 169 _ OEIS_A211190_H1.checkC_10 (n - 169) hlen
                  rw [show 169 + (n - 169) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 185 < OEIS_A211190_H1.wC_11.length := by
                  change n - 185 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 185 _ OEIS_A211190_H1.checkC_11 (n - 185) hlen
                rw [show 185 + (n - 185) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
        · by_cases h_12_23 : n ≤ 296
          · by_cases h_12_17 : n ≤ 248
            · by_cases h_12_14 : n ≤ 232
              · by_cases h_12_13 : n ≤ 216
                · have hlen : n - 201 < OEIS_A211190_H1.wC_12.length := by
                    change n - 201 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 201 _ OEIS_A211190_H1.checkC_12 (n - 201) hlen
                  rw [show 201 + (n - 201) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 217 < OEIS_A211190_H1.wC_13.length := by
                    change n - 217 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 217 _ OEIS_A211190_H1.checkC_13 (n - 217) hlen
                  rw [show 217 + (n - 217) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 233 < OEIS_A211190_H1.wC_14.length := by
                  change n - 233 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 233 _ OEIS_A211190_H1.checkC_14 (n - 233) hlen
                rw [show 233 + (n - 233) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
            · by_cases h_15_17 : n ≤ 280
              · by_cases h_15_16 : n ≤ 264
                · have hlen : n - 249 < OEIS_A211190_H1.wC_15.length := by
                    change n - 249 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 249 _ OEIS_A211190_H1.checkC_15 (n - 249) hlen
                  rw [show 249 + (n - 249) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 265 < OEIS_A211190_H1.wC_16.length := by
                    change n - 265 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 265 _ OEIS_A211190_H1.checkC_16 (n - 265) hlen
                  rw [show 265 + (n - 265) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 281 < OEIS_A211190_H1.wC_17.length := by
                  change n - 281 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 281 _ OEIS_A211190_H1.checkC_17 (n - 281) hlen
                rw [show 281 + (n - 281) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
          · by_cases h_18_23 : n ≤ 344
            · by_cases h_18_20 : n ≤ 328
              · by_cases h_18_19 : n ≤ 312
                · have hlen : n - 297 < OEIS_A211190_H1.wC_18.length := by
                    change n - 297 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 297 _ OEIS_A211190_H1.checkC_18 (n - 297) hlen
                  rw [show 297 + (n - 297) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 313 < OEIS_A211190_H1.wC_19.length := by
                    change n - 313 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 313 _ OEIS_A211190_H1.checkC_19 (n - 313) hlen
                  rw [show 313 + (n - 313) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 329 < OEIS_A211190_H1.wC_20.length := by
                  change n - 329 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 329 _ OEIS_A211190_H1.checkC_20 (n - 329) hlen
                rw [show 329 + (n - 329) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
            · by_cases h_21_23 : n ≤ 376
              · by_cases h_21_22 : n ≤ 360
                · have hlen : n - 345 < OEIS_A211190_H1.wC_21.length := by
                    change n - 345 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 345 _ OEIS_A211190_H1.checkC_21 (n - 345) hlen
                  rw [show 345 + (n - 345) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 361 < OEIS_A211190_H1.wC_22.length := by
                    change n - 361 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 361 _ OEIS_A211190_H1.checkC_22 (n - 361) hlen
                  rw [show 361 + (n - 361) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 377 < OEIS_A211190_H1.wC_23.length := by
                  change n - 377 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 377 _ OEIS_A211190_H1.checkC_23 (n - 377) hlen
                rw [show 377 + (n - 377) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
      · by_cases h_24_46 : n ≤ 584
        · by_cases h_24_35 : n ≤ 488
          · by_cases h_24_29 : n ≤ 440
            · by_cases h_24_26 : n ≤ 424
              · by_cases h_24_25 : n ≤ 408
                · have hlen : n - 393 < OEIS_A211190_H1.wC_24.length := by
                    change n - 393 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 393 _ OEIS_A211190_H1.checkC_24 (n - 393) hlen
                  rw [show 393 + (n - 393) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 409 < OEIS_A211190_H1.wC_25.length := by
                    change n - 409 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 409 _ OEIS_A211190_H1.checkC_25 (n - 409) hlen
                  rw [show 409 + (n - 409) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 425 < OEIS_A211190_H1.wC_26.length := by
                  change n - 425 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 425 _ OEIS_A211190_H1.checkC_26 (n - 425) hlen
                rw [show 425 + (n - 425) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
            · by_cases h_27_29 : n ≤ 472
              · by_cases h_27_28 : n ≤ 456
                · have hlen : n - 441 < OEIS_A211190_H1.wC_27.length := by
                    change n - 441 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 441 _ OEIS_A211190_H1.checkC_27 (n - 441) hlen
                  rw [show 441 + (n - 441) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 457 < OEIS_A211190_H1.wC_28.length := by
                    change n - 457 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 457 _ OEIS_A211190_H1.checkC_28 (n - 457) hlen
                  rw [show 457 + (n - 457) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 473 < OEIS_A211190_H1.wC_29.length := by
                  change n - 473 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 473 _ OEIS_A211190_H1.checkC_29 (n - 473) hlen
                rw [show 473 + (n - 473) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
          · by_cases h_30_35 : n ≤ 536
            · by_cases h_30_32 : n ≤ 520
              · by_cases h_30_31 : n ≤ 504
                · have hlen : n - 489 < OEIS_A211190_H1.wC_30.length := by
                    change n - 489 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 489 _ OEIS_A211190_H1.checkC_30 (n - 489) hlen
                  rw [show 489 + (n - 489) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 505 < OEIS_A211190_H1.wC_31.length := by
                    change n - 505 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 505 _ OEIS_A211190_H1.checkC_31 (n - 505) hlen
                  rw [show 505 + (n - 505) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 521 < OEIS_A211190_H1.wC_32.length := by
                  change n - 521 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 521 _ OEIS_A211190_H1.checkC_32 (n - 521) hlen
                rw [show 521 + (n - 521) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
            · by_cases h_33_35 : n ≤ 568
              · by_cases h_33_34 : n ≤ 552
                · have hlen : n - 537 < OEIS_A211190_H1.wC_33.length := by
                    change n - 537 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 537 _ OEIS_A211190_H1.checkC_33 (n - 537) hlen
                  rw [show 537 + (n - 537) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 553 < OEIS_A211190_H1.wC_34.length := by
                    change n - 553 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 553 _ OEIS_A211190_H1.checkC_34 (n - 553) hlen
                  rw [show 553 + (n - 553) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 569 < OEIS_A211190_H1.wC_35.length := by
                  change n - 569 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 569 _ OEIS_A211190_H1.checkC_35 (n - 569) hlen
                rw [show 569 + (n - 569) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
        · by_cases h_36_46 : n ≤ 680
          · by_cases h_36_41 : n ≤ 632
            · by_cases h_36_38 : n ≤ 616
              · by_cases h_36_37 : n ≤ 600
                · have hlen : n - 585 < OEIS_A211190_H1.wC_36.length := by
                    change n - 585 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 585 _ OEIS_A211190_H1.checkC_36 (n - 585) hlen
                  rw [show 585 + (n - 585) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 601 < OEIS_A211190_H1.wC_37.length := by
                    change n - 601 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 601 _ OEIS_A211190_H1.checkC_37 (n - 601) hlen
                  rw [show 601 + (n - 601) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 617 < OEIS_A211190_H1.wC_38.length := by
                  change n - 617 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 617 _ OEIS_A211190_H1.checkC_38 (n - 617) hlen
                rw [show 617 + (n - 617) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
            · by_cases h_39_41 : n ≤ 664
              · by_cases h_39_40 : n ≤ 648
                · have hlen : n - 633 < OEIS_A211190_H1.wC_39.length := by
                    change n - 633 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 633 _ OEIS_A211190_H1.checkC_39 (n - 633) hlen
                  rw [show 633 + (n - 633) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 649 < OEIS_A211190_H1.wC_40.length := by
                    change n - 649 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 649 _ OEIS_A211190_H1.checkC_40 (n - 649) hlen
                  rw [show 649 + (n - 649) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 665 < OEIS_A211190_H1.wC_41.length := by
                  change n - 665 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 665 _ OEIS_A211190_H1.checkC_41 (n - 665) hlen
                rw [show 665 + (n - 665) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
          · by_cases h_42_46 : n ≤ 728
            · by_cases h_42_44 : n ≤ 712
              · by_cases h_42_43 : n ≤ 696
                · have hlen : n - 681 < OEIS_A211190_H1.wC_42.length := by
                    change n - 681 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 681 _ OEIS_A211190_H1.checkC_42 (n - 681) hlen
                  rw [show 681 + (n - 681) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 697 < OEIS_A211190_H1.wC_43.length := by
                    change n - 697 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 697 _ OEIS_A211190_H1.checkC_43 (n - 697) hlen
                  rw [show 697 + (n - 697) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 713 < OEIS_A211190_H1.wC_44.length := by
                  change n - 713 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 713 _ OEIS_A211190_H1.checkC_44 (n - 713) hlen
                rw [show 713 + (n - 713) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
            · by_cases h_45_46 : n ≤ 744
              · have hlen : n - 729 < OEIS_A211190_H1.wC_45.length := by
                  change n - 729 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 729 _ OEIS_A211190_H1.checkC_45 (n - 729) hlen
                rw [show 729 + (n - 729) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 745 < OEIS_A211190_H1.wC_46.length := by
                  change n - 745 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 745 _ OEIS_A211190_H1.checkC_46 (n - 745) hlen
                rw [show 745 + (n - 745) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
    · by_cases h_47_93 : n ≤ 1144
      · by_cases h_47_70 : n ≤ 952
        · by_cases h_47_58 : n ≤ 856
          · by_cases h_47_52 : n ≤ 808
            · by_cases h_47_49 : n ≤ 792
              · by_cases h_47_48 : n ≤ 776
                · have hlen : n - 761 < OEIS_A211190_H1.wC_47.length := by
                    change n - 761 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 761 _ OEIS_A211190_H1.checkC_47 (n - 761) hlen
                  rw [show 761 + (n - 761) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 777 < OEIS_A211190_H1.wC_48.length := by
                    change n - 777 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 777 _ OEIS_A211190_H1.checkC_48 (n - 777) hlen
                  rw [show 777 + (n - 777) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 793 < OEIS_A211190_H1.wC_49.length := by
                  change n - 793 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 793 _ OEIS_A211190_H1.checkC_49 (n - 793) hlen
                rw [show 793 + (n - 793) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
            · by_cases h_50_52 : n ≤ 840
              · by_cases h_50_51 : n ≤ 824
                · have hlen : n - 809 < OEIS_A211190_H1.wC_50.length := by
                    change n - 809 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 809 _ OEIS_A211190_H1.checkC_50 (n - 809) hlen
                  rw [show 809 + (n - 809) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 825 < OEIS_A211190_H1.wC_51.length := by
                    change n - 825 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 825 _ OEIS_A211190_H1.checkC_51 (n - 825) hlen
                  rw [show 825 + (n - 825) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 841 < OEIS_A211190_H1.wC_52.length := by
                  change n - 841 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 841 _ OEIS_A211190_H1.checkC_52 (n - 841) hlen
                rw [show 841 + (n - 841) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
          · by_cases h_53_58 : n ≤ 904
            · by_cases h_53_55 : n ≤ 888
              · by_cases h_53_54 : n ≤ 872
                · have hlen : n - 857 < OEIS_A211190_H1.wC_53.length := by
                    change n - 857 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 857 _ OEIS_A211190_H1.checkC_53 (n - 857) hlen
                  rw [show 857 + (n - 857) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 873 < OEIS_A211190_H1.wC_54.length := by
                    change n - 873 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 873 _ OEIS_A211190_H1.checkC_54 (n - 873) hlen
                  rw [show 873 + (n - 873) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 889 < OEIS_A211190_H1.wC_55.length := by
                  change n - 889 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 889 _ OEIS_A211190_H1.checkC_55 (n - 889) hlen
                rw [show 889 + (n - 889) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
            · by_cases h_56_58 : n ≤ 936
              · by_cases h_56_57 : n ≤ 920
                · have hlen : n - 905 < OEIS_A211190_H1.wC_56.length := by
                    change n - 905 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 905 _ OEIS_A211190_H1.checkC_56 (n - 905) hlen
                  rw [show 905 + (n - 905) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 921 < OEIS_A211190_H1.wC_57.length := by
                    change n - 921 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 921 _ OEIS_A211190_H1.checkC_57 (n - 921) hlen
                  rw [show 921 + (n - 921) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 937 < OEIS_A211190_H1.wC_58.length := by
                  change n - 937 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 937 _ OEIS_A211190_H1.checkC_58 (n - 937) hlen
                rw [show 937 + (n - 937) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
        · by_cases h_59_70 : n ≤ 1048
          · by_cases h_59_64 : n ≤ 1000
            · by_cases h_59_61 : n ≤ 984
              · by_cases h_59_60 : n ≤ 968
                · have hlen : n - 953 < OEIS_A211190_H1.wC_59.length := by
                    change n - 953 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 953 _ OEIS_A211190_H1.checkC_59 (n - 953) hlen
                  rw [show 953 + (n - 953) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 969 < OEIS_A211190_H1.wC_60.length := by
                    change n - 969 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 969 _ OEIS_A211190_H1.checkC_60 (n - 969) hlen
                  rw [show 969 + (n - 969) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 985 < OEIS_A211190_H1.wC_61.length := by
                  change n - 985 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 985 _ OEIS_A211190_H1.checkC_61 (n - 985) hlen
                rw [show 985 + (n - 985) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
            · by_cases h_62_64 : n ≤ 1032
              · by_cases h_62_63 : n ≤ 1016
                · have hlen : n - 1001 < OEIS_A211190_H1.wC_62.length := by
                    change n - 1001 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1001 _ OEIS_A211190_H1.checkC_62 (n - 1001) hlen
                  rw [show 1001 + (n - 1001) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 1017 < OEIS_A211190_H1.wC_63.length := by
                    change n - 1017 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1017 _ OEIS_A211190_H1.checkC_63 (n - 1017) hlen
                  rw [show 1017 + (n - 1017) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 1033 < OEIS_A211190_H1.wC_64.length := by
                  change n - 1033 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 1033 _ OEIS_A211190_H1.checkC_64 (n - 1033) hlen
                rw [show 1033 + (n - 1033) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
          · by_cases h_65_70 : n ≤ 1096
            · by_cases h_65_67 : n ≤ 1080
              · by_cases h_65_66 : n ≤ 1064
                · have hlen : n - 1049 < OEIS_A211190_H1.wC_65.length := by
                    change n - 1049 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1049 _ OEIS_A211190_H1.checkC_65 (n - 1049) hlen
                  rw [show 1049 + (n - 1049) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 1065 < OEIS_A211190_H1.wC_66.length := by
                    change n - 1065 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1065 _ OEIS_A211190_H1.checkC_66 (n - 1065) hlen
                  rw [show 1065 + (n - 1065) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 1081 < OEIS_A211190_H1.wC_67.length := by
                  change n - 1081 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 1081 _ OEIS_A211190_H1.checkC_67 (n - 1081) hlen
                rw [show 1081 + (n - 1081) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
            · by_cases h_68_70 : n ≤ 1128
              · by_cases h_68_69 : n ≤ 1112
                · have hlen : n - 1097 < OEIS_A211190_H1.wC_68.length := by
                    change n - 1097 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1097 _ OEIS_A211190_H1.checkC_68 (n - 1097) hlen
                  rw [show 1097 + (n - 1097) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 1113 < OEIS_A211190_H1.wC_69.length := by
                    change n - 1113 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1113 _ OEIS_A211190_H1.checkC_69 (n - 1113) hlen
                  rw [show 1113 + (n - 1113) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 1129 < OEIS_A211190_H1.wC_70.length := by
                  change n - 1129 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 1129 _ OEIS_A211190_H1.checkC_70 (n - 1129) hlen
                rw [show 1129 + (n - 1129) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
      · by_cases h_71_93 : n ≤ 1336
        · by_cases h_71_82 : n ≤ 1240
          · by_cases h_71_76 : n ≤ 1192
            · by_cases h_71_73 : n ≤ 1176
              · by_cases h_71_72 : n ≤ 1160
                · have hlen : n - 1145 < OEIS_A211190_H1.wC_71.length := by
                    change n - 1145 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1145 _ OEIS_A211190_H1.checkC_71 (n - 1145) hlen
                  rw [show 1145 + (n - 1145) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 1161 < OEIS_A211190_H1.wC_72.length := by
                    change n - 1161 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1161 _ OEIS_A211190_H1.checkC_72 (n - 1161) hlen
                  rw [show 1161 + (n - 1161) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 1177 < OEIS_A211190_H1.wC_73.length := by
                  change n - 1177 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 1177 _ OEIS_A211190_H1.checkC_73 (n - 1177) hlen
                rw [show 1177 + (n - 1177) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
            · by_cases h_74_76 : n ≤ 1224
              · by_cases h_74_75 : n ≤ 1208
                · have hlen : n - 1193 < OEIS_A211190_H1.wC_74.length := by
                    change n - 1193 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1193 _ OEIS_A211190_H1.checkC_74 (n - 1193) hlen
                  rw [show 1193 + (n - 1193) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 1209 < OEIS_A211190_H1.wC_75.length := by
                    change n - 1209 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1209 _ OEIS_A211190_H1.checkC_75 (n - 1209) hlen
                  rw [show 1209 + (n - 1209) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 1225 < OEIS_A211190_H1.wC_76.length := by
                  change n - 1225 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 1225 _ OEIS_A211190_H1.checkC_76 (n - 1225) hlen
                rw [show 1225 + (n - 1225) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
          · by_cases h_77_82 : n ≤ 1288
            · by_cases h_77_79 : n ≤ 1272
              · by_cases h_77_78 : n ≤ 1256
                · have hlen : n - 1241 < OEIS_A211190_H1.wC_77.length := by
                    change n - 1241 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1241 _ OEIS_A211190_H1.checkC_77 (n - 1241) hlen
                  rw [show 1241 + (n - 1241) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 1257 < OEIS_A211190_H1.wC_78.length := by
                    change n - 1257 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1257 _ OEIS_A211190_H1.checkC_78 (n - 1257) hlen
                  rw [show 1257 + (n - 1257) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 1273 < OEIS_A211190_H1.wC_79.length := by
                  change n - 1273 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 1273 _ OEIS_A211190_H1.checkC_79 (n - 1273) hlen
                rw [show 1273 + (n - 1273) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
            · by_cases h_80_82 : n ≤ 1320
              · by_cases h_80_81 : n ≤ 1304
                · have hlen : n - 1289 < OEIS_A211190_H1.wC_80.length := by
                    change n - 1289 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1289 _ OEIS_A211190_H1.checkC_80 (n - 1289) hlen
                  rw [show 1289 + (n - 1289) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 1305 < OEIS_A211190_H1.wC_81.length := by
                    change n - 1305 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1305 _ OEIS_A211190_H1.checkC_81 (n - 1305) hlen
                  rw [show 1305 + (n - 1305) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 1321 < OEIS_A211190_H1.wC_82.length := by
                  change n - 1321 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 1321 _ OEIS_A211190_H1.checkC_82 (n - 1321) hlen
                rw [show 1321 + (n - 1321) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
        · by_cases h_83_93 : n ≤ 1432
          · by_cases h_83_88 : n ≤ 1384
            · by_cases h_83_85 : n ≤ 1368
              · by_cases h_83_84 : n ≤ 1352
                · have hlen : n - 1337 < OEIS_A211190_H1.wC_83.length := by
                    change n - 1337 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1337 _ OEIS_A211190_H1.checkC_83 (n - 1337) hlen
                  rw [show 1337 + (n - 1337) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 1353 < OEIS_A211190_H1.wC_84.length := by
                    change n - 1353 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1353 _ OEIS_A211190_H1.checkC_84 (n - 1353) hlen
                  rw [show 1353 + (n - 1353) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 1369 < OEIS_A211190_H1.wC_85.length := by
                  change n - 1369 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 1369 _ OEIS_A211190_H1.checkC_85 (n - 1369) hlen
                rw [show 1369 + (n - 1369) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
            · by_cases h_86_88 : n ≤ 1416
              · by_cases h_86_87 : n ≤ 1400
                · have hlen : n - 1385 < OEIS_A211190_H1.wC_86.length := by
                    change n - 1385 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1385 _ OEIS_A211190_H1.checkC_86 (n - 1385) hlen
                  rw [show 1385 + (n - 1385) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 1401 < OEIS_A211190_H1.wC_87.length := by
                    change n - 1401 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1401 _ OEIS_A211190_H1.checkC_87 (n - 1401) hlen
                  rw [show 1401 + (n - 1401) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 1417 < OEIS_A211190_H1.wC_88.length := by
                  change n - 1417 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 1417 _ OEIS_A211190_H1.checkC_88 (n - 1417) hlen
                rw [show 1417 + (n - 1417) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
          · by_cases h_89_93 : n ≤ 1480
            · by_cases h_89_91 : n ≤ 1464
              · by_cases h_89_90 : n ≤ 1448
                · have hlen : n - 1433 < OEIS_A211190_H1.wC_89.length := by
                    change n - 1433 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1433 _ OEIS_A211190_H1.checkC_89 (n - 1433) hlen
                  rw [show 1433 + (n - 1433) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 1449 < OEIS_A211190_H1.wC_90.length := by
                    change n - 1449 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1449 _ OEIS_A211190_H1.checkC_90 (n - 1449) hlen
                  rw [show 1449 + (n - 1449) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 1465 < OEIS_A211190_H1.wC_91.length := by
                  change n - 1465 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 1465 _ OEIS_A211190_H1.checkC_91 (n - 1465) hlen
                rw [show 1465 + (n - 1465) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
            · by_cases h_92_93 : n ≤ 1496
              · have hlen : n - 1481 < OEIS_A211190_H1.wC_92.length := by
                  change n - 1481 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 1481 _ OEIS_A211190_H1.checkC_92 (n - 1481) hlen
                rw [show 1481 + (n - 1481) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 1497 < OEIS_A211190_H1.wC_93.length := by
                  change n - 1497 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 1497 _ OEIS_A211190_H1.checkC_93 (n - 1497) hlen
                rw [show 1497 + (n - 1497) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
  · by_cases h_94_186 : n ≤ 2264
    · by_cases h_94_140 : n ≤ 1896
      · by_cases h_94_117 : n ≤ 1704
        · by_cases h_94_105 : n ≤ 1608
          · by_cases h_94_99 : n ≤ 1560
            · by_cases h_94_96 : n ≤ 1544
              · by_cases h_94_95 : n ≤ 1528
                · have hlen : n - 1513 < OEIS_A211190_H1.wC_94.length := by
                    change n - 1513 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1513 _ OEIS_A211190_H1.checkC_94 (n - 1513) hlen
                  rw [show 1513 + (n - 1513) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 1529 < OEIS_A211190_H1.wC_95.length := by
                    change n - 1529 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1529 _ OEIS_A211190_H1.checkC_95 (n - 1529) hlen
                  rw [show 1529 + (n - 1529) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 1545 < OEIS_A211190_H1.wC_96.length := by
                  change n - 1545 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 1545 _ OEIS_A211190_H1.checkC_96 (n - 1545) hlen
                rw [show 1545 + (n - 1545) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
            · by_cases h_97_99 : n ≤ 1592
              · by_cases h_97_98 : n ≤ 1576
                · have hlen : n - 1561 < OEIS_A211190_H1.wC_97.length := by
                    change n - 1561 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1561 _ OEIS_A211190_H1.checkC_97 (n - 1561) hlen
                  rw [show 1561 + (n - 1561) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 1577 < OEIS_A211190_H1.wC_98.length := by
                    change n - 1577 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1577 _ OEIS_A211190_H1.checkC_98 (n - 1577) hlen
                  rw [show 1577 + (n - 1577) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 1593 < OEIS_A211190_H1.wC_99.length := by
                  change n - 1593 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 1593 _ OEIS_A211190_H1.checkC_99 (n - 1593) hlen
                rw [show 1593 + (n - 1593) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
          · by_cases h_100_105 : n ≤ 1656
            · by_cases h_100_102 : n ≤ 1640
              · by_cases h_100_101 : n ≤ 1624
                · have hlen : n - 1609 < OEIS_A211190_H1.wC_100.length := by
                    change n - 1609 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1609 _ OEIS_A211190_H1.checkC_100 (n - 1609) hlen
                  rw [show 1609 + (n - 1609) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 1625 < OEIS_A211190_H1.wC_101.length := by
                    change n - 1625 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1625 _ OEIS_A211190_H1.checkC_101 (n - 1625) hlen
                  rw [show 1625 + (n - 1625) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 1641 < OEIS_A211190_H1.wC_102.length := by
                  change n - 1641 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 1641 _ OEIS_A211190_H1.checkC_102 (n - 1641) hlen
                rw [show 1641 + (n - 1641) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
            · by_cases h_103_105 : n ≤ 1688
              · by_cases h_103_104 : n ≤ 1672
                · have hlen : n - 1657 < OEIS_A211190_H1.wC_103.length := by
                    change n - 1657 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1657 _ OEIS_A211190_H1.checkC_103 (n - 1657) hlen
                  rw [show 1657 + (n - 1657) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 1673 < OEIS_A211190_H1.wC_104.length := by
                    change n - 1673 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1673 _ OEIS_A211190_H1.checkC_104 (n - 1673) hlen
                  rw [show 1673 + (n - 1673) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 1689 < OEIS_A211190_H1.wC_105.length := by
                  change n - 1689 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 1689 _ OEIS_A211190_H1.checkC_105 (n - 1689) hlen
                rw [show 1689 + (n - 1689) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
        · by_cases h_106_117 : n ≤ 1800
          · by_cases h_106_111 : n ≤ 1752
            · by_cases h_106_108 : n ≤ 1736
              · by_cases h_106_107 : n ≤ 1720
                · have hlen : n - 1705 < OEIS_A211190_H1.wC_106.length := by
                    change n - 1705 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1705 _ OEIS_A211190_H1.checkC_106 (n - 1705) hlen
                  rw [show 1705 + (n - 1705) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 1721 < OEIS_A211190_H1.wC_107.length := by
                    change n - 1721 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1721 _ OEIS_A211190_H1.checkC_107 (n - 1721) hlen
                  rw [show 1721 + (n - 1721) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 1737 < OEIS_A211190_H1.wC_108.length := by
                  change n - 1737 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 1737 _ OEIS_A211190_H1.checkC_108 (n - 1737) hlen
                rw [show 1737 + (n - 1737) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
            · by_cases h_109_111 : n ≤ 1784
              · by_cases h_109_110 : n ≤ 1768
                · have hlen : n - 1753 < OEIS_A211190_H1.wC_109.length := by
                    change n - 1753 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1753 _ OEIS_A211190_H1.checkC_109 (n - 1753) hlen
                  rw [show 1753 + (n - 1753) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 1769 < OEIS_A211190_H1.wC_110.length := by
                    change n - 1769 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1769 _ OEIS_A211190_H1.checkC_110 (n - 1769) hlen
                  rw [show 1769 + (n - 1769) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 1785 < OEIS_A211190_H1.wC_111.length := by
                  change n - 1785 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 1785 _ OEIS_A211190_H1.checkC_111 (n - 1785) hlen
                rw [show 1785 + (n - 1785) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
          · by_cases h_112_117 : n ≤ 1848
            · by_cases h_112_114 : n ≤ 1832
              · by_cases h_112_113 : n ≤ 1816
                · have hlen : n - 1801 < OEIS_A211190_H1.wC_112.length := by
                    change n - 1801 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1801 _ OEIS_A211190_H1.checkC_112 (n - 1801) hlen
                  rw [show 1801 + (n - 1801) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 1817 < OEIS_A211190_H1.wC_113.length := by
                    change n - 1817 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1817 _ OEIS_A211190_H1.checkC_113 (n - 1817) hlen
                  rw [show 1817 + (n - 1817) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 1833 < OEIS_A211190_H1.wC_114.length := by
                  change n - 1833 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 1833 _ OEIS_A211190_H1.checkC_114 (n - 1833) hlen
                rw [show 1833 + (n - 1833) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
            · by_cases h_115_117 : n ≤ 1880
              · by_cases h_115_116 : n ≤ 1864
                · have hlen : n - 1849 < OEIS_A211190_H1.wC_115.length := by
                    change n - 1849 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1849 _ OEIS_A211190_H1.checkC_115 (n - 1849) hlen
                  rw [show 1849 + (n - 1849) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 1865 < OEIS_A211190_H1.wC_116.length := by
                    change n - 1865 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1865 _ OEIS_A211190_H1.checkC_116 (n - 1865) hlen
                  rw [show 1865 + (n - 1865) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 1881 < OEIS_A211190_H1.wC_117.length := by
                  change n - 1881 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 1881 _ OEIS_A211190_H1.checkC_117 (n - 1881) hlen
                rw [show 1881 + (n - 1881) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
      · by_cases h_118_140 : n ≤ 2088
        · by_cases h_118_129 : n ≤ 1992
          · by_cases h_118_123 : n ≤ 1944
            · by_cases h_118_120 : n ≤ 1928
              · by_cases h_118_119 : n ≤ 1912
                · have hlen : n - 1897 < OEIS_A211190_H1.wC_118.length := by
                    change n - 1897 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1897 _ OEIS_A211190_H1.checkC_118 (n - 1897) hlen
                  rw [show 1897 + (n - 1897) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 1913 < OEIS_A211190_H1.wC_119.length := by
                    change n - 1913 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1913 _ OEIS_A211190_H1.checkC_119 (n - 1913) hlen
                  rw [show 1913 + (n - 1913) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 1929 < OEIS_A211190_H1.wC_120.length := by
                  change n - 1929 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 1929 _ OEIS_A211190_H1.checkC_120 (n - 1929) hlen
                rw [show 1929 + (n - 1929) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
            · by_cases h_121_123 : n ≤ 1976
              · by_cases h_121_122 : n ≤ 1960
                · have hlen : n - 1945 < OEIS_A211190_H1.wC_121.length := by
                    change n - 1945 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1945 _ OEIS_A211190_H1.checkC_121 (n - 1945) hlen
                  rw [show 1945 + (n - 1945) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 1961 < OEIS_A211190_H1.wC_122.length := by
                    change n - 1961 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1961 _ OEIS_A211190_H1.checkC_122 (n - 1961) hlen
                  rw [show 1961 + (n - 1961) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 1977 < OEIS_A211190_H1.wC_123.length := by
                  change n - 1977 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 1977 _ OEIS_A211190_H1.checkC_123 (n - 1977) hlen
                rw [show 1977 + (n - 1977) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
          · by_cases h_124_129 : n ≤ 2040
            · by_cases h_124_126 : n ≤ 2024
              · by_cases h_124_125 : n ≤ 2008
                · have hlen : n - 1993 < OEIS_A211190_H1.wC_124.length := by
                    change n - 1993 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 1993 _ OEIS_A211190_H1.checkC_124 (n - 1993) hlen
                  rw [show 1993 + (n - 1993) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 2009 < OEIS_A211190_H1.wC_125.length := by
                    change n - 2009 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2009 _ OEIS_A211190_H1.checkC_125 (n - 2009) hlen
                  rw [show 2009 + (n - 2009) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 2025 < OEIS_A211190_H1.wC_126.length := by
                  change n - 2025 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 2025 _ OEIS_A211190_H1.checkC_126 (n - 2025) hlen
                rw [show 2025 + (n - 2025) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
            · by_cases h_127_129 : n ≤ 2072
              · by_cases h_127_128 : n ≤ 2056
                · have hlen : n - 2041 < OEIS_A211190_H1.wC_127.length := by
                    change n - 2041 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2041 _ OEIS_A211190_H1.checkC_127 (n - 2041) hlen
                  rw [show 2041 + (n - 2041) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 2057 < OEIS_A211190_H1.wC_128.length := by
                    change n - 2057 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2057 _ OEIS_A211190_H1.checkC_128 (n - 2057) hlen
                  rw [show 2057 + (n - 2057) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 2073 < OEIS_A211190_H1.wC_129.length := by
                  change n - 2073 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 2073 _ OEIS_A211190_H1.checkC_129 (n - 2073) hlen
                rw [show 2073 + (n - 2073) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
        · by_cases h_130_140 : n ≤ 2184
          · by_cases h_130_135 : n ≤ 2136
            · by_cases h_130_132 : n ≤ 2120
              · by_cases h_130_131 : n ≤ 2104
                · have hlen : n - 2089 < OEIS_A211190_H1.wC_130.length := by
                    change n - 2089 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2089 _ OEIS_A211190_H1.checkC_130 (n - 2089) hlen
                  rw [show 2089 + (n - 2089) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 2105 < OEIS_A211190_H1.wC_131.length := by
                    change n - 2105 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2105 _ OEIS_A211190_H1.checkC_131 (n - 2105) hlen
                  rw [show 2105 + (n - 2105) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 2121 < OEIS_A211190_H1.wC_132.length := by
                  change n - 2121 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 2121 _ OEIS_A211190_H1.checkC_132 (n - 2121) hlen
                rw [show 2121 + (n - 2121) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
            · by_cases h_133_135 : n ≤ 2168
              · by_cases h_133_134 : n ≤ 2152
                · have hlen : n - 2137 < OEIS_A211190_H1.wC_133.length := by
                    change n - 2137 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2137 _ OEIS_A211190_H1.checkC_133 (n - 2137) hlen
                  rw [show 2137 + (n - 2137) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 2153 < OEIS_A211190_H1.wC_134.length := by
                    change n - 2153 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2153 _ OEIS_A211190_H1.checkC_134 (n - 2153) hlen
                  rw [show 2153 + (n - 2153) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 2169 < OEIS_A211190_H1.wC_135.length := by
                  change n - 2169 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 2169 _ OEIS_A211190_H1.checkC_135 (n - 2169) hlen
                rw [show 2169 + (n - 2169) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
          · by_cases h_136_140 : n ≤ 2232
            · by_cases h_136_138 : n ≤ 2216
              · by_cases h_136_137 : n ≤ 2200
                · have hlen : n - 2185 < OEIS_A211190_H1.wC_136.length := by
                    change n - 2185 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2185 _ OEIS_A211190_H1.checkC_136 (n - 2185) hlen
                  rw [show 2185 + (n - 2185) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 2201 < OEIS_A211190_H1.wC_137.length := by
                    change n - 2201 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2201 _ OEIS_A211190_H1.checkC_137 (n - 2201) hlen
                  rw [show 2201 + (n - 2201) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 2217 < OEIS_A211190_H1.wC_138.length := by
                  change n - 2217 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 2217 _ OEIS_A211190_H1.checkC_138 (n - 2217) hlen
                rw [show 2217 + (n - 2217) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
            · by_cases h_139_140 : n ≤ 2248
              · have hlen : n - 2233 < OEIS_A211190_H1.wC_139.length := by
                  change n - 2233 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 2233 _ OEIS_A211190_H1.checkC_139 (n - 2233) hlen
                rw [show 2233 + (n - 2233) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 2249 < OEIS_A211190_H1.wC_140.length := by
                  change n - 2249 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 2249 _ OEIS_A211190_H1.checkC_140 (n - 2249) hlen
                rw [show 2249 + (n - 2249) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
    · by_cases h_141_186 : n ≤ 2632
      · by_cases h_141_163 : n ≤ 2456
        · by_cases h_141_152 : n ≤ 2360
          · by_cases h_141_146 : n ≤ 2312
            · by_cases h_141_143 : n ≤ 2296
              · by_cases h_141_142 : n ≤ 2280
                · have hlen : n - 2265 < OEIS_A211190_H1.wC_141.length := by
                    change n - 2265 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2265 _ OEIS_A211190_H1.checkC_141 (n - 2265) hlen
                  rw [show 2265 + (n - 2265) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 2281 < OEIS_A211190_H1.wC_142.length := by
                    change n - 2281 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2281 _ OEIS_A211190_H1.checkC_142 (n - 2281) hlen
                  rw [show 2281 + (n - 2281) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 2297 < OEIS_A211190_H1.wC_143.length := by
                  change n - 2297 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 2297 _ OEIS_A211190_H1.checkC_143 (n - 2297) hlen
                rw [show 2297 + (n - 2297) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
            · by_cases h_144_146 : n ≤ 2344
              · by_cases h_144_145 : n ≤ 2328
                · have hlen : n - 2313 < OEIS_A211190_H1.wC_144.length := by
                    change n - 2313 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2313 _ OEIS_A211190_H1.checkC_144 (n - 2313) hlen
                  rw [show 2313 + (n - 2313) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 2329 < OEIS_A211190_H1.wC_145.length := by
                    change n - 2329 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2329 _ OEIS_A211190_H1.checkC_145 (n - 2329) hlen
                  rw [show 2329 + (n - 2329) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 2345 < OEIS_A211190_H1.wC_146.length := by
                  change n - 2345 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 2345 _ OEIS_A211190_H1.checkC_146 (n - 2345) hlen
                rw [show 2345 + (n - 2345) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
          · by_cases h_147_152 : n ≤ 2408
            · by_cases h_147_149 : n ≤ 2392
              · by_cases h_147_148 : n ≤ 2376
                · have hlen : n - 2361 < OEIS_A211190_H1.wC_147.length := by
                    change n - 2361 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2361 _ OEIS_A211190_H1.checkC_147 (n - 2361) hlen
                  rw [show 2361 + (n - 2361) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 2377 < OEIS_A211190_H1.wC_148.length := by
                    change n - 2377 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2377 _ OEIS_A211190_H1.checkC_148 (n - 2377) hlen
                  rw [show 2377 + (n - 2377) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 2393 < OEIS_A211190_H1.wC_149.length := by
                  change n - 2393 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 2393 _ OEIS_A211190_H1.checkC_149 (n - 2393) hlen
                rw [show 2393 + (n - 2393) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
            · by_cases h_150_152 : n ≤ 2440
              · by_cases h_150_151 : n ≤ 2424
                · have hlen : n - 2409 < OEIS_A211190_H1.wC_150.length := by
                    change n - 2409 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2409 _ OEIS_A211190_H1.checkC_150 (n - 2409) hlen
                  rw [show 2409 + (n - 2409) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 2425 < OEIS_A211190_H1.wC_151.length := by
                    change n - 2425 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2425 _ OEIS_A211190_H1.checkC_151 (n - 2425) hlen
                  rw [show 2425 + (n - 2425) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 2441 < OEIS_A211190_H1.wC_152.length := by
                  change n - 2441 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 2441 _ OEIS_A211190_H1.checkC_152 (n - 2441) hlen
                rw [show 2441 + (n - 2441) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
        · by_cases h_153_163 : n ≤ 2552
          · by_cases h_153_158 : n ≤ 2504
            · by_cases h_153_155 : n ≤ 2488
              · by_cases h_153_154 : n ≤ 2472
                · have hlen : n - 2457 < OEIS_A211190_H1.wC_153.length := by
                    change n - 2457 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2457 _ OEIS_A211190_H1.checkC_153 (n - 2457) hlen
                  rw [show 2457 + (n - 2457) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 2473 < OEIS_A211190_H1.wC_154.length := by
                    change n - 2473 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2473 _ OEIS_A211190_H1.checkC_154 (n - 2473) hlen
                  rw [show 2473 + (n - 2473) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 2489 < OEIS_A211190_H1.wC_155.length := by
                  change n - 2489 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 2489 _ OEIS_A211190_H1.checkC_155 (n - 2489) hlen
                rw [show 2489 + (n - 2489) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
            · by_cases h_156_158 : n ≤ 2536
              · by_cases h_156_157 : n ≤ 2520
                · have hlen : n - 2505 < OEIS_A211190_H1.wC_156.length := by
                    change n - 2505 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2505 _ OEIS_A211190_H1.checkC_156 (n - 2505) hlen
                  rw [show 2505 + (n - 2505) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 2521 < OEIS_A211190_H1.wC_157.length := by
                    change n - 2521 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2521 _ OEIS_A211190_H1.checkC_157 (n - 2521) hlen
                  rw [show 2521 + (n - 2521) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 2537 < OEIS_A211190_H1.wC_158.length := by
                  change n - 2537 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 2537 _ OEIS_A211190_H1.checkC_158 (n - 2537) hlen
                rw [show 2537 + (n - 2537) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
          · by_cases h_159_163 : n ≤ 2600
            · by_cases h_159_161 : n ≤ 2584
              · by_cases h_159_160 : n ≤ 2568
                · have hlen : n - 2553 < OEIS_A211190_H1.wC_159.length := by
                    change n - 2553 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2553 _ OEIS_A211190_H1.checkC_159 (n - 2553) hlen
                  rw [show 2553 + (n - 2553) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 2569 < OEIS_A211190_H1.wC_160.length := by
                    change n - 2569 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2569 _ OEIS_A211190_H1.checkC_160 (n - 2569) hlen
                  rw [show 2569 + (n - 2569) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 2585 < OEIS_A211190_H1.wC_161.length := by
                  change n - 2585 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 2585 _ OEIS_A211190_H1.checkC_161 (n - 2585) hlen
                rw [show 2585 + (n - 2585) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
            · by_cases h_162_163 : n ≤ 2616
              · have hlen : n - 2601 < OEIS_A211190_H1.wC_162.length := by
                  change n - 2601 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 2601 _ OEIS_A211190_H1.checkC_162 (n - 2601) hlen
                rw [show 2601 + (n - 2601) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 2617 < OEIS_A211190_H1.wC_163.length := by
                  change n - 2617 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 2617 _ OEIS_A211190_H1.checkC_163 (n - 2617) hlen
                rw [show 2617 + (n - 2617) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
      · by_cases h_164_186 : n ≤ 2824
        · by_cases h_164_175 : n ≤ 2728
          · by_cases h_164_169 : n ≤ 2680
            · by_cases h_164_166 : n ≤ 2664
              · by_cases h_164_165 : n ≤ 2648
                · have hlen : n - 2633 < OEIS_A211190_H1.wC_164.length := by
                    change n - 2633 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2633 _ OEIS_A211190_H1.checkC_164 (n - 2633) hlen
                  rw [show 2633 + (n - 2633) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 2649 < OEIS_A211190_H1.wC_165.length := by
                    change n - 2649 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2649 _ OEIS_A211190_H1.checkC_165 (n - 2649) hlen
                  rw [show 2649 + (n - 2649) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 2665 < OEIS_A211190_H1.wC_166.length := by
                  change n - 2665 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 2665 _ OEIS_A211190_H1.checkC_166 (n - 2665) hlen
                rw [show 2665 + (n - 2665) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
            · by_cases h_167_169 : n ≤ 2712
              · by_cases h_167_168 : n ≤ 2696
                · have hlen : n - 2681 < OEIS_A211190_H1.wC_167.length := by
                    change n - 2681 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2681 _ OEIS_A211190_H1.checkC_167 (n - 2681) hlen
                  rw [show 2681 + (n - 2681) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 2697 < OEIS_A211190_H1.wC_168.length := by
                    change n - 2697 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2697 _ OEIS_A211190_H1.checkC_168 (n - 2697) hlen
                  rw [show 2697 + (n - 2697) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 2713 < OEIS_A211190_H1.wC_169.length := by
                  change n - 2713 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 2713 _ OEIS_A211190_H1.checkC_169 (n - 2713) hlen
                rw [show 2713 + (n - 2713) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
          · by_cases h_170_175 : n ≤ 2776
            · by_cases h_170_172 : n ≤ 2760
              · by_cases h_170_171 : n ≤ 2744
                · have hlen : n - 2729 < OEIS_A211190_H1.wC_170.length := by
                    change n - 2729 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2729 _ OEIS_A211190_H1.checkC_170 (n - 2729) hlen
                  rw [show 2729 + (n - 2729) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 2745 < OEIS_A211190_H1.wC_171.length := by
                    change n - 2745 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2745 _ OEIS_A211190_H1.checkC_171 (n - 2745) hlen
                  rw [show 2745 + (n - 2745) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 2761 < OEIS_A211190_H1.wC_172.length := by
                  change n - 2761 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 2761 _ OEIS_A211190_H1.checkC_172 (n - 2761) hlen
                rw [show 2761 + (n - 2761) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
            · by_cases h_173_175 : n ≤ 2808
              · by_cases h_173_174 : n ≤ 2792
                · have hlen : n - 2777 < OEIS_A211190_H1.wC_173.length := by
                    change n - 2777 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2777 _ OEIS_A211190_H1.checkC_173 (n - 2777) hlen
                  rw [show 2777 + (n - 2777) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 2793 < OEIS_A211190_H1.wC_174.length := by
                    change n - 2793 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2793 _ OEIS_A211190_H1.checkC_174 (n - 2793) hlen
                  rw [show 2793 + (n - 2793) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 2809 < OEIS_A211190_H1.wC_175.length := by
                  change n - 2809 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 2809 _ OEIS_A211190_H1.checkC_175 (n - 2809) hlen
                rw [show 2809 + (n - 2809) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
        · by_cases h_176_186 : n ≤ 2920
          · by_cases h_176_181 : n ≤ 2872
            · by_cases h_176_178 : n ≤ 2856
              · by_cases h_176_177 : n ≤ 2840
                · have hlen : n - 2825 < OEIS_A211190_H1.wC_176.length := by
                    change n - 2825 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2825 _ OEIS_A211190_H1.checkC_176 (n - 2825) hlen
                  rw [show 2825 + (n - 2825) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 2841 < OEIS_A211190_H1.wC_177.length := by
                    change n - 2841 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2841 _ OEIS_A211190_H1.checkC_177 (n - 2841) hlen
                  rw [show 2841 + (n - 2841) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 2857 < OEIS_A211190_H1.wC_178.length := by
                  change n - 2857 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 2857 _ OEIS_A211190_H1.checkC_178 (n - 2857) hlen
                rw [show 2857 + (n - 2857) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
            · by_cases h_179_181 : n ≤ 2904
              · by_cases h_179_180 : n ≤ 2888
                · have hlen : n - 2873 < OEIS_A211190_H1.wC_179.length := by
                    change n - 2873 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2873 _ OEIS_A211190_H1.checkC_179 (n - 2873) hlen
                  rw [show 2873 + (n - 2873) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 2889 < OEIS_A211190_H1.wC_180.length := by
                    change n - 2889 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2889 _ OEIS_A211190_H1.checkC_180 (n - 2889) hlen
                  rw [show 2889 + (n - 2889) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 2905 < OEIS_A211190_H1.wC_181.length := by
                  change n - 2905 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 2905 _ OEIS_A211190_H1.checkC_181 (n - 2905) hlen
                rw [show 2905 + (n - 2905) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
          · by_cases h_182_186 : n ≤ 2968
            · by_cases h_182_184 : n ≤ 2952
              · by_cases h_182_183 : n ≤ 2936
                · have hlen : n - 2921 < OEIS_A211190_H1.wC_182.length := by
                    change n - 2921 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2921 _ OEIS_A211190_H1.checkC_182 (n - 2921) hlen
                  rw [show 2921 + (n - 2921) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
                · have hlen : n - 2937 < OEIS_A211190_H1.wC_183.length := by
                    change n - 2937 < 16; omega
                  have hchk := OEIS_A211190_H1.checkBlk_sound 2937 _ OEIS_A211190_H1.checkC_183 (n - 2937) hlen
                  rw [show 2937 + (n - 2937) = n by omega] at hchk
                  exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 2953 < OEIS_A211190_H1.wC_184.length := by
                  change n - 2953 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 2953 _ OEIS_A211190_H1.checkC_184 (n - 2953) hlen
                rw [show 2953 + (n - 2953) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
            · by_cases h_185_186 : n ≤ 2984
              · have hlen : n - 2969 < OEIS_A211190_H1.wC_185.length := by
                  change n - 2969 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 2969 _ OEIS_A211190_H1.checkC_185 (n - 2969) hlen
                rw [show 2969 + (n - 2969) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
              · have hlen : n - 2985 < OEIS_A211190_H1.wC_186.length := by
                  change n - 2985 < 16; omega
                have hchk := OEIS_A211190_H1.checkBlk_sound 2985 _ OEIS_A211190_H1.checkC_186 (n - 2985) hlen
                rw [show 2985 + (n - 2985) = n by omega] at hchk
                exact OEIS_A211190_H1.checkWit_sound hchk
