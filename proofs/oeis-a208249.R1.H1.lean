import OMAReductions.R_oeis_a208249_R1
import Mathlib

/-!
# Proof of oeis-a208249.R1.H1

Verifies for every `8 < n ≤ 3000` an explicit prime `p` with `n < p < 2 * n` such that
`p - 1` and `p + 1` are practical, using kernel-verified divisor tables (`greedyOk` +
square-root divisor completeness, zero `native_decide`) and `6k±1` trial division.
-/

namespace OEIS_A208249_H1

open OMA.S_oeis_a208249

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
  decide (0 < m) && strictIncFrom 0 ds && allDivs m ds && sqrtCov m ds 1 100 && greedyOk ds 0 && decide (m ≤ ds.sum)

private theorem checkPractEntry_sound {m : ℕ} {ds : List ℕ}
    (h : checkPractEntry (m, ds) = true) : IsPractical m := by
  simp only [checkPractEntry, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hm, hInc⟩, hDiv⟩, hSqrt⟩, hGreedy⟩, hmle⟩ := h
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
  refine ⟨hm, fun k hk => ?_⟩
  have hk' : k ≤ (∑ x ∈ (∅ : Finset ℕ), x) + ds.sum := by simpa using le_trans hk hmle
  have hCov0 : ∀ j ≤ ∑ x ∈ (∅ : Finset ℕ), x, ∃ s ⊆ (∅ : Finset ℕ), ∑ x ∈ s, x = j := by
    intro j hj; simp at hj; subst hj; exact ⟨∅, subset_rfl, by simp⟩
  obtain ⟨s, hs, hsum⟩ := greedyOk_sound ds 0 ∅ hInc (by simp) hCov0 (by simpa using hGreedy) k hk'
  rw [Finset.empty_union, hFin] at hs
  exact ⟨s, hs, hsum⟩

private def practSub_0 : List (ℕ × List ℕ) := [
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
  (90, [1, 2, 3, 5, 6, 9, 10, 15, 18, 30, 45, 90]),
  (126, [1, 2, 3, 6, 7, 9, 14, 18, 21, 42, 63, 126]),
  (128, [1, 2, 4, 8, 16, 32, 64, 128]),
  (196, [1, 2, 4, 7, 14, 28, 49, 98, 196]),
  (198, [1, 2, 3, 6, 9, 11, 18, 22, 33, 66, 99, 198])
]
private theorem checkPract_0 : practSub_0.all checkPractEntry = true := by decide +kernel

private def practSub_1 : List (ℕ × List ℕ) := [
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
  (464, [1, 2, 4, 8, 16, 29, 58, 116, 232, 464]),
  (520, [1, 2, 4, 5, 8, 10, 13, 20, 26, 40, 52, 65, 104, 130, 260, 520]),
  (522, [1, 2, 3, 6, 9, 18, 29, 58, 87, 174, 261, 522]),
  (700, [1, 2, 4, 5, 7, 10, 14, 20, 25, 28, 35, 50, 70, 100, 140, 175, 350, 700]),
  (702, [1, 2, 3, 6, 9, 13, 18, 26, 27, 39, 54, 78, 117, 234, 351, 702])
]
private theorem checkPract_1 : practSub_1.all checkPractEntry = true := by decide +kernel

private def practSub_2 : List (ℕ × List ℕ) := [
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
  (930, [1, 2, 3, 5, 6, 10, 15, 30, 31, 62, 93, 155, 186, 310, 465, 930]),
  (966, [1, 2, 3, 6, 7, 14, 21, 23, 42, 46, 69, 138, 161, 322, 483, 966]),
  (968, [1, 2, 4, 8, 11, 22, 44, 88, 121, 242, 484, 968]),
  (990, [1, 2, 3, 5, 6, 9, 10, 11, 15, 18, 22, 30, 33, 45, 55, 66, 90, 99, 110, 165, 198, 330, 495, 990]),
  (992, [1, 2, 4, 8, 16, 31, 32, 62, 124, 248, 496, 992])
]
private theorem checkPract_2 : practSub_2.all checkPractEntry = true := by decide +kernel

private def practSub_3 : List (ℕ × List ℕ) := [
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
  (1472, [1, 2, 4, 8, 16, 23, 32, 46, 64, 92, 184, 368, 736, 1472]),
  (1480, [1, 2, 4, 5, 8, 10, 20, 37, 40, 74, 148, 185, 296, 370, 740, 1480]),
  (1482, [1, 2, 3, 6, 13, 19, 26, 38, 39, 57, 78, 114, 247, 494, 741, 1482]),
  (1484, [1, 2, 4, 7, 14, 28, 53, 106, 212, 371, 742, 1484]),
  (1566, [1, 2, 3, 6, 9, 18, 27, 29, 54, 58, 87, 174, 261, 522, 783, 1566])
]
private theorem checkPract_3 : practSub_3.all checkPractEntry = true := by decide +kernel

private def practSub_4 : List (ℕ × List ℕ) := [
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
  (2392, [1, 2, 4, 8, 13, 23, 26, 46, 52, 92, 104, 184, 299, 598, 1196, 2392]),
  (2394, [1, 2, 3, 6, 7, 9, 14, 18, 19, 21, 38, 42, 57, 63, 114, 126, 133, 171, 266, 342, 399, 798, 1197, 2394]),
  (2440, [1, 2, 4, 5, 8, 10, 20, 40, 61, 122, 244, 305, 488, 610, 1220, 2440]),
  (2442, [1, 2, 3, 6, 11, 22, 33, 37, 66, 74, 111, 222, 407, 814, 1221, 2442]),
  (2548, [1, 2, 4, 7, 13, 14, 26, 28, 49, 52, 91, 98, 182, 196, 364, 637, 1274, 2548])
]
private theorem checkPract_4 : practSub_4.all checkPractEntry = true := by decide +kernel

private def practSub_5 : List (ℕ × List ℕ) := [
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

private def practChunks : List (List (ℕ × List ℕ)) := [
  practSub_0, practSub_1, practSub_2, practSub_3, practSub_4, practSub_5
]

private theorem practChunks_ok : ∀ sub ∈ practChunks, ∀ e ∈ sub, checkPractEntry e = true := by
  intro sub hsub e he
  simp only [practChunks, List.mem_cons, List.not_mem_nil, or_false] at hsub
  rcases hsub with rfl | rfl | rfl | rfl | rfl | rfl
  · exact List.all_eq_true.mp checkPract_0 e he
  · exact List.all_eq_true.mp checkPract_1 e he
  · exact List.all_eq_true.mp checkPract_2 e he
  · exact List.all_eq_true.mp checkPract_3 e he
  · exact List.all_eq_true.mp checkPract_4 e he
  · exact List.all_eq_true.mp checkPract_5 e he

private def getPract (idx : ℕ) : ℕ := ((practChunks.getD (idx / 16) []).getD (idx % 16) (0, [])).1

private theorem getPract_practical (idx : ℕ) (h : idx < 92) : IsPractical (getPract idx) := by
  have h1 : idx / 16 < practChunks.length := by change idx / 16 < 6; omega
  unfold getPract
  have hsub : practChunks[idx / 16] ∈ practChunks := List.getElem_mem h1
  have h2 : idx % 16 < practChunks[idx / 16].length := by
    have hok : ∀ k < 6, (if k < 5 then 16 else 12) ≤ (practChunks.getD k []).length := by decide
    have hk := hok (idx / 16) (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at hk
    split_ifs at hk <;> omega
  have he : (practChunks.getD (idx / 16) []).getD (idx % 16) (0, []) ∈ practChunks[idx / 16] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD_some]
    exact List.getElem_mem h2
  exact checkPractEntry_sound (practChunks_ok _ hsub _ he)

private def pTable : List (ℕ × ℕ × ℕ) := [
  (17, 0, 1),
  (19, 1, 2),
  (29, 3, 4),
  (31, 4, 5),
  (41, 6, 7),
  (79, 8, 9),
  (89, 10, 11),
  (127, 12, 13),
  (197, 14, 15),
  (199, 15, 16),
  (271, 17, 18),
  (307, 19, 20),
  (379, 21, 22),
  (449, 23, 24),
  (461, 25, 26),
  (463, 26, 27),
  (521, 28, 29),
  (701, 30, 31),
  (727, 32, 33),
  (811, 34, 35),
  (859, 36, 37),
  (881, 38, 39),
  (919, 40, 41),
  (929, 42, 43),
  (967, 44, 45),
  (991, 46, 47),
  (1217, 48, 49),
  (1231, 50, 51),
  (1289, 52, 53),
  (1301, 54, 55),
  (1409, 56, 57),
  (1471, 58, 59),
  (1481, 60, 61),
  (1483, 61, 62),
  (1567, 63, 64),
  (1721, 65, 66),
  (1889, 67, 68),
  (1951, 69, 70),
  (1999, 71, 72),
  (2129, 73, 74),
  (2393, 75, 76),
  (2441, 77, 78),
  (2549, 79, 80),
  (2551, 80, 81),
  (2729, 82, 83),
  (2753, 84, 85),
  (2861, 86, 87),
  (2969, 88, 89),
  (3041, 90, 91)
]

private def checkPEntry (e : ℕ × ℕ × ℕ) : Bool :=
  isPrimeBool e.1 && decide (e.2.1 < 92) && decide (e.2.2 < 92) &&
    decide (getPract e.2.1 = e.1 - 1) && decide (getPract e.2.2 = e.1 + 1)

private theorem checkPTable_ok : pTable.all checkPEntry = true := by decide +kernel

private def checkWit (n pi : ℕ) : Bool :=
  let p := (pTable.getD pi (0, 0, 0)).1
  decide (pi < 49) && decide (n < p) && decide (p < 2 * n)

private def checkBlk (start : ℕ) : List ℕ → Bool
  | [] => true
  | pi :: pis => checkWit start pi && checkBlk (start + 1) pis

private theorem checkBlk_sound (start : ℕ) (pis : List ℕ) (h : checkBlk start pis = true) :
    ∀ i (hi : i < pis.length), checkWit (start + i) pis[i] = true := by
  induction pis generalizing start with
  | nil => intro i hi; simp at hi
  | cons pi rest ih =>
    intro i hi
    simp only [checkBlk, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ j =>
      have := ih (start + 1) h.2 j (by simp at hi; omega)
      rwa [Nat.add_assoc, Nat.add_comm 1 j] at this

private theorem checkWit_sound {n pi : ℕ} (h : checkWit n pi = true) :
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ Nat.Prime p ∧ IsPractical (p - 1) ∧ IsPractical (p + 1) := by
  simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hpi, hlo⟩, hhi⟩ := h
  have hplen : pi < pTable.length := by simpa [pTable] using hpi
  have hpmem : pTable.getD pi (0, 0, 0) ∈ pTable := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hplen]; exact List.getElem_mem hplen
  have hpe := List.all_eq_true.mp checkPTable_ok _ hpmem
  simp only [checkPEntry, Bool.and_eq_true, decide_eq_true_eq] at hpe
  obtain ⟨⟨⟨⟨hpr, hi1⟩, hi2⟩, hm1⟩, hm2⟩ := hpe
  exact ⟨(pTable.getD pi (0, 0, 0)).1, hlo, hhi, isPrimeBool_sound hpr,
    hm1 ▸ getPract_practical _ hi1, hm2 ▸ getPract_practical _ hi2⟩

private def wC_0 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 2, 2, 2, 2]
private theorem checkC_0 : checkBlk 9 wC_0 = true := by decide +kernel
private def wC_1 : List ℕ := [2, 2, 2, 2, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]
private theorem checkC_1 : checkBlk 25 wC_1 = true := by decide +kernel
private def wC_2 : List ℕ := [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]
private theorem checkC_2 : checkBlk 41 wC_2 = true := by decide +kernel
private def wC_3 : List ℕ := [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]
private theorem checkC_3 : checkBlk 57 wC_3 = true := by decide +kernel
private def wC_4 : List ℕ := [5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]
private theorem checkC_4 : checkBlk 73 wC_4 = true := by decide +kernel
private def wC_5 : List ℕ := [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7]
private theorem checkC_5 : checkBlk 89 wC_5 = true := by decide +kernel
private def wC_6 : List ℕ := [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7]
private theorem checkC_6 : checkBlk 105 wC_6 = true := by decide +kernel
private def wC_7 : List ℕ := [7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]
private theorem checkC_7 : checkBlk 121 wC_7 = true := by decide +kernel
private def wC_8 : List ℕ := [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]
private theorem checkC_8 : checkBlk 137 wC_8 = true := by decide +kernel
private def wC_9 : List ℕ := [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]
private theorem checkC_9 : checkBlk 153 wC_9 = true := by decide +kernel
private def wC_10 : List ℕ := [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]
private theorem checkC_10 : checkBlk 169 wC_10 = true := by decide +kernel
private def wC_11 : List ℕ := [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 10, 10]
private theorem checkC_11 : checkBlk 185 wC_11 = true := by decide +kernel
private def wC_12 : List ℕ := [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10]
private theorem checkC_12 : checkBlk 201 wC_12 = true := by decide +kernel
private def wC_13 : List ℕ := [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10]
private theorem checkC_13 : checkBlk 217 wC_13 = true := by decide +kernel
private def wC_14 : List ℕ := [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10]
private theorem checkC_14 : checkBlk 233 wC_14 = true := by decide +kernel
private def wC_15 : List ℕ := [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10]
private theorem checkC_15 : checkBlk 249 wC_15 = true := by decide +kernel
private def wC_16 : List ℕ := [10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11]
private theorem checkC_16 : checkBlk 265 wC_16 = true := by decide +kernel
private def wC_17 : List ℕ := [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11]
private theorem checkC_17 : checkBlk 281 wC_17 = true := by decide +kernel
private def wC_18 : List ℕ := [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12]
private theorem checkC_18 : checkBlk 297 wC_18 = true := by decide +kernel
private def wC_19 : List ℕ := [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12]
private theorem checkC_19 : checkBlk 313 wC_19 = true := by decide +kernel
private def wC_20 : List ℕ := [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12]
private theorem checkC_20 : checkBlk 329 wC_20 = true := by decide +kernel
private def wC_21 : List ℕ := [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12]
private theorem checkC_21 : checkBlk 345 wC_21 = true := by decide +kernel
private def wC_22 : List ℕ := [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12]
private theorem checkC_22 : checkBlk 361 wC_22 = true := by decide +kernel
private def wC_23 : List ℕ := [12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13]
private theorem checkC_23 : checkBlk 377 wC_23 = true := by decide +kernel
private def wC_24 : List ℕ := [13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13]
private theorem checkC_24 : checkBlk 393 wC_24 = true := by decide +kernel
private def wC_25 : List ℕ := [13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13]
private theorem checkC_25 : checkBlk 409 wC_25 = true := by decide +kernel
private def wC_26 : List ℕ := [13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13]
private theorem checkC_26 : checkBlk 425 wC_26 = true := by decide +kernel
private def wC_27 : List ℕ := [13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14]
private theorem checkC_27 : checkBlk 441 wC_27 = true := by decide +kernel
private def wC_28 : List ℕ := [14, 14, 14, 14, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
private theorem checkC_28 : checkBlk 457 wC_28 = true := by decide +kernel
private def wC_29 : List ℕ := [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
private theorem checkC_29 : checkBlk 473 wC_29 = true := by decide +kernel
private def wC_30 : List ℕ := [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
private theorem checkC_30 : checkBlk 489 wC_30 = true := by decide +kernel
private def wC_31 : List ℕ := [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
private theorem checkC_31 : checkBlk 505 wC_31 = true := by decide +kernel
private def wC_32 : List ℕ := [17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17]
private theorem checkC_32 : checkBlk 521 wC_32 = true := by decide +kernel
private def wC_33 : List ℕ := [17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17]
private theorem checkC_33 : checkBlk 537 wC_33 = true := by decide +kernel
private def wC_34 : List ℕ := [17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17]
private theorem checkC_34 : checkBlk 553 wC_34 = true := by decide +kernel
private def wC_35 : List ℕ := [17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17]
private theorem checkC_35 : checkBlk 569 wC_35 = true := by decide +kernel
private def wC_36 : List ℕ := [17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17]
private theorem checkC_36 : checkBlk 585 wC_36 = true := by decide +kernel
private def wC_37 : List ℕ := [17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17]
private theorem checkC_37 : checkBlk 601 wC_37 = true := by decide +kernel
private def wC_38 : List ℕ := [17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17]
private theorem checkC_38 : checkBlk 617 wC_38 = true := by decide +kernel
private def wC_39 : List ℕ := [17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17]
private theorem checkC_39 : checkBlk 633 wC_39 = true := by decide +kernel
private def wC_40 : List ℕ := [17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17]
private theorem checkC_40 : checkBlk 649 wC_40 = true := by decide +kernel
private def wC_41 : List ℕ := [17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17]
private theorem checkC_41 : checkBlk 665 wC_41 = true := by decide +kernel
private def wC_42 : List ℕ := [17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17]
private theorem checkC_42 : checkBlk 681 wC_42 = true := by decide +kernel
private def wC_43 : List ℕ := [17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18]
private theorem checkC_43 : checkBlk 697 wC_43 = true := by decide +kernel
private def wC_44 : List ℕ := [18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19]
private theorem checkC_44 : checkBlk 713 wC_44 = true := by decide +kernel
private def wC_45 : List ℕ := [19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19]
private theorem checkC_45 : checkBlk 729 wC_45 = true := by decide +kernel
private def wC_46 : List ℕ := [19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19]
private theorem checkC_46 : checkBlk 745 wC_46 = true := by decide +kernel
private def wC_47 : List ℕ := [19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19]
private theorem checkC_47 : checkBlk 761 wC_47 = true := by decide +kernel
private def wC_48 : List ℕ := [19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19]
private theorem checkC_48 : checkBlk 777 wC_48 = true := by decide +kernel
private def wC_49 : List ℕ := [19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19]
private theorem checkC_49 : checkBlk 793 wC_49 = true := by decide +kernel
private def wC_50 : List ℕ := [19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20]
private theorem checkC_50 : checkBlk 809 wC_50 = true := by decide +kernel
private def wC_51 : List ℕ := [20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20]
private theorem checkC_51 : checkBlk 825 wC_51 = true := by decide +kernel
private def wC_52 : List ℕ := [20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20]
private theorem checkC_52 : checkBlk 841 wC_52 = true := by decide +kernel
private def wC_53 : List ℕ := [20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21]
private theorem checkC_53 : checkBlk 857 wC_53 = true := by decide +kernel
private def wC_54 : List ℕ := [21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22]
private theorem checkC_54 : checkBlk 873 wC_54 = true := by decide +kernel
private def wC_55 : List ℕ := [22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22]
private theorem checkC_55 : checkBlk 889 wC_55 = true := by decide +kernel
private def wC_56 : List ℕ := [22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23]
private theorem checkC_56 : checkBlk 905 wC_56 = true := by decide +kernel
private def wC_57 : List ℕ := [23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24]
private theorem checkC_57 : checkBlk 921 wC_57 = true := by decide +kernel
private def wC_58 : List ℕ := [24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24]
private theorem checkC_58 : checkBlk 937 wC_58 = true := by decide +kernel
private def wC_59 : List ℕ := [24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25]
private theorem checkC_59 : checkBlk 953 wC_59 = true := by decide +kernel
private def wC_60 : List ℕ := [25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25]
private theorem checkC_60 : checkBlk 969 wC_60 = true := by decide +kernel
private def wC_61 : List ℕ := [25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26]
private theorem checkC_61 : checkBlk 985 wC_61 = true := by decide +kernel
private def wC_62 : List ℕ := [26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26]
private theorem checkC_62 : checkBlk 1001 wC_62 = true := by decide +kernel
private def wC_63 : List ℕ := [26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26]
private theorem checkC_63 : checkBlk 1017 wC_63 = true := by decide +kernel
private def wC_64 : List ℕ := [26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26]
private theorem checkC_64 : checkBlk 1033 wC_64 = true := by decide +kernel
private def wC_65 : List ℕ := [26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26]
private theorem checkC_65 : checkBlk 1049 wC_65 = true := by decide +kernel
private def wC_66 : List ℕ := [26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26]
private theorem checkC_66 : checkBlk 1065 wC_66 = true := by decide +kernel
private def wC_67 : List ℕ := [26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26]
private theorem checkC_67 : checkBlk 1081 wC_67 = true := by decide +kernel
private def wC_68 : List ℕ := [26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26]
private theorem checkC_68 : checkBlk 1097 wC_68 = true := by decide +kernel
private def wC_69 : List ℕ := [26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26]
private theorem checkC_69 : checkBlk 1113 wC_69 = true := by decide +kernel
private def wC_70 : List ℕ := [26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26]
private theorem checkC_70 : checkBlk 1129 wC_70 = true := by decide +kernel
private def wC_71 : List ℕ := [26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26]
private theorem checkC_71 : checkBlk 1145 wC_71 = true := by decide +kernel
private def wC_72 : List ℕ := [26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26]
private theorem checkC_72 : checkBlk 1161 wC_72 = true := by decide +kernel
private def wC_73 : List ℕ := [26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26]
private theorem checkC_73 : checkBlk 1177 wC_73 = true := by decide +kernel
private def wC_74 : List ℕ := [26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26]
private theorem checkC_74 : checkBlk 1193 wC_74 = true := by decide +kernel
private def wC_75 : List ℕ := [26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem checkC_75 : checkBlk 1209 wC_75 = true := by decide +kernel
private def wC_76 : List ℕ := [27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28]
private theorem checkC_76 : checkBlk 1225 wC_76 = true := by decide +kernel
private def wC_77 : List ℕ := [28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28]
private theorem checkC_77 : checkBlk 1241 wC_77 = true := by decide +kernel
private def wC_78 : List ℕ := [28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28]
private theorem checkC_78 : checkBlk 1257 wC_78 = true := by decide +kernel
private def wC_79 : List ℕ := [28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28]
private theorem checkC_79 : checkBlk 1273 wC_79 = true := by decide +kernel
private def wC_80 : List ℕ := [29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30]
private theorem checkC_80 : checkBlk 1289 wC_80 = true := by decide +kernel
private def wC_81 : List ℕ := [30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30]
private theorem checkC_81 : checkBlk 1305 wC_81 = true := by decide +kernel
private def wC_82 : List ℕ := [30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30]
private theorem checkC_82 : checkBlk 1321 wC_82 = true := by decide +kernel
private def wC_83 : List ℕ := [30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30]
private theorem checkC_83 : checkBlk 1337 wC_83 = true := by decide +kernel
private def wC_84 : List ℕ := [30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30]
private theorem checkC_84 : checkBlk 1353 wC_84 = true := by decide +kernel
private def wC_85 : List ℕ := [30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30]
private theorem checkC_85 : checkBlk 1369 wC_85 = true := by decide +kernel
private def wC_86 : List ℕ := [30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30]
private theorem checkC_86 : checkBlk 1385 wC_86 = true := by decide +kernel
private def wC_87 : List ℕ := [30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31]
private theorem checkC_87 : checkBlk 1401 wC_87 = true := by decide +kernel
private def wC_88 : List ℕ := [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31]
private theorem checkC_88 : checkBlk 1417 wC_88 = true := by decide +kernel
private def wC_89 : List ℕ := [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31]
private theorem checkC_89 : checkBlk 1433 wC_89 = true := by decide +kernel
private def wC_90 : List ℕ := [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31]
private theorem checkC_90 : checkBlk 1449 wC_90 = true := by decide +kernel
private def wC_91 : List ℕ := [31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32]
private theorem checkC_91 : checkBlk 1465 wC_91 = true := by decide +kernel
private def wC_92 : List ℕ := [33, 33, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34]
private theorem checkC_92 : checkBlk 1481 wC_92 = true := by decide +kernel
private def wC_93 : List ℕ := [34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34]
private theorem checkC_93 : checkBlk 1497 wC_93 = true := by decide +kernel
private def wC_94 : List ℕ := [34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34]
private theorem checkC_94 : checkBlk 1513 wC_94 = true := by decide +kernel
private def wC_95 : List ℕ := [34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34]
private theorem checkC_95 : checkBlk 1529 wC_95 = true := by decide +kernel
private def wC_96 : List ℕ := [34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34]
private theorem checkC_96 : checkBlk 1545 wC_96 = true := by decide +kernel
private def wC_97 : List ℕ := [34, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem checkC_97 : checkBlk 1561 wC_97 = true := by decide +kernel
private def wC_98 : List ℕ := [35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem checkC_98 : checkBlk 1577 wC_98 = true := by decide +kernel
private def wC_99 : List ℕ := [35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem checkC_99 : checkBlk 1593 wC_99 = true := by decide +kernel
private def wC_100 : List ℕ := [35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem checkC_100 : checkBlk 1609 wC_100 = true := by decide +kernel
private def wC_101 : List ℕ := [35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem checkC_101 : checkBlk 1625 wC_101 = true := by decide +kernel
private def wC_102 : List ℕ := [35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem checkC_102 : checkBlk 1641 wC_102 = true := by decide +kernel
private def wC_103 : List ℕ := [35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem checkC_103 : checkBlk 1657 wC_103 = true := by decide +kernel
private def wC_104 : List ℕ := [35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem checkC_104 : checkBlk 1673 wC_104 = true := by decide +kernel
private def wC_105 : List ℕ := [35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem checkC_105 : checkBlk 1689 wC_105 = true := by decide +kernel
private def wC_106 : List ℕ := [35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem checkC_106 : checkBlk 1705 wC_106 = true := by decide +kernel
private def wC_107 : List ℕ := [36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36]
private theorem checkC_107 : checkBlk 1721 wC_107 = true := by decide +kernel
private def wC_108 : List ℕ := [36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36]
private theorem checkC_108 : checkBlk 1737 wC_108 = true := by decide +kernel
private def wC_109 : List ℕ := [36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36]
private theorem checkC_109 : checkBlk 1753 wC_109 = true := by decide +kernel
private def wC_110 : List ℕ := [36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36]
private theorem checkC_110 : checkBlk 1769 wC_110 = true := by decide +kernel
private def wC_111 : List ℕ := [36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36]
private theorem checkC_111 : checkBlk 1785 wC_111 = true := by decide +kernel
private def wC_112 : List ℕ := [36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36]
private theorem checkC_112 : checkBlk 1801 wC_112 = true := by decide +kernel
private def wC_113 : List ℕ := [36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36]
private theorem checkC_113 : checkBlk 1817 wC_113 = true := by decide +kernel
private def wC_114 : List ℕ := [36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36]
private theorem checkC_114 : checkBlk 1833 wC_114 = true := by decide +kernel
private def wC_115 : List ℕ := [36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36]
private theorem checkC_115 : checkBlk 1849 wC_115 = true := by decide +kernel
private def wC_116 : List ℕ := [36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36]
private theorem checkC_116 : checkBlk 1865 wC_116 = true := by decide +kernel
private def wC_117 : List ℕ := [36, 36, 36, 36, 36, 36, 36, 36, 37, 37, 37, 37, 37, 37, 37, 37]
private theorem checkC_117 : checkBlk 1881 wC_117 = true := by decide +kernel
private def wC_118 : List ℕ := [37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37]
private theorem checkC_118 : checkBlk 1897 wC_118 = true := by decide +kernel
private def wC_119 : List ℕ := [37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37]
private theorem checkC_119 : checkBlk 1913 wC_119 = true := by decide +kernel
private def wC_120 : List ℕ := [37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37]
private theorem checkC_120 : checkBlk 1929 wC_120 = true := by decide +kernel
private def wC_121 : List ℕ := [37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38]
private theorem checkC_121 : checkBlk 1945 wC_121 = true := by decide +kernel
private def wC_122 : List ℕ := [38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38]
private theorem checkC_122 : checkBlk 1961 wC_122 = true := by decide +kernel
private def wC_123 : List ℕ := [38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38]
private theorem checkC_123 : checkBlk 1977 wC_123 = true := by decide +kernel
private def wC_124 : List ℕ := [38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39]
private theorem checkC_124 : checkBlk 1993 wC_124 = true := by decide +kernel
private def wC_125 : List ℕ := [39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39]
private theorem checkC_125 : checkBlk 2009 wC_125 = true := by decide +kernel
private def wC_126 : List ℕ := [39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39]
private theorem checkC_126 : checkBlk 2025 wC_126 = true := by decide +kernel
private def wC_127 : List ℕ := [39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39]
private theorem checkC_127 : checkBlk 2041 wC_127 = true := by decide +kernel
private def wC_128 : List ℕ := [39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39]
private theorem checkC_128 : checkBlk 2057 wC_128 = true := by decide +kernel
private def wC_129 : List ℕ := [39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39]
private theorem checkC_129 : checkBlk 2073 wC_129 = true := by decide +kernel
private def wC_130 : List ℕ := [39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39]
private theorem checkC_130 : checkBlk 2089 wC_130 = true := by decide +kernel
private def wC_131 : List ℕ := [39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39]
private theorem checkC_131 : checkBlk 2105 wC_131 = true := by decide +kernel
private def wC_132 : List ℕ := [39, 39, 39, 39, 39, 39, 39, 39, 40, 40, 40, 40, 40, 40, 40, 40]
private theorem checkC_132 : checkBlk 2121 wC_132 = true := by decide +kernel
private def wC_133 : List ℕ := [40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40]
private theorem checkC_133 : checkBlk 2137 wC_133 = true := by decide +kernel
private def wC_134 : List ℕ := [40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40]
private theorem checkC_134 : checkBlk 2153 wC_134 = true := by decide +kernel
private def wC_135 : List ℕ := [40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40]
private theorem checkC_135 : checkBlk 2169 wC_135 = true := by decide +kernel
private def wC_136 : List ℕ := [40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40]
private theorem checkC_136 : checkBlk 2185 wC_136 = true := by decide +kernel
private def wC_137 : List ℕ := [40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40]
private theorem checkC_137 : checkBlk 2201 wC_137 = true := by decide +kernel
private def wC_138 : List ℕ := [40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40]
private theorem checkC_138 : checkBlk 2217 wC_138 = true := by decide +kernel
private def wC_139 : List ℕ := [40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40]
private theorem checkC_139 : checkBlk 2233 wC_139 = true := by decide +kernel
private def wC_140 : List ℕ := [40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40]
private theorem checkC_140 : checkBlk 2249 wC_140 = true := by decide +kernel
private def wC_141 : List ℕ := [40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40]
private theorem checkC_141 : checkBlk 2265 wC_141 = true := by decide +kernel
private def wC_142 : List ℕ := [40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40]
private theorem checkC_142 : checkBlk 2281 wC_142 = true := by decide +kernel
private def wC_143 : List ℕ := [40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40]
private theorem checkC_143 : checkBlk 2297 wC_143 = true := by decide +kernel
private def wC_144 : List ℕ := [40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40]
private theorem checkC_144 : checkBlk 2313 wC_144 = true := by decide +kernel
private def wC_145 : List ℕ := [40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40]
private theorem checkC_145 : checkBlk 2329 wC_145 = true := by decide +kernel
private def wC_146 : List ℕ := [40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40]
private theorem checkC_146 : checkBlk 2345 wC_146 = true := by decide +kernel
private def wC_147 : List ℕ := [40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40]
private theorem checkC_147 : checkBlk 2361 wC_147 = true := by decide +kernel
private def wC_148 : List ℕ := [40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40]
private theorem checkC_148 : checkBlk 2377 wC_148 = true := by decide +kernel
private def wC_149 : List ℕ := [41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41]
private theorem checkC_149 : checkBlk 2393 wC_149 = true := by decide +kernel
private def wC_150 : List ℕ := [41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41]
private theorem checkC_150 : checkBlk 2409 wC_150 = true := by decide +kernel
private def wC_151 : List ℕ := [41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41]
private theorem checkC_151 : checkBlk 2425 wC_151 = true := by decide +kernel
private def wC_152 : List ℕ := [42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42]
private theorem checkC_152 : checkBlk 2441 wC_152 = true := by decide +kernel
private def wC_153 : List ℕ := [42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42]
private theorem checkC_153 : checkBlk 2457 wC_153 = true := by decide +kernel
private def wC_154 : List ℕ := [42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42]
private theorem checkC_154 : checkBlk 2473 wC_154 = true := by decide +kernel
private def wC_155 : List ℕ := [42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42]
private theorem checkC_155 : checkBlk 2489 wC_155 = true := by decide +kernel
private def wC_156 : List ℕ := [42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42]
private theorem checkC_156 : checkBlk 2505 wC_156 = true := by decide +kernel
private def wC_157 : List ℕ := [42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42]
private theorem checkC_157 : checkBlk 2521 wC_157 = true := by decide +kernel
private def wC_158 : List ℕ := [42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 43, 43, 44, 44]
private theorem checkC_158 : checkBlk 2537 wC_158 = true := by decide +kernel
private def wC_159 : List ℕ := [44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44]
private theorem checkC_159 : checkBlk 2553 wC_159 = true := by decide +kernel
private def wC_160 : List ℕ := [44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44]
private theorem checkC_160 : checkBlk 2569 wC_160 = true := by decide +kernel
private def wC_161 : List ℕ := [44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44]
private theorem checkC_161 : checkBlk 2585 wC_161 = true := by decide +kernel
private def wC_162 : List ℕ := [44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44]
private theorem checkC_162 : checkBlk 2601 wC_162 = true := by decide +kernel
private def wC_163 : List ℕ := [44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44]
private theorem checkC_163 : checkBlk 2617 wC_163 = true := by decide +kernel
private def wC_164 : List ℕ := [44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44]
private theorem checkC_164 : checkBlk 2633 wC_164 = true := by decide +kernel
private def wC_165 : List ℕ := [44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44]
private theorem checkC_165 : checkBlk 2649 wC_165 = true := by decide +kernel
private def wC_166 : List ℕ := [44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44]
private theorem checkC_166 : checkBlk 2665 wC_166 = true := by decide +kernel
private def wC_167 : List ℕ := [44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44]
private theorem checkC_167 : checkBlk 2681 wC_167 = true := by decide +kernel
private def wC_168 : List ℕ := [44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44]
private theorem checkC_168 : checkBlk 2697 wC_168 = true := by decide +kernel
private def wC_169 : List ℕ := [44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44]
private theorem checkC_169 : checkBlk 2713 wC_169 = true := by decide +kernel
private def wC_170 : List ℕ := [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45]
private theorem checkC_170 : checkBlk 2729 wC_170 = true := by decide +kernel
private def wC_171 : List ℕ := [45, 45, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46]
private theorem checkC_171 : checkBlk 2745 wC_171 = true := by decide +kernel
private def wC_172 : List ℕ := [46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46]
private theorem checkC_172 : checkBlk 2761 wC_172 = true := by decide +kernel
private def wC_173 : List ℕ := [46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46]
private theorem checkC_173 : checkBlk 2777 wC_173 = true := by decide +kernel
private def wC_174 : List ℕ := [46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46]
private theorem checkC_174 : checkBlk 2793 wC_174 = true := by decide +kernel
private def wC_175 : List ℕ := [46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46]
private theorem checkC_175 : checkBlk 2809 wC_175 = true := by decide +kernel
private def wC_176 : List ℕ := [46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46]
private theorem checkC_176 : checkBlk 2825 wC_176 = true := by decide +kernel
private def wC_177 : List ℕ := [46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46]
private theorem checkC_177 : checkBlk 2841 wC_177 = true := by decide +kernel
private def wC_178 : List ℕ := [46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47]
private theorem checkC_178 : checkBlk 2857 wC_178 = true := by decide +kernel
private def wC_179 : List ℕ := [47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47]
private theorem checkC_179 : checkBlk 2873 wC_179 = true := by decide +kernel
private def wC_180 : List ℕ := [47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47]
private theorem checkC_180 : checkBlk 2889 wC_180 = true := by decide +kernel
private def wC_181 : List ℕ := [47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47]
private theorem checkC_181 : checkBlk 2905 wC_181 = true := by decide +kernel
private def wC_182 : List ℕ := [47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47]
private theorem checkC_182 : checkBlk 2921 wC_182 = true := by decide +kernel
private def wC_183 : List ℕ := [47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47]
private theorem checkC_183 : checkBlk 2937 wC_183 = true := by decide +kernel
private def wC_184 : List ℕ := [47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47]
private theorem checkC_184 : checkBlk 2953 wC_184 = true := by decide +kernel
private def wC_185 : List ℕ := [48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48]
private theorem checkC_185 : checkBlk 2969 wC_185 = true := by decide +kernel
private def wC_186 : List ℕ := [48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48]
private theorem checkC_186 : checkBlk 2985 wC_186 = true := by decide +kernel

end OEIS_A208249_H1

theorem OMA.solution : OMA.R_oeis_a208249_R1.H1 := by
  intro n hn1 hn2
  by_cases h_0_186 : n ≤ 1512
  · by_cases h_0_93 : n ≤ 760
    · by_cases h_0_46 : n ≤ 392
      · by_cases h_0_23 : n ≤ 200
        · by_cases h_0_11 : n ≤ 104
          · by_cases h_0_5 : n ≤ 56
            · by_cases h_0_2 : n ≤ 40
              · by_cases h_0_1 : n ≤ 24
                · have hlen : n - 9 < OEIS_A208249_H1.wC_0.length := by
                    change n - 9 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 9 _ OEIS_A208249_H1.checkC_0 (n - 9) hlen
                  rw [show 9 + (n - 9) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 25 < OEIS_A208249_H1.wC_1.length := by
                    change n - 25 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 25 _ OEIS_A208249_H1.checkC_1 (n - 25) hlen
                  rw [show 25 + (n - 25) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 41 < OEIS_A208249_H1.wC_2.length := by
                  change n - 41 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 41 _ OEIS_A208249_H1.checkC_2 (n - 41) hlen
                rw [show 41 + (n - 41) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
            · by_cases h_3_5 : n ≤ 88
              · by_cases h_3_4 : n ≤ 72
                · have hlen : n - 57 < OEIS_A208249_H1.wC_3.length := by
                    change n - 57 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 57 _ OEIS_A208249_H1.checkC_3 (n - 57) hlen
                  rw [show 57 + (n - 57) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 73 < OEIS_A208249_H1.wC_4.length := by
                    change n - 73 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 73 _ OEIS_A208249_H1.checkC_4 (n - 73) hlen
                  rw [show 73 + (n - 73) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 89 < OEIS_A208249_H1.wC_5.length := by
                  change n - 89 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 89 _ OEIS_A208249_H1.checkC_5 (n - 89) hlen
                rw [show 89 + (n - 89) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
          · by_cases h_6_11 : n ≤ 152
            · by_cases h_6_8 : n ≤ 136
              · by_cases h_6_7 : n ≤ 120
                · have hlen : n - 105 < OEIS_A208249_H1.wC_6.length := by
                    change n - 105 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 105 _ OEIS_A208249_H1.checkC_6 (n - 105) hlen
                  rw [show 105 + (n - 105) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 121 < OEIS_A208249_H1.wC_7.length := by
                    change n - 121 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 121 _ OEIS_A208249_H1.checkC_7 (n - 121) hlen
                  rw [show 121 + (n - 121) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 137 < OEIS_A208249_H1.wC_8.length := by
                  change n - 137 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 137 _ OEIS_A208249_H1.checkC_8 (n - 137) hlen
                rw [show 137 + (n - 137) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
            · by_cases h_9_11 : n ≤ 184
              · by_cases h_9_10 : n ≤ 168
                · have hlen : n - 153 < OEIS_A208249_H1.wC_9.length := by
                    change n - 153 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 153 _ OEIS_A208249_H1.checkC_9 (n - 153) hlen
                  rw [show 153 + (n - 153) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 169 < OEIS_A208249_H1.wC_10.length := by
                    change n - 169 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 169 _ OEIS_A208249_H1.checkC_10 (n - 169) hlen
                  rw [show 169 + (n - 169) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 185 < OEIS_A208249_H1.wC_11.length := by
                  change n - 185 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 185 _ OEIS_A208249_H1.checkC_11 (n - 185) hlen
                rw [show 185 + (n - 185) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
        · by_cases h_12_23 : n ≤ 296
          · by_cases h_12_17 : n ≤ 248
            · by_cases h_12_14 : n ≤ 232
              · by_cases h_12_13 : n ≤ 216
                · have hlen : n - 201 < OEIS_A208249_H1.wC_12.length := by
                    change n - 201 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 201 _ OEIS_A208249_H1.checkC_12 (n - 201) hlen
                  rw [show 201 + (n - 201) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 217 < OEIS_A208249_H1.wC_13.length := by
                    change n - 217 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 217 _ OEIS_A208249_H1.checkC_13 (n - 217) hlen
                  rw [show 217 + (n - 217) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 233 < OEIS_A208249_H1.wC_14.length := by
                  change n - 233 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 233 _ OEIS_A208249_H1.checkC_14 (n - 233) hlen
                rw [show 233 + (n - 233) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
            · by_cases h_15_17 : n ≤ 280
              · by_cases h_15_16 : n ≤ 264
                · have hlen : n - 249 < OEIS_A208249_H1.wC_15.length := by
                    change n - 249 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 249 _ OEIS_A208249_H1.checkC_15 (n - 249) hlen
                  rw [show 249 + (n - 249) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 265 < OEIS_A208249_H1.wC_16.length := by
                    change n - 265 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 265 _ OEIS_A208249_H1.checkC_16 (n - 265) hlen
                  rw [show 265 + (n - 265) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 281 < OEIS_A208249_H1.wC_17.length := by
                  change n - 281 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 281 _ OEIS_A208249_H1.checkC_17 (n - 281) hlen
                rw [show 281 + (n - 281) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
          · by_cases h_18_23 : n ≤ 344
            · by_cases h_18_20 : n ≤ 328
              · by_cases h_18_19 : n ≤ 312
                · have hlen : n - 297 < OEIS_A208249_H1.wC_18.length := by
                    change n - 297 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 297 _ OEIS_A208249_H1.checkC_18 (n - 297) hlen
                  rw [show 297 + (n - 297) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 313 < OEIS_A208249_H1.wC_19.length := by
                    change n - 313 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 313 _ OEIS_A208249_H1.checkC_19 (n - 313) hlen
                  rw [show 313 + (n - 313) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 329 < OEIS_A208249_H1.wC_20.length := by
                  change n - 329 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 329 _ OEIS_A208249_H1.checkC_20 (n - 329) hlen
                rw [show 329 + (n - 329) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
            · by_cases h_21_23 : n ≤ 376
              · by_cases h_21_22 : n ≤ 360
                · have hlen : n - 345 < OEIS_A208249_H1.wC_21.length := by
                    change n - 345 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 345 _ OEIS_A208249_H1.checkC_21 (n - 345) hlen
                  rw [show 345 + (n - 345) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 361 < OEIS_A208249_H1.wC_22.length := by
                    change n - 361 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 361 _ OEIS_A208249_H1.checkC_22 (n - 361) hlen
                  rw [show 361 + (n - 361) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 377 < OEIS_A208249_H1.wC_23.length := by
                  change n - 377 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 377 _ OEIS_A208249_H1.checkC_23 (n - 377) hlen
                rw [show 377 + (n - 377) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
      · by_cases h_24_46 : n ≤ 584
        · by_cases h_24_35 : n ≤ 488
          · by_cases h_24_29 : n ≤ 440
            · by_cases h_24_26 : n ≤ 424
              · by_cases h_24_25 : n ≤ 408
                · have hlen : n - 393 < OEIS_A208249_H1.wC_24.length := by
                    change n - 393 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 393 _ OEIS_A208249_H1.checkC_24 (n - 393) hlen
                  rw [show 393 + (n - 393) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 409 < OEIS_A208249_H1.wC_25.length := by
                    change n - 409 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 409 _ OEIS_A208249_H1.checkC_25 (n - 409) hlen
                  rw [show 409 + (n - 409) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 425 < OEIS_A208249_H1.wC_26.length := by
                  change n - 425 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 425 _ OEIS_A208249_H1.checkC_26 (n - 425) hlen
                rw [show 425 + (n - 425) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
            · by_cases h_27_29 : n ≤ 472
              · by_cases h_27_28 : n ≤ 456
                · have hlen : n - 441 < OEIS_A208249_H1.wC_27.length := by
                    change n - 441 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 441 _ OEIS_A208249_H1.checkC_27 (n - 441) hlen
                  rw [show 441 + (n - 441) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 457 < OEIS_A208249_H1.wC_28.length := by
                    change n - 457 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 457 _ OEIS_A208249_H1.checkC_28 (n - 457) hlen
                  rw [show 457 + (n - 457) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 473 < OEIS_A208249_H1.wC_29.length := by
                  change n - 473 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 473 _ OEIS_A208249_H1.checkC_29 (n - 473) hlen
                rw [show 473 + (n - 473) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
          · by_cases h_30_35 : n ≤ 536
            · by_cases h_30_32 : n ≤ 520
              · by_cases h_30_31 : n ≤ 504
                · have hlen : n - 489 < OEIS_A208249_H1.wC_30.length := by
                    change n - 489 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 489 _ OEIS_A208249_H1.checkC_30 (n - 489) hlen
                  rw [show 489 + (n - 489) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 505 < OEIS_A208249_H1.wC_31.length := by
                    change n - 505 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 505 _ OEIS_A208249_H1.checkC_31 (n - 505) hlen
                  rw [show 505 + (n - 505) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 521 < OEIS_A208249_H1.wC_32.length := by
                  change n - 521 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 521 _ OEIS_A208249_H1.checkC_32 (n - 521) hlen
                rw [show 521 + (n - 521) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
            · by_cases h_33_35 : n ≤ 568
              · by_cases h_33_34 : n ≤ 552
                · have hlen : n - 537 < OEIS_A208249_H1.wC_33.length := by
                    change n - 537 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 537 _ OEIS_A208249_H1.checkC_33 (n - 537) hlen
                  rw [show 537 + (n - 537) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 553 < OEIS_A208249_H1.wC_34.length := by
                    change n - 553 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 553 _ OEIS_A208249_H1.checkC_34 (n - 553) hlen
                  rw [show 553 + (n - 553) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 569 < OEIS_A208249_H1.wC_35.length := by
                  change n - 569 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 569 _ OEIS_A208249_H1.checkC_35 (n - 569) hlen
                rw [show 569 + (n - 569) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
        · by_cases h_36_46 : n ≤ 680
          · by_cases h_36_41 : n ≤ 632
            · by_cases h_36_38 : n ≤ 616
              · by_cases h_36_37 : n ≤ 600
                · have hlen : n - 585 < OEIS_A208249_H1.wC_36.length := by
                    change n - 585 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 585 _ OEIS_A208249_H1.checkC_36 (n - 585) hlen
                  rw [show 585 + (n - 585) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 601 < OEIS_A208249_H1.wC_37.length := by
                    change n - 601 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 601 _ OEIS_A208249_H1.checkC_37 (n - 601) hlen
                  rw [show 601 + (n - 601) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 617 < OEIS_A208249_H1.wC_38.length := by
                  change n - 617 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 617 _ OEIS_A208249_H1.checkC_38 (n - 617) hlen
                rw [show 617 + (n - 617) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
            · by_cases h_39_41 : n ≤ 664
              · by_cases h_39_40 : n ≤ 648
                · have hlen : n - 633 < OEIS_A208249_H1.wC_39.length := by
                    change n - 633 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 633 _ OEIS_A208249_H1.checkC_39 (n - 633) hlen
                  rw [show 633 + (n - 633) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 649 < OEIS_A208249_H1.wC_40.length := by
                    change n - 649 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 649 _ OEIS_A208249_H1.checkC_40 (n - 649) hlen
                  rw [show 649 + (n - 649) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 665 < OEIS_A208249_H1.wC_41.length := by
                  change n - 665 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 665 _ OEIS_A208249_H1.checkC_41 (n - 665) hlen
                rw [show 665 + (n - 665) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
          · by_cases h_42_46 : n ≤ 728
            · by_cases h_42_44 : n ≤ 712
              · by_cases h_42_43 : n ≤ 696
                · have hlen : n - 681 < OEIS_A208249_H1.wC_42.length := by
                    change n - 681 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 681 _ OEIS_A208249_H1.checkC_42 (n - 681) hlen
                  rw [show 681 + (n - 681) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 697 < OEIS_A208249_H1.wC_43.length := by
                    change n - 697 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 697 _ OEIS_A208249_H1.checkC_43 (n - 697) hlen
                  rw [show 697 + (n - 697) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 713 < OEIS_A208249_H1.wC_44.length := by
                  change n - 713 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 713 _ OEIS_A208249_H1.checkC_44 (n - 713) hlen
                rw [show 713 + (n - 713) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
            · by_cases h_45_46 : n ≤ 744
              · have hlen : n - 729 < OEIS_A208249_H1.wC_45.length := by
                  change n - 729 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 729 _ OEIS_A208249_H1.checkC_45 (n - 729) hlen
                rw [show 729 + (n - 729) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 745 < OEIS_A208249_H1.wC_46.length := by
                  change n - 745 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 745 _ OEIS_A208249_H1.checkC_46 (n - 745) hlen
                rw [show 745 + (n - 745) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
    · by_cases h_47_93 : n ≤ 1144
      · by_cases h_47_70 : n ≤ 952
        · by_cases h_47_58 : n ≤ 856
          · by_cases h_47_52 : n ≤ 808
            · by_cases h_47_49 : n ≤ 792
              · by_cases h_47_48 : n ≤ 776
                · have hlen : n - 761 < OEIS_A208249_H1.wC_47.length := by
                    change n - 761 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 761 _ OEIS_A208249_H1.checkC_47 (n - 761) hlen
                  rw [show 761 + (n - 761) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 777 < OEIS_A208249_H1.wC_48.length := by
                    change n - 777 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 777 _ OEIS_A208249_H1.checkC_48 (n - 777) hlen
                  rw [show 777 + (n - 777) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 793 < OEIS_A208249_H1.wC_49.length := by
                  change n - 793 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 793 _ OEIS_A208249_H1.checkC_49 (n - 793) hlen
                rw [show 793 + (n - 793) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
            · by_cases h_50_52 : n ≤ 840
              · by_cases h_50_51 : n ≤ 824
                · have hlen : n - 809 < OEIS_A208249_H1.wC_50.length := by
                    change n - 809 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 809 _ OEIS_A208249_H1.checkC_50 (n - 809) hlen
                  rw [show 809 + (n - 809) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 825 < OEIS_A208249_H1.wC_51.length := by
                    change n - 825 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 825 _ OEIS_A208249_H1.checkC_51 (n - 825) hlen
                  rw [show 825 + (n - 825) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 841 < OEIS_A208249_H1.wC_52.length := by
                  change n - 841 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 841 _ OEIS_A208249_H1.checkC_52 (n - 841) hlen
                rw [show 841 + (n - 841) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
          · by_cases h_53_58 : n ≤ 904
            · by_cases h_53_55 : n ≤ 888
              · by_cases h_53_54 : n ≤ 872
                · have hlen : n - 857 < OEIS_A208249_H1.wC_53.length := by
                    change n - 857 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 857 _ OEIS_A208249_H1.checkC_53 (n - 857) hlen
                  rw [show 857 + (n - 857) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 873 < OEIS_A208249_H1.wC_54.length := by
                    change n - 873 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 873 _ OEIS_A208249_H1.checkC_54 (n - 873) hlen
                  rw [show 873 + (n - 873) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 889 < OEIS_A208249_H1.wC_55.length := by
                  change n - 889 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 889 _ OEIS_A208249_H1.checkC_55 (n - 889) hlen
                rw [show 889 + (n - 889) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
            · by_cases h_56_58 : n ≤ 936
              · by_cases h_56_57 : n ≤ 920
                · have hlen : n - 905 < OEIS_A208249_H1.wC_56.length := by
                    change n - 905 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 905 _ OEIS_A208249_H1.checkC_56 (n - 905) hlen
                  rw [show 905 + (n - 905) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 921 < OEIS_A208249_H1.wC_57.length := by
                    change n - 921 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 921 _ OEIS_A208249_H1.checkC_57 (n - 921) hlen
                  rw [show 921 + (n - 921) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 937 < OEIS_A208249_H1.wC_58.length := by
                  change n - 937 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 937 _ OEIS_A208249_H1.checkC_58 (n - 937) hlen
                rw [show 937 + (n - 937) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
        · by_cases h_59_70 : n ≤ 1048
          · by_cases h_59_64 : n ≤ 1000
            · by_cases h_59_61 : n ≤ 984
              · by_cases h_59_60 : n ≤ 968
                · have hlen : n - 953 < OEIS_A208249_H1.wC_59.length := by
                    change n - 953 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 953 _ OEIS_A208249_H1.checkC_59 (n - 953) hlen
                  rw [show 953 + (n - 953) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 969 < OEIS_A208249_H1.wC_60.length := by
                    change n - 969 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 969 _ OEIS_A208249_H1.checkC_60 (n - 969) hlen
                  rw [show 969 + (n - 969) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 985 < OEIS_A208249_H1.wC_61.length := by
                  change n - 985 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 985 _ OEIS_A208249_H1.checkC_61 (n - 985) hlen
                rw [show 985 + (n - 985) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
            · by_cases h_62_64 : n ≤ 1032
              · by_cases h_62_63 : n ≤ 1016
                · have hlen : n - 1001 < OEIS_A208249_H1.wC_62.length := by
                    change n - 1001 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1001 _ OEIS_A208249_H1.checkC_62 (n - 1001) hlen
                  rw [show 1001 + (n - 1001) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 1017 < OEIS_A208249_H1.wC_63.length := by
                    change n - 1017 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1017 _ OEIS_A208249_H1.checkC_63 (n - 1017) hlen
                  rw [show 1017 + (n - 1017) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 1033 < OEIS_A208249_H1.wC_64.length := by
                  change n - 1033 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 1033 _ OEIS_A208249_H1.checkC_64 (n - 1033) hlen
                rw [show 1033 + (n - 1033) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
          · by_cases h_65_70 : n ≤ 1096
            · by_cases h_65_67 : n ≤ 1080
              · by_cases h_65_66 : n ≤ 1064
                · have hlen : n - 1049 < OEIS_A208249_H1.wC_65.length := by
                    change n - 1049 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1049 _ OEIS_A208249_H1.checkC_65 (n - 1049) hlen
                  rw [show 1049 + (n - 1049) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 1065 < OEIS_A208249_H1.wC_66.length := by
                    change n - 1065 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1065 _ OEIS_A208249_H1.checkC_66 (n - 1065) hlen
                  rw [show 1065 + (n - 1065) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 1081 < OEIS_A208249_H1.wC_67.length := by
                  change n - 1081 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 1081 _ OEIS_A208249_H1.checkC_67 (n - 1081) hlen
                rw [show 1081 + (n - 1081) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
            · by_cases h_68_70 : n ≤ 1128
              · by_cases h_68_69 : n ≤ 1112
                · have hlen : n - 1097 < OEIS_A208249_H1.wC_68.length := by
                    change n - 1097 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1097 _ OEIS_A208249_H1.checkC_68 (n - 1097) hlen
                  rw [show 1097 + (n - 1097) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 1113 < OEIS_A208249_H1.wC_69.length := by
                    change n - 1113 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1113 _ OEIS_A208249_H1.checkC_69 (n - 1113) hlen
                  rw [show 1113 + (n - 1113) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 1129 < OEIS_A208249_H1.wC_70.length := by
                  change n - 1129 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 1129 _ OEIS_A208249_H1.checkC_70 (n - 1129) hlen
                rw [show 1129 + (n - 1129) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
      · by_cases h_71_93 : n ≤ 1336
        · by_cases h_71_82 : n ≤ 1240
          · by_cases h_71_76 : n ≤ 1192
            · by_cases h_71_73 : n ≤ 1176
              · by_cases h_71_72 : n ≤ 1160
                · have hlen : n - 1145 < OEIS_A208249_H1.wC_71.length := by
                    change n - 1145 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1145 _ OEIS_A208249_H1.checkC_71 (n - 1145) hlen
                  rw [show 1145 + (n - 1145) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 1161 < OEIS_A208249_H1.wC_72.length := by
                    change n - 1161 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1161 _ OEIS_A208249_H1.checkC_72 (n - 1161) hlen
                  rw [show 1161 + (n - 1161) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 1177 < OEIS_A208249_H1.wC_73.length := by
                  change n - 1177 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 1177 _ OEIS_A208249_H1.checkC_73 (n - 1177) hlen
                rw [show 1177 + (n - 1177) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
            · by_cases h_74_76 : n ≤ 1224
              · by_cases h_74_75 : n ≤ 1208
                · have hlen : n - 1193 < OEIS_A208249_H1.wC_74.length := by
                    change n - 1193 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1193 _ OEIS_A208249_H1.checkC_74 (n - 1193) hlen
                  rw [show 1193 + (n - 1193) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 1209 < OEIS_A208249_H1.wC_75.length := by
                    change n - 1209 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1209 _ OEIS_A208249_H1.checkC_75 (n - 1209) hlen
                  rw [show 1209 + (n - 1209) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 1225 < OEIS_A208249_H1.wC_76.length := by
                  change n - 1225 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 1225 _ OEIS_A208249_H1.checkC_76 (n - 1225) hlen
                rw [show 1225 + (n - 1225) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
          · by_cases h_77_82 : n ≤ 1288
            · by_cases h_77_79 : n ≤ 1272
              · by_cases h_77_78 : n ≤ 1256
                · have hlen : n - 1241 < OEIS_A208249_H1.wC_77.length := by
                    change n - 1241 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1241 _ OEIS_A208249_H1.checkC_77 (n - 1241) hlen
                  rw [show 1241 + (n - 1241) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 1257 < OEIS_A208249_H1.wC_78.length := by
                    change n - 1257 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1257 _ OEIS_A208249_H1.checkC_78 (n - 1257) hlen
                  rw [show 1257 + (n - 1257) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 1273 < OEIS_A208249_H1.wC_79.length := by
                  change n - 1273 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 1273 _ OEIS_A208249_H1.checkC_79 (n - 1273) hlen
                rw [show 1273 + (n - 1273) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
            · by_cases h_80_82 : n ≤ 1320
              · by_cases h_80_81 : n ≤ 1304
                · have hlen : n - 1289 < OEIS_A208249_H1.wC_80.length := by
                    change n - 1289 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1289 _ OEIS_A208249_H1.checkC_80 (n - 1289) hlen
                  rw [show 1289 + (n - 1289) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 1305 < OEIS_A208249_H1.wC_81.length := by
                    change n - 1305 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1305 _ OEIS_A208249_H1.checkC_81 (n - 1305) hlen
                  rw [show 1305 + (n - 1305) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 1321 < OEIS_A208249_H1.wC_82.length := by
                  change n - 1321 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 1321 _ OEIS_A208249_H1.checkC_82 (n - 1321) hlen
                rw [show 1321 + (n - 1321) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
        · by_cases h_83_93 : n ≤ 1432
          · by_cases h_83_88 : n ≤ 1384
            · by_cases h_83_85 : n ≤ 1368
              · by_cases h_83_84 : n ≤ 1352
                · have hlen : n - 1337 < OEIS_A208249_H1.wC_83.length := by
                    change n - 1337 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1337 _ OEIS_A208249_H1.checkC_83 (n - 1337) hlen
                  rw [show 1337 + (n - 1337) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 1353 < OEIS_A208249_H1.wC_84.length := by
                    change n - 1353 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1353 _ OEIS_A208249_H1.checkC_84 (n - 1353) hlen
                  rw [show 1353 + (n - 1353) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 1369 < OEIS_A208249_H1.wC_85.length := by
                  change n - 1369 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 1369 _ OEIS_A208249_H1.checkC_85 (n - 1369) hlen
                rw [show 1369 + (n - 1369) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
            · by_cases h_86_88 : n ≤ 1416
              · by_cases h_86_87 : n ≤ 1400
                · have hlen : n - 1385 < OEIS_A208249_H1.wC_86.length := by
                    change n - 1385 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1385 _ OEIS_A208249_H1.checkC_86 (n - 1385) hlen
                  rw [show 1385 + (n - 1385) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 1401 < OEIS_A208249_H1.wC_87.length := by
                    change n - 1401 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1401 _ OEIS_A208249_H1.checkC_87 (n - 1401) hlen
                  rw [show 1401 + (n - 1401) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 1417 < OEIS_A208249_H1.wC_88.length := by
                  change n - 1417 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 1417 _ OEIS_A208249_H1.checkC_88 (n - 1417) hlen
                rw [show 1417 + (n - 1417) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
          · by_cases h_89_93 : n ≤ 1480
            · by_cases h_89_91 : n ≤ 1464
              · by_cases h_89_90 : n ≤ 1448
                · have hlen : n - 1433 < OEIS_A208249_H1.wC_89.length := by
                    change n - 1433 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1433 _ OEIS_A208249_H1.checkC_89 (n - 1433) hlen
                  rw [show 1433 + (n - 1433) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 1449 < OEIS_A208249_H1.wC_90.length := by
                    change n - 1449 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1449 _ OEIS_A208249_H1.checkC_90 (n - 1449) hlen
                  rw [show 1449 + (n - 1449) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 1465 < OEIS_A208249_H1.wC_91.length := by
                  change n - 1465 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 1465 _ OEIS_A208249_H1.checkC_91 (n - 1465) hlen
                rw [show 1465 + (n - 1465) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
            · by_cases h_92_93 : n ≤ 1496
              · have hlen : n - 1481 < OEIS_A208249_H1.wC_92.length := by
                  change n - 1481 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 1481 _ OEIS_A208249_H1.checkC_92 (n - 1481) hlen
                rw [show 1481 + (n - 1481) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 1497 < OEIS_A208249_H1.wC_93.length := by
                  change n - 1497 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 1497 _ OEIS_A208249_H1.checkC_93 (n - 1497) hlen
                rw [show 1497 + (n - 1497) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
  · by_cases h_94_186 : n ≤ 2264
    · by_cases h_94_140 : n ≤ 1896
      · by_cases h_94_117 : n ≤ 1704
        · by_cases h_94_105 : n ≤ 1608
          · by_cases h_94_99 : n ≤ 1560
            · by_cases h_94_96 : n ≤ 1544
              · by_cases h_94_95 : n ≤ 1528
                · have hlen : n - 1513 < OEIS_A208249_H1.wC_94.length := by
                    change n - 1513 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1513 _ OEIS_A208249_H1.checkC_94 (n - 1513) hlen
                  rw [show 1513 + (n - 1513) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 1529 < OEIS_A208249_H1.wC_95.length := by
                    change n - 1529 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1529 _ OEIS_A208249_H1.checkC_95 (n - 1529) hlen
                  rw [show 1529 + (n - 1529) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 1545 < OEIS_A208249_H1.wC_96.length := by
                  change n - 1545 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 1545 _ OEIS_A208249_H1.checkC_96 (n - 1545) hlen
                rw [show 1545 + (n - 1545) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
            · by_cases h_97_99 : n ≤ 1592
              · by_cases h_97_98 : n ≤ 1576
                · have hlen : n - 1561 < OEIS_A208249_H1.wC_97.length := by
                    change n - 1561 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1561 _ OEIS_A208249_H1.checkC_97 (n - 1561) hlen
                  rw [show 1561 + (n - 1561) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 1577 < OEIS_A208249_H1.wC_98.length := by
                    change n - 1577 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1577 _ OEIS_A208249_H1.checkC_98 (n - 1577) hlen
                  rw [show 1577 + (n - 1577) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 1593 < OEIS_A208249_H1.wC_99.length := by
                  change n - 1593 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 1593 _ OEIS_A208249_H1.checkC_99 (n - 1593) hlen
                rw [show 1593 + (n - 1593) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
          · by_cases h_100_105 : n ≤ 1656
            · by_cases h_100_102 : n ≤ 1640
              · by_cases h_100_101 : n ≤ 1624
                · have hlen : n - 1609 < OEIS_A208249_H1.wC_100.length := by
                    change n - 1609 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1609 _ OEIS_A208249_H1.checkC_100 (n - 1609) hlen
                  rw [show 1609 + (n - 1609) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 1625 < OEIS_A208249_H1.wC_101.length := by
                    change n - 1625 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1625 _ OEIS_A208249_H1.checkC_101 (n - 1625) hlen
                  rw [show 1625 + (n - 1625) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 1641 < OEIS_A208249_H1.wC_102.length := by
                  change n - 1641 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 1641 _ OEIS_A208249_H1.checkC_102 (n - 1641) hlen
                rw [show 1641 + (n - 1641) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
            · by_cases h_103_105 : n ≤ 1688
              · by_cases h_103_104 : n ≤ 1672
                · have hlen : n - 1657 < OEIS_A208249_H1.wC_103.length := by
                    change n - 1657 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1657 _ OEIS_A208249_H1.checkC_103 (n - 1657) hlen
                  rw [show 1657 + (n - 1657) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 1673 < OEIS_A208249_H1.wC_104.length := by
                    change n - 1673 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1673 _ OEIS_A208249_H1.checkC_104 (n - 1673) hlen
                  rw [show 1673 + (n - 1673) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 1689 < OEIS_A208249_H1.wC_105.length := by
                  change n - 1689 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 1689 _ OEIS_A208249_H1.checkC_105 (n - 1689) hlen
                rw [show 1689 + (n - 1689) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
        · by_cases h_106_117 : n ≤ 1800
          · by_cases h_106_111 : n ≤ 1752
            · by_cases h_106_108 : n ≤ 1736
              · by_cases h_106_107 : n ≤ 1720
                · have hlen : n - 1705 < OEIS_A208249_H1.wC_106.length := by
                    change n - 1705 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1705 _ OEIS_A208249_H1.checkC_106 (n - 1705) hlen
                  rw [show 1705 + (n - 1705) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 1721 < OEIS_A208249_H1.wC_107.length := by
                    change n - 1721 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1721 _ OEIS_A208249_H1.checkC_107 (n - 1721) hlen
                  rw [show 1721 + (n - 1721) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 1737 < OEIS_A208249_H1.wC_108.length := by
                  change n - 1737 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 1737 _ OEIS_A208249_H1.checkC_108 (n - 1737) hlen
                rw [show 1737 + (n - 1737) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
            · by_cases h_109_111 : n ≤ 1784
              · by_cases h_109_110 : n ≤ 1768
                · have hlen : n - 1753 < OEIS_A208249_H1.wC_109.length := by
                    change n - 1753 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1753 _ OEIS_A208249_H1.checkC_109 (n - 1753) hlen
                  rw [show 1753 + (n - 1753) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 1769 < OEIS_A208249_H1.wC_110.length := by
                    change n - 1769 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1769 _ OEIS_A208249_H1.checkC_110 (n - 1769) hlen
                  rw [show 1769 + (n - 1769) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 1785 < OEIS_A208249_H1.wC_111.length := by
                  change n - 1785 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 1785 _ OEIS_A208249_H1.checkC_111 (n - 1785) hlen
                rw [show 1785 + (n - 1785) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
          · by_cases h_112_117 : n ≤ 1848
            · by_cases h_112_114 : n ≤ 1832
              · by_cases h_112_113 : n ≤ 1816
                · have hlen : n - 1801 < OEIS_A208249_H1.wC_112.length := by
                    change n - 1801 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1801 _ OEIS_A208249_H1.checkC_112 (n - 1801) hlen
                  rw [show 1801 + (n - 1801) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 1817 < OEIS_A208249_H1.wC_113.length := by
                    change n - 1817 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1817 _ OEIS_A208249_H1.checkC_113 (n - 1817) hlen
                  rw [show 1817 + (n - 1817) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 1833 < OEIS_A208249_H1.wC_114.length := by
                  change n - 1833 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 1833 _ OEIS_A208249_H1.checkC_114 (n - 1833) hlen
                rw [show 1833 + (n - 1833) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
            · by_cases h_115_117 : n ≤ 1880
              · by_cases h_115_116 : n ≤ 1864
                · have hlen : n - 1849 < OEIS_A208249_H1.wC_115.length := by
                    change n - 1849 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1849 _ OEIS_A208249_H1.checkC_115 (n - 1849) hlen
                  rw [show 1849 + (n - 1849) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 1865 < OEIS_A208249_H1.wC_116.length := by
                    change n - 1865 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1865 _ OEIS_A208249_H1.checkC_116 (n - 1865) hlen
                  rw [show 1865 + (n - 1865) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 1881 < OEIS_A208249_H1.wC_117.length := by
                  change n - 1881 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 1881 _ OEIS_A208249_H1.checkC_117 (n - 1881) hlen
                rw [show 1881 + (n - 1881) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
      · by_cases h_118_140 : n ≤ 2088
        · by_cases h_118_129 : n ≤ 1992
          · by_cases h_118_123 : n ≤ 1944
            · by_cases h_118_120 : n ≤ 1928
              · by_cases h_118_119 : n ≤ 1912
                · have hlen : n - 1897 < OEIS_A208249_H1.wC_118.length := by
                    change n - 1897 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1897 _ OEIS_A208249_H1.checkC_118 (n - 1897) hlen
                  rw [show 1897 + (n - 1897) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 1913 < OEIS_A208249_H1.wC_119.length := by
                    change n - 1913 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1913 _ OEIS_A208249_H1.checkC_119 (n - 1913) hlen
                  rw [show 1913 + (n - 1913) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 1929 < OEIS_A208249_H1.wC_120.length := by
                  change n - 1929 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 1929 _ OEIS_A208249_H1.checkC_120 (n - 1929) hlen
                rw [show 1929 + (n - 1929) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
            · by_cases h_121_123 : n ≤ 1976
              · by_cases h_121_122 : n ≤ 1960
                · have hlen : n - 1945 < OEIS_A208249_H1.wC_121.length := by
                    change n - 1945 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1945 _ OEIS_A208249_H1.checkC_121 (n - 1945) hlen
                  rw [show 1945 + (n - 1945) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 1961 < OEIS_A208249_H1.wC_122.length := by
                    change n - 1961 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1961 _ OEIS_A208249_H1.checkC_122 (n - 1961) hlen
                  rw [show 1961 + (n - 1961) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 1977 < OEIS_A208249_H1.wC_123.length := by
                  change n - 1977 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 1977 _ OEIS_A208249_H1.checkC_123 (n - 1977) hlen
                rw [show 1977 + (n - 1977) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
          · by_cases h_124_129 : n ≤ 2040
            · by_cases h_124_126 : n ≤ 2024
              · by_cases h_124_125 : n ≤ 2008
                · have hlen : n - 1993 < OEIS_A208249_H1.wC_124.length := by
                    change n - 1993 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 1993 _ OEIS_A208249_H1.checkC_124 (n - 1993) hlen
                  rw [show 1993 + (n - 1993) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 2009 < OEIS_A208249_H1.wC_125.length := by
                    change n - 2009 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2009 _ OEIS_A208249_H1.checkC_125 (n - 2009) hlen
                  rw [show 2009 + (n - 2009) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 2025 < OEIS_A208249_H1.wC_126.length := by
                  change n - 2025 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 2025 _ OEIS_A208249_H1.checkC_126 (n - 2025) hlen
                rw [show 2025 + (n - 2025) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
            · by_cases h_127_129 : n ≤ 2072
              · by_cases h_127_128 : n ≤ 2056
                · have hlen : n - 2041 < OEIS_A208249_H1.wC_127.length := by
                    change n - 2041 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2041 _ OEIS_A208249_H1.checkC_127 (n - 2041) hlen
                  rw [show 2041 + (n - 2041) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 2057 < OEIS_A208249_H1.wC_128.length := by
                    change n - 2057 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2057 _ OEIS_A208249_H1.checkC_128 (n - 2057) hlen
                  rw [show 2057 + (n - 2057) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 2073 < OEIS_A208249_H1.wC_129.length := by
                  change n - 2073 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 2073 _ OEIS_A208249_H1.checkC_129 (n - 2073) hlen
                rw [show 2073 + (n - 2073) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
        · by_cases h_130_140 : n ≤ 2184
          · by_cases h_130_135 : n ≤ 2136
            · by_cases h_130_132 : n ≤ 2120
              · by_cases h_130_131 : n ≤ 2104
                · have hlen : n - 2089 < OEIS_A208249_H1.wC_130.length := by
                    change n - 2089 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2089 _ OEIS_A208249_H1.checkC_130 (n - 2089) hlen
                  rw [show 2089 + (n - 2089) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 2105 < OEIS_A208249_H1.wC_131.length := by
                    change n - 2105 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2105 _ OEIS_A208249_H1.checkC_131 (n - 2105) hlen
                  rw [show 2105 + (n - 2105) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 2121 < OEIS_A208249_H1.wC_132.length := by
                  change n - 2121 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 2121 _ OEIS_A208249_H1.checkC_132 (n - 2121) hlen
                rw [show 2121 + (n - 2121) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
            · by_cases h_133_135 : n ≤ 2168
              · by_cases h_133_134 : n ≤ 2152
                · have hlen : n - 2137 < OEIS_A208249_H1.wC_133.length := by
                    change n - 2137 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2137 _ OEIS_A208249_H1.checkC_133 (n - 2137) hlen
                  rw [show 2137 + (n - 2137) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 2153 < OEIS_A208249_H1.wC_134.length := by
                    change n - 2153 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2153 _ OEIS_A208249_H1.checkC_134 (n - 2153) hlen
                  rw [show 2153 + (n - 2153) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 2169 < OEIS_A208249_H1.wC_135.length := by
                  change n - 2169 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 2169 _ OEIS_A208249_H1.checkC_135 (n - 2169) hlen
                rw [show 2169 + (n - 2169) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
          · by_cases h_136_140 : n ≤ 2232
            · by_cases h_136_138 : n ≤ 2216
              · by_cases h_136_137 : n ≤ 2200
                · have hlen : n - 2185 < OEIS_A208249_H1.wC_136.length := by
                    change n - 2185 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2185 _ OEIS_A208249_H1.checkC_136 (n - 2185) hlen
                  rw [show 2185 + (n - 2185) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 2201 < OEIS_A208249_H1.wC_137.length := by
                    change n - 2201 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2201 _ OEIS_A208249_H1.checkC_137 (n - 2201) hlen
                  rw [show 2201 + (n - 2201) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 2217 < OEIS_A208249_H1.wC_138.length := by
                  change n - 2217 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 2217 _ OEIS_A208249_H1.checkC_138 (n - 2217) hlen
                rw [show 2217 + (n - 2217) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
            · by_cases h_139_140 : n ≤ 2248
              · have hlen : n - 2233 < OEIS_A208249_H1.wC_139.length := by
                  change n - 2233 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 2233 _ OEIS_A208249_H1.checkC_139 (n - 2233) hlen
                rw [show 2233 + (n - 2233) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 2249 < OEIS_A208249_H1.wC_140.length := by
                  change n - 2249 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 2249 _ OEIS_A208249_H1.checkC_140 (n - 2249) hlen
                rw [show 2249 + (n - 2249) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
    · by_cases h_141_186 : n ≤ 2632
      · by_cases h_141_163 : n ≤ 2456
        · by_cases h_141_152 : n ≤ 2360
          · by_cases h_141_146 : n ≤ 2312
            · by_cases h_141_143 : n ≤ 2296
              · by_cases h_141_142 : n ≤ 2280
                · have hlen : n - 2265 < OEIS_A208249_H1.wC_141.length := by
                    change n - 2265 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2265 _ OEIS_A208249_H1.checkC_141 (n - 2265) hlen
                  rw [show 2265 + (n - 2265) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 2281 < OEIS_A208249_H1.wC_142.length := by
                    change n - 2281 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2281 _ OEIS_A208249_H1.checkC_142 (n - 2281) hlen
                  rw [show 2281 + (n - 2281) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 2297 < OEIS_A208249_H1.wC_143.length := by
                  change n - 2297 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 2297 _ OEIS_A208249_H1.checkC_143 (n - 2297) hlen
                rw [show 2297 + (n - 2297) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
            · by_cases h_144_146 : n ≤ 2344
              · by_cases h_144_145 : n ≤ 2328
                · have hlen : n - 2313 < OEIS_A208249_H1.wC_144.length := by
                    change n - 2313 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2313 _ OEIS_A208249_H1.checkC_144 (n - 2313) hlen
                  rw [show 2313 + (n - 2313) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 2329 < OEIS_A208249_H1.wC_145.length := by
                    change n - 2329 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2329 _ OEIS_A208249_H1.checkC_145 (n - 2329) hlen
                  rw [show 2329 + (n - 2329) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 2345 < OEIS_A208249_H1.wC_146.length := by
                  change n - 2345 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 2345 _ OEIS_A208249_H1.checkC_146 (n - 2345) hlen
                rw [show 2345 + (n - 2345) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
          · by_cases h_147_152 : n ≤ 2408
            · by_cases h_147_149 : n ≤ 2392
              · by_cases h_147_148 : n ≤ 2376
                · have hlen : n - 2361 < OEIS_A208249_H1.wC_147.length := by
                    change n - 2361 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2361 _ OEIS_A208249_H1.checkC_147 (n - 2361) hlen
                  rw [show 2361 + (n - 2361) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 2377 < OEIS_A208249_H1.wC_148.length := by
                    change n - 2377 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2377 _ OEIS_A208249_H1.checkC_148 (n - 2377) hlen
                  rw [show 2377 + (n - 2377) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 2393 < OEIS_A208249_H1.wC_149.length := by
                  change n - 2393 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 2393 _ OEIS_A208249_H1.checkC_149 (n - 2393) hlen
                rw [show 2393 + (n - 2393) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
            · by_cases h_150_152 : n ≤ 2440
              · by_cases h_150_151 : n ≤ 2424
                · have hlen : n - 2409 < OEIS_A208249_H1.wC_150.length := by
                    change n - 2409 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2409 _ OEIS_A208249_H1.checkC_150 (n - 2409) hlen
                  rw [show 2409 + (n - 2409) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 2425 < OEIS_A208249_H1.wC_151.length := by
                    change n - 2425 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2425 _ OEIS_A208249_H1.checkC_151 (n - 2425) hlen
                  rw [show 2425 + (n - 2425) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 2441 < OEIS_A208249_H1.wC_152.length := by
                  change n - 2441 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 2441 _ OEIS_A208249_H1.checkC_152 (n - 2441) hlen
                rw [show 2441 + (n - 2441) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
        · by_cases h_153_163 : n ≤ 2552
          · by_cases h_153_158 : n ≤ 2504
            · by_cases h_153_155 : n ≤ 2488
              · by_cases h_153_154 : n ≤ 2472
                · have hlen : n - 2457 < OEIS_A208249_H1.wC_153.length := by
                    change n - 2457 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2457 _ OEIS_A208249_H1.checkC_153 (n - 2457) hlen
                  rw [show 2457 + (n - 2457) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 2473 < OEIS_A208249_H1.wC_154.length := by
                    change n - 2473 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2473 _ OEIS_A208249_H1.checkC_154 (n - 2473) hlen
                  rw [show 2473 + (n - 2473) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 2489 < OEIS_A208249_H1.wC_155.length := by
                  change n - 2489 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 2489 _ OEIS_A208249_H1.checkC_155 (n - 2489) hlen
                rw [show 2489 + (n - 2489) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
            · by_cases h_156_158 : n ≤ 2536
              · by_cases h_156_157 : n ≤ 2520
                · have hlen : n - 2505 < OEIS_A208249_H1.wC_156.length := by
                    change n - 2505 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2505 _ OEIS_A208249_H1.checkC_156 (n - 2505) hlen
                  rw [show 2505 + (n - 2505) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 2521 < OEIS_A208249_H1.wC_157.length := by
                    change n - 2521 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2521 _ OEIS_A208249_H1.checkC_157 (n - 2521) hlen
                  rw [show 2521 + (n - 2521) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 2537 < OEIS_A208249_H1.wC_158.length := by
                  change n - 2537 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 2537 _ OEIS_A208249_H1.checkC_158 (n - 2537) hlen
                rw [show 2537 + (n - 2537) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
          · by_cases h_159_163 : n ≤ 2600
            · by_cases h_159_161 : n ≤ 2584
              · by_cases h_159_160 : n ≤ 2568
                · have hlen : n - 2553 < OEIS_A208249_H1.wC_159.length := by
                    change n - 2553 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2553 _ OEIS_A208249_H1.checkC_159 (n - 2553) hlen
                  rw [show 2553 + (n - 2553) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 2569 < OEIS_A208249_H1.wC_160.length := by
                    change n - 2569 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2569 _ OEIS_A208249_H1.checkC_160 (n - 2569) hlen
                  rw [show 2569 + (n - 2569) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 2585 < OEIS_A208249_H1.wC_161.length := by
                  change n - 2585 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 2585 _ OEIS_A208249_H1.checkC_161 (n - 2585) hlen
                rw [show 2585 + (n - 2585) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
            · by_cases h_162_163 : n ≤ 2616
              · have hlen : n - 2601 < OEIS_A208249_H1.wC_162.length := by
                  change n - 2601 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 2601 _ OEIS_A208249_H1.checkC_162 (n - 2601) hlen
                rw [show 2601 + (n - 2601) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 2617 < OEIS_A208249_H1.wC_163.length := by
                  change n - 2617 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 2617 _ OEIS_A208249_H1.checkC_163 (n - 2617) hlen
                rw [show 2617 + (n - 2617) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
      · by_cases h_164_186 : n ≤ 2824
        · by_cases h_164_175 : n ≤ 2728
          · by_cases h_164_169 : n ≤ 2680
            · by_cases h_164_166 : n ≤ 2664
              · by_cases h_164_165 : n ≤ 2648
                · have hlen : n - 2633 < OEIS_A208249_H1.wC_164.length := by
                    change n - 2633 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2633 _ OEIS_A208249_H1.checkC_164 (n - 2633) hlen
                  rw [show 2633 + (n - 2633) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 2649 < OEIS_A208249_H1.wC_165.length := by
                    change n - 2649 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2649 _ OEIS_A208249_H1.checkC_165 (n - 2649) hlen
                  rw [show 2649 + (n - 2649) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 2665 < OEIS_A208249_H1.wC_166.length := by
                  change n - 2665 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 2665 _ OEIS_A208249_H1.checkC_166 (n - 2665) hlen
                rw [show 2665 + (n - 2665) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
            · by_cases h_167_169 : n ≤ 2712
              · by_cases h_167_168 : n ≤ 2696
                · have hlen : n - 2681 < OEIS_A208249_H1.wC_167.length := by
                    change n - 2681 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2681 _ OEIS_A208249_H1.checkC_167 (n - 2681) hlen
                  rw [show 2681 + (n - 2681) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 2697 < OEIS_A208249_H1.wC_168.length := by
                    change n - 2697 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2697 _ OEIS_A208249_H1.checkC_168 (n - 2697) hlen
                  rw [show 2697 + (n - 2697) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 2713 < OEIS_A208249_H1.wC_169.length := by
                  change n - 2713 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 2713 _ OEIS_A208249_H1.checkC_169 (n - 2713) hlen
                rw [show 2713 + (n - 2713) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
          · by_cases h_170_175 : n ≤ 2776
            · by_cases h_170_172 : n ≤ 2760
              · by_cases h_170_171 : n ≤ 2744
                · have hlen : n - 2729 < OEIS_A208249_H1.wC_170.length := by
                    change n - 2729 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2729 _ OEIS_A208249_H1.checkC_170 (n - 2729) hlen
                  rw [show 2729 + (n - 2729) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 2745 < OEIS_A208249_H1.wC_171.length := by
                    change n - 2745 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2745 _ OEIS_A208249_H1.checkC_171 (n - 2745) hlen
                  rw [show 2745 + (n - 2745) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 2761 < OEIS_A208249_H1.wC_172.length := by
                  change n - 2761 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 2761 _ OEIS_A208249_H1.checkC_172 (n - 2761) hlen
                rw [show 2761 + (n - 2761) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
            · by_cases h_173_175 : n ≤ 2808
              · by_cases h_173_174 : n ≤ 2792
                · have hlen : n - 2777 < OEIS_A208249_H1.wC_173.length := by
                    change n - 2777 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2777 _ OEIS_A208249_H1.checkC_173 (n - 2777) hlen
                  rw [show 2777 + (n - 2777) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 2793 < OEIS_A208249_H1.wC_174.length := by
                    change n - 2793 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2793 _ OEIS_A208249_H1.checkC_174 (n - 2793) hlen
                  rw [show 2793 + (n - 2793) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 2809 < OEIS_A208249_H1.wC_175.length := by
                  change n - 2809 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 2809 _ OEIS_A208249_H1.checkC_175 (n - 2809) hlen
                rw [show 2809 + (n - 2809) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
        · by_cases h_176_186 : n ≤ 2920
          · by_cases h_176_181 : n ≤ 2872
            · by_cases h_176_178 : n ≤ 2856
              · by_cases h_176_177 : n ≤ 2840
                · have hlen : n - 2825 < OEIS_A208249_H1.wC_176.length := by
                    change n - 2825 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2825 _ OEIS_A208249_H1.checkC_176 (n - 2825) hlen
                  rw [show 2825 + (n - 2825) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 2841 < OEIS_A208249_H1.wC_177.length := by
                    change n - 2841 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2841 _ OEIS_A208249_H1.checkC_177 (n - 2841) hlen
                  rw [show 2841 + (n - 2841) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 2857 < OEIS_A208249_H1.wC_178.length := by
                  change n - 2857 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 2857 _ OEIS_A208249_H1.checkC_178 (n - 2857) hlen
                rw [show 2857 + (n - 2857) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
            · by_cases h_179_181 : n ≤ 2904
              · by_cases h_179_180 : n ≤ 2888
                · have hlen : n - 2873 < OEIS_A208249_H1.wC_179.length := by
                    change n - 2873 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2873 _ OEIS_A208249_H1.checkC_179 (n - 2873) hlen
                  rw [show 2873 + (n - 2873) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 2889 < OEIS_A208249_H1.wC_180.length := by
                    change n - 2889 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2889 _ OEIS_A208249_H1.checkC_180 (n - 2889) hlen
                  rw [show 2889 + (n - 2889) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 2905 < OEIS_A208249_H1.wC_181.length := by
                  change n - 2905 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 2905 _ OEIS_A208249_H1.checkC_181 (n - 2905) hlen
                rw [show 2905 + (n - 2905) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
          · by_cases h_182_186 : n ≤ 2968
            · by_cases h_182_184 : n ≤ 2952
              · by_cases h_182_183 : n ≤ 2936
                · have hlen : n - 2921 < OEIS_A208249_H1.wC_182.length := by
                    change n - 2921 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2921 _ OEIS_A208249_H1.checkC_182 (n - 2921) hlen
                  rw [show 2921 + (n - 2921) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
                · have hlen : n - 2937 < OEIS_A208249_H1.wC_183.length := by
                    change n - 2937 < 16; omega
                  have hchk := OEIS_A208249_H1.checkBlk_sound 2937 _ OEIS_A208249_H1.checkC_183 (n - 2937) hlen
                  rw [show 2937 + (n - 2937) = n by omega] at hchk
                  exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 2953 < OEIS_A208249_H1.wC_184.length := by
                  change n - 2953 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 2953 _ OEIS_A208249_H1.checkC_184 (n - 2953) hlen
                rw [show 2953 + (n - 2953) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
            · by_cases h_185_186 : n ≤ 2984
              · have hlen : n - 2969 < OEIS_A208249_H1.wC_185.length := by
                  change n - 2969 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 2969 _ OEIS_A208249_H1.checkC_185 (n - 2969) hlen
                rw [show 2969 + (n - 2969) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
              · have hlen : n - 2985 < OEIS_A208249_H1.wC_186.length := by
                  change n - 2985 < 16; omega
                have hchk := OEIS_A208249_H1.checkBlk_sound 2985 _ OEIS_A208249_H1.checkC_186 (n - 2985) hlen
                rw [show 2985 + (n - 2985) = n by omega] at hchk
                exact OEIS_A208249_H1.checkWit_sound hchk
