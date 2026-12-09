-- Credit: @Qwer2077
import OMAReductions.R_oeis_a265652_R1

open OMA.S_oeis_a265652

private def divUnionSum (n k : ℕ) : ℕ :=
  ((List.range (n + 1)).filter (fun d => decide (0 < d) && (decide (n % d = 0) || decide (k % d = 0)))).sum

private lemma divUnionSum_eq_T {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    divUnionSum n k = T n k := by
  unfold divUnionSum T
  have h1 : (n.divisors ∪ k.divisors) =
      (Finset.range (n + 1)).filter (fun d => 0 < d ∧ (n % d = 0 ∨ k % d = 0)) := by
    ext d
    simp only [Finset.mem_union, Nat.mem_divisors, Finset.mem_filter, Finset.mem_range,
      Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro (⟨hdn, hn0⟩ | ⟨hdk, hk0⟩)
      · have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mod_eq_zero hdn) (by omega)
        have hdle : d ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hdn)
        exact ⟨by omega, hdpos, Or.inl hdn⟩
      · have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mod_eq_zero hdk) (by omega)
        have hdle : d ≤ k := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hdk)
        exact ⟨by omega, hdpos, Or.inr hdk⟩
    · rintro ⟨_, hdpos, hdn | hdk⟩
      · exact Or.inl ⟨hdn, by omega⟩
      · exact Or.inr ⟨hdk, by omega⟩
  let l := (List.range (n + 1)).filter
    (fun d => decide (0 < d) && (decide (n % d = 0) || decide (k % d = 0)))
  have h2 : (Finset.range (n + 1)).filter (fun d => 0 < d ∧ (n % d = 0 ∨ k % d = 0)) = l.toFinset := by
    ext d
    simp only [l, List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, Finset.mem_filter, Finset.mem_range]
  have hnd : l.Nodup := List.nodup_range.filter _
  have hsum : ∑ d ∈ l.toFinset, d = (l.map (fun d => d)).sum := List.sum_toFinset (fun d => d) hnd
  have hmap : l.map (fun d => d) = l := List.map_id' l
  rw [h1, h2, hsum, hmap]

private def witnesses : List (ℕ × ℕ) :=
  [(1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (1, 1), (3, 2), (4, 1), (5, 2), (5, 3), (4, 3), (7, 3), (5, 4), (7, 5), (7, 4), (8, 1), (6, 4), (6, 5), (8, 3), (7, 6), (8, 5), (9, 6), (8, 7), (11, 6), (8, 6), (10, 7), (11, 8), (9, 8), (12, 1), (11, 10), (10, 8), (13, 10), (15, 6), (12, 5), (16, 3), (12, 7), (12, 8), (12, 9), (15, 8), (12, 11), (16, 6), (13, 12), (16, 11), (12, 10), (16, 13), (17, 12), (16, 10), (15, 14), (15, 12), (14, 12), (18, 11), (18, 8), (16, 12), (20, 11), (16, 15), (18, 12), (18, 17), (22, 14), (19, 18), (18, 15), (18, 14), (20, 19), (21, 16), (20, 12), (22, 16), (23, 20), (20, 16), (18, 16), (27, 21), (24, 9), (26, 16), (24, 11), (22, 18), (21, 20), (32, 11), (22, 20), (24, 16), (24, 17), (20, 18), (24, 19), (24, 15), (24, 14), (32, 19), (24, 23), (30, 8), (29, 28), (28, 25), (24, 18), (24, 21), (28, 22), (25, 24), (28, 20), (28, 18), (24, 22), (32, 21), (24, 20), (27, 24), (30, 25), (32, 20), (26, 24), (30, 16), (30, 29), (32, 26), (31, 30), (33, 24), (30, 22), (36, 10), (34, 28), (30, 27), (28, 24), (33, 32), (30, 26), (32, 28), (38, 28), (34, 32), (36, 16), (33, 30), (38, 24), (36, 27), (36, 21), (30, 24), (36, 25), (36, 31), (34, 30), (36, 22), (30, 28), (36, 20), (40, 37), (37, 36), (38, 30), (36, 26), (41, 40), (32, 30), (42, 37), (43, 36), (36, 33), (42, 35), (40, 33), (36, 35), (40, 28), (36, 28), (40, 34), (36, 34), (39, 36), (40, 30), (40, 39), (49, 40), (36, 32), (38, 36), (46, 45), (50, 24)]

private def check265 : Bool :=
  (List.range 151).all fun m =>
    decide (m = 0 ∨ m = 2 ∨ m = 5) ||
      let p := witnesses.getD m (1, 1)
      decide (1 ≤ p.2) && decide (p.2 ≤ p.1) && decide (divUnionSum p.1 p.2 = m)

private theorem check265_ok : check265 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a265652_R1.H1 := by
  intro m hle hpos hne2 hne5
  have h := List.all_eq_true.mp check265_ok m (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have h2 : (1 ≤ (witnesses.getD m (1, 1)).2 ∧ (witnesses.getD m (1, 1)).2 ≤ (witnesses.getD m (1, 1)).1) ∧
      divUnionSum (witnesses.getD m (1, 1)).1 (witnesses.getD m (1, 1)).2 = m := by
    rcases h with h1 | h2
    · omega
    · exact h2
  refine ⟨(witnesses.getD m (1, 1)).1, (witnesses.getD m (1, 1)).2, h2.1.1, h2.1.2, ?_⟩
  rw [← divUnionSum_eq_T h2.1.1 h2.1.2]
  exact h2.2
