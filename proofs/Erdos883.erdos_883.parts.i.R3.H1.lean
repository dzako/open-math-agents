import OMAReductions.R_Erdos883_erdos_883_parts_i_R3

-- Step Erdos883.erdos_883.parts.i.R3.H1
-- Credit: @pankajarm (maha1)

namespace OMA.Proof_Erdos883_R3_H1

private def E_list (n : ℕ) : List ℕ :=
  ((List.range n).map (· + 1)).filter (fun v => v % 2 == 0 || v % 3 == 0)

private def O_list (n : ℕ) : List ℕ :=
  [5, 7, 11, 13, 25].filter (fun u => decide (u ≤ n))

private def possHoles (n : ℕ) (ao : List ℕ) : List ℕ :=
  (E_list n).filter fun v =>
    ao.all fun u =>
      (E_list n ++ ao).any fun z =>
        z != u && z != v && Nat.gcd v z == 1 && Nat.gcd u z != 1

private def sublistsOfLen : List ℕ → ℕ → List (List ℕ)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | x :: xs, m + 1 => (sublistsOfLen xs m).map (x :: ·) ++ sublistsOfLen xs (m + 1)

private def maskOfList (L : List ℕ) : ℕ :=
  L.foldl (fun acc x => acc ||| (1 <<< x)) 0

private def allDistinct (c : List ℕ) : Bool :=
  (List.range c.length).all fun i =>
    (List.range c.length).all fun j =>
      i == j || c.getD i 0 != c.getD j 0

private def validCycle (c : List ℕ) (len : ℕ) : Bool :=
  c.length == len && allDistinct c &&
  (List.range len).all fun i =>
    Nat.gcd (c.getD i 0) (c.getD ((i + 1) % len) 0) == 1

private def cycleTable : ℕ → List (List ℕ)
  | 3 => [
    [25, 12, 5, 21, 22, 15, 14],
    [7, 10, 21, 20, 9, 16, 15],
    [25, 4, 15, 8, 9, 20, 3],
    [11, 2, 13, 4, 15, 8, 21],
    [5, 18, 11, 15, 8, 3, 4],
    [7, 10, 3, 20, 21, 2, 15],
    [5, 2, 9, 4, 13, 15, 8],
    [25, 2, 15, 11, 10, 21, 4],
    [11, 24, 25, 13, 4, 15, 8],
    [25, 6, 13, 16, 15, 4, 21],
    [7, 20, 21, 16, 15, 8, 5],
    [7, 20, 3, 16, 21, 2, 9],
    [5, 6, 11, 9, 16, 15, 2],
    [13, 6, 5, 2, 15, 22, 3],
    [13, 6, 11, 2, 21, 26, 3],
    [5, 2, 3, 4, 7, 15, 8],
    [5, 2, 7, 4, 15, 8, 9],
    [11, 6, 7, 2, 9, 10, 21],
    [11, 14, 9, 22, 3, 16, 15]
  ]
  | 4 => [
    [25, 18, 5, 9, 10, 21, 4, 15, 14],
    [5, 21, 10, 7, 20, 3, 14, 15, 16],
    [25, 14, 15, 7, 20, 3, 22, 21, 8],
    [5, 8, 3, 16, 15, 22, 25, 2, 21],
    [7, 12, 25, 9, 10, 21, 16, 15, 2],
    [5, 21, 20, 7, 22, 15, 8, 9, 2],
    [25, 24, 5, 2, 15, 22, 3, 20, 9],
    [5, 2, 11, 4, 15, 8, 21, 25, 6],
    [7, 2, 3, 4, 9, 8, 11, 21, 10],
    [7, 2, 3, 4, 11, 8, 21, 16, 15],
    [5, 2, 9, 4, 11, 15, 8, 25, 6],
    [5, 2, 9, 4, 11, 8, 15, 16, 21],
    [5, 2, 3, 4, 9, 8, 11, 15, 14],
    [5, 2, 7, 4, 15, 8, 21, 25, 6],
    [5, 2, 7, 4, 11, 8, 15, 16, 21],
    [11, 2, 3, 4, 15, 8, 21, 16, 25],
    [5, 2, 3, 4, 11, 8, 15, 16, 21],
    [5, 2, 3, 4, 11, 15, 8, 25, 6],
    [7, 2, 11, 4, 15, 8, 21, 16, 25],
    [7, 2, 9, 4, 11, 8, 21, 16, 15],
    [11, 2, 9, 4, 15, 8, 21, 16, 25],
    [11, 2, 3, 4, 9, 8, 15, 14, 25],
    [7, 2, 3, 4, 9, 8, 13, 21, 10],
    [5, 2, 3, 4, 13, 8, 15, 16, 21],
    [5, 2, 3, 4, 11, 6, 13, 15, 8],
    [13, 2, 3, 4, 9, 8, 15, 14, 25],
    [7, 2, 3, 4, 13, 8, 21, 16, 15],
    [5, 2, 9, 4, 13, 8, 15, 16, 21],
    [5, 2, 3, 4, 9, 8, 13, 15, 14],
    [5, 2, 9, 4, 11, 6, 13, 15, 8],
    [11, 2, 13, 4, 15, 8, 21, 16, 25],
    [11, 2, 3, 4, 13, 8, 15, 16, 21],
    [13, 2, 3, 4, 15, 8, 21, 16, 25],
    [11, 2, 3, 4, 13, 6, 25, 8, 15],
    [5, 2, 13, 4, 15, 8, 21, 25, 6],
    [5, 2, 11, 4, 13, 8, 15, 16, 21],
    [5, 2, 11, 4, 13, 15, 8, 25, 6],
    [5, 2, 3, 4, 13, 15, 8, 25, 6],
    [7, 2, 13, 4, 15, 8, 21, 16, 25],
    [7, 2, 11, 4, 13, 8, 21, 16, 15],
    [7, 2, 3, 4, 11, 6, 13, 21, 8],
    [5, 2, 7, 4, 13, 8, 15, 16, 21],
    [7, 2, 9, 4, 13, 8, 21, 16, 15],
    [11, 2, 9, 4, 13, 8, 15, 16, 21],
    [13, 2, 9, 4, 15, 8, 21, 16, 25],
    [11, 2, 9, 4, 13, 6, 25, 8, 15],
    [11, 2, 3, 4, 9, 8, 13, 10, 21],
    [11, 2, 3, 4, 9, 8, 13, 14, 15],
    [5, 2, 9, 4, 13, 15, 8, 25, 6],
    [7, 2, 9, 4, 11, 6, 13, 21, 8]
  ]
  | 5 => [
    [5, 18, 25, 28, 27, 14, 15, 22, 9, 20, 21],
    [7, 10, 3, 28, 15, 14, 5, 16, 21, 20, 9],
    [7, 10, 3, 26, 25, 28, 27, 20, 21, 8, 15],
    [5, 12, 25, 26, 9, 4, 15, 2, 21, 20, 3],
    [5, 24, 7, 12, 25, 28, 15, 2, 27, 4, 21],
    [7, 2, 3, 4, 9, 10, 21, 16, 15, 14, 25],
    [5, 26, 27, 22, 21, 10, 7, 4, 15, 14, 3],
    [25, 16, 7, 27, 26, 9, 8, 15, 2, 21, 4],
    [7, 2, 9, 4, 11, 6, 25, 8, 21, 16, 15],
    [5, 8, 9, 26, 25, 2, 15, 14, 3, 10, 27],
    [5, 3, 16, 25, 14, 15, 28, 27, 8, 21, 22],
    [5, 2, 3, 4, 11, 6, 13, 15, 8, 25, 12],
    [7, 2, 3, 4, 11, 6, 25, 8, 21, 16, 15],
    [5, 2, 9, 4, 11, 6, 25, 8, 15, 14, 27],
    [5, 2, 9, 4, 11, 6, 25, 8, 15, 16, 21],
    [5, 2, 3, 4, 11, 8, 15, 14, 27, 10, 21],
    [5, 2, 3, 4, 11, 6, 25, 8, 15, 14, 27],
    [5, 2, 3, 4, 11, 6, 25, 8, 15, 16, 21],
    [5, 2, 3, 4, 9, 8, 11, 14, 15, 16, 27],
    [5, 2, 3, 4, 9, 8, 11, 14, 15, 16, 21],
    [5, 2, 3, 4, 9, 8, 11, 15, 14, 25, 6],
    [5, 2, 7, 4, 9, 8, 15, 14, 25, 16, 21],
    [25, 4, 15, 16, 7, 12, 5, 26, 3, 8, 21],
    [5, 4, 9, 20, 21, 16, 27, 22, 15, 7, 18],
    [5, 2, 7, 4, 11, 6, 25, 8, 15, 16, 21],
    [11, 2, 3, 4, 13, 6, 25, 8, 15, 14, 27],
    [11, 2, 3, 4, 13, 6, 25, 8, 15, 16, 21],
    [5, 2, 7, 4, 13, 6, 25, 8, 15, 16, 21],
    [11, 2, 3, 4, 9, 8, 13, 6, 25, 14, 15],
    [7, 2, 13, 4, 15, 8, 21, 10, 27, 14, 25],
    [5, 2, 3, 4, 7, 6, 11, 8, 15, 16, 21],
    [7, 2, 9, 4, 13, 6, 25, 8, 21, 16, 15],
    [5, 2, 13, 4, 15, 8, 21, 10, 27, 25, 6],
    [7, 2, 3, 4, 13, 6, 25, 8, 21, 16, 15],
    [5, 2, 9, 4, 13, 6, 25, 8, 15, 14, 27],
    [5, 2, 9, 4, 13, 6, 25, 8, 15, 16, 21],
    [7, 2, 11, 4, 13, 6, 25, 8, 21, 16, 15],
    [5, 2, 3, 4, 13, 6, 25, 8, 15, 14, 27],
    [5, 2, 3, 4, 13, 6, 25, 8, 15, 16, 21],
    [5, 2, 3, 4, 9, 8, 13, 15, 14, 25, 6],
    [5, 2, 11, 4, 13, 6, 25, 8, 15, 14, 27],
    [5, 2, 11, 4, 13, 6, 25, 8, 15, 16, 21],
    [7, 2, 3, 4, 11, 6, 13, 8, 21, 10, 27],
    [7, 2, 3, 4, 11, 6, 13, 8, 21, 16, 15],
    [5, 2, 9, 4, 11, 6, 13, 15, 8, 25, 12],
    [7, 2, 3, 4, 9, 8, 11, 6, 13, 21, 10],
    [11, 2, 9, 4, 13, 8, 15, 14, 27, 10, 21],
    [11, 2, 9, 4, 15, 8, 21, 10, 27, 14, 25],
    [13, 2, 9, 4, 15, 8, 21, 10, 27, 14, 25],
    [11, 2, 13, 4, 15, 8, 21, 10, 27, 14, 25],
    [5, 2, 3, 4, 11, 6, 13, 8, 15, 14, 27],
    [5, 2, 3, 4, 11, 6, 13, 8, 15, 16, 21],
    [11, 2, 9, 4, 13, 6, 25, 8, 15, 14, 27],
    [11, 2, 9, 4, 13, 6, 25, 8, 15, 16, 21],
    [13, 2, 3, 4, 9, 8, 15, 14, 25, 16, 27],
    [13, 2, 3, 4, 9, 8, 15, 14, 25, 16, 21],
    [11, 2, 3, 4, 13, 8, 15, 14, 27, 10, 21],
    [11, 2, 3, 4, 15, 8, 21, 10, 27, 14, 25],
    [11, 2, 3, 4, 9, 8, 13, 10, 21, 16, 27],
    [11, 2, 3, 4, 9, 8, 13, 10, 27, 14, 15],
    [11, 2, 3, 4, 9, 8, 13, 10, 21, 16, 15],
    [11, 2, 3, 4, 9, 8, 15, 14, 25, 16, 27],
    [11, 2, 3, 4, 9, 8, 15, 14, 25, 16, 21],
    [13, 2, 3, 4, 15, 8, 21, 10, 27, 14, 25],
    [5, 2, 3, 4, 9, 8, 11, 6, 13, 15, 14],
    [5, 2, 9, 4, 11, 8, 15, 14, 27, 10, 21],
    [5, 2, 9, 4, 13, 8, 15, 14, 27, 10, 21],
    [5, 2, 11, 4, 13, 8, 15, 14, 27, 10, 21],
    [5, 2, 9, 4, 11, 6, 13, 8, 15, 14, 27],
    [5, 2, 9, 4, 11, 6, 13, 8, 15, 16, 21],
    [5, 2, 11, 4, 15, 8, 21, 10, 27, 25, 6],
    [5, 2, 3, 4, 13, 8, 15, 14, 27, 10, 21],
    [5, 2, 3, 4, 9, 8, 13, 14, 15, 16, 27],
    [5, 2, 3, 4, 9, 8, 13, 14, 15, 16, 21],
    [5, 2, 3, 4, 7, 6, 13, 8, 15, 16, 21],
    [5, 2, 7, 4, 11, 6, 13, 8, 15, 16, 21],
    [7, 2, 9, 4, 11, 8, 15, 16, 21, 10, 27],
    [7, 2, 9, 4, 13, 8, 15, 16, 21, 10, 27],
    [7, 2, 11, 4, 13, 8, 15, 16, 21, 10, 27],
    [7, 2, 9, 4, 11, 6, 13, 8, 21, 10, 27],
    [7, 2, 9, 4, 11, 6, 13, 8, 21, 16, 15],
    [7, 2, 11, 4, 15, 8, 21, 10, 27, 14, 25],
    [7, 2, 3, 4, 11, 8, 15, 16, 21, 10, 27],
    [7, 2, 3, 4, 9, 8, 11, 10, 21, 16, 27],
    [7, 2, 3, 4, 9, 8, 11, 10, 21, 16, 15],
    [7, 2, 3, 4, 13, 8, 15, 16, 21, 10, 27],
    [7, 2, 3, 4, 9, 8, 13, 10, 21, 16, 27],
    [7, 2, 3, 4, 9, 8, 13, 10, 21, 16, 15],
    [5, 2, 7, 4, 11, 8, 15, 14, 27, 10, 21],
    [5, 2, 7, 4, 9, 8, 11, 14, 15, 16, 21],
    [5, 2, 7, 4, 13, 8, 15, 14, 27, 10, 21],
    [5, 2, 7, 4, 9, 8, 13, 14, 15, 16, 21]
  ]
  | _ => []

private def checkCase (n k : ℕ) : Bool :=
  let tmasks := (cycleTable k).map maskOfList
  ((O_list n).sublists.filter (fun ao => decide (2 ≤ ao.length))).all fun ao =>
    (sublistsOfLen (possHoles n ao) (ao.length - 1)).all fun holes =>
      let am := maskOfList (ao ++ (E_list n).filter (fun v => !holes.contains v))
      tmasks.any fun cm => (cm &&& am) == cm

private lemma tables_valid :
    (cycleTable 3).all (fun c => validCycle c 7) = true ∧
    (cycleTable 4).all (fun c => validCycle c 9) = true ∧
    (cycleTable 5).all (fun c => validCycle c 11) = true := by
  decide

private lemma all_cases_covered :
    ((List.range 32).filter (fun n => decide (18 ≤ n))).all (fun n =>
      ([3, 4, 5].filter (fun k => decide (6 * k ≤ n))).all (fun k =>
        checkCase n k)) = true := by
  decide

private lemma card_E_eq :
    ∀ n < 32, ((Finset.Icc 1 n).filter (fun v => 2 ∣ v ∨ 3 ∣ v)).card =
      n / 2 + n / 3 - n / 6 := by
  decide

private lemma only_five_bad_bool :
    ((List.range 32).all fun u =>
      (List.range 32).all fun z =>
        if 1 ≤ u ∧ ¬ (u % 2 = 0 ∨ u % 3 = 0) ∧ 1 ≤ z ∧ z ≠ u ∧ Nat.gcd u z ≠ 1 then
          u == 5 || u == 7 || u == 11 || u == 13 || u == 25
        else true) = true := by
  decide

private lemma only_five_bad (u : ℕ) (hu : u < 32) (z : ℕ) (hz : z < 32)
    (hu1 : 1 ≤ u) (hnot : ¬ (2 ∣ u ∨ 3 ∣ u)) (hz1 : 1 ≤ z) (hzu : z ≠ u) (hnc : ¬ u.Coprime z) :
    u = 5 ∨ u = 7 ∨ u = 11 ∨ u = 13 ∨ u = 25 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp only_five_bad_bool u (List.mem_range.mpr hu))
    z (List.mem_range.mpr hz)
  have hcond : 1 ≤ u ∧ ¬ (u % 2 = 0 ∨ u % 3 = 0) ∧ 1 ≤ z ∧ z ≠ u ∧ Nat.gcd u z ≠ 1 := by
    refine ⟨hu1, ?_, hz1, hzu, ?_⟩
    · intro hmod
      apply hnot
      rcases hmod with h2 | h3
      · exact Or.inl (Nat.dvd_of_mod_eq_zero h2)
      · exact Or.inr (Nat.dvd_of_mod_eq_zero h3)
    · intro hg
      exact hnc (Nat.coprime_iff_gcd_eq_one.mpr hg)
  rw [if_pos hcond] at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  tauto

private lemma E_list_nodup : ∀ n < 32, (E_list n).Nodup := by
  decide

private lemma O_list_nodup : ∀ n < 32, (O_list n).Nodup := by
  decide

private lemma mem_E_list {n v : ℕ} :
    v ∈ E_list n ↔ 1 ≤ v ∧ v ≤ n ∧ (2 ∣ v ∨ 3 ∣ v) := by
  simp only [E_list, List.mem_filter, List.mem_map, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hd⟩
    exact ⟨by omega, by omega, hd⟩
  · rintro ⟨h1, h2, hd⟩
    exact ⟨⟨v - 1, by omega, by omega⟩, hd⟩

private lemma mem_O_list {n u : ℕ} :
    u ∈ O_list n ↔ u ≤ n ∧ (u = 5 ∨ u = 7 ∨ u = 11 ∨ u = 13 ∨ u = 25) := by
  simp only [O_list, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
    decide_eq_true_eq]
  tauto

private lemma filter_sublist_filter {l : List ℕ} {p q : ℕ → Bool}
    (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).Sublist (l.filter q) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.filter_cons]
    by_cases hp : p x = true
    · have hq : q x = true := h x (List.mem_cons_self ..) hp
      simp only [hp, hq, ↓reduceIte]
      exact List.Sublist.cons_cons x ih'
    · have hpf : p x = false := Bool.eq_false_iff.mpr hp
      simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      by_cases hq : q x = true
      · simp only [hq, ↓reduceIte]
        exact List.Sublist.cons x ih'
      · have hqf : q x = false := Bool.eq_false_iff.mpr hq
        simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        exact ih'

private lemma mem_sublistsOfLen {l s : List ℕ} {m : ℕ}
    (hsub : s.Sublist l) (hlen : s.length = m) : s ∈ sublistsOfLen l m := by
  induction hsub generalizing m with
  | slnil =>
    subst hlen; simp [sublistsOfLen]
  | cons x h ih =>
    cases m with
    | zero =>
      rw [List.length_eq_zero_iff.mp hlen]
      simp [sublistsOfLen]
    | succ m' =>
      simp only [sublistsOfLen, List.mem_append]
      exact Or.inr (ih hlen)
  | cons_cons x h ih =>
    cases m with
    | zero => simp at hlen
    | succ m' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [sublistsOfLen, List.mem_append, List.mem_map]
      exact Or.inl ⟨_, ih hlen, rfl⟩

private lemma testBit_foldl_or (L : List ℕ) (acc x : ℕ) :
    (L.foldl (fun a y => a ||| (1 <<< y)) acc).testBit x =
      (acc.testBit x || L.any (fun y => y == x)) := by
  induction L generalizing acc with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, Nat.testBit_shiftLeft, List.any_cons]
    have htb : (1 : ℕ).testBit (x - y) = decide (x - y = 0) := by
      rw [Bool.eq_iff_iff]; simp [Nat.testBit_one_eq_true_iff_self_eq_zero]
    rw [htb]
    by_cases hxy : y = x
    · subst hxy; simp
    · have h1 : (decide (y ≤ x) && decide (x - y = 0)) = false := by
        by_cases hle : y ≤ x
        · have hne : x - y ≠ 0 := by omega
          simp [hle, hne]
        · simp [hle]
      have h2 : (y == x) = false := beq_false_of_ne hxy
      simp [h1, h2]

private lemma testBit_maskOfList (L : List ℕ) (x : ℕ) :
    (maskOfList L).testBit x = L.any (fun y => y == x) := by
  unfold maskOfList
  rw [testBit_foldl_or, Nat.zero_testBit, Bool.false_or]

private lemma mem_of_mask_and {c L : List ℕ}
    (h : (maskOfList c &&& maskOfList L) = maskOfList c) {x : ℕ} (hx : x ∈ c) : x ∈ L := by
  have h1 : (maskOfList c).testBit x = true := by
    rw [testBit_maskOfList, List.any_eq_true]
    exact ⟨x, hx, beq_self_eq_true x⟩
  have h2 : (maskOfList c &&& maskOfList L).testBit x = true := by
    rw [h]; exact h1
  rw [Nat.testBit_and, h1, Bool.true_and, testBit_maskOfList, List.any_eq_true] at h2
  obtain ⟨y, hy, hyx⟩ := h2
  rw [beq_iff_eq] at hyx
  rwa [← hyx]

private lemma exists_cycle_of_valid {A : Finset ℕ} {k : ℕ} {c : List ℕ}
    (hc : validCycle c (2 * k + 1) = true) (hmem : ∀ x ∈ c, x ∈ A) :
    ∃ f : Fin (2 * k + 1) → ℕ, Function.Injective f ∧ (∀ i, f i ∈ A) ∧
      ∀ i j : Fin (2 * k + 1), (i.val + 1) % (2 * k + 1) = j.val → (f i).Coprime (f j) := by
  simp only [validCycle, allDistinct, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, bne_iff_ne] at hc
  obtain ⟨⟨hlen, hdist⟩, hcop⟩ := hc
  refine ⟨fun i => c.getD i.val 0, ?_, ?_, ?_⟩
  · intro i j hij
    have hi : i.val < c.length := by omega
    have hj : j.val < c.length := by omega
    rcases hdist i.val hi j.val hj with heq | hne
    · exact Fin.ext heq
    · exact absurd hij hne
  · intro i
    dsimp only
    have hi : i.val < c.length := by omega
    rw [List.getD_eq_getElem _ _ hi]
    exact hmem _ (List.getElem_mem hi)
  · intro i j hij
    have h1 := hcop i.val i.isLt
    rw [hij] at h1
    exact Nat.coprime_iff_gcd_eq_one.mpr h1

end OMA.Proof_Erdos883_R3_H1

open OMA.Proof_Erdos883_R3_H1 in
theorem OMA.solution : OMA.R_Erdos883_erdos_883_parts_i_R3.H1 := by
  intro n hn A hA hAcard k hk h6k hnostd hswap
  classical
  have hn18 : 18 ≤ n := by omega
  have hk_cases : k = 3 ∨ k = 4 ∨ k = 5 := by omega
  let E : Finset ℕ := (Finset.Icc 1 n).filter (fun v => 2 ∣ v ∨ 3 ∣ v)
  have hEcard : E.card = n / 2 + n / 3 - n / 6 := card_E_eq n hn
  have hhole_ex : ∃ v₀ ∈ E, v₀ ∉ A := by
    by_contra hno
    push Not at hno
    apply hnostd
    refine ⟨hno 2 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Or.inl ⟨1, rfl⟩⟩),
      ?_, ?_⟩
    · intro i hi
      exact hno (6 * i + 3) (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Or.inr ⟨2 * i + 1, by omega⟩⟩)
    · intro i hi
      by_cases h5 : (6 * i + 4) % 5 = 0
      · simp only [h5, ↓reduceIte]
        exact hno (6 * i + 8) (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Or.inl ⟨3 * i + 4, by omega⟩⟩)
      · simp only [h5, ↓reduceIte]
        exact hno (6 * i + 4) (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Or.inl ⟨3 * i + 2, by omega⟩⟩)
  obtain ⟨v₀, hv₀E, hv₀A⟩ := hhole_ex
  have hAO_sub : ∀ u ∈ A \ E, u ∈ O_list n := by
    intro u hu
    rw [Finset.mem_sdiff] at hu
    have huIcc := Finset.mem_Icc.mp (hA hu.1)
    have hu_not : ¬ (2 ∣ u ∨ 3 ∣ u) := fun h => hu.2 (Finset.mem_filter.mpr ⟨hA hu.1, h⟩)
    obtain ⟨z, hzA, hzu, _, hnc⟩ := hswap u hu.1 hu_not v₀ hv₀E hv₀A
    have hzIcc := Finset.mem_Icc.mp (hA hzA)
    have hfive := only_five_bad u (by omega) z (by omega) huIcc.1 hu_not hzIcc.1 hzu hnc
    exact mem_O_list.mpr ⟨huIcc.2, hfive⟩
  let ao : List ℕ := (O_list n).filter (fun u => decide (u ∈ A))
  let holes : List ℕ := (E_list n).filter (fun v => decide (v ∉ A))
  have hao_sub : ao.Sublist (O_list n) := List.filter_sublist
  have hao_nodup : ao.Nodup := (O_list_nodup n hn).filter _
  have hholes_nodup : holes.Nodup := (E_list_nodup n hn).filter _
  have hao_finset : ao.toFinset = A \ E := by
    ext u
    simp only [ao, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_sdiff]
    constructor
    · rintro ⟨huO, huA⟩
      have hu5 := (mem_O_list.mp huO).2
      refine ⟨huA, fun huE => ?_⟩
      have hd := (Finset.mem_filter.mp huE).2
      omega
    · intro hu
      exact ⟨hAO_sub u (Finset.mem_sdiff.mpr hu), hu.1⟩
  have hholes_finset : holes.toFinset = E \ A := by
    ext v
    simp only [holes, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_sdiff,
      mem_E_list, E, Finset.mem_filter, Finset.mem_Icc]
    tauto
  have hao_len : ao.length = (A \ E).card := by
    rw [← hao_finset, List.toFinset_card_of_nodup hao_nodup]
  have hholes_len : holes.length = (E \ A).card := by
    rw [← hholes_finset, List.toFinset_card_of_nodup hholes_nodup]
  have hcard_rel : (A \ E).card = (E \ A).card + 1 := by
    have h1 : (A ∩ E).card + (A \ E).card = A.card := Finset.card_inter_add_card_sdiff A E
    have h2 : (E ∩ A).card + (E \ A).card = E.card := Finset.card_inter_add_card_sdiff E A
    rw [Finset.inter_comm] at h2
    omega
  have hholes_pos : 1 ≤ holes.length := by
    rw [hholes_len]
    exact Finset.card_pos.mpr ⟨v₀, Finset.mem_sdiff.mpr ⟨hv₀E, hv₀A⟩⟩
  have hao_ge2 : 2 ≤ ao.length := by omega
  have hholes_eq : holes.length = ao.length - 1 := by omega
  have hholes_sub : holes.Sublist (possHoles n ao) := by
    apply filter_sublist_filter
    intro v hvE hvnotA
    rw [decide_eq_true_eq] at hvnotA
    have hvE' : v ∈ E := by
      have hv := mem_E_list.mp hvE
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hv.1, hv.2.1⟩, hv.2.2⟩
    rw [List.all_eq_true]
    intro u hu_ao
    have hu_diff : u ∈ A \ E := by
      rw [← hao_finset, List.mem_toFinset]; exact hu_ao
    rw [Finset.mem_sdiff] at hu_diff
    have hu_not : ¬ (2 ∣ u ∨ 3 ∣ u) := fun h => hu_diff.2 (Finset.mem_filter.mpr ⟨hA hu_diff.1, h⟩)
    obtain ⟨z, hzA, hzu, hvz, huz⟩ := hswap u hu_diff.1 hu_not v hvE' hvnotA
    rw [List.any_eq_true]
    refine ⟨z, ?_, ?_⟩
    · rw [List.mem_append]
      by_cases hzE : z ∈ E
      · left
        have hz := Finset.mem_filter.mp hzE
        have hzI := Finset.mem_Icc.mp hz.1
        exact mem_E_list.mpr ⟨hzI.1, hzI.2, hz.2⟩
      · right
        have hzAO : z ∈ A \ E := Finset.mem_sdiff.mpr ⟨hzA, hzE⟩
        rw [← hao_finset, List.mem_toFinset] at hzAO
        exact hzAO
    · have hzv : z ≠ v := fun h => hvnotA (h ▸ hzA)
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
      exact ⟨⟨⟨hzu, hzv⟩, Nat.coprime_iff_gcd_eq_one.mp hvz⟩,
        fun hg => huz (Nat.coprime_iff_gcd_eq_one.mpr hg)⟩
  have hcov := all_cases_covered
  rw [List.all_eq_true] at hcov
  have hn_mem : n ∈ (List.range 32).filter (fun n => decide (18 ≤ n)) := by
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨hn, hn18⟩
  have hk_cov := hcov n hn_mem
  rw [List.all_eq_true] at hk_cov
  have hk_mem : k ∈ [3, 4, 5].filter (fun k => decide (6 * k ≤ n)) := by
    simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
    exact ⟨hk_cases, h6k⟩
  have hcase := hk_cov k hk_mem
  simp only [checkCase, List.all_eq_true] at hcase
  have hao_mem : ao ∈ (O_list n).sublists.filter (fun ao => decide (2 ≤ ao.length)) := by
    simp only [List.mem_filter, List.mem_sublists, decide_eq_true_eq]
    exact ⟨hao_sub, hao_ge2⟩
  have hcase2 := hcase ao hao_mem
  have hholes_mem : holes ∈ sublistsOfLen (possHoles n ao) (ao.length - 1) :=
    mem_sublistsOfLen hholes_sub hholes_eq
  have hcase3 := hcase2 holes hholes_mem
  rw [List.any_eq_true] at hcase3
  obtain ⟨cm, hcm_mem, hcm_and⟩ := hcase3
  rw [List.mem_map] at hcm_mem
  obtain ⟨c, hc_mem, rfl⟩ := hcm_mem
  rw [beq_iff_eq] at hcm_and
  have hc_valid : validCycle c (2 * k + 1) = true := by
    rcases tables_valid with ⟨h3, h4, h5⟩
    rcases hk_cases with rfl | rfl | rfl
    · exact (List.all_eq_true.mp h3) c hc_mem
    · exact (List.all_eq_true.mp h4) c hc_mem
    · exact (List.all_eq_true.mp h5) c hc_mem
  apply exists_cycle_of_valid hc_valid
  intro x hx
  have hxL := mem_of_mask_and hcm_and hx
  rw [List.mem_append] at hxL
  rcases hxL with hxao | hxE
  · have : x ∈ A \ E := by rw [← hao_finset, List.mem_toFinset]; exact hxao
    exact (Finset.mem_sdiff.mp this).1
  · simp only [List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at hxE
    by_contra hxnotA
    exact hxE.2 (List.mem_filter.mpr ⟨hxE.1, decide_eq_true hxnotA⟩)
