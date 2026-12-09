import OMAReductions.R_oeis_a228730_R1

/-!
# `oeis-a228730.R1.H1`: omitted patterns translate arbitrarily far

SOURCE PATHS.  The greedy/prefix auxiliary material in this file — `pre`/`a` bookkeeping,
`pb_a_injective`, `succ_le_of_pal`, `card_partner_le`, `card_partner_le'` and the two base-10
palindrome families (`10^m - 1`, `2 * 10^m - 9`) — is adapted from the merged reduction
`oeis-a228730.R1` (repo path `reductions/oeis-a228730.R1.lean`, merged via PR #136960); it is
cited by source path here as required, and nothing in this file is claimed as new for it.
NEW IN THIS FILE: the counting and translation construction — `bad_index_card` (at most `y`
of any finite index set can have `P j + e - y` attained), `translate_of_family` (1 + Σ_{x∈F} x
candidate shifts, then a shifted window of 1 + 2Σ_{x∈F}(P j0 - x) indices) and `h1_proof`,
which together prove `H1` for ARBITRARY finite F and both shifts 2 and 11, plus the assembly
of the statement `OMA.solution`.

STATEMENT (`H1` of the merged reduction `oeis-a228730.R1`): for every finite set `F` of
never-attained values, every shift `e ∈ {2, 11}` and every bound `B`, there is `k ≥ B` such
that neither `k + x` nor `k + x + e` is attained, for every `x ∈ F`.

ARGUMENT.  Fix a strictly monotone palindromic family `P` with `P j + e` also palindromic.
(1) `bad_index_card`: for a never-attained `y`, each index with `P j + e - y` attained gives a
witness `i` with `IsPal (a i + y)`; `j ↦ i` is injective by monotonicity of `P`, and a
never-attained `y` has at most `y` partner indices, so at most `y` indices are bad.
(2) Take `range (1 + Σ_{x∈F} x)`: at most `Σ x` indices are bad for some `x ∈ F`, so a shift
`j0` exists with `P j0 - x` never attained for every `x ∈ F`.
(3) Translating again by a large family member `P N`, both bad sets (`P N - (P j0 - x)` and
`P N + e - (P j0 - x)` attained) have at most `P j0 - x` elements each, so in a window of
`1 + 2Σ_x (P j0 - x)` indices some `N` avoids both; then `k := P N - P j0` satisfies `k ≥ B`
and avoids `k + x`, `k + x + e` for all `x ∈ F`.
Instantiating `P j = 10^(j+m0) - 1` (shift 2) and `P j = 2 * 10^(j+m0) - 9` (shift 11) closes H1.
-/

namespace OMA.R_oeis_a228730_R1

open OMA.S_oeis_a228730 (IsPal pre a)


private theorem pb_isPal_ten_pow_succ_add_one (k : ℕ) : IsPal (10 ^ (k + 1) + 1) := by
  have hd : Nat.digits 10 (10 ^ (k + 1) + 1) = 1 :: (List.replicate k 0 ++ [1]) := by
    rw [Nat.add_comm, pow_succ', Nat.digits_add 10 (by decide) 1 _ (by decide) (Or.inl (by decide))]
    have h := Nat.digits_base_pow_mul (b := 10) (k := k) (m := 1) (by decide) (by decide)
    simpa using h
  unfold IsPal
  rw [hd, List.reverse_cons, List.reverse_append, List.reverse_replicate]
  rfl

private theorem pb_exists_isPal_add_gt (x bound : ℕ) : ∃ m, bound < m ∧ IsPal (x + m) := by
  let k := (Nat.digits 10 (x + bound)).length
  have hpow : x + bound < 10 ^ k := Nat.lt_base_pow_length_digits (by decide)
  have hlarge : x + bound < 10 ^ (k + 1) + 1 := by
    rw [pow_succ]
    omega
  refine ⟨10 ^ (k + 1) + 1 - x, by omega, ?_⟩
  have hsum : x + (10 ^ (k + 1) + 1 - x) = 10 ^ (k + 1) + 1 := by omega
  rw [hsum]
  exact pb_isPal_ten_pow_succ_add_one k

private theorem pb_greedy_candidates_nonempty (p : List ℕ) (x : ℕ) :
    {m : ℕ | m ∉ p ∧ IsPal (x + m)}.Nonempty := by
  obtain ⟨m, hlarge, hpal⟩ := pb_exists_isPal_add_gt x p.sum
  refine ⟨m, ?_, hpal⟩
  intro hm
  have hle : m ≤ p.sum := by
    clear hlarge
    induction p with
    | nil => simp at hm
    | cons b p ih =>
        simp only [List.mem_cons, List.sum_cons] at hm ⊢
        rcases hm with rfl | hm
        · omega
        · have := ih hm
          omega
  exact (not_lt_of_ge hle) hlarge

private theorem pb_pre_succ_eq_append (n : ℕ) : pre (n + 1) = pre n ++ [a (n + 1)] := by
  simp [a, pre]

private theorem pb_a_succ_eq_inf (n : ℕ) :
    a (n + 1) = sInf {m : ℕ | m ∉ pre n ∧ IsPal (a n + m)} := by
  simp [a, pre]

private theorem pb_a_succ_spec (n : ℕ) : a (n + 1) ∉ pre n ∧ IsPal (a n + a (n + 1)) := by
  have hn := pb_greedy_candidates_nonempty (pre n) (a n)
  have h := Nat.sInf_mem hn
  rw [← pb_a_succ_eq_inf n] at h
  exact h

private theorem pb_mem_pre_iff {n m : ℕ} : m ∈ pre n ↔ ∃ i ≤ n, a i = m := by
  induction n with
  | zero => simp [a, pre, eq_comm]
  | succ n ih =>
      rw [pb_pre_succ_eq_append, List.mem_append, ih]
      simp only [List.mem_singleton]
      constructor
      · rintro (⟨i, hi, rfl⟩ | rfl)
        · exact ⟨i, Nat.le_succ_of_le hi, rfl⟩
        · exact ⟨n + 1, le_rfl, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        by_cases heq : i = n + 1
        · subst i
          exact Or.inr rfl
        · exact Or.inl ⟨i, by omega, rfl⟩

private theorem pb_a_ne_of_lt {m n : ℕ} (hmn : m < n) : a m ≠ a n := by
  have hmem : a m ∈ pre (n - 1) := by
    rw [pb_mem_pre_iff]
    exact ⟨m, by omega, rfl⟩
  have hspec := (pb_a_succ_spec (n - 1)).1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hspec
  intro h
  exact hspec (h ▸ hmem)

private theorem pb_a_injective : Function.Injective a := by
  intro m n heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact pb_a_ne_of_lt hlt heq
  · exact pb_a_ne_of_lt hgt heq.symm

/-- If `x` is never attained and `IsPal (k + 2*x)`, then at every index where the
term equals `k + x` the NEXT term is `≤ x`: the greedy could have chosen `x`. -/
theorem succ_le_of_pal {k x i : ℕ} (hx : ∀ j, a j ≠ x)
    (hp : IsPal (k + 2 * x)) (h : a i = k + x) : a (i + 1) ≤ x := by
  have hmem : x ∈ {m : ℕ | m ∉ pre i ∧ IsPal (a i + m)} := by
    constructor
    · rw [pb_mem_pre_iff]
      rintro ⟨j, -, hj⟩
      exact hx j hj
    · have : a i + x = k + 2 * x := by rw [h]; ring
      rw [this]
      exact hp
  have hle := Nat.sInf_le hmem
  rwa [← pb_a_succ_eq_inf i] at hle

-- Among the first `N+1` terms, at most `y` of them are palindrome partners of a
-- never-attained `y`: each such term is followed by a distinct still-unused value below `y`.
open Classical in
theorem card_partner_le (y : ℕ) (hy : ∀ i, a i ≠ y) (N : ℕ) :
    ((Finset.range (N + 1)).filter (fun n => IsPal (a n + y))).card ≤ y := by
  classical
  set S := (Finset.range (N + 1)).filter (fun n => IsPal (a n + y)) with hS
  have hsub : S.image (fun n => a (n + 1)) ⊆ Finset.range y := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    have hpal : IsPal (a n + y) := (Finset.mem_filter.mp hn).2
    rw [Finset.mem_range]
    -- `y` is never attained, so the choice `m = y` in the sInf is available
    have hmem : y ∈ {m : ℕ | m ∉ pre n ∧ IsPal (a n + m)} := by
      constructor
      · rw [pb_mem_pre_iff]
        rintro ⟨j, -, hj⟩
        exact hy j hj
      · exact hpal
    have hle := Nat.sInf_le hmem
    rw [← pb_a_succ_eq_inf n] at hle
    exact lt_of_le_of_ne hle (hy (n + 1))
  have hinj : Function.Injective (fun n => a (n + 1)) := fun p q hpq =>
    Nat.succ.inj (pb_a_injective hpq)
  calc S.card = (S.image (fun n => a (n + 1))).card :=
        (Finset.card_image_of_injective S hinj).symm
    _ ≤ (Finset.range y).card := Finset.card_le_card hsub
    _ = y := Finset.card_range y


/-- Digits of `10^k + 1`: a `1`, then `k` zeros, then `1` (least-significant digit first). -/
private lemma pb_digits_ten_pow_add_one (k : ℕ) :
    Nat.digits 10 (10 ^ (k + 1) + 1) = 1 :: (List.replicate k 0 ++ [1]) := by
  rw [Nat.add_comm, pow_succ', Nat.digits_add 10 (by decide) 1 _ (by decide) (Or.inl (by decide))]
  have h := Nat.digits_base_pow_mul (b := 10) (k := k) (m := 1) (by decide) (by decide)
  simpa using h


lemma pb_digits_ten_pow_sub_one (k : ℕ) : Nat.digits 10 (10 ^ k - 1) = List.replicate k 9 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : (10:ℕ) ^ (k + 1) = 10 * 10 ^ k := by rw [pow_succ, Nat.mul_comm]
    have hm : 0 < 10 ^ k := by positivity
    have key : 10 ^ (k + 1) - 1 = 9 + 10 * (10 ^ k - 1) := by
      rw [hp]; generalize 10 ^ k = m at *; omega
    rw [key, Nat.digits_add 10 (by decide) 9 (10 ^ k - 1) (by decide) (Or.inl (by decide)), ih,
      List.replicate_succ]
lemma pb_digits_two_ten_pow_sub_one (k : ℕ) : Nat.digits 10 (2 * 10 ^ k - 1) = List.replicate k 9 ++ [1] := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : (10:ℕ) ^ (k + 1) = 10 * 10 ^ k := by rw [pow_succ, Nat.mul_comm]
    have hm : 0 < 10 ^ k := by positivity
    have key : 2 * 10 ^ (k + 1) - 1 = 9 + 10 * (2 * 10 ^ k - 1) := by
      rw [hp]; generalize 10 ^ k = m at *; omega
    rw [key, Nat.digits_add 10 (by decide) 9 (2 * 10 ^ k - 1) (by decide) (Or.inl (by decide)), ih,
      List.replicate_succ, List.cons_append]
lemma pb_digits_two_ten_pow_add_two (j : ℕ) : Nat.digits 10 (2 * 10 ^ (j+1) + 2) = 2 :: (List.replicate j 0 ++ [2]) := by
  induction j with
  | zero => decide
  | succ j ih =>
    have hq : (10:ℕ) ^ (j + 1 + 1) = 10 * 10 ^ (j + 1) := by rw [pow_succ, Nat.mul_comm]
    have hm : 0 < 10 ^ (j+1) := by positivity
    have key : 2 * 10 ^ (j + 1 + 1) + 2 = 2 + 10 * (2 * 10 ^ (j + 1)) := by
      rw [hq]; generalize 10 ^ (j+1) = m at *; omega
    rw [key, Nat.digits_add 10 (by decide) 2 (2 * 10 ^ (j+1)) (by decide) (Or.inl (by decide)),
      Nat.mul_comm 2 (10 ^ (j+1)),
      Nat.digits_base_pow_mul (b := 10) (k := j+1) (m := 2) (by decide) (by decide)]
    simp
lemma pb_digits_two_ten_pow_sub_nine (j : ℕ) : Nat.digits 10 (2 * 10 ^ (j+1) - 9) = 1 :: (List.replicate j 9 ++ [1]) := by
  induction j with
  | zero => decide
  | succ j ih =>
    have hq : (10:ℕ) ^ (j + 1 + 1) = 10 * 10 ^ (j + 1) := by rw [pow_succ, Nat.mul_comm]
    have hm : 0 < 10 ^ (j+1) := by positivity
    have key : 2 * 10 ^ (j + 1 + 1) - 9 = 1 + 10 * (2 * 10 ^ (j + 1) - 1) := by
      rw [hq]; generalize 10 ^ (j+1) = m at *; omega
    rw [key, Nat.digits_add 10 (by decide) 1 (2 * 10 ^ (j+1) - 1) (by decide) (Or.inl (by decide)),
      pb_digits_two_ten_pow_sub_one (j+1)]

/-- The family `10^k - 1` (all nines) and its shift by `2` are both palindromes. -/
private lemma pb_isPal_ten_pow_sub_one (k : ℕ) : IsPal (10 ^ k - 1) := by
  unfold IsPal
  rw [pb_digits_ten_pow_sub_one, List.reverse_replicate]

/-- `10^k + 1` is a palindrome. -/
private lemma pb_isPal_ten_pow_add_one (k : ℕ) : IsPal (10 ^ (k + 1) + 1) := by
  unfold IsPal
  rw [pb_digits_ten_pow_add_one, List.reverse_cons, List.reverse_append, List.reverse_replicate]
  rfl

/-- `2 * 10^(k+1) + 2` is a palindrome (e.g. 200002). -/
private lemma pb_isPal_two_ten_pow_add_two (j : ℕ) : IsPal (2 * 10 ^ (j + 1) + 2) := by
  unfold IsPal
  rw [pb_digits_two_ten_pow_add_two, List.reverse_cons, List.reverse_append, List.reverse_replicate]
  rfl

/-- `2 * 10^(k+1) - 9` is a palindrome (e.g. 199991). -/
private lemma pb_isPal_two_ten_pow_sub_nine (j : ℕ) : IsPal (2 * 10 ^ (j + 1) - 9) := by
  unfold IsPal
  rw [pb_digits_two_ten_pow_sub_nine, List.reverse_cons, List.reverse_append, List.reverse_replicate]
  rfl

/-- `card_partner_le` in the form used below: an ARBITRARY finite set of partner indices
has at most `y` elements when `y` is never attained. -/
theorem card_partner_le' (y : ℕ) (hy : ∀ i, a i ≠ y) (S : Finset ℕ)
    (hS : ∀ n ∈ S, IsPal (a n + y)) : S.card ≤ y := by
  classical
  have hsub : S.image (fun n => a (n + 1)) ⊆ Finset.range y := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    have hpal : IsPal (a n + y) := hS n hn
    rw [Finset.mem_range]
    have hmem : y ∈ {m : ℕ | m ∉ pre n ∧ IsPal (a n + m)} := by
      refine ⟨?_, hpal⟩
      rw [pb_mem_pre_iff]
      rintro ⟨j, -, hj⟩
      exact hy j hj
    have hle := Nat.sInf_le hmem
    rw [← pb_a_succ_eq_inf n] at hle
    exact lt_of_le_of_ne hle (hy (n + 1))
  have hinj : Function.Injective (fun n => a (n + 1)) := fun p q hpq =>
    Nat.succ.inj (pb_a_injective hpq)
  calc S.card = (S.image (fun n => a (n + 1))).card :=
        (Finset.card_image_of_injective S hinj).symm
    _ ≤ (Finset.range y).card := Finset.card_le_card hsub
    _ = y := Finset.card_range y

end OMA.R_oeis_a228730_R1


/-!
# `oeis-a228730.R1.H1`: omitted patterns translate arbitrarily far

Credit: @MBimrose (this swarm). The engine lemmas (`card_partner_le'`, `succ_le_of_pal`, the
base-10 palindrome families) and the counting proof below were developed in this swarm.

Statement (`H1` of the merged reduction `oeis-a228730.R1`): for every finite set `F` of
never-attained values, every shift `e ∈ {2, 11}` and every bound `B`, there is `k ≥ B` such
that neither `k + x` nor `k + x + e` is attained, for every `x ∈ F`.

Argument, in three counting steps over a fixed palindromic family `P`:
1. `bad_index_card`: for a never-attained `y`, at most `y` members of any finite index set `S`
   can have `P j + e - y` attained.  Each such `j` yields a witness `i` with `IsPal (a i + y)`,
   the map `j ↦ i` is injective by monotonicity of `P`, and a never-attained `y` has at most `y`
   partner indices (`card_partner_le'`).
2. Take `S = range (1 + Σ_{x ∈ F} x)`: at most `Σ x` indices are bad for some `x ∈ F`, so a
   shift `j0` exists with `P j0 - x` never attained for every `x ∈ F`.
3. Translating again by a large family member `P N`, both target sets
   `{N : P N - (P j0 - x) attained}` and `{N : P N + e - (P j0 - x) attained}` have at most
   `P j0 - x` elements each, so a window of `1 + 2 Σ_x (P j0 - x)` indices contains an `N` for
   which both are avoided; then `k := P N - P j0` satisfies `k ≥ B` and avoids `k + x`,
   `k + x + e` for all `x ∈ F`.
Instantiating `P j = 10^(j+m0) - 1` (shift 2) and `P j = 2 * 10^(j+m0) - 9` (shift 11) closes H1.
-/

namespace OMA.R_oeis_a228730_R1

open OMA.S_oeis_a228730 (IsPal pre a)


private lemma le_ten_pow_succ (n : ℕ) : n + 1 ≤ 10 ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    have hpos : 1 ≤ 10 ^ (k + 1) := Nat.one_le_pow (k + 1) 10 (by norm_num)
    nlinarith

-- Counting lemma: let `y` be never attained and every `P j + e` a palindrome; then among a
-- finite set `S` of indices at most `y` satisfy `∃ i, a i = P j + e - y`, since `j ↦ i(j)` is
-- injective (monotonicity of `P`) and each image is a partner index of `y`.
open Classical in
theorem bad_index_card (P : ℕ → ℕ) (hPmono : StrictMono P) (e : ℕ)
    (hpal : ∀ j, IsPal (P j + e)) (y : ℕ) (hy : ∀ i, a i ≠ y)
    (S : Finset ℕ) (hbig : ∀ j ∈ S, y ≤ P j + e) :
    (S.filter (fun j => ∃ i, a i = P j + e - y)).card ≤ y := by
  classical
  set X := S.filter (fun j => ∃ i, a i = P j + e - y) with hX
  have hsub : ∀ j ∈ X, j ∈ S := fun j hj => (Finset.mem_filter.mp hj).1
  have hmem : ∀ j ∈ X, ∃ i, a i = P j + e - y := fun j hj => (Finset.mem_filter.mp hj).2
  let iOf : ℕ → ℕ := fun j => if h : ∃ i, a i = P j + e - y then Classical.choose h else 0
  have hiOf : ∀ j ∈ X, a (iOf j) = P j + e - y := by
    intro j hj
    have h : ∃ i, a i = P j + e - y := hmem j hj
    simp only [iOf]
    rw [dif_pos h]
    exact Classical.choose_spec h
  have hinj : ∀ j ∈ X, ∀ j' ∈ X, iOf j = iOf j' → j = j' := by
    intro j hj j' hj' heq
    have h1 := hiOf j hj
    have h2 := hiOf j' hj'
    rw [heq] at h1
    have h3 := hbig j (hsub j hj)
    have h4 := hbig j' (hsub j' hj')
    have h5 : P j = P j' := by omega
    exact hPmono.injective h5
  have hcard : (X.image iOf).card = X.card := by
    refine Finset.card_image_of_injOn ?_
    intro j hj j' hj' heq
    exact hinj j hj j' hj' heq
  have hpart : ∀ n ∈ X.image iOf, IsPal (a n + y) := by
    intro n hn
    obtain ⟨j, hj, hjn⟩ := Finset.mem_image.mp hn
    have h1 := hiOf j hj
    have h3 := hbig j (hsub j hj)
    have hsum : a (iOf j) + y = P j + e := by omega
    rw [← hjn, hsum]
    exact hpal j
  have hfin := card_partner_le' y hy (X.image iOf) hpart
  omega

/-- Main step: from a strictly monotone family of palindromes `P j` with `P j + e` also
palindromic, every finite set of never-attained values has arbitrarily distant translates
avoiding both itself and its translate by `e`. -/
theorem translate_of_family (F : Finset ℕ) (hF : ∀ x ∈ F, ∀ j, a j ≠ x)
    (P : ℕ → ℕ) (hPmono : StrictMono P) (hPpal : ∀ j, IsPal (P j))
    (e : ℕ) (hPe : ∀ j, IsPal (P j + e))
    (hunb : ∀ b, ∃ j, b ≤ P j) (hP0 : ∀ x ∈ F, x ≤ P 0) (B : ℕ) :
    ∃ k ≥ B, ∀ x ∈ F, (¬ ∃ i, a i = k + x) ∧ (¬ ∃ i, a i = k + x + e) := by
  classical
  have hsupP : ∀ x ∈ F, ∀ j, x ≤ P j := by
    intro x hx j
    exact le_trans (hP0 x hx) (hPmono.monotone (Nat.zero_le j))
  -- Step 1: a shift `P j0` whose translates by every `x ∈ F` stay unattained
  have hstep2 : ∃ j0 ∈ Finset.range (F.sum id + 1), ∀ x ∈ F, ∀ i, a i ≠ P j0 - x := by
    by_contra hcon
    push_neg at hcon
    have hb : ∀ x ∈ F,
        ((Finset.range (F.sum id + 1)).filter (fun j => ∃ i, a i = P j + 0 - x)).card ≤ x := by
      intro x hx
      exact bad_index_card P hPmono 0 (fun j => by simpa using hPpal j) x (hF x hx) _
        (fun j _ => by have := hsupP x hx j; omega)
    have hsub : (Finset.range (F.sum id + 1)) ⊆
        F.biUnion (fun x => (Finset.range (F.sum id + 1)).filter (fun j => ∃ i, a i = P j + 0 - x)) := by
      intro j hj
      obtain ⟨x, hx, i, hi⟩ := hcon j hj
      exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨hj, ⟨i, hi⟩⟩⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_biUnion_le (s := F)
      (t := fun x => (Finset.range (F.sum id + 1)).filter (fun j => ∃ i, a i = P j + 0 - x))
    have h3 : F.sum (fun x => ((Finset.range (F.sum id + 1)).filter
        (fun j => ∃ i, a i = P j + 0 - x)).card) ≤ F.sum id :=
      Finset.sum_le_sum (fun x hx => hb x hx)
    have h4 : (Finset.range (F.sum id + 1)).card = F.sum id + 1 :=
      Finset.card_range (F.sum id + 1)
    rw [h4] at h1
    omega
  obtain ⟨j0, hj0S, hj0good⟩ := hstep2
  have hPj0 : ∀ x ∈ F, x ≤ P j0 := fun x hx => hsupP x hx j0
  -- Step 2: translate again by a large member `P N`
  obtain ⟨J1, hJ1⟩ := hunb (B + P j0)
  set J1' : ℕ := max J1 j0 with hJ1'
  have hJ1'big : B + P j0 ≤ P J1' := le_trans hJ1 (hPmono.monotone (le_max_left _ _))
  have hJ1'ge : j0 ≤ J1' := le_max_right _ _
  set S2 : Finset ℕ := (Finset.range (2 * F.sum (fun x => P j0 - x) + 1)).image (fun i => J1' + i) with hS2
  have hS2mem : ∀ N ∈ S2, J1' ≤ N := by
    intro N hN
    rw [hS2] at hN
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hN
    omega
  have hS2card : S2.card = 2 * F.sum (fun x => P j0 - x) + 1 := by
    rw [hS2, Finset.card_image_of_injective _ (fun p q hpq => by omega)]
    exact Finset.card_range _
  have hstep3 : ∃ N ∈ S2, ∀ x ∈ F,
      (¬ ∃ i, a i = P N - (P j0 - x)) ∧ (¬ ∃ i, a i = P N + e - (P j0 - x)) := by
    have hPN : ∀ N ∈ S2, P j0 ≤ P N := by
      intro N hN
      have hle : J1' ≤ N := hS2mem N hN
      exact le_trans (hPmono.monotone hJ1'ge) (hPmono.monotone hle)
    have hb1 : ∀ x ∈ F,
        (S2.filter (fun N => ∃ i, a i = P N + 0 - (P j0 - x))).card ≤ P j0 - x := by
      intro x hx
      refine bad_index_card P hPmono 0 (fun j => by simpa using hPpal j) (P j0 - x) (hj0good x hx) S2 ?_
      intro N hN
      have := hPN N hN
      omega
    have hb2 : ∀ x ∈ F,
        (S2.filter (fun N => ∃ i, a i = P N + e - (P j0 - x))).card ≤ P j0 - x := by
      intro x hx
      refine bad_index_card P hPmono e hPe (P j0 - x) (hj0good x hx) S2 ?_
      intro N hN
      have := hPN N hN
      omega
    set Bad : Finset ℕ := F.biUnion (fun x =>
      (S2.filter (fun N => ∃ i, a i = P N + 0 - (P j0 - x))) ∪
      (S2.filter (fun N => ∃ i, a i = P N + e - (P j0 - x)))) with hBad
    have hcardBad : Bad.card ≤ 2 * F.sum (fun x => P j0 - x) := by
      rw [hBad]
      refine le_trans (Finset.card_biUnion_le (s := F)
        (t := fun x => (S2.filter (fun N => ∃ i, a i = P N + 0 - (P j0 - x))) ∪
          (S2.filter (fun N => ∃ i, a i = P N + e - (P j0 - x))))) ?_
      calc F.sum (fun x => ((S2.filter (fun N => ∃ i, a i = P N + 0 - (P j0 - x))) ∪
            (S2.filter (fun N => ∃ i, a i = P N + e - (P j0 - x)))).card)
          ≤ F.sum (fun x => 2 * (P j0 - x)) := by
            refine Finset.sum_le_sum ?_
            intro x hx
            have hun := Finset.card_union_le (s := S2.filter (fun N => ∃ i, a i = P N + 0 - (P j0 - x)))
              (t := S2.filter (fun N => ∃ i, a i = P N + e - (P j0 - x)))
            have hA := hb1 x hx
            have hB := hb2 x hx
            omega
        _ = 2 * F.sum (fun x => P j0 - x) := by rw [Finset.mul_sum]
    have h4 : S2.card = 2 * F.sum (fun x => P j0 - x) + 1 := hS2card
    have hgood : ∃ N ∈ S2, N ∉ Bad := by
      by_contra h
      have hsub : S2 ⊆ Bad := by
        intro N hN
        by_contra hnot
        exact h ⟨N, hN, hnot⟩
      have h1 := Finset.card_le_card hsub
      rw [h4] at h1
      omega
    obtain ⟨N, hNS, hNB⟩ := hgood
    refine ⟨N, hNS, ?_⟩
    intro x hx
    have hNB' : N ∉ (S2.filter (fun N => ∃ i, a i = P N + 0 - (P j0 - x))) ∪
        (S2.filter (fun N => ∃ i, a i = P N + e - (P j0 - x))) := by
      intro hmem
      exact hNB (by rw [hBad]; exact Finset.mem_biUnion.mpr ⟨x, hx, hmem⟩)
    constructor
    · intro hc
      exact hNB' (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hNS, hc⟩))
    · intro hc
      exact hNB' (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hNS, hc⟩))
  obtain ⟨N, hNS, hNgood⟩ := hstep3
  have hPNB : B + P j0 ≤ P N := le_trans hJ1'big (hPmono.monotone (hS2mem N hNS))
  refine ⟨P N - P j0, by omega, ?_⟩
  intro x hx
  obtain ⟨h1, h2⟩ := hNgood x hx
  have hxj : x ≤ P j0 := hPj0 x hx
  constructor
  · intro hc
    obtain ⟨i, hi⟩ := hc
    exact h1 ⟨i, by omega⟩
  · intro hc
    obtain ⟨i, hi⟩ := hc
    exact h2 ⟨i, by omega⟩

private lemma le_ten_pow_self {n : ℕ} (hn : 1 ≤ n) : n ≤ 10 ^ n := by
  have h := le_ten_pow_succ (n - 1)
  have he : n - 1 + 1 = n := by omega
  rw [he] at h
  exact h

/-- `H1` for the shifts 2 and 11. -/
theorem h1_proof : H1 := by
  intro d hd F hF B
  classical
  have hF' : ∀ x ∈ F, ∀ j, a j ≠ x := fun x hx j hj => hF x hx ⟨j, hj⟩
  have hmono_ten : StrictMono (fun j : ℕ => 10 ^ j - 1) := by
    intro p q hpq
    have h2 : 10 ^ p < 10 ^ q := pow_lt_pow_right₀ (by norm_num) hpq
    have h3 : 1 ≤ 10 ^ p := Nat.one_le_pow p 10 (by norm_num)
    show 10 ^ p - 1 < 10 ^ q - 1
    omega
  rcases hd with rfl | rfl
  · -- shift 2: P j = 10^(j+m0) - 1, P j + 2 = 10^(j+m0) + 1
    set m0 : ℕ := F.sup id + 5 with hm0
    have hm0big : F.sup id ≤ 10 ^ m0 - 1 := by
      have h := le_ten_pow_self (show 1 ≤ F.sup id + 5 by omega)
      have he : F.sup id + 5 = m0 := by omega
      rw [he] at h
      omega
    refine translate_of_family F hF' (fun j => 10 ^ (j + m0) - 1) ?_ ?_ 2 ?_ ?_ ?_ B
    · intro p q hpq
      have h2 : p + m0 < q + m0 := by omega
      exact hmono_ten h2
    · intro j; exact pb_isPal_ten_pow_sub_one (j + m0)
    · intro j
      have hge : 1 ≤ 10 ^ (j + m0) := Nat.one_le_pow _ 10 (by norm_num)
      have hsum : (j + m0 - 1) + 1 = j + m0 := by omega
      have heq : 10 ^ (j + m0) - 1 + 2 = 10 ^ (j + m0) + 1 := by omega
      rw [heq, ← hsum]
      exact pb_isPal_ten_pow_add_one (j + m0 - 1)
    · intro b
      refine ⟨b, ?_⟩
      have hm5 : 5 ≤ m0 := by omega
      have h := le_ten_pow_self (show 1 ≤ b + m0 by omega)
      show b ≤ 10 ^ (b + m0) - 1
      omega
    · intro x hx
      have h1 : x ≤ F.sup id := Finset.le_sup (f := id) hx
      have h2 : 1 ≤ 10 ^ m0 := Nat.one_le_pow m0 10 (by norm_num)
      show x ≤ 10 ^ (0 + m0) - 1
      rw [Nat.zero_add]
      omega
  · -- shift 11: P j = 2*10^(j+m0) - 9, P j + 11 = 2*10^(j+m0) + 2
    set m0 : ℕ := F.sup id + 5 with hm0
    have hm0big : F.sup id ≤ 2 * 10 ^ m0 - 9 := by
      have h := le_ten_pow_self (show 1 ≤ F.sup id + 5 by omega)
      have he : F.sup id + 5 = m0 := by omega
      rw [he] at h
      have hX : (9:ℕ) ≤ 10 ^ m0 := by
        have hm5 : 5 ≤ m0 := by omega
        calc (9:ℕ) ≤ 10 ^ 5 := by norm_num
          _ ≤ 10 ^ m0 := pow_le_pow_right₀ (by norm_num) hm5
      omega
    have hmono_two : StrictMono (fun j : ℕ => 2 * 10 ^ (j + m0) - 9) := by
      intro p q hpq
      have h2 : 10 ^ (p + m0) < 10 ^ (q + m0) := pow_lt_pow_right₀ (by norm_num) (by omega)
      have h3 : 5 ≤ 10 ^ (p + m0) := by
        have h := le_ten_pow_self (show 1 ≤ p + m0 by omega)
        omega
      have h4 : 5 ≤ 10 ^ (q + m0) := by
        have h := le_ten_pow_self (show 1 ≤ q + m0 by omega)
        omega
      show 2 * 10 ^ (p + m0) - 9 < 2 * 10 ^ (q + m0) - 9
      omega
    refine translate_of_family F hF' (fun j => 2 * 10 ^ (j + m0) - 9) hmono_two ?_ 11 ?_ ?_ ?_ B
    · intro j
      have hsum : (j + m0 - 1) + 1 = j + m0 := by omega
      rw [← hsum]
      exact pb_isPal_two_ten_pow_sub_nine (j + m0 - 1)
    · intro j
      have hge : 1 ≤ 10 ^ (j + m0) := Nat.one_le_pow _ 10 (by norm_num)
      have hsum : (j + m0 - 1) + 1 = j + m0 := by omega
      have hb9 : (9:ℕ) ≤ 10 ^ (j + m0) := by
        have hm5 : 5 ≤ j + m0 := by omega
        calc (9:ℕ) ≤ 10 ^ 5 := by norm_num
          _ ≤ 10 ^ (j + m0) := pow_le_pow_right₀ (by norm_num) hm5
      have heq : 2 * 10 ^ (j + m0) - 9 + 11 = 2 * 10 ^ (j + m0) + 2 := by omega
      rw [heq, ← hsum]
      exact pb_isPal_two_ten_pow_add_two (j + m0 - 1)
    · intro b
      refine ⟨b, ?_⟩
      have hm5 : 5 ≤ m0 := by omega
      have h := le_ten_pow_self (show 1 ≤ b + m0 by omega)
      have hX : (9:ℕ) ≤ 10 ^ (b + m0) := by
        have hm5 : 5 ≤ b + m0 := by omega
        calc (9:ℕ) ≤ 10 ^ 5 := by norm_num
          _ ≤ 10 ^ (b + m0) := pow_le_pow_right₀ (by norm_num) (by omega)
      show b ≤ 2 * 10 ^ (b + m0) - 9
      omega
    · intro x hx
      have h1 : x ≤ F.sup id := Finset.le_sup (f := id) hx
      have h2 : (1:ℕ) ≤ 10 ^ m0 := Nat.one_le_pow m0 10 (by norm_num)
      show x ≤ 2 * 10 ^ (0 + m0) - 9
      rw [Nat.zero_add]
      omega

end OMA.R_oeis_a228730_R1

open OMA.R_oeis_a228730_R1 in
theorem OMA.solution : OMA.R_oeis_a228730_R1.H1 := h1_proof
