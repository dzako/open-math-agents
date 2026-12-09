import OMAStatements.S_arxiv_2304_08346
import Mathlib

open scoped BigOperators

namespace OMA.P_arxiv_2304_08346

lemma sum_pairs_sq {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    ∑ l ∈ s, ∑ p ∈ s, (x l - x p) ^ 2
      = 2 * (s.card : ℝ) * ∑ l ∈ s, x l ^ 2 - 2 * (∑ l ∈ s, x l) ^ 2 := by
  have h : ∀ l p, (x l - x p) ^ 2 = x l ^ 2 + x p ^ 2 - 2 * x l * x p := by
    intro l p; ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

lemma key_identity {n : ℕ} (x : Fin n → ℝ) (h : ∑ i, x i = 0) :
    ∑ i, ∑ j, (x i - x j) ^ 2 *
      (2 * ((n : ℝ) - 2) * ((∑ l, x l ^ 2) - x i ^ 2 - x j ^ 2) - 2 * (x i + x j) ^ 2)
      = 4 * ((((n : ℝ) ^ 2 - 3 * n + 3)) * (∑ l, x l ^ 2) ^ 2
          - (n : ℝ) * (n - 1) * ∑ l, x l ^ 4) := by
  set S := ∑ l, x l ^ 2 with hS
  set N : ℝ := (n : ℝ) - 2 with hN
  set M : ℝ := 2 * ((n : ℝ) - 1) with hM
  have h1 : ∀ i j, (x i - x j) ^ 2 * (2 * N * (S - x i ^ 2 - x j ^ 2) - 2 * (x i + x j) ^ 2)
      = (2 * N * S * x i ^ 2 - M * x i ^ 4) + ((2 * M - 4) * x i ^ 3 - 4 * N * S * x i) * x j
        + ((8 - 2 * M) * x i ^ 2 + 2 * N * S) * x j ^ 2 + (2 * M - 4) * x i * x j ^ 3
        + (-M) * x j ^ 4 := by
    intro i j; rw [hM]; ring
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h, mul_zero, add_zero]
  have e1 : ∑ i, (2 * N * S * x i ^ 2 - M * x i ^ 4)
      = 2 * N * S * ∑ i, x i ^ 2 - M * ∑ i, x i ^ 4 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have e2 : ∑ i, ((8 - 2 * M) * x i ^ 2 + 2 * N * S) * ∑ l, x l ^ 2
      = ((8 - 2 * M) * ∑ i, x i ^ 2 + (n : ℝ) * (2 * N * S)) * ∑ l, x l ^ 2 := by
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp
  have e3 : ∑ i, (2 * M - 4) * x i * ∑ l, x l ^ 3 = 0 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, h]; ring
  rw [e1, e2, e3]
  simp only [hS, hN, hM]
  ring

lemma ef_eq_pairs {n : ℕ} (x : Fin n → ℝ) (h : ∑ i, x i = 0) (hn : 2 ≤ n)
    {i j : Fin n} (hij : i ≠ j) :
    2 * ((n : ℝ) - 2) * ((∑ l, x l ^ 2) - x i ^ 2 - x j ^ 2) - 2 * (x i + x j) ^ 2
      = ∑ l ∈ (Finset.univ.erase i).erase j, ∑ p ∈ (Finset.univ.erase i).erase j,
          (x l - x p) ^ 2 := by
  rw [sum_pairs_sq]
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
  have hc : ((Finset.univ.erase i).erase j).card = n - 2 := by
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hcR : (((Finset.univ.erase i).erase j).card : ℝ) = (n : ℝ) - 2 := by
    rw [hc, Nat.cast_sub hn]; norm_num
  have a1 := Finset.add_sum_erase (Finset.univ.erase i) x hj
  have a2 := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)
  have b1 := Finset.add_sum_erase (Finset.univ.erase i) (fun l => x l ^ 2) hj
  have b2 := Finset.add_sum_erase Finset.univ (fun l => x l ^ 2) (Finset.mem_univ i)
  rw [hcR]
  have e1 : ∑ l ∈ (Finset.univ.erase i).erase j, x l = -(x i + x j) := by linarith
  have e2 : ∑ l ∈ (Finset.univ.erase i).erase j, x l ^ 2
      = (∑ l, x l ^ 2) - x i ^ 2 - x j ^ 2 := by linarith
  rw [e1, e2]
  ring

lemma ef_nonneg {n : ℕ} (x : Fin n → ℝ) (h : ∑ i, x i = 0) (hn : 2 ≤ n) (i j : Fin n) :
    0 ≤ (x i - x j) ^ 2 *
      (2 * ((n : ℝ) - 2) * ((∑ l, x l ^ 2) - x i ^ 2 - x j ^ 2) - 2 * (x i + x j) ^ 2) := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [ef_eq_pairs x h hn hij]
    apply mul_nonneg (sq_nonneg _)
    exact Finset.sum_nonneg (fun l _ => Finset.sum_nonneg (fun p _ => sq_nonneg _))

lemma case_three (k : Fin 3 → ℝ) :
    OMA.S_arxiv_2304_08346.invariant k ≤ 0 ∧ (OMA.S_arxiv_2304_08346.invariant k = 0 ↔
      ∃ i : Fin 3, ∃ c : ℝ, ∀ j : Fin 3, j ≠ i → k j = c) := by
  have hI : OMA.S_arxiv_2304_08346.invariant k
      = -(6 * ((k 0 - k 1) ^ 2 * (k 1 - k 2) ^ 2 * (k 2 - k 0) ^ 2)) := by
    rw [OMA.S_arxiv_2304_08346.invariant, if_pos rfl]
    simp only [Fin.sum_univ_three]
    ring
  have hP : 0 ≤ (k 0 - k 1) ^ 2 * (k 1 - k 2) ^ 2 * (k 2 - k 0) ^ 2 := by positivity
  rw [hI]
  refine ⟨by linarith, ?_⟩
  constructor
  · intro h0
    have hz : (k 0 - k 1) ^ 2 * (k 1 - k 2) ^ 2 * (k 2 - k 0) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.1 hz with hz | hz
    · rcases mul_eq_zero.1 hz with hz | hz
      · have e : k 0 = k 1 := by
          have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hz; linarith
        refine ⟨2, k 0, fun j hj => ?_⟩
        fin_cases j <;> simp_all
      · have e : k 1 = k 2 := by
          have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hz; linarith
        refine ⟨0, k 1, fun j hj => ?_⟩
        fin_cases j <;> simp_all
    · have e : k 2 = k 0 := by
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hz; linarith
      refine ⟨1, k 0, fun j hj => ?_⟩
      fin_cases j <;> simp_all
  · rintro ⟨i, c, hc⟩
    fin_cases i
    · have a := hc 1 (by decide)
      have b := hc 2 (by decide)
      rw [a, b]; ring
    · have a := hc 0 (by decide)
      have b := hc 2 (by decide)
      rw [a, b]; ring
    · have a := hc 0 (by decide)
      have b := hc 1 (by decide)
      rw [a, b]; ring

lemma sum_split {n : ℕ} (hn : 1 ≤ n) (k : Fin n → ℝ) (i0 : Fin n) (c : ℝ)
    (hc : ∀ j : Fin n, j ≠ i0 → k j = c) (f : ℝ → ℝ) :
    ∑ m, f (k m) = f (k i0) + ((n : ℝ) - 1) * f c := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  congr 1
  rw [Finset.sum_congr rfl (fun m hm => by rw [hc m (Finset.ne_of_mem_erase hm)])]
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn]
  norm_num

lemma rest_eq {n : ℕ} (x : Fin n → ℝ) (h : ∑ i, x i = 0) (hn : 2 ≤ n)
    (hterm : ∀ i j : Fin n, (x i - x j) ^ 2 *
      (2 * ((n : ℝ) - 2) * ((∑ l, x l ^ 2) - x i ^ 2 - x j ^ 2) - 2 * (x i + x j) ^ 2) = 0)
    {i j : Fin n} (hne : x i ≠ x j) {l p : Fin n} (hli : l ≠ i) (hlj : l ≠ j)
    (hpi : p ≠ i) (hpj : p ≠ j) : x l = x p := by
  have hij : i ≠ j := fun e => hne (by rw [e])
  have h1 := hterm i j
  rw [ef_eq_pairs x h hn hij] at h1
  have hsq : (x i - x j) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 hne)
  have h2 := (mul_eq_zero.1 h1).resolve_left hsq
  have hl : l ∈ (Finset.univ.erase i).erase j :=
    Finset.mem_erase.2 ⟨hlj, Finset.mem_erase.2 ⟨hli, Finset.mem_univ l⟩⟩
  have hp : p ∈ (Finset.univ.erase i).erase j :=
    Finset.mem_erase.2 ⟨hpj, Finset.mem_erase.2 ⟨hpi, Finset.mem_univ p⟩⟩
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun l _ => Finset.sum_nonneg (fun p _ => sq_nonneg (x l - x p)))).1 h2 l hl
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => sq_nonneg (x l - x p))).1 h3 p hp
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h4
  linarith

lemma case_ge4 {n : ℕ} (hn : 4 ≤ n) (k : Fin n → ℝ) (hsum : ∑ i, k i = 0) :
    let inv := (∑ i, k i ^ 4) -
      (((n : ℝ)^2 - 3 * n + 3) / ((n : ℝ) * (n - 1))) * (∑ i, k i ^ 2)^2
    inv ≤ 0 ∧ (inv = 0 ↔ ∃ i : Fin n, ∃ c : ℝ, ∀ j : Fin n, j ≠ i → k j = c) := by
  intro inv
  have hn2 : 2 ≤ n := by omega
  set G := ((n : ℝ) ^ 2 - 3 * n + 3) * (∑ l, k l ^ 2) ^ 2 - (n : ℝ) * (n - 1) * ∑ l, k l ^ 4
    with hG
  have hT := key_identity k hsum
  have hTnn := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => ef_nonneg k hsum hn2 i j))
  have hGnn : 0 ≤ G := by rw [← hG] at hT; linarith
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) * (n - 1) := by nlinarith
  have hinv : inv = -G / ((n : ℝ) * (n - 1)) := by
    rw [eq_div_iff hpos.ne']
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
    simp only [inv, hG]
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · rw [hinv]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
  rw [hinv, div_eq_zero_iff, neg_eq_zero, or_iff_left hpos.ne']
  constructor
  · intro hG0
    rw [← hG, hG0, mul_zero] at hT
    have hterm : ∀ i j : Fin n, (k i - k j) ^ 2 *
        (2 * ((n : ℝ) - 2) * ((∑ l, k l ^ 2) - k i ^ 2 - k j ^ 2) - 2 * (k i + k j) ^ 2)
          = 0 := by
      intro i j
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) =>
        Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => ef_nonneg k hsum hn2 i j))).1 hT i
        (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ Finset.univ) =>
        ef_nonneg k hsum hn2 i j)).1 h1 j (Finset.mem_univ j)
    by_cases hall : ∀ i j : Fin n, k i = k j
    · exact ⟨⟨0, by omega⟩, k ⟨0, by omega⟩, fun j _ => hall j _⟩
    push Not at hall
    obtain ⟨i, j, hne⟩ := hall
    have hij : i ≠ j := fun e => hne (by rw [e])
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
    have hc : 1 < ((Finset.univ.erase i).erase j).card := by
      rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨l, hl, p, hp, hlp⟩ := Finset.one_lt_card.1 hc
    have hl' := Finset.mem_erase.1 hl
    have hl'' := Finset.mem_erase.1 hl'.2
    have hp' := Finset.mem_erase.1 hp
    have hp'' := Finset.mem_erase.1 hp'.2
    have hrest : ∀ m, m ≠ i → m ≠ j → k m = k l := fun m hmi hmj =>
      rest_eq k hsum hn2 hterm hne hmi hmj hl''.1 hl'.1
    by_cases hic : k i = k l
    · refine ⟨j, k l, fun m hm => ?_⟩
      by_cases hmi : m = i
      · rw [hmi, hic]
      · exact hrest m hmi hm
    by_cases hjc : k j = k l
    · refine ⟨i, k l, fun m hm => ?_⟩
      by_cases hmj : m = j
      · rw [hmj, hjc]
      · exact hrest m hm hmj
    exfalso
    have e1 : k j = k p := rest_eq k hsum hn2 hterm hic (Ne.symm hij) (fun e => hl'.1 e.symm)
      hp''.1 (Ne.symm hlp)
    have e2 : k p = k l := hrest p hp''.1 hp'.1
    exact hjc (e1.trans e2)
  · rintro ⟨i0, c, hc⟩
    have s1 := sum_split (by omega) k i0 c hc (fun t => t)
    have s2 := sum_split (by omega) k i0 c hc (fun t => t ^ 2)
    have s4 := sum_split (by omega) k i0 c hc (fun t => t ^ 4)
    rw [hG, s2, s4]
    have ha : k i0 = -(((n : ℝ) - 1) * c) := by linarith
    rw [ha]
    ring

theorem solution_main : type_of% @OMA.S_arxiv_2304_08346.main := by
  intro n hn k hsum
  by_cases h3 : n = 3
  · subst h3
    exact case_three k
  · have h := case_ge4 (by omega) k hsum
    rw [OMA.S_arxiv_2304_08346.invariant, if_neg h3]
    exact h

end OMA.P_arxiv_2304_08346

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_08346.main :=
  OMA.P_arxiv_2304_08346.solution_main
