import OMAStatements.S_mo_187854

namespace OMA.S_mo_187854.Proof

open Polynomial
open scoped BigOperators
open OMA.S_mo_187854

private def max1 (xs : List (ℕ × ℕ)) : ℕ :=
  xs.foldl (fun m p => max m p.1) 0

private def max2 (xs : List (ℕ × ℕ)) : ℕ :=
  xs.foldl (fun m p => max m p.2) 0

private lemma foldl_max_ge (f : ℕ × ℕ → ℕ) (xs : List (ℕ × ℕ)) (init : ℕ) :
    init ≤ xs.foldl (fun m p => max m (f p)) init ∧
    ∀ p ∈ xs, f p ≤ xs.foldl (fun m p => max m (f p)) init := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (max init (f x))
    refine ⟨le_trans (le_max_left _ _) h1, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact le_trans (le_max_right _ _) h1
    · exact h2 p hp'

private lemma le_max1 {xs : List (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ xs) : p.1 ≤ max1 xs :=
  (foldl_max_ge Prod.fst xs 0).2 p hp

private lemma le_max2 {xs : List (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ xs) : p.2 ≤ max2 xs :=
  (foldl_max_ge Prod.snd xs 0).2 p hp

private lemma foldl_max_le (f : ℕ × ℕ → ℕ) (xs : List (ℕ × ℕ)) (init B : ℕ)
    (hi : init ≤ B) (hxs : ∀ p ∈ xs, f p ≤ B) :
    xs.foldl (fun m p => max m (f p)) init ≤ B := by
  induction xs generalizing init with
  | nil => exact hi
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih (max init (f x)) (max_le hi (hxs x List.mem_cons_self))
      (fun p hp => hxs p (List.mem_cons_of_mem x hp))

private lemma max1_le {xs : List (ℕ × ℕ)} {B : ℕ} (h : ∀ p ∈ xs, p.1 ≤ B) : max1 xs ≤ B :=
  foldl_max_le Prod.fst xs 0 B (Nat.zero_le B) h

private lemma max2_le {xs : List (ℕ × ℕ)} {B : ℕ} (h : ∀ p ∈ xs, p.2 ≤ B) : max2 xs ≤ B :=
  foldl_max_le Prod.snd xs 0 B (Nat.zero_le B) h

private noncomputable def termPoly (A : ℕ) (p : ℕ × ℕ) : Polynomial ℕ :=
  Polynomial.X ^ p.2 * (1 + Polynomial.X) ^ (A - p.1)

private noncomputable def polyOf (A : ℕ) (xs : List (ℕ × ℕ)) : Polynomial ℕ :=
  (xs.map (termPoly A)).sum

private lemma coeff_one_add_X_pow (d k : ℕ) :
    ((1 + Polynomial.X : Polynomial ℕ) ^ d).coeff k = Nat.choose d k := by
  rw [add_comm, add_pow]
  simp only [one_pow, mul_one, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow_mul',
    ← Polynomial.C_eq_natCast, Polynomial.coeff_C]
  by_cases hk : k ≤ d
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      split_ifs <;> omega
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hlt : b < k := lt_of_lt_of_le (Finset.mem_range.mp hb) (by omega)
    split_ifs <;> omega

private lemma coeff_termPoly (A : ℕ) (p : ℕ × ℕ) (k : ℕ) :
    (termPoly A p).coeff k = if p.2 ≤ k then Nat.choose (A - p.1) (k - p.2) else 0 := by
  unfold termPoly
  rw [Polynomial.coeff_X_pow_mul']
  split_ifs with h
  · exact coeff_one_add_X_pow (A - p.1) (k - p.2)
  · rfl

private lemma natDegree_termPoly_le (A : ℕ) (p : ℕ × ℕ) :
    (termPoly A p).natDegree ≤ A + p.2 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_termPoly]
  split_ifs with h
  · apply Nat.choose_eq_zero_of_lt
    omega
  · rfl

private lemma natDegree_polyOf_le (A : ℕ) (xs : List (ℕ × ℕ)) :
    (polyOf A xs).natDegree ≤ A + max2 xs := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  unfold polyOf
  rw [Polynomial.coeff_list_sum]
  refine List.sum_eq_zero fun c hc => ?_
  rw [List.mem_map] at hc
  rcases hc with ⟨q, hq, rfl⟩
  rw [List.mem_map] at hq
  rcases hq with ⟨p, hp, rfl⟩
  have hp2 : p.2 ≤ max2 xs := le_max2 hp
  exact Polynomial.coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt (natDegree_termPoly_le A p) (by omega))

private lemma choose_eq_sum_termPoly {A s r : ℕ} {p : ℕ × ℕ}
    (hpA : p.1 ≤ A) (hAs : A ≤ s) (hpr : p.2 ≤ r) :
    Nat.choose (s - p.1) (r - p.2) =
      ∑ k ∈ Finset.range (r + 1), (termPoly A p).coeff k * Nat.choose (s - A) (r - k) := by
  have hs_eq : s - p.1 = (A - p.1) + (s - A) := by omega
  rw [hs_eq, Nat.add_choose_eq]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Nat.choose (A - p.1) i * Nat.choose (s - A) j)]
  have hsplit : ∑ k ∈ Finset.range (r + 1), (termPoly A p).coeff k * Nat.choose (s - A) (r - k) =
      ∑ k ∈ Finset.Ico p.2 (r + 1), Nat.choose (A - p.1) (k - p.2) * Nat.choose (s - A) (r - k) := by
    have h1 : Finset.range (r + 1) = Finset.range p.2 ∪ Finset.Ico p.2 (r + 1) := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [h1, Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 => by
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega)]
    have hzero : ∑ k ∈ Finset.range p.2, (termPoly A p).coeff k * Nat.choose (s - A) (r - k) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [coeff_termPoly, if_neg (by omega), zero_mul]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    rw [coeff_termPoly, if_pos hk.1]
  rw [hsplit]
  refine Finset.sum_nbij (fun i => i + p.2) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Ico]
    omega
  · intro i₁ _ i₂ _ h
    dsimp at h; omega
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_Ico] at hk
    exact ⟨k - p.2, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
  · intro i hi
    rw [Finset.mem_range] at hi
    congr 2 <;> omega

private lemma binomialSum_eq_polyOf {A s r : ℕ} {xs : List (ℕ × ℕ)}
    (hA : max1 xs ≤ A) (hAs : A ≤ s) (hr : max2 xs ≤ r) :
    binomialSum xs s r =
      ∑ k ∈ Finset.range (r + 1), (polyOf A xs).coeff k * Nat.choose (s - A) (r - k) := by
  unfold binomialSum polyOf
  induction xs with
  | nil => simp
  | cons p xs ih =>
    have hp1 : p.1 ≤ A := le_trans (le_max1 List.mem_cons_self) hA
    have hp2 : p.2 ≤ r := le_trans (le_max2 List.mem_cons_self) hr
    have hA' : max1 xs ≤ A := max1_le fun q hq => le_trans (le_max1 (List.mem_cons_of_mem p hq)) hA
    have hr' : max2 xs ≤ r := max2_le fun q hq => le_trans (le_max2 (List.mem_cons_of_mem p hq)) hr
    simp only [List.map_cons, List.sum_cons, Polynomial.coeff_add, add_mul, Finset.sum_add_distrib]
    rw [choose_eq_sum_termPoly hp1 hAs hp2, ih hA' hr']

private lemma equivalent_iff_polyOf_eq (xs ys : List (ℕ × ℕ)) :
    equivalent xs ys ↔ polyOf (max (max1 xs) (max1 ys)) xs = polyOf (max (max1 xs) (max1 ys)) ys := by
  set A := max (max1 xs) (max1 ys)
  constructor
  · intro heq
    set P := polyOf A xs
    set Q := polyOf A ys
    set M := max A (max (max2 xs) (max2 ys))
    set D := max P.natDegree Q.natDegree
    have hsum_eq : ∀ s r : ℕ, M ≤ s → M ≤ r →
        ∑ k ∈ Finset.range (r + 1), P.coeff k * Nat.choose (s - A) (r - k) =
        ∑ k ∈ Finset.range (r + 1), Q.coeff k * Nat.choose (s - A) (r - k) := by
      intro s r hs hr
      have hbs_x : boundsShifts xs s r := fun p hp => by
        have h1 : p.1 ≤ A := le_trans (le_max1 hp) (le_max_left _ _)
        have h2 : p.2 ≤ max2 xs := le_max2 hp
        omega
      have hbs_y : boundsShifts ys s r := fun p hp => by
        have h1 : p.1 ≤ A := le_trans (le_max1 hp) (le_max_right _ _)
        have h2 : p.2 ≤ max2 ys := le_max2 hp
        omega
      rw [← binomialSum_eq_polyOf (le_max_left _ _) (by omega) (by omega),
        ← binomialSum_eq_polyOf (le_max_right _ _) (by omega) (by omega)]
      exact heq s r hbs_x hbs_y
    have hcoeff_above : ∀ k : ℕ, D < k → P.coeff k = Q.coeff k := by
      intro k hk
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_left _ _) hk),
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_right _ _) hk)]
    have hcoeff_all : ∀ j : ℕ, j ≤ D + 1 → ∀ k : ℕ, D + 1 - j ≤ k → P.coeff k = Q.coeff k := by
      intro j
      induction j with
      | zero =>
        intro _ k hk
        exact hcoeff_above k (by omega)
      | succ j ih =>
        intro hj k hk
        by_cases hgt : D + 1 - j ≤ k
        · exact ih (by omega) k hgt
        · have hk_eq : k = D - j := by omega
          subst hk_eq
          set r := M + D
          set s := A + (r - (D - j))
          have h1 := hsum_eq s r (by omega) (by omega)
          have hsplit_P : ∑ i ∈ Finset.range (r + 1), P.coeff i * Nat.choose (s - A) (r - i) =
              P.coeff (D - j) + ∑ i ∈ Finset.Ico (D - j + 1) (r + 1), P.coeff i * Nat.choose (s - A) (r - i) := by
            have hun : Finset.range (r + 1) = Finset.range (D - j) ∪ insert (D - j) (Finset.Ico (D - j + 1) (r + 1)) := by
              ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico]; omega
            rw [hun, Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 => by
              simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico] at h1 h2; omega)]
            have hzero : ∑ i ∈ Finset.range (D - j), P.coeff i * Nat.choose (s - A) (r - i) = 0 := by
              refine Finset.sum_eq_zero fun i hi => ?_
              rw [Finset.mem_range] at hi
              rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
            rw [hzero, zero_add, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
            have hself : Nat.choose (s - A) (r - (D - j)) = 1 := by
              rw [show s - A = r - (D - j) by omega, Nat.choose_self]
            rw [hself, mul_one]
          have hsplit_Q : ∑ i ∈ Finset.range (r + 1), Q.coeff i * Nat.choose (s - A) (r - i) =
              Q.coeff (D - j) + ∑ i ∈ Finset.Ico (D - j + 1) (r + 1), Q.coeff i * Nat.choose (s - A) (r - i) := by
            have hun : Finset.range (r + 1) = Finset.range (D - j) ∪ insert (D - j) (Finset.Ico (D - j + 1) (r + 1)) := by
              ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico]; omega
            rw [hun, Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 => by
              simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico] at h1 h2; omega)]
            have hzero : ∑ i ∈ Finset.range (D - j), Q.coeff i * Nat.choose (s - A) (r - i) = 0 := by
              refine Finset.sum_eq_zero fun i hi => ?_
              rw [Finset.mem_range] at hi
              rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
            rw [hzero, zero_add, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
            have hself : Nat.choose (s - A) (r - (D - j)) = 1 := by
              rw [show s - A = r - (D - j) by omega, Nat.choose_self]
            rw [hself, mul_one]
          rw [hsplit_P, hsplit_Q] at h1
          have htail : ∑ i ∈ Finset.Ico (D - j + 1) (r + 1), P.coeff i * Nat.choose (s - A) (r - i) =
              ∑ i ∈ Finset.Ico (D - j + 1) (r + 1), Q.coeff i * Nat.choose (s - A) (r - i) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.mem_Ico] at hi
            rw [ih (by omega) i (by omega)]
          omega
    ext k
    exact hcoeff_all (D + 1) le_rfl k (by omega)
  · intro hpoly s r hbx hby
    have hAs : A ≤ s := max_le (max1_le fun p hp => (hbx p hp).1) (max1_le fun p hp => (hby p hp).1)
    have hrx : max2 xs ≤ r := max2_le fun p hp => (hbx p hp).2.2.2
    have hry : max2 ys ≤ r := max2_le fun p hp => (hby p hp).2.2.2
    rw [binomialSum_eq_polyOf (le_max_left _ _) hAs hrx,
      binomialSum_eq_polyOf (le_max_right _ _) hAs hry, hpoly]

-- Multiplicity of (1 + X) in a sparse nonzero polynomial in ℤ[X]
private lemma pow_one_add_X_dvd_lt_support_card :
    ∀ L : ℕ, ∀ F : Polynomial ℤ, F ≠ 0 → F.support.card ≤ L →
      ∀ m : ℕ, (1 + Polynomial.X : Polynomial ℤ) ^ m ∣ F → m < L := by
  intro L
  induction L with
  | zero =>
    intro F hF hcard
    have h0 : F.support = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    exact absurd (Polynomial.support_eq_empty.mp h0) hF
  | succ L ih =>
    intro F hF hcard m hdvd
    cases m with
    | zero => exact Nat.succ_pos L
    | succ m =>
      set d := F.natTrailingDegree
      have hX_dvd : Polynomial.X ^ d ∣ F := Polynomial.X_pow_dvd_iff.mpr fun k hk =>
        Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hk
      obtain ⟨G, hFG⟩ := hX_dvd
      have hG_ne : G ≠ 0 := fun h0 => hF (by rw [hFG, h0, mul_zero])
      have hG0 : G.coeff 0 ≠ 0 := by
        intro h0
        have hF_d : F.coeff d = 0 := by
          rw [hFG, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, h0]
        exact (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hF) hF_d
      have hG_card : G.support.card = F.support.card := by
        refine Finset.card_bij (fun k _ => k + d) ?_ ?_ ?_
        · intro j hj
          rw [Polynomial.mem_support_iff] at hj ⊢
          rw [hFG, Polynomial.coeff_X_pow_mul', if_pos (Nat.le_add_left d j), Nat.add_sub_cancel]
          exact hj
        · intro a _ b _ h
          exact Nat.add_right_cancel h
        · intro k hk
          rw [Polynomial.mem_support_iff, hFG, Polynomial.coeff_X_pow_mul'] at hk
          split_ifs at hk with hdk
          · exact ⟨k - d, Polynomial.mem_support_iff.mpr hk, Nat.sub_add_cancel hdk⟩
          · exact absurd rfl hk
      have hcop : IsCoprime ((1 + Polynomial.X : Polynomial ℤ) ^ (m + 1)) (Polynomial.X ^ d) := by
        have h1 : IsCoprime (1 + Polynomial.X : Polynomial ℤ) Polynomial.X :=
          ⟨1, -1, by ring⟩
        exact (h1.pow_left).pow_right
      have hdvdG : (1 + Polynomial.X : Polynomial ℤ) ^ (m + 1) ∣ G := by
        rw [hFG] at hdvd
        exact hcop.dvd_of_dvd_mul_left hdvd
      have hdvdG' : (1 + Polynomial.X : Polynomial ℤ) ^ m ∣ G.derivative := by
        obtain ⟨H, rfl⟩ := hdvdG
        rw [Polynomial.derivative_mul, Polynomial.derivative_pow]
        have hd1 : Polynomial.derivative (1 + Polynomial.X : Polynomial ℤ) = 1 := by simp
        simp only [hd1, mul_one, Nat.add_sub_cancel]
        refine dvd_add ?_ ?_
        · exact ⟨((m + 1 : ℕ) : Polynomial ℤ) * H, by rw [Polynomial.C_eq_natCast]; ring⟩
        · rw [pow_succ]
          exact ⟨(1 + Polynomial.X) * H.derivative, by ring⟩
      have hG'_ne : G.derivative ≠ 0 := by
        intro h0
        have hGconst : G = Polynomial.C (G.coeff 0) :=
          Polynomial.eq_C_of_natDegree_eq_zero (by
            by_contra hne
            have h1 : G.coeff G.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hG_ne
            have h2 := congrArg (fun p => p.coeff (G.natDegree - 1)) h0
            rw [Polynomial.coeff_derivative, Polynomial.coeff_zero,
              Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)] at h2
            have h3 : ((G.natDegree - 1 : ℕ) : ℤ) + 1 ≠ 0 := by omega
            exact mul_ne_zero h1 h3 h2)
        obtain ⟨H, hGH⟩ := hdvdG
        have hev := congrArg (Polynomial.eval (-1 : ℤ)) hGH
        rw [hGconst, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X] at hev
        simp at hev
        exact hG0 hev
      have hG'_card : G.derivative.support.card ≤ L := by
        have hsub : G.derivative.support ⊆ (G.support.erase 0).image (fun k => k - 1) := by
          intro k hk
          rw [Polynomial.mem_support_iff, Polynomial.coeff_derivative] at hk
          have hne : G.coeff (k + 1) ≠ 0 := fun h0 => hk (by rw [h0, zero_mul])
          exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_erase.mpr ⟨Nat.succ_ne_zero k,
            Polynomial.mem_support_iff.mpr hne⟩, Nat.add_sub_cancel k 1⟩
        have h0mem : (0 : ℕ) ∈ G.support := Polynomial.mem_support_iff.mpr hG0
        have h1 : G.derivative.support.card ≤ ((G.support.erase 0).image (fun k => k - 1)).card :=
          Finset.card_le_card hsub
        have h2 : ((G.support.erase 0).image (fun k => k - 1)).card ≤ (G.support.erase 0).card :=
          Finset.card_image_le
        have h3 : (G.support.erase 0).card = G.support.card - 1 := Finset.card_erase_of_mem h0mem
        omega
      have hm_lt := ih G.derivative hG'_ne hG'_card m hdvdG'
      omega

private def gapBound (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => gapBound N k + N * (gapBound N k + 1)

private lemma support_card_termPoly_le (A : ℕ) (p : ℕ × ℕ) :
    (termPoly A p).support.card ≤ (A - p.1) + 1 := by
  have hsub : (termPoly A p).support ⊆ Finset.Ico p.2 (p.2 + (A - p.1) + 1) := by
    intro k hk
    rw [Polynomial.mem_support_iff, coeff_termPoly] at hk
    rw [Finset.mem_Ico]
    split_ifs at hk with h
    · have hle : k - p.2 ≤ A - p.1 := by
        by_contra hgt
        exact hk (Nat.choose_eq_zero_of_lt (by omega))
      omega
    · exact absurd rfl hk
  exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)

private lemma support_card_polyOf_le (A d : ℕ) (zs : List (ℕ × ℕ))
    (hd : ∀ p ∈ zs, A - p.1 ≤ d) :
    (polyOf A zs).support.card ≤ zs.length * (d + 1) := by
  induction zs with
  | nil => simp [polyOf]
  | cons p zs ih =>
    simp only [polyOf, List.map_cons, List.sum_cons, List.length_cons]
    have h1 : (termPoly A p + polyOf A zs).support.card ≤
        (termPoly A p).support.card + (polyOf A zs).support.card :=
      (Finset.card_le_card Polynomial.support_add).trans (Finset.card_union_le _ _)
    have h2 : (termPoly A p).support.card ≤ d + 1 :=
      (support_card_termPoly_le A p).trans (Nat.add_le_add_right (hd p List.mem_cons_self) 1)
    have h3 : (polyOf A zs).support.card ≤ zs.length * (d + 1) :=
      ih fun q hq => hd q (List.mem_cons_of_mem p hq)
    calc (termPoly A p + (zs.map (termPoly A)).sum).support.card
        ≤ (termPoly A p).support.card + (polyOf A zs).support.card := h1
      _ ≤ (d + 1) + zs.length * (d + 1) := Nat.add_le_add h2 h3
      _ = (zs.length + 1) * (d + 1) := by ring

private lemma polyOf_ne_zero_of_nonempty (A : ℕ) {zs : List (ℕ × ℕ)} (hzs : zs ≠ []) :
    polyOf A zs ≠ 0 := by
  intro h0
  have hev := congrArg (Polynomial.eval 1) h0
  rw [Polynomial.eval_zero] at hev
  cases zs with
  | nil => exact hzs rfl
  | cons p zs =>
    simp only [polyOf, List.map_cons, List.sum_cons, Polynomial.eval_add, termPoly,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      one_pow, one_mul] at hev
    have hpos : 0 < (1 + 1 : ℕ) ^ (A - p.1) := pow_pos (by norm_num) _
    omega

private lemma map_int_polyOf_dvd (A h : ℕ) (zs : List (ℕ × ℕ)) (hh : ∀ p ∈ zs, p.1 ≤ h) :
    (1 + Polynomial.X : Polynomial ℤ) ^ (A - h) ∣ (polyOf A zs).map (Nat.castRingHom ℤ) := by
  induction zs with
  | nil => simp [polyOf]
  | cons p zs ih =>
    simp only [polyOf, List.map_cons, List.sum_cons, Polynomial.map_add]
    refine dvd_add ?_ (ih fun q hq => hh q (List.mem_cons_of_mem p hq))
    have hp : p.1 ≤ h := hh p List.mem_cons_self
    have hle : A - h ≤ A - p.1 := by omega
    simp only [termPoly, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_one, Polynomial.map_X]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ hle) _

private lemma polyOf_filter_add (A : ℕ) (ys : List (ℕ × ℕ)) (pred : ℕ × ℕ → Bool) :
    polyOf A (ys.filter pred) + polyOf A (ys.filter fun p => !pred p) = polyOf A ys := by
  induction ys with
  | nil => simp [polyOf]
  | cons p ys ih =>
    simp only [List.filter_cons]
    cases hp : pred p
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      unfold polyOf at ih ⊢
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      rw [← ih, add_left_comm]
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      unfold polyOf at ih ⊢
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      rw [← ih, add_assoc]

private lemma max1_ys_bound {xs ys : List (ℕ × ℕ)} (heq : equivalent xs ys)
    (hlen : ys.length ≤ xs.length) :
    max1 ys ≤ max1 xs + gapBound xs.length xs.length := by
  set A := max1 xs
  set N := xs.length
  set D := max A (max1 ys)
  have hpoly_eq : polyOf D xs = polyOf D ys := (equivalent_iff_polyOf_eq xs ys).mp heq
  have hstep : ∀ k : ℕ, ∀ h : ℕ, A ≤ h →
      (ys.filter fun p => decide (h < p.1)).length ≤ k →
      max1 ys - h ≤ gapBound N k := by
    intro k
    induction k with
    | zero =>
      intro h _ hfilt
      have hempty : ys.filter (fun p => decide (h < p.1)) = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hfilt)
      have hle : max1 ys ≤ h := max1_le fun p hp => by
        by_contra hgt
        have hmem : p ∈ ys.filter (fun p => decide (h < p.1)) :=
          List.mem_filter.mpr ⟨hp, decide_eq_true (by omega)⟩
        rw [hempty] at hmem
        exact List.not_mem_nil hmem
      omega
    | succ k ih =>
      intro h hh hfilt
      by_cases hle : max1 ys ≤ h
      · omega
      · push Not at hle
        have hD_eq : D = max1 ys := max_eq_right (by omega)
        let hi := ys.filter fun p => decide (h < p.1)
        have hhi_ne : hi ≠ [] := by
          intro hempty
          have hle' : max1 ys ≤ h := max1_le fun p hp => by
            by_contra hgt
            have hmem : p ∈ hi := List.mem_filter.mpr ⟨hp, decide_eq_true (by omega)⟩
            rw [hempty] at hmem
            exact List.not_mem_nil hmem
          omega
        -- Pick minimum p.1 among hi
        have hex_min : ∃ p₀ ∈ hi, ∀ p ∈ hi, p₀.1 ≤ p.1 := by
          have hne_fin : (hi.toFinset).Nonempty := by
            obtain ⟨p, l, hhi⟩ := List.exists_cons_of_ne_nil hhi_ne
            exact ⟨p, List.mem_toFinset.mpr (by rw [hhi]; exact List.mem_cons_self)⟩
          obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image hi.toFinset Prod.fst hne_fin
          exact ⟨p₀, List.mem_toFinset.mp hp₀, fun p hp => hmin p (List.mem_toFinset.mpr hp)⟩
        obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hex_min
        have hp₀_gt : h < p₀.1 := of_decide_eq_true (List.mem_filter.mp hp₀_mem).2
        have hhi'_lt : (ys.filter fun p => decide (p₀.1 < p.1)).length ≤ k := by
          have hsub : (ys.filter fun p => decide (p₀.1 < p.1)).length < hi.length := by
            have h1 : (ys.filter fun p => decide (p₀.1 < p.1)) =
                hi.filter fun p => decide (p₀.1 < p.1) := by
              rw [List.filter_filter]
              refine List.filter_congr fun p _ => ?_
              by_cases h1 : p₀.1 < p.1
              · simp [h1, show h < p.1 by omega]
              · simp [h1]
            rw [h1]
            have hle_f := List.length_filter_le (fun p : ℕ × ℕ => decide (p₀.1 < p.1)) hi
            have hne_f : (hi.filter fun p => decide (p₀.1 < p.1)).length ≠ hi.length := by
              intro heq_len
              have hall := List.length_filter_eq_length_iff.mp heq_len p₀ hp₀_mem
              exact Nat.lt_irrefl p₀.1 (of_decide_eq_true hall)
            omega
          have hhi_le : hi.length ≤ k + 1 := hfilt
          omega
        have hih := ih p₀.1 (by omega) hhi'_lt
        have hd_hi : ∀ p ∈ hi, D - p.1 ≤ gapBound N k := by
          intro p hp
          have h1 : p₀.1 ≤ p.1 := hp₀_min p hp
          omega
        have hsupp_hi : (polyOf D hi).support.card ≤ N * (gapBound N k + 1) := by
          have h1 := support_card_polyOf_le D (gapBound N k) hi hd_hi
          have hlen_hi : hi.length ≤ N := (List.length_filter_le _ ys).trans hlen
          exact h1.trans (Nat.mul_le_mul_right _ hlen_hi)
        have hhi_nz : (polyOf D hi).map (Nat.castRingHom ℤ) ≠ 0 := by
          intro h0
          apply polyOf_ne_zero_of_nonempty D hhi_ne
          ext j
          have hj := congrArg (fun q => q.coeff j) h0
          rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hj
          simpa using hj
        have hhi_supp_Z : ((polyOf D hi).map (Nat.castRingHom ℤ)).support.card ≤ N * (gapBound N k + 1) := by
          have hsub : ((polyOf D hi).map (Nat.castRingHom ℤ)).support ⊆ (polyOf D hi).support :=
            Polynomial.support_map_subset _ _
          exact (Finset.card_le_card hsub).trans hsupp_hi
        have hdvd_hi : (1 + Polynomial.X : Polynomial ℤ) ^ (D - h) ∣
            (polyOf D hi).map (Nat.castRingHom ℤ) := by
          let lo := ys.filter fun p => !decide (h < p.1)
          have hsplit := polyOf_filter_add D ys (fun p => decide (h < p.1))
          have hsub_Z : (polyOf D hi).map (Nat.castRingHom ℤ) =
              (polyOf D xs).map (Nat.castRingHom ℤ) - (polyOf D lo).map (Nat.castRingHom ℤ) := by
            have h1 := congrArg (Polynomial.map (Nat.castRingHom ℤ)) hsplit
            rw [Polynomial.map_add, ← hpoly_eq] at h1
            exact eq_sub_of_add_eq h1
          rw [hsub_Z]
          refine dvd_sub (map_int_polyOf_dvd D h xs fun p hp => le_trans (le_max1 hp) hh)
            (map_int_polyOf_dvd D h lo fun p hp => ?_)
          have hp_f := (List.mem_filter.mp hp).2
          simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hp_f
          exact hp_f
        have hlt_D := pow_one_add_X_dvd_lt_support_card (N * (gapBound N k + 1))
          ((polyOf D hi).map (Nat.castRingHom ℤ)) hhi_nz hhi_supp_Z (D - h) hdvd_hi
        simp only [gapBound]
        omega
  have hfinal := hstep N A le_rfl ((List.length_filter_le _ ys).trans hlen)
  omega

private lemma max2_ys_bound {xs ys : List (ℕ × ℕ)} (heq : equivalent xs ys)
    (hlen : ys.length ≤ xs.length) :
    max2 ys ≤ max1 xs + gapBound xs.length xs.length + max2 xs := by
  set D := max (max1 xs) (max1 ys)
  have hpoly_eq : polyOf D xs = polyOf D ys := (equivalent_iff_polyOf_eq xs ys).mp heq
  have hmax1 : max1 ys ≤ max1 xs + gapBound xs.length xs.length := max1_ys_bound heq hlen
  refine max2_le fun p hp => ?_
  have hcoeff_pos : 0 < (polyOf D ys).coeff (p.2 + (D - p.1)) := by
    have hmem_coeff : ∀ zs : List (ℕ × ℕ), p ∈ zs → 0 < (polyOf D zs).coeff (p.2 + (D - p.1)) := by
      intro zs hzs
      induction zs with
      | nil => exact absurd hzs List.not_mem_nil
      | cons q zs ih =>
        simp only [polyOf, List.map_cons, List.sum_cons, Polynomial.coeff_add]
        rcases List.mem_cons.mp hzs with rfl | hzs'
        · rw [coeff_termPoly, if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left, Nat.choose_self]
          omega
        · exact Nat.add_pos_right _ (ih hzs')
    exact hmem_coeff ys hp
  have hdeg_le : p.2 + (D - p.1) ≤ (polyOf D ys).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (Nat.pos_iff_ne_zero.mp hcoeff_pos)
  rw [← hpoly_eq] at hdeg_le
  have hdeg_xs := natDegree_polyOf_le D xs
  have hp1 : p.1 ≤ max1 ys := le_max1 hp
  omega

-- Computable algorithm
private def fact (n : ℕ) : ℕ := n.factorial

private lemma primrec_fact : Primrec fact := by
  have hstep : Primrec₂ (fun (_ : ℕ) (p : ℕ × ℕ) => (p.1 + 1) * p.2) :=
    Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  have hrec : Primrec₂ (fun (_ : ℕ) (n : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun k acc => (k + 1) * acc) n) :=
    Primrec.nat_rec (Primrec.const 1) hstep
  have h : fact = fun n => Nat.rec (motive := fun _ => ℕ) 1 (fun k acc => (k + 1) * acc) n := by
    funext n
    induction n with
    | zero => rfl
    | succ k ih =>
      show (k + 1).factorial = (k + 1) * Nat.rec (motive := fun _ => ℕ) 1 (fun k acc => (k + 1) * acc) k
      rw [Nat.factorial_succ, ← ih]; rfl
  rw [h]
  exact hrec.comp Primrec.id Primrec.id

private def chooseC (n k : ℕ) : ℕ :=
  if k ≤ n then fact n / (fact k * fact (n - k)) else 0

private lemma chooseC_eq (n k : ℕ) : chooseC n k = Nat.choose n k := by
  unfold chooseC fact
  split_ifs with h
  · exact (Nat.choose_eq_factorial_div_factorial h).symm
  · exact (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)).symm

private lemma primrec_chooseC : Primrec₂ chooseC := by
  unfold chooseC
  exact Primrec.ite (PrimrecRel.comp Primrec.nat_le Primrec.snd Primrec.fst)
    (Primrec.nat_div.comp (primrec_fact.comp Primrec.fst)
      (Primrec.nat_mul.comp (primrec_fact.comp Primrec.snd)
        (primrec_fact.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))))
    (Primrec.const 0)

private lemma primrec_max : Primrec₂ (max : ℕ → ℕ → ℕ) := by
  have h : (fun p : ℕ × ℕ => max p.1 p.2) = fun p => if p.1 ≤ p.2 then p.2 else p.1 := by
    funext p; exact max_def p.1 p.2
  show Primrec (fun p : ℕ × ℕ => max p.1 p.2)
  rw [h]
  exact Primrec.ite (PrimrecRel.comp Primrec.nat_le Primrec.fst Primrec.snd)
    Primrec.snd Primrec.fst

private lemma primrec_max1 : Primrec max1 := by
  have hstep : Primrec₂ (fun (_ : List (ℕ × ℕ)) (q : ℕ × (ℕ × ℕ)) => max q.1 q.2.1) :=
    primrec_max.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_foldl Primrec.id (Primrec.const 0) hstep

private lemma primrec_max2 : Primrec max2 := by
  have hstep : Primrec₂ (fun (_ : List (ℕ × ℕ)) (q : ℕ × (ℕ × ℕ)) => max q.1 q.2.2) :=
    primrec_max.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_foldl Primrec.id (Primrec.const 0) hstep

private lemma primrec_gapBound : Primrec₂ gapBound := by
  have h : gapBound = fun N k => Nat.rec (motive := fun _ => ℕ) 0 (fun _ acc => acc + N * (acc + 1)) k := by
    funext N k
    induction k with
    | zero => rfl
    | succ k ih => simp [gapBound, ih]
  rw [h]
  have hstep : Primrec₂ (fun (N : ℕ) (p : ℕ × ℕ) => p.2 + N * (p.2 + 1)) :=
    Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.nat_mul.comp Primrec.fst (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)))
  exact Primrec.nat_rec (Primrec.const 0) hstep

private def polyCoeff (A : ℕ) (xs : List (ℕ × ℕ)) (k : ℕ) : ℕ :=
  xs.foldl (fun acc p => acc + if p.2 ≤ k then chooseC (A - p.1) (k - p.2) else 0) 0

private lemma polyCoeff_eq (A : ℕ) (xs : List (ℕ × ℕ)) (k : ℕ) :
    polyCoeff A xs k = (polyOf A xs).coeff k := by
  have hgen : ∀ init : ℕ,
      xs.foldl (fun acc p => acc + if p.2 ≤ k then chooseC (A - p.1) (k - p.2) else 0) init =
        init + (polyOf A xs).coeff k := by
    induction xs with
    | nil => intro init; simp [polyOf]
    | cons p xs ih =>
      intro init
      simp only [List.foldl_cons, polyOf, List.map_cons, List.sum_cons, Polynomial.coeff_add]
      rw [ih, coeff_termPoly, chooseC_eq]
      unfold polyOf
      ring
  simpa [polyCoeff] using hgen 0

private lemma primrec_polyCoeff :
    Primrec (fun t : (ℕ × List (ℕ × ℕ)) × ℕ => polyCoeff t.1.1 t.1.2 t.2) := by
  have hstep : Primrec₂ (fun (t : (ℕ × List (ℕ × ℕ)) × ℕ) (q : ℕ × (ℕ × ℕ)) =>
      q.1 + if q.2.2 ≤ t.2 then chooseC (t.1.1 - q.2.1) (t.2 - q.2.2) else 0) := by
    show Primrec (fun q : ((ℕ × List (ℕ × ℕ)) × ℕ) × (ℕ × (ℕ × ℕ)) =>
      q.2.1 + if q.2.2.2 ≤ q.1.2 then chooseC (q.1.1.1 - q.2.2.1) (q.1.2 - q.2.2.2) else 0)
    refine Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) ?_
    refine Primrec.ite
      (PrimrecRel.comp Primrec.nat_le (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp Primrec.fst))
      (primrec_chooseC.comp
        (Primrec.nat_sub.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.const 0)
  exact (Primrec.list_foldl (f := fun t : (ℕ × List (ℕ × ℕ)) × ℕ => t.1.2)
    (g := fun _ => 0) (Primrec.snd.comp Primrec.fst) (Primrec.const 0) hstep).of_eq fun t => by
    unfold polyCoeff; rfl

private def equivBool (xs ys : List (ℕ × ℕ)) : Bool :=
  let A := max (max1 xs) (max1 ys)
  let D := A + max (max2 xs) (max2 ys) + 1
  (List.range D).foldl (fun b k => b && decide (polyCoeff A xs k = polyCoeff A ys k)) true

private lemma equivBool_eq_true (xs ys : List (ℕ × ℕ)) :
    equivBool xs ys = true ↔ equivalent xs ys := by
  rw [equivalent_iff_polyOf_eq]
  set A := max (max1 xs) (max1 ys)
  set D := A + max (max2 xs) (max2 ys) + 1
  have hfold : ∀ (l : List ℕ) (b : Bool),
      l.foldl (fun acc k => acc && decide (polyCoeff A xs k = polyCoeff A ys k)) b = true ↔
        b = true ∧ ∀ k ∈ l, polyCoeff A xs k = polyCoeff A ys k := by
    intro l
    induction l with
    | nil => intro b; simp
    | cons k l ih =>
      intro b
      simp only [List.foldl_cons, ih, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons,
        forall_eq_or_imp]
      tauto
  change (List.range D).foldl (fun b k => b && decide (polyCoeff A xs k = polyCoeff A ys k)) true = true ↔
    polyOf A xs = polyOf A ys
  rw [hfold]
  simp only [true_and]
  constructor
  · intro h
    ext k
    by_cases hk : k < D
    · have h1 := h k (List.mem_range.mpr hk)
      rwa [polyCoeff_eq, polyCoeff_eq] at h1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (natDegree_polyOf_le A xs) (by omega)),
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (natDegree_polyOf_le A ys) (by omega))]
  · intro h k _
    rw [polyCoeff_eq, polyCoeff_eq, h]

private lemma primrec_equivBool : Primrec₂ equivBool := by
  show Primrec (fun p : List (ℕ × ℕ) × List (ℕ × ℕ) => equivBool p.1 p.2)
  have hA : Primrec (fun p : List (ℕ × ℕ) × List (ℕ × ℕ) => max (max1 p.1) (max1 p.2)) :=
    primrec_max.comp (primrec_max1.comp Primrec.fst) (primrec_max1.comp Primrec.snd)
  have hD : Primrec (fun p : List (ℕ × ℕ) × List (ℕ × ℕ) =>
      max (max1 p.1) (max1 p.2) + max (max2 p.1) (max2 p.2) + 1) :=
    Primrec.succ.comp (Primrec.nat_add.comp hA
      (primrec_max.comp (primrec_max2.comp Primrec.fst) (primrec_max2.comp Primrec.snd)))
  have hstep : Primrec₂ (fun (p : List (ℕ × ℕ) × List (ℕ × ℕ)) (bk : Bool × ℕ) =>
      bk.1 && decide (polyCoeff (max (max1 p.1) (max1 p.2)) p.1 bk.2 =
        polyCoeff (max (max1 p.1) (max1 p.2)) p.2 bk.2)) := by
    show Primrec (fun q : (List (ℕ × ℕ) × List (ℕ × ℕ)) × (Bool × ℕ) =>
      q.2.1 && decide (polyCoeff (max (max1 q.1.1) (max1 q.1.2)) q.1.1 q.2.2 =
        polyCoeff (max (max1 q.1.1) (max1 q.1.2)) q.1.2 q.2.2))
    have hA' : Primrec (fun q : (List (ℕ × ℕ) × List (ℕ × ℕ)) × (Bool × ℕ) =>
        max (max1 q.1.1) (max1 q.1.2)) := hA.comp Primrec.fst
    have hc1 : Primrec (fun q : (List (ℕ × ℕ) × List (ℕ × ℕ)) × (Bool × ℕ) =>
        polyCoeff (max (max1 q.1.1) (max1 q.1.2)) q.1.1 q.2.2) :=
      primrec_polyCoeff.comp ((hA'.pair (Primrec.fst.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.snd))
    have hc2 : Primrec (fun q : (List (ℕ × ℕ) × List (ℕ × ℕ)) × (Bool × ℕ) =>
        polyCoeff (max (max1 q.1.1) (max1 q.1.2)) q.1.2 q.2.2) :=
      primrec_polyCoeff.comp ((hA'.pair (Primrec.snd.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.snd))
    have heq_p : PrimrecPred (fun q : (List (ℕ × ℕ) × List (ℕ × ℕ)) × (Bool × ℕ) =>
        polyCoeff (max (max1 q.1.1) (max1 q.1.2)) q.1.1 q.2.2 =
        polyCoeff (max (max1 q.1.1) (max1 q.1.2)) q.1.2 q.2.2) :=
      PrimrecRel.comp Primrec.eq hc1 hc2
    have hdec : Primrec (fun q : (List (ℕ × ℕ) × List (ℕ × ℕ)) × (Bool × ℕ) =>
        decide (polyCoeff (max (max1 q.1.1) (max1 q.1.2)) q.1.1 q.2.2 =
          polyCoeff (max (max1 q.1.1) (max1 q.1.2)) q.1.2 q.2.2)) :=
      (Primrec.ite heq_p (Primrec.const true) (Primrec.const false)).of_eq fun q => by
        by_cases hq : polyCoeff (max (max1 q.1.1) (max1 q.1.2)) q.1.1 q.2.2 =
            polyCoeff (max (max1 q.1.1) (max1 q.1.2)) q.1.2 q.2.2 <;> simp [hq]
    exact Primrec.and.comp (Primrec.fst.comp Primrec.snd) hdec
  exact (Primrec.list_foldl (f := fun p : List (ℕ × ℕ) × List (ℕ × ℕ) =>
      List.range (max (max1 p.1) (max1 p.2) + max (max2 p.1) (max2 p.2) + 1))
    (g := fun _ : List (ℕ × ℕ) × List (ℕ × ℕ) => true)
    (Primrec.list_range.comp hD) (Primrec.const true) hstep).of_eq fun p => by
    unfold equivBool; rfl

private def allPairs (U₁ U₂ : ℕ) : List (ℕ × ℕ) :=
  (List.range (U₁ + 1)).flatMap fun a => (List.range (U₂ + 1)).map fun b => (a, b)

private lemma mem_allPairs {U₁ U₂ : ℕ} {p : ℕ × ℕ} (h1 : p.1 ≤ U₁) (h2 : p.2 ≤ U₂) :
    p ∈ allPairs U₁ U₂ := by
  unfold allPairs
  rw [List.mem_flatMap]
  refine ⟨p.1, List.mem_range.mpr (Nat.lt_succ_of_le h1), ?_⟩
  rw [List.mem_map]
  exact ⟨p.2, List.mem_range.mpr (Nat.lt_succ_of_le h2), rfl⟩

private lemma primrec_allPairs : Primrec₂ allPairs := by
  show Primrec (fun p : ℕ × ℕ => allPairs p.1 p.2)
  unfold allPairs
  refine Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst)) ?_
  refine Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))) ?_
  exact (Primrec.snd.comp Primrec.fst).pair Primrec.snd

private def allLists (ps : List (ℕ × ℕ)) : ℕ → List (List (ℕ × ℕ))
  | 0 => [[]]
  | n + 1 =>
    let prev := allLists ps n
    prev ++ ps.flatMap fun p => prev.map fun l => p :: l

private lemma mem_allLists {ps : List (ℕ × ℕ)} {n : ℕ} {ys : List (ℕ × ℕ)}
    (hlen : ys.length ≤ n) (hmem : ∀ p ∈ ys, p ∈ ps) :
    ys ∈ allLists ps n := by
  induction n generalizing ys with
  | zero =>
    have h0 : ys = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst h0
    simp [allLists]
  | succ n ih =>
    cases ys with
    | nil =>
      simp only [allLists, List.mem_append]
      exact Or.inl (ih (Nat.zero_le n) fun _ h => absurd h List.not_mem_nil)
    | cons p ys =>
      simp only [allLists, List.mem_append, List.mem_flatMap, List.mem_map]
      refine Or.inr ⟨p, hmem p List.mem_cons_self, ys,
        ih (by simp at hlen; omega) fun q hq => hmem q (List.mem_cons_of_mem p hq), rfl⟩

private lemma primrec_allLists : Primrec₂ allLists := by
  have h : allLists =
      fun ps n => Nat.rec (motive := fun _ => List (List (ℕ × ℕ))) [[]]
        (fun _ prev => prev ++ ps.flatMap fun x => prev.map fun l => x :: l) n := by
    funext ps n
    induction n with
    | zero => rfl
    | succ n ih => simp [allLists, ih]
  rw [h]
  have hcons : Primrec₂ (fun (q : (List (ℕ × ℕ) × (ℕ × List (List (ℕ × ℕ)))) × (ℕ × ℕ)) (l : List (ℕ × ℕ)) =>
      q.2 :: l) :=
    Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hmap : Primrec₂ (fun (q : List (ℕ × ℕ) × (ℕ × List (List (ℕ × ℕ)))) (x : ℕ × ℕ) =>
      q.2.2.map fun l => x :: l) :=
    Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) hcons
  have hflat : Primrec (fun q : List (ℕ × ℕ) × (ℕ × List (List (ℕ × ℕ))) =>
      q.1.flatMap fun x => q.2.2.map fun l => x :: l) :=
    Primrec.list_flatMap Primrec.fst hmap
  have hstep : Primrec₂ (fun (ps : List (ℕ × ℕ)) (np : ℕ × List (List (ℕ × ℕ))) =>
      np.2 ++ ps.flatMap fun x => np.2.map fun l => x :: l) :=
    Primrec.list_append.comp (Primrec.snd.comp Primrec.snd) hflat
  exact Primrec.nat_rec (Primrec.const ([[]] : List (List (ℕ × ℕ)))) hstep

private def minimize (xs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let U₁ := max1 xs + gapBound xs.length xs.length
  let U₂ := U₁ + max2 xs
  let cands := allLists (allPairs U₁ U₂) xs.length
  cands.foldl (fun best ys => if equivBool xs ys && decide (ys.length < best.length) then ys else best) xs

private lemma primrec_minimize : Primrec minimize := by
  have hU₁ : Primrec (fun xs : List (ℕ × ℕ) => max1 xs + gapBound xs.length xs.length) :=
    Primrec.nat_add.comp primrec_max1
      (primrec_gapBound.comp Primrec.list_length Primrec.list_length)
  have hU₂ : Primrec (fun xs : List (ℕ × ℕ) => max1 xs + gapBound xs.length xs.length + max2 xs) :=
    Primrec.nat_add.comp hU₁ primrec_max2
  have hcands : Primrec (fun xs : List (ℕ × ℕ) =>
      allLists (allPairs (max1 xs + gapBound xs.length xs.length)
        (max1 xs + gapBound xs.length xs.length + max2 xs)) xs.length) :=
    primrec_allLists.comp (primrec_allPairs.comp hU₁ hU₂) Primrec.list_length
  have hstep : Primrec₂ (fun (xs : List (ℕ × ℕ)) (by_ : List (ℕ × ℕ) × List (ℕ × ℕ)) =>
      if equivBool xs by_.2 && decide (by_.2.length < by_.1.length) then by_.2 else by_.1) := by
    show Primrec (fun q : List (ℕ × ℕ) × (List (ℕ × ℕ) × List (ℕ × ℕ)) =>
      if equivBool q.1 q.2.2 && decide (q.2.2.length < q.2.1.length) then q.2.2 else q.2.1)
    have heq_b : Primrec (fun q : List (ℕ × ℕ) × (List (ℕ × ℕ) × List (ℕ × ℕ)) =>
        equivBool q.1 q.2.2) :=
      primrec_equivBool.comp Primrec.fst (Primrec.snd.comp Primrec.snd)
    have hlt_p : PrimrecPred (fun q : List (ℕ × ℕ) × (List (ℕ × ℕ) × List (ℕ × ℕ)) =>
        q.2.2.length < q.2.1.length) :=
      PrimrecRel.comp Primrec.nat_lt
        (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
    have hlt_b : Primrec (fun q : List (ℕ × ℕ) × (List (ℕ × ℕ) × List (ℕ × ℕ)) =>
        decide (q.2.2.length < q.2.1.length)) :=
      (Primrec.ite hlt_p (Primrec.const true) (Primrec.const false)).of_eq fun q => by
        by_cases hq : q.2.2.length < q.2.1.length <;> simp [hq]
    have hcond : PrimrecPred (fun q : List (ℕ × ℕ) × (List (ℕ × ℕ) × List (ℕ × ℕ)) =>
        (equivBool q.1 q.2.2 && decide (q.2.2.length < q.2.1.length)) = true) :=
      PrimrecRel.comp Primrec.eq (Primrec.and.comp heq_b hlt_b) (Primrec.const true)
    exact Primrec.ite hcond (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)
  exact (Primrec.list_foldl (f := fun xs : List (ℕ × ℕ) =>
      allLists (allPairs (max1 xs + gapBound xs.length xs.length)
        (max1 xs + gapBound xs.length xs.length + max2 xs)) xs.length)
    (g := fun xs => xs) hcands Primrec.id hstep).of_eq fun xs => by
    unfold minimize; rfl

private lemma minimize_spec (xs : List (ℕ × ℕ)) :
    equivalent xs (minimize xs) ∧ ∀ ys, equivalent xs ys → (minimize xs).length ≤ ys.length := by
  set U₁ := max1 xs + gapBound xs.length xs.length
  set U₂ := U₁ + max2 xs
  set cands := allLists (allPairs U₁ U₂) xs.length
  let step : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) :=
    fun best ys => if equivBool xs ys && decide (ys.length < best.length) then ys else best
  have hfold_spec : ∀ (l : List (List (ℕ × ℕ))) (init : List (ℕ × ℕ)),
      equivalent xs init →
      equivalent xs (l.foldl step init) ∧
      (l.foldl step init).length ≤ init.length ∧
      ∀ ys ∈ l, equivalent xs ys → (l.foldl step init).length ≤ ys.length := by
    intro l
    induction l with
    | nil =>
      intro init hinit
      exact ⟨hinit, le_rfl, fun _ h => absurd h List.not_mem_nil⟩
    | cons z l ih =>
      intro init hinit
      simp only [List.foldl_cons]
      have hstep_eq : equivalent xs (step init z) := by
        dsimp only [step]
        split_ifs with h
        · exact (equivBool_eq_true xs z).mp (Bool.and_eq_true _ _ |>.mp h).1
        · exact hinit
      have hstep_le_init : (step init z).length ≤ init.length := by
        dsimp only [step]
        split_ifs with h
        · exact le_of_lt (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).2)
        · exact le_rfl
      have hstep_le_z : equivalent xs z → (step init z).length ≤ z.length := by
        intro hz
        dsimp only [step]
        split_ifs with h
        · exact le_rfl
        · have hb : equivBool xs z = true := (equivBool_eq_true xs z).mpr hz
          simp only [hb, Bool.true_and, decide_eq_true_eq, not_lt] at h
          exact h
      obtain ⟨h1, h2, h3⟩ := ih (step init z) hstep_eq
      refine ⟨h1, h2.trans hstep_le_init, fun ys hys heq_ys => ?_⟩
      rcases List.mem_cons.mp hys with rfl | hys'
      · exact h2.trans (hstep_le_z heq_ys)
      · exact h3 ys hys' heq_ys
  have hrefl : equivalent xs xs := fun _ _ _ _ => rfl
  obtain ⟨h1, h2, h3⟩ := hfold_spec cands xs hrefl
  refine ⟨h1, fun ys heq_ys => ?_⟩
  by_cases hlen : ys.length ≤ xs.length
  · apply h3 ys _ heq_ys
    refine mem_allLists hlen fun p hp => mem_allPairs ?_ ?_
    · exact le_trans (le_max1 hp) (max1_ys_bound heq_ys hlen)
    · exact le_trans (le_max2 hp) (max2_ys_bound heq_ys hlen)
  · exact h2.trans (by omega)

end OMA.S_mo_187854.Proof

theorem OMA.solution : type_of% @OMA.S_mo_187854.main :=
  ⟨OMA.S_mo_187854.Proof.minimize,
    OMA.S_mo_187854.Proof.primrec_minimize.to_comp,
    OMA.S_mo_187854.Proof.minimize_spec⟩
