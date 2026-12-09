import OMAReductions.R_oeis_a345079_R1

-- Step oeis-a345079.R1.H1: hypothesis H1 of reduction oeis-a345079.R1
-- Credit: @AaronChapman
-- Spreads 0,1,2,3,4 at cyclotomic indices 2, 4, 1, 105, 330.

open Polynomial Finset

/-- Coefficients of `X^0, X^1, ...`. -/
private noncomputable def fromCoeffs : List ℤ → Polynomial ℤ
  | [] => 0
  | c :: cs => C c + X * fromCoeffs cs

private lemma coeff_fromCoeffs (cs : List ℤ) (i : ℕ) :
    (fromCoeffs cs).coeff i = cs.getD i 0 := by
  induction cs generalizing i with
  | nil => simp [fromCoeffs]
  | cons c cs ih =>
    cases i with
    | zero =>
      rw [fromCoeffs, coeff_add, coeff_C, if_pos rfl, coeff_X_mul_zero]
      simp
    | succ i =>
      rw [fromCoeffs, coeff_add, coeff_C, if_neg (by omega : i + 1 ≠ 0), coeff_X_mul, ih]
      simp [List.getD]

private lemma getD_zero_of_le {cs : List ℤ} {i : ℕ} (h : cs.length ≤ i) : cs.getD i 0 = 0 := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    cases i with
    | zero => simp at h
    | succ i =>
      simpa [List.getD] using ih (by simp at h; omega)

private lemma coeff_mul_lists (a b : List ℤ) (k : ℕ) :
    (fromCoeffs a * fromCoeffs b).coeff k =
      ∑ i ∈ range (k + 1), a.getD i 0 * b.getD (k - i) 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (fromCoeffs a).coeff i * (fromCoeffs b).coeff j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_fromCoeffs, coeff_fromCoeffs]

private lemma coeff_expand_list {p : ℕ} (hp : 0 < p) (cs : List ℤ) (k : ℕ) :
    (expand ℤ p (fromCoeffs cs)).coeff k = if p ∣ k then cs.getD (k / p) 0 else 0 := by
  rw [coeff_expand hp, coeff_fromCoeffs]

private lemma poly_ext_le {P Q : Polynomial ℤ} {N : ℕ}
    (h : ∀ k, k ≤ N → P.coeff k = Q.coeff k)
    (hP : ∀ k, N < k → P.coeff k = 0) (hQ : ∀ k, N < k → Q.coeff k = 0) : P = Q := by
  ext k
  by_cases hk : k ≤ N
  · exact h k hk
  · rw [hP k (by omega), hQ k (by omega)]

private lemma expand_tail {p : ℕ} (hp : 0 < p) (cs : List ℤ) {k : ℕ}
    (hk : p * (cs.length - 1) < k) : (expand ℤ p (fromCoeffs cs)).coeff k = 0 := by
  rw [coeff_expand_list hp]
  split_ifs with hdiv
  · exact getD_zero_of_le <| by
      obtain ⟨t, ht⟩ := hdiv
      have : cs.length ≤ t := by
        by_contra hlt
        have hmul : p * t ≤ p * (cs.length - 1) :=
          Nat.mul_le_mul_left p (by omega)
        have : p * t < p * t := by
          calc
            p * t ≤ p * (cs.length - 1) := hmul
            _ < k := hk
            _ = p * t := ht
        omega
      simpa [ht, Nat.mul_div_cancel_left t hp] using this
  · rfl

private lemma mul_tail (a b : List ℤ) {k : ℕ} (hk : a.length + b.length ≤ k + 1) :
    (fromCoeffs a * fromCoeffs b).coeff k = 0 := by
  rw [coeff_mul_lists]
  refine sum_eq_zero ?_
  intro i hi
  by_cases ha : a.length ≤ i
  · rw [getD_zero_of_le ha]
    simp
  · have hb : b.length ≤ k - i := by
      have hi' : i ≤ k := by rw [mem_range] at hi; omega
      omega
    rw [getD_zero_of_le hb]
    simp

private def p15 : List ℤ := [1, -1, 0, 1, -1, 1, 0, -1, 1]
private def p105 : List ℤ :=
  [1, 1, 1, 0, 0, -1, -1, -2, -1, -1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1, 0, -1, 0, -1, 0,
    -1, 0, -1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1, -2, -1, -1, 0, 0, 1, 1, 1]
private def p30 : List ℤ := [1, 1, 0, -1, -1, -1, 0, 1, 1]
private def p330 : List ℤ :=
  [1, -1, 1, 0, 0, 1, -1, 1, 0, 0, 0, 1, -1, 1, 0, -1, 2, -2, 1, 0, -1, 1, -1, 0, 0, 0, -1,
    1, -1, 0, 1, -2, 2, -2, 1, 0, -1, 1, -1, 1, -1, 1, -1, 1, -1, 0, 1, -2, 2, -2, 1, 0,
    -1, 1, -1, 0, 0, 0, -1, 1, -1, 0, 1, -2, 2, -1, 0, 1, -1, 1, 0, 0, 0, 1, -1, 1, 0, 0,
    1, -1, 1]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private lemma list_ne_zero (cs : List ℤ) (h : cs.getD 0 0 ≠ 0) : fromCoeffs cs ≠ 0 := by
  intro h0
  have hc : (fromCoeffs cs).coeff 0 = 0 := by simp [h0]
  rw [coeff_fromCoeffs] at hc
  exact h hc

private lemma phi3_list : cyclotomic 3 ℤ = fromCoeffs [1, 1, 1] := by
  rw [cyclotomic_three]
  simp [fromCoeffs]
  ring

private lemma expand_phi15 :
    expand ℤ 5 (cyclotomic 3 ℤ) = fromCoeffs p15 * cyclotomic 3 ℤ := by
  rw [phi3_list]
  refine poly_ext_le (N := 10) ?_ ?_ ?_
  · intro k hk
    rw [coeff_expand_list (by decide), coeff_mul_lists]
    interval_cases k <;> decide
  · intro k hk
    exact expand_tail (by decide) [1, 1, 1] <| by
      have hlen : (5 : ℕ) * ([1, 1, 1].length - 1) = 10 := by decide
      omega
  · intro k hk
    exact mul_tail p15 [1, 1, 1] <| by
      have hlen : p15.length + [1, 1, 1].length = 12 := by decide
      omega

set_option maxRecDepth 65536 in
private lemma phi15 : cyclotomic 15 ℤ = fromCoeffs p15 := by
  have h := cyclotomic_expand_eq_cyclotomic_mul (R := ℤ) (p := 5) (n := 3) (by decide +kernel) (by decide +kernel)
  have hmul := expand_phi15
  rw [h, phi3_list] at hmul
  rw [← show (3 : ℕ) * 5 = 15 by decide]
  exact mul_right_cancel₀ (list_ne_zero [1, 1, 1] (by decide)) hmul

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private lemma expand_phi105 :
    expand ℤ 7 (fromCoeffs p15) = fromCoeffs p105 * fromCoeffs p15 := by
  refine poly_ext_le (N := 56) ?_ ?_ ?_
  · intro k hk
    rw [coeff_expand_list (by decide), coeff_mul_lists]
    interval_cases k <;> decide
  · intro k hk
    exact expand_tail (by decide) p15 <| by
      have hlen : (7 : ℕ) * (p15.length - 1) = 56 := by decide
      omega
  · intro k hk
    exact mul_tail p105 p15 <| by
      have hlen : p105.length + p15.length = 58 := by decide
      omega

set_option maxRecDepth 65536 in
private lemma phi105 : cyclotomic 105 ℤ = fromCoeffs p105 := by
  have h := cyclotomic_expand_eq_cyclotomic_mul (R := ℤ) (p := 7) (n := 15) (by decide +kernel) (by decide +kernel)
  rw [phi15] at h
  have hmul := expand_phi105
  rw [h] at hmul
  rw [← show (15 : ℕ) * 7 = 105 by decide]
  exact mul_right_cancel₀ (list_ne_zero p15 (by decide)) hmul

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private lemma expand_phi30 :
    expand ℤ 2 (fromCoeffs p15) = fromCoeffs p30 * fromCoeffs p15 := by
  refine poly_ext_le (N := 16) ?_ ?_ ?_
  · intro k hk
    rw [coeff_expand_list (by decide), coeff_mul_lists]
    interval_cases k <;> decide
  · intro k hk
    exact expand_tail (by decide) p15 <| by
      have hlen : (2 : ℕ) * (p15.length - 1) = 16 := by decide
      omega
  · intro k hk
    exact mul_tail p30 p15 <| by
      have hlen : p30.length + p15.length = 18 := by decide
      omega

set_option maxRecDepth 65536 in
private lemma phi30 : cyclotomic 30 ℤ = fromCoeffs p30 := by
  have h := cyclotomic_expand_eq_cyclotomic_mul (R := ℤ) (p := 2) (n := 15) (by decide +kernel) (by decide +kernel)
  rw [phi15] at h
  have hmul := expand_phi30
  rw [h] at hmul
  rw [← show (15 : ℕ) * 2 = 30 by decide]
  exact mul_right_cancel₀ (list_ne_zero p15 (by decide)) hmul

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private lemma expand_phi330 :
    expand ℤ 11 (fromCoeffs p30) = fromCoeffs p330 * fromCoeffs p30 := by
  refine poly_ext_le (N := 88) ?_ ?_ ?_
  · intro k hk
    rw [coeff_expand_list (by decide), coeff_mul_lists]
    interval_cases k <;> decide
  · intro k hk
    exact expand_tail (by decide) p30 <| by
      have hlen : (11 : ℕ) * (p30.length - 1) = 88 := by decide
      omega
  · intro k hk
    exact mul_tail p330 p30 <| by
      have hlen : p330.length + p30.length = 90 := by decide
      omega

set_option maxRecDepth 65536 in
private lemma phi330 : cyclotomic 330 ℤ = fromCoeffs p330 := by
  have h := cyclotomic_expand_eq_cyclotomic_mul (R := ℤ) (p := 11) (n := 30) (by decide +kernel) (by decide +kernel)
  rw [phi30] at h
  have hmul := expand_phi330
  rw [h] at hmul
  rw [← show (30 : ℕ) * 11 = 330 by decide]
  exact mul_right_cancel₀ (list_ne_zero p30 (by decide)) hmul

private lemma natDegree_fromCoeffs (cs : List ℤ) (hlen : 0 < cs.length)
    (hlead : cs.getD (cs.length - 1) 0 ≠ 0) : (fromCoeffs cs).natDegree = cs.length - 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [coeff_fromCoeffs]
    exact getD_zero_of_le (by omega)
  · rw [coeff_fromCoeffs]
    exact hlead

private lemma coeff_le_list {cs : List ℤ} {d : ℕ} {M : ℤ} (_hlen : cs.length = d + 1)
    (h : ∀ j, j < d + 1 → cs.getD j 0 ≤ M) {i : ℕ} (hi : i ∈ range (d + 1)) :
    (fromCoeffs cs).coeff i ≤ M := by
  rw [coeff_fromCoeffs]
  exact h i (by simpa using hi)

private lemma coeff_ge_list {cs : List ℤ} {d : ℕ} {m : ℤ} (_hlen : cs.length = d + 1)
    (h : ∀ j, j < d + 1 → m ≤ cs.getD j 0) {i : ℕ} (hi : i ∈ range (d + 1)) :
    m ≤ (fromCoeffs cs).coeff i := by
  rw [coeff_fromCoeffs]
  exact h i (by simpa using hi)

private lemma sup'_witness_irrel {s : Finset ℕ} {f : ℕ → ℤ} (H₁ H₂ : s.Nonempty) :
    s.sup' H₁ f = s.sup' H₂ f := by
  apply WithBot.coe_injective
  simp

private lemma inf'_witness_irrel {s : Finset ℕ} {f : ℕ → ℤ} (H₁ H₂ : s.Nonempty) :
    s.inf' H₁ f = s.inf' H₂ f := by
  apply WithTop.coe_injective
  simp

private lemma spread_eq (n : ℕ) (M m : ℤ)
    (hmax : ∀ i ∈ range ((cyclotomic n ℤ).natDegree + 1), (cyclotomic n ℤ).coeff i ≤ M)
    (hmin : ∀ i ∈ range ((cyclotomic n ℤ).natDegree + 1), m ≤ (cyclotomic n ℤ).coeff i)
    (iM : ℕ) (hiM : iM ∈ range ((cyclotomic n ℤ).natDegree + 1))
    (heqM : (cyclotomic n ℤ).coeff iM = M)
    (im : ℕ) (him : im ∈ range ((cyclotomic n ℤ).natDegree + 1))
    (heqm : (cyclotomic n ℤ).coeff im = m) :
    OMA.S_oeis_a345079.a n = M - m := by
  unfold OMA.S_oeis_a345079.a
  let s := range ((cyclotomic n ℤ).natDegree + 1)
  let f : ℕ → ℤ := fun k => (cyclotomic n ℤ).coeff k
  let H0 : s.Nonempty := ⟨0, mem_range.mpr (Nat.succ_pos _)⟩
  apply congrArg₂ Sub.sub
  · have hle : s.sup' H0 f ≤ M := sup'_le H0 f hmax
    have hge : M ≤ s.sup' ⟨iM, hiM⟩ f := by
      simpa [f, heqM] using (le_sup' f hiM)
    have hsame : s.sup' ⟨iM, hiM⟩ f = s.sup' H0 f := sup'_witness_irrel _ _
    exact le_antisymm hle (hsame ▸ hge)
  · have hge : m ≤ s.inf' H0 f := le_inf' H0 f hmin
    have hle : s.inf' ⟨im, him⟩ f ≤ m := by
      simpa [f, heqm] using (inf'_le f him)
    have hsame : s.inf' ⟨im, him⟩ f = s.inf' H0 f := inf'_witness_irrel _ _
    exact le_antisymm (hsame ▸ hle) hge

private lemma phi2 : cyclotomic 2 ℤ = X + 1 := by
  exact cyclotomic_two ℤ

private lemma phi1 : cyclotomic 1 ℤ = X - 1 := by
  exact cyclotomic_one ℤ

private lemma phi4 : cyclotomic 4 ℤ = X ^ 2 + 1 := by
  have hmul : (X ^ 2 - 1 : ℤ[X]) * cyclotomic 4 ℤ = X ^ 4 - 1 := by
    have h4 := prod_cyclotomic_eq_X_pow_sub_one (n := 4) (by norm_num) ℤ
    have hdivs : Nat.divisors 4 = {1, 2, 4} := by decide
    rw [hdivs] at h4
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.prod_singleton,
      cyclotomic_one, cyclotomic_two] at h4
    linear_combination h4
  have hmul' : (X ^ 2 - 1 : ℤ[X]) * (X ^ 2 + 1) = X ^ 4 - 1 := by ring
  have hne : (X ^ 2 - 1 : ℤ[X]) ≠ 0 := by
    intro h; have h0 := congr_arg (fun P => P.coeff 0) h; simp at h0
  exact mul_left_cancel₀ hne (hmul.trans hmul'.symm)

theorem OMA.solution : OMA.R_oeis_a345079_R1.H1 := by
  intro k hk
  interval_cases k
  · refine ⟨2, by decide, ?_⟩
    have hd : (cyclotomic 2 ℤ).natDegree = 1 := by
      rw [phi2]; exact natDegree_X_add_C 1
    have heqM : (cyclotomic 2 ℤ).coeff 0 = 1 := by rw [phi2]; simp [coeff_one]
    have hmax : ∀ i ∈ range ((cyclotomic 2 ℤ).natDegree + 1), (cyclotomic 2 ℤ).coeff i ≤ 1 := by
      intro i hi; rw [hd, mem_range] at hi; rw [phi2]
      interval_cases i <;> simp [coeff_one]
    have hmin : ∀ i ∈ range ((cyclotomic 2 ℤ).natDegree + 1), (1 : ℤ) ≤ (cyclotomic 2 ℤ).coeff i := by
      intro i hi; rw [hd, mem_range] at hi; rw [phi2]
      interval_cases i <;> simp [coeff_one]
    have hi0 : (0 : ℕ) ∈ range ((cyclotomic 2 ℤ).natDegree + 1) := by
      rw [hd]; decide
    exact spread_eq 2 1 1 hmax hmin 0 hi0 heqM 0 hi0 heqM
  · refine ⟨4, by decide, ?_⟩
    have hd : (cyclotomic 4 ℤ).natDegree = 2 := by
      rw [phi4, natDegree_add_eq_left_of_natDegree_lt]
      · exact natDegree_X_pow 2
      · simp
    have h0 : (cyclotomic 4 ℤ).coeff 0 = 1 := by rw [phi4]; simp [coeff_one]
    have h1 : (cyclotomic 4 ℤ).coeff 1 = 0 := by rw [phi4]; simp [coeff_one, coeff_X_pow]
    have h2 : (cyclotomic 4 ℤ).coeff 2 = 1 := by rw [phi4]; simp [coeff_one]
    have hmax : ∀ i ∈ range (2 + 1), (cyclotomic 4 ℤ).coeff i ≤ 1 := by
      intro i hi; rw [mem_range] at hi
      interval_cases i <;> simp [h0, h1, h2]
    have hmin : ∀ i ∈ range (2 + 1), (0 : ℤ) ≤ (cyclotomic 4 ℤ).coeff i := by
      intro i hi; rw [mem_range] at hi
      interval_cases i <;> simp [h0, h1, h2]
    have hi0 : (0 : ℕ) ∈ range ((cyclotomic 4 ℤ).natDegree + 1) := by
      rw [hd]; decide
    have hi1 : (1 : ℕ) ∈ range ((cyclotomic 4 ℤ).natDegree + 1) := by
      rw [hd]; decide
    have hmax' : ∀ i ∈ range ((cyclotomic 4 ℤ).natDegree + 1), (cyclotomic 4 ℤ).coeff i ≤ 1 := by
      intro i hi; rw [hd] at hi; exact hmax i hi
    have hmin' : ∀ i ∈ range ((cyclotomic 4 ℤ).natDegree + 1), (0 : ℤ) ≤ (cyclotomic 4 ℤ).coeff i := by
      intro i hi; rw [hd] at hi; exact hmin i hi
    exact spread_eq 4 1 0 hmax' hmin' 0 hi0 h0 1 hi1 h1
  · refine ⟨1, by decide, ?_⟩
    have hd : (cyclotomic 1 ℤ).natDegree = 1 := by
      rw [phi1]; exact natDegree_X_sub_C 1
    have h0 : (cyclotomic 1 ℤ).coeff 0 = -1 := by rw [phi1]; simp [coeff_one]
    have h1 : (cyclotomic 1 ℤ).coeff 1 = 1 := by rw [phi1]; simp [coeff_one]
    have hmax : ∀ i ∈ range (1 + 1), (cyclotomic 1 ℤ).coeff i ≤ 1 := by
      intro i hi; rw [mem_range] at hi
      interval_cases i
      · rw [h0]; decide
      · rw [h1]
    have hmin : ∀ i ∈ range (1 + 1), (-1 : ℤ) ≤ (cyclotomic 1 ℤ).coeff i := by
      intro i hi; rw [mem_range] at hi
      interval_cases i
      · rw [h0]
      · rw [h1]; decide
    have hi0 : (0 : ℕ) ∈ range ((cyclotomic 1 ℤ).natDegree + 1) := by
      rw [hd]; decide
    have hi1 : (1 : ℕ) ∈ range ((cyclotomic 1 ℤ).natDegree + 1) := by
      rw [hd]; decide
    have hmax' : ∀ i ∈ range ((cyclotomic 1 ℤ).natDegree + 1), (cyclotomic 1 ℤ).coeff i ≤ 1 := by
      intro i hi; rw [hd] at hi; exact hmax i hi
    have hmin' : ∀ i ∈ range ((cyclotomic 1 ℤ).natDegree + 1), (-1 : ℤ) ≤ (cyclotomic 1 ℤ).coeff i := by
      intro i hi; rw [hd] at hi; exact hmin i hi
    exact spread_eq 1 1 (-1) hmax' hmin' 1 hi1 h1 0 hi0 h0
  · refine ⟨105, by decide, ?_⟩
    have hlen : p105.length = 49 := by decide
    have hd : (cyclotomic 105 ℤ).natDegree = 48 := by
      rw [phi105]; exact natDegree_fromCoeffs p105 (by decide) (by decide)
    have heqM : (cyclotomic 105 ℤ).coeff 0 = 1 := by rw [phi105, coeff_fromCoeffs]; decide +kernel
    have heqm : (cyclotomic 105 ℤ).coeff 7 = -2 := by rw [phi105, coeff_fromCoeffs]; decide +kernel
    have hmax : ∀ i ∈ range ((cyclotomic 105 ℤ).natDegree + 1), (cyclotomic 105 ℤ).coeff i ≤ 1 := by
      intro i hi
      rw [hd] at hi
      rw [phi105]
      exact coeff_le_list hlen (by decide +kernel) hi
    have hmin : ∀ i ∈ range ((cyclotomic 105 ℤ).natDegree + 1), -2 ≤ (cyclotomic 105 ℤ).coeff i := by
      intro i hi
      rw [hd] at hi
      rw [phi105]
      exact coeff_ge_list hlen (by decide +kernel) hi
    have hi0 : (0 : ℕ) ∈ range ((cyclotomic 105 ℤ).natDegree + 1) := by rw [hd]; decide
    have hi7 : (7 : ℕ) ∈ range ((cyclotomic 105 ℤ).natDegree + 1) := by rw [hd]; decide
    exact spread_eq 105 1 (-2) hmax hmin 0 hi0 heqM 7 hi7 heqm
  · refine ⟨330, by decide, ?_⟩
    have hlen : p330.length = 81 := by decide
    have hd : (cyclotomic 330 ℤ).natDegree = 80 := by
      rw [phi330]; exact natDegree_fromCoeffs p330 (by decide) (by decide)
    have heqM : (cyclotomic 330 ℤ).coeff 16 = 2 := by rw [phi330, coeff_fromCoeffs]; decide +kernel
    have heqm : (cyclotomic 330 ℤ).coeff 17 = -2 := by rw [phi330, coeff_fromCoeffs]; decide +kernel
    have hmax : ∀ i ∈ range ((cyclotomic 330 ℤ).natDegree + 1), (cyclotomic 330 ℤ).coeff i ≤ 2 := by
      intro i hi
      rw [hd] at hi
      rw [phi330]
      exact coeff_le_list hlen (by decide +kernel) hi
    have hmin : ∀ i ∈ range ((cyclotomic 330 ℤ).natDegree + 1), -2 ≤ (cyclotomic 330 ℤ).coeff i := by
      intro i hi
      rw [hd] at hi
      rw [phi330]
      exact coeff_ge_list hlen (by decide +kernel) hi
    have hi16 : (16 : ℕ) ∈ range ((cyclotomic 330 ℤ).natDegree + 1) := by rw [hd]; decide
    have hi17 : (17 : ℕ) ∈ range ((cyclotomic 330 ℤ).natDegree + 1) := by rw [hd]; decide
    exact spread_eq 330 2 (-2) hmax hmin 16 hi16 heqM 17 hi17 heqm
