import OMAStatements.S_mo_255215

-- Problem: A q-binomial identity related to q-Narayana polynomials of type B
-- Upstream: formal-conjectures statements/mo-255215.lean:0 (declaration OMA.S_mo_255215.main)
-- Credit: @catyeo18 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Finset BigOperators Filter Topology
open OMA.S_mo_255215

namespace OMA_mo_255215

private lemma tri_succ (m : ℕ) : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
  cases m with
  | zero => simp
  | succ m' =>
    have h1 : (m' + 2) * (m' + 1) = (m' + 1) * m' + 2 * (m' + 1) := by ring
    simp only [Nat.add_sub_cancel]
    rw [h1, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

private lemma sum_range_id (n : ℕ) : (Finset.range n).sum id = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [id, Nat.add_sub_cancel]
    exact (tri_succ m).symm

private lemma sum_id_ge_tri (S : Finset ℕ) :
    S.card * (S.card - 1) / 2 ≤ S.sum id := by
  induction hcard : S.card generalizing S with
  | zero => simp
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.max' hne
    have hm_mem : m ∈ S := Finset.max'_mem S hne
    let T := S.erase m
    have hT_card : T.card = k := by
      rw [Finset.card_erase_of_mem hm_mem, hcard]
      omega
    have hT_sum : k * (k - 1) / 2 ≤ T.sum id := ih T hT_card
    have hm_ge : k ≤ m := by
      have hsub : T ⊆ Finset.range m := by
        intro x hx
        rw [Finset.mem_range]
        have hxS : x ∈ S := Finset.mem_of_mem_erase hx
        have hne_xm : x ≠ m := Finset.ne_of_mem_erase hx
        exact lt_of_le_of_ne (Finset.le_max' S x hxS) hne_xm
      calc k = T.card := hT_card.symm
        _ ≤ (Finset.range m).card := Finset.card_le_card hsub
        _ = m := Finset.card_range m
    have hsum_eq : S.sum id = T.sum id + m := by
      rw [← Finset.add_sum_erase S id hm_mem]
      simp [T, add_comm]
    rw [hsum_eq]
    simpa [Nat.add_sub_cancel, tri_succ k] using add_le_add hT_sum hm_ge

private lemma qbinomAt_eq_sum (n k : ℕ) (q : ℝ) :
    qbinomAt n k q =
      ∑ S ∈ Finset.powersetCard k (Finset.range n), q ^ (S.sum id - k * (k - 1) / 2) := by
  unfold qbinomAt qbinom
  rw [Polynomial.eval₂_finsetSum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp [Polynomial.eval₂_monomial]

private lemma qbinomAt_zero_right (n : ℕ) (q : ℝ) : qbinomAt n 0 q = 1 := by
  rw [qbinomAt_eq_sum]
  simp

private lemma qbinomAt_eq_zero_of_lt {n k : ℕ} (h : n < k) (q : ℝ) : qbinomAt n k q = 0 := by
  rw [qbinomAt_eq_sum]
  have hemp : Finset.powersetCard k (Finset.range n) = ∅ := by
    rw [Finset.powersetCard_eq_empty, Finset.card_range]
    exact h
  rw [hemp, Finset.sum_empty]

private lemma qbinomAt_self (n : ℕ) (q : ℝ) : qbinomAt n n q = 1 := by
  rw [qbinomAt_eq_sum]
  have hpc : Finset.powersetCard n (Finset.range n) = {Finset.range n} := by
    ext S
    simp only [Finset.mem_powersetCard, Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, hcard⟩
      exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range, hcard])
    · rintro rfl
      exact ⟨Subset.rfl, Finset.card_range n⟩
  rw [hpc, Finset.sum_singleton, sum_range_id, Nat.sub_self, pow_zero]

private lemma qbinomAt_pos {n k : ℕ} (hk : k ≤ n) {q : ℝ} (hq : 0 < q) :
    0 < qbinomAt n k q := by
  rw [qbinomAt_eq_sum]
  apply Finset.sum_pos
  · intro S _
    exact pow_pos hq _
  · refine ⟨Finset.range k, ?_⟩
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.range_mono hk, Finset.card_range k⟩

private lemma qbinomAt_continuous (n k : ℕ) : Continuous (fun q : ℝ ↦ qbinomAt n k q) := by
  have h : (fun q : ℝ ↦ qbinomAt n k q) =
      fun q ↦ ∑ S ∈ Finset.powersetCard k (Finset.range n), q ^ (S.sum id - k * (k - 1) / 2) := by
    ext q; exact qbinomAt_eq_sum n k q
  rw [h]
  fun_prop

private lemma qbinomAt_pascal1 (n k : ℕ) (q : ℝ) :
    qbinomAt (n + 1) (k + 1) q =
      qbinomAt n (k + 1) q + q ^ (n - k) * qbinomAt n k q := by
  by_cases hkn : n < k
  · rw [qbinomAt_eq_zero_of_lt (by omega : n + 1 < k + 1),
        qbinomAt_eq_zero_of_lt (by omega : n < k + 1),
        qbinomAt_eq_zero_of_lt hkn]
    ring
  · push Not at hkn
    rw [qbinomAt_eq_sum, qbinomAt_eq_sum, qbinomAt_eq_sum]
    have hsplit : Finset.powersetCard (k + 1) (Finset.range (n + 1)) =
        Finset.powersetCard (k + 1) (Finset.range n) ∪
          (Finset.powersetCard k (Finset.range n)).image (insert n) := by
      rw [Finset.range_add_one, Finset.powersetCard_succ_insert (by simp)]
    have hdisj : Disjoint (Finset.powersetCard (k + 1) (Finset.range n))
        ((Finset.powersetCard k (Finset.range n)).image (insert n)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rw [Finset.mem_powersetCard] at hS1
      rw [Finset.mem_image] at hS2
      obtain ⟨T, _, rfl⟩ := hS2
      have hn : n ∈ Finset.range n := hS1.1 (Finset.mem_insert_self n T)
      simp at hn
    rw [hsplit, Finset.sum_union hdisj]
    congr 1
    rw [Finset.sum_image]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      rw [Finset.mem_powersetCard] at hT
      have hnT : n ∉ T := fun h ↦ by
        have := hT.1 h
        simp at this
      rw [Finset.sum_insert hnT]
      have hge : k * (k - 1) / 2 ≤ ∑ x ∈ T, x := by
        simpa [hT.2] using sum_id_ge_tri T
      have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := tri_succ k
      have hexp : id n + T.sum id - (k + 1) * (k + 1 - 1) / 2 =
          (n - k) + (T.sum id - k * (k - 1) / 2) := by
        change n + (∑ x ∈ T, x) - (k + 1) * (k + 1 - 1) / 2 =
          (n - k) + ((∑ x ∈ T, x) - k * (k - 1) / 2)
        rw [Nat.add_sub_cancel]
        omega
      rw [hexp, pow_add]
    · intro T1 hT1 T2 hT2 heq
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hT1 hT2
      have hn1 : n ∉ T1 := fun h ↦ by have := hT1.1 h; simp at this
      have hn2 : n ∉ T2 := fun h ↦ by have := hT2.1 h; simp at this
      have h1 := congrArg (fun S ↦ S.erase n) heq
      simpa [Finset.erase_insert hn1, Finset.erase_insert hn2] using h1

private def qfact (n : ℕ) (q : ℝ) : ℝ :=
  ∏ i ∈ Finset.range n, (1 - q ^ (i + 1))

private lemma qfact_zero (q : ℝ) : qfact 0 q = 1 := by
  simp [qfact]

private lemma qfact_succ (n : ℕ) (q : ℝ) :
    qfact (n + 1) q = qfact n q * (1 - q ^ (n + 1)) := by
  simp [qfact, Finset.prod_range_succ]

private lemma qfact_ne_zero (n : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) :
    qfact n q ≠ 0 := by
  unfold qfact
  rw [Finset.prod_ne_zero_iff]
  intro i _ h
  have hpow : q ^ (i + 1) = 1 := by linarith
  rcases lt_or_gt_of_ne hq1 with hlt | hgt
  · have : q ^ (i + 1) < 1 := pow_lt_one₀ (le_of_lt hq0) hlt (Nat.succ_ne_zero i)
    linarith
  · have : 1 < q ^ (i + 1) := one_lt_pow₀ hgt (Nat.succ_ne_zero i)
    linarith

private lemma qbinomAt_eq_qfact {n k : ℕ} (hk : k ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) :
    qbinomAt n k q = qfact n q / (qfact k q * qfact (n - k) q) := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp [qbinomAt_zero_right, qfact_zero]
  | succ n ih =>
    cases k with
    | zero =>
      simp [qbinomAt_zero_right, qfact_zero, qfact_ne_zero (n + 1) hq0 hq1]
    | succ k =>
      by_cases hkn : k = n
      · subst hkn
        simp [qbinomAt_self, qfact_zero, qfact_ne_zero (k + 1) hq0 hq1]
      · have hk_lt : k < n := by omega
        have hk1_le : k + 1 ≤ n := by omega
        rw [qbinomAt_pascal1, ih hk1_le, ih (le_of_lt hk_lt)]
        have hnk : n - k = (n - (k + 1)) + 1 := by omega
        have hsub : n + 1 - (k + 1) = n - k := by omega
        rw [hsub]
        have hfk := qfact_ne_zero k hq0 hq1
        have hfk1 := qfact_ne_zero (k + 1) hq0 hq1
        have hfnk := qfact_ne_zero (n - k) hq0 hq1
        have hfnk1 := qfact_ne_zero (n - (k + 1)) hq0 hq1
        have h1 : qfact (n + 1) q = qfact n q * (1 - q ^ (n + 1)) := qfact_succ n q
        have h2 : qfact (k + 1) q = qfact k q * (1 - q ^ (k + 1)) := qfact_succ k q
        have h3 : qfact (n - k) q = qfact (n - (k + 1)) q * (1 - q ^ (n - k)) := by
          conv_lhs => rw [hnk]
          rw [qfact_succ, ← hnk]
        have hexp : q ^ (n - k) * q ^ (k + 1) = q ^ (n + 1) := by
          rw [← pow_add]; congr 1; omega
        field_simp [hfk1, hfnk1, hfk, hfnk]
        rw [h1, h2, h3]
        linear_combination -(qfact n q * qfact k q * qfact (n - (k + 1)) q) * hexp

private lemma qbinomAt_pascal2 (n k : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) :
    qbinomAt (n + 1) (k + 1) q =
      q ^ (k + 1) * qbinomAt n (k + 1) q + qbinomAt n k q := by
  by_cases hkn : n < k
  · rw [qbinomAt_eq_zero_of_lt (by omega : n + 1 < k + 1),
        qbinomAt_eq_zero_of_lt (by omega : n < k + 1),
        qbinomAt_eq_zero_of_lt hkn]
    ring
  · by_cases heq : k = n
    · subst heq
      rw [qbinomAt_self, qbinomAt_self, qbinomAt_eq_zero_of_lt (by omega : k < k + 1)]
      ring
    · have hk1 : k + 1 ≤ n := by omega
      have hkle : k ≤ n := by omega
      rw [qbinomAt_eq_qfact (by omega : k + 1 ≤ n + 1) hq0 hq1,
          qbinomAt_eq_qfact hk1 hq0 hq1,
          qbinomAt_eq_qfact hkle hq0 hq1]
      have hnk : n - k = (n - (k + 1)) + 1 := by omega
      have hsub : n + 1 - (k + 1) = n - k := by omega
      rw [hsub]
      have hfk := qfact_ne_zero k hq0 hq1
      have hfk1 := qfact_ne_zero (k + 1) hq0 hq1
      have hfnk := qfact_ne_zero (n - k) hq0 hq1
      have hfnk1 := qfact_ne_zero (n - (k + 1)) hq0 hq1
      have h1 : qfact (n + 1) q = qfact n q * (1 - q ^ (n + 1)) := qfact_succ n q
      have h2 : qfact (k + 1) q = qfact k q * (1 - q ^ (k + 1)) := qfact_succ k q
      have h3 : qfact (n - k) q = qfact (n - (k + 1)) q * (1 - q ^ (n - k)) := by
        conv_lhs => rw [hnk]
        rw [qfact_succ, ← hnk]
      have hexp : q ^ (k + 1) * q ^ (n - k) = q ^ (n + 1) := by
        rw [← pow_add]; congr 1; omega
      field_simp [hfk1, hfnk1, hfk, hfnk]
      rw [h1, h2, h3]
      linear_combination (qfact n q * qfact k q * qfact (n - (k + 1)) q) * hexp

private lemma D_eq_sum_of_le {n k N : ℕ} (hN : n - k + 1 ≤ N) (t q : ℝ) :
    D n k t q =
      ∑ j ∈ Finset.range N, q ^ (j ^ 2 + k * j) * qbinomAt n j q * qbinomAt n (k + j) q * t ^ j := by
  unfold D
  apply Finset.sum_subset (Finset.range_mono hN)
  intro j _ hjnot
  rw [Finset.mem_range] at hjnot
  have hlt : n < k + j := by omega
  rw [qbinomAt_eq_zero_of_lt hlt]
  ring

private lemma D_eq_zero_of_lt {n k : ℕ} (h : n < k) (t q : ℝ) : D n k t q = 0 := by
  unfold D
  apply Finset.sum_eq_zero
  intro j _
  rw [qbinomAt_eq_zero_of_lt (by omega : n < k + j)]
  ring

private lemma D_succ_zero (n : ℕ) (t q : ℝ) (hq0 : 0 < q) (hq1 : q ≠ 1) :
    D (n + 1) 0 t q =
      (1 + q * t) * D n 0 (q ^ 2 * t) q + 2 * t * q ^ 2 * D n 1 (q ^ 2 * t) q := by
  rw [D_eq_sum_of_le (N := n + 2) (by omega), Finset.sum_range_succ']
  simp only [Nat.zero_pow (by norm_num : 0 < 2), mul_zero, add_zero, pow_zero, one_mul,
    qbinomAt_zero_right, mul_one]
  have hinner :
      ∑ j ∈ Finset.range (n + 1),
        q ^ ((j + 1) ^ 2 + 0 * (j + 1)) * qbinomAt (n + 1) (j + 1) q *
          qbinomAt (n + 1) (0 + (j + 1)) q * t ^ (j + 1) =
      (∑ j ∈ Finset.range (n + 1),
        q ^ ((j + 1) ^ 2 + 0 * (j + 1)) * qbinomAt n (j + 1) q *
          qbinomAt n (j + 1) q * (q ^ 2 * t) ^ (j + 1)) +
      (2 * t * q ^ 2 * ∑ j ∈ Finset.range (n + 1),
        q ^ (j ^ 2 + 1 * j) * qbinomAt n j q * qbinomAt n (1 + j) q * (q ^ 2 * t) ^ j) +
      (q * t * ∑ j ∈ Finset.range (n + 1),
        q ^ (j ^ 2 + 0 * j) * qbinomAt n j q * qbinomAt n (0 + j) q * (q ^ 2 * t) ^ j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [zero_add, qbinomAt_pascal2 n j hq0 hq1]
    have hp2 : (q ^ 2 * t) ^ (j + 1) = q ^ (2 * j + 2) * t ^ (j + 1) := by
      rw [mul_pow, ← pow_mul, mul_add, mul_one]
    have hp3 : (q ^ 2 * t) ^ j = q ^ (2 * j) * t ^ j := by
      rw [mul_pow, ← pow_mul]
    rw [hp2, hp3, pow_succ t j]
    have hq_a : q ^ ((j + 1) ^ 2) * q ^ (j + 1) * q ^ (j + 1) =
        q ^ ((j + 1) ^ 2) * q ^ (2 * j + 2) := by
      rw [mul_assoc, ← pow_add]; congr 1; ring
    have hq_b : q ^ ((j + 1) ^ 2) * q ^ (j + 1) = q ^ 2 * q ^ (j ^ 2 + j) * q ^ (2 * j) := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
    have hq_c : q ^ ((j + 1) ^ 2) = q * q ^ (j ^ 2) * q ^ (2 * j) := by
      rw [← pow_succ', ← pow_add]; congr 1; ring
    simp only [zero_mul, add_zero, one_mul, zero_add, Nat.add_comm 1 j]
    linear_combination
      (qbinomAt n (j + 1) q ^ 2 * (t ^ j * t)) * hq_a +
      (2 * qbinomAt n (j + 1) q * qbinomAt n j q * (t ^ j * t)) * hq_b +
      (qbinomAt n j q ^ 2 * (t ^ j * t)) * hq_c
  rw [hinner]
  have hD0 : D n 0 (q ^ 2 * t) q =
      ∑ j ∈ Finset.range (n + 1),
        q ^ (j ^ 2 + 0 * j) * qbinomAt n j q * qbinomAt n (0 + j) q * (q ^ 2 * t) ^ j :=
    D_eq_sum_of_le (N := n + 1) (by omega) (q ^ 2 * t) q
  have hD0_shift :
      (∑ j ∈ Finset.range (n + 1),
        q ^ ((j + 1) ^ 2 + 0 * (j + 1)) * qbinomAt n (j + 1) q *
          qbinomAt n (j + 1) q * (q ^ 2 * t) ^ (j + 1)) + 1 = D n 0 (q ^ 2 * t) q := by
    symm
    rw [D_eq_sum_of_le (N := n + 2) (by omega) (q ^ 2 * t) q, Finset.sum_range_succ']
    simp only [Nat.zero_pow (by norm_num : 0 < 2), mul_zero, add_zero, zero_add, pow_zero,
      one_mul, qbinomAt_zero_right, mul_one]
  have hD1 : D n 1 (q ^ 2 * t) q =
      ∑ j ∈ Finset.range (n + 1),
        q ^ (j ^ 2 + 1 * j) * qbinomAt n j q * qbinomAt n (1 + j) q * (q ^ 2 * t) ^ j :=
    D_eq_sum_of_le (N := n + 1) (by omega) (q ^ 2 * t) q
  rw [← hD0, ← hD1]
  linarith

private lemma D_succ_succ (n k : ℕ) (t q : ℝ) (hq0 : 0 < q) (hq1 : q ≠ 1) :
    D (n + 1) (k + 1) t q =
      D n k (q ^ 2 * t) q +
      (1 + q * t) * q ^ (k + 1) * D n (k + 1) (q ^ 2 * t) q +
      t * q ^ (2 * k + 4) * D n (k + 2) (q ^ 2 * t) q := by
  rw [D_eq_sum_of_le (N := n + 2) (by omega), Finset.sum_range_succ']
  simp only [Nat.zero_pow (by norm_num : 0 < 2), mul_zero, add_zero, pow_zero, one_mul,
    qbinomAt_zero_right, mul_one]
  rw [qbinomAt_pascal2 n k hq0 hq1]
  have hinner :
      ∑ j ∈ Finset.range (n + 1),
        q ^ ((j + 1) ^ 2 + (k + 1) * (j + 1)) * qbinomAt (n + 1) (j + 1) q *
          qbinomAt (n + 1) (k + 1 + (j + 1)) q * t ^ (j + 1) =
      (q ^ (k + 1) * ∑ j ∈ Finset.range (n + 1),
        q ^ ((j + 1) ^ 2 + (k + 1) * (j + 1)) * qbinomAt n (j + 1) q *
          qbinomAt n (k + 1 + (j + 1)) q * (q ^ 2 * t) ^ (j + 1)) +
      (∑ j ∈ Finset.range (n + 1),
        q ^ ((j + 1) ^ 2 + k * (j + 1)) * qbinomAt n (j + 1) q *
          qbinomAt n (k + (j + 1)) q * (q ^ 2 * t) ^ (j + 1)) +
      (t * q ^ (2 * k + 4) * ∑ j ∈ Finset.range (n + 1),
        q ^ (j ^ 2 + (k + 2) * j) * qbinomAt n j q *
          qbinomAt n (k + 2 + j) q * (q ^ 2 * t) ^ j) +
      (q * t * q ^ (k + 1) * ∑ j ∈ Finset.range (n + 1),
        q ^ (j ^ 2 + (k + 1) * j) * qbinomAt n j q *
          qbinomAt n (k + 1 + j) q * (q ^ 2 * t) ^ j) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hidx : k + 1 + (j + 1) = (k + j + 1) + 1 := by omega
    rw [qbinomAt_pascal2 n j hq0 hq1, hidx, qbinomAt_pascal2 n (k + j + 1) hq0 hq1]
    have hkj1 : k + j + 1 + 1 = k + 1 + (j + 1) := by omega
    have hkj2 : k + j + 1 = k + (j + 1) := by omega
    have hkj3 : k + 1 + (j + 1) = k + 2 + j := by omega
    have hkj4 : k + (j + 1) = k + 1 + j := by omega
    rw [hkj1, hkj2]
    have hp2 : (q ^ 2 * t) ^ (j + 1) = q ^ (2 * j + 2) * t ^ (j + 1) := by
      rw [mul_pow, ← pow_mul, mul_add, mul_one]
    have hp3 : (q ^ 2 * t) ^ j = q ^ (2 * j) * t ^ j := by
      rw [mul_pow, ← pow_mul]
    rw [hp2, hp3, pow_succ t j]
    have hq1_eq : q ^ ((j + 1) ^ 2 + (k + 1) * (j + 1)) * q ^ (j + 1) * q ^ (k + 1 + (j + 1)) =
        q ^ (k + 1) * q ^ ((j + 1) ^ 2 + (k + 1) * (j + 1)) * q ^ (2 * j + 2) := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
    have hq2_eq : q ^ ((j + 1) ^ 2 + (k + 1) * (j + 1)) * q ^ (j + 1) =
        q ^ ((j + 1) ^ 2 + k * (j + 1)) * q ^ (2 * j + 2) := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    have hq3_eq : q ^ ((j + 1) ^ 2 + (k + 1) * (j + 1)) * q ^ (k + 1 + (j + 1)) =
        q ^ (2 * k + 4) * q ^ (j ^ 2 + (k + 2) * j) * q ^ (2 * j) := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
    have hq4_eq : q ^ ((j + 1) ^ 2 + (k + 1) * (j + 1)) =
        q * q ^ (k + 1) * q ^ (j ^ 2 + (k + 1) * j) * q ^ (2 * j) := by
      rw [← pow_succ', ← pow_add, ← pow_add]; congr 1; ring
    rw [← hkj3, ← hkj4]
    linear_combination
      (qbinomAt n (j + 1) q * qbinomAt n (k + 1 + (j + 1)) q * (t ^ j * t)) * hq1_eq +
      (qbinomAt n (j + 1) q * qbinomAt n (k + (j + 1)) q * (t ^ j * t)) * hq2_eq +
      (qbinomAt n j q * qbinomAt n (k + 1 + (j + 1)) q * (t ^ j * t)) * hq3_eq +
      (qbinomAt n j q * qbinomAt n (k + (j + 1)) q * (t ^ j * t)) * hq4_eq
  rw [hinner]
  have hD_k_shift :
      (∑ j ∈ Finset.range (n + 1),
        q ^ ((j + 1) ^ 2 + k * (j + 1)) * qbinomAt n (j + 1) q *
          qbinomAt n (k + (j + 1)) q * (q ^ 2 * t) ^ (j + 1)) +
      qbinomAt n k q = D n k (q ^ 2 * t) q := by
    symm
    rw [D_eq_sum_of_le (N := n + 2) (by omega) (q ^ 2 * t) q, Finset.sum_range_succ']
    simp only [Nat.zero_pow (by norm_num : 0 < 2), mul_zero, add_zero, pow_zero,
      one_mul, qbinomAt_zero_right, mul_one]
  have hD_k1_shift :
      (∑ j ∈ Finset.range (n + 1),
        q ^ ((j + 1) ^ 2 + (k + 1) * (j + 1)) * qbinomAt n (j + 1) q *
          qbinomAt n (k + 1 + (j + 1)) q * (q ^ 2 * t) ^ (j + 1)) +
      qbinomAt n (k + 1) q = D n (k + 1) (q ^ 2 * t) q := by
    symm
    rw [D_eq_sum_of_le (N := n + 2) (by omega) (q ^ 2 * t) q, Finset.sum_range_succ']
    simp only [Nat.zero_pow (by norm_num : 0 < 2), mul_zero, add_zero, pow_zero,
      one_mul, qbinomAt_zero_right, mul_one]
  have hD_k1 : D n (k + 1) (q ^ 2 * t) q =
      ∑ j ∈ Finset.range (n + 1),
        q ^ (j ^ 2 + (k + 1) * j) * qbinomAt n j q * qbinomAt n (k + 1 + j) q * (q ^ 2 * t) ^ j :=
    D_eq_sum_of_le (N := n + 1) (by omega) (q ^ 2 * t) q
  have hD_k2 : D n (k + 2) (q ^ 2 * t) q =
      ∑ j ∈ Finset.range (n + 1),
        q ^ (j ^ 2 + (k + 2) * j) * qbinomAt n j q * qbinomAt n (k + 2 + j) q * (q ^ 2 * t) ^ j :=
    D_eq_sum_of_le (N := n + 1) (by omega) (q ^ 2 * t) q
  rw [← hD_k1, ← hD_k2]
  linear_combination hD_k_shift + q ^ (k + 1) * hD_k1_shift

private noncomputable def A (n k s : ℕ) (q : ℝ) : ℝ :=
  if _ : k < n then
    if _ : s ≤ k then
      (-1 : ℝ) ^ k * q ^ (k * (k - 1) / 2) * qbinomAt n k q *
        (qbinomAt k s q * q ^ ((n + 1 - k) * s) *
          (qbinomAt (n + s - k - 1) s q / qbinomAt (n - 1) s q))
    else 0
  else if _ : k = n then
    if _ : n = 0 then
      if s = 0 then 1 else 0
    else
      (-1 : ℝ) ^ n * q ^ (n * (n - 1) / 2) *
        ((if s = 0 then (1 : ℝ) else 0) + (if s = n then q ^ n else 0))
  else 0

private lemma A_eq_qfact {n k s : ℕ} (hk : k < n) (hs : s ≤ k)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) :
    A n k s q =
      (-1 : ℝ) ^ k * q ^ (k * (k - 1) / 2 + (n + 1 - k) * s) *
        ((1 - q ^ n) * qfact (n + s - k - 1) q * qfact (n - 1 - s) q) /
        (qfact (n - k) q * qfact (k - s) q * qfact s q * qfact (n - k - 1) q) := by
  unfold A
  rw [dif_pos hk, dif_pos hs]
  rw [qbinomAt_eq_qfact (le_of_lt hk) hq0 hq1,
      qbinomAt_eq_qfact hs hq0 hq1,
      qbinomAt_eq_qfact (by omega : s ≤ n + s - k - 1) hq0 hq1,
      qbinomAt_eq_qfact (by omega : s ≤ n - 1) hq0 hq1]
  have hsub1 : n + s - k - 1 - s = n - k - 1 := by omega
  rw [hsub1]
  have hn1 : n = (n - 1) + 1 := by omega
  have hfn : qfact n q = qfact (n - 1) q * (1 - q ^ n) := by
    conv_lhs => rw [hn1]
    rw [qfact_succ, ← hn1]
  have h1 := qfact_ne_zero k hq0 hq1
  have h2 := qfact_ne_zero (n - k) hq0 hq1
  have h3 := qfact_ne_zero s hq0 hq1
  have h4 := qfact_ne_zero (k - s) hq0 hq1
  have h5 := qfact_ne_zero (n - k - 1) hq0 hq1
  have h6 := qfact_ne_zero (n - 1) hq0 hq1
  have h7 := qfact_ne_zero (n - 1 - s) hq0 hq1
  rw [pow_add]
  field_simp [h1, h2, h3, h4, h5, h6, h7]
  rw [hfn]
  ring

private lemma A_zero_s {n k : ℕ} (hk : k ≤ n) (q : ℝ) :
    A n k 0 q = (-1 : ℝ) ^ k * q ^ (k * (k - 1) / 2) * qbinomAt n k q := by
  unfold A
  by_cases hlt : k < n
  · rw [dif_pos hlt, dif_pos (Nat.zero_le k)]
    simp [qbinomAt_zero_right]
  · have heq : k = n := by omega
    subst heq
    rw [dif_neg (lt_irrefl _), dif_pos rfl]
    by_cases h0 : k = 0
    · subst h0; simp [qbinomAt_zero_right]
    · rw [dif_neg h0]
      simp [qbinomAt_self, Ne.symm h0]

private lemma A_diag_s {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) :
    A n k k q = (-1 : ℝ) ^ k * q ^ (k * (k - 1) / 2 + (n + 1 - k) * k) * qbinomAt n k q := by
  by_cases hlt : k < n
  · rw [A_eq_qfact hlt (le_refl k) hq0 hq1, qbinomAt_eq_qfact hkn hq0 hq1]
    have hsub1 : n + k - k - 1 = n - 1 := by omega
    have hsub2 : n - 1 - k = n - k - 1 := by omega
    rw [hsub1, hsub2, Nat.sub_self, qfact_zero]
    have hn1 : n = (n - 1) + 1 := by omega
    have hfn : qfact n q = qfact (n - 1) q * (1 - q ^ n) := by
      conv_lhs => rw [hn1]; rw [qfact_succ, ← hn1]
    have h1 := qfact_ne_zero (n - k) hq0 hq1
    have h2 := qfact_ne_zero k hq0 hq1
    have h3 := qfact_ne_zero (n - k - 1) hq0 hq1
    field_simp [h1, h2, h3]
    rw [hfn]
    ring
  · have heq : k = n := by omega
    subst heq
    unfold A
    rw [dif_neg (lt_irrefl _), dif_pos rfl, dif_neg (by omega : k ≠ 0),
        if_neg (by omega : k ≠ 0), if_pos rfl, qbinomAt_self]
    have h1 : k + 1 - k = 1 := by omega
    rw [h1, one_mul, pow_add]
    ring

private lemma A_self_eq {n s : ℕ} (hn : 0 < n) (q : ℝ) :
    A n n s q =
      (-1 : ℝ) ^ n * q ^ (n * (n - 1) / 2) *
        ((if s = 0 then (1 : ℝ) else 0) + (if s = n then q ^ n else 0)) := by
  unfold A
  rw [dif_neg (lt_irrefl _), dif_pos rfl, dif_neg (Nat.ne_of_gt hn)]

private lemma A_eq_zero_of_gt {n k s : ℕ} (h : n < k ∨ k < s) (q : ℝ) :
    A n k s q = 0 := by
  unfold A
  rcases h with hnk | hks
  · rw [dif_neg (by omega), dif_neg (by omega)]
  · by_cases hlt : k < n
    · rw [dif_pos hlt, dif_neg (by omega)]
    · by_cases heq : k = n
      · subst heq
        rw [dif_neg (lt_irrefl _), dif_pos rfl]
        by_cases h0 : k = 0
        · subst h0
          rw [dif_pos rfl, if_neg (by omega)]
        · rw [dif_neg h0, if_neg (by omega), if_neg (by omega)]
          ring
      · rw [dif_neg hlt, dif_neg heq]

set_option maxHeartbeats 800000 in
private lemma A_pointwise_generic (j r s : ℕ) (hj : 2 ≤ j) (hr : r ≤ j)
    (hs1 : 1 ≤ s) (hsr : s < r) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) :
    A (j + 1) r s q + q ^ j * A j (r - 1) s q +
      q ^ (j + 1) * A j (r - 1) (s - 1) q + q ^ (2 * j) * A (j - 1) (r - 2) (s - 1) q =
    q ^ (2 * s) * A j r s q := by
  set a : ℕ := j - r with ha_def
  set b : ℕ := r - s with hb_def
  have hb1 : 1 ≤ b := by omega
  have hr2 : 2 ≤ r := by omega
  have h1 : A (j + 1) r s q =
      (-1 : ℝ) ^ r * q ^ (r * (r - 1) / 2 + (a + 2) * s) *
        ((1 - q ^ (j + 1)) * qfact (a + s) q * qfact (a + b) q) /
        (qfact (a + 1) q * qfact b q * qfact s q * qfact a q) := by
    rw [A_eq_qfact (by omega : r < j + 1) (le_of_lt hsr) hq0 hq1]
    have e2 : j + 1 + s - r - 1 = a + s := by omega
    have e5 : j + 1 - r - 1 = a := by omega
    have e3 : j + 1 - 1 - s = a + b := by omega
    have e1 : j + 1 + 1 - r = a + 2 := by omega
    have e4 : j + 1 - r = a + 1 := by omega
    rw [e2, e5, e3, e1, e4]
  have h2 : A j (r - 1) s q =
      (-1 : ℝ) ^ (r - 1) * q ^ ((r - 1) * (r - 2) / 2 + (a + 2) * s) *
        ((1 - q ^ j) * qfact (a + s) q * qfact (a + b - 1) q) /
        (qfact (a + 1) q * qfact (b - 1) q * qfact s q * qfact a q) := by
    rw [A_eq_qfact (by omega : r - 1 < j) (by omega : s ≤ r - 1) hq0 hq1]
    have e2 : j + s - (r - 1) - 1 = a + s := by omega
    have e6 : j - (r - 1) - 1 = a := by omega
    have e3 : j - 1 - s = a + b - 1 := by omega
    have e1 : j + 1 - (r - 1) = a + 2 := by omega
    have e4 : j - (r - 1) = a + 1 := by omega
    have e5 : r - 1 - s = b - 1 := by omega
    have e0 : r - 1 - 1 = r - 2 := by omega
    rw [e2, e6, e3, e1, e4, e5, e0]
  have h3 : A j (r - 1) (s - 1) q =
      (-1 : ℝ) ^ (r - 1) * q ^ ((r - 1) * (r - 2) / 2 + (a + 2) * (s - 1)) *
        ((1 - q ^ j) * qfact (a + s - 1) q * qfact (a + b) q) /
        (qfact (a + 1) q * qfact b q * qfact (s - 1) q * qfact a q) := by
    rw [A_eq_qfact (by omega : r - 1 < j) (by omega : s - 1 ≤ r - 1) hq0 hq1]
    have e2 : j + (s - 1) - (r - 1) - 1 = a + s - 1 := by omega
    have e6 : j - (r - 1) - 1 = a := by omega
    have e3 : j - 1 - (s - 1) = a + b := by omega
    have e1 : j + 1 - (r - 1) = a + 2 := by omega
    have e4 : j - (r - 1) = a + 1 := by omega
    have e5 : r - 1 - (s - 1) = b := by omega
    have e0 : r - 1 - 1 = r - 2 := by omega
    rw [e2, e6, e3, e1, e4, e5, e0]
  have h4 : A (j - 1) (r - 2) (s - 1) q =
      (-1 : ℝ) ^ (r - 2) * q ^ ((r - 2) * (r - 3) / 2 + (a + 2) * (s - 1)) *
        ((1 - q ^ (j - 1)) * qfact (a + s - 1) q * qfact (a + b - 1) q) /
        (qfact (a + 1) q * qfact (b - 1) q * qfact (s - 1) q * qfact a q) := by
    rw [A_eq_qfact (by omega : r - 2 < j - 1) (by omega : s - 1 ≤ r - 2) hq0 hq1]
    have e2 : j - 1 + (s - 1) - (r - 2) - 1 = a + s - 1 := by omega
    have e6 : j - 1 - (r - 2) - 1 = a := by omega
    have e3 : j - 1 - 1 - (s - 1) = a + b - 1 := by omega
    have e1 : j - 1 + 1 - (r - 2) = a + 2 := by omega
    have e4 : j - 1 - (r - 2) = a + 1 := by omega
    have e5 : r - 2 - (s - 1) = b - 1 := by omega
    have e0 : r - 2 - 1 = r - 3 := by omega
    rw [e2, e6, e3, e1, e4, e5, e0]
  have hqf_as : qfact (a + s) q = qfact (a + s - 1) q * (1 - q ^ (a + s)) := by
    conv_lhs => rw [show a + s = (a + s - 1) + 1 from by omega]
    rw [qfact_succ, show a + s - 1 + 1 = a + s from by omega]
  have hqf_ab : qfact (a + b) q = qfact (a + b - 1) q * (1 - q ^ (a + b)) := by
    conv_lhs => rw [show a + b = (a + b - 1) + 1 from by omega]
    rw [qfact_succ, show a + b - 1 + 1 = a + b from by omega]
  have hqf_b : qfact b q = qfact (b - 1) q * (1 - q ^ b) := by
    conv_lhs => rw [show b = (b - 1) + 1 from by omega]
    rw [qfact_succ, show b - 1 + 1 = b from by omega]
  have hqf_s : qfact s q = qfact (s - 1) q * (1 - q ^ s) := by
    conv_lhs => rw [show s = (s - 1) + 1 from by omega]
    rw [qfact_succ, show s - 1 + 1 = s from by omega]
  set E : ℕ := (r - 2) * (r - 3) / 2 + (a + 2) * (s - 1)
  have htri_r1 : (r - 1) * (r - 2) / 2 = (r - 2) * (r - 3) / 2 + (r - 2) := by
    have := tri_succ (r - 2)
    simpa [show r - 2 + 1 = r - 1 from by omega, show r - 2 - 1 = r - 3 from by omega] using this
  have htri_r : r * (r - 1) / 2 = (r - 2) * (r - 3) / 2 + (2 * r - 3) := by
    have := tri_succ (r - 1)
    rw [show r - 1 + 1 = r from by omega, show r - 1 - 1 = r - 2 from by omega, htri_r1] at this
    omega
  have hsgn1 : (-1 : ℝ) ^ (r - 1) = -((-1 : ℝ) ^ r) := by
    have : (-1 : ℝ) ^ r = (-1 : ℝ) ^ (r - 1) * (-1) := by
      conv_lhs => rw [show r = (r - 1) + 1 from by omega]
      rw [pow_succ]
    linarith
  have hsgn2 : (-1 : ℝ) ^ (r - 2) = (-1 : ℝ) ^ r := by
    have : (-1 : ℝ) ^ r = (-1 : ℝ) ^ (r - 2) * (-1) ^ 2 := by
      rw [← pow_add, show r - 2 + 2 = r from by omega]
    linarith
  have hp_j : q ^ j = q ^ a * q ^ b * q ^ s := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hp_j1 : q ^ (j + 1) = q * q ^ a * q ^ b * q ^ s := by
    rw [pow_succ', hp_j]; ring
  have hp_jm1 : q ^ (j - 1) * q = q ^ a * q ^ b * q ^ s := by
    rw [← pow_succ, show j - 1 + 1 = j from by omega, hp_j]
  have hp_2j : q ^ (2 * j) = (q ^ a * q ^ b * q ^ s) ^ 2 := by
    rw [← hp_j, mul_comm, pow_mul]
  have hp_as : q ^ (a + s) = q ^ a * q ^ s := pow_add q a s
  have hp_ab : q ^ (a + b) = q ^ a * q ^ b := pow_add q a b
  have hmul_s : (a + 2) * s = (a + 2) * (s - 1) + (a + 2) := by
    conv_lhs => rw [show s = (s - 1) + 1 from by omega]
    ring
  have hp_1 : q ^ (r * (r - 1) / 2 + (a + 2) * s) * q =
      q ^ E * (q ^ a * (q ^ b) ^ 2 * (q ^ s) ^ 2) := by
    have hexp : r * (r - 1) / 2 + (a + 2) * s + 1 = E + a + 2 * b + 2 * s := by
      rw [htri_r, hmul_s]; dsimp [E]; omega
    rw [← pow_succ, hexp, pow_add, pow_add, pow_add, mul_comm 2 b, mul_comm 2 s, pow_mul, pow_mul]
    ring
  have hp_2 : q ^ j * q ^ ((r - 1) * (r - 2) / 2 + (a + 2) * s) =
      q ^ E * ((q ^ a) ^ 2 * (q ^ b) ^ 2 * (q ^ s) ^ 2) := by
    have hexp : j + ((r - 1) * (r - 2) / 2 + (a + 2) * s) = E + 2 * a + 2 * b + 2 * s := by
      rw [htri_r1, hmul_s]; dsimp [E]; omega
    rw [← pow_add, hexp, pow_add, pow_add, pow_add,
        mul_comm 2 a, mul_comm 2 b, mul_comm 2 s, pow_mul, pow_mul, pow_mul]
    ring
  have hp_3 : q ^ (j + 1) * q ^ ((r - 1) * (r - 2) / 2 + (a + 2) * (s - 1)) * q =
      q ^ E * (q ^ a * (q ^ b) ^ 2 * (q ^ s) ^ 2) := by
    have hexp : j + 1 + ((r - 1) * (r - 2) / 2 + (a + 2) * (s - 1)) + 1 =
        E + a + 2 * b + 2 * s := by
      rw [htri_r1]; dsimp [E]; omega
    rw [← pow_add, ← pow_succ, hexp, pow_add, pow_add, pow_add,
        mul_comm 2 b, mul_comm 2 s, pow_mul, pow_mul]
    ring
  have hfa1 := qfact_ne_zero (a + 1) hq0 hq1
  have hfb := qfact_ne_zero b hq0 hq1
  have hfs := qfact_ne_zero s hq0 hq1
  have hfa := qfact_ne_zero a hq0 hq1
  have hfb1 := qfact_ne_zero (b - 1) hq0 hq1
  have hfs1 := qfact_ne_zero (s - 1) hq0 hq1
  have hqne : q ≠ 0 := ne_of_gt hq0
  by_cases ha0 : a = 0
  · have hrj : r = j := by omega
    have hRHS : A j r s q = 0 := by
      rw [hrj, A_self_eq (by omega : 0 < j)]
      rw [if_neg (by omega : s ≠ 0), if_neg (by omega : s ≠ j)]
      ring
    rw [hRHS, mul_zero, h1, h2, h3, h4]
    have hqa : q ^ a = 1 := by rw [ha0, pow_zero]
    rw [hqf_as, hqf_ab, hqf_b, hqf_s, hsgn1, hsgn2]
    apply mul_right_cancel₀ hqne
    rw [zero_mul]
    have h1mb : (1 - q ^ b) ≠ 0 := by
      have h := qfact_ne_zero b hq0 hq1
      rw [hqf_b] at h
      exact right_ne_zero_of_mul h
    have h1ms : (1 - q ^ s) ≠ 0 := by
      have h := qfact_ne_zero s hq0 hq1
      rw [hqf_s] at h
      exact right_ne_zero_of_mul h
    field_simp [hfa1, hfa, hfb1, hfs1, h1mb, h1ms]
    set X := q ^ a
    set Y := q ^ b
    set Z := q ^ s
    have h1' : q ^ (r * (r - 1) / 2 + (a + 2) * s) * q = q ^ E * (X * Y ^ 2 * Z ^ 2) := hp_1
    have h2'' : X * Y * Z * q ^ ((r - 1) * (r - 2) / 2 + (a + 2) * s) =
        q ^ E * (X ^ 2 * Y ^ 2 * Z ^ 2) := by rw [← hp_j]; exact hp_2
    have h3'' : q * X * Y * Z * q ^ ((r - 1) * (r - 2) / 2 + (a + 2) * (s - 1)) * q =
        q ^ E * (X * Y ^ 2 * Z ^ 2) := by rw [← hp_j1]; exact hp_3
    have hpoly :
        (X * Y ^ 2 * Z ^ 2) * (1 - q * X * Y * Z) * (1 - X * Z) * (1 - X * Y) -
        q * (X ^ 2 * Y ^ 2 * Z ^ 2) * (1 - X * Y * Z) * (1 - X * Z) * (1 - Y) -
        (X * Y ^ 2 * Z ^ 2) * (1 - X * Y * Z) * (1 - X * Y) * (1 - Z) +
        (X * Y * Z) ^ 2 * (q - X * Y * Z) * (1 - Y) * (1 - Z) =
        (X * Y ^ 2 * Z ^ 3) * (1 - X * Y * Z) * (1 - q * X) * (1 - X) := by
      ring
    have hpoly0 :
        (X * Y ^ 2 * Z ^ 2) * (1 - q * X * Y * Z) * (1 - X * Z) * (1 - X * Y) -
        q * (X ^ 2 * Y ^ 2 * Z ^ 2) * (1 - X * Y * Z) * (1 - X * Z) * (1 - Y) -
        (X * Y ^ 2 * Z ^ 2) * (1 - X * Y * Z) * (1 - X * Y) * (1 - Z) +
        (X * Y * Z) ^ 2 * (q - X * Y * Z) * (1 - Y) * (1 - Z) = 0 := by
      rw [hpoly, hqa]; ring
    have hqm1 : (1 - q ^ (j - 1)) * q = q - X * Y * Z := by linarith [hp_jm1]
    rw [hp_j, hp_j1, hp_2j, hp_as, hp_ab]
    linear_combination
      (qfact (a + s - 1) q * qfact (a + b - 1) q * (-1 : ℝ) ^ r *
        (1 - q * X * Y * Z) * (1 - X * Z) * (1 - X * Y)) * h1' -
      (qfact (a + s - 1) q * qfact (a + b - 1) q * (-1 : ℝ) ^ r *
        q * (1 - X * Y * Z) * (1 - X * Z) * (1 - Y)) * h2'' -
      (qfact (a + s - 1) q * qfact (a + b - 1) q * (-1 : ℝ) ^ r *
        (1 - X * Y * Z) * (1 - X * Y) * (1 - Z)) * h3'' +
      (qfact (a + s - 1) q * qfact (a + b - 1) q * (-1 : ℝ) ^ r *
        (X * Y * Z) ^ 2 * q ^ E * (1 - Y) * (1 - Z)) * hqm1 +
      (qfact (a + s - 1) q * qfact (a + b - 1) q * (-1 : ℝ) ^ r * q ^ E) * hpoly0
  · have ha1 : 1 ≤ a := by omega
    have hRHS : A j r s q =
        (-1 : ℝ) ^ r * q ^ (r * (r - 1) / 2 + (a + 1) * s) *
          ((1 - q ^ j) * qfact (a + s - 1) q * qfact (a + b - 1) q) /
          (qfact a q * qfact b q * qfact s q * qfact (a - 1) q) := by
      rw [A_eq_qfact (by omega : r < j) (le_of_lt hsr) hq0 hq1]
      have e2 : j + s - r - 1 = a + s - 1 := by omega
      have e3 : j - 1 - s = a + b - 1 := by omega
      have e1 : j + 1 - r = a + 1 := by omega
      rw [e2, e3, e1]
    have hfa_m1 := qfact_ne_zero (a - 1) hq0 hq1
    have hqf_a1 : qfact (a + 1) q = qfact a q * (1 - q ^ (a + 1)) := qfact_succ a q
    have hqf_a : qfact a q = qfact (a - 1) q * (1 - q ^ a) := by
      conv_lhs => rw [show a = (a - 1) + 1 from by omega]
      rw [qfact_succ, show a - 1 + 1 = a from by omega]
    have hp_a1 : q ^ (a + 1) = q * q ^ a := pow_succ' q a
    have hmul_s1 : (a + 1) * s + s = (a + 2) * (s - 1) + (a + 2) := by
      have : (a + 1) * s + s = (a + 2) * s := by ring
      rw [this, hmul_s]
    have hp_R : q ^ (2 * s) * q ^ (r * (r - 1) / 2 + (a + 1) * s) * q =
        q ^ E * (q ^ a * (q ^ b) ^ 2 * (q ^ s) ^ 3) := by
      have hexp : 2 * s + (r * (r - 1) / 2 + (a + 1) * s) + 1 = E + a + 2 * b + 3 * s := by
        rw [htri_r]; dsimp [E]; omega
      rw [← pow_add, ← pow_succ, hexp, pow_add, pow_add, pow_add,
          mul_comm 2 b, mul_comm 3 s, pow_mul, pow_mul]
      ring
    have h1mb : (1 - q ^ b) ≠ 0 := by
      have h := qfact_ne_zero b hq0 hq1; rw [hqf_b] at h; exact right_ne_zero_of_mul h
    have h1ms : (1 - q ^ s) ≠ 0 := by
      have h := qfact_ne_zero s hq0 hq1; rw [hqf_s] at h; exact right_ne_zero_of_mul h
    have h1ma1 : (1 - q ^ (a + 1)) ≠ 0 := by
      have h := qfact_ne_zero (a + 1) hq0 hq1; rw [hqf_a1] at h; exact right_ne_zero_of_mul h
    have h1ma : (1 - q ^ a) ≠ 0 := by
      have h := qfact_ne_zero a hq0 hq1; rw [hqf_a] at h; exact right_ne_zero_of_mul h
    rw [h1, h2, h3, h4, hRHS, hqf_as, hqf_ab, hqf_b, hqf_s, hqf_a1, hqf_a, hsgn1, hsgn2]
    rw [← sub_eq_zero]
    apply mul_right_cancel₀ hqne
    rw [zero_mul]
    field_simp [hfa_m1, hfb1, hfs1, h1mb, h1ms, h1ma1, h1ma]
    rw [hp_a1]
    set X := q ^ a
    set Y := q ^ b
    set Z := q ^ s
    have hqm1 : (1 - q ^ (j - 1)) * q = q - X * Y * Z := by linarith [hp_jm1]
    have hpoly :
        (X * Y ^ 2 * Z ^ 2) * (1 - q * X * Y * Z) * (1 - X * Z) * (1 - X * Y) -
        q * (X ^ 2 * Y ^ 2 * Z ^ 2) * (1 - X * Y * Z) * (1 - X * Z) * (1 - Y) -
        (X * Y ^ 2 * Z ^ 2) * (1 - X * Y * Z) * (1 - X * Y) * (1 - Z) +
        (X * Y * Z) ^ 2 * (q - X * Y * Z) * (1 - Y) * (1 - Z) -
        (X * Y ^ 2 * Z ^ 3) * (1 - X * Y * Z) * (1 - q * X) * (1 - X) = 0 := by
      ring
    have h1' : q ^ (r * (r - 1) / 2 + (a + 2) * s) * q = q ^ E * (X * Y ^ 2 * Z ^ 2) := hp_1
    have h2'' : X * Y * Z * q ^ ((r - 1) * (r - 2) / 2 + (a + 2) * s) =
        q ^ E * (X ^ 2 * Y ^ 2 * Z ^ 2) := by rw [← hp_j]; exact hp_2
    have h3'' : q * X * Y * Z * q ^ ((r - 1) * (r - 2) / 2 + (a + 2) * (s - 1)) * q =
        q ^ E * (X * Y ^ 2 * Z ^ 2) := by rw [← hp_j1]; exact hp_3
    have hR'' : Z ^ 2 * q ^ (r * (r - 1) / 2 + (a + 1) * s) * q =
        q ^ E * (X * Y ^ 2 * Z ^ 3) := by
      have hZ2 : Z ^ 2 = q ^ (2 * s) := by dsimp [Z]; rw [mul_comm, pow_mul]
      rw [hZ2]; exact hp_R
    have h2s : q ^ (2 * s) = Z ^ 2 := by dsimp [Z]; rw [mul_comm, pow_mul]
    rw [hp_j, hp_j1, hp_2j, hp_as, hp_ab, h2s]
    linear_combination
      (qfact (a + s - 1) q * qfact (a + b - 1) q * (-1 : ℝ) ^ r *
        (1 - q * X * Y * Z) * (1 - X * Z) * (1 - X * Y)) * h1' -
      (qfact (a + s - 1) q * qfact (a + b - 1) q * (-1 : ℝ) ^ r *
        q * (1 - X * Y * Z) * (1 - X * Z) * (1 - Y)) * h2'' -
      (qfact (a + s - 1) q * qfact (a + b - 1) q * (-1 : ℝ) ^ r *
        (1 - X * Y * Z) * (1 - X * Y) * (1 - Z)) * h3'' +
      (qfact (a + s - 1) q * qfact (a + b - 1) q * (-1 : ℝ) ^ r *
        (X * Y * Z) ^ 2 * q ^ E * (1 - Y) * (1 - Z)) * hqm1 -
      (qfact (a + s - 1) q * qfact (a + b - 1) q * (-1 : ℝ) ^ r *
        (1 - X * Y * Z) * (1 - q * X) * (1 - X)) * hR'' +
      (qfact (a + s - 1) q * qfact (a + b - 1) q * (-1 : ℝ) ^ r * q ^ E) * hpoly

private lemma A_pointwise (j r s : ℕ) (hj : 2 ≤ j) (hr : r ≤ j + 1)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) :
    A (j + 1) r s q +
      (if 1 ≤ r then q ^ j * A j (r - 1) s q else 0) +
      (if 1 ≤ r ∧ 1 ≤ s then q ^ (j + 1) * A j (r - 1) (s - 1) q else 0) +
      (if 2 ≤ r ∧ 1 ≤ s then q ^ (2 * j) * A (j - 1) (r - 2) (s - 1) q else 0) =
    q ^ (2 * s) * A j r s q := by
  by_cases hsr : r < s
  · have h1 : A (j + 1) r s q = 0 := A_eq_zero_of_gt (Or.inr hsr) q
    have h2 : A j r s q = 0 := A_eq_zero_of_gt (Or.inr hsr) q
    have h3 : (if 1 ≤ r then q ^ j * A j (r - 1) s q else 0) = 0 := by
      split_ifs with h
      · rw [A_eq_zero_of_gt (Or.inr (by omega)) q, mul_zero]
      · rfl
    have h4 : (if 1 ≤ r ∧ 1 ≤ s then q ^ (j + 1) * A j (r - 1) (s - 1) q else 0) = 0 := by
      split_ifs with h
      · rw [A_eq_zero_of_gt (Or.inr (by omega)) q, mul_zero]
      · rfl
    have h5 : (if 2 ≤ r ∧ 1 ≤ s then q ^ (2 * j) * A (j - 1) (r - 2) (s - 1) q else 0) = 0 := by
      split_ifs with h
      · rw [A_eq_zero_of_gt (Or.inr (by omega)) q, mul_zero]
      · rfl
    rw [h1, h2, h3, h4, h5]; ring
  push Not at hsr
  by_cases hr0 : r = 0
  · subst hr0
    have hs0 : s = 0 := by omega
    subst hs0
    simp [A_zero_s, qbinomAt_zero_right]
  by_cases hs0 : s = 0
  · subst hs0
    rw [if_pos (by omega : 1 ≤ r), if_neg (by omega), if_neg (by omega)]
    rw [A_zero_s (by omega : r ≤ j + 1), A_zero_s (by omega : r - 1 ≤ j)]
    by_cases hrj1 : r = j + 1
    · subst hrj1
      rw [A_eq_zero_of_gt (Or.inl (by omega : j < j + 1))]
      simp only [Nat.add_sub_cancel, qbinomAt_self, pow_zero, one_mul, mul_one, add_zero, mul_zero]
      rw [pow_succ (-1 : ℝ) j, tri_succ j, pow_add]
      ring
    · rw [A_zero_s (by omega : r ≤ j)]
      have hr_eq : r = (r - 1) + 1 := by omega
      have htri : r * (r - 1) / 2 = (r - 1) * (r - 1 - 1) / 2 + (r - 1) := by
        have := tri_succ (r - 1)
        simpa [← hr_eq] using this
      have hpas : qbinomAt (j + 1) r q = qbinomAt j r q + q ^ (j - (r - 1)) * qbinomAt j (r - 1) q := by
        conv_lhs => rw [hr_eq]
        rw [qbinomAt_pascal1, ← hr_eq]
      have hpow : q ^ (r * (r - 1) / 2) * q ^ (j - (r - 1)) =
          q ^ j * q ^ ((r - 1) * (r - 1 - 1) / 2) := by
        rw [← pow_add, ← pow_add, htri]; congr 1; omega
      have hsign : (-1 : ℝ) ^ r = -((-1 : ℝ) ^ (r - 1)) := by
        conv_lhs => rw [hr_eq]; rw [pow_succ]; ring
      simp only [pow_zero, one_mul, add_zero]
      rw [hpas, hsign]
      linear_combination -((-1 : ℝ) ^ (r - 1) * qbinomAt j (r - 1) q) * hpow
  have hr1 : 1 ≤ r := by omega
  have hs1 : 1 ≤ s := by omega
  by_cases hrj1 : r = j + 1
  · subst hrj1
    rw [if_pos hr1, if_pos ⟨hr1, hs1⟩, if_pos ⟨by omega, hs1⟩]
    simp only [Nat.add_sub_cancel, show j + 1 - 2 = j - 1 from by omega]
    rw [A_self_eq (by omega : 0 < j + 1), A_self_eq (by omega : 0 < j),
        A_self_eq (by omega : 0 < j), A_self_eq (by omega : 0 < j - 1),
        A_eq_zero_of_gt (Or.inl (by omega : j < j + 1)), mul_zero]
    simp only [Nat.add_sub_cancel]
    have htri1 : (j + 1) * j / 2 = j * (j - 1) / 2 + j := tri_succ j
    have htri2 : j * (j - 1) / 2 = (j - 1) * (j - 1 - 1) / 2 + (j - 1) := by
      have := tri_succ (j - 1)
      simpa [show j - 1 + 1 = j from by omega] using this
    have hsgn1 : (-1 : ℝ) ^ (j + 1) = -((-1 : ℝ) ^ j) := by rw [pow_succ]; ring
    have hsgn2 : (-1 : ℝ) ^ j = -((-1 : ℝ) ^ (j - 1)) := by
      conv_lhs => rw [show j = (j - 1) + 1 from by omega]
      rw [pow_succ]; ring
    have hq_e1 : q ^ ((j + 1) * j / 2) * q ^ (j + 1) =
        q ^ (j + 1) * q ^ (j * (j - 1) / 2) * q ^ j := by
      rw [htri1, pow_add]; ring
    have hq_e2 : q ^ (j + 1) * q ^ (j * (j - 1) / 2) =
        q ^ (2 * j) * q ^ ((j - 1) * (j - 1 - 1) / 2) := by
      rw [htri2, ← pow_add, ← pow_add]; congr 1; omega
    have hq_e3 : q ^ j * q ^ (j * (j - 1) / 2) * q ^ j =
        q ^ (2 * j) * q ^ ((j - 1) * (j - 1 - 1) / 2) * q ^ (j - 1) := by
      rw [htri2, ← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    by_cases hs_j1 : s = j + 1
    · subst s
      simp only [if_neg (by omega : j + 1 ≠ 0), ite_true, if_neg (by omega : j + 1 ≠ j),
        Nat.add_sub_cancel, if_neg (by omega : j ≠ 0), if_neg (by omega : j ≠ j - 1),
        zero_add, add_zero, mul_zero]
      rw [hsgn1]
      linear_combination -((-1 : ℝ) ^ j) * hq_e1
    · by_cases hs_j : s = j
      · subst s
        simp only [if_neg (by omega : j ≠ 0), if_neg (by omega : j ≠ j + 1), ite_true,
          if_neg (by omega : j - 1 ≠ 0), if_neg (by omega : j - 1 ≠ j),
          zero_add, add_zero, mul_zero]
        rw [hsgn2]
        linear_combination -((-1 : ℝ) ^ (j - 1)) * hq_e3
      · by_cases hs_1 : s = 1
        · subst s
          simp only [if_neg (by omega : 1 ≠ 0), if_neg (by omega : 1 ≠ j + 1),
            if_neg (by omega : 1 ≠ j), Nat.sub_self, ite_true,
            if_neg (by omega : 0 ≠ j), if_neg (by omega : 0 ≠ j - 1),
            zero_add, add_zero, mul_zero, mul_one]
          rw [hsgn2]
          linear_combination -((-1 : ℝ) ^ (j - 1)) * hq_e2
        · simp only [if_neg (by omega : s ≠ 0), if_neg hs_j1, if_neg hs_j,
            if_neg (by omega : s - 1 ≠ 0), if_neg (by omega : s - 1 ≠ j),
            if_neg (by omega : s - 1 ≠ j - 1)]
          ring
  have hr_le_j : r ≤ j := by omega
  by_cases hsr_eq : s = r
  · subst s
    have hterm2 : (if 1 ≤ r then q ^ j * A j (r - 1) r q else 0) = 0 := by
      rw [if_pos hr1, A_eq_zero_of_gt (Or.inr (by omega : r - 1 < r)), mul_zero]
    have hterm4 : (if 2 ≤ r ∧ 1 ≤ r then q ^ (2 * j) * A (j - 1) (r - 2) (r - 1) q else 0) = 0 := by
      split_ifs with h
      · rw [A_eq_zero_of_gt (Or.inr (by omega : r - 2 < r - 1)), mul_zero]
      · rfl
    rw [hterm2, hterm4, if_pos ⟨hr1, hr1⟩, add_zero, add_zero]
    rw [A_diag_s hr1 (by omega : r ≤ j + 1) hq0 hq1, A_diag_s hr1 hr_le_j hq0 hq1]
    have hA_prev : A j (r - 1) (r - 1) q =
        (-1 : ℝ) ^ (r - 1) * q ^ ((r - 1) * (r - 1 - 1) / 2 + (j + 1 - (r - 1)) * (r - 1)) *
          qbinomAt j (r - 1) q := by
      by_cases hr1' : r = 1
      · subst hr1'; simp [A_zero_s, qbinomAt_zero_right]
      · exact A_diag_s (by omega : 1 ≤ r - 1) (by omega : r - 1 ≤ j) hq0 hq1
    rw [hA_prev]
    have hr_eq : r = (r - 1) + 1 := by omega
    have hpas : qbinomAt (j + 1) r q = q ^ r * qbinomAt j r q + qbinomAt j (r - 1) q := by
      conv_lhs => rw [hr_eq]
      rw [qbinomAt_pascal2 j (r - 1) hq0 hq1, ← hr_eq]
    have htri : r * (r - 1) / 2 = (r - 1) * (r - 1 - 1) / 2 + (r - 1) := by
      have := tri_succ (r - 1)
      simpa [← hr_eq] using this
    have hsgn : (-1 : ℝ) ^ r = -((-1 : ℝ) ^ (r - 1)) := by
      conv_lhs => rw [hr_eq]; rw [pow_succ]; ring
    have he1 : q ^ (j + 1) * q ^ ((r - 1) * (r - 1 - 1) / 2 + (j + 1 - (r - 1)) * (r - 1)) =
        q ^ (r * (r - 1) / 2 + (j + 1 + 1 - r) * r) := by
      rw [← pow_add]; congr 1
      rw [htri, show j + 1 - (r - 1) = j + 2 - r from by omega,
          show j + 1 + 1 - r = j + 2 - r from by omega]
      have hm : (j + 2 - r) * r = (j + 2 - r) * (r - 1) + (j + 2 - r) := by
        rw [← mul_add_one, ← hr_eq]
      rw [hm]; omega
    have he2 : q ^ (r * (r - 1) / 2 + (j + 1 + 1 - r) * r) * q ^ r =
        q ^ (2 * r) * q ^ (r * (r - 1) / 2 + (j + 1 - r) * r) := by
      rw [← pow_add, ← pow_add]; congr 1
      rw [show j + 1 + 1 - r = (j + 1 - r) + 1 from by omega]
      ring
    rw [hpas, hsgn]
    linear_combination
      ((-1 : ℝ) ^ (r - 1) * qbinomAt j (r - 1) q) * he1 -
      ((-1 : ℝ) ^ (r - 1) * qbinomAt j r q) * he2
  · have hsr_lt : s < r := by omega
    rw [if_pos hr1, if_pos ⟨hr1, hs1⟩, if_pos ⟨by omega, hs1⟩]
    exact A_pointwise_generic j r s hj hr_le_j hs1 hsr_lt hq0 hq1

private lemma R_eq_double_sum (n : ℕ) (x t q : ℝ) :
    R n x t q =
      ∑ r ∈ Finset.range (n + 1),
        (∑ s ∈ Finset.range (n + 1), A n r s q * t ^ s) * x ^ (n - r) := by
  unfold R
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  congr 1
  unfold c
  by_cases hlt : r < n
  · rw [dif_pos hlt, Finset.mul_sum]
    have hsub :
        ∑ s ∈ Finset.range (n + 1), A n r s q * t ^ s =
        ∑ s ∈ Finset.range (r + 1), A n r s q * t ^ s := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ n + 1))
      intro s _ hsnot
      rw [Finset.mem_range] at hsnot
      rw [A_eq_zero_of_gt (Or.inr (by omega : r < s)), zero_mul]
    rw [hsub]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_range] at hs
    unfold A
    rw [dif_pos hlt, dif_pos (by omega : s ≤ r)]
    ring
  · have heq : r = n := by omega
    subst heq
    rw [dif_neg (lt_irrefl _)]
    by_cases h0 : r = 0
    · subst h0
      simp [A, qbinomAt_zero_right]
    · rw [dif_neg h0, qbinomAt_self, mul_one]
      have hsum :
          ∑ s ∈ Finset.range (r + 1), A r r s q * t ^ s =
          (-1 : ℝ) ^ r * q ^ (r * (r - 1) / 2) * (1 + q ^ r * t ^ r) := by
        have h1 :
            ∑ s ∈ Finset.range (r + 1), A r r s q * t ^ s =
            (-1 : ℝ) ^ r * q ^ (r * (r - 1) / 2) *
              ∑ s ∈ Finset.range (r + 1),
                ((if s = 0 then (1 : ℝ) else 0) * t ^ s + (if s = r then q ^ r else 0) * t ^ s) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [A_self_eq (Nat.pos_of_ne_zero h0)]
          ring
        rw [h1, Finset.sum_add_distrib]
        congr 1
        have hs0 : ∑ s ∈ Finset.range (r + 1), (if s = 0 then (1 : ℝ) else 0) * t ^ s = 1 := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; simp at h
        have hsr : ∑ s ∈ Finset.range (r + 1), (if s = r then q ^ r else 0) * t ^ s = q ^ r * t ^ r := by
          rw [Finset.sum_eq_single r]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; simp at h
        rw [hs0, hsr]
      rw [hsum]

private lemma R_rec_zero (x t q : ℝ) :
    (1 + q * t) * R 0 x t q + R 1 x t q = x * R 0 x (q ^ 2 * t) q := by
  unfold R c
  simp [Finset.sum_range_succ, qbinomAt_zero_right, qbinomAt_self]
  ring

private lemma R_rec_one (x t q : ℝ) :
    2 * t * q ^ 2 * R 0 x t q + (1 + q * t) * q * R 1 x t q + R 2 x t q =
      x * R 1 x (q ^ 2 * t) q := by
  have hqb21 : qbinomAt 2 1 q = 1 + q := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, show (1 : ℕ) = 0 + 1 from rfl,
        qbinomAt_pascal1, qbinomAt_self, qbinomAt_zero_right]
    ring
  unfold R c
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    lt_self_iff_false, dite_false, dite_true, Nat.zero_lt_one, Nat.one_lt_two, Nat.zero_lt_two,
    Nat.one_ne_zero, OfNat.ofNat_ne_zero, qbinomAt_zero_right, qbinomAt_self, hqb21]
  norm_num
  ring

private lemma R_rec_ge_two (j : ℕ) (hj : 2 ≤ j) (x t q : ℝ) (hq0 : 0 < q) (hq1 : q ≠ 1) :
    t * q ^ (2 * j) * R (j - 1) x t q + (1 + q * t) * q ^ j * R j x t q + R (j + 1) x t q =
      x * R j x (q ^ 2 * t) q := by
  rw [R_eq_double_sum (j - 1), R_eq_double_sum j, R_eq_double_sum (j + 1), R_eq_double_sum j]
  -- Pad all outer sums to range (j + 2) and inner sums to range (j + 2)
  have hpad_s : ∀ (n r : ℕ) (t' : ℝ), n ≤ j + 1 →
      ∑ s ∈ Finset.range (n + 1), A n r s q * t' ^ s =
      ∑ s ∈ Finset.range (j + 2), A n r s q * t' ^ s := by
    intro n r t' hn
    apply Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ j + 2))
    intro s _ hsnot
    rw [Finset.mem_range] at hsnot
    by_cases hrn : r ≤ n
    · rw [A_eq_zero_of_gt (Or.inr (by omega : r < s)), zero_mul]
    · rw [A_eq_zero_of_gt (Or.inl (by omega : n < r)), zero_mul]
  have hRHS :
      x * ∑ r ∈ Finset.range (j + 1),
        (∑ s ∈ Finset.range (j + 1), A j r s q * (q ^ 2 * t) ^ s) * x ^ (j - r) =
      ∑ r ∈ Finset.range (j + 2),
        (∑ s ∈ Finset.range (j + 2), q ^ (2 * s) * A j r s q * t ^ s) * x ^ (j + 1 - r) := by
    rw [Finset.mul_sum, Finset.sum_range_succ (n := j + 1)]
    have hlast : (∑ s ∈ Finset.range (j + 2), q ^ (2 * s) * A j (j + 1) s q * t ^ s) *
        x ^ (j + 1 - (j + 1)) = 0 := by
      have : ∀ s, A j (j + 1) s q = 0 := fun s ↦ A_eq_zero_of_gt (Or.inl (by omega)) q
      simp [this]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    rw [hpad_s j r (q ^ 2 * t) (by omega)]
    have hx : x * x ^ (j - r) = x ^ (j + 1 - r) := by
      rw [← pow_succ', show j - r + 1 = j + 1 - r from by omega]
    calc x * ((∑ s ∈ Finset.range (j + 2), A j r s q * (q ^ 2 * t) ^ s) * x ^ (j - r))
        = (∑ s ∈ Finset.range (j + 2), A j r s q * (q ^ 2 * t) ^ s) * (x * x ^ (j - r)) := by ring
      _ = (∑ s ∈ Finset.range (j + 2), q ^ (2 * s) * A j r s q * t ^ s) * x ^ (j + 1 - r) := by
          rw [hx]; congr 1
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [mul_pow, ← pow_mul]; ring
  have hT1 :
      t * q ^ (2 * j) * ∑ r ∈ Finset.range (j - 1 + 1),
        (∑ s ∈ Finset.range (j - 1 + 1), A (j - 1) r s q * t ^ s) * x ^ (j - 1 - r) =
      ∑ r ∈ Finset.range (j + 2),
        (∑ s ∈ Finset.range (j + 2),
          (if 2 ≤ r ∧ 1 ≤ s then q ^ (2 * j) * A (j - 1) (r - 2) (s - 1) q else 0) * t ^ s) *
          x ^ (j + 1 - r) := by
    rw [show j - 1 + 1 = j from by omega]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [show ¬ (2 ≤ 0) from by omega, show ¬ (2 ≤ 1) from by omega,
      false_and, ite_false, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    have hpowx : j + 1 - (r + 1 + 1) = j - 1 - r := by omega
    rw [hpowx]
    have hinner :
        t * q ^ (2 * j) * ∑ s ∈ Finset.range j, A (j - 1) r s q * t ^ s =
        ∑ s ∈ Finset.range (j + 2),
          (if 2 ≤ r + 1 + 1 ∧ 1 ≤ s then q ^ (2 * j) * A (j - 1) (r + 1 + 1 - 2) (s - 1) q else 0) *
            t ^ s := by
      rw [Finset.sum_range_succ']
      simp only [show ¬ (2 ≤ r + 1 + 1 ∧ 1 ≤ 0) from by omega, ite_false, zero_mul, add_zero]
      have hpad' : ∑ s ∈ Finset.range j, A (j - 1) r s q * t ^ s =
          ∑ s ∈ Finset.range (j + 1), A (j - 1) r s q * t ^ s := by
        apply Finset.sum_subset (Finset.range_mono (by omega : j ≤ j + 1))
        intro s _ hsnot
        rw [Finset.mem_range] at hsnot
        rw [A_eq_zero_of_gt (Or.inr (by omega : r < s)), zero_mul]
      rw [hpad', Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [if_pos (by omega : 2 ≤ r + 1 + 1 ∧ 1 ≤ s + 1),
          show r + 1 + 1 - 2 = r from by omega, Nat.add_sub_cancel, pow_succ']
      ring
    calc t * q ^ (2 * j) * ((∑ s ∈ Finset.range j, A (j - 1) r s q * t ^ s) * x ^ (j - 1 - r))
        = (t * q ^ (2 * j) * ∑ s ∈ Finset.range j, A (j - 1) r s q * t ^ s) * x ^ (j - 1 - r) := by ring
      _ = _ := by rw [hinner]
  have hT2 :
      (1 + q * t) * q ^ j * ∑ r ∈ Finset.range (j + 1),
        (∑ s ∈ Finset.range (j + 1), A j r s q * t ^ s) * x ^ (j - r) =
      ∑ r ∈ Finset.range (j + 2),
        (∑ s ∈ Finset.range (j + 2),
          ((if 1 ≤ r then q ^ j * A j (r - 1) s q else 0) +
           (if 1 ≤ r ∧ 1 ≤ s then q ^ (j + 1) * A j (r - 1) (s - 1) q else 0)) * t ^ s) *
          x ^ (j + 1 - r) := by
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [show ¬ (1 ≤ 0) from by omega, false_and,
      ite_false, add_zero, zero_mul, Finset.sum_const_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    have hpowx : j + 1 - (r + 1) = j - r := by omega
    rw [hpowx]
    have hinner :
        (1 + q * t) * q ^ j * ∑ s ∈ Finset.range (j + 1), A j r s q * t ^ s =
        ∑ s ∈ Finset.range (j + 2),
          ((if 1 ≤ r + 1 then q ^ j * A j (r + 1 - 1) s q else 0) +
           (if 1 ≤ r + 1 ∧ 1 ≤ s then q ^ (j + 1) * A j (r + 1 - 1) (s - 1) q else 0)) * t ^ s := by
      have hsplit :
          ∑ s ∈ Finset.range (j + 2),
            ((if 1 ≤ r + 1 then q ^ j * A j (r + 1 - 1) s q else 0) +
             (if 1 ≤ r + 1 ∧ 1 ≤ s then q ^ (j + 1) * A j (r + 1 - 1) (s - 1) q else 0)) * t ^ s =
          (∑ s ∈ Finset.range (j + 2), q ^ j * A j r s q * t ^ s) +
          (∑ s ∈ Finset.range (j + 2),
            (if 1 ≤ s then q ^ (j + 1) * A j r (s - 1) q else 0) * t ^ s) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [show 1 ≤ r + 1 from by omega, true_and, ite_true, Nat.add_sub_cancel]
        ring
      rw [hsplit]
      have hp1 : ∑ s ∈ Finset.range (j + 2), q ^ j * A j r s q * t ^ s =
          q ^ j * ∑ s ∈ Finset.range (j + 1), A j r s q * t ^ s := by
        rw [Finset.mul_sum, Finset.sum_range_succ]
        have hlast : q ^ j * A j r (j + 1) q * t ^ (j + 1) = 0 := by
          rw [A_eq_zero_of_gt (Or.inr (by omega : r < j + 1))]; ring
        rw [hlast, add_zero]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
      have hp2 : ∑ s ∈ Finset.range (j + 2),
            (if 1 ≤ s then q ^ (j + 1) * A j r (s - 1) q else 0) * t ^ s =
          q * t * q ^ j * ∑ s ∈ Finset.range (j + 1), A j r s q * t ^ s := by
        rw [Finset.sum_range_succ']
        simp only [show ¬ (1 ≤ 0) from by omega, ite_false, zero_mul, add_zero]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [if_pos (by omega : 1 ≤ s + 1), Nat.add_sub_cancel, pow_succ', pow_succ']
        ring
      rw [hp1, hp2]
      ring
    calc (1 + q * t) * q ^ j * ((∑ s ∈ Finset.range (j + 1), A j r s q * t ^ s) * x ^ (j - r))
        = ((1 + q * t) * q ^ j * ∑ s ∈ Finset.range (j + 1), A j r s q * t ^ s) * x ^ (j - r) := by ring
      _ = _ := by rw [hinner]
  rw [hT1, hT2, hRHS, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  rw [← add_mul, ← add_mul]
  congr 1
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hp := A_pointwise j r s hj (by omega : r ≤ j + 1) hq0 hq1
  linear_combination (t ^ s) * hp

private lemma main_of_ne_one (n : ℕ) (x q : ℝ) (hq0 : 0 < q) (hq1 : q ≠ 1) :
    ∀ t : ℝ, ∑ k ∈ Finset.range (n + 1), D n k t q * R k x t q = x ^ n := by
  induction n with
  | zero =>
    intro t
    unfold D R c
    simp [qbinomAt_zero_right]
  | succ n ih =>
    intro t
    rw [Finset.sum_range_succ', D_succ_zero n t q hq0 hq1]
    have hstep :
        ∑ k ∈ Finset.range (n + 1), D (n + 1) (k + 1) t q * R (k + 1) x t q =
        (∑ k ∈ Finset.range (n + 1), D n k (q ^ 2 * t) q * R (k + 1) x t q) +
        (∑ k ∈ Finset.range (n + 1),
          (1 + q * t) * q ^ (k + 1) * D n (k + 1) (q ^ 2 * t) q * R (k + 1) x t q) +
        (∑ k ∈ Finset.range (n + 1),
          t * q ^ (2 * k + 4) * D n (k + 2) (q ^ 2 * t) q * R (k + 1) x t q) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [D_succ_succ n k t q hq0 hq1]
      ring
    rw [hstep]
    -- Reindex the 2nd and 3rd sums to index j = k + 1 and j = k + 2 over Finset.range (n + 1)
    have hS2 :
        ∑ k ∈ Finset.range (n + 1),
          (1 + q * t) * q ^ (k + 1) * D n (k + 1) (q ^ 2 * t) q * R (k + 1) x t q =
        ∑ j ∈ Finset.range (n + 1),
          (if 1 ≤ j then (1 + q * t) * q ^ j * D n j (q ^ 2 * t) q * R j x t q else 0) := by
      conv_rhs => rw [Finset.sum_range_succ' (n := n)]
      simp only [show ¬ (1 ≤ 0) from by omega, ite_false, add_zero]
      conv_lhs => rw [Finset.sum_range_succ (n := n)]
      rw [D_eq_zero_of_lt (by omega : n < n + 1), mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ by
        rw [if_pos (by omega : 1 ≤ k + 1)]
    have hS3 :
        ∑ k ∈ Finset.range (n + 1),
          t * q ^ (2 * k + 4) * D n (k + 2) (q ^ 2 * t) q * R (k + 1) x t q =
        ∑ j ∈ Finset.range (n + 1),
          (if 2 ≤ j then t * q ^ (2 * j) * D n j (q ^ 2 * t) q * R (j - 1) x t q else 0) := by
      cases n with
      | zero =>
        rw [Finset.sum_range_one, Finset.sum_range_one, D_eq_zero_of_lt (by omega : 0 < 2)]
        simp
      | succ n' =>
        conv_rhs => rw [Finset.sum_range_succ' (n := n' + 1), Finset.sum_range_succ' (n := n')]
        simp only [show ¬ (2 ≤ 0) from by omega, show ¬ (2 ≤ 1) from by omega, ite_false, add_zero]
        conv_lhs => rw [Finset.sum_range_succ (n := n' + 1), Finset.sum_range_succ (n := n')]
        rw [D_eq_zero_of_lt (by omega : n' + 1 < n' + 1 + 2),
            D_eq_zero_of_lt (by omega : n' + 1 < n' + 2)]
        simp only [mul_zero, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [if_pos (by omega : 2 ≤ k + 1 + 1)]
        have e1 : 2 * (k + 1 + 1) = 2 * k + 4 := by omega
        have e2 : k + 1 + 1 - 1 = k + 1 := by omega
        have e3 : k + 1 + 1 = k + 2 := by omega
        rw [e1, e2, e3]
    have hS0 :
        ((1 + q * t) * D n 0 (q ^ 2 * t) q + 2 * t * q ^ 2 * D n 1 (q ^ 2 * t) q) * R 0 x t q =
        ∑ j ∈ Finset.range (n + 1),
          ((if j = 0 then (1 + q * t) * D n 0 (q ^ 2 * t) q * R 0 x t q else 0) +
           (if j = 1 then 2 * t * q ^ 2 * D n 1 (q ^ 2 * t) q * R 0 x t q else 0)) := by
      rw [Finset.sum_add_distrib]
      have ha : ∑ j ∈ Finset.range (n + 1),
          (if j = 0 then (1 + q * t) * D n 0 (q ^ 2 * t) q * R 0 x t q else 0) =
          (1 + q * t) * D n 0 (q ^ 2 * t) q * R 0 x t q := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; simp at h
      have hb : ∑ j ∈ Finset.range (n + 1),
          (if j = 1 then 2 * t * q ^ 2 * D n 1 (q ^ 2 * t) q * R 0 x t q else 0) =
          2 * t * q ^ 2 * D n 1 (q ^ 2 * t) q * R 0 x t q := by
        cases n with
        | zero =>
          simp [D_eq_zero_of_lt (by omega : 0 < 1)]
        | succ n' =>
          rw [Finset.sum_eq_single 1]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; simp at h
      rw [ha, hb]; ring
    rw [hS2, hS3, hS0]
    have hcomb :
        (∑ j ∈ Finset.range (n + 1), D n j (q ^ 2 * t) q * R (j + 1) x t q) +
        (∑ j ∈ Finset.range (n + 1),
          (if 1 ≤ j then (1 + q * t) * q ^ j * D n j (q ^ 2 * t) q * R j x t q else 0)) +
        (∑ j ∈ Finset.range (n + 1),
          (if 2 ≤ j then t * q ^ (2 * j) * D n j (q ^ 2 * t) q * R (j - 1) x t q else 0)) +
        (∑ j ∈ Finset.range (n + 1),
          ((if j = 0 then (1 + q * t) * D n 0 (q ^ 2 * t) q * R 0 x t q else 0) +
           (if j = 1 then 2 * t * q ^ 2 * D n 1 (q ^ 2 * t) q * R 0 x t q else 0))) =
        x * ∑ j ∈ Finset.range (n + 1), D n j (q ^ 2 * t) q * R j x (q ^ 2 * t) q := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases j with _ | _ | j'
      · simp only [show ¬ (1 ≤ 0) from by omega, show ¬ (2 ≤ 0) from by omega,
          ite_false, ite_true, show (0 : ℕ) ≠ 1 from by omega, add_zero, zero_add]
        have hr0 := R_rec_zero x t q
        linear_combination (D n 0 (q ^ 2 * t) q) * hr0
      · simp only [show 1 ≤ 1 from le_refl 1, show ¬ (2 ≤ 1) from by omega,
          show (1 : ℕ) ≠ 0 from by omega, ite_true, ite_false, add_zero, zero_add, pow_one]
        have hr1 := R_rec_one x t q
        linear_combination (D n 1 (q ^ 2 * t) q) * hr1
      · simp only [show 1 ≤ j' + 2 from by omega, show 2 ≤ j' + 2 from by omega,
          show j' + 2 ≠ 0 from by omega, show j' + 2 ≠ 1 from by omega,
          ite_true, ite_false, add_zero]
        have hr2 := R_rec_ge_two (j' + 2) (by omega) x t q hq0 hq1
        linear_combination (D n (j' + 2) (q ^ 2 * t) q) * hr2
    rw [hcomb, ih (q ^ 2 * t), pow_succ']

private lemma continuousAt_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (q : ℝ)
    (h : ∀ i ∈ s, ContinuousAt (f i) q) :
    ContinuousAt (fun q' ↦ ∑ i ∈ s, f i q') q := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    have heq : (fun q' ↦ ∑ i ∈ insert a s, f i q') = fun q' ↦ f a q' + ∑ i ∈ s, f i q' := by
      ext q'; exact Finset.sum_insert ha
    rw [heq]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma c_continuousAt (n k : ℕ) (t : ℝ) {q : ℝ} (hq : 0 < q) :
    ContinuousAt (fun q' : ℝ ↦ c n k t q') q := by
  unfold c
  by_cases hlt : k < n
  · simp only [dif_pos hlt]
    apply continuousAt_sum'
    intro j hj
    rw [Finset.mem_range] at hj
    have hpos : qbinomAt (n - 1) j q ≠ 0 := ne_of_gt (qbinomAt_pos (by omega : j ≤ n - 1) hq)
    have h1 : ContinuousAt (fun q' : ℝ ↦ qbinomAt k j q') q :=
      (qbinomAt_continuous k j).continuousAt
    have h2 : ContinuousAt (fun q' : ℝ ↦ q' ^ ((n + 1 - k) * j)) q := by fun_prop
    have h3 : ContinuousAt (fun q' : ℝ ↦ qbinomAt (n + j - k - 1) j q') q :=
      (qbinomAt_continuous (n + j - k - 1) j).continuousAt
    have h4 : ContinuousAt (fun q' : ℝ ↦ qbinomAt (n - 1) j q') q :=
      (qbinomAt_continuous (n - 1) j).continuousAt
    exact (((h1.mul h2).mul (h3.div h4 hpos)).mul continuousAt_const)
  · simp only [dif_neg hlt]
    by_cases h0 : n = 0
    · simp only [dif_pos h0]; exact continuousAt_const
    · simp only [dif_neg h0]; fun_prop

private lemma D_continuousAt (n k : ℕ) (t : ℝ) (q : ℝ) :
    ContinuousAt (fun q' : ℝ ↦ D n k t q') q := by
  unfold D
  apply continuousAt_sum'
  intro j _
  have h1 : ContinuousAt (fun q' : ℝ ↦ q' ^ (j ^ 2 + k * j)) q := by fun_prop
  have h2 : ContinuousAt (fun q' : ℝ ↦ qbinomAt n j q') q :=
    (qbinomAt_continuous n j).continuousAt
  have h3 : ContinuousAt (fun q' : ℝ ↦ qbinomAt n (k + j) q') q :=
    (qbinomAt_continuous n (k + j)).continuousAt
  exact ((h1.mul h2).mul h3).mul continuousAt_const

private lemma R_continuousAt (n : ℕ) (x t : ℝ) {q : ℝ} (hq : 0 < q) :
    ContinuousAt (fun q' : ℝ ↦ R n x t q') q := by
  unfold R
  apply continuousAt_sum'
  intro k _
  have h1 : ContinuousAt (fun q' : ℝ ↦ (-1 : ℝ) ^ k * q' ^ (k * (k - 1) / 2)) q := by fun_prop
  have h2 : ContinuousAt (fun q' : ℝ ↦ qbinomAt n k q') q :=
    (qbinomAt_continuous n k).continuousAt
  have h3 : ContinuousAt (fun q' : ℝ ↦ c n k t q') q := c_continuousAt n k t hq
  exact ((h1.mul h2).mul h3).mul continuousAt_const

end OMA_mo_255215

theorem OMA.solution : type_of% @OMA.S_mo_255215.main := by
  intro n x t q hq0
  by_cases hq1 : q = 1
  · subst hq1
    let f : ℝ → ℝ := fun q' ↦ ∑ k ∈ Finset.range (n + 1), D n k t q' * R k x t q'
    have hf_cont : ContinuousAt f 1 := by
      apply OMA_mo_255215.continuousAt_sum'
      intro k _
      exact (OMA_mo_255215.D_continuousAt n k t 1).mul
        (OMA_mo_255215.R_continuousAt k x t zero_lt_one)
    have h1 : Tendsto f (𝓝[≠] (1 : ℝ)) (𝓝 (f 1)) :=
      hf_cont.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto f (𝓝[≠] (1 : ℝ)) (𝓝 (x ^ n)) := by
      refine tendsto_const_nhds.congr' ?_
      have hpos_mem : Set.Ioi (0 : ℝ) ∈ 𝓝 (1 : ℝ) := Ioi_mem_nhds zero_lt_one
      filter_upwards [nhdsWithin_le_nhds hpos_mem, self_mem_nhdsWithin] with q' hq'pos hq'ne
      exact (OMA_mo_255215.main_of_ne_one n x q' hq'pos hq'ne t).symm
    exact tendsto_nhds_unique h1 h2
  · exact OMA_mo_255215.main_of_ne_one n x q hq0 hq1 t
