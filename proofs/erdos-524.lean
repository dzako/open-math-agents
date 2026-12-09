import OMAStatements.S_erdos_524

/-!
# Proof of Erdős Problem 524

We prove both recorded almost-everywhere bounds on
`M n t = ⨆ x ∈ Set.Icc (-1 : ℝ) 1, |∑ k ∈ Finset.Icc 1 n, (-1) ^ digit t k * x ^ k|`
for `t ∈ (0, 1)` under Lebesgue measure:

1. **Chung's upper bound**: `∃ C : ℝ, ∀ᵐ t, ∃ᶠ n, M n t ≤ C * (n / log (log n))^(1/2)`.
   - By Abel summation on `[0, 1]` and `[-1, 0]` and splitting into even/odd indices,
     `M (2 * L) t ≤ 2 * max (max_{k ≤ L} |S_even t k|, max_{k ≤ L} |S_odd t k|)`.
   - Along the rapidly growing even sequence `N m = 2 * 2 ^ (m^2)` (`L m = 2 ^ (m^2)`),
     Kolmogorov's maximal inequality on finite binary cubes gives:
     (a) a summable tail bound on the prefix `k ≤ L (m - 1)` (1st Borel–Cantelli), and
     (b) via block-chaining on steps of length `T = ⌊B^2 / 8⌋₊`, a small-ball lower bound
         `≥ exp(-3) / m` on the independent block increments `(L (m - 1), L m]` for both
         `S_even` and `S_odd` simultaneously (2nd Borel–Cantelli on disjoint dyadic digit blocks).

2. **Erdős's lower bound**: `∀ᵐ t, ∀ ε > 0, M n t / n^(1/2 - ε) → ∞`.
   - Reducing to countable `ε = 1 / q` (`q ≥ 2`), fix `q ≥ 2`, set `K = 8 * q`, and choose `K`
     well-separated scales `x_j = 1 - 1 / m_j` with `m_j = S * R^(j+1)` where
     `R = ⌊n^(1/(32 q^2))⌋₊` and `S = n / R^K`.
   - Truncating `P_n(x_j)` at `b_j = (R / 2) * m_j` (and `b_{K-1} = n`) incurs deterministic error
     `≤ 1` for large `n`.
   - On each active block `(a_j, m_j]` of length `≥ (1/4) n^(1 - 1/(4q))`, weights `x_j^k ≥ 1/8`.
     Sperner's theorem (`IsAntichain.sperner`) yields the Erdős–Littlewood–Offord anti-concentration
     bound `≤ 66 * n^(-3/(8q))` conditioned on all digits outside `(a_j, m_j]`.
   - Peeling induction over `j = 0, ..., K - 1` bounds `μ {t | M n t < n^(1/2 - 1/(2q))}` by
     `66^(8q) / n^3`, which is summable; 1st Borel–Cantelli finishes the proof.
-/

namespace OMA.Erdos524Proof

open MeasureTheory Filter Real
open scoped Classical Topology

/-! ### Section 1: Basic definitions, Rademacher signs, and `M n t` bounds -/

/-- Restricted Lebesgue probability measure on `(0, 1)`. -/
noncomputable abbrev μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

/-- The Rademacher sign associated with a boolean (`false ↦ 1`, `true ↦ -1`). -/
def rad (b : Bool) : ℝ := if b then -1 else 1

lemma rad_not (b : Bool) : rad (!b) = -rad b := by
  cases b <;> simp [rad]

lemma rad_sq (b : Bool) : rad b ^ 2 = 1 := by
  cases b <;> simp [rad]

lemma abs_rad (b : Bool) : |rad b| = 1 := by
  cases b <;> simp [rad]

/-- Boolean form of the `k`-th binary digit (`true` iff `digit t k = 1`). -/
noncomputable def bitOf (t : ℝ) (k : ℕ) : Bool :=
  decide (OMA.S_erdos_524.digit t k = 1)

lemma neg_one_pow_digit (t : ℝ) (k : ℕ) :
    (-1 : ℝ) ^ OMA.S_erdos_524.digit t k = rad (bitOf t k) := by
  unfold bitOf rad OMA.S_erdos_524.digit
  have hlt : ⌊(2 : ℝ) ^ k * t⌋₊ % 2 < 2 := Nat.mod_lt _ (by norm_num)
  interval_cases h : ⌊(2 : ℝ) ^ k * t⌋₊ % 2 <;> simp

/-- The random Littlewood polynomial `P_n(t, x) = ∑_{1 ≤ k ≤ n} (-1)^{ε_k(t)} x^k`. -/
noncomputable def poly (n : ℕ) (t x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ OMA.S_erdos_524.digit t k * x ^ k

lemma poly_abs_le (n : ℕ) (t x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |poly n t x| ≤ (n : ℝ) := by
  have hx1 : |x| ≤ 1 := abs_le.mpr hx
  calc
    |poly n t x|
        ≤ ∑ k ∈ Finset.Icc 1 n, |(-1 : ℝ) ^ OMA.S_erdos_524.digit t k * x ^ k| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow]
          exact pow_le_one₀ (abs_nonneg x) hx1
    _ = (n : ℝ) := by
          simp [Nat.card_Icc]

lemma M_le_of_forall {n : ℕ} {t B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |poly n t x| ≤ B) :
    OMA.S_erdos_524.M n t ≤ B := by
  unfold OMA.S_erdos_524.M
  refine ciSup_le fun x => ?_
  by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
  · rw [ciSup_pos hx]
    exact h x hx
  · rw [ciSup_neg hx, Real.sSup_empty]
    exact hB

lemma abs_poly_le_M {n : ℕ} {t x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |poly n t x| ≤ OMA.S_erdos_524.M n t := by
  have hbdd :
      BddAbove (Set.range fun y : ℝ => ⨆ (_ : y ∈ Set.Icc (-1 : ℝ) 1), |poly n t y|) := by
    refine ⟨(n : ℝ), ?_⟩
    rintro _ ⟨y, rfl⟩
    dsimp only
    by_cases hy : y ∈ Set.Icc (-1 : ℝ) 1
    · rw [ciSup_pos hy]
      exact poly_abs_le n t y hy
    · rw [ciSup_neg hy, Real.sSup_empty]
      positivity
  have h1 : |poly n t x| = ⨆ (_ : x ∈ Set.Icc (-1 : ℝ) 1), |poly n t x| :=
    (ciSup_pos (f := fun _ : x ∈ Set.Icc (-1 : ℝ) 1 => |poly n t x|) hx).symm
  rw [h1]
  exact le_ciSup (f := fun y : ℝ => ⨆ (_ : y ∈ Set.Icc (-1 : ℝ) 1), |poly n t y|) hbdd x

lemma M_nonneg (n : ℕ) (t : ℝ) : 0 ≤ OMA.S_erdos_524.M n t := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  exact (abs_nonneg _).trans (abs_poly_le_M h0)

/-! ### Section 2: Dyadic interval bridge, finite counting, and 2nd Borel–Cantelli -/

/-- Half-open dyadic interval `[j / 2^N, (j + 1) / 2^N)`. -/
def dyadicIco (N j : ℕ) : Set ℝ :=
  Set.Ico ((j : ℝ) / (2 : ℝ) ^ N) (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N)

/-- The `N` binary digits extracted from `j < 2^N` (most-significant bit first, matching `k = 1..N`). -/
def decodeBits (N j : ℕ) : Fin N → Bool :=
  fun i => decide ((j / 2 ^ (N - 1 - i.val)) % 2 = 1)

/-- The vector of the first `N` binary digits of `t`. -/
noncomputable def digitVec (N : ℕ) (t : ℝ) : Fin N → Bool :=
  fun i => bitOf t (i.val + 1)

lemma digit_eq_of_mem_dyadicIco {N j k : ℕ} (_hk1 : 1 ≤ k) (hkN : k ≤ N)
    {t : ℝ} (ht : t ∈ dyadicIco N j) :
    OMA.S_erdos_524.digit t k = (j / 2 ^ (N - k)) % 2 := by
  unfold OMA.S_erdos_524.digit
  set q : ℕ := j / 2 ^ (N - k)
  set r : ℕ := j % 2 ^ (N - k)
  have hdiv : 2 ^ (N - k) * q + r = j := Nat.div_add_mod j (2 ^ (N - k))
  have hr : r < 2 ^ (N - k) := Nat.mod_lt j (by positivity)
  have hpow : (2 : ℝ) ^ N = (2 : ℝ) ^ k * (2 : ℝ) ^ (N - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hkN]
  have hposk : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hposnk : (0 : ℝ) < (2 : ℝ) ^ (N - k) := by positivity
  have ht0 : 0 ≤ (2 : ℝ) ^ k * t := by
    have : (0 : ℝ) ≤ (j : ℝ) / (2 : ℝ) ^ N := by positivity
    exact mul_nonneg hposk.le (this.trans ht.1)
  have hlo : (q : ℝ) ≤ (2 : ℝ) ^ k * t := by
    have h1 : (2 : ℝ) ^ k * ((j : ℝ) / (2 : ℝ) ^ N) = (j : ℝ) / (2 : ℝ) ^ (N - k) := by
      rw [hpow]
      field_simp
    have h2 : (q : ℝ) ≤ (j : ℝ) / (2 : ℝ) ^ (N - k) := by
      rw [le_div_iff₀ hposnk]
      have hdivR : (2 : ℝ) ^ (N - k) * (q : ℝ) + (r : ℝ) = (j : ℝ) := by
        exact_mod_cast hdiv
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith
    exact h2.trans (h1 ▸ mul_le_mul_of_nonneg_left ht.1 hposk.le)
  have hhi : (2 : ℝ) ^ k * t < (q : ℝ) + 1 := by
    have h1 : (2 : ℝ) ^ k * (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) =
        ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (N - k) := by
      rw [hpow]
      field_simp
    have h2 : ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (N - k) ≤ (q : ℝ) + 1 := by
      rw [div_le_iff₀ hposnk]
      have hdivR : (2 : ℝ) ^ (N - k) * (q : ℝ) + (r : ℝ) = (j : ℝ) := by
        exact_mod_cast hdiv
      have hr1 : (r : ℝ) + 1 ≤ (2 : ℝ) ^ (N - k) := by
        have : r + 1 ≤ 2 ^ (N - k) := hr
        exact_mod_cast this
      push_cast
      linarith
    exact lt_of_lt_of_le (h1 ▸ mul_lt_mul_of_pos_left ht.2 hposk) h2
  have hfl : ⌊(2 : ℝ) ^ k * t⌋₊ = q := (Nat.floor_eq_iff ht0).mpr ⟨hlo, hhi⟩
  rw [hfl]

lemma digitVec_eq_decodeBits {N j : ℕ} {t : ℝ} (ht : t ∈ dyadicIco N j) :
    digitVec N t = decodeBits N j := by
  funext i
  unfold digitVec decodeBits bitOf
  have hdig := digit_eq_of_mem_dyadicIco (N := N) (j := j) (k := i.val + 1)
    (by omega) (by omega) ht
  have hsub : N - (i.val + 1) = N - 1 - i.val := by omega
  rw [hdig, hsub]

lemma Ioo_subset_biUnion_dyadicIco (N : ℕ) :
    Set.Ioo (0 : ℝ) 1 ⊆ ⋃ j ∈ Finset.range (2 ^ N), dyadicIco N j := by
  intro t ht
  have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have h0 : 0 ≤ (2 : ℝ) ^ N * t := mul_nonneg hpos.le ht.1.le
  set j : ℕ := ⌊(2 : ℝ) ^ N * t⌋₊
  have hj_lt : j < 2 ^ N := by
    rw [Nat.floor_lt h0]
    calc
      (2 : ℝ) ^ N * t < (2 : ℝ) ^ N * 1 := mul_lt_mul_of_pos_left ht.2 hpos
      _ = ((2 ^ N : ℕ) : ℝ) := by simp
  refine Set.mem_biUnion (Finset.mem_range.mpr hj_lt) ?_
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ hpos]
    calc
      (j : ℝ) ≤ (2 : ℝ) ^ N * t := Nat.floor_le h0
      _ = t * (2 : ℝ) ^ N := mul_comm _ _
  · rw [lt_div_iff₀ hpos]
    calc
      t * (2 : ℝ) ^ N = (2 : ℝ) ^ N * t := mul_comm _ _
      _ < (j : ℝ) + 1 := Nat.lt_floor_add_one ((2 : ℝ) ^ N * t)
      _ = ((j + 1 : ℕ) : ℝ) := by push_cast; rfl

lemma pairwiseDisjoint_dyadicIco (N : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.range (2 ^ N)) : Set ℕ) (dyadicIco N) := by
  intro j₁ _ j₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro t ht₁ ht₂
  have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : ((j₁ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N ≤ (j₂ : ℝ) / (2 : ℝ) ^ N := by
      gcongr
      exact_mod_cast hlt
    linarith [ht₁.2, ht₂.1]
  · have hle : ((j₂ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N ≤ (j₁ : ℝ) / (2 : ℝ) ^ N := by
      gcongr
      exact_mod_cast hgt
    linarith [ht₂.2, ht₁.1]

lemma mu_dyadicIco (N j : ℕ) (hj : j < 2 ^ N) :
    μ (dyadicIco N j) = ENNReal.ofReal (1 / (2 : ℝ) ^ N) := by
  rw [Measure.restrict_apply' measurableSet_Ioo]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hj0 : (0 : ℝ) ≤ (j : ℝ) / (2 : ℝ) ^ N := by positivity
  have hj1 : ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N ≤ 1 := by
    rw [div_le_one hpos]
    have : j + 1 ≤ 2 ^ N := hj
    exact_mod_cast this
  have hsub1 : Set.Ioo ((j : ℝ) / (2 : ℝ) ^ N) (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) ⊆
      dyadicIco N j ∩ Set.Ioo 0 1 := by
    intro x hx
    exact ⟨⟨hx.1.le, hx.2⟩, ⟨hj0.trans_lt hx.1, hx.2.trans_le hj1⟩⟩
  have hsub2 : dyadicIco N j ∩ Set.Ioo 0 1 ⊆ dyadicIco N j := Set.inter_subset_left
  have hdiff : ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N - (j : ℝ) / (2 : ℝ) ^ N = 1 / (2 : ℝ) ^ N := by
    push_cast
    ring
  apply le_antisymm
  · calc
      volume (dyadicIco N j ∩ Set.Ioo 0 1) ≤ volume (dyadicIco N j) := measure_mono hsub2
      _ = ENNReal.ofReal (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N - (j : ℝ) / (2 : ℝ) ^ N) :=
        Real.volume_Ico
      _ = ENNReal.ofReal (1 / (2 : ℝ) ^ N) := by rw [hdiff]
  · calc
      ENNReal.ofReal (1 / (2 : ℝ) ^ N)
          = ENNReal.ofReal (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N - (j : ℝ) / (2 : ℝ) ^ N) := by
            rw [hdiff]
      _ = volume (Set.Ioo ((j : ℝ) / (2 : ℝ) ^ N) (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N)) :=
            Real.volume_Ioo.symm
      _ ≤ volume (dyadicIco N j ∩ Set.Ioo 0 1) := measure_mono hsub1

lemma decodeBits_bijective (N : ℕ) :
    ∀ ω : Fin N → Bool, ∃! j : ℕ, j < 2 ^ N ∧ decodeBits N j = ω := by
  induction N with
  | zero =>
    intro ω
    refine ⟨0, ⟨by norm_num, ?_⟩, ?_⟩
    · funext i; exact Fin.elim0 i
    · rintro j ⟨hj, _⟩; omega
  | succ N ih =>
    intro ω
    let ω' : Fin N → Bool := fun i => ω ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let b : Bool := ω ⟨N, Nat.lt_succ_self N⟩
    rcases ih ω' with ⟨q, ⟨hq_lt, hq_eq⟩, hq_uniq⟩
    have hstep_init : ∀ j : ℕ, ∀ i : Fin N,
        decodeBits (N + 1) j ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = decodeBits N (j / 2) i := by
      intro j i
      unfold decodeBits
      have hsub : N + 1 - 1 - i.val = (N - 1 - i.val) + 1 := by omega
      rw [hsub, pow_succ', ← Nat.div_div_eq_div_mul]
    have hstep_last : ∀ j : ℕ,
        decodeBits (N + 1) j ⟨N, Nat.lt_succ_self N⟩ = decide (j % 2 = 1) := by
      intro j
      unfold decodeBits
      simp
    refine ⟨2 * q + if b then 1 else 0, ⟨?_, ?_⟩, ?_⟩
    · cases b <;> simp <;> omega
    · funext i
      by_cases hi : i.val < N
      · have hcast : i = ⟨i.val, Nat.lt_succ_of_lt hi⟩ := rfl
        rw [hcast, hstep_init _ ⟨i.val, hi⟩]
        have hdiv : (2 * q + if b then 1 else 0) / 2 = q := by cases b <;> (simp; try omega)
        rw [hdiv]
        exact congrFun hq_eq ⟨i.val, hi⟩
      · have hiN : i = ⟨N, Nat.lt_succ_self N⟩ := by ext; dsimp; omega
        rw [hiN, hstep_last]
        cases hb : b <;> simp [b] at hb ⊢ <;> omega
    · rintro j ⟨hj_lt, hj_eq⟩
      have hq' : j / 2 < 2 ^ N ∧ decodeBits N (j / 2) = ω' := by
        refine ⟨by omega, ?_⟩
        funext i
        rw [← hstep_init j i, hj_eq]
      have hdiv : j / 2 = q := hq_uniq (j / 2) hq'
      have hmod : decide (j % 2 = 1) = b := by
        rw [← hstep_last j, hj_eq]
      cases hb : b
      · rw [hb] at hmod
        have : j % 2 ≠ 1 := by simpa using hmod
        simp; omega
      · rw [hb] at hmod
        have : j % 2 = 1 := by simpa using hmod
        simp; omega

/-- Exact measure of a cylinder event depending on the first `N` binary digits. -/
lemma mu_cylinder (N : ℕ) (P : (Fin N → Bool) → Prop) [DecidablePred P] :
    μ {t : ℝ | P (digitVec N t)} =
      ENNReal.ofReal (((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ N) := by
  let S : Finset ℕ := (Finset.range (2 ^ N)).filter fun j => P (decodeBits N j)
  have hset :
      {t : ℝ | P (digitVec N t)} ∩ Set.Ioo 0 1 = (⋃ j ∈ S, dyadicIco N j) ∩ Set.Ioo 0 1 := by
    ext t
    constructor
    · rintro ⟨htP, ht01⟩
      have hmem := Ioo_subset_biUnion_dyadicIco N ht01
      simp only [Set.mem_iUnion, exists_prop] at hmem
      rcases hmem with ⟨j, hjr, htI⟩
      have hdv := digitVec_eq_decodeBits htI
      refine ⟨?_, ht01⟩
      simp only [Set.mem_iUnion, exists_prop]
      exact ⟨j, Finset.mem_filter.mpr ⟨hjr, hdv ▸ htP⟩, htI⟩
    · rintro ⟨htU, ht01⟩
      simp only [Set.mem_iUnion, exists_prop] at htU
      rcases htU with ⟨j, hjS, htI⟩
      have hjP : P (decodeBits N j) := (Finset.mem_filter.mp hjS).2
      have hdv := digitVec_eq_decodeBits htI
      refine ⟨?_, ht01⟩
      show P (digitVec N t)
      rwa [hdv]
  have hmu_eq : μ {t : ℝ | P (digitVec N t)} = μ (⋃ j ∈ S, dyadicIco N j) := by
    rw [Measure.restrict_apply' measurableSet_Ioo, Measure.restrict_apply' measurableSet_Ioo, hset]
  rw [hmu_eq]
  have hdisj : Set.PairwiseDisjoint (↑S : Set ℕ) (dyadicIco N) :=
    (pairwiseDisjoint_dyadicIco N).subset (by intro j hj; exact (Finset.mem_filter.mp hj).1)
  rw [measure_biUnion_finset hdisj (fun j _ => measurableSet_Ico)]
  have hsum :
      ∑ j ∈ S, μ (dyadicIco N j) = ENNReal.ofReal ((S.card : ℝ) / (2 : ℝ) ^ N) := by
    have hterm : ∀ j ∈ S, μ (dyadicIco N j) = ENNReal.ofReal (1 / (2 : ℝ) ^ N) := by
      intro j hj
      exact mu_dyadicIco N j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_one_div]
  rw [hsum]
  have hcard : S.card = (Finset.univ.filter P).card := by
    refine Finset.card_bij (fun j _ => decodeBits N j) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
      rcases decodeBits_bijective N (decodeBits N j₁) with ⟨j₀, _, huniq⟩
      exact (huniq j₁ ⟨h1, rfl⟩).trans (huniq j₂ ⟨h2, heq.symm⟩).symm
    · intro ω hω
      rcases decodeBits_bijective N ω with ⟨j, ⟨hjlt, hjeq⟩, _⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjlt, hjeq.symm ▸ (Finset.mem_filter.mp hω).2⟩, hjeq⟩
  rw [hcard]

/-- Equivalence splitting `Fin M₂ → Bool` into prefix `Fin M₁ → Bool` and suffix `Fin (M₂ - M₁) → Bool`. -/
def splitFunPrefix {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    (Fin M₂ → Bool) ≃ (Fin M₁ → Bool) × (Fin (M₂ - M₁) → Bool) where
  toFun ω := (fun i => ω ⟨i.val, by omega⟩, fun j => ω ⟨M₁ + j.val, by omega⟩)
  invFun p i :=
    if hi : i.val < M₁ then p.1 ⟨i.val, hi⟩ else p.2 ⟨i.val - M₁, by omega⟩
  left_inv ω := by
    funext i
    by_cases hi : i.val < M₁
    · simp [hi]
    · simp only [hi, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨u, v⟩
    ext i
    · simp [i.isLt]
    · have hnot : ¬ (M₁ + i.val < M₁) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1; ext; dsimp; omega

/-- Equivalence splitting `Fin (2 * d) → Bool` into even-indexed and odd-indexed coordinates. -/
def splitEvenOdd (d : ℕ) : (Fin (2 * d) → Bool) ≃ (Fin d → Bool) × (Fin d → Bool) where
  toFun ω := (fun i => ω ⟨2 * i.val, by omega⟩, fun i => ω ⟨2 * i.val + 1, by omega⟩)
  invFun p i :=
    if i.val % 2 = 0 then p.1 ⟨i.val / 2, by omega⟩ else p.2 ⟨i.val / 2, by omega⟩
  left_inv ω := by
    funext i
    by_cases h : i.val % 2 = 0
    · simp only [h, ↓reduceIte]; congr 1; ext; dsimp; omega
    · simp only [h, ↓reduceIte]; congr 1; ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨u, v⟩
    ext i
    · have h1 : (2 * i.val) % 2 = 0 := by omega
      simp only [h1, ↓reduceIte]; congr 1; ext; dsimp; omega
    · have h2 : ¬ ((2 * i.val + 1) % 2 = 0) := by omega
      simp only [h2, ↓reduceIte]; congr 1; ext; dsimp; omega

lemma card_filter_congr_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ a, P a ↔ Q (e a)) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  refine Finset.card_bij (fun a _ => e a) ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h a).mp (Finset.mem_filter.mp ha).2⟩
  · intro a₁ _ a₂ _ heq
    exact e.injective heq
  · intro b hb
    refine ⟨e.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply b⟩
    exact (h (e.symm b)).mpr (by simpa using (Finset.mem_filter.mp hb).2)

lemma card_filter_prod {α β : Type*} [Fintype α] [Fintype β]
    (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q]
    [DecidablePred fun p : α × β => P p.1 ∧ Q p.2] :
    (Finset.univ.filter fun p : α × β => P p.1 ∧ Q p.2).card =
      (Finset.univ.filter P).card * (Finset.univ.filter Q).card := by
  have heq :
      (Finset.univ.filter fun p : α × β => P p.1 ∧ Q p.2) =
        (Finset.univ.filter P) ×ˢ (Finset.univ.filter Q) := by
    ext ⟨a, b⟩
    simp
  rw [heq, Finset.card_product]

lemma card_filter_not {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] [DecidablePred fun a : α => ¬ P a] :
    (Finset.univ.filter fun a : α => ¬ P a).card + (Finset.univ.filter P).card = Fintype.card α := by
  rw [← Finset.card_union_of_disjoint]
  · convert Finset.card_univ
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (em (P a)).symm
  · rw [Finset.disjoint_left]
    intro a ha hb
    exact (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

/-- 2nd Borel–Cantelli lemma for events depending on disjoint consecutive blocks of binary digits. -/
lemma ae_frequently_of_block_indep
    (N : ℕ → ℕ) (hN : Monotone N)
    (P : ∀ m : ℕ, (Fin (N (m + 1) - N m) → Bool) → Prop)
    [∀ m, DecidablePred (P m)]
    (hdiv : ∀ a : ℕ,
      Tendsto (fun K : ℕ =>
        ∑ m ∈ Finset.Ico a (a + K),
          ((Finset.univ.filter (P m)).card : ℝ) / (2 : ℝ) ^ (N (m + 1) - N m))
      atTop atTop) :
    ∀ᵐ t ∂μ, ∃ᶠ m : ℕ in atTop,
      P m (fun i : Fin (N (m + 1) - N m) => bitOf t (N m + i.val + 1)) := by
  let Ev : ℕ → Set ℝ := fun m =>
    {t : ℝ | P m (fun i : Fin (N (m + 1) - N m) => bitOf t (N m + i.val + 1))}
  let prob : ℕ → ℝ := fun m =>
    ((Finset.univ.filter (P m)).card : ℝ) / (2 : ℝ) ^ (N (m + 1) - N m)
  have hprob_bounds : ∀ m, 0 ≤ prob m ∧ prob m ≤ 1 := by
    intro m
    refine ⟨by positivity, ?_⟩
    dsimp [prob]
    rw [div_le_one (by positivity)]
    have hc : (Finset.univ.filter (P m)).card ≤ Fintype.card (Fin (N (m + 1) - N m) → Bool) :=
      Finset.card_le_univ _
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using (Nat.cast_le (α := ℝ)).mpr hc
  have hfinite : ∀ a K : ℕ,
      μ (⋂ m ∈ Finset.Ico a (a + K), (Ev m)ᶜ) =
        ENNReal.ofReal (∏ m ∈ Finset.Ico a (a + K), (1 - prob m)) := by
    intro a K
    let Q : ∀ K : ℕ, (Fin (N (a + K)) → Bool) → Prop := fun K ω =>
      ∀ m (hm : m ∈ Finset.Ico a (a + K)),
        ¬ P m (fun i : Fin (N (m + 1) - N m) =>
          ω ⟨N m + i.val, by
            have hm1 : m + 1 ≤ a + K := (Finset.mem_Ico.mp hm).2
            have hle : N (m + 1) ≤ N (a + K) := hN hm1
            omega⟩)
    have hset :
        (⋂ m ∈ Finset.Ico a (a + K), (Ev m)ᶜ) = {t : ℝ | Q K (digitVec (N (a + K)) t)} := by
      ext t
      simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq, Ev, Q, digitVec]
    rw [hset, mu_cylinder (N (a + K)) (Q K)]
    congr 1
    clear hset
    induction K with
    | zero =>
      have htrue : Finset.univ.filter (Q 0) = Finset.univ := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Q]
        intro m hm
        rw [Finset.mem_Ico] at hm
        omega
      rw [htrue, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      simp only [Nat.add_zero, Finset.Ico_self, Finset.prod_empty]
      push_cast
      exact div_self (by positivity)
    | succ K ih =>
      have hle : N (a + K) ≤ N (a + K + 1) := hN (Nat.le_succ _)
      let e := splitFunPrefix hle
      have hiff : ∀ ω : Fin (N (a + K + 1)) → Bool,
          Q (K + 1) ω ↔ Q K (e ω).1 ∧ ¬ P (a + K) (e ω).2 := by
        intro ω
        constructor
        · intro hω
          refine ⟨?_, ?_⟩
          · intro m hm
            have hm' : m ∈ Finset.Ico a (a + (K + 1)) := by
              rw [Finset.mem_Ico] at hm ⊢; omega
            exact hω m hm'
          · have hm' : a + K ∈ Finset.Ico a (a + (K + 1)) := by
              rw [Finset.mem_Ico]; omega
            exact hω (a + K) hm'
        · rintro ⟨h1, h2⟩ m hm
          rw [Finset.mem_Ico] at hm
          by_cases hm' : m < a + K
          · exact h1 m (Finset.mem_Ico.mpr ⟨hm.1, hm'⟩)
          · have hmeq : m = a + K := by omega
            subst hmeq
            exact h2
      have hcard := card_filter_congr_equiv e (Q (K + 1)) (fun p => Q K p.1 ∧ ¬ P (a + K) p.2) hiff
      rw [hcard, card_filter_prod (Q K) (fun v => ¬ P (a + K) v)]
      have hnot_card :
          ((Finset.univ.filter fun v : Fin (N (a + K + 1) - N (a + K)) → Bool => ¬ P (a + K) v).card : ℝ) =
            (2 : ℝ) ^ (N (a + K + 1) - N (a + K)) - ((Finset.univ.filter (P (a + K))).card : ℝ) := by
        have hc := card_filter_not (P (a + K))
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hc
        have hcR : ((Finset.univ.filter fun v => ¬ P (a + K) v).card : ℝ) +
            ((Finset.univ.filter (P (a + K))).card : ℝ) = (2 : ℝ) ^ (N (a + K + 1) - N (a + K)) := by
          exact_mod_cast hc
        linarith
      have hpow : (2 : ℝ) ^ N (a + K + 1) =
          (2 : ℝ) ^ N (a + K) * (2 : ℝ) ^ (N (a + K + 1) - N (a + K)) := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      have hico : Finset.Ico a (a + (K + 1)) = insert (a + K) (Finset.Ico a (a + K)) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotmem : a + K ∉ Finset.Ico a (a + K) := by simp
      rw [hico, Finset.prod_insert hnotmem, mul_comm (1 - prob (a + K)), ← ih]
      push_cast
      rw [hnot_card, show a + (K + 1) = a + K + 1 by omega, hpow]
      dsimp [prob]
      have hpos1 : (0 : ℝ) < (2 : ℝ) ^ N (a + K) := by positivity
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (N (a + K + 1) - N (a + K)) := by positivity
      field_simp
  have hnull : ∀ a : ℕ, μ (⋂ m : ℕ, ⋂ (_ : a ≤ m), (Ev m)ᶜ) = 0 := by
    intro a
    have hle_exp : ∀ K : ℕ,
        μ (⋂ m : ℕ, ⋂ (_ : a ≤ m), (Ev m)ᶜ) ≤
          ENNReal.ofReal (Real.exp (- ∑ m ∈ Finset.Ico a (a + K), prob m)) := by
      intro K
      have hsub : (⋂ m : ℕ, ⋂ (_ : a ≤ m), (Ev m)ᶜ) ⊆ ⋂ m ∈ Finset.Ico a (a + K), (Ev m)ᶜ := by
        intro t ht
        simp only [Set.mem_iInter] at ht ⊢
        intro m hm
        exact ht m (Finset.mem_Ico.mp hm).1
      calc
        μ (⋂ m : ℕ, ⋂ (_ : a ≤ m), (Ev m)ᶜ)
            ≤ μ (⋂ m ∈ Finset.Ico a (a + K), (Ev m)ᶜ) := measure_mono hsub
        _ = ENNReal.ofReal (∏ m ∈ Finset.Ico a (a + K), (1 - prob m)) := hfinite a K
        _ ≤ ENNReal.ofReal (Real.exp (- ∑ m ∈ Finset.Ico a (a + K), prob m)) := by
            apply ENNReal.ofReal_le_ofReal
            rw [← Finset.sum_neg_distrib, Real.exp_sum]
            refine Finset.prod_le_prod (fun m _ => by linarith [(hprob_bounds m).2]) (fun m _ => ?_)
            linarith [Real.add_one_le_exp (-prob m)]
    have htend :
        Tendsto (fun K : ℕ => ENNReal.ofReal (Real.exp (- ∑ m ∈ Finset.Ico a (a + K), prob m)))
          atTop (𝓝 0) := by
      have h1 : Tendsto (fun K : ℕ => - ∑ m ∈ Finset.Ico a (a + K), prob m) atTop atBot :=
        Filter.tendsto_neg_atTop_atBot.comp (hdiv a)
      have h2 : Tendsto (fun K : ℕ => Real.exp (- ∑ m ∈ Finset.Ico a (a + K), prob m))
          atTop (𝓝 0) := Real.tendsto_exp_atBot.comp h1
      simpa [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h2
    have hle0 : μ (⋂ m : ℕ, ⋂ (_ : a ≤ m), (Ev m)ᶜ) ≤ 0 :=
      ge_of_tendsto htend (Eventually.of_forall hle_exp)
    exact nonpos_iff_eq_zero.mp hle0
  have hcomp :
      {t : ℝ | ¬ ∃ᶠ m : ℕ in atTop, t ∈ Ev m} = ⋃ a : ℕ, ⋂ m : ℕ, ⋂ (_ : a ≤ m), (Ev m)ᶜ := by
    ext t
    simp [Filter.frequently_atTop]
  rw [MeasureTheory.ae_iff]
  change μ {t : ℝ | ¬ ∃ᶠ m : ℕ in atTop, t ∈ Ev m} = 0
  rw [hcomp]
  exact measure_iUnion_null hnull

/-! ### Section 3: Part 1 — Chung's upper bound -/

/-- Abel summation identity on `Finset.Icc 1 (m + 1)`. -/
lemma abel_sum_identity (a : ℕ → ℝ) (y : ℝ) :
    ∀ m : ℕ,
      ∑ k ∈ Finset.Icc 1 (m + 1), a k * y ^ k =
        (∑ j ∈ Finset.Icc 1 (m + 1), a j) * y ^ (m + 1) +
        ∑ k ∈ Finset.Icc 1 m, (∑ j ∈ Finset.Icc 1 k, a j) * (y ^ k - y ^ (k + 1)) := by
  intro m
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hIcc1 : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : m + 2 ∉ Finset.Icc 1 (m + 1) := by simp
    have hIcc2 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot2 : m + 1 ∉ Finset.Icc 1 m := by simp
    have hlast :
        ∑ k ∈ Finset.Icc 1 (m + 1), (∑ j ∈ Finset.Icc 1 k, a j) * (y ^ k - y ^ (k + 1)) =
          (∑ j ∈ Finset.Icc 1 (m + 1), a j) * (y ^ (m + 1) - y ^ (m + 2)) +
          ∑ k ∈ Finset.Icc 1 m, (∑ j ∈ Finset.Icc 1 k, a j) * (y ^ k - y ^ (k + 1)) := by
      nth_rw 1 [hIcc2]
      rw [Finset.sum_insert hnot2]
    rw [hIcc1, Finset.sum_insert hnot1, ih, Finset.sum_insert hnot1, hlast]
    ring

/-- Telescoping sum of powers `y^(m+1) + ∑_{1 ≤ k ≤ m} (y^k - y^(k+1)) = y`. -/
lemma telescope_pow_sum (y : ℝ) :
    ∀ m : ℕ, y ^ (m + 1) + ∑ k ∈ Finset.Icc 1 m, (y ^ k - y ^ (k + 1)) = y := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnot]
    linarith

/-- Summation-by-parts bound for `y ∈ [0, 1]`. -/
lemma abel_sum_bound (a : ℕ → ℝ) (n : ℕ) {y B : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hB : 0 ≤ B)
    (hA : ∀ k ∈ Finset.Icc 1 n, |∑ j ∈ Finset.Icc 1 k, a j| ≤ B) :
    |∑ k ∈ Finset.Icc 1 n, a k * y ^ k| ≤ B := by
  cases n with
  | zero =>
    simp [hB]
  | succ m =>
    rw [abel_sum_identity a y m]
    have h1 : |(∑ j ∈ Finset.Icc 1 (m + 1), a j) * y ^ (m + 1)| ≤ B * y ^ (m + 1) := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hy0 _)]
      exact mul_le_mul_of_nonneg_right (hA (m + 1) (by simp)) (pow_nonneg hy0 _)
    have h2 :
        |∑ k ∈ Finset.Icc 1 m, (∑ j ∈ Finset.Icc 1 k, a j) * (y ^ k - y ^ (k + 1))| ≤
          ∑ k ∈ Finset.Icc 1 m, B * (y ^ k - y ^ (k + 1)) := by
      calc
        |∑ k ∈ Finset.Icc 1 m, (∑ j ∈ Finset.Icc 1 k, a j) * (y ^ k - y ^ (k + 1))|
            ≤ ∑ k ∈ Finset.Icc 1 m, |(∑ j ∈ Finset.Icc 1 k, a j) * (y ^ k - y ^ (k + 1))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 m, B * (y ^ k - y ^ (k + 1)) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hdiff : 0 ≤ y ^ k - y ^ (k + 1) := by
                have : y ^ k - y ^ (k + 1) = y ^ k * (1 - y) := by ring
                rw [this]
                exact mul_nonneg (pow_nonneg hy0 _) (by linarith)
              rw [abs_mul, abs_of_nonneg hdiff]
              have hk' : k ∈ Finset.Icc 1 (m + 1) := by
                rw [Finset.mem_Icc] at hk ⊢; omega
              exact mul_le_mul_of_nonneg_right (hA k hk') hdiff
    calc
      |(∑ j ∈ Finset.Icc 1 (m + 1), a j) * y ^ (m + 1) +
          ∑ k ∈ Finset.Icc 1 m, (∑ j ∈ Finset.Icc 1 k, a j) * (y ^ k - y ^ (k + 1))|
          ≤ |(∑ j ∈ Finset.Icc 1 (m + 1), a j) * y ^ (m + 1)| +
            |∑ k ∈ Finset.Icc 1 m, (∑ j ∈ Finset.Icc 1 k, a j) * (y ^ k - y ^ (k + 1))| :=
            abs_add_le _ _
      _ ≤ B * y ^ (m + 1) + ∑ k ∈ Finset.Icc 1 m, B * (y ^ k - y ^ (k + 1)) := add_le_add h1 h2
      _ = B * (y ^ (m + 1) + ∑ k ∈ Finset.Icc 1 m, (y ^ k - y ^ (k + 1))) := by
            rw [← Finset.mul_sum, ← mul_add]
      _ = B * y := by rw [telescope_pow_sum y m]
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left hy1 hB
      _ = B := mul_one B

/-- Even-indexed partial walk `∑_{0 ≤ i < j} r_{2i + 2}`. -/
noncomputable def S_even (t : ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range j, rad (bitOf t (2 * i + 2))

/-- Odd-indexed partial walk `∑_{0 ≤ i < j} r_{2i + 1}`. -/
noncomputable def S_odd (t : ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range j, rad (bitOf t (2 * i + 1))

lemma sum_r_eq_even_add_odd (t : ℝ) :
    ∀ k : ℕ,
      ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ OMA.S_erdos_524.digit t j =
        S_even t (k / 2) + S_odd t ((k + 1) / 2) := by
  intro k
  induction k with
  | zero => simp [S_even, S_odd]
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot, ih, neg_one_pow_digit]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : (m + m + 1) / 2 = m := by omega
      have h2 : (m + m) / 2 = m := by omega
      have h3 : (m + m + 1 + 1) / 2 = m + 1 := by omega
      rw [h1, h2, h3]
      simp only [S_odd, Finset.sum_range_succ]
      have hidx : 2 * m + 1 = m + m + 1 := by omega
      rw [hidx]; ring
    · have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      have h2 : (2 * m + 1) / 2 = m := by omega
      have h3 : (2 * m + 1 + 1 + 1) / 2 = m + 1 := by omega
      have h4 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      rw [h1, h2, h3]
      simp only [S_even, Finset.sum_range_succ]
      have hidx : 2 * m + 2 = 2 * m + 1 + 1 := by omega
      rw [hidx]; ring

lemma sum_alt_r_eq_even_sub_odd (t : ℝ) :
    ∀ k : ℕ,
      ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ j * (-1 : ℝ) ^ OMA.S_erdos_524.digit t j =
        S_even t (k / 2) - S_odd t ((k + 1) / 2) := by
  intro k
  induction k with
  | zero => simp [S_even, S_odd]
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot, ih, neg_one_pow_digit]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : (m + m + 1) / 2 = m := by omega
      have h2 : (m + m) / 2 = m := by omega
      have h3 : (m + m + 1 + 1) / 2 = m + 1 := by omega
      have hpow : (-1 : ℝ) ^ (m + m + 1) = -1 := by
        rw [show m + m + 1 = 2 * m + 1 by omega, pow_succ, pow_mul,
          show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul]
      rw [h1, h2, h3, hpow]
      simp only [S_odd, Finset.sum_range_succ]
      have hidx : 2 * m + 1 = m + m + 1 := by omega
      rw [hidx]; ring
    · have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      have h2 : (2 * m + 1) / 2 = m := by omega
      have h3 : (2 * m + 1 + 1 + 1) / 2 = m + 1 := by omega
      have hpow : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by
        rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul,
          show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow]
      rw [h1, h2, h3, hpow]
      simp only [S_even, Finset.sum_range_succ]
      have hidx : 2 * m + 2 = 2 * m + 1 + 1 := by omega
      rw [hidx]; ring

lemma M_two_mul_le_of_even_odd {L : ℕ} {t B : ℝ} (hB : 0 ≤ B)
    (heven : ∀ j ≤ L, |S_even t j| ≤ B)
    (hodd : ∀ j ≤ L, |S_odd t j| ≤ B) :
    OMA.S_erdos_524.M (2 * L) t ≤ 2 * B := by
  refine M_le_of_forall (by linarith) fun x hx => ?_
  by_cases hx0 : 0 ≤ x
  · refine abel_sum_bound (fun k => (-1 : ℝ) ^ OMA.S_erdos_524.digit t k) (2 * L) hx0 hx.2
      (by linarith) fun k hk => ?_
    rw [sum_r_eq_even_add_odd]
    have hkL : k ≤ 2 * L := (Finset.mem_Icc.mp hk).2
    calc
      |S_even t (k / 2) + S_odd t ((k + 1) / 2)|
          ≤ |S_even t (k / 2)| + |S_odd t ((k + 1) / 2)| := abs_add_le _ _
      _ ≤ B + B := add_le_add (heven _ (by omega)) (hodd _ (by omega))
      _ = 2 * B := by ring
  · have hy0 : 0 ≤ -x := by linarith
    have hy1 : -x ≤ 1 := by linarith [hx.1]
    have hpoly : poly (2 * L) t x =
        ∑ k ∈ Finset.Icc 1 (2 * L),
          ((-1 : ℝ) ^ k * (-1 : ℝ) ^ OMA.S_erdos_524.digit t k) * (-x) ^ k := by
      unfold poly
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [neg_eq_neg_one_mul x, mul_pow]
      have hsq : ((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k) = 1 := by
        rw [← mul_pow, show (-1 : ℝ) * (-1 : ℝ) = 1 by norm_num, one_pow]
      calc
        (-1 : ℝ) ^ OMA.S_erdos_524.digit t k * x ^ k
            = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * ((-1 : ℝ) ^ OMA.S_erdos_524.digit t k * x ^ k) := by
              rw [hsq, one_mul]
        _ = (-1 : ℝ) ^ k * (-1 : ℝ) ^ OMA.S_erdos_524.digit t k * ((-1 : ℝ) ^ k * x ^ k) := by
              ring
    rw [hpoly]
    refine abel_sum_bound (fun k => (-1 : ℝ) ^ k * (-1 : ℝ) ^ OMA.S_erdos_524.digit t k)
      (2 * L) hy0 hy1 (by linarith) fun k hk => ?_
    rw [sum_alt_r_eq_even_sub_odd]
    have hkL : k ≤ 2 * L := (Finset.mem_Icc.mp hk).2
    calc
      |S_even t (k / 2) - S_odd t ((k + 1) / 2)|
          ≤ |S_even t (k / 2)| + |S_odd t ((k + 1) / 2)| := abs_sub _ _
      _ ≤ B + B := add_le_add (heven _ (by omega)) (hodd _ (by omega))
      _ = 2 * B := by ring

/-- Partial sum of the first `k` steps of a finite binary walk `ω : Fin d → Bool`. -/
def walk {d : ℕ} (ω : Fin d → Bool) (k : ℕ) : ℝ :=
  ∑ i : Fin d, if i.val < k then rad (ω i) else 0

lemma walk_zero {d : ℕ} (ω : Fin d → Bool) : walk ω 0 = 0 := by
  simp [walk]

lemma walk_all {d : ℕ} (ω : Fin d → Bool) : walk ω d = ∑ i : Fin d, rad (ω i) := by
  simp [walk]

lemma walk_neg_bits {d : ℕ} (ω : Fin d → Bool) (k : ℕ) :
    walk (fun i => !ω i) k = -walk ω k := by
  unfold walk
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val < k
  · simp [hi, rad_not]
  · simp [hi]

lemma walk_splitFunPrefix_le {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) (ω : Fin M₂ → Bool) {k : ℕ} (hk : k ≤ M₁) :
    walk ω k = walk (splitFunPrefix h ω).1 k := by
  unfold walk
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin M₂)))
    (p := fun i : Fin M₂ => i.val < M₁) (f := fun i => if i.val < k then rad (ω i) else 0)).symm
  rw [hsplit]
  have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin M₂ => ¬ i.val < M₁),
      (if i.val < k then rad (ω i) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have : ¬ i.val < M₁ := (Finset.mem_filter.mp hi).2
    have hnk : ¬ i.val < k := by omega
    simp [hnk]
  rw [h2, add_zero]
  refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a _ b _ hab; exact Fin.ext (by simpa [Fin.ext_iff] using hab)
  · intro j _
    exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
  · intro i _; rfl

lemma walk_splitFunPrefix_ge {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) (ω : Fin M₂ → Bool) {k : ℕ} (hk : M₁ ≤ k) :
    walk ω k = walk (splitFunPrefix h ω).1 M₁ + walk (splitFunPrefix h ω).2 (k - M₁) := by
  unfold walk
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin M₂)))
    (p := fun i : Fin M₂ => i.val < M₁) (f := fun i => if i.val < k then rad (ω i) else 0)).symm
  rw [hsplit]
  congr 1
  · refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ hab; exact Fin.ext (by simpa [Fin.ext_iff] using hab)
    · intro j _
      exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
    · intro i hi
      have hi1 : i.val < M₁ := (Finset.mem_filter.mp hi).2
      have hi2 : i.val < k := by omega
      simp [hi1, hi2, splitFunPrefix]
  · refine Finset.sum_bij (fun i hi => ⟨i.val - M₁, by
        have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb hab
      have ha1 := (Finset.mem_filter.mp ha).2
      have hb1 := (Finset.mem_filter.mp hb).2
      have hv : a.val - M₁ = b.val - M₁ := congrArg Fin.val hab
      ext; omega
    · intro j _
      refine ⟨⟨M₁ + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      ext; dsimp; omega
    · intro i hi
      have hi1 : ¬ i.val < M₁ := (Finset.mem_filter.mp hi).2
      have hiff : i.val < k ↔ i.val - M₁ < k - M₁ := by omega
      simp only [hiff, splitFunPrefix]
      by_cases hlt : i.val - M₁ < k - M₁
      · simp only [hlt, ↓reduceIte]
        congr 2; ext; dsimp; omega
      · simp [hlt]

lemma walk_eq_sum_range {d : ℕ} (ω : Fin d → Bool) {k : ℕ} (hk : k ≤ d) :
    walk ω k = ∑ i ∈ Finset.range k, if hi : i < d then rad (ω ⟨i, hi⟩) else 0 := by
  unfold walk
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
  · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  · intro a _ b _ hab; exact Fin.ext hab
  · intro j hj
    have hj' : j < k := Finset.mem_range.mp hj
    exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, rfl⟩
  · intro i _
    simp [i.isLt]

/-- Second moment of a simple symmetric random walk of length `d`. -/
lemma sum_walk_sq (d : ℕ) :
    ∑ ω : Fin d → Bool, (walk ω d) ^ 2 = (d : ℝ) * (2 : ℝ) ^ d := by
  induction d with
  | zero =>
    simp [walk]
  | succ d ih =>
    let e : (Fin (d + 1) → Bool) ≃ (Fin d → Bool) × Bool :=
      { toFun := fun ω => (fun i => ω ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ω ⟨d, Nat.lt_succ_self d⟩)
        invFun := fun p i => if hi : i.val < d then p.1 ⟨i.val, hi⟩ else p.2
        left_inv := fun ω => by
          funext i
          by_cases hi : i.val < d
          · simp [hi]
          · have hi' : i = ⟨d, Nat.lt_succ_self d⟩ := by ext; dsimp; omega
            simp [hi']
        right_inv := fun ⟨u, b⟩ => by
          ext i
          · simp [i.isLt]
          · simp }
    have hsplit : ∀ ω : Fin (d + 1) → Bool,
        walk ω (d + 1) = walk (e ω).1 d + rad (e ω).2 := by
      intro ω
      rw [walk_all, walk_all, Fin.sum_univ_castSucc]
      rfl
    have hrew : ∑ ω : Fin (d + 1) → Bool, (walk ω (d + 1)) ^ 2 =
        ∑ p : (Fin d → Bool) × Bool, (walk p.1 d + rad p.2) ^ 2 := by
      refine Fintype.sum_equiv e _ _ fun ω => ?_
      rw [hsplit ω]
    rw [hrew, Fintype.sum_prod_type]
    have hinner : ∀ u : Fin d → Bool,
        ∑ b : Bool, (walk u d + rad b) ^ 2 = 2 * (walk u d) ^ 2 + 2 := by
      intro u
      simp [rad]
      ring
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum, ih]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

/-- Kolmogorov's maximal inequality on the finite cube `Fin d → Bool`. -/
lemma kolmogorov_max_ineq (d : ℕ) {a : ℝ} (ha : 0 < a) :
    ((Finset.univ.filter fun ω : Fin d → Bool => ∃ k ≤ d, a < |walk ω k|).card : ℝ) * a ^ 2 ≤
      (d : ℝ) * (2 : ℝ) ^ d := by
  let A : ℕ → Finset (Fin d → Bool) := fun k =>
    Finset.univ.filter fun ω => a < |walk ω k| ∧ ∀ j < k, |walk ω j| ≤ a
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 d) : Set ℕ) A := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro ω h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [h1'.1, h2'.2 k₁ hlt]
    · linarith [h2'.1, h1'.2 k₂ hgt]
  have hunion :
      (Finset.univ.filter fun ω : Fin d → Bool => ∃ k ≤ d, a < |walk ω k|) =
        (Finset.Icc 1 d).biUnion A := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc, A]
    constructor
    · rintro ⟨k, hk, hgt⟩
      have hex : ∃ m : ℕ, a < |walk ω m| := ⟨k, hgt⟩
      let m := Nat.find hex
      have hm_gt : a < |walk ω m| := Nat.find_spec hex
      have hm_le : m ≤ k := Nat.find_min' hex hgt
      have hm_pos : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, walk_zero, abs_zero] at hm_gt
        linarith
      refine ⟨m, ⟨hm_pos, hm_le.trans hk⟩, hm_gt, fun j hj => ?_⟩
      exact not_lt.mp (Nat.find_min hex hj)
    · rintro ⟨k, ⟨_, hk⟩, hgt, _⟩
      exact ⟨k, hk, hgt⟩
  have hstep : ∀ k ∈ Finset.Icc 1 d,
      ((A k).card : ℝ) * a ^ 2 ≤ ∑ ω ∈ A k, (walk ω d) ^ 2 := by
    intro k _
    let flip : (Fin d → Bool) → (Fin d → Bool) := fun ω i => if i.val < k then ω i else !ω i
    have hflip_inv : ∀ ω, flip (flip ω) = ω := by
      intro ω; funext i; by_cases hi : i.val < k <;> simp [flip, hi]
    have hflip_walk_le : ∀ ω, ∀ j ≤ k, walk (flip ω) j = walk ω j := by
      intro ω j hj
      unfold walk
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hij : i.val < j
      · have hik : i.val < k := by omega
        simp [flip, hij, hik]
      · simp [hij]
    have hflip_mem : ∀ ω, ω ∈ A k → flip ω ∈ A k := by
      intro ω hω
      have hω' := (Finset.mem_filter.mp hω).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [hflip_walk_le ω k le_rfl]; exact hω'.1
      · intro j hj; rw [hflip_walk_le ω j hj.le]; exact hω'.2 j hj
    have hflip_tail : ∀ ω, walk (flip ω) d - walk (flip ω) k = -(walk ω d - walk ω k) := by
      intro ω
      have hdiff : ∀ u : Fin d → Bool,
          walk u d - walk u k = ∑ i : Fin d, if i.val < k then (0 : ℝ) else rad (u i) := by
        intro u
        rw [walk_all, walk, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i.val < k <;> simp [hi]
      rw [hdiff (flip ω), hdiff ω, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.val < k
      · simp [hi]
      · simp [flip, hi, rad_not]
    have hcross : ∑ ω ∈ A k, walk ω k * (walk ω d - walk ω k) = 0 := by
      have hsym : ∑ ω ∈ A k, walk ω k * (walk ω d - walk ω k) =
          ∑ ω ∈ A k, walk (flip ω) k * (walk (flip ω) d - walk (flip ω) k) := by
        refine Finset.sum_bij (fun ω _ => flip ω) (fun ω hω => hflip_mem ω hω) ?_ ?_ (fun ω _ => by rw [hflip_inv])
        · intro ω₁ _ ω₂ _ h
          have := congrArg flip h
          simpa [hflip_inv] using this
        · intro ω hω
          exact ⟨flip ω, hflip_mem ω hω, hflip_inv ω⟩
      have hneg : ∑ ω ∈ A k, walk (flip ω) k * (walk (flip ω) d - walk (flip ω) k) =
          -(∑ ω ∈ A k, walk ω k * (walk ω d - walk ω k)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [hflip_tail ω, hflip_walk_le ω k le_rfl]
        ring
      linarith
    have hexpand : ∀ ω ∈ A k,
        a ^ 2 + 2 * (walk ω k * (walk ω d - walk ω k)) ≤ (walk ω d) ^ 2 := by
      intro ω hω
      have hgt : a < |walk ω k| := (Finset.mem_filter.mp hω).2.1
      have hsq : a ^ 2 ≤ (walk ω k) ^ 2 := by
        have := mul_self_le_mul_self ha.le hgt.le
        simpa [sq, sq_abs] using this
      nlinarith [sq_nonneg (walk ω d - walk ω k)]
    calc
      ((A k).card : ℝ) * a ^ 2
          = ∑ _ω ∈ A k, a ^ 2 := by simp
      _ = ∑ ω ∈ A k, (a ^ 2 + 2 * (walk ω k * (walk ω d - walk ω k))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero]
      _ ≤ ∑ ω ∈ A k, (walk ω d) ^ 2 := Finset.sum_le_sum hexpand
  calc
    ((Finset.univ.filter fun ω : Fin d → Bool => ∃ k ≤ d, a < |walk ω k|).card : ℝ) * a ^ 2
        = (((Finset.Icc 1 d).biUnion A).card : ℝ) * a ^ 2 := by rw [hunion]
    _ = (∑ k ∈ Finset.Icc 1 d, ((A k).card : ℝ)) * a ^ 2 := by
          rw [Finset.card_biUnion hdisj]; push_cast; rfl
    _ = ∑ k ∈ Finset.Icc 1 d, ((A k).card : ℝ) * a ^ 2 := Finset.sum_mul _ _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 d, ∑ ω ∈ A k, (walk ω d) ^ 2 := Finset.sum_le_sum hstep
    _ = ∑ ω ∈ (Finset.Icc 1 d).biUnion A, (walk ω d) ^ 2 := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ ω : Fin d → Bool, (walk ω d) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg (fun ω => sq_nonneg _)
    _ = (d : ℝ) * (2 : ℝ) ^ d := sum_walk_sq d

/-- One-block good-transition count: for `R ≥ 2` and `T = ⌊R^2 / 2⌋₊`, at least `1/4` of walks
stay inside `[-R, R]` and end with chosen sign (`≤ 0` or `≥ 0`). -/
lemma one_block_good {R : ℝ} (hR : 2 ≤ R) (s : ℝ) :
    let T := ⌊R ^ 2 / 2⌋₊
    2 ^ T ≤ 4 * (Finset.univ.filter fun ω : Fin T → Bool =>
      (∀ k ≤ T, |walk ω k| ≤ R) ∧ (if 0 ≤ s then walk ω T ≤ 0 else 0 ≤ walk ω T)).card := by
  intro T
  have hRpos : 0 < R := by linarith
  have hT_le : (T : ℝ) ≤ R ^ 2 / 2 := Nat.floor_le (by positivity)
  have hkol := kolmogorov_max_ineq T hRpos
  have hbad_le :
      ((Finset.univ.filter fun ω : Fin T → Bool => ∃ k ≤ T, R < |walk ω k|).card : ℝ) ≤
        (2 : ℝ) ^ T / 2 := by
    have hR2 : 0 < R ^ 2 := by positivity
    have h1 : ((Finset.univ.filter fun ω : Fin T → Bool => ∃ k ≤ T, R < |walk ω k|).card : ℝ) * R ^ 2 ≤
        (R ^ 2 / 2) * (2 : ℝ) ^ T := hkol.trans (mul_le_mul_of_nonneg_right hT_le (by positivity))
    nlinarith
  let good : Finset (Fin T → Bool) := Finset.univ.filter fun ω => ∀ k ≤ T, |walk ω k| ≤ R
  let bad : Finset (Fin T → Bool) := Finset.univ.filter fun ω => ∃ k ≤ T, R < |walk ω k|
  have hgb : good.card + bad.card = 2 ^ T := by
    have hnot : bad = Finset.univ.filter fun ω : Fin T → Bool => ¬ (∀ k ≤ T, |walk ω k| ≤ R) := by
      ext ω; simp [bad]
    dsimp only [good]
    rw [hnot, add_comm, card_filter_not (fun ω : Fin T → Bool => ∀ k ≤ T, |walk ω k| ≤ R),
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hgood_ge : (2 : ℝ) ^ T ≤ 2 * (good.card : ℝ) := by
    have hgbR : (good.card : ℝ) + (bad.card : ℝ) = (2 : ℝ) ^ T := by exact_mod_cast hgb
    linarith
  let goodNeg : Finset (Fin T → Bool) :=
    Finset.univ.filter fun ω => (∀ k ≤ T, |walk ω k| ≤ R) ∧ walk ω T ≤ 0
  let goodPos : Finset (Fin T → Bool) :=
    Finset.univ.filter fun ω => (∀ k ≤ T, |walk ω k| ≤ R) ∧ 0 ≤ walk ω T
  have hsym : goodNeg.card = goodPos.card := by
    refine Finset.card_bij (fun ω _ => fun i => !ω i) ?_ ?_ ?_
    · intro ω hω
      have hω' := (Finset.mem_filter.mp hω).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk => ?_, ?_⟩
      · rw [walk_neg_bits, abs_neg]; exact hω'.1 k hk
      · rw [walk_neg_bits]; linarith [hω'.2]
    · intro ω₁ _ ω₂ _ h
      funext i
      have hi := congrFun h i
      cases h1 : ω₁ i <;> cases h2 : ω₂ i <;> simp [h1, h2] at hi ⊢
    · intro ω hω
      have hω' := (Finset.mem_filter.mp hω).2
      refine ⟨fun i => !ω i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk => ?_, ?_⟩, ?_⟩
      · rw [walk_neg_bits, abs_neg]; exact hω'.1 k hk
      · rw [walk_neg_bits]; linarith [hω'.2]
      · funext i; simp
  have hcov : good ⊆ goodNeg ∪ goodPos := by
    intro ω hω
    have hω' := (Finset.mem_filter.mp hω).2
    rw [Finset.mem_union]
    by_cases h0 : walk ω T ≤ 0
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω', h0⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω', le_of_not_ge h0⟩)
  have hle_sum : good.card ≤ goodNeg.card + goodPos.card :=
    (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  have hgoal_real : (2 : ℝ) ^ T ≤ 4 * ((if 0 ≤ s then goodNeg.card else goodPos.card) : ℝ) := by
    split_ifs with hs
    · have : (good.card : ℝ) ≤ 2 * (goodNeg.card : ℝ) := by
        have : good.card ≤ 2 * goodNeg.card := by omega
        exact_mod_cast this
      linarith
    · have : (good.card : ℝ) ≤ 2 * (goodPos.card : ℝ) := by
        have : good.card ≤ 2 * goodPos.card := by omega
        exact_mod_cast this
      linarith
  have hgoal_nat : 2 ^ T ≤ 4 * (if 0 ≤ s then goodNeg.card else goodPos.card) := by
    exact_mod_cast hgoal_real
  split_ifs at hgoal_nat with hs
  · simpa [hs, goodNeg] using hgoal_nat
  · simpa [hs, goodPos] using hgoal_nat

/-- Multi-block small-ball chaining lemma on `Fin (K * T) → Bool`. -/
lemma chain_small_ball {R : ℝ} (hR : 2 ≤ R) :
    let T := ⌊R ^ 2 / 2⌋₊
    ∀ K : ℕ, ∀ s : ℝ, |s| ≤ R →
      2 ^ (K * T) ≤
        4 ^ K * (Finset.univ.filter fun ω : Fin (K * T) → Bool =>
          (∀ k ≤ K * T, |s + walk ω k| ≤ 2 * R) ∧ |s + walk ω (K * T)| ≤ R).card := by
  intro T K
  induction K with
  | zero =>
    intro s hs
    have hR0 : 0 ≤ R := by linarith
    have hcard : (Finset.univ.filter fun ω : Fin (0 * T) → Bool =>
        (∀ k ≤ 0 * T, |s + walk ω k| ≤ 2 * R) ∧ |s + walk ω (0 * T)| ≤ R).card = 1 := by
      have hEq : (Finset.univ.filter fun ω : Fin (0 * T) → Bool =>
          (∀ k ≤ 0 * T, |s + walk ω k| ≤ 2 * R) ∧ |s + walk ω (0 * T)| ≤ R) = Finset.univ := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, zero_mul, Nat.le_zero,
          forall_eq, walk_zero, add_zero]
        exact ⟨by linarith, hs⟩
      rw [hEq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      simp
    rw [hcard]
    simp
  | succ K ih =>
    intro s hs
    have hle : T ≤ (K + 1) * T := by nlinarith
    have hsub : (K + 1) * T - T = K * T := by
      rw [Nat.add_mul, one_mul, Nat.add_sub_cancel]
    let e0 := splitFunPrefix hle
    let e : (Fin ((K + 1) * T) → Bool) ≃ (Fin T → Bool) × (Fin (K * T) → Bool) :=
      e0.trans (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr (finCongr hsub) (Equiv.refl _)))
    let G1 : Finset (Fin T → Bool) :=
      Finset.univ.filter fun u =>
        (∀ k ≤ T, |walk u k| ≤ R) ∧ (if 0 ≤ s then walk u T ≤ 0 else 0 ≤ walk u T)
    let GK : (Fin T → Bool) → Finset (Fin (K * T) → Bool) := fun u =>
      Finset.univ.filter fun v =>
        (∀ k ≤ K * T, |(s + walk u T) + walk v k| ≤ 2 * R) ∧
          |(s + walk u T) + walk v (K * T)| ≤ R
    let target : Finset (Fin ((K + 1) * T) → Bool) :=
      Finset.univ.filter fun ω =>
        (∀ k ≤ (K + 1) * T, |s + walk ω k| ≤ 2 * R) ∧ |s + walk ω ((K + 1) * T)| ≤ R
    have hG1_s' : ∀ u ∈ G1, |s + walk u T| ≤ R := by
      intro u hu
      have hu' := (Finset.mem_filter.mp hu).2
      have hwalkT : |walk u T| ≤ R := hu'.1 T le_rfl
      rw [abs_le] at hs hwalkT ⊢
      by_cases hs0 : 0 ≤ s
      · have hneg : walk u T ≤ 0 := by simpa [hs0] using hu'.2
        constructor <;> linarith
      · have hpos : 0 ≤ walk u T := by simpa [hs0] using hu'.2
        constructor <;> linarith
    have hinj : ∀ p ∈ G1.sigma GK, e.symm (p.1, p.2) ∈ target := by
      intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hu, hv⟩
      have hu' := (Finset.mem_filter.mp hu).2
      have hv' := (Finset.mem_filter.mp hv).2
      let ω := e.symm (p.1, p.2)
      have he1 : (e0 ω).1 = p.1 := by
        have h1 := e.apply_symm_apply (p.1, p.2)
        exact congrArg Prod.fst h1
      have he2 : ∀ j : Fin (K * T), (e0 ω).2 ⟨j.val, by omega⟩ = p.2 j := by
        intro j
        have h1 := e.apply_symm_apply (p.1, p.2)
        have h2 := congrFun (congrArg Prod.snd h1) j
        change (e0 ω).2 ((finCongr hsub).symm j) = p.2 j at h2
        have hfin : (⟨j.val, by omega⟩ : Fin ((K + 1) * T - T)) = (finCongr hsub).symm j := by
          ext; simp [finCongr]
        rw [hfin]
        exact h2
      have hwalk_v : ∀ r ≤ K * T, walk (e0 ω).2 r = walk p.2 r := by
        intro r hr
        rw [walk_eq_sum_range (e0 ω).2 (by omega), walk_eq_sum_range p.2 hr]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i < K * T := (Finset.mem_range.mp hi).trans_le hr
        have hi'' : i < (K + 1) * T - T := by omega
        simp only [hi', hi'', ↓reduceDIte]
        exact congrArg rad (he2 ⟨i, hi'⟩)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro k hk
        by_cases hkT : k ≤ T
        · rw [walk_splitFunPrefix_le hle ω hkT, he1]
          calc
            |s + walk p.1 k| ≤ |s| + |walk p.1 k| := abs_add_le _ _
            _ ≤ R + R := add_le_add hs (hu'.1 k hkT)
            _ = 2 * R := by ring
        · have hkT' : T ≤ k := by omega
          rw [walk_splitFunPrefix_ge hle ω hkT', he1, hwalk_v (k - T) (by omega), ← add_assoc]
          exact hv'.1 (k - T) (by omega)
      · rw [walk_splitFunPrefix_ge hle ω hle, he1, hwalk_v ((K + 1) * T - T) (by omega),
          hsub, ← add_assoc]
        exact hv'.2
    have hcard_le : (G1.sigma GK).card ≤ target.card := by
      refine Finset.card_le_card_of_injOn (fun p => e.symm (p.1, p.2)) hinj ?_
      intro p₁ _ p₂ _ h
      have h' := e.symm.injective h
      cases p₁; cases p₂
      simp only [Prod.mk.injEq] at h'
      simp [h'.1, h'.2]
    have hG1_bound : 2 ^ T ≤ 4 * G1.card := one_block_good hR s
    have hsum_bound : G1.card * 2 ^ (K * T) ≤ 4 ^ K * (G1.sigma GK).card := by
      rw [Finset.card_sigma, Finset.mul_sum]
      calc
        G1.card * 2 ^ (K * T) = ∑ _u ∈ G1, 2 ^ (K * T) := by simp
        _ ≤ ∑ u ∈ G1, 4 ^ K * (GK u).card :=
              Finset.sum_le_sum fun u hu => ih (s + walk u T) (hG1_s' u hu)
    calc
      2 ^ ((K + 1) * T) = 2 ^ T * 2 ^ (K * T) := by
            rw [← pow_add, Nat.add_mul, one_mul, add_comm]
      _ ≤ (4 * G1.card) * 2 ^ (K * T) := Nat.mul_le_mul_right _ hG1_bound
      _ = 4 * (G1.card * 2 ^ (K * T)) := by ring
      _ ≤ 4 * (4 ^ K * (G1.sigma GK).card) := Nat.mul_le_mul_left 4 hsum_bound
      _ = 4 ^ (K + 1) * (G1.sigma GK).card := by rw [pow_succ']; ring
      _ ≤ 4 ^ (K + 1) * target.card := Nat.mul_le_mul_left _ hcard_le

/-- Small-ball lower bound for a simple symmetric random walk of arbitrary length `d`. -/
lemma small_ball_lower (d : ℕ) {B : ℝ} (hB : 6 ≤ B) :
    let T := ⌊(B / 2) ^ 2 / 2⌋₊
    let K := d / T + 1
    ((1 : ℝ) / 4) ^ K ≤
      ((Finset.univ.filter fun ω : Fin d → Bool => ∀ k ≤ d, |walk ω k| ≤ B).card : ℝ) /
        (2 : ℝ) ^ d := by
  intro T K
  have hR : 2 ≤ B / 2 := by linarith
  have hT_pos : 1 ≤ T := by
    have : (1 : ℝ) ≤ (B / 2) ^ 2 / 2 := by nlinarith
    exact Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr this).ne'
  have hd_le : d ≤ K * T := by
    have hmod : d % T < T := Nat.mod_lt d (by omega)
    have hdiv : T * (d / T) + d % T = d := Nat.div_add_mod d T
    dsimp [K]
    nlinarith
  have hchain := chain_small_ball hR K 0 (by simp; linarith)
  have h2R : 2 * (B / 2) = B := by ring
  let big := Finset.univ.filter fun ω : Fin (K * T) → Bool => ∀ k ≤ K * T, |walk ω k| ≤ B
  let small := Finset.univ.filter fun u : Fin d → Bool => ∀ k ≤ d, |walk u k| ≤ B
  have hbig_ge : 2 ^ (K * T) ≤ 4 ^ K * big.card := by
    refine hchain.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    intro ω hω
    have hω' := (Finset.mem_filter.mp hω).2.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk => ?_⟩
    simpa [h2R] using hω' k hk
  let e := splitFunPrefix hd_le
  have hbig_le : big.card ≤ small.card * 2 ^ (K * T - d) := by
    have hsub :
        (Finset.univ.filter fun p : (Fin d → Bool) × (Fin (K * T - d) → Bool) =>
          e.symm p ∈ big) ⊆
        small ×ˢ (Finset.univ : Finset (Fin (K * T - d) → Bool)) := by
      intro p hp
      have hmem : e.symm p ∈ big := (Finset.mem_filter.mp hp).2
      have hgood := (Finset.mem_filter.mp hmem).2
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk => ?_⟩,
        Finset.mem_univ _⟩
      have hw := walk_splitFunPrefix_le hd_le (e.symm p) hk
      have hp1 : (e (e.symm p)).1 = p.1 := congrArg Prod.fst (e.apply_symm_apply p)
      rw [← hp1, ← hw]
      exact hgood k (hk.trans hd_le)
    have hcard_eq : big.card =
        (Finset.univ.filter fun p : (Fin d → Bool) × (Fin (K * T - d) → Bool) =>
          e.symm p ∈ big).card := by
      have hbig : big = Finset.univ.filter fun ω => ω ∈ big := by ext ω; simp
      nth_rw 1 [hbig]
      refine card_filter_congr_equiv e (fun ω => ω ∈ big) (fun p => e.symm p ∈ big) fun ω => ?_
      simp
    calc
      big.card ≤ (small ×ˢ (Finset.univ : Finset (Fin (K * T - d) → Bool))).card := by
        rw [hcard_eq]; exact Finset.card_le_card hsub
      _ = small.card * 2 ^ (K * T - d) := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin]
  have hnat : 2 ^ d ≤ 4 ^ K * small.card := by
    have hmul : 2 ^ d * 2 ^ (K * T - d) ≤ (4 ^ K * small.card) * 2 ^ (K * T - d) := by
      rw [← pow_add, Nat.add_sub_cancel' hd_le]
      calc
        2 ^ (K * T) ≤ 4 ^ K * big.card := hbig_ge
        _ ≤ 4 ^ K * (small.card * 2 ^ (K * T - d)) := Nat.mul_le_mul_left _ hbig_le
        _ = (4 ^ K * small.card) * 2 ^ (K * T - d) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  have hreal : (2 : ℝ) ^ d ≤ (4 : ℝ) ^ K * (small.card : ℝ) := by exact_mod_cast hnat
  rw [one_div, inv_pow, le_div_iff₀ (by positivity)]
  calc
    ((4 : ℝ) ^ K)⁻¹ * (2 : ℝ) ^ d
        ≤ ((4 : ℝ) ^ K)⁻¹ * ((4 : ℝ) ^ K * (small.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = (small.card : ℝ) := by field_simp

/-! #### Numerical log/exp bounds for Part 1 -/

lemma log_two_gt_half : (1 : ℝ) / 2 < Real.log 2 := by
  have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1 : (1 : ℝ) < Real.log (2 ^ 2) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    norm_num; exact he
  rw [Real.log_pow] at h1
  push_cast at h1
  linarith

lemma log_two_lt_three_fourths : Real.log 2 < 3 / 4 := by
  have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h1 : (2 : ℝ) ^ 4 < Real.exp 3 := by
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    have : (2.7 : ℝ) ^ 3 < Real.exp 1 ^ 3 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    linarith [show (2 : ℝ) ^ 4 < (2.7 : ℝ) ^ 3 by norm_num]
  have h2 : Real.log ((2 : ℝ) ^ 4) < 3 := (Real.log_lt_iff_lt_exp (by positivity)).mpr h1
  rw [Real.log_pow] at h2
  push_cast at h2
  linarith

lemma nat_le_two_pow_sub_one {m : ℕ} (hm : 2 ≤ m) : m ≤ 2 ^ (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k with
  | zero => norm_num
  | succ k ih =>
    have : 2 + (k + 1) - 1 = (2 + k - 1) + 1 := by omega
    rw [this, pow_succ]
    omega

/-- Geometric-quadratic block sizes for Part 1: `L_seq m = 2^(m^2)`, `N_seq m = 2 * 2^(m^2)`. -/
def L_seq (m : ℕ) : ℕ := 2 ^ (m ^ 2)
def N_seq (m : ℕ) : ℕ := 2 * L_seq m

noncomputable def B_seq (m : ℕ) : ℝ :=
  16 * Real.sqrt ((N_seq m : ℝ) / Real.log (Real.log (N_seq m : ℝ)))

lemma log_log_N_seq_bounds {m : ℕ} (hm : 2 ≤ m) :
    0 < Real.log (Real.log (N_seq m : ℝ)) ∧
      Real.log (Real.log (N_seq m : ℝ)) ≤ 2 * Real.log (m : ℝ) := by
  have hN : (N_seq m : ℝ) = (2 : ℝ) ^ (m ^ 2 + 1) := by
    unfold N_seq L_seq
    push_cast
    rw [pow_succ' (2 : ℝ) (m ^ 2)]
  have hlogN : Real.log (N_seq m : ℝ) = ((m ^ 2 + 1 : ℕ) : ℝ) * Real.log 2 := by
    rw [hN, Real.log_pow]
  have hm2 : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hlogN_gt1 : 1 < Real.log (N_seq m : ℝ) := by
    rw [hlogN]
    push_cast
    nlinarith [log_two_gt_half]
  have hlogN_le : Real.log (N_seq m : ℝ) ≤ (m : ℝ) ^ 2 := by
    rw [hlogN]
    push_cast
    nlinarith [log_two_lt_three_fourths]
  refine ⟨Real.log_pos hlogN_gt1, ?_⟩
  have h1 : Real.log (Real.log (N_seq m : ℝ)) ≤ Real.log ((m : ℝ) ^ 2) :=
    Real.log_le_log (by linarith) hlogN_le
  rw [Real.log_pow] at h1
  simpa using h1

lemma B_seq_ge_six {m : ℕ} (hm : 2 ≤ m) : 6 ≤ B_seq m := by
  have hll := log_log_N_seq_bounds hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlogm : Real.log (m : ℝ) ≤ (m : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hmpos]
  have h2m_le : 2 * m ≤ L_seq m := by
    unfold L_seq
    have hm1 : m ≤ 2 ^ (m - 1) := nat_le_two_pow_sub_one hm
    have hexp : m ≤ m ^ 2 := by nlinarith
    calc
      2 * m ≤ 2 * 2 ^ (m - 1) := Nat.mul_le_mul_left 2 hm1
      _ = 2 ^ m := by
        rw [← pow_succ']
        congr 1; omega
      _ ≤ 2 ^ (m ^ 2) := Nat.pow_le_pow_right (by norm_num) hexp
  have hll_le : Real.log (Real.log (N_seq m : ℝ)) ≤ (L_seq m : ℝ) := by
    have h2mR : (2 : ℝ) * (m : ℝ) ≤ (L_seq m : ℝ) := by exact_mod_cast h2m_le
    linarith [hll.2]
  have hdiv : (2 : ℝ) ≤ (N_seq m : ℝ) / Real.log (Real.log (N_seq m : ℝ)) := by
    rw [le_div_iff₀ hll.1]
    have hN : (N_seq m : ℝ) = 2 * (L_seq m : ℝ) := by unfold N_seq; push_cast; ring
    linarith
  have hsqrt : 1 ≤ Real.sqrt ((N_seq m : ℝ) / Real.log (Real.log (N_seq m : ℝ))) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  unfold B_seq
  linarith

/-- Part 1 (Chung's upper bound): `C = 64` works almost surely. -/
theorem part1_chung :
    ∃ C : ℝ, ∀ᵐ t ∂μ,
      ∃ᶠ n : ℕ in atTop,
        OMA.S_erdos_524.M n t ≤ C * ((n : ℝ) / Real.log (Real.log n)) ^ ((1 : ℝ) / 2) := by
  refine ⟨64, ?_⟩
  -- Step A: Prefix bound via Kolmogorov's maximal inequality + 1st Borel–Cantelli
  let BadEven : ℕ → Set ℝ := fun m =>
    if m < 2 then ∅ else {t : ℝ | ∃ k ≤ L_seq (m - 1), B_seq m < |S_even t k|}
  let BadOdd : ℕ → Set ℝ := fun m =>
    if m < 2 then ∅ else {t : ℝ | ∃ k ≤ L_seq (m - 1), B_seq m < |S_odd t k|}
  have hBad_meas : ∀ m : ℕ,
      μ (BadEven m ∪ BadOdd m) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
    intro m
    by_cases hm : m < 2
    · simp only [BadEven, BadOdd, hm, ↓reduceIte, Set.union_empty, measure_empty, zero_le]
    · push Not at hm
      simp only [BadEven, BadOdd, show ¬ m < 2 by omega, ↓reduceIte]
      have hBpos : 0 < B_seq m := by linarith [B_seq_ge_six hm]
      let L' := L_seq (m - 1)
      let e := splitEvenOdd L'
      have hEqEven : {t : ℝ | ∃ k ≤ L', B_seq m < |S_even t k|} =
          {t : ℝ | ∃ k ≤ L', B_seq m < |walk (e (digitVec (2 * L') t)).2 k|} := by
        ext t
        simp only [Set.mem_ofPred_eq]
        refine exists_congr fun k => and_congr_right fun hk => ?_
        have hw : walk (e (digitVec (2 * L') t)).2 k = S_even t k := by
          rw [walk_eq_sum_range _ hk]
          unfold S_even
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' : i < L' := (Finset.mem_range.mp hi).trans_le hk
          simp [hi', e, splitEvenOdd, digitVec]
        rw [hw]
      have hEqOdd : {t : ℝ | ∃ k ≤ L', B_seq m < |S_odd t k|} =
          {t : ℝ | ∃ k ≤ L', B_seq m < |walk (e (digitVec (2 * L') t)).1 k|} := by
        ext t
        simp only [Set.mem_ofPred_eq]
        refine exists_congr fun k => and_congr_right fun hk => ?_
        have hw : walk (e (digitVec (2 * L') t)).1 k = S_odd t k := by
          rw [walk_eq_sum_range _ hk]
          unfold S_odd
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' : i < L' := (Finset.mem_range.mp hi).trans_le hk
          simp [hi', e, splitEvenOdd, digitVec]
        rw [hw]
      have hmu_one : ∀ isEven : Bool,
          μ {t : ℝ | ∃ k ≤ L',
              B_seq m < |walk (if isEven then (e (digitVec (2 * L') t)).2
                else (e (digitVec (2 * L') t)).1) k|} ≤
            ENNReal.ofReal ((L' : ℝ) / (B_seq m) ^ 2) := by
        intro isEven
        let Pbad : (Fin L' → Bool) → Prop := fun u => ∃ k ≤ L', B_seq m < |walk u k|
        rw [mu_cylinder (2 * L') (fun ω => Pbad (if isEven then (e ω).2 else (e ω).1))]
        apply ENNReal.ofReal_le_ofReal
        have hcard :
            (Finset.univ.filter fun ω : Fin (2 * L') → Bool =>
              Pbad (if isEven then (e ω).2 else (e ω).1)).card =
              (Finset.univ.filter Pbad).card * 2 ^ L' := by
          cases isEven
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hc := card_filter_congr_equiv e
              (fun ω => Pbad (e ω).1) (fun p => Pbad p.1 ∧ True) (fun ω => by simp)
            rw [hc, card_filter_prod Pbad (fun _ => True)]
            simp [Fintype.card_bool, Fintype.card_fin]
          · simp only [↓reduceIte]
            have hc := card_filter_congr_equiv e
              (fun ω => Pbad (e ω).2) (fun p => True ∧ Pbad p.2) (fun ω => by simp)
            rw [hc, card_filter_prod (fun _ => True) Pbad, mul_comm]
            simp [Fintype.card_bool, Fintype.card_fin]
        rw [hcard]
        push_cast
        have hpow : (2 : ℝ) ^ (2 * L') = (2 : ℝ) ^ L' * (2 : ℝ) ^ L' := by
          rw [← pow_add, two_mul]
        rw [hpow, mul_div_mul_right _ _ (by positivity)]
        have hkol := kolmogorov_max_ineq L' hBpos
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        simpa [Pbad] using hkol
      have hEven_le : μ {t : ℝ | ∃ k ≤ L', B_seq m < |S_even t k|} ≤
          ENNReal.ofReal ((L' : ℝ) / (B_seq m) ^ 2) := by
        rw [hEqEven]; simpa using hmu_one true
      have hOdd_le : μ {t : ℝ | ∃ k ≤ L', B_seq m < |S_odd t k|} ≤
          ENNReal.ofReal ((L' : ℝ) / (B_seq m) ^ 2) := by
        rw [hEqOdd]; simpa using hmu_one false
      have hratio : 2 * ((L' : ℝ) / (B_seq m) ^ 2) ≤ (1 / 2 : ℝ) ^ m := by
        have hll := log_log_N_seq_bounds hm
        have hB2 : (B_seq m) ^ 2 = 256 * ((N_seq m : ℝ) / Real.log (Real.log (N_seq m : ℝ))) := by
          unfold B_seq
          rw [mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hll.1.le)]
          ring
        have hN2 : (N_seq m : ℝ) = 2 * (L_seq m : ℝ) := by unfold N_seq; push_cast; ring
        have hLratio : (L' : ℝ) / (L_seq m : ℝ) = (1 / 2 : ℝ) ^ (2 * m - 1) := by
          dsimp [L']; unfold L_seq
          have hexp : (m - 1) ^ 2 + (2 * m - 1) = m ^ 2 := by
            obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
            rw [show 2 + k - 1 = k + 1 by omega, show 2 * (2 + k) - 1 = 2 * k + 3 by omega]
            ring
          have hpow : (2 : ℝ) ^ (m ^ 2) = (2 : ℝ) ^ ((m - 1) ^ 2) * (2 : ℝ) ^ (2 * m - 1) := by
            rw [← pow_add, hexp]
          push_cast
          rw [hpow, one_div, inv_pow]
          field_simp
        have hlogm : Real.log (m : ℝ) ≤ (m : ℝ) := by
          linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (m : ℝ))]
        have hm_pow : (m : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by
          exact_mod_cast nat_le_two_pow_sub_one hm
        have hcalc : 2 * ((L' : ℝ) / (B_seq m) ^ 2) =
            (Real.log (Real.log (N_seq m : ℝ)) / 256) * ((L' : ℝ) / (L_seq m : ℝ)) := by
          rw [hB2, hN2]
          have hLpos : (0 : ℝ) < (L_seq m : ℝ) := by unfold L_seq; positivity
          have hllne : Real.log (Real.log (N_seq m : ℝ)) ≠ 0 := hll.1.ne'
          field_simp
        rw [hcalc, hLratio]
        have h1 : Real.log (Real.log (N_seq m : ℝ)) / 256 ≤ (2 : ℝ) ^ (m - 1) := by
          linarith [hll.2, hlogm, hm_pow, show (0 : ℝ) ≤ (2 : ℝ) ^ (m - 1) by positivity]
        calc
          (Real.log (Real.log (N_seq m : ℝ)) / 256) * (1 / 2 : ℝ) ^ (2 * m - 1)
              ≤ (2 : ℝ) ^ (m - 1) * (1 / 2 : ℝ) ^ (2 * m - 1) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (1 / 2 : ℝ) ^ m := by
                have hexp : (m - 1) + m = 2 * m - 1 := by omega
                rw [← hexp, pow_add, ← mul_assoc, ← mul_pow]
                have h2 : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
                rw [h2, one_pow, one_mul]
      calc
        μ ({t : ℝ | ∃ k ≤ L', B_seq m < |S_even t k|} ∪
            {t : ℝ | ∃ k ≤ L', B_seq m < |S_odd t k|})
            ≤ μ {t : ℝ | ∃ k ≤ L', B_seq m < |S_even t k|} +
              μ {t : ℝ | ∃ k ≤ L', B_seq m < |S_odd t k|} := measure_union_le _ _
        _ ≤ ENNReal.ofReal ((L' : ℝ) / (B_seq m) ^ 2) +
              ENNReal.ofReal ((L' : ℝ) / (B_seq m) ^ 2) := add_le_add hEven_le hOdd_le
        _ = ENNReal.ofReal (2 * ((L' : ℝ) / (B_seq m) ^ 2)) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]
        _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := ENNReal.ofReal_le_ofReal hratio
  have hprefix_ae : ∀ᵐ t ∂μ, ∀ᶠ m : ℕ in atTop, t ∉ BadEven m ∪ BadOdd m := by
    apply MeasureTheory.ae_eventually_notMem
    refine ne_top_of_le_ne_top (summable_geometric_two.tsum_ofReal_ne_top) ?_
    exact ENNReal.tsum_le_tsum hBad_meas
  -- Step B: Independent block increments via small-ball lower bound + 2nd Borel–Cantelli
  let N' : ℕ → ℕ := fun j => N_seq (j + 1)
  have hN'_mono : Monotone N' := by
    intro a b hab
    unfold N' N_seq L_seq
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  have hdiff_eq : ∀ j : ℕ, N' (j + 1) - N' j = 2 * (L_seq (j + 2) - L_seq (j + 1)) := by
    intro j
    unfold N' N_seq
    rw [show j + 1 + 1 = j + 2 by omega, ← Nat.mul_sub]
  let Pblock : ∀ j : ℕ, (Fin (N' (j + 1) - N' j) → Bool) → Prop := fun j ω =>
    let d := L_seq (j + 2) - L_seq (j + 1)
    let ω' : Fin (2 * d) → Bool := fun i => ω ⟨i.val, by rw [hdiff_eq]; exact i.isLt⟩
    let p := splitEvenOdd d ω'
    (∀ k ≤ d, |walk p.1 k| ≤ B_seq (j + 2)) ∧ (∀ k ≤ d, |walk p.2 k| ≤ B_seq (j + 2))
  have hPblock_prob : ∀ j : ℕ,
      Real.exp (-3) / ((j + 2 : ℕ) : ℝ) ≤
        ((Finset.univ.filter (Pblock j)).card : ℝ) / (2 : ℝ) ^ (N' (j + 1) - N' j) := by
    intro j
    let m := j + 2
    have hm : 2 ≤ m := by omega
    let d := L_seq m - L_seq (m - 1)
    have hd_eq : N' (j + 1) - N' j = 2 * d := by
      have : j + 1 = m - 1 := by omega
      rw [hdiff_eq j, this]
    let e1 : (Fin (N' (j + 1) - N' j) → Bool) ≃ (Fin (2 * d) → Bool) :=
      Equiv.arrowCongr (finCongr hd_eq) (Equiv.refl _)
    let e := e1.trans (splitEvenOdd d)
    let Pone : (Fin d → Bool) → Prop := fun u => ∀ k ≤ d, |walk u k| ≤ B_seq m
    have hcard := card_filter_congr_equiv e (Pblock j) (fun p => Pone p.1 ∧ Pone p.2) (fun ω => by
      dsimp [Pblock, Pone, e, e1, Equiv.arrowCongr, finCongr]
      rfl)
    rw [hcard, card_filter_prod, hd_eq]
    have hsq : (((Finset.univ.filter Pone).card * (Finset.univ.filter Pone).card : ℕ) : ℝ) /
        (2 : ℝ) ^ (2 * d) =
        (((Finset.univ.filter Pone).card : ℝ) / (2 : ℝ) ^ d) ^ 2 := by
      rw [pow_mul', Nat.cast_mul, ← sq, div_pow]
    rw [hsq]
    have hB6 : 6 ≤ B_seq m := B_seq_ge_six hm
    have hsb := small_ball_lower d hB6
    set T := ⌊(B_seq m / 2) ^ 2 / 2⌋₊
    set K := d / T + 1
    have hprob_sq : ((1 : ℝ) / 16) ^ K ≤
        (((Finset.univ.filter Pone).card : ℝ) / (2 : ℝ) ^ d) ^ 2 := by
      calc
        ((1 : ℝ) / 16) ^ K = (((1 : ℝ) / 4) ^ K) ^ 2 := by
              rw [← pow_mul, mul_comm K 2, pow_mul]
              congr 1; norm_num
        _ ≤ (((Finset.univ.filter Pone).card : ℝ) / (2 : ℝ) ^ d) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hsb 2
    have hT_ge : (B_seq m) ^ 2 / 16 ≤ (T : ℝ) := by
      have hfl : (B_seq m / 2) ^ 2 / 2 - 1 ≤ (T : ℝ) := by
        linarith [Nat.lt_floor_add_one ((B_seq m / 2) ^ 2 / 2)]
      nlinarith
    have hT_pos : (0 : ℝ) < (T : ℝ) := by nlinarith
    have hll := log_log_N_seq_bounds hm
    have hB2 : (B_seq m) ^ 2 = 256 * ((N_seq m : ℝ) / Real.log (Real.log (N_seq m : ℝ))) := by
      unfold B_seq
      rw [mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hll.1.le)]
      ring
    have hd_le_N : (d : ℝ) ≤ (N_seq m : ℝ) / 2 := by
      have : d ≤ L_seq m := Nat.sub_le _ _
      have hN : (N_seq m : ℝ) = 2 * (L_seq m : ℝ) := by unfold N_seq; push_cast; ring
      have hR : (d : ℝ) ≤ (L_seq m : ℝ) := by exact_mod_cast this
      linarith
    have hK_le : (K : ℝ) ≤ (1 / 16 : ℝ) * Real.log (m : ℝ) + 1 := by
      have hdiv_le : ((d / T : ℕ) : ℝ) ≤ (d : ℝ) / (T : ℝ) := Nat.cast_div_le
      have hfrac : (d : ℝ) / (T : ℝ) ≤ (1 / 32 : ℝ) * Real.log (Real.log (N_seq m : ℝ)) := by
        rw [div_le_iff₀ hT_pos]
        have h1 : (N_seq m : ℝ) / 2 =
            (1 / 32 : ℝ) * Real.log (Real.log (N_seq m : ℝ)) * ((B_seq m) ^ 2 / 16) := by
          rw [hB2]
          have hllne : Real.log (Real.log (N_seq m : ℝ)) ≠ 0 := hll.1.ne'
          field_simp
          ring
        calc
          (d : ℝ) ≤ (N_seq m : ℝ) / 2 := hd_le_N
          _ = (1 / 32 : ℝ) * Real.log (Real.log (N_seq m : ℝ)) * ((B_seq m) ^ 2 / 16) := h1
          _ ≤ (1 / 32 : ℝ) * Real.log (Real.log (N_seq m : ℝ)) * (T : ℝ) :=
                mul_le_mul_of_nonneg_left hT_ge (mul_nonneg (by positivity) hll.1.le)
      have hKcast : (K : ℝ) = ((d / T : ℕ) : ℝ) + 1 := by simp [K]
      linarith [hll.2]
    have hlog16 : Real.log 16 < 3 := by
      have h16 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      rw [h16, Real.log_pow]
      push_cast
      linarith [log_two_lt_three_fourths]
    have hlogm_nn : 0 ≤ Real.log (m : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
    have hexp_le : Real.exp (-3) / (m : ℝ) ≤ ((1 : ℝ) / 16) ^ K := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have h1 : ((1 : ℝ) / 16) ^ K = Real.exp (-(K : ℝ) * Real.log 16) := by
        rw [one_div, inv_pow, neg_mul, Real.exp_neg, Real.exp_nat_mul,
          Real.exp_log (by norm_num : (0 : ℝ) < 16)]
      have h2 : Real.exp (-3) / (m : ℝ) = Real.exp (-Real.log (m : ℝ) - 3) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg (Real.log (m : ℝ)), Real.exp_log hm_pos,
          div_eq_mul_inv, mul_comm]
      rw [h1, h2]
      apply Real.exp_le_exp.mpr
      nlinarith
    exact hexp_le.trans hprob_sq
  have hdiv_blocks : ∀ a : ℕ,
      Tendsto (fun K : ℕ =>
        ∑ j ∈ Finset.Ico a (a + K),
          ((Finset.univ.filter (Pblock j)).card : ℝ) / (2 : ℝ) ^ (N' (j + 1) - N' j))
      atTop atTop := by
    intro a
    have hlow : ∀ K : ℕ,
        Real.exp (-3) *
          ((∑ i ∈ Finset.range (a + K + 1), (1 / ((i : ℝ) + 1))) +
            -(∑ i ∈ Finset.range (a + 1), (1 / ((i : ℝ) + 1)))) ≤
        ∑ j ∈ Finset.Ico a (a + K),
          ((Finset.univ.filter (Pblock j)).card : ℝ) / (2 : ℝ) ^ (N' (j + 1) - N' j) := by
      intro K
      have hsum_eq :
          ∑ j ∈ Finset.Ico a (a + K), (1 / ((j + 2 : ℕ) : ℝ)) =
            (∑ i ∈ Finset.range (a + K + 1), (1 / ((i : ℝ) + 1))) +
            -(∑ i ∈ Finset.range (a + 1), (1 / ((i : ℝ) + 1))) := by
        have hsub :
            (∑ i ∈ Finset.range (a + K + 1), (1 / ((i : ℝ) + 1))) +
              -(∑ i ∈ Finset.range (a + 1), (1 / ((i : ℝ) + 1))) =
            ∑ i ∈ Finset.Ico (a + 1) (a + K + 1), (1 / ((i : ℝ) + 1)) := by
          have hsplit := Finset.sum_range_add_sum_Ico (f := fun i : ℕ => (1 / ((i : ℝ) + 1)))
            (show a + 1 ≤ a + K + 1 by omega)
          linarith
        rw [hsub]
        refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
        · intro j₁ _ j₂ _ h; omega
        · intro i hi
          rw [Finset.mem_Ico] at hi
          exact ⟨i - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j _
          push_cast; ring_nf
      rw [← hsum_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_one_div]
      exact hPblock_prob j
    refine Filter.tendsto_atTop_mono hlow ?_
    have hshift : Tendsto (fun K : ℕ => ∑ i ∈ Finset.range (a + K + 1), (1 / ((i : ℝ) + 1)))
        atTop atTop := by
      refine Real.tendsto_sum_range_one_div_nat_succ_atTop.comp ?_
      exact Filter.tendsto_atTop_mono (fun K => (by omega : K ≤ a + K + 1)) tendsto_id
    exact (Filter.Tendsto.atTop_add hshift tendsto_const_nhds).const_mul_atTop (Real.exp_pos _)
  have hblocks_ae := ae_frequently_of_block_indep N' hN'_mono Pblock hdiv_blocks
  -- Step C: Combine prefix bound and infinitely many good blocks
  filter_upwards [hprefix_ae, hblocks_ae] with t ht_pref ht_blk
  have ht_pref' : ∀ᶠ j : ℕ in atTop, t ∉ BadEven (j + 2) ∪ BadOdd (j + 2) := by
    exact (Filter.tendsto_atTop_mono (fun j => Nat.le_add_right j 2) tendsto_id).eventually ht_pref
  have hcomb : ∃ᶠ j : ℕ in atTop,
      Pblock j (fun i : Fin (N' (j + 1) - N' j) => bitOf t (N' j + i.val + 1)) ∧
        t ∉ BadEven (j + 2) ∪ BadOdd (j + 2) :=
    ht_blk.and_eventually ht_pref'
  rw [Filter.frequently_atTop] at hcomb ⊢
  intro n₀
  rcases hcomb n₀ with ⟨j, hj_ge, hblk, hnbad⟩
  let m := j + 2
  have hm : 2 ≤ m := by omega
  have hNm_ge : n₀ ≤ N_seq m := by
    unfold N_seq L_seq
    have h1 : m ≤ 2 ^ (m - 1) := nat_le_two_pow_sub_one hm
    have h2 : m - 1 ≤ m ^ 2 := by
      have : m - 1 ≤ m := Nat.sub_le m 1
      nlinarith
    have h3 : 2 ^ (m - 1) ≤ 2 ^ (m ^ 2) := Nat.pow_le_pow_right (by norm_num) h2
    omega
  refine ⟨N_seq m, hNm_ge, ?_⟩
  change t ∉ BadEven m ∪ BadOdd m at hnbad
  simp only [BadEven, BadOdd, show ¬ m < 2 by omega, ↓reduceIte, Set.mem_union, Set.mem_ofPred_eq,
    not_or, not_exists, not_and, not_lt] at hnbad
  have hpref_even : ∀ k ≤ L_seq (m - 1), |S_even t k| ≤ B_seq m := hnbad.1
  have hpref_odd : ∀ k ≤ L_seq (m - 1), |S_odd t k| ≤ B_seq m := hnbad.2
  let d := L_seq m - L_seq (m - 1)
  have hL_le : L_seq (m - 1) ≤ L_seq m := by
    unfold L_seq
    exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_left (Nat.sub_le m 1) 2)
  have hblk_odd : ∀ r ≤ d, |S_odd t (L_seq (m - 1) + r) - S_odd t (L_seq (m - 1))| ≤ B_seq m := by
    intro r hr
    have hw := hblk.1 r hr
    have heq :
        walk (splitEvenOdd d (fun i : Fin (2 * d) =>
          bitOf t (N' j + i.val + 1))).1 r =
        S_odd t (L_seq (m - 1) + r) - S_odd t (L_seq (m - 1)) := by
      rw [walk_eq_sum_range _ hr]
      unfold S_odd
      rw [Finset.sum_range_add, add_sub_cancel_left]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < d := (Finset.mem_range.mp hi).trans_le hr
      simp only [hi', ↓reduceDIte, splitEvenOdd, Equiv.coe_fn_mk, N', N_seq]
      have hidx : 2 * L_seq (j + 1) + 2 * i + 1 = 2 * (L_seq (m - 1) + i) + 1 := by
        have : j + 1 = m - 1 := by omega
        rw [this]; ring
      rw [hidx]
    rw [← heq]
    exact hw
  have hblk_even : ∀ r ≤ d, |S_even t (L_seq (m - 1) + r) - S_even t (L_seq (m - 1))| ≤ B_seq m := by
    intro r hr
    have hw := hblk.2 r hr
    have heq :
        walk (splitEvenOdd d (fun i : Fin (2 * d) =>
          bitOf t (N' j + i.val + 1))).2 r =
        S_even t (L_seq (m - 1) + r) - S_even t (L_seq (m - 1)) := by
      rw [walk_eq_sum_range _ hr]
      unfold S_even
      rw [Finset.sum_range_add, add_sub_cancel_left]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < d := (Finset.mem_range.mp hi).trans_le hr
      simp only [hi', ↓reduceDIte, splitEvenOdd, Equiv.coe_fn_mk, N', N_seq]
      have hidx : 2 * L_seq (j + 1) + (2 * i + 1) + 1 = 2 * (L_seq (m - 1) + i) + 2 := by
        have : j + 1 = m - 1 := by omega
        rw [this]; ring
      rw [hidx]
    rw [← heq]
    exact hw
  have hall_even : ∀ k ≤ L_seq m, |S_even t k| ≤ 2 * B_seq m := by
    intro k hk
    by_cases hk1 : k ≤ L_seq (m - 1)
    · linarith [hpref_even k hk1, B_seq_ge_six hm]
    · let r := k - L_seq (m - 1)
      have hr : r ≤ d := by omega
      have hkr : L_seq (m - 1) + r = k := by omega
      calc
        |S_even t k| = |S_even t (L_seq (m - 1)) + (S_even t (L_seq (m - 1) + r) - S_even t (L_seq (m - 1)))| := by
              rw [hkr]; ring_nf
        _ ≤ |S_even t (L_seq (m - 1))| + |S_even t (L_seq (m - 1) + r) - S_even t (L_seq (m - 1))| :=
              abs_add_le _ _
        _ ≤ B_seq m + B_seq m := add_le_add (hpref_even _ le_rfl) (hblk_even r hr)
        _ = 2 * B_seq m := by ring
  have hall_odd : ∀ k ≤ L_seq m, |S_odd t k| ≤ 2 * B_seq m := by
    intro k hk
    by_cases hk1 : k ≤ L_seq (m - 1)
    · linarith [hpref_odd k hk1, B_seq_ge_six hm]
    · let r := k - L_seq (m - 1)
      have hr : r ≤ d := by omega
      have hkr : L_seq (m - 1) + r = k := by omega
      calc
        |S_odd t k| = |S_odd t (L_seq (m - 1)) + (S_odd t (L_seq (m - 1) + r) - S_odd t (L_seq (m - 1)))| := by
              rw [hkr]; ring_nf
        _ ≤ |S_odd t (L_seq (m - 1))| + |S_odd t (L_seq (m - 1) + r) - S_odd t (L_seq (m - 1))| :=
              abs_add_le _ _
        _ ≤ B_seq m + B_seq m := add_le_add (hpref_odd _ le_rfl) (hblk_odd r hr)
        _ = 2 * B_seq m := by ring
  have hM := M_two_mul_le_of_even_odd (by linarith [B_seq_ge_six hm]) hall_even hall_odd
  change OMA.S_erdos_524.M (N_seq m) t ≤ 2 * (2 * B_seq m) at hM
  rw [← Real.sqrt_eq_rpow]
  calc
    OMA.S_erdos_524.M (N_seq m) t ≤ 2 * (2 * B_seq m) := hM
    _ = 64 * Real.sqrt ((N_seq m : ℝ) / Real.log (Real.log (N_seq m : ℝ))) := by
          unfold B_seq; ring

/-! ### Section 4: Part 2 — Erdős's lower bound via Sperner / Littlewood–Offord & Peeling -/

/-- Exact central binomial upper bound `(2m choose m)^2 * (2m + 1) ≤ 4^(2m)`. -/
lemma central_choose_sq_mul_le (m : ℕ) :
    ((2 * m).choose m) ^ 2 * (2 * m + 1) ≤ 4 ^ (2 * m) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hrec1 : (2 * m + 2).choose (m + 1) = 2 * (2 * m + 1).choose m := by
      have h := Nat.choose_succ_succ' (2 * m + 1) m
      rw [Nat.choose_symm_half m, show 2 * m + 1 + 1 = 2 * m + 2 by omega] at h
      omega
    have hrec2 : (2 * m + 1) * (2 * m).choose m = (2 * m + 1).choose (m + 1) * (m + 1) :=
      Nat.add_one_mul_choose_eq (2 * m) m
    have hrec : (m + 1) * (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, hrec1, ← Nat.choose_symm_half m]
      linarith
    have hmul :
        (m + 1) ^ 2 * (((2 * (m + 1)).choose (m + 1)) ^ 2 * (2 * (m + 1) + 1)) ≤
          (m + 1) ^ 2 * 4 ^ (2 * (m + 1)) := by
      have hsq :
          ((m + 1) * (2 * (m + 1)).choose (m + 1)) ^ 2 * (2 * (m + 1) + 1) =
            4 * (2 * m + 1) * (2 * (m + 1) + 1) * (((2 * m).choose m) ^ 2 * (2 * m + 1)) := by
        rw [hrec]; ring
      have hquad : (2 * m + 1) * (2 * (m + 1) + 1) ≤ 4 * (m + 1) ^ 2 := by nlinarith
      calc
        (m + 1) ^ 2 * (((2 * (m + 1)).choose (m + 1)) ^ 2 * (2 * (m + 1) + 1))
            = ((m + 1) * (2 * (m + 1)).choose (m + 1)) ^ 2 * (2 * (m + 1) + 1) := by ring
        _ = 4 * ((2 * m + 1) * (2 * (m + 1) + 1)) * (((2 * m).choose m) ^ 2 * (2 * m + 1)) := by
              rw [hsq]; ring
        _ ≤ 4 * (4 * (m + 1) ^ 2) * 4 ^ (2 * m) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 4 hquad) ih
        _ = (m + 1) ^ 2 * 4 ^ (2 * (m + 1)) := by
              rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- Central binomial bound for every `L : ℕ`: `(L choose (L / 2))^2 * L ≤ 4^L`. -/
lemma choose_half_sq_mul_le (L : ℕ) : (L.choose (L / 2)) ^ 2 * L ≤ 4 ^ L := by
  rcases Nat.even_or_odd L with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : m + m = 2 * m := by omega
    rw [hm, show 2 * m / 2 = m by omega]
    exact (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans (central_choose_sq_mul_le m)
  · have hd : (2 * m + 1) / 2 = m := by omega
    rw [hd]
    have hrec1 : (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1).choose m := by
      have h := Nat.choose_succ_succ' (2 * m + 1) m
      rw [Nat.choose_symm_half m, show 2 * m + 1 + 1 = 2 * m + 2 by omega] at h
      rw [show 2 * (m + 1) = 2 * m + 2 by omega]
      omega
    have h4 : 4 * (((2 * m + 1).choose m) ^ 2 * (2 * m + 1)) ≤ 4 * 4 ^ (2 * m + 1) := by
      calc
        4 * (((2 * m + 1).choose m) ^ 2 * (2 * m + 1))
            = ((2 * (m + 1)).choose (m + 1)) ^ 2 * (2 * m + 1) := by rw [hrec1]; ring
        _ ≤ ((2 * (m + 1)).choose (m + 1)) ^ 2 * (2 * (m + 1) + 1) :=
              Nat.mul_le_mul_left _ (by omega)
        _ ≤ 4 ^ (2 * (m + 1)) := central_choose_sq_mul_le (m + 1)
        _ = 4 * 4 ^ (2 * m + 1) := by rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ']
    exact Nat.le_of_mul_le_mul_left h4 (by norm_num)

lemma choose_half_div_two_pow_le {L : ℕ} (hL : 1 ≤ L) :
    ((L.choose (L / 2) : ℝ) / (2 : ℝ) ^ L) ≤ 1 / Real.sqrt (L : ℝ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hsq : ((L.choose (L / 2) : ℝ) / (2 : ℝ) ^ L) ^ 2 ≤ (1 / Real.sqrt (L : ℝ)) ^ 2 := by
    rw [div_pow, div_pow, one_pow, Real.sq_sqrt hLpos.le,
      show ((2 : ℝ) ^ L) ^ 2 = (4 : ℝ) ^ L by rw [← pow_mul, mul_comm, pow_mul]; congr 1; norm_num]
    rw [div_le_div_iff₀ (by positivity) hLpos, one_mul]
    exact_mod_cast choose_half_sq_mul_le L
  have hnonneg : 0 ≤ 1 / Real.sqrt (L : ℝ) := by positivity
  nlinarith [sq_abs ((L.choose (L / 2) : ℝ) / (2 : ℝ) ^ L),
    abs_of_nonneg (show 0 ≤ (L.choose (L / 2) : ℝ) / (2 : ℝ) ^ L by positivity)]

/-- Erdős–Littlewood–Offord single-interval bound via Sperner's theorem (`IsAntichain.sperner`). -/
lemma littlewood_offord_interval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) {c : ℝ} (hc : 0 < c) (hw : ∀ i, c ≤ w i) (u : ℝ) :
    (Finset.univ.filter fun ω : ι → Bool =>
      u < (∑ i : ι, rad (ω i) * w i) ∧ (∑ i : ι, rad (ω i) * w i) < u + 2 * c).card ≤
      (Fintype.card ι).choose (Fintype.card ι / 2) := by
  let S : (ι → Bool) → ℝ := fun ω => ∑ i : ι, rad (ω i) * w i
  let toSet : (ι → Bool) → Finset ι := fun ω => Finset.univ.filter fun i => ω i = false
  have htoSet_inj : Function.Injective toSet := by
    intro ω₁ ω₂ h
    funext i
    have hi : i ∈ toSet ω₁ ↔ i ∈ toSet ω₂ := by rw [h]
    simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    cases h1 : ω₁ i <;> cases h2 : ω₂ i <;> simp [h1, h2] at hi ⊢
  let F : Finset (ι → Bool) := Finset.univ.filter fun ω => u < S ω ∧ S ω < u + 2 * c
  let 𝒜 : Finset (Finset ι) := F.image toSet
  have hcard : F.card = 𝒜.card := (Finset.card_image_of_injective F htoSet_inj).symm
  have hanti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset ι)) := by
    intro A₁ hA₁ A₂ hA₂ hne hsub
    rcases Finset.mem_image.mp hA₁ with ⟨ω₁, hω₁, rfl⟩
    rcases Finset.mem_image.mp hA₂ with ⟨ω₂, hω₂, rfl⟩
    have hssub : toSet ω₁ ⊂ toSet ω₂ := ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    rcases Finset.exists_of_ssubset hssub with ⟨i₀, hi₀2, hi₀1⟩
    have hterm_nn : ∀ i : ι, 0 ≤ (rad (ω₂ i) - rad (ω₁ i)) * w i := by
      intro i
      have hwi : 0 ≤ w i := hc.le.trans (hw i)
      by_cases h1 : ω₁ i = false
      · have h1m : i ∈ toSet ω₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
        have h2m : i ∈ toSet ω₂ := hsub h1m
        have h2 : ω₂ i = false := (Finset.mem_filter.mp h2m).2
        simp [h1, h2, rad]
      · have h1t : ω₁ i = true := Bool.eq_true_of_not_eq_false h1
        cases h2 : ω₂ i
        · simp [h1t, rad]; linarith
        · simp [h1t, rad]
    have hi₀_ge : 2 * c ≤ (rad (ω₂ i₀) - rad (ω₁ i₀)) * w i₀ := by
      have h2 : ω₂ i₀ = false := (Finset.mem_filter.mp hi₀2).2
      have h1 : ω₁ i₀ ≠ false := by
        intro hf; exact hi₀1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)
      have h1t : ω₁ i₀ = true := Bool.eq_true_of_not_eq_false h1
      simp only [h2, h1t, rad, ↓reduceIte, Bool.false_eq_true, sub_neg_eq_add]
      linarith [hw i₀]
    have hdiff : 2 * c ≤ S ω₂ - S ω₁ := by
      have hrew : S ω₂ - S ω₁ = ∑ i : ι, (rad (ω₂ i) - rad (ω₁ i)) * w i := by
        dsimp [S]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hrew]
      exact hi₀_ge.trans (Finset.single_le_sum (fun i _ => hterm_nn i) (Finset.mem_univ i₀))
    have h1 := (Finset.mem_filter.mp hω₁).2
    have h2 := (Finset.mem_filter.mp hω₂).2
    linarith
  rw [hcard]
  exact hanti.sperner

/-- Erdős–Littlewood–Offord anti-concentration bound for an open ball of radius `B`. -/
lemma littlewood_offord_ball {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard_pos : 1 ≤ Fintype.card ι)
    (w : ι → ℝ) {c B : ℝ} (hc : 0 < c) (hB : 0 < B) (hw : ∀ i, c ≤ w i) (u : ℝ) :
    ((Finset.univ.filter fun ω : ι → Bool => |(∑ i : ι, rad (ω i) * w i) - u| < B).card : ℝ) ≤
      ((2 * B / c + 1) / Real.sqrt (Fintype.card ι : ℝ)) * (2 : ℝ) ^ (Fintype.card ι) := by
  let S : (ι → Bool) → ℝ := fun ω => ∑ i : ι, rad (ω i) * w i
  let M : ℕ := ⌊2 * B / c⌋₊ + 1
  let U : ℕ → ℝ := fun j => u - B + (j : ℝ) * c - c / 2
  have hcov :
      (Finset.univ.filter fun ω : ι → Bool => |S ω - u| < B) ⊆
        (Finset.range M).biUnion (fun j =>
          Finset.univ.filter fun ω : ι → Bool => U j < S ω ∧ S ω < U j + 2 * c) := by
    intro ω hω
    have habs : |S ω - u| < B := (Finset.mem_filter.mp hω).2
    rw [abs_lt] at habs
    have hpos : 0 < S ω - (u - B) := by linarith
    have hlt2B : S ω - (u - B) < 2 * B := by linarith
    let j : ℕ := ⌊(S ω - (u - B)) / c⌋₊
    have hj_lt : j < M := by
      have hle : j ≤ ⌊2 * B / c⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right hlt2B.le hc.le)
      omega
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · have hj1 : (j : ℝ) ≤ (S ω - (u - B)) / c := Nat.floor_le (div_nonneg hpos.le hc.le)
      have hj1' : (j : ℝ) * c ≤ S ω - (u - B) := (le_div_iff₀ hc).mp hj1
      dsimp [U]; linarith
    · have hj2 : (S ω - (u - B)) / c < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      have hj2' : S ω - (u - B) < ((j : ℝ) + 1) * c := (div_lt_iff₀ hc).mp hj2
      dsimp [U]; linarith
  have hcard_nat :
      (Finset.univ.filter fun ω : ι → Bool => |S ω - u| < B).card ≤
        M * (Fintype.card ι).choose (Fintype.card ι / 2) := by
    calc
      (Finset.univ.filter fun ω : ι → Bool => |S ω - u| < B).card
          ≤ ((Finset.range M).biUnion fun j =>
              Finset.univ.filter fun ω : ι → Bool => U j < S ω ∧ S ω < U j + 2 * c).card :=
            Finset.card_le_card hcov
      _ ≤ ∑ j ∈ Finset.range M,
            (Finset.univ.filter fun ω : ι → Bool => U j < S ω ∧ S ω < U j + 2 * c).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.range M, (Fintype.card ι).choose (Fintype.card ι / 2) :=
            Finset.sum_le_sum fun j _ => littlewood_offord_interval w hc hw (U j)
      _ = M * (Fintype.card ι).choose (Fintype.card ι / 2) := by simp
  have hM_le : (M : ℝ) ≤ 2 * B / c + 1 := by
    have hfl : (⌊2 * B / c⌋₊ : ℝ) ≤ 2 * B / c := Nat.floor_le (by positivity)
    dsimp [M]; push_cast; linarith
  have hchoose := choose_half_div_two_pow_le hcard_pos
  have hchoose' : ((Fintype.card ι).choose (Fintype.card ι / 2) : ℝ) ≤
      (1 / Real.sqrt (Fintype.card ι : ℝ)) * (2 : ℝ) ^ (Fintype.card ι) := by
    rwa [div_le_iff₀ (by positivity)] at hchoose
  calc
    ((Finset.univ.filter fun ω : ι → Bool => |S ω - u| < B).card : ℝ)
        ≤ (M : ℝ) * ((Fintype.card ι).choose (Fintype.card ι / 2) : ℝ) := by
          exact_mod_cast hcard_nat
    _ ≤ (2 * B / c + 1) * ((1 / Real.sqrt (Fintype.card ι : ℝ)) * (2 : ℝ) ^ (Fintype.card ι)) :=
          mul_le_mul hM_le hchoose' (by positivity) (by positivity)
    _ = ((2 * B / c + 1) / Real.sqrt (Fintype.card ι : ℝ)) * (2 : ℝ) ^ (Fintype.card ι) := by
          ring

/-- Bijection between an index sub-interval `{i : Fin n // a ≤ i.val ∧ i.val < m}` and `Fin (m - a)`. -/
def finIntervalEquiv {n a m : ℕ} (ham : a ≤ m) (hmn : m ≤ n) :
    {i : Fin n // a ≤ i.val ∧ i.val < m} ≃ Fin (m - a) where
  toFun i := ⟨i.1.val - a, by have := i.2; omega⟩
  invFun k := ⟨⟨a + k.val, by omega⟩, by dsimp; omega⟩
  left_inv i := by ext; dsimp; have := i.2; omega
  right_inv k := by ext; dsimp; omega

/-- Peeling induction: simultaneous smallness of `K` truncated Littlewood polynomials at separated scales. -/
lemma peeling_bound (n K : ℕ) (a m b : ℕ → ℕ) (x : ℕ → ℝ) {B p : ℝ} (hB : 0 < B) (hp : 0 ≤ p)
    (horder : ∀ j < K, a j < m j ∧ m j ≤ b j ∧ b j ≤ n)
    (hsep : ∀ j < K, ∀ j' < j, b j' ≤ a j)
    (hwt : ∀ j < K, ∀ k, a j ≤ k → k < m j → (1 / 8 : ℝ) ≤ x j ^ (k + 1))
    (hprob : ∀ j < K, (16 * B + 1) / Real.sqrt ((m j - a j : ℕ) : ℝ) ≤ p) :
    let Q : ℕ → (Fin n → Bool) → ℝ := fun j ω =>
      ∑ i : Fin n, if i.val < b j then rad (ω i) * x j ^ (i.val + 1) else 0
    ((Finset.univ.filter fun ω : Fin n → Bool => ∀ j < K, |Q j ω| < B).card : ℝ) ≤
      p ^ K * (2 : ℝ) ^ n := by
  intro Q
  suffices h : ∀ r ≤ K,
      ((Finset.univ.filter fun ω : Fin n → Bool => ∀ j < r, |Q j ω| < B).card : ℝ) ≤
        p ^ r * (2 : ℝ) ^ n by
    exact h K le_rfl
  intro r
  induction r with
  | zero =>
    intro _
    simp [Fintype.card_bool, Fintype.card_fin]
  | succ r ih =>
    intro hrK
    have hr : r < K := by omega
    have hord := horder r hr
    let P_idx : Fin n → Prop := fun i => a r ≤ i.val ∧ i.val < m r
    let e := Equiv.piEquivPiSubtypeProd P_idx (fun _ => Bool)
    let ι := {i : Fin n // P_idx i}
    let ιc := {i : Fin n // ¬ P_idx i}
    have hcard_ι : Fintype.card ι = m r - a r := by
      simpa using Fintype.card_congr (finIntervalEquiv hord.1.le (hord.2.1.trans hord.2.2))
    have hcard_ι_pos : 1 ≤ Fintype.card ι := by rw [hcard_ι]; omega
    -- Earlier truncated polynomials `Q j` (`j < r`) depend only on the complement `ιc`
    have hQ_prev : ∀ j < r, ∀ v₁ v₂ : ι → Bool, ∀ u : ιc → Bool,
        Q j (e.symm (v₁, u)) = Q j (e.symm (v₂, u)) := by
      intro j hjr v₁ v₂ u
      dsimp [Q]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.val < b j
      · have hnotP : ¬ P_idx i := by
          have hb_le := hsep r hr j hjr
          dsimp [P_idx]; omega
        simp [hi, e, hnotP]
      · simp [hi]
    -- Splitting `Q r` into active block `ι` plus fixed complement `ιc`
    have hQ_curr : ∀ v : ι → Bool, ∀ u : ιc → Bool,
        Q r (e.symm (v, u)) =
          (∑ i : ι, rad (v i) * x r ^ (i.1.val + 1)) +
          (∑ i : ιc, if i.1.val < b r then rad (u i) * x r ^ (i.1.val + 1) else 0) := by
      intro v u
      dsimp [Q]
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := P_idx)]
      congr 1
      · refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
        · intro i _; exact ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩
        · intro i hi
          have hPi : P_idx i := (Finset.mem_filter.mp hi).2
          have hbr : i.val < b r := by dsimp [P_idx] at hPi; omega
          simp [hbr, e, hPi]
      · refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
        · intro i _; exact ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩
        · intro i hi
          have hnotP : ¬ P_idx i := (Finset.mem_filter.mp hi).2
          simp [e, hnotP]
    let Eprev : Finset (ιc → Bool) :=
      Finset.univ.filter fun u => ∀ j < r, |Q j (e.symm (fun _ => false, u))| < B
    let E_r : Finset (Fin n → Bool) := Finset.univ.filter fun ω => ∀ j < r, |Q j ω| < B
    let E_succ : Finset (Fin n → Bool) := Finset.univ.filter fun ω => ∀ j < r + 1, |Q j ω| < B
    have hEr_card : E_r.card = 2 ^ Fintype.card ι * Eprev.card := by
      have hc := card_filter_congr_equiv e (fun ω => ∀ j < r, |Q j ω| < B)
        (fun p : (ι → Bool) × (ιc → Bool) => True ∧ p.2 ∈ Eprev) (fun ω => by
          simp only [true_and, Eprev, Finset.mem_filter, Finset.mem_univ]
          refine forall_congr' fun j => imp_congr_right fun hj => ?_
          have h1 : Q j ω = Q j (e.symm (fun _ => false, (e ω).2)) := by
            calc Q j ω = Q j (e.symm (e ω)) := by rw [e.symm_apply_apply]
            _ = Q j (e.symm ((e ω).1, (e ω).2)) := rfl
            _ = Q j (e.symm (fun _ => false, (e ω).2)) := hQ_prev j hj (e ω).1 (fun _ => false) (e ω).2
          rw [h1])
      rw [show E_r.card = (Finset.univ.filter fun ω => ∀ j < r, |Q j ω| < B).card from rfl,
        hc, card_filter_prod (fun _ : ι → Bool => True) (fun u : ιc → Bool => u ∈ Eprev)]
      have hEprev_eq : (Finset.univ.filter fun u : ιc → Bool => u ∈ Eprev) = Eprev := by
        ext u; simp
      rw [hEprev_eq]
      simp [Fintype.card_bool]
    let fiber : (ιc → Bool) → Finset (ι → Bool) := fun u =>
      Finset.univ.filter fun v => |Q r (e.symm (v, u))| < B
    have hEsucc_card : E_succ.card = ∑ u ∈ Eprev, (fiber u).card := by
      have hc := card_filter_congr_equiv e (fun ω => ∀ j < r + 1, |Q j ω| < B)
        (fun p : (ι → Bool) × (ιc → Bool) => p.2 ∈ Eprev ∧ p.1 ∈ fiber p.2) (fun ω => by
          have hsym : e.symm (e ω) = ω := e.symm_apply_apply ω
          simp only [Eprev, fiber, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hω
            refine ⟨fun j hj => ?_, ?_⟩
            · rw [← hQ_prev j hj (e ω).1 (fun _ => false) (e ω).2, hsym]
              exact hω j (Nat.lt_succ_of_lt hj)
            · rw [hsym]; exact hω r (Nat.lt_succ_self r)
          · rintro ⟨h1, h2⟩ j hj
            by_cases hjr : j < r
            · rw [← hsym, hQ_prev j hjr (e ω).1 (fun _ => false) (e ω).2]
              exact h1 j hjr
            · have hjeq : j = r := by omega
              subst hjeq
              simpa [hsym] using h2)
      rw [show E_succ.card = (Finset.univ.filter fun ω => ∀ j < r + 1, |Q j ω| < B).card from rfl,
        hc]
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
      · intro p hp
        have hp' := (Finset.mem_filter.mp hp).2
        exact Finset.mem_sigma.mpr ⟨hp'.1, hp'.2⟩
      · intro p₁ _ p₂ _ h
        cases p₁; cases p₂
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Prod.ext h.2 h.1
      · intro s hs
        rcases Finset.mem_sigma.mp hs with ⟨hu, hv⟩
        exact ⟨(s.2, s.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv⟩, rfl⟩
    have hfiber_le : ∀ u : ιc → Bool,
        ((fiber u).card : ℝ) ≤ p * (2 : ℝ) ^ Fintype.card ι := by
      intro u
      let U : ℝ := -(∑ i : ιc, if i.1.val < b r then rad (u i) * x r ^ (i.1.val + 1) else 0)
      have hfeq : fiber u = Finset.univ.filter fun v : ι → Bool =>
          |(∑ i : ι, rad (v i) * x r ^ (i.1.val + 1)) - U| < B := by
        ext v
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, hQ_curr v u, U,
          sub_neg_eq_add]
      rw [hfeq]
      have hlo := littlewood_offord_ball hcard_ι_pos (fun i : ι => x r ^ (i.1.val + 1))
        (c := 1 / 8) (by norm_num) hB (fun i => hwt r hr i.1.val i.2.1 i.2.2) U
      have hc16 : 2 * B / (1 / 8 : ℝ) + 1 = 16 * B + 1 := by ring
      rw [hc16, hcard_ι] at hlo
      rw [hcard_ι]
      exact hlo.trans (mul_le_mul_of_nonneg_right (hprob r hr) (by positivity))
    calc
      (E_succ.card : ℝ) = ∑ u ∈ Eprev, ((fiber u).card : ℝ) := by
            rw [hEsucc_card]; push_cast; rfl
      _ ≤ ∑ _u ∈ Eprev, p * (2 : ℝ) ^ Fintype.card ι :=
            Finset.sum_le_sum fun u _ => hfiber_le u
      _ = p * ((2 ^ Fintype.card ι * Eprev.card : ℕ) : ℝ) := by
            simp only [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
      _ = p * (E_r.card : ℝ) := by rw [← hEr_card]
      _ ≤ p * (p ^ r * (2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left (ih hr.le) hp
      _ = p ^ (r + 1) * (2 : ℝ) ^ n := by rw [pow_succ']; ring

/-! #### Elementary analytic helpers for Part 2 -/

lemma one_sub_inv_pow_ge_one_eighth {m : ℕ} (hm : 2 ≤ m) :
    (1 / 8 : ℝ) ≤ (1 - 1 / (m : ℝ)) ^ m := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hbase_pos : 0 < 1 - 1 / (m : ℝ) := by
    rw [sub_pos, div_lt_one hmpos]
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hinv_eq : (1 - 1 / (m : ℝ))⁻¹ = 1 + 1 / ((m : ℝ) - 1) := by
    field_simp
    ring
  have hinv_le : (1 - 1 / (m : ℝ))⁻¹ ≤ Real.exp (1 / ((m : ℝ) - 1)) := by
    rw [hinv_eq]
    linarith [Real.add_one_le_exp (1 / ((m : ℝ) - 1))]
  have hpow_le : ((1 - 1 / (m : ℝ)) ^ m)⁻¹ ≤ 8 := by
    rw [← inv_pow]
    calc
      ((1 - 1 / (m : ℝ))⁻¹) ^ m
          ≤ (Real.exp (1 / ((m : ℝ) - 1))) ^ m := pow_le_pow_left₀ (by positivity) hinv_le m
      _ = Real.exp ((m : ℝ) / ((m : ℝ) - 1)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp 2 := by
            apply Real.exp_le_exp.mpr
            rw [div_le_iff₀ hm1pos]
            have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            linarith
      _ = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 8 := by
            have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
            have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
            nlinarith
  have hpow_pos : 0 < (1 - 1 / (m : ℝ)) ^ m := pow_pos hbase_pos m
  rw [one_div]
  exact (inv_le_comm₀ hpow_pos (by norm_num)).mp hpow_le

lemma geom_tail_sum_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (b n : ℕ) :
    ∑ k ∈ Finset.Icc (b + 1) n, x ^ k ≤ x ^ b / (1 - x) := by
  have h1x : 0 < 1 - x := by linarith
  rw [le_div_iff₀ h1x]
  by_cases hbn : n ≤ b
  · have hemp : Finset.Icc (b + 1) n = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, zero_mul]
    exact pow_nonneg hx0 b
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show b ≤ n by omega)
    subst hr
    have hid : ∀ r : ℕ, (∑ k ∈ Finset.Icc (b + 1) (b + r), x ^ k) * (1 - x) =
        x ^ (b + 1) - x ^ (b + r + 1) := by
      intro r
      induction r with
      | zero =>
        simp
      | succ r ih =>
        have hIcc : Finset.Icc (b + 1) (b + (r + 1)) =
            insert (b + r + 1) (Finset.Icc (b + 1) (b + r)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : b + r + 1 ∉ Finset.Icc (b + 1) (b + r) := by simp
        rw [hIcc, Finset.sum_insert hnot, add_mul, ih]
        ring
    rw [hid r]
    have hxb1 : x ^ (b + 1) ≤ x ^ b := by
      rw [pow_succ]; nlinarith [pow_nonneg hx0 b]
    linarith [pow_nonneg hx0 (b + r + 1)]

/-- Part 2 for a fixed rational exponent `1 / (2 * q)` (`q ≥ 2`): almost surely,
eventually `n^(1/2 - 1/(2q)) ≤ M n t`. -/
lemma part2_fixed_q (q : ℕ) (hq : 2 ≤ q) :
    ∀ᵐ t ∂μ, ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (2 * (q : ℝ))) ≤ OMA.S_erdos_524.M n t := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  let K : ℕ := 8 * q
  let α : ℝ := 1 / (32 * (q : ℝ) ^ 2)
  have hα : 0 < α := by positivity
  let R : ℕ → ℕ := fun n => ⌊(n : ℝ) ^ α⌋₊
  let S : ℕ → ℕ := fun n => n / (R n) ^ K
  let m_seq : ℕ → ℕ → ℕ := fun n j => S n * (R n) ^ (j + 1)
  let b_seq : ℕ → ℕ → ℕ := fun n j => if j + 1 < K then (R n / 2) * m_seq n j else n
  let a_seq : ℕ → ℕ → ℕ := fun n j => if j = 0 then 0 else b_seq n (j - 1)
  let x_seq : ℕ → ℕ → ℝ := fun n j => 1 - 1 / (m_seq n j : ℝ)
  -- Establish all asymptotic side-conditions for large `n`
  have htend_rpow_α : Tendsto (fun n : ℕ => (n : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have hev_R : ∀ᶠ n : ℕ in atTop, 4 ≤ R n := by
    filter_upwards [htend_rpow_α.eventually (Filter.eventually_ge_atTop (4 : ℝ))] with n hn
    exact Nat.le_floor hn
  have hev_log : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ ((R n / 2 : ℕ) : ℝ) := by
    have ho := (isLittleO_log_rpow_atTop hα).comp_tendsto tendsto_natCast_atTop_atTop
    have hbound := ho.bound (show (0 : ℝ) < 1 / 8 by norm_num)
    filter_upwards [hbound,
      htend_rpow_α.eventually (Filter.eventually_ge_atTop (16 : ℝ)),
      Filter.eventually_ge_atTop 2] with n hlo h16 hn2
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    have hrpow_nn : 0 ≤ (n : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg n) α
    have hlog_le : Real.log (n : ℝ) ≤ (1 / 8 : ℝ) * (n : ℝ) ^ α := by
      dsimp only [Function.comp_apply] at hlo
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog_nn, abs_of_nonneg hrpow_nn] at hlo
      exact hlo
    have hR_ge : (n : ℝ) ^ α - 1 ≤ (R n : ℝ) := by
      linarith [Nat.lt_floor_add_one ((n : ℝ) ^ α)]
    have hR2_ge : (R n : ℝ) / 2 - 1 ≤ ((R n / 2 : ℕ) : ℝ) := by
      have hdiv : 2 * (R n / 2) + R n % 2 = R n := Nat.div_add_mod (R n) 2
      have hmod : R n % 2 ≤ 1 := by omega
      have hdivR : 2 * ((R n / 2 : ℕ) : ℝ) + ((R n % 2 : ℕ) : ℝ) = (R n : ℝ) := by
        exact_mod_cast hdiv
      have hmodR : ((R n % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hmod
      linarith
    linarith
  have hexp_S : 0 < 1 - 1 / (4 * (q : ℝ)) := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hev_S : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * (n : ℝ) ^ (1 - 1 / (4 * (q : ℝ))) ≤ (S n : ℝ) ∧ 2 ≤ S n := by
    have htendS : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - 1 / (4 * (q : ℝ)))) atTop atTop :=
      (tendsto_rpow_atTop hexp_S).comp tendsto_natCast_atTop_atTop
    filter_upwards [hev_R, htendS.eventually (Filter.eventually_ge_atTop (4 : ℝ)),
      Filter.eventually_ge_atTop 2] with n hR4 h4 hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hRK_pos : (0 : ℝ) < ((R n) ^ K : ℝ) := by
      have : 1 ≤ R n := by omega
      positivity
    have hRK_le : ((R n) ^ K : ℝ) ≤ (n : ℝ) ^ (1 / (4 * (q : ℝ))) := by
      have hR_le : (R n : ℝ) ≤ (n : ℝ) ^ α := Nat.floor_le (by positivity)
      calc
        ((R n) ^ K : ℝ) = (R n : ℝ) ^ K := rfl
        _ ≤ ((n : ℝ) ^ α) ^ K := pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le K
        _ = (n : ℝ) ^ (α * (K : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        _ = (n : ℝ) ^ (1 / (4 * (q : ℝ))) := by
              congr 1; dsimp [α, K]; push_cast; field_simp; ring
    have hdiv_ge : (n : ℝ) ^ (1 - 1 / (4 * (q : ℝ))) ≤ (n : ℝ) / ((R n) ^ K : ℝ) := by
      rw [Real.rpow_sub hn_pos, Real.rpow_one]
      exact div_le_div_of_nonneg_left hn_pos.le hRK_pos hRK_le
    have hS_ge : (n : ℝ) / ((R n) ^ K : ℝ) - 1 ≤ (S n : ℝ) := by
      have hdiv : (R n) ^ K * S n + n % (R n) ^ K = n := Nat.div_add_mod n ((R n) ^ K)
      have hmod : n % (R n) ^ K < (R n) ^ K := Nat.mod_lt n (by
        have : 1 ≤ R n := by omega
        positivity)
      have hdivR : ((R n) ^ K : ℝ) * (S n : ℝ) + ((n % (R n) ^ K : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast hdiv
      have hmodR : ((n % (R n) ^ K : ℕ) : ℝ) < ((R n) ^ K : ℝ) := by exact_mod_cast hmod
      rw [sub_le_iff_le_add, div_le_iff₀ hRK_pos]
      nlinarith
    have hhalf : (1 / 2 : ℝ) * (n : ℝ) ^ (1 - 1 / (4 * (q : ℝ))) ≤ (S n : ℝ) := by linarith
    have hS2 : 2 ≤ S n := by
      have : (2 : ℝ) ≤ (S n : ℝ) := by linarith
      exact_mod_cast this
    exact ⟨hhalf, hS2⟩
  have hexp_T : 0 < (1 : ℝ) / 2 - 1 / (2 * (q : ℝ)) := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have h1 : 1 / (2 * (q : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hev_T : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (2 * (q : ℝ))) := by
    have htendT : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (2 * (q : ℝ)))) atTop atTop :=
      (tendsto_rpow_atTop hexp_T).comp tendsto_natCast_atTop_atTop
    exact htendT.eventually (Filter.eventually_ge_atTop (1 : ℝ))
  -- Main probability estimate for all sufficiently large `n`
  have hev_bound : ∀ᶠ n : ℕ in atTop,
      μ {t : ℝ | OMA.S_erdos_524.M n t < (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (2 * (q : ℝ)))} ≤
        ENNReal.ofReal ((66 : ℝ) ^ K / (n : ℝ) ^ 3) := by
    filter_upwards [hev_R, hev_log, hev_S, hev_T, Filter.eventually_ge_atTop 2]
      with n hR4 hlog ⟨hS_low, hS2⟩ hT1 hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hKpos : 1 ≤ K := by dsimp [K]; omega
    -- Verify ordering of a_seq, m_seq, b_seq
    have hm_le_n : ∀ j < K, m_seq n j ≤ n := by
      intro j hj
      dsimp [m_seq, S]
      have hpow : (R n) ^ (j + 1) ≤ (R n) ^ K := Nat.pow_le_pow_right (by omega) (by omega)
      calc
        n / (R n) ^ K * (R n) ^ (j + 1) ≤ n / (R n) ^ K * (R n) ^ K :=
          Nat.mul_le_mul_left _ hpow
        _ ≤ n := Nat.div_mul_le_self n ((R n) ^ K)
    have hm_ge_S : ∀ j < K, S n ≤ m_seq n j := by
      intro j _
      dsimp [m_seq]
      have h1 : 1 ≤ (R n) ^ (j + 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h2a_le_m : ∀ j < K, 2 * a_seq n j ≤ m_seq n j := by
      intro j hj
      dsimp [a_seq]
      split_ifs with hj0
      · omega
      · dsimp [b_seq]
        have hlt : j - 1 + 1 < K := by omega
        simp only [hlt, ↓reduceIte]
        have hm_step : m_seq n j = m_seq n (j - 1) * R n := by
          dsimp [m_seq]
          rw [show j + 1 = (j - 1 + 1) + 1 by omega, pow_succ, mul_assoc]
        rw [hm_step]
        have hR2 : 2 * (R n / 2) ≤ R n := Nat.mul_div_le (R n) 2
        nlinarith
    have horder : ∀ j < K, a_seq n j < m_seq n j ∧ m_seq n j ≤ b_seq n j ∧ b_seq n j ≤ n := by
      intro j hj
      have h2a := h2a_le_m j hj
      have hm2 : 2 ≤ m_seq n j := hS2.trans (hm_ge_S j hj)
      refine ⟨by omega, ?_, ?_⟩
      · dsimp [b_seq]
        split_ifs with hlt
        · have hR2 : 2 ≤ R n / 2 := by omega
          nlinarith
        · exact hm_le_n j hj
      · dsimp [b_seq]
        split_ifs with hlt
        · have hm_next : m_seq n (j + 1) ≤ n := hm_le_n (j + 1) hlt
          have hstep : m_seq n (j + 1) = m_seq n j * R n := by
            dsimp [m_seq]; rw [pow_succ, mul_assoc]
          have hR2 : R n / 2 ≤ R n := Nat.div_le_self _ _
          nlinarith
        · exact le_rfl
    have hsep : ∀ j < K, ∀ j' < j, b_seq n j' ≤ a_seq n j := by
      have hb_mono : ∀ j₁ j₂, j₁ ≤ j₂ → j₂ < K → b_seq n j₁ ≤ b_seq n j₂ := by
        intro j₁ j₂ hle hj₂
        dsimp [b_seq]
        split_ifs with h1 h2
        · apply Nat.mul_le_mul_left
          dsimp [m_seq]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
        · simpa [b_seq, h1] using (horder j₁ (by omega)).2.2
        · omega
        · exact le_rfl
      intro j hj j' hj'
      have hj0 : j ≠ 0 := by omega
      dsimp [a_seq]
      simp only [hj0, ↓reduceIte]
      exact hb_mono j' (j - 1) (by omega) (by omega)
    -- Verify weights ≥ 1/8 on active blocks
    have hwt : ∀ j < K, ∀ k, a_seq n j ≤ k → k < m_seq n j → (1 / 8 : ℝ) ≤ (x_seq n j) ^ (k + 1) := by
      intro j hj k _ hkm
      have hm2 : 2 ≤ m_seq n j := hS2.trans (hm_ge_S j hj)
      have hx0 : 0 ≤ x_seq n j := by
        dsimp [x_seq]
        have : (1 : ℝ) ≤ (m_seq n j : ℝ) := by exact_mod_cast (show 1 ≤ m_seq n j by omega)
        rw [sub_nonneg, div_le_one (by positivity)]
        exact this
      have hx1 : x_seq n j ≤ 1 := by
        dsimp [x_seq]; linarith [show (0 : ℝ) ≤ 1 / (m_seq n j : ℝ) by positivity]
      exact (one_sub_inv_pow_ge_one_eighth hm2).trans
        (pow_le_pow_of_le_one hx0 hx1 (by omega : k + 1 ≤ m_seq n j))
    -- Deterministic tail bound `|poly n t (x_seq n j) - Q j (digitVec n t)| ≤ 1`
    let Q : ℕ → (Fin n → Bool) → ℝ := fun j ω =>
      ∑ i : Fin n, if i.val < b_seq n j then rad (ω i) * (x_seq n j) ^ (i.val + 1) else 0
    have htail : ∀ t : ℝ, ∀ j < K, |poly n t (x_seq n j) - Q j (digitVec n t)| ≤ 1 := by
      intro t j hj
      have hord := horder j hj
      have hQ_eq : Q j (digitVec n t) =
          ∑ k ∈ Finset.Icc 1 (b_seq n j),
            (-1 : ℝ) ^ OMA.S_erdos_524.digit t k * (x_seq n j) ^ k := by
        dsimp [Q]
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun i _ => i.val + 1) ?_ ?_ ?_ ?_
        · intro i hi
          have hi' : i.val < b_seq n j := (Finset.mem_filter.mp hi).2
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro i₁ _ i₂ _ h; ext; omega
        · intro k hk
          have hk' := Finset.mem_Icc.mp hk
          exact ⟨⟨k - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
        · intro i _
          simp [digitVec, neg_one_pow_digit]
      have hpoly_split :
          poly n t (x_seq n j) - Q j (digitVec n t) =
            ∑ k ∈ Finset.Icc (b_seq n j + 1) n,
              (-1 : ℝ) ^ OMA.S_erdos_524.digit t k * (x_seq n j) ^ k := by
        rw [hQ_eq]
        unfold poly
        have hdisj : Disjoint (Finset.Icc 1 (b_seq n j)) (Finset.Icc (b_seq n j + 1) n) := by
          rw [Finset.disjoint_left]
          intro k h1 h2
          have := (Finset.mem_Icc.mp h1).2
          have := (Finset.mem_Icc.mp h2).1
          omega
        have hun : Finset.Icc 1 n = Finset.Icc 1 (b_seq n j) ∪ Finset.Icc (b_seq n j + 1) n := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        rw [hun, Finset.sum_union hdisj, add_sub_cancel_left]
      rw [hpoly_split]
      by_cases hlt : j + 1 < K
      · have hbj : b_seq n j = (R n / 2) * m_seq n j := by simp [b_seq, hlt]
        have hm2 : 2 ≤ m_seq n j := hS2.trans (hm_ge_S j hj)
        have hmpos : (0 : ℝ) < (m_seq n j : ℝ) := by positivity
        have hx0 : 0 ≤ x_seq n j := by
          dsimp [x_seq]
          rw [sub_nonneg, div_le_one hmpos]
          exact_mod_cast (show 1 ≤ m_seq n j by omega)
        have hx1 : x_seq n j < 1 := by
          dsimp [x_seq]; linarith [show (0 : ℝ) < 1 / (m_seq n j : ℝ) by positivity]
        have habs_le :
            |∑ k ∈ Finset.Icc (b_seq n j + 1) n,
              (-1 : ℝ) ^ OMA.S_erdos_524.digit t k * (x_seq n j) ^ k| ≤
            ∑ k ∈ Finset.Icc (b_seq n j + 1) n, (x_seq n j) ^ k := by
          calc
            |∑ k ∈ Finset.Icc (b_seq n j + 1) n,
                (-1 : ℝ) ^ OMA.S_erdos_524.digit t k * (x_seq n j) ^ k|
                ≤ ∑ k ∈ Finset.Icc (b_seq n j + 1) n,
                    |(-1 : ℝ) ^ OMA.S_erdos_524.digit t k * (x_seq n j) ^ k| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ = ∑ k ∈ Finset.Icc (b_seq n j + 1) n, (x_seq n j) ^ k := by
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                    abs_of_nonneg (pow_nonneg hx0 k)]
        calc
          |∑ k ∈ Finset.Icc (b_seq n j + 1) n,
              (-1 : ℝ) ^ OMA.S_erdos_524.digit t k * (x_seq n j) ^ k|
              ≤ (x_seq n j) ^ (b_seq n j) / (1 - x_seq n j) :=
                habs_le.trans (geom_tail_sum_le hx0 hx1 (b_seq n j) n)
          _ = (m_seq n j : ℝ) * (x_seq n j) ^ ((R n / 2) * m_seq n j) := by
                rw [hbj]; dsimp [x_seq]; field_simp; ring
          _ ≤ (n : ℝ) * (Real.exp (-(1 / (m_seq n j : ℝ)))) ^ ((R n / 2) * m_seq n j) := by
                have hm_nR : (m_seq n j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_le_n j hj
                have hexp1 : x_seq n j ≤ Real.exp (-(1 / (m_seq n j : ℝ))) := by
                  dsimp [x_seq]; linarith [Real.add_one_le_exp (-(1 / (m_seq n j : ℝ)))]
                exact mul_le_mul hm_nR (pow_le_pow_left₀ hx0 hexp1 _) (by positivity) (by positivity)
          _ = (n : ℝ) * Real.exp (-((R n / 2 : ℕ) : ℝ)) := by
                rw [← Real.exp_nat_mul]
                congr 2
                push_cast
                field_simp
          _ ≤ (n : ℝ) * Real.exp (-Real.log (n : ℝ)) := by
                exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
          _ = 1 := by
                rw [Real.exp_neg, Real.exp_log hn_pos]
                field_simp
      · have hbj : b_seq n j = n := by simp [b_seq, hlt]
        rw [hbj, Finset.Icc_eq_empty (by omega), Finset.sum_empty, abs_zero]
        norm_num
    -- Apply peeling_bound
    let T : ℝ := (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (2 * (q : ℝ)))
    let B : ℝ := T + 1
    let p : ℝ := 66 * (n : ℝ) ^ (-(3 : ℝ) / (8 * (q : ℝ)))
    have hBpos : 0 < B := by linarith
    have hp_nn : 0 ≤ p := by positivity
    have hprob : ∀ j < K, (16 * B + 1) / Real.sqrt ((m_seq n j - a_seq n j : ℕ) : ℝ) ≤ p := by
      intro j hj
      have h2a := h2a_le_m j hj
      have hma_ge : (1 / 4 : ℝ) * (n : ℝ) ^ (1 - 1 / (4 * (q : ℝ))) ≤
          ((m_seq n j - a_seq n j : ℕ) : ℝ) := by
        have hnat : m_seq n j ≤ 2 * (m_seq n j - a_seq n j) := by omega
        have hR1 : (m_seq n j : ℝ) ≤ 2 * ((m_seq n j - a_seq n j : ℕ) : ℝ) := by
          exact_mod_cast hnat
        have hS_m : (S n : ℝ) ≤ (m_seq n j : ℝ) := by exact_mod_cast hm_ge_S j hj
        linarith
      have hsqrt_ge :
          (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (8 * (q : ℝ))) ≤
            Real.sqrt ((m_seq n j - a_seq n j : ℕ) : ℝ) := by
        have hrhs_eq :
            ((1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (8 * (q : ℝ)))) ^ 2 =
              (1 / 4 : ℝ) * (n : ℝ) ^ (1 - 1 / (4 * (q : ℝ))) := by
          rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]
          congr 1
          · norm_num
          · congr 1; push_cast; ring
        rw [Real.le_sqrt (by positivity) (by positivity), hrhs_eq]
        exact hma_ge
      have hnum_le : 16 * B + 1 ≤ 33 * T := by dsimp [B]; linarith
      have hsqrt_pos : 0 < (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (8 * (q : ℝ))) := by
        positivity
      calc
        (16 * B + 1) / Real.sqrt ((m_seq n j - a_seq n j : ℕ) : ℝ)
            ≤ (33 * T) / ((1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (8 * (q : ℝ)))) :=
              div_le_div₀ (by positivity) hnum_le hsqrt_pos hsqrt_ge
        _ = 66 * ((n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (2 * (q : ℝ))) /
              (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (8 * (q : ℝ)))) := by
              dsimp [T]; ring
        _ = p := by
              rw [← Real.rpow_sub hn_pos]
              dsimp [p]
              congr 2
              ring
    have hpeel := peeling_bound n K (a_seq n) (m_seq n) (b_seq n) (x_seq n) hBpos hp_nn
      horder hsep hwt hprob
    have hsub :
        {t : ℝ | OMA.S_erdos_524.M n t < T} ⊆
          {t : ℝ | ∀ j < K, |Q j (digitVec n t)| < B} := by
      intro t ht j hj
      have hm2 : 2 ≤ m_seq n j := hS2.trans (hm_ge_S j hj)
      have hx_mem : x_seq n j ∈ Set.Icc (-1 : ℝ) 1 := by
        dsimp [x_seq]
        have h1 : 1 / (m_seq n j : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact_mod_cast (show 1 ≤ m_seq n j by omega)
        have h0 : 0 ≤ 1 / (m_seq n j : ℝ) := by positivity
        constructor <;> linarith
      have hP_lt : |poly n t (x_seq n j)| < T := (abs_poly_le_M hx_mem).trans_lt ht
      have htd := htail t j hj
      have htri : |Q j (digitVec n t)| ≤ |poly n t (x_seq n j)| + |poly n t (x_seq n j) - Q j (digitVec n t)| := by
        have := abs_sub_abs_le_abs_sub (Q j (digitVec n t)) (poly n t (x_seq n j))
        rw [abs_sub_comm] at this
        linarith
      dsimp [B]
      linarith
    have hpK : p ^ K = (66 : ℝ) ^ K / (n : ℝ) ^ 3 := by
      dsimp [p]
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]
      have hexp : -(3 : ℝ) / (8 * (q : ℝ)) * (K : ℝ) = -(3 : ℝ) := by
        dsimp [K]; push_cast; field_simp
      rw [hexp, Real.rpow_neg hn_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, div_eq_mul_inv]
    calc
      μ {t : ℝ | OMA.S_erdos_524.M n t < T}
          ≤ μ {t : ℝ | ∀ j < K, |Q j (digitVec n t)| < B} := measure_mono hsub
      _ = ENNReal.ofReal
            (((Finset.univ.filter fun ω : Fin n → Bool => ∀ j < K, |Q j ω| < B).card : ℝ) /
              (2 : ℝ) ^ n) := mu_cylinder n (fun ω : Fin n → Bool => ∀ j < K, |Q j ω| < B)
      _ ≤ ENNReal.ofReal (p ^ K) := by
            apply ENNReal.ofReal_le_ofReal
            rw [div_le_iff₀ (by positivity)]
            exact hpeel
      _ = ENNReal.ofReal ((66 : ℝ) ^ K / (n : ℝ) ^ 3) := by rw [hpK]
  -- Apply 1st Borel–Cantelli
  rcases Filter.eventually_atTop.mp hev_bound with ⟨N₀, hN₀⟩
  let g : ℕ → ℝ := fun n => if n < N₀ then 1 else (66 : ℝ) ^ K / (n : ℝ) ^ 3
  have hg_sum : Summable g := by
    have hfin : Summable (fun n : ℕ => if n < N₀ then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := Finset.range N₀) fun n hn => by
        have hge : ¬ n < N₀ := by simpa using hn
        simp [hge]
    have hp3 : Summable (fun n : ℕ => (66 : ℝ) ^ K / (n : ℝ) ^ 3) := by
      simpa [div_eq_mul_inv] using
        (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)).mul_left ((66 : ℝ) ^ K)
    refine Summable.of_nonneg_of_le (fun n => by dsimp [g]; split_ifs <;> positivity) (fun n => ?_)
      (hfin.add hp3)
    dsimp [g]
    split_ifs
    · linarith [show (0 : ℝ) ≤ (66 : ℝ) ^ K / (n : ℝ) ^ 3 by positivity]
    · linarith
  have hmeas_le : ∀ n : ℕ,
      μ {t : ℝ | OMA.S_erdos_524.M n t < (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (2 * (q : ℝ)))} ≤
        ENNReal.ofReal (g n) := by
    intro n
    dsimp [g]
    split_ifs with hn
    · calc
        μ {t : ℝ | OMA.S_erdos_524.M n t < (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (2 * (q : ℝ)))}
            ≤ μ Set.univ := measure_mono (Set.subset_univ _)
        _ = volume (Set.Ioo (0 : ℝ) 1) := by simp [μ]
        _ = ENNReal.ofReal 1 := by rw [Real.volume_Ioo]; norm_num
    · exact hN₀ n (not_lt.mp hn)
  have hae := MeasureTheory.ae_eventually_notMem (μ := μ)
    (s := fun n => {t : ℝ | OMA.S_erdos_524.M n t < (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (2 * (q : ℝ)))})
    (ne_top_of_le_ne_top hg_sum.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hmeas_le))
  filter_upwards [hae] with t ht
  filter_upwards [ht] with n hn
  exact not_lt.mp hn

/-- Part 2 (Erdős's lower bound): for a.e. `t` and every `ε > 0`, `M n t / n^(1/2 - ε) → ∞`. -/
theorem part2_erdos :
    ∀ᵐ t ∂μ, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => OMA.S_erdos_524.M n t / (n : ℝ) ^ ((1 : ℝ) / 2 - ε)) atTop atTop := by
  have hall_q : ∀ᵐ t ∂μ, ∀ q : ℕ, 2 ≤ q →
      ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (2 * (q : ℝ))) ≤ OMA.S_erdos_524.M n t := by
    rw [MeasureTheory.ae_all_iff]
    intro q
    by_cases hq : 2 ≤ q
    · filter_upwards [part2_fixed_q q hq] with t ht _
      exact ht
    · exact Filter.Eventually.of_forall fun _ h => absurd h hq
  filter_upwards [hall_q] with t ht ε hε
  let q : ℕ := max 2 ⌈1 / ε⌉₊
  have hq2 : 2 ≤ q := le_max_left _ _
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have h1q_le : 1 / (q : ℝ) ≤ ε := by
    have hq_ge : 1 / ε ≤ (q : ℝ) := (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast le_max_right 2 ⌈1 / ε⌉₊)
    rw [div_le_iff₀ hq_pos]
    have := (div_le_iff₀ hε).mp hq_ge
    linarith
  have ht_q := ht q hq2
  have htend_base : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / (2 * (q : ℝ)))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  refine Filter.tendsto_atTop_mono' atTop ?_ htend_base
  filter_upwards [ht_q, Filter.eventually_ge_atTop 1] with n hn hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hpow_le : (n : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (q : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
  have hpow_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 2 - ε) := Real.rpow_pos_of_pos hn_pos _
  calc
    (n : ℝ) ^ (1 / (2 * (q : ℝ)))
        = (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (2 * (q : ℝ))) /
            (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (q : ℝ)) := by
          rw [← Real.rpow_sub hn_pos]
          congr 1; ring
    _ ≤ OMA.S_erdos_524.M n t / (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (q : ℝ)) :=
          div_le_div_of_nonneg_right hn (Real.rpow_nonneg hn_pos.le _)
    _ ≤ OMA.S_erdos_524.M n t / (n : ℝ) ^ ((1 : ℝ) / 2 - ε) :=
          div_le_div_of_nonneg_left (M_nonneg n t) hpow_pos hpow_le

end OMA.Erdos524Proof

theorem OMA.solution : type_of% @OMA.S_erdos_524.main :=
  ⟨OMA.Erdos524Proof.part1_chung, OMA.Erdos524Proof.part2_erdos⟩
